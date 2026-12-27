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
private def s2573931 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 123157785346106) (lf 141838208024582) (lf 141838208024582)) (lf 123705863954589) (lf 15638077641) (lf 139104396091565)) (node (lf 25840603750411) (lf 102815948431499) (lf 114912858284177) (lf 2007273)) (node (lf 954862087250813074) (lf 1466419) (lf 118761685926038) (lf 3522875)) (node (lf 120409073901723) (lf 68723839311925) (lf 121510733389981) (lf 102264245534736))) (node (node (node (lf 13355901063) (lf 123159127523406) (lf 13355901063) (lf 13355901063)) (lf 8265006124671624773784) (lf 113263389532298) (lf 1657386792527724592)) (node (lf 113811198697611) (lf 15906250925) (lf 8855446076609772716176) (lf 139105067245789)) (node (lf 118207768879239) (lf 1482931) (lf 14564384969) (lf 3195211)) (node (lf 121508719763613) (lf 139100905971869) (lf 53332555800657) (lf 117657945423896))) (node (node (node (lf 2885902347) (lf 131956025983066) (lf 2885902347) (lf 2885902347)) (lf 10847144912192706764806) (lf 15906480269) (lf 7718199347)) (node (lf 114910844559501) (lf 1071953480082866318) (lf 1089990970954121427) (lf 3514795)) (node (lf 88520954929301) (lf 100617327796375) (lf 1558295504352788506) (lf 3473761)) (node (lf 88521357582479) (lf 12953460897) (lf 7047274535) (lf 1277980))) (node (node (lf 95117487743115) (lf 7046766601) (lf 1071970524325265550) (lf 16980549875)) (node (lf 14161191059) (lf 132503030849705) (lf 14832803989) (lf 3490079)) (node (lf 32437673615371) (lf 1414163272302936090) (lf 53332555817037) (lf 3342709)) (node (lf 35736342749201) (lf 127008023044231) (lf 1621353597059530792) (lf 1425454)))) (node (node (node (node (lf 9799024774) (lf 138550948364346) (lf 9799024774) (lf 9799024774)) (lf 123705863954577) (lf 15638012041) (lf 138554573168812)) (node (lf 43433863667727) (lf 102266125508746) (lf 132506252353741) (lf 16980599027)) (node (lf 17044108140563) (lf 11289920813158069854226) (lf 1777753) (lf 3473729)) (node (lf 8043492070650799079562) (lf 106115557187741) (lf 139103322218701) (lf 119856431841296))) (node (node (node (lf 22541666230281) (lf 133054732320846) (lf 22541666230281) (lf 22541666230281)) (lf 368681) (lf 7315497035) (lf 132507057856689)) (node (lf 113811198828687) (lf 8707709976289488486540) (lf 63228026216531) (lf 1139548161054703804)) (node (lf 118209782145171) (lf 1548469) (lf 123709622493337) (lf 3490127)) (node (lf 8117288054694580748428) (lf 9298023808194401697948) (lf 1585320401054597152) (lf 1245208))) (node (node (node (lf 13624254603) (lf 131956428636256) (lf 13624254603) (lf 13624254603)) (lf 127005875314855) (lf 1504246261309063238) (lf 134706483585203)) (node (lf 7674566190327676371080) (lf 35737416622121) (lf 1089990970954113170) (lf 3195149)) (node (lf 10268893321) (lf 1499305) (lf 138003542139083) (lf 3178857)) (node (lf 87971601793174) (lf 1745097) (lf 131407277777095) (lf 102265185058846))) (node (node (lf 95118293082253) (lf 1450153) (lf 62128917192783) (lf 139104664576181)) (node (lf 12013756563) (lf 106114751766673) (lf 5973401683) (lf 3211559)) (node (lf 87421711769739) (lf 138001260109979) (lf 68725987057749) (lf 3187075)) (node (lf 35736342732825) (lf 1646665) (lf 15638257865) (lf 113261912113206)))) (node (node (node (node (lf 2617434119) (lf 123158187999296) (lf 2617434119) (lf 2617434119)) (lf 106113677893777) (lf 50033081278475) (lf 16175194319)) (node (lf 87420906365063) (lf 7315365933) (lf 123709085524113) (lf 16846315707)) (node (lf 47832447049751) (lf 102816619585683) (lf 53332287332377) (lf 3178821)) (node (lf 8043618172539877081226) (lf 103916399599773) (lf 139103053652125) (lf 131951059927056))) (node (node (node (lf 110511187370119) (lf 126458199326806) (lf 110511187370119) (lf 110511187370119)) (lf 1417385) (lf 14832738507) (lf 1085498367919587504)) (node (lf 7600842271574581174410) (lf 1360113478899417102) (lf 118211795902611) (lf 2056431)) (node (lf 118209782145159) (lf 16443220149) (lf 15101272217) (lf 3359067)) (node (lf 8117414157133615890572) (lf 1581121) (lf 123709823844512) (lf 100066027552796))) (node (node (node (lf 11476885643) (lf 133056342933606) (lf 11476885643) (lf 11476885643)) (lf 127005338427527) (lf 114912858300615) (lf 133605898215603)) (node (lf 7674638256168252833928) (lf 62126769446957) (lf 14564368595) (lf 3522833)) (node (lf 14563877001) (lf 1482905) (lf 138003407790235) (lf 3244397)) (node (lf 1318945) (lf 12027736550504451858438) (lf 127008828350631) (lf 119857371365406))) (node (node (lf 918820095555379338) (lf 1908905) (lf 53331750395921) (lf 1135041812513849524)) (node (lf 15944596496403) (lf 132504104607913) (lf 5839052823) (lf 3408175)) (node (lf 120407060603027) (lf 1126003273486450842) (lf 105181121517887267174711324) (lf 3416479)) (node (lf 53330676293661) (lf 7047159881) (lf 15638012073) (lf 126456051843126)))) (node (node (node (node (lf 10134610055) (lf 133053792796736) (lf 10134610055) (lf 10134610055)) (lf 123705863905425) (lf 113813212455051) (lf 16040714415)) (node (lf 113810124972175) (lf 11611234445) (lf 8265082710607389065360) (lf 68726792364093)) (node (lf 87421443301511) (lf 837769598330101906) (lf 119311441764505) (lf 3342661)) (node (lf 103914654638235) (lf 139101174472885) (lf 9298167940976811278492) (lf 100065759117336))) (node (node (node (lf 900812294652559497) (lf 138552827412566) (lf 900812294652559497) (lf 900812294652559497)) (lf 1368103) (lf 15906513101) (lf 1990771)) (node (lf 82209907429036952849072136) (lf 131403384971431) (lf 133605361377491) (lf 3293443)) (node (lf 7896026205551422750854) (lf 3691307031) (lf 51133398212635) (lf 3244381)) (node (lf 1288047087694561294) (lf 1441187618913386528) (lf 1884387) (lf 117658213859356))) (node (node (node (lf 1155085) (lf 2064508) (lf 1155085) (lf 1155085)) (lf 1035927981128999046) (lf 1071971074416656582) (lf 1099011914909499570)) (node (lf 82814444134824463330082835) (lf 97318524526737) (lf 14832836821) (lf 3359007)) (node (lf 50029859676187) (lf 1384601) (lf 1126020867820175514) (lf 3482023)) (node (lf 53328528793629) (lf 118210990497927) (lf 1044962122311188646) (lf 131951999451166))) (node (node (lf 43431850270727) (lf 32438747488267) (lf 132505178595533) (lf 843863)) (node (lf 117108525670547) (lf 8855301943827497320616) (lf 119311441649815) (lf 3326259)) (node (lf 102815008776339) (lf 1548349) (lf 123709890977949) (lf 85771570872336)) (node (lf 53330676293649) (lf 14564270279) (lf 68727060930605) (lf 105565599039546))))) (node (node (node (node (node (lf 1138823) (lf 126456320278586) (lf 1138823) (lf 1138823)) (lf 88521357598865) (lf 14027399305) (lf 132507057627309)) (node (lf 43432789794827) (lf 102816082649227) (lf 132506252353743) (lf 2007257)) (node (lf 954862087519248530) (lf 32439284441139) (lf 972895731106496662) (lf 3350935)) (node (lf 120409073868947) (lf 68723839311917) (lf 139103053766813) (lf 105562780467216))) (node (node (node (lf 13356032135) (lf 126457662455886) (lf 13356032135) (lf 13356032135)) (lf 8265006124671624773776) (lf 119860459298954) (lf 1657386792259289136)) (node (lf 96217938911367) (lf 12684992653) (lf 1728595) (lf 139105067180253)) (node (lf 118209782161559) (lf 12685058227) (lf 119311441666201) (lf 3342667)) (node (lf 121506572181645) (lf 139100905906333) (lf 1585320401323098192) (lf 119856968712216))) (node (node (node (lf 9597722763) (lf 138553095848026) (lf 9597722763) (lf 9597722763)) (lf 100617059377319) (lf 8707854109071898132620) (lf 138005152948451)) (node (lf 114910844559497) (lf 1071953480082833550) (lf 981902380739747986) (lf 3547567)) (node (lf 84122774184073) (lf 100617260679318) (lf 121510733439179) (lf 3490145)) (node (lf 87421577519247) (lf 106115489988768) (lf 6912794663) (lf 131951865233436))) (node (node (lf 112709673787531) (lf 11879653543) (lf 1712209) (lf 16443662549)) (node (lf 10403111059) (lf 106114751783057) (lf 16443416725) (lf 3522847)) (node (lf 50029859659787) (lf 103916399648923) (lf 68725987057755) (lf 3252619)) (node (lf 53328528793617) (lf 963883583378350214) (lf 16175145191) (lf 131953073193006)))) (node (node (node (node (lf 2617319431) (lf 113262583201856) (lf 2617319431) (lf 2617319431)) (lf 123708011454623) (lf 8560262142083443769480) (lf 131957301805228)) (node (lf 87420906365067) (lf 102266259726474) (lf 123709085556881) (lf 16980599003)) (node (lf 17044108140551) (lf 102816619602099) (lf 53332287348821) (lf 3506497)) (node (lf 8043618172539944263826) (lf 139101174472891) (lf 123709890863261) (lf 123154966773776))) (node (node (node (lf 40133852274697) (lf 138552290541646) (lf 40133852274697) (lf 40133852274697)) (lf 434217) (lf 7315529805) (lf 132507057660081)) (node (lf 6420178585566483398790) (lf 1433647) (lf 63228026183699) (lf 1139548161054572732)) (node (lf 100615985488007) (lf 1482901) (lf 14564368537) (lf 3539279)) (node (lf 8117414157133615939732) (lf 9298023808194401632412) (lf 123709890961569) (lf 131951596797976))) (node (node (node (lf 10403045515) (lf 138553498501216) (lf 10403045515) (lf 10403045515)) (lf 127004935774343) (lf 1504246261309063182) (lf 138005018599635)) (node (lf 7674638247921714299016) (lf 35737416622097) (lf 7852433491) (lf 3375377)) (node (lf 119307817394325) (lf 1499289) (lf 121510733373595) (lf 3211625)) (node (lf 87971601793166) (lf 1745101) (lf 128108608413863) (lf 105563719991326))) (node (node (lf 112710479126669) (lf 11879653513) (lf 53331750412305) (lf 16980549845)) (node (lf 14161240211) (lf 132504104607917) (lf 5973401671) (lf 3309863)) (node (lf 102815008792731) (lf 138001260044443) (lf 53332555767837) (lf 3219847)) (node (lf 53328528777241) (lf 7047028807) (lf 15638257833) (lf 117659958689846)))) (node (node (node (node (lf 9597689991) (lf 126456722931776) (lf 9597689991) (lf 9597689991)) (lf 123705863938193) (lf 1486230763086635018) (lf 16175194287)) (node (lf 96216999387271) (lf 7315234829) (lf 132505178546321) (lf 16846119099)) (node (lf 87421443301523) (lf 133603213631667) (lf 53332287234073) (lf 3195205)) (node (lf 1286173) (lf 139100906021037) (lf 9298167940976811344076) (lf 138548129792016))) (node (node (node (lf 110511187435657) (lf 1753174) (lf 110511187435657) (lf 110511187435657)) (lf 1482921) (lf 15906480331) (lf 1085498367919390896)) (node (lf 7600842271574581174406) (lf 1360113478899384334) (lf 133605361361107) (lf 2048238)) (node (lf 6715326495144419672198) (lf 1499191) (lf 14564270233) (lf 3391835)) (node (lf 1302559) (lf 1441187618913386528) (lf 123709823778976) (lf 102265050841116))) (node (node (node (lf 13624369291) (lf 138553901154406) (lf 13624369291) (lf 13624369291)) (lf 127005875298439) (lf 131405666967755) (lf 1126034063570518226)) (node (lf 1543675923) (lf 62126769446953) (lf 14832804051) (lf 3424531)) (node (lf 7969714099905612644488) (lf 12953395353) (lf 1126020867820241098) (lf 3309933)) (node (lf 18144022470681) (lf 118211393167559) (lf 131407143297191) (lf 123155906297886))) (node (node (lf 918828891648401546) (lf 15637749897) (lf 62128917192777) (lf 942183)) (node (lf 29138736029715) (lf 132503030800529) (lf 12617969311018801217558) (lf 3457327)) (node (lf 102814874558603) (lf 1126003273486385306) (lf 123709890978005) (lf 3506557)) (node (lf 35736342700049) (lf 5973286921) (lf 1080992019110232232) (lf 1490998)))) (node (node (node (node (lf 11208351879) (lf 138551351017536) (lf 11208351879) (lf 11208351879)) (lf 123708011454617) (lf 120410282221707) (lf 1080995317645164718)) (node (lf 113811198713999) (lf 15906218155) (lf 8855378520966094717072) (lf 1711436585663037532)) (node (lf 100615985504407) (lf 1089971177462849682) (lf 123709622509769) (lf 3162439)) (node (lf 121506840682651) (lf 106115557073053) (lf 9298154428528259072156) (lf 102264782405656))) (node (node (node (lf 1138699) (lf 123159932829786) (lf 1138699) (lf 1138699)) (lf 30239724216359) (lf 14027432077) (lf 7852679251)) (node (lf 114908697059469) (lf 131403384938639) (lf 120410953375891) (lf 3326211)) (node (lf 48929945346057) (lf 12282388647) (lf 1558296054712647754) (lf 3318163)) (node (lf 1288046537603203086) (lf 175926222913568) (lf 1982691) (lf 119857237147676))) (node (node (node (lf 42333143965709) (lf 138554572243056) (lf 42333143965709) (lf 42333143965709)) (lf 1035927981531652230) (lf 936862535504150670) (lf 1126033512673722546)) (node (lf 10134659219) (lf 132503030849709) (lf 16443449557) (lf 3408159)) (node (lf 50031738724379) (lf 864791196094234776) (lf 1126020317460381850) (lf 3506545)) (node (lf 18144022437905) (lf 127008023109831) (lf 1071984270166769830) (lf 138549069316126))) (node (node (lf 25840603766799) (lf 1342104577746755594) (lf 114912858316945) (lf 843831)) (node (lf 99516339658901) (lf 8855301943827497320592) (lf 118211661586583) (lf 3359035)) (node (lf 120407194820755) (lf 35738222026781) (lf 139103053766869) (lf 86871082516496)) (node (lf 88521357631641) (lf 15638012103) (lf 1639371844329504812) (lf 113262180548666))))) (node (node (node (node (node (lf 1204359) (lf 1523770) (lf 1204359) (lf 1204359)) (lf 123705863954585) (lf 15638143177) (lf 139104127393965)) (node (lf 25840603750407) (lf 102266259734699) (lf 123709085573265) (lf 1908953)) (node (lf 954862087519273109) (lf 32439284424723) (lf 118761685827734) (lf 3375425)) (node (lf 120409073868939) (lf 68723839311901) (lf 139103322218709) (lf 113259361976336))) (node (node (node (lf 7305658333200028598407) (lf 1687630) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 8265006124671624741008) (lf 119860593516682) (lf 132507192074449)) (node (lf 113810124955783) (lf 15906349229) (lf 50033618231379) (lf 139104127525053)) (node (lf 100615985488019) (lf 12148170901) (lf 14564384921) (lf 3359055)) (node (lf 121508719730829) (lf 7084401006900703232156) (lf 1585320401323098144) (lf 123155503644696))) (node (node (node (lf 10403029131) (lf 126458870415456) (lf 10403029131) (lf 10403029131)) (lf 96218610196615) (lf 1695823) (lf 138005152948435)) (node (lf 114910844690577) (lf 1071952929991475342) (lf 1089988771796639890) (lf 3178761)) (node (lf 10268893333) (lf 1499317) (lf 138003542139091) (lf 3514795)) (node (lf 720663361889681550) (lf 178126521466952) (lf 131407277777123) (lf 138548935098396))) (node (node (lf 95118293049483) (lf 1384615) (lf 53331750412365) (lf 16443662517)) (node (lf 12013723795) (lf 132504104607919) (lf 9003002018649834406036) (lf 3178789)) (node (lf 50031738740763) (lf 138001394393267) (lf 53332555816989) (lf 3342711)) (node (lf 53330676293663) (lf 1035941177416278150) (lf 132506789404873) (lf 102266795671606)))) (node (node (node (node (lf 4764803079) (lf 117660629778496) (lf 4764803079) (lf 4764803079)) (lf 88521223381137) (lf 1663051) (lf 138554371571884)) (node (lf 96216999387275) (lf 1417261) (lf 132505178579089) (lf 16980598971)) (node (lf 30238650343447) (lf 133602945179827) (lf 53332287348809) (lf 3522881)) (node (lf 8043618172539944263818) (lf 103916399665309) (lf 139103322218653) (lf 126453501706256))) (node (node (node (lf 9740205152083657170950) (lf 119861129461846) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 434221) (lf 7315628109) (lf 132506789224625)) (node (lf 7600770206283894702214) (lf 26941189349391) (lf 120410953392339) (lf 1139548160517701820)) (node (lf 118208171532423) (lf 2007221) (lf 15101272265) (lf 3359063)) (node (lf 8117414157133615939724) (lf 9298010295745849426076) (lf 123709890896033) (lf 138548666662936))) (node (node (node (lf 11476787339) (lf 1884262) (lf 11476787339) (lf 11476787339)) (lf 100617059360903) (lf 1504246261309030414) (lf 138005018599603)) (node (lf 7674638256168252850316) (lf 62126769446959) (lf 6241853525) (lf 3457297)) (node (lf 10805780617) (lf 12953493657) (lf 138003407855819) (lf 3309929)) (node (lf 87971601760398) (lf 14228750536) (lf 131407143526599) (lf 113260301500446))) (node (node (lf 112711552868493) (lf 15637815465) (lf 62127843434513) (lf 16980549813)) (node (lf 14161436819) (lf 132503030833297) (lf 5973401623) (lf 3309867)) (node (lf 120407194837147) (lf 846779546229620890) (lf 68725987057741) (lf 3375485)) (node (lf 35736342732817) (lf 4899528713) (lf 16175145161) (lf 119858981978166)))) (node (node (node (node (lf 10134560903) (lf 1572928) (lf 10134560903) (lf 10134560903)) (lf 123708011454621) (lf 1486237360156401674) (lf 16040911055)) (node (lf 113809185431687) (lf 11879686315) (lf 132506252353681) (lf 1135045111048782010)) (node (lf 100615582834835) (lf 133602945163411) (lf 123709622509781) (lf 3227973)) (node (lf 85837127663781805736280084) (lf 139100906021021) (lf 8265136760400524181660) (lf 85772107743256))) (node (node (node (lf 756688309946753158) (lf 131955757547606) (lf 756688309946753158) (lf 756688309946753158)) (lf 1482925) (lf 13758980237) (lf 1085498367650955440)) (node (lf 1187857) (lf 1360112928808026126) (lf 120410819158163) (lf 3162371)) (node (lf 7895918115861830975622) (lf 3691405351) (lf 8265118743802991411352) (lf 3490139)) (node (lf 1288047087694594070) (lf 175926223011888) (lf 123709555343520) (lf 105563585773596))) (node (node (node (lf 13624500363) (lf 1966192) (lf 13624500363) (lf 13624500363)) (lf 819750800968704134) (lf 114912858267791) (lf 1126034063570518194)) (node (lf 1812127763) (lf 62126769446929) (lf 16443416787) (lf 3522841)) (node (lf 1269787) (lf 1581225) (lf 990912328639266970) (lf 3375473)) (node (lf 18144022470673) (lf 127007486189767) (lf 1071984270166999238) (lf 126454441230366))) (node (node (lf 1171471) (lf 1400875) (lf 62128917192721) (lf 942167)) (node (lf 29139004497941) (lf 132504104607889) (lf 119311441748167) (lf 3506479)) (node (lf 120407060603019) (lf 9224218816401005428890) (lf 123709890977997) (lf 3383707)) (node (lf 53328528744465) (lf 7047028745) (lf 1941613) (lf 131953610063926)))) (node (node (node (node (lf 13355835527) (lf 117661569302606) (lf 13355835527) (lf 13355835527)) (lf 123708011454609) (lf 120410416439435) (lf 1974385)) (node (lf 96217938911371) (lf 12685025453) (lf 8855446076609906966672) (lf 1711436585662906428)) (node (lf 118208171548823) (lf 1089973376486105234) (lf 15101272279) (lf 3211591)) (node (lf 121508719730843) (lf 139101174472877) (lf 9298167940976408625308) (lf 105563317338136))) (node (node (node (lf 1812045835) (lf 126458467762266) (lf 1812045835) (lf 1812045835)) (lf 30239724199943) (lf 15906611405) (lf 7852679219)) (node (lf 88520417992841) (lf 792729753094504590) (lf 133605092909203) (lf 3350935)) (node (lf 10330573015638421454868) (lf 12282388631) (lf 1558296054712647706) (lf 3375457)) (node (lf 88521357615255) (lf 12953559217) (lf 1892455) (lf 123155772080156))) (node (node (lf 9887797121271134789642) (lf 2751782921) (lf 1071971074416656526) (lf 2007157)) (node (lf 10403094675) (lf 106114751783081) (lf 14564368533) (lf 3440927)) (node (lf 32437673615379) (lf 1531963) (lf 1810525) (lf 3539313)) (node (lf 35736342749209) (lf 118211393151111) (lf 1071983720075411622) (lf 105564793733166))) (node (node (lf 43432789811215) (lf 102816082665643) (lf 123709085573321) (lf 712759)) (node (lf 117108525703317) (lf 8855301943827497287824) (lf 118761685926086) (lf 3391803)) (node (lf 102815008776331) (lf 68723839311931) (lf 121510733455517) (lf 95667175669776)) (node (lf 88521357631633) (lf 13490512009) (lf 1639378441399271468) (lf 117660227125306))))) (node (node (node (node (node (lf 1204363) (lf 131953878499386) (lf 1204363) (lf 1204363)) (lf 106113677910161) (lf 14564270217) (lf 138554573168844)) (node (lf 43432789794823) (lf 95669055742090) (lf 132505178595473) (lf 16376463576)) (node (lf 1237015) (lf 63225878437907) (lf 118211594469526) (lf 3408193)) (node (lf 6862900449933387776138) (lf 106115557187757) (lf 123709890928797) (lf 117657408552976))) (node (node (node (lf 13745036271623) (lf 131955220676686) (lf 13745036271623) (lf 13745036271623)) (lf 8265006124671490523280) (lf 1679437) (lf 132507057856721)) (node (lf 113811198697607) (lf 15906218125) (lf 63228026200147) (lf 1139548161054703836)) (node (lf 118208171532435) (lf 16443154611) (lf 15101272277) (lf 3457359)) (node (lf 6936696433977169445004) (lf 9298023808194401697964) (lf 1585320401323032608) (lf 126454038577176))) (node (node (node (lf 11476770955) (lf 1835104) (lf 11476770955) (lf 11476770955)) (lf 127005338443943) (lf 44535523139599) (lf 134706483716307)) (node (lf 6493974569610265067656) (lf 1450033) (lf 1089990970819895442) (lf 3178765)) (node (lf 10805780631) (lf 1581239) (lf 121510733439131) (lf 3539297)) (node (lf 720663361889681550) (lf 1679561) (lf 128108608643271) (lf 100066161770526))) (node (node (lf 112710479093899) (lf 15637749927) (lf 53331750412361) (lf 139104664576213)) (node (lf 14161207443) (lf 132503030849681) (lf 1761367) (lf 3326245)) (node (lf 87421711769747) (lf 102816351084699) (lf 68725718605853) (lf 3449251)) (node (lf 18143888220177) (lf 1035945575462789254) (lf 132506789404841) (lf 105565330604086)))) (node (node (node (node (lf 1543626759) (lf 119859653066816) (lf 1543626759) (lf 1543626759)) (lf 123705863938201) (lf 50033081294923) (lf 16175194343)) (node (lf 113809185431691) (lf 7315234859) (lf 132506252353737) (lf 16846315739)) (node (lf 47830836387863) (lf 133603213615283) (lf 53332287348761) (lf 3547567)) (node (lf 8043618171440365453450) (lf 139100906021045) (lf 139103053717661) (lf 1179664))) (node (node (node (lf 84122371432583) (lf 123159664394326) (lf 84122371432583) (lf 84122371432583)) (lf 160532187676712) (lf 14027432139) (lf 1085498367919587536)) (node (lf 7600842263877932630150) (lf 1360113478899417126) (lf 133605092925651) (lf 1139544861982818492)) (node (lf 118209782210711) (lf 12685058197) (lf 123709622395033) (lf 3539287)) (node (lf 8117414155484147122316) (lf 9298023808193998979228) (lf 123709823844560) (lf 86871887822876))) (node (node (node (lf 13624270987) (lf 131956831289446) (lf 13624270987) (lf 13624270987)) (lf 127005875364007) (lf 1504245711217672206) (lf 138005018468531)) (node (lf 7674638256168252850312) (lf 62125695688721) (lf 7852466261) (lf 3490065)) (node (lf 14563942553) (lf 1581237) (lf 120410684874907) (lf 3342697)) (node (lf 87421510402190) (lf 1630279) (lf 131407143526567) (lf 117658348077086))) (node (node (lf 112711552966797) (lf 1384585) (lf 62128917192781) (lf 16443416757)) (node (lf 7748434236364146507923) (lf 106114751733905) (lf 5839151127) (lf 3359023)) (node (lf 102814874558611) (lf 1126003273486450858) (lf 68725987057693) (lf 3391869)) (node (lf 53328528777233) (lf 5973352521) (lf 16175145129) (lf 123157516910646)))) (node (node (node (node (lf 13355786375) (lf 131954281152576) (lf 13355786375) (lf 13355786375)) (lf 106113677861009) (lf 120410416455883) (lf 16040911023)) (node (lf 96217938927759) (lf 12684992683) (lf 8855446076609906966728) (lf 2072701)) (node (lf 118207768879251) (lf 133603213598867) (lf 14564384981) (lf 3293509)) (node (lf 85837127663781805736280076) (lf 106115557138589) (lf 9298167940976811344028) (lf 86871619387416))) (node (node (node (lf 900812294652502150) (lf 133055269191766) (lf 900812294652502150) (lf 900812294652502150)) (lf 12081004712) (lf 14832771277) (lf 1085497268139327664)) (node (lf 82209907429036952849072140) (lf 97318524477583) (lf 133604958691475) (lf 3187075)) (node (lf 7896026202252887867526) (lf 3691405335) (lf 1794139) (lf 3539291)) (node (lf 1288047087694594062) (lf 175926223011872) (lf 1013430876934635680) (lf 113260167282716))) (node (node (node (lf 7453250302387237781643) (lf 1982578) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 1035923583082487942) (lf 113813078204559) (lf 1126034063570387122)) (node (lf 5570453523) (lf 106114751783085) (lf 14295916693) (lf 3391773)) (node (lf 32437673631771) (lf 1581209) (lf 1126020867820241050) (lf 3457393)) (node (lf 35736342749213) (lf 127008023060679) (lf 1071984270166999206) (lf 1294366))) (node (node (lf 17043571204107) (lf 32438747504683) (lf 123709085573325) (lf 942135)) (node (lf 46731190542357) (lf 7084346957107568115856) (lf 119311441748119) (lf 3522863)) (node (lf 120409073885339) (lf 1126002723126591642) (lf 139103322218715) (lf 83572547584016)) (node (lf 53330676293657) (lf 14027399367) (lf 68727060930637) (lf 138550679928886)))) (node (node (node (node (lf 11208417415) (lf 119860592590926) (lf 11208417415) (lf 11208417415)) (lf 7084274890716363292816) (lf 119860593524939) (lf 1657386792527921232)) (node (lf 113810124955787) (lf 11879686285) (lf 8855446076609906933904) (lf 1711436585126035516)) (node (lf 100615582834823) (lf 7852171315) (lf 123709622509721) (lf 3162443)) (node (lf 103914654638229) (lf 139101174472861) (lf 1843297) (lf 113259898847256))) (node (node (node (lf 5033287691) (lf 1785946) (lf 5033287691) (lf 5033287691)) (lf 56628540203047) (lf 14832738445) (lf 64329148424243)) (node (lf 114909770817677) (lf 1071953480082866342) (lf 133605361344659) (lf 3482023)) (node (lf 10330573015638421454856) (lf 12282290327) (lf 1558296054712582170) (lf 3408225)) (node (lf 88521357615247) (lf 12953559201) (lf 7047274567) (lf 126454307012636))) (node (node (lf 86321394720907) (lf 7046766631) (lf 1071971074416623758) (lf 1675403390463148084)) (node (lf 12013707411) (lf 97318524493969) (lf 16443482325) (lf 3473695)) (node (lf 50029859659795) (lf 1414163272303001626) (lf 53332555817045) (lf 3309941)) (node (lf 53328528793625) (lf 127007486173319) (lf 1908841) (lf 123156980039726))) (node (node (lf 43433863553039) (lf 96218878664843) (lf 132505178595529) (lf 1684408939645157430)) (node (lf 810733705035423890) (lf 8855301943827363070096) (lf 972895731106496662) (lf 3506491)) (node (lf 120407194820747) (lf 68723570860061) (lf 139103053766861) (lf 100065222246416)) (node (lf 106113677910173) (lf 14564335817) (lf 139104396091597) (lf 119859250413626))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1f7e3c582cf0fbd 0x217616782d50fb9 0x21743be82cd0f05 0x21761ff83cc8efb) (w 0x217e23083f708b9 0x1c14430c7750db1 0x1c12432c1b510c7 0x218c1dc48678eea)) (q (w 0x26c23d845c90d3 0x1c36361870c90d7 0x1b841dd86c10e15 0x21be0b2880090db) (w 0x1bba438c5230799 0x7942d448738eea 0x20f40b2880290eb 0x21e6430873c90ef))) (q (q (w 0x1dd437d487b8372 0x213c23a878c8df7 0x1f6423a877a90fb 0x1bbe43386ee90ff) (w 0x22440c01908bd 0x10bc42e4883809e 0x1d52443c45f110b 0x12041e648898eea)) (q (w 0x10641e6488b88f6 0x223e0298008911b 0x1d42448c6c30dc5 0xf142fe87150ec6) (w 0x1b3e3a286ce8bfb 0x9d41b947518eb6 0x225616683ba9127 0x225e42085650f85)))) (q (q (q (w 0x226637987590dbd 0x16a244dc37b0f85 0x141244ec47503ea 0x5940db489f8242) (w 0x1182451c1e51143 0x7843c54887910e 0x1c141dd48a583ca 0x22a618b8008914f)) (q (w 0x73a455c2090399 0xdf41da48ad825e 0x18d421c8630915f 0xffc28248b18d62) (w 0x11e41e648b387ee 0x6da45ac3f707ca 0xc8418c48b79132 0xa5c14d86a89173))) (q (q (w 0x22f637d87049177 0x221245fc20b0399 0x16c42d9888589a2 0x175a460c5590aae) (w 0x198432b48c3849e 0xee443181b8918b 0x232629785b4918f 0x732465c2830011)) (q (w 0x4740e448cd823a 0x234605481ca919f 0x1d0a469c353046d 0x235e38588d58e8a) (w 0x1d6439348d98b4e 0x236e24785b48e4f 0x1ca637a87450e51 0x169a46ec399046d))))) (q (q (q (q (w 0x1dc438348df90f2 0x5d400448e18ede 0x5cc00448e382e2 0x1cc2473c16f11cb) (w 0x23ae39e88e98eea 0x1bf2476c6c10dfd 0x23be36d86fd8ee2 0x1ffa476c8ed0e69)) (q (w 0x1db2471c8e711c6 0x23641dc48f191d2 0x59c0b4800891e7 0xf1435e871891eb) (w 0x11f41e648f78dce 0x23ee1ed845891f3 0x2247cc57511f1 0x16141e648fd8976))) (q (q (w 0xa841e148ff8b12 0x15fc20b85589203 0x146443849038d16 0x1adc38f841290e3) (w 0x13f2482c3c50e22 0x1afc37949078972 0x242638482b30de7 0x62a485c09f0011)) (q (w 0x1f720c5c18d000e 0xf320c6c80b0c32 0x18541f347dd88ee 0x14bc29487dc921b) (w 0x22487c5b10b66 0x244e0bd891182fe 0x1cb248ac30106bd 0x222436c472d8eea)))) (q (q (q (w 0x188c361875c8db3 0x203433e87e6922f 0x205446387d69233 0x247636186f69237) (w 0x1fda48fc2d70785 0x93c1a149218cfa 0x24962bf83cc9247 0x1dba493c72d0e79)) (q (w 0x1b04370476f8ee2 0x24ae04f81ca9253 0xb5c11b492d82fa 0x24be05482c085af) (w 0x1b8415986c10de9 0x1b8638883c48d83 0x1af611786bd0dcd 0x1b9e0be81790011))) (q (q (w 0x722498c09d0395 0x24d60bc89338226 0xdda16bc2dd05ad 0x1a4418d42dd809a) (w 0x1cf249bc37306da 0x169c49cc2b310e6 0x24f646b83b89277 0x73a49fc4310841)) (q (w 0x250e0be8941813a 0x20624a2c0a9039d 0x1aca40cc80d0cea 0x107400449478c32) (w 0x252e33086549293 0x1aca4a6c3110011 0x24241dc494f8d16 0x254e0bd81c892a3)))))) (q (q (q (q (q (w 0x1c924aac0e71291 0x255e39e87758eea 0x1dc43994959889a 0x2576330868692b7) (w 0x11344afc7270dbd 0x91c2f385da92c3 0x259617583c292c7 0x117c22c804f0155)) (q (w 0x15d40c5805692cf 0x10742a949698862 0x93c30b85da92d7 0x25be12782c492db) (w 0x117c22e83e700aa 0x1f124b8c0a10c32 0x1efa4b9c37d06f6 0x6e24bac80306f6))) (q (q (w 0x56441d497790da 0xa0c16049798f7a 0x6e24bec0a112f7 0x6ba4bfc2b31132) (w 0x14024c0c5910746 0x19cc41b49838962 0x55c3df48378cf2 0x18d24c2c8030faa)) (q (w 0x12824c3c3ff080a 0x117c23083ff085e 0x262e35f87569313 0x1ef442585671075) (w 0xf241e584a0931b 0x26461ef845e931f 0xeea4c9c2cb0775 0x3a418d49959212)))) (q (q (q (w 0x108a4cbc36f06e6 0x10e43064999885e 0x7224cdc6350c62 0x267e08e899d83f6) (w 0x24fe2ab893f0ab5 0x224d0c26905ed 0x23841db49a3814a 0x269e052890a934b)) (q (w 0x102a4d4c1670391 0xca41d649ab84e2 0x26b60938008875b 0x4b448849af825a) (w 0xca41b8491181c6 0x1c141db49b18642 0xedc45e835e9367 0x26de1348236936b))) (q (q (w 0xdc41bb8297050d 0x26ee3b486b49373 0x1b9611780010dca 0xee24dec0a90fc1) (w 0x24dfc2b10dde 0xf9a35ac6b70d6a 0x49400446b787ee 0x117a4e1c12b1383)) (q (w 0x1adc22e49c58042 0xa5414446b788c2 0xf324e3c2c50586 0x1b0c38049c988fe) (w 0x1c0637d876c8d87 0x1c924e5c0a50399 0x1afc38447259112 0x15ec49246bf8eae))))) (q (q (q (q (w 0x1e2a444c5530eaf 0xa74160492580f6 0x98c16049cd852e 0x274616087e0939f) (w 0x1c7a315c62b0c15 0x82c0e4471f8ed2 0x16d42b988f893a7 0x120c2d748f98b62)) (q (w 0x275e051800893ab 0x1e424ecc38b0d55 0xb343f1c7e30596 0x1df43f149db8556) (w 0x186430a825a8fc7 0xf4c28a83cc93bb 0xf924efc5070a02 0x2786283850107f2))) (q (q (w 0x14124f1c0eb0011 0x279e28d89e587a6 0x27a634784b90ab5 0x27ae30a83db08c1) (w 0xf3247dc61511f5 0x15d41e649ed87a6 0x7c011850693df 0x27ce26c83cc93e3)) (q (w 0x27d621b88b30a02 0x9624fbc3d308b1 0x8d417f49f9939e 0x2216442850493f7) (w 0x27f628a851b0799 0x141a4ffc29d0749 0x8042d94a0187ba 0x281629683cc9407)))) (q (q (q (w 0xf32503c3010685 0xcb43384a0989a6 0x1340044a0b8d0e 0x27be2b989ee941b) (w 0x283e35582a50c15 0x8c417d4a118d4e 0x9a41ad42fb85fa 0x284e190835a85fb)) (q (w 0x285634382710be5 0x9fc50bc26905fd 0x1f7250cc2c3058a 0xa9448047dd88fa) (w 0x186405484609203 0x184424184589437 0x1bde48b86f6943b 0xd0c48bc26504ad))) (q (q (w 0x288619483c2943f 0x33417780370191 0x26ec3884a238116 0x9c388c3c50002) (w 0x4fc07b80f10056 0x16e24ddc1e7027a 0xc143724a258c2e 0x134c2d843038606)) (q (w 0xf32372c501060b 0x22c0e54a27891e 0x28ae1cd81b09453 0x16c2516c3130685) (w 0x22fa517c5b5086e 0x2245fc1cb01c6 0xc4c1bb4a318032 0xe1c1b94a338d62))))))) (q (q (q (q (q (q (w 0x8ba51bc6b1146b 0x183c2dc422f91ee 0x16cc1ff85b091ef 0x28ee1bc86ac9473) (w 0x28f604582090395 0x169251fc3f907c5 0xf2c2cc4a41927a 0x11d42d445978b2e)) (q (w 0x290e02984608b33 0x14023adc7450eb5 0x21c444f4a458972 0x291e26f8652913f) (w 0x1a1a49ac2051269 0x1a1a2f8c5f10a42 0xfe42804a4984e2 0x10fc0654a4b8a0e))) (q (q (w 0xb8c1604a4d886e 0x8be149822e949f 0xa4e0da88790b49 0x29462ad84310aad) (w 0x196a529c10f0369 0x1b6a52ac6910626 0x122c2d94a578ee2 0x10443884a59843a)) (q (w 0xfdc2ed4711881e 0x14742804a5b8802 0x154c029842094bb 0xe141db4a5f8aae) (w 0x16c4109849a94c3 0x298e1e583c90b5e 0xdc2532c43d0c19 0x255c2d14a678302)))) (q (q (q (w 0xda534c4690896 0x5e137801707fa 0x6d2535c5e30c69 0x295c3994a6d82ca) (w 0x59429f8a6d0e67 0x14bc29483cc94af 0x28162938a0494df 0x2992513c489144d)) (q (w 0x29c631a862f0542 0x24539c27f046d 0x16a253ac251048e 0x29e60db8a7790f2) (w 0x6d253dc07d08d6 0x1a443594a7d82ae 0x1ddc0ea879494ff 0x2a0e34486a69503))) (q (q (w 0x3440668013006d 0x2a1e1ed8506950b 0xb12544c5630a7d 0x2a2e30c89cf939e) (w 0x2a36029804b08b9 0x14f4547c8eb0b49 0x1aec38187229523 0x1d0a209c0010826)) (q (w 0xc4c32a47238eb6 0x1d6e0b681ca8e87 0x187a549ca770369 0x179c2eb461f88d2) (w 0x81c0e24a958492 0x1c641e241c58116 0x2a5e470869e8e33 0x6d254cc6270d0d))))) (q (q (q (q (w 0x84280487990f2 0x7422c4a9b89fa 0xdfc1af4a9d88ba 0x2a6c1f284fc953f) (w 0x116454e83e69543 0x2a9623486209547 0x16ba553c51d1429 0x23ac2d34aa98a3a)) (q (w 0x10f421c85ae9557 0x17ac13285d6955b 0x2ac612485d6955f 0x2ace332830d0ca9) (w 0xf8a38ac7150789 0x2ad62ea85d70046 0x1a1a55bc3df0bb9 0x6c22f4ab98bc6))) (q (q (w 0x2af626a86869577 0x17ca55fc6611505 0xc3432b4ac184ce 0xd2c29a4ac38cca) (w 0x2b1e0b2853e958b 0x28ba38bc7170789 0x14745504ac98416 0x2b3604880089597)) (q (w 0x1c3c08386e30371 0x112c4ab85a68dc7 0x1cd63a2873492af 0x1cc23a2c1850ab5) (w 0x1614541473190ce 0x2a0e0aa853c90cf 0x18ba567c3db09f9 0x12c0e64ad18bc6)))) (q (q (q (w 0x1f40db4ad38392 0x2b5e1e7844c95ab 0x258603e8961036d 0x26021d8c3b10fc5) (w 0x18644be47e380de 0x21ae30c886a92fb 0x25a24c0c58714c5 0x27450c49698b16)) (q (w 0x1ae635c80009433 0x362000c6bb0001 0x1c4c1e240d98da6 0x19fe3b2867e878b) (w 0x36235dc7710dad 0x1d6436640d98ece 0x1b4638786d08d9b 0x1c6a369c70f0da9))) (q (q (w 0x1dac36446d58ed2 0x1b5e3b587208d93 0x1c521e2c76b0789 0x1cec35c470f8ec6) (w 0x1c4e39d87168d73 0x237cc7030df1 0x10e431540018e06 0x1c0e21f89688c57)) (q (w 0x29ea38ac00312e1 0x56c54f471783c6 0x1c8619e88b88e37 0xeda39dc01d07c9) (w 0x10f4319475986f6 0x4da3b2c3c10ec7 0x14414347678032 0x140738a1e8ed3)))))) (q (q (q (q (q (w 0x1c07589b88ed7 0x25a635f86208ee3 0x291a4b8c4171545 0x135432d4a4789a6) (w 0x257c0db4a638caa 0x2a7e30786b294f7 0x116456cc04f0845 0xa843064adb88be)) (q (w 0x219a56ec62f0c6a 0xe0c35e4867941e 0x283e3318ab88707 0xee256fc39b0785) (w 0x1882570c37d0d7e 0x2a5c1dc4ae39316 0x2b9e07384c295cb 0x402574c0ed0985))) (q (q (w 0x6a40d680db065e 0x84c2d94aeb8392 0xa1a576c58b0916 0x25a41dc4aef809a) (w 0x2bc6175823692d3 0xc04579c4a30cad 0x29ee53d844a95eb 0x29c257bc005031d)) (q (w 0xb1c5724af98bc6 0x178c31786350bea 0x2bee098800895cb 0xf840044afd8252) (w 0x12e4217855295ff 0x2c062ba868f1552 0x283a581c3e10a0d 0x1dbc34e4b058a4e)))) (q (q (q (w 0x2c262558710960f 0x8da585c8f10a79 0x2c3e1a78b0d86aa 0x18ca588c7330a79) (w 0x2c4e163869f0bea 0xdfc0ad8b0b0d39 0xc1f3845e9617 0x2a8c2118b15809e)) (q (w 0x2c6643183b6962f 0x14124d3c125134d 0x6c0044b1b820e 0x2c7e1788236963b) (w 0x1d4a590c7130e99 0x7322fdc5fb0e26 0x81446647538122 0x2c2e2b38b0a919b))) (q (q (w 0x2af21cbc397046d 0x1a72312ca5f0c4a 0x190431d871b0e02 0x19ac508463b8ace) (w 0x1c0633586a68c83 0x140255ec5e31569 0x1afc3114b238946 0x159c29e4b258776)) (q (w 0x3b43b54b2782b2 0x6b406e81008ed7 0x7428340dd8362 0x2cae0f88a409653) (w 0x1402596c2390bad 0x16441e64b2f823a 0x1cec0e64b318b1e 0xbb411b473b8a0a))))) (q (q (q (q (w 0xeda59ac2f31667 0x39c2634b3783ee 0x175259cc50509fa 0x2cee1eb860f0bca) (w 0x18c259ec3d70ba9 0x194a59fc6330802 0x2d063448667095e 0x19525a1c1230a09)) (q (w 0x179456e4b458cd2 0x10822f2c60f078e 0x39c0044b478866 0xbbe17782369693) (w 0x15c638787390ae1 0x1134224803f0829 0x10d621a80c8807f 0x1d3a224c1311605))) (q (q (w 0xf5c27e470f8d7a 0x1d3e46b85a48e73 0x2c0e2ee83fb0bad 0x2d2e1bb8393050d) (w 0xdca519ca3314fd 0xdec5954b4d8716 0x2d3e1f085049657 0xddc1b983230635)) (q (w 0x2d4e46f81b496a3 0x16ca5aac265046d 0x3b43b84b57944e 0x2d5c28a85b08ee3) (w 0xf241fb8b3896b3 0xf241eb8b3896b7 0x1086210855896bb 0x297c262800701d6)))) (q (q (q (w 0x2d861948b5496bf 0x6d25b1c393046d 0x15f41e64b119622 0x1c341db4b658b02) (w 0x2da62d38b678e8e 0x2b965728b6b88c6 0x1b825b6c12d169d 0x141201fc03f0e3e)) (q (w 0x2c842f0471f87b2 0x2dc6011825496df 0x17525b9c5ff0d4d 0xc725b8c5d716e2) (w 0x94c5bac3430642 0x183c57c4b778256 0xf5c290850495f3 0x141403a8ad696f3))) (q (q (w 0x17b41e64ad7839e 0x148428b83cc96f7 0x2dfe2f485d496fb 0x2d3a59ec5e91679) (w 0x142c2d14b818262 0xfe455a4b838ad2 0x14ac1e64b858baa 0x137c50545338a66)) (q (w 0x2e262f18ab9170f 0x217626c843710b9 0x2e2e1e485ed1415 0x6e25c6c329046d) (w 0xeda09dc0b90276 0x5c42ab4b8f86fa 0x2e4e1be83b89723 0x7c132833f04a9)))))))) (q (q (q (q (q (q (q (w 0xf5c5cac5050bb2 0xf242008a0a972f 0x2e6e18883429733 0x8da5cec349046d) (w 0x10c45544b9f8cda 0x2b843114ba1885e 0x17cc119867095c3 0x2e961d182369747)) (q (w 0x129c5844ba78742 0x2c261be8a40894f 0x1a725d4c6830ca9 0xbb431b49a5934a) (w 0x2b925d6c6031757 0xffc2f24baf86fa 0x2ec615286aa8bcb 0x154a5d9c10d0369))) (q (q (w 0x2afa5dac43d0866 0x2ed45be4bb78afe 0xf325dcc68f0972 0xc4c1b84bbb886e) (w 0x19941878656977b 0x2df45dc8bb6977f 0x1aa41ca8594976f 0x2ee63448661157e)) (q (w 0x2f061e685ff157d 0x2ba63298ae90ca9 0x2645e1c1fd0395 0x18541ed85d4978b) (w 0x11641fc8aa2978f 0x2f2e2dd85dc9793 0x22061ee88810a09 0x2f361e4866b1429)))) (q (q (q (w 0x2545e7c08f0011 0x17bc2f1825697a3 0x2f5633583cc97a7 0xf32320c6410799) (w 0x1c0634587570e02 0x18825ebc0e506e1 0x2d942ac4bd98e46 0xf241e98b3897b7)) (q (w 0x2f7e026845c97bb 0x1c725f0c129150d 0xe7446e471d878a 0x2f8e1e4859491bb) (w 0x1af616882d30d79 0x9525f2c1110371 0x1d7c32f4be78036 0x10c44f9475f8e26))) (q (q (w 0x2fae094850097d3 0x198c3294bed897a 0x18ba5f8c4af17df 0x178c47d8bf38866) (w 0x27225fac4790c22 0x17b456e49c988f2 0x2fde30883cd08fe 0x14024fbc47f13ed)) (q (w 0x9a431a4bf9897a 0x23ec56c845e97f7 0x14c0e54ad987b6 0xc625ffc46117fb) (w 0x2fcc56e4c018646 0x2b6c1fd8adc97e7 0x11fc1e386110d1e 0x30162188a089807))))) (q (q (q (q (w 0x16a2603c3010ca9 0x115c2aa4c098e46 0x94c55b44578a0e 0x1a3c25f8b90956f) (w 0x94c1ef85da9723 0x303626884c69817 0xf6c28280e7159d 0x3ac0718a86981f)) (q (w 0x304e30082369823 0x2dfe30a83d516fd 0xf3260ac26304a9 0x1c8c3114c178872) (w 0x306e23a85991833 0x30761e383f915b5 0x13f260fc1250391 0x1aca610c4b907a6))) (q (q (w 0x184460e4c238d1a 0x16cc29688fe983b 0xbac58f4c258b6a 0xf3421e862e963f) (w 0x30a63008b0e984f 0x2812615c5e30ba9 0x1a3c5054c2d88ee 0x30c630d86b2985f)) (q (w 0x19c2619c2a10d51 0x2f642cc4c3589b6 0x46c0e64bd988ea 0x30e604c81cc986f) (w 0x14f261dc295050d 0x7c5a44c3d82b6 0x30fe1ee85049693 0x2c22620c08b0011)))) (q (q (q (w 0x15bc5204b098ac6 0x1d1c2d34c43870a 0x158c46c8b92988b 0x312617182c2988f) (w 0x312e230847b0845 0x221a626c37f0d3d 0x28041ee850509a2 0x2a5e54b8b92989f)) (q (w 0x8da377c6ef0561 0x314e1c88c51871a 0x31560ae81610001 0x315e2c585870799) (w 0x1a4454f4c598b5e 0x2cae2b28b2a98b7 0x305262ec17706e5 0x2a4260ac01b056e))) (q (q (w 0x13443294c5f8aca 0xe541b944db89b6 0x7e41658c4698c3 0x319616d82c098c7) (w 0x130a633c0a108c1 0x9641624c6989a2 0x3ac2a94c6b9516 0x8040e54c6d8ab2)) (q (w 0x117a638c16b18df 0x13445734c738152 0x1694475853a95cf 0x39400c8a0c98eb) (w 0x7240e5837106e6 0x31de24285b2941b 0x2b7a1cbc39b072d 0xc5c1b84adf85d2)))))) (q (q (q (q (q (w 0x9cc2048a8498f3 0x99c12c4c7b81a2 0xc3c332865498fb 0x73400e850498ff) (w 0xdcc074836e9903 0x321614e86329907 0x1ca643c6a514c9 0x1ce0d481ab0546)) (q (w 0x22644c159036d 0xe2645c0e30096 0x1eba0a8c15104de 0x1a2c4444c8d83de) (w 0xf7404a845a9113 0xf7404a845e991f 0x1a2c3ab85569923 0x3256347865a9927))) (q (q (w 0x118442e804b0aa9 0x1a1a64bc41d08b2 0x2e8c50a4b87970e 0x29c0044ba39416) (w 0x17d43104c998142 0x13f45a485049937 0x1d163498744993b 0x73a37bc6f70565)) (q (w 0xeba64fc12702f6 0x1412650c29d0646 0x3940044ca3981a 0x15642698bba994b) (w 0x266422f4bbb8ab6 0x8da653ca1b1333 0xf041134ca98536 0x32b602889c69957)))) (q (q (q (w 0x254a442c88508bd 0x12ec4f04953824e 0x32c625c865a995f 0x12e432983270cb5) (w 0x32cc18c865a9967 0x9344e34cb58972 0x32e64b98804996f 0x31aa655c14f1955)) (q (w 0x117c22e83db00aa 0x27c5ff4cbb8c32 0x1774133825497ff 0x7b41dc4cbd8baa) (w 0x13442824cbf86f6 0x1e2a660c3dd1402 0xb341658849090e 0x264630a89909987))) (q (q (w 0x1772662c1270391 0xfdc5dd4cc787b6 0x72a664c46108ba 0xf5c1e64ccb82fe) (w 0x333e1ed8cbc999b 0x2dd265ac68f1969 0x328c2834cd1922e 0x335634486b299a7)) (q (w 0x1aac354843d0b29 0x336632a836319af 0x128266dc2070f1d 0x22145434cdd886e) (w 0x176a442c3db13d6 0x27941e64cdf87b6 0x338614a828493cb 0x338e20283fb0a09))))) (q (q (q (q (w 0x292419483bf06b5 0xa6c1538056877f 0x339e1db881499cb 0x33a6668801b16e9) (w 0x1772675c04d0515 0xdca676c01b003a 0x240c1e64cef8d26 0x12c426c850099e3)) (q (w 0x33d61658b9299e7 0x15625a5cb4b06e1 0x33de3a284c509a6 0x33e60018007026d) (w 0x131267dc9c3039d 0x16e432a4cfd89a6 0x340630886b299ff 0x117a681c23f1089))) (q (q (w 0x184423f8add07f6 0x341e2f185d69a0b 0x16c42da85870fb9 0x342e05289909a13) (w 0x1182686c6050d59 0xa9411b4d0f8846 0x344e61685b29a23 0x16ea68ac4310845)) (q (w 0xfec1f34d178c72 0x346e1fc83e69a33 0x347634686610e85 0x1dea68fc5ed0c5d) (w 0x1e12690c07f0112 0x348669087cd00f6 0x1fba691c46d0c45 0xb344bb4d039a06)))) (q (q (q (w 0x349e1c287bc9a4b 0x20443e581e30f05 0x1f340ab87b69a53 0x55c3e14d2b8ff6) (w 0x1692696c8070fb2 0x4344bb4d2f8ade 0x1fb433e882c9a63 0x202c04487ca9a67)) (q (w 0x60434983769a6b 0x46405181cc9a6f 0xaf430b82589a73 0x12c58e42598582) (w 0x275a58ec2c1057e 0x9f411b4d3b813a 0xa040be83729a7b 0x151c26984c69a7f))) (q (q (w 0x93408f83429a83 0x351630982be9a87 0x184c161827f13ad 0xf8a4ebc2db1a8a) (w 0xca41b74d479606 0x9a413282be9a93 0x353610187529a97 0x130a656ccad0589)) (q (w 0xc40a94d4f89a6 0x354607483428063 0x354e13e89cd06e5 0x15626aac5bb0bb1) (w 0xd6411b4d578d26 0x35261908d489ab3 0x356e13482650579 0x35762358475104d))))))) (q (q (q (q (q (q (w 0x357e2b185650f89 0x89a6b0c27d0fc1 0x289c31a4d638a3a 0x9429081509acb) (w 0x1a0c32941518a0a 0x28c4e34d678a02 0x15943d94d698012 0x1dd42254d6b9002)) (q (w 0x35be0b38cc49adb 0x9626b8c4bd13c1 0x5e46624d739ab6 0x35d616c8236998b) (w 0x73a6bbc391046d 0xd0a6bcc12d0146 0x1a145e34d7b849a 0x2b326bfcc0f1afb))) (q (q (w 0x6046774acd8116 0x360600e800899df 0x73a6c1c01d039d 0x4b46c14d85815e) (w 0x31e63488c789b07 0x357c3dd856f1085 0x334e3488cd29abf 0x361e2d88a2f0b35)) (q (w 0x8da6c4c32106d9 0x36361348d8b852a 0x24da6c7c6610d51 0xb1249bc36d01ca) (w 0x182a1b5c6b306d6 0x364635586a9087a 0x2bca4d8c9b116a9 0xf242cd4af38cba)))) (q (q (q (w 0x357c4c64b55878e 0x357e5aa8a38931b 0x4ca6c9c68d1b21 0x226cac5011536) (w 0xaf26cbc093011a 0x12441e640938126 0xb6c11b4d998916 0x23fc3ab85949b37)) (q (w 0x367626f8b31086e 0x2e1f9800b0059 0xb624e83c7093d 0x169a24ec3cb0931) (w 0x134144449f88d2 0x8c46a58d9f8586 0x31726a5c26904ca 0x17b431b4c5d872a))) (q (q (w 0x1aa46ce86ac9b43 0x178c30786309b3b 0x369602981869b47 0x1a34336838f0d51) (w 0x36a613486369b4f 0x1aba6d5ca270b5d 0xf326d6c66d0652 0x178c3ea4daf8926)) (q (w 0x16c426f8d869b63 0x2ce400283e49b67 0xe843554db5898e 0x36de5be8c688743) (w 0xf326dcc5eb0bad 0x14c0c84dbb8bd2 0x36fe30a86b29b7b 0x3706242809b08b9))))) (q (q (q (q (w 0xeaa6e1c6110c69 0x2b6a1d4c3a9046a 0x2a8c1f383ab8862 0xe8c3574dc58d62) (w 0x1a244a54dc79662 0xe5c48f82369297 0x32726e4c355069e 0x226e5c0030046)) (q (w 0x354460f4dcd8256 0x3b418e4d51824a 0x126a18ec3270c92 0x25ba193c3c90796) (w 0x4a4004496f8c2e 0x37462808a9b1b9f 0x374e2ba841b0aa9 0x375627e83fb1541))) (q (q (w 0x20cc423850f0f51 0x376602682be9baf 0xb0a65dc0a11975 0x19ec6d84dd99bb2) (w 0x12546904db18f8e 0x1b9c4564ddb8906 0x34161e38d049bbb 0x377e1e3842310bd)) (q (w 0x2eca6f0c5ef1335 0x1a246c74bb383a6 0x378e30b86b29b1f 0x1f4a5b7c25f16dd) (w 0x2296452877b03f2 0x37963fa84690fd1 0x23026f3c2e905dd 0x14543ee48c18af2)))) (q (q (q (w 0x27f42da4de98b66 0x37b604487e89bd7 0x23ca6f7c4690b51 0x1ab2479c37b03e2) (w 0x37c6220806b074a 0x14d61e383cb0a69 0x2b9a315c2a10c55 0x3ac6a04ae789ee)) (q (w 0x2b463078ad09a83 0x2a694c8a51a51 0x18646e0400b84ba 0x32c63478cb084bb) (w 0x258a5d6c48d1759 0x1a4463f49638c1e 0x353608c8d4c98ff 0x331a62ec68d18b9))) (q (q (w 0x4c46bd4cc78c2a 0x2d6e1ff8b5a9af7 0x2dda60ec3ff1839 0x18646354b77800a) (w 0x32ee0018cba98d7 0x310a667c615199d 0x8c46f04c4383e2 0x288e0018a229b83)) (q (w 0x358a4b8c3c712e1 0x1a244334d63829e 0x37860368df090cf 0x33626f8ca87127d) (w 0x183c5724cd98d1a 0x2c400180b295cb 0x2ce30889f68163 0x2d324fbc68f1965)))))) (q (q (q (q (q (w 0x14845ee4b4d8d1a 0x334e3498cd29967 0x30ba56cc61515b1 0x18544424c2f8d16) (w 0x288e1038a22910b 0x329a31dc37f0c75 0x10fc6f04ca78152 0x182e14d860a9bc3)) (q (w 0x152e029854b0845 0x2dd2594c0191651 0x19e44014df3849a 0x37de1c289a49beb) (w 0x2bda6fcc01f0399 0x172c63e4af78006 0x23542d24c7d8046 0x20ac23587929bf7))) (q (q (w 0x376414d82889bfb 0x184c3f04dff857e 0x380e1f285049c03 0x2e726cfcd9f057d) (w 0x59c60f4e05868a 0x49418a83429c0f 0x382e6ef83e69c13 0x15435b4ca7994e)) (q (w 0x383e0f587b49c1b 0x72a58ec0511639 0x1a3c3594e1182d2 0x134c24d85ae9c27) (w 0x72270ac3c90796 0x1e405c4e178236 0x1c3e38785e080f3 0x38663c5846d1041)))) (q (q (q (w 0x22455c0971155 0x29c4e24e1b8142 0x351c2ee4e1d8c32 0x387e09281ce9a8f) (w 0x2b725a2c6891689 0x206a710c62f0882 0x38c0c44e238ac6 0x376400c80ac9c4b)) (q (w 0x23c434e4e278586 0x102401b48f1964e 0x38a60b780088813 0x1ab2715c69106dd) (w 0x162c4fe4e2d8c02 0x38c62ef85d89c5f 0x38ce30380710551 0x1ac415e833b06dd))) (q (q (w 0x1d4405c4e358582 0x38de18582368ea3 0x62271cc4d50ce1 0x38ee641837300a6) (w 0x194a71ec4df1745 0x12e454d4e3f8972 0x390e08580009c83 0x391634981770ab1)) (q (w 0xddc1b983911c6d 0xe34185836c9c8f 0x38ae1898e2a9c93 0x1aa2725c16f06d9) (w 0x646454e4d8d1a 0x141c1fc89f29917 0x177c69149f38a02 0x373e6bd8dce9c9f))))) (q (q (q (q (w 0xdbc1bb804b1399 0x394e1c78b629ca3 0x1a7272ac007050d 0x30aa579c53d15e6) (w 0x135454d4c2b8d62 0xdc2338cc350ce2 0x27a261ac68d071e 0x2272bc05100aa)) (q (w 0x13c40dc4e59981e 0x1a443b886569cb7 0x397e34586aa9cbb 0x1eea730c27d1905) (w 0x6dc4508e6382ae 0x1b0640286c11ccb 0x1f025b8c5e316e1 0x1b6c37e835f02ae))) (q (q (w 0x19cc4264e679cca 0x398a735c8571cd3 0xe2c7264e6382ca 0x28265048a9a9cdb) (w 0x1fcc33b867b10a1 0xbac318860f1cdf 0x44408687a09ce3 0x1aa43408e708f43)) (q (w 0x2c3c1ce8d8f068e 0x19dc3f94e719852 0x18c42f18e6e9ce7 0xbac1a38e710d62) (w 0x30a4587839d1b1e 0x39c619682369853 0x1dda73ac5650f81 0x39de3e081ef03d6)))) (q (q (q (w 0x39e60ad81650f5d 0x215a73dc1590f65 0x43c3fe4e7d9ce6 0x1faa73fc79b0f92) (w 0x1f5c3d08799021e 0x76c0ef878a8f43 0x3a0e03d87d69d03 0x370a742c60f0bad)) (q (w 0x27cc2ab4e87890e 0x241a744c4b914a2 0x241a202c3fb080a 0x3752745c3f707fe) (w 0x171c0728009083a 0x291c72089070cae 0x10141e68be909be 0x155c5288e8913d2))) (q (q (w 0x21ea202c4b90d1e 0x113a746c49f0112 0x81c1e1444f8112 0x2d161878b449d1f) (w 0xee2748c0190391 0x7741db4e93859a 0x170412f85e09d2b 0xd441a281329d2f)) (q (w 0x208274cc0070006 0x1ccc5934e9b8112 0xb2c03d89769d3b 0x197c37c87609d3f) (w 0x205a184c31f0612 0x213218fc9db0efa 0x197e15987f3047e 0x1be642c88af1029))))))))) (q (q (q (q (q (q (q (q (w 0x1a862d886a11b65 0x29ba3b0c26905f1 0x9ac17c477d8b16 0xf0a4edc0cd0192) (w 0x159c4784a6f85c6 0xd446ac48f1870a 0x3a8618986569b67 0xa1a751c0e50a01)) (q (w 0x8144644ea5944a 0x3a9e03d81b69193 0x82c0e54ea982ca 0x3ab603d87ce9d57) (w 0xe0a389c5690e25 0xb7c11b43818702 0x15a438c438385b2 0x19746034eaf8ada))) (q (q (w 0x1c4e2b68712980f 0x6d2728c2831ca1 0x2544c84eb1820e 0x3ad604b81ca9d67) (w 0x25ea2fec42d0bf9 0x158c2d3497b811a 0x3ae605082c09d6f 0x226a3cced1a8d)) (q (w 0x29c4e34ebb9a9a 0x28a60b48a289d7b 0x107422e4ebf8012 0x1ad2761c08f1d83) (w 0x91c6dc4ec582c2 0x3b1e24285b49b73 0x130a764c2d51a45 0x289a765c65b14c6)))) (q (q (q (w 0x256c5794ecd960a 0x184c3594af38ede 0x3ade23a8eb69d9f 0x2d4a768cd990b69) (w 0x1d5a769c1650ac6 0x1f742d74b3f967e 0x3b5e2b28c3c9dab 0x359276cc0590551)) (q (w 0x149c2d84edb8bda 0x14a46cc4b5796ae 0x1aaa294c5b10b66 0x117276ec6890cc2) (w 0xf3266ec85f19ba 0x261e3198987087a 0x1a720aec15d1d89 0x28142da4ec58ac6))) (q (q (w 0x3b7e2c3858b0fba 0x16cc2da858b1409 0x3b8e33589c89dc3 0x261a772c0ed0631) (w 0x23fc2d8498789b2 0x226644c82b09dcf 0x24542b1816515e5 0x35c1844ee982ca)) (q (w 0x18d43018b7a81af 0x12346d743098c66 0x17ea301c309091b 0x10ac267875f045a) (w 0xfbc3b7869f0d3a 0xee46238b090e0e 0xb02116c56306fa 0x41c536442b94e6))))) (q (q (q (q (w 0x45608a80088ebf 0x572539c2711561 0x2244504ab18022 0x36be50285b096f7) (w 0x16a2294c2190a51 0x13ac226487b90f6 0x3bb61e785da9dd7 0x22777c299035d)) (q (w 0xa5c1d74ef18306 0xdda779c37106ee 0xc4c42b4ef59196 0x3be657986da9def) (w 0x25fa77dc0a70585 0x3bfe1658efd80f6 0x1f82780c863036d 0xb0c3f04d439a86))) (q (q (w 0x3c1615f87e09e07 0x2a442d284ef10f1 0x13a42768b1090f3 0x396c226487990f2) (w 0x3c1e33e87f29623 0x1eda784c07b118d 0x232c3f04f0b870a 0x3c3604488249197)) (q (w 0x3c3e152829d1b45 0xb12301c2ed0c05 0xb2c7844f11814e 0x3c4e33282369e13) (w 0x8da6aecd5d0f1d 0x5641494f158bde 0x3c5e2f585da8527 0x3c6633e86790fe1)))) (q (q (q (w 0x16a42b1846b103d 0xb641604f1b8b4a 0x37b43e34f1d84fa 0x3c7e0448d249bdb) (w 0x1f82776c2391dd9 0x2240dc4f2192de 0x215a792c10f1e47 0x19845744f278cc2)) (q (w 0x395672a831a9e53 0x264a795c67d0fdd 0x3cbe3a38f2d8e1a 0x2092149c5650525) (w 0x188440b4f3188d2 0x1d04386898b0772 0x26fa799c5a90e8e 0x38b279ac2cb00fe))) (q (q (w 0x2b8c36f4e2d8726 0x2d1e02a8b4695c7 0x208a552c2cd1549 0x213279bc7e90cf6) (w 0x3cee3f98f398cf6 0x3cf63f7867b1089 0x1c8e5528723093d 0x127a79fc2cd1a69)) (q (w 0x1e227a0c4691832 0x12627a1c7930ac6 0xce41594f45886e 0x216a7a3c70510e6) (w 0x6227a4c7c3070a 0x6dc3eb4f4b8096 0x127c46b88949e9b 0x1dfc33d878c9e9f)))))) (q (q (q (q (q (w 0x140e1f285029ea3 0x24ea7a9c55d0b4d 0x158c622493b8472 0xdf442c4c459e5a) (w 0x3d5e0b288789eab 0x1f027accf071065 0x11ac6314f5b86f6 0x5942b288789ebb)) (q (w 0x3d7e1a8823690f3 0x20f27b0c2cb0f1d 0x19e43c64f638cf2 0x207c0ad87b69ecb) (w 0x3da6754878e9ecf 0x1bfc1dc82ad06c1 0x225442a42ad8e16 0x20b408887ec9ed7))) (q (q (w 0x1fae33d87ea9edb 0x22527b7c5df0c45 0x30d411b4f718e0a 0x3dce1298008986b) (w 0x62261ace371869 0x3d227bac003000a 0x3bc27bbc3b7112a 0x37ec37a4ef1830a)) (q (w 0xc00281909bf7 0x3de61bc82a88323 0x1f927bdc67d0fd1 0x19d442b4f7d82ca) (w 0x3e062b18f569eff 0xeec7a3cf4712ed 0x3e1600183e49f07 0x20ca7c3c05f0191)))) (q (q (q (w 0x7e43bc4f898cfa 0x3dcc2dc4f8b83e2 0x14fc253853c9ee7 0x3e361668854894f) (w 0x20947c7c46910a9 0x3e4e42e81a89f23 0x20c2490c9211071 0x21423f5cf190fd6)) (q (w 0x20de41b88310cea 0x3e1a428c1f10f6d 0xa944cd4f198066 0x158c41f4f958c62) (w 0xa8c0d44f9790b2 0x3b445c4f99874e 0x1ed27cdc6530caa 0x15943da4f9d83b2))) (q (q (w 0x3e862ff8ad09f3f 0x1fc2318c2a50c61 0x6da3f8c6770ce6 0x2bc41e14fa382ae) (w 0x20147b487d69f4b 0x1f3475487849ed3 0x159446f8c889d53 0x7640f187789f4f)) (q (w 0x8d41cc8d909f53 0x2154167878e8733 0xcc619886549f57 0x3eb640488a10fb5) (w 0x32367d48c8d0ef5 0x3ea63fd80890f91 0x1ef27d7c1d914f9 0x3da441f41d583aa))))) (q (q (q (q (w 0x18ca7d8c8911ed3 0x19e43ea4fb388f2 0x7dc40b4fb58f9e 0x77c3ce4fb78f56) (w 0x7dc3cb4fb983ca 0x19ec3d34fbb83ca 0x19cc4144fbd8f32 0x1b4409d48299046)) (q (w 0xba4747413b9122 0x3efe03f878e9d1f 0x294a7e0cf970b49 0x37f27e1c79f1a56) (w 0x3f162d485a50ac6 0x3f1e42d856f0f85 0x3f263d6850f1071 0x3f2e0f181f50f2d))) (q (q (w 0x3f2c3bd81df0eed 0xe5e1cb8fa49f97 0x214a7b1cf631059 0x1e9a41cc8390cf2) (w 0x3f3633c8fa58a1e 0x3f3e3d581eb0f85 0x69c0d684e10201 0xba41758d5c9fa3)) (q (w 0x3f5630a8e129fa7 0x141a7ebc0191459 0x2246954fd98ba6 0x1e22695c1b9036a) (w 0x16a47e28dfd1e36 0x3eb67d688429e37 0x3f1640481651085 0x164a7edc155035d)))) (q (q (q (w 0x1940d74fdd886e 0x84456f4fdf8736 0x5c203850495bf 0x12f40044407806e) (w 0x1e240b287809fc3 0x3f8e0dc81b500f6 0x15527f2c5cf0b71 0x3aa440f4fe782ea)) (q (w 0x11442aa4ea98ff6 0x201c450884088a3 0x224234887a9fd3 0x3fae339884e90f7) (w 0x331a7f6c2ab0c35 0x11ac6b64fef8b76 0xf6c2824ff18e7a 0x3ea40b2881e9fe7))) (q (q (w 0x3fd60dc81b50112 0x221a619cc331b21 0x1ffa7fbc3db0c2a 0x179c4cd4d6b9ad6) (w 0xbc611882f11ff3 0x28fe01084f9147d 0x3fee3d981590ffd 0xacc2e1c5c30899)) (q (w 0x1d743aa891d0eea 0x3ffe1678d231ffb 0x20ca800c02304ad 0xb3c60d50038cf2) (w 0x29f453687ba9837 0x401e45b82b0a00b 0x2132804c6750f9d 0xc0c7500ba006))))))) (q (q (q (q (q (q (w 0x403e0fa87a8a01b 0x40463d5850f1069 0x404e3bc84750f85 0x20d2495c1691255) (w 0x1ee280ac84f0cf2 0x1ff280bc7bf0cf2 0x332a3fec79b0a1e 0x22c5fe4ccb8116)) (q (w 0x4066095875297fb 0x4bc0e64ebf9d7e 0x381c004501b959a 0x407e04f8884a03b) (w 0x4086347817f1d11 0x8dc17586310785 0x2bc608800885d7 0x12e459446318096))) (q (q (w 0x33420180369823 0xe6c4b240c7818e 0x72431881cc92cb 0x27c0e74631825e) (w 0x152e218854aa047 0x300a139c2730811 0x1a3c71f44098d12 0x38fe3488ea09807)) (q (w 0x2a5218fc2ab063d 0x1a443a14a958c1e 0x230e30b88c28e87 0x3c425dfc691177d) (w 0x7f45144ea18c32 0x219e2c288669453 0x38525a5c68d1695 0xc5c72e4e1589a2)))) (q (q (q (w 0x3b6e1e48eda9cbb 0x3a7a784c1e11e11 0x76c09d4e9f83c2 0x31ce30c8c728277) (w 0x3a2245fc20b117d 0x199c4334e898d1e 0x2e661ff8b9890cf 0xa4a5b8c60f16e1)) (q (w 0x7647d3429383b2 0x2ebe3078bae83b3 0x1272653c619194d 0x3efc225449d8792) (w 0x1082788c40d104a 0x24fc26284d30796 0x3e9e22688248843 0x188c2ef85d5079e))) (q (q (w 0x2ca400e8ca2a04b 0x1e242b287789947 0x317e0ad8c5ea04f 0x20ca814ca290011) (w 0x1b5c374502b8cea 0x56c3e04415882a 0x1ba60878a7c8daf 0x272a816cf7f1065)) (q (w 0xe1c747502f8256 0x40ce0ed8778a063 0x40ca540ca810f2d 0x20f2819ca8103a6) (w 0x1f8281ac7bf02b6 0x90c6cf50378c2e 0x7543e94d9f846e 0x1f520eacc8d0f16))))) (q (q (q (q (w 0x200c3d387bf0dd2 0x158c2d246e99062 0x247e1cd891e991b 0x3d0a58dc3cf1635) (w 0x17d476c503988ea 0xd7c57a8c3c9db3 0x154a57ac6fb11d2 0x2bca81dc4b90d1e)) (q (w 0x55c1af503d8ace 0x1b92820c37f207f 0x1b962458d9913fa 0x3e9a821c1d30f51) (w 0x20fa822c6df0e4e 0x41264ad90478a7a 0x322239cc7390799 0x1ffc3d9878100f6))) (q (q (w 0x2f8625e8be0a097 0x2a043d781e70ef5 0x3f0c3e64a81a066 0xb5e16b842a9f87) (w 0x10ae73c8e630fa1 0x40ce3ea8a7d0f7d 0x3842825d04b0f91 0x90c6ec504d9a76)) (q (w 0x3ee47dd87caa09f 0x32c02f8220a0a3 0x7d43c140cf819e 0xabc79f82b4a0a7) (w 0x1fe40fb879a855f 0x415648b8a2c9e7f 0x354282bc1fd183d 0x4a450f4d51922e)))) (q (q (q (w 0x223c2a950598622 0x3b45ba488f8aae 0x5d45ed40ed8686 0x245e48b8b9a97b7) (w 0x1a341b983931869 0x417604b8226a0b7 0x30d25a5c3111695 0x89a61ad05b0502)) (q (w 0x724045804d18c2 0x33c2630c68d039e 0x5ac5064cf187a6 0x417e4a68370a0b7) (w 0x1e72604cc090c45 0x3e743e55053a0a6 0x14f426589049f3b 0x186423044cb8a7e))) (q (q (w 0x418625786568a7f 0x203a831c1291735 0x7943d74f9f9f3e 0x20527cecf9d03e2) (w 0xcc064506583ca 0xc9619281aea0cf 0x3252834c09d1159 0x385a64ac315097e)) (q (w 0x1344701506b83f6 0x2f7a836c4c70792 0x18442304bdf80aa 0x41b683689e0a0df) (w 0x2052827c2e1209d 0x1dac32d50718776 0x90c15f5073862a 0x33da121c61305c2)))))) (q (q (q (q (q (w 0x33bc82f8055000e 0x1a9459f505f8d26 0x41d63b58cd0967f 0x116283bc613129d) (w 0x12c35b50799392 0x3ac32d507b80a6 0x6d43eb507d81d2 0x7e40fb8776a0ff)) (q (w 0x1ed40f78782a103 0x13445641ef9f16 0x3b0a7c5d05f19de 0x3ba2761c611090e) (w 0xeda774c6fd06fa 0xea4719505f8e16 0x420e10081cc9c67 0x271a842c4171409))) (q (q (w 0x93405390878c32 0x422e34986b2a113 0x2802846c0230a09 0x423e0028cc1098e) (w 0x176a651c0051945 0x424e30a90918d0a 0x408a84ac64b153d 0xa0c1bb509782fe)) (q (w 0x426e20d8558a133 0x117a333c66720c1 0x198c5535061809e 0x427e08081aea13b) (w 0x11dc3ee84af13bd 0xc5425e865a93bf 0x428e1d28d90a143 0x33de003818519ed)))) (q (q (q (w 0x2f7220dc41b0aa5 0x12ec44150a58a36 0x2e6424d50a78ab2 0x426e0bf909aa153) (w 0xf92657c129195d 0xb3448450ab87f6 0x1a8c56e4909912a 0x106c52f46a3887a)) (q (w 0xc4c0be82dc8837 0x172c1a14ddd9bba 0x42b628085050c9e 0x42be4e380510aa9) (w 0x18c2858c4af159d 0x4343d44631a036 0x33de20e8cf6a167 0x30864fe8c210799))) (q (q (w 0x2b622a1c54308b5 0x23fa56cc8fb0862 0x38f450a50b587a6 0x42de0f687769c7b) (w 0x16ba85cc12d0ea5 0x7cc3bc50bb93de 0x331400450bd83d2 0x2fe60938bf8a17f)) (q (w 0x1eaa85bd0b70f29 0x108a860c79103e6 0x4644e550c38006 0x272e1ec84fe8233) (w 0x241a08cc1190011 0x19744d250c5999a 0x22e432c50c78d0e 0x1952864c663095e))))) (q (q (q (q (w 0x1fd2865ca491426 0x43363f4877f1d92 0x3702867c5e31709 0x2dc42f18e8504c6) (w 0x3a1610285b09b83 0x147450784af1595 0x19841df8edca1a3 0x134c26f8658877f)) (q (w 0x435610585b0a1a7 0x31aa86bcc570b61 0x4b464050d98506 0x43761fb84fca1b7) (w 0x2a8286fc0e10201 0x2b843f250e189a6 0x40a871c7f70fea 0x411a872c1530656))) (q (q (w 0xeca873c70511d2 0x3d2687388951e92 0x28643f0831f102a 0x2ae434390ad18fa) (w 0x19140c7800307ca 0x140428284a3097a 0x82410581bd16aa 0x15742da81d10402)) (q (w 0x55434886890d62 0x63c0938cf29433 0x3d843f04cf39b0e 0x42da874c2c70582) (w 0x191427e50b7a17a 0x42f620083f70d0e 0x13f42e3812f2191 0x4274343800713ea)))) (q (q (q (w 0x1a8467984d321a2 0x10dc85e8c57079a 0x1a443448a190b5a 0x73c25e8d808d43) (w 0x1a844d785010a0a 0x107e218841e9433 0x19ec3f68c3d0f61 0x1bec4748361206a)) (q (w 0xece4b983b30e0a 0x33ce3f2867b1005 0x15c16382750766 0x128c556843f0c66) (w 0x2be48688aa10b36 0x2d5420f86b10aba 0x28642d681d10d12 0xbfa1d9c6910d42))) (q (q (w 0xb044e78d81853e 0x1bec4d949cf80ae 0x1b5c41f49b386c2 0x273c13a89b3206b) (w 0x1640cb49cf92e6 0x26cc13a80570f82 0x1c1c35d903512e6 0x25cc4e783b1076a)) (q (w 0x15741d98805147a 0x1a2420f86910d62 0x1a8450c820b03a2 0x1e3a02cc20b102a) (w 0x1c244c588551a46 0x20144b98f67076a 0x177c18f88151e92 0x19141f286871572)))))))) (q (q (q (q (q (q (q (w 0x140428287e10946 0x157402c81c1013a 0x2d5451e80030d22 0x286410581d10d12) (w 0x42b434340598d42 0x1404282864507ca 0x28640018059025e 0x126a02cc68916aa)) (q (w 0x16d45178d8721a2 0x28f43448b5500b2 0x126a02cc6a11432 0x16d451383b3a17a) (w 0x16410085870b16 0x1663508a19147a 0x1f2a350cc7d1939 0x24a43828e65115e))) (q (q (w 0x26ce32f86f510e6 0x21644d98f0d1b61 0x3d7c10f49b399e6 0x26cc3f082db05ce) (w 0x2ab431982c70782 0x434457c85ef0b36 0x16434886b114e2 0x16b40e8868916aa)) (q (w 0x1f5c58c8e649367 0x1a4440289cf92e6 0x642824a198d12 0x2dec4124aad803a) (w 0xee43828861107e 0x1f843eb8f8d1e1b 0x1ac486386a1138e 0x1a8642c897303a2)))) (q (q (q (w 0xd847a4c37f0f81 0x398c80286db0dfa 0xb0408382751ebf 0x2425e83c10a02) (w 0x1a4435889c71b96 0xc0c38d4f6783a2 0x9dc13c883f0f82 0xacc803823d0476)) (q (w 0x1bcc36d86fd1cc6 0x1fcc7d58e650dbe 0x1f5c7b387e11a42 0x205410e885903a2) (w 0x8ee34886890d42 0x1c1411ec973076d 0x273c40a430390c2 0x1d455680ad043a))) (q (q (w 0x20140e886890476 0x1a4402c855d1366 0x2e4c13a90e88477 0x218437e870506c2) (w 0x1c0c2cd46a18db6 0x1c1c1db49b384ea 0x14047b3c4a32092 0x398c3509005020e)) (q (w 0x3d9c6ca46a192e6 0x1ac44b986a10432 0x1f5c73181d10d12 0x1bfc39a90468d43) (w 0x1f43bc4f6786c2 0x39947b3837f0f6e 0x1c0c13a90490db6 0x365425184d30b36))))) (q (q (q (q (w 0x1a8440a821b043a 0x74434886890aba 0x1a863eb8e63000e 0x86c82484a31b29) (w 0x286473288150db6 0x1f5c73186a100ea 0x216400381d10aba 0x26cc7b346a18d12)) (q (w 0x20124d9c4a309a6 0x164348823b0d42 0x193c6e583428477 0x2fb457d85010012) (w 0x41c4d985008d43 0x273c03a8303200a 0x1a44344855d12e6 0x20524d9c7d71cc6))) (q (q (w 0x1a844d989cf868e 0x201411d805903a2 0x41147f1423b8d22 0x118c3488ddb0fae) (w 0x174486946a1892a 0x1ac465280ad138e 0x17446ec49b38d22 0x205445c82e521a6)) (q (w 0x40144308705047a 0x1a843f089b3000e 0x2a845178a090d62 0x12543488501020e) (w 0x13f41e78b550fae 0x16d43448d8709a6 0x1de211ec0590476 0xbaa4d9c1e103ae)))) (q (q (q (w 0xd4c86985c7069a 0x45c4d988151172 0x1ac43eb823d1502 0x140455080590d22) (w 0x16d424a84d309fa 0x1a2411d8d8716aa 0x22452787e0847b 0x2054412844d00ea)) (q (w 0x1b7c18182750e4e 0x21643eb90051ebe 0xc0e82187d685d7 0x1d40448c490fc1) (w 0xd4c82281ba86a7 0x22e486985d1104a 0x75c40a8303022e 0xf3c08382eb0f82))) (q (q (w 0x398c35886890d22 0x16411e849b0fae 0x14042da8463145e 0x2d542698aa109fa) (w 0x6ee344823b1b0e 0xb9411ecb931029 0x93c15f8705058e 0x3d7c3f0886104ea)) (q (w 0x1ac43eb86a1200a 0x2a0442c8691100a 0x1f0215fc689092a 0x126c17583038606) (w 0x20140dd8123057e 0x13f428083cf020e 0x361c23184d31542 0x2d5411d85b5145e)))))) (q (q (q (q (q (w 0x16434886890d62 0x29c42f68c568377 0x59429e423b8b5a 0x29b4175c733057f) (w 0x289c11d85b486a7 0xb5437c423b8b0e 0x1c1440a88550f1e 0x14040838a6d10c2)) (q (w 0x1a1c0838ce28d43 0x1a84251864506a6 0x1f5c62c883f0d12 0x7442d682150426) (w 0x1640dd823b0aba 0xeca02cc6b10d12 0x161c02c85b51b32 0x1a240dd823b0b16))) (q (q (w 0x16634888050d62 0x10f431982c70459 0x37542698593086e 0x202c1be90c7175e) (w 0x18e42ae8821103e 0x187402c86890d62 0x1f9c33d88128377 0x1e3c2358c468767)) (q (w 0xf922d6c847102a 0x4bc4568505155a 0x1fb433d883c8d43 0xb1c35085ad1413) (w 0x134c2c9843d0c66 0x29c457c85ed1542 0x6ec0fe819b0d62 0x1a2402c859703fe)))) (q (q (q (w 0x12747ee41bb83a2 0x165c0fe81bb1433 0x22ba0ddc68900b2 0x1ac4382876d1626) (w 0x2d244e34a4f86fa 0xbdc69d904d039a 0x372c0044afb846a 0x4bc350834302d2)) (q (w 0xd6c08e873a9627 0x10f43198afb1626 0x12f4269864f0b26 0x2be42f785ed1baa) (w 0x6ec02c85970d22 0x193e34486b114e2 0x193c39dc965161d 0x1a240dd80590b2e))) (q (q (w 0x2be47f08dd48c9f 0x1ac4538864f1452 0x436c34480590b2e 0x26b4280464f8376) (w 0x164c24e84d31452 0x6ec86d864f086e 0x6ee34480590b2e 0x169a327c1d10b4d)) (q (w 0x2bee425881b03f2 0x6ee34481bb10b1 0x59456a8861149d 0x20fc3eb88150f1e) (w 0x744527c55d104a 0x1d942c94b138376 0x16457c8dd509a6 0x2c4c34486b114e2))))) (q (q (q (q (w 0x1d9634480591432 0x6ec6948a19149d 0x2c7a527c68900b2 0x3a043e94b13869e) (w 0x18ca58fcfcb0f4a 0x293c4b28a651626 0x16450c85970eca 0x1a2442c86890d62)) (q (w 0x1a2457c8f3a8ecb 0x293e76988469433 0x140408387d7107e 0x118c21b859309a6) (w 0x16434481bb1432 0x299683288469433 0x6ec50c8c498fae 0x134c30141bb80b2))) (q (q (w 0x17bc1a28dd5046e 0x1a243588a7115f2 0x2a820ddc7650376 0x164c26984df1572) (w 0x1a240dd84370926 0x8da0ddc76500b2 0x844510899b04e2 0x1a2435882f515be)) (q (w 0x180c0dd88588c07 0x1a2402c85970eca 0x1e3c16a85ac8377 0x180e41f881510aa) (w 0x7f451490db0011 0x1e3a301c8250c06 0x211c40a876583f2 0x180c0e890db2052)))) (q (q (q (w 0x1a240dd859717f2 0x2c8c824460380b2 0x127c5a9873f020e 0x20fc42a816508d2) (w 0x312442388250fae 0x1640dd855d0c06 0x3572301c68910b2 0x190c3434a19a052)) (q (w 0x188c32f90250bbe 0x1f8403a812f059e 0x24c470881c90f1e 0x215400481691452) (w 0x1d0448e87751316 0x28642d387470e7a 0x2fe40ff90db108e 0x128c15f4a198d62))) (q (q (w 0x41c39e850111d2 0x21542348ed30b4e 0x209442387d7107e 0x1a242cb855d1432) (w 0xd3456f88d29433 0x1e3c08e900e869b 0x240b48a290392 0x7445fc90db108e)) (q (w 0x1ea41a6878e91a7 0x211c3eb81df03c6 0x1a242cb8a1911a6 0x1640dd860310b2) (w 0x16634888050d12 0x1f020ddc8470a3a 0x20541a6c7a903d2 0x1e740e987ca8c07))))))) (q (q (q (q (q (q (w 0x75c3e041d38f6a 0x74e0e988d38fae 0x8f250cc51d108d 0x15742d287470e1a) (w 0x35343c7423d8a12 0x59c40a800903f2 0x74408e81c902d2 0x3ef40fb83b29443)) (q (w 0x20540fb87a88767 0x8f4740ca211647 0xb1c42c859f0b2e 0x164c21b86b1130e) (w 0x6ec02c84d90b3e 0x7f4066423d8d12 0xb1c3f0878f012e 0x215458482cd05aa))) (q (q (w 0x261e284883f102a 0x261a4d4c9a90011 0xb541dd49879d02 0x8f44c388589d03) (w 0x164c21f84370b2e 0x6ec02c84d90b3e 0x2e3c40a423d8d12 0x31242d287470e1a)) (q (w 0x8f442c89878b3e 0x16428486890aba 0x1a14538423d8376 0x13642c984370d62) (w 0xaca7afc6890b3e 0x1fc226865f1dda 0x197e48f87e1068e 0x197c3c7839b1d1d)))) (q (q (q (w 0x1ac47a085df161e 0x1dd43a3891d03fe 0x215423485a50e7a 0xf0c1cd8b0e8cbf) (w 0x7fc284865f058e 0x197e56f8b0c8737 0xd3c3d481f50f1e 0x3d7c412839b0a4a)) (q (w 0x6ec2cf85970aba 0xe6e11e80590d12 0x1e3c17182110199 0x228456a87e100ea) (w 0x1f5c41f816516f6 0x15742d287471122 0x14943d442118a12 0x209410887d703be))) (q (q (w 0x10dc21f823d0736 0x6ec2cf85970b26 0x201402c84d90d12 0x80446d40598d22) (w 0x43842cd41bb98ae 0x2d5402c8ac9153e 0x30f43988cf48423 0x20fc40a87c10f1e)) (q (w 0x7441048aa10946 0x43445138d8715f2 0x16476787e10aba 0x8f60dd885916aa) (w 0x6ee11e81bb0421 0x2dec11ec3011df1 0x1f0404481d71cce 0xe6e1be8e790fae))))) (q (q (q (q (w 0xe6c46dcecf0fc1 0x6ec2ae8059104a 0x1cda1cdc83f102a 0x2a84251853d1f62) (w 0x361c57c81d1043a 0xd7473c90d1144e 0x3b3c3f0855d16aa 0x20fc0dd80590736)) (q (w 0xb2c786439b90b2 0x1f5c40a878f06fa 0x854109885919eb 0x184c2da87e103a2) (w 0x8ee2c3823b144e 0x3a3e74a810d10c9 0xe6a48ac91515e5 0x220ddc1bb0476))) (q (q (w 0xf242c9423b955a 0x5a411d439b878e 0x16b67b085ac8477 0x6ec2cb81fd107e) (w 0x16476787e1104a 0x18e4116884695e7 0x3bb602c86b2845b 0x380a2d6c5ad0fc1)) (q (w 0x33463d8aad023a 0x8b416386370b5a 0x20fc3078ecf0c3a 0x164c21b843d087e) (w 0x2bcc77688f7148e 0x16441281bb0736 0x16b63b28846845b 0x7dc5148ebb0f51)))) (q (q (q (w 0x165c423861d8b5a 0x8b611681bb17f2 0x11ac03f8ff10b4d 0x2bce3328ab88ecb) (w 0x1e2a116c22d1029 0x380e84087a503e6 0x165c11681ff0e75 0x1e4a116c8590376)) (q (w 0x1cee4258dfd15f6 0x3b3a57dcd2919e9 0x2bec3f08cf580b2 0x211a57dc1bb045a) (w 0x2e4c3838db11dd2 0x37f61a282369b63 0x2be421b8a0f0b25 0x18cc1638db09d77))) (q (q (w 0x164c21b843d14e2 0x36c675d85b9148e 0x37f2774c1bb1d75 0x10f431982f305da) (w 0x16e45238593086e 0x8b402c8db11dd2 0x228257dcafb0376 0x1cdc39a8891055a)) (q (w 0x128c3eb8165057e 0x183c3098aa10fc2 0x8b41cd855d15f6 0x205441f837d0376) (w 0x8b611687d695f7 0x29960dd8afb14ca 0x1c1438386fb1229 0x1c144308b7a922b)))))) (q (q (q (q (q (w 0x11ac46f8ad495f7 0x1d8e21b87629b63 0x2dea17ac2f50f1d 0x2a843f084a305d6) (w 0x36c417a87630c26 0xe6c2ae8847104a 0x3c4c32a42eb82ca 0x259425e83471172)) (q (w 0xbac0e88aa106aa 0x3aec2dc8a470b26 0x165c1ae8059045a 0x6ee53281bb0736) (w 0x8b600280e50a05 0x6ee42c81bb107d 0x195c1a3822d1171 0x2052116c4d309be))) (q (q (w 0x378c3f042eb86fa 0x1a8480683e485eb 0x140e097850516aa 0x8040e6823b0391) (w 0x1a7211dc12f0a06 0x3202281c35f180e 0x1e3a3b1c3e50336 0x1cfc24f49659b62)) (q (w 0x301e25e831894cb 0x161c2c58dbb0d0d 0x310662081c69903 0x245442a82cd0769) (w 0x157440a86d706fa 0xf5c3238b948daf 0x320462b87390bd2 0x3aee2c3858b1b63)))) (q (q (q (w 0x1646f187e10dae 0x185c5ca46d78376 0x17a41eb86470baa 0x1ce66408c570e72) (w 0x2454423861d076d 0x1e3c69d8bc28c3b 0x2f0e16682d50fc2 0x311c0fb8a210f51)) (q (w 0x215442384691786 0x20545fc861d02aa 0xeda30ec2eb104a 0x1f5c0b281e5122a) (w 0x187448ac847102a 0x157436b859705d6 0x3cea30ec1bb00b2 0x18741ae8bf90476))) (q (q (w 0x1b0c3b685028477 0x1c82281c73711d2 0x140432d86c381ca 0x59428182be8daf) (w 0x16e436b84a30fae 0x18741ae80590aba 0x2c402b423b8476 0x8ee175823a8163)) (q (w 0x4bc35087630a09 0x165c1cd85039e76 0x245230ec61d0476 0x16411d861d0aba) (w 0x1714343423b85d6 0x166a175c4df148e 0x18766f182eb1b62 0x1645aa822d1b0d))))) (q (q (q (q (w 0x8b46e4861a845b 0xd741058ac90c3a 0x16411d86b30376 0x22e42e28654845b) (w 0x1e3a30ec3470d0e 0x127c56f8357201e 0x235442a8847046e 0x2236bc69d0ee6)) (q (w 0xd5c7e8816916da 0x187432e86d706f2 0xbac4128593087e 0x2fe41ae855d06aa) (w 0xd3c0ff80590d66 0x165c1cd85030b2e 0x8b611d81bb045a 0x224732823d1ccd))) (q (q (w 0x1f846c3882503a2 0x15743598de305d6 0x3d243eb8e7900b2 0x1646f18ebb045a) (w 0x10dc21f8c7a847b 0x1a1c2e3865285d7 0x77c0868a4e8737 0x211c3d487f308d2)) (q (w 0xd5c41287d710aa 0x77c0868e8c8a07 0x8f41a385028c3b 0x6ee116823b0376) (w 0x194c32a834f180d 0x2243f0422d868e 0x140e10a8ee0847b 0x1fd236bc10d0f61)))) (q (q (q (w 0x3cea3b1c84f0cf6 0x8ec0dd8773868e 0x8ee1cd84fc8377 0x20fa48ac4d309be) (w 0x2b1a0ddc8590376 0x1f82510c1e51556 0x14740dd4a4f9af6 0x2f0e02c8a9e9557)) (q (w 0x311a4c3c987108d 0x11a440a82cd03ee 0xbd442388550f52 0x149457c8825107e) (w 0x13642c9843700b2 0x2cda603caab0376 0x1d1c3d48b378e1a 0x406a63dc37d0b4a))) (q (q (w 0x74470183b32142 0x1494284855d18f6 0x301c42388150b72 0x261c02c81bb1556) (w 0x6ec55585090aba 0x261e703901a8767 0x1d2a1cbc355072d 0x17e474b805d0d92)) (q (w 0xacc05b84110056 0x306c03f80b90c42 0x1b4448e82cf0eca 0x168c3a0898b0e8e) (w 0xd3c32f441188d2 0x1e3c0fa84108cbf 0x10460c987a90cbe 0x1f84364c6171e75)))))))))) (q (q (q (q (q (q (w 0xd1c35988550822 0x7fc1a78825072e 0x1dca1cbc4270aba 0x1f5a208c43715f2) (w 0x21543d487f30c3a 0x3cec6f187e10ecb 0xe5c4128411068e 0x164c2cb85090aba)) (q (w 0x149402c884709b2 0xecc0dd8aab107e 0x207c23488408377 0x6ee0dd8858872f) (w 0x7960f28a8f158d 0x1f021d9c67b0fed 0x27fc3544411987a 0x8642da49ff8c6e))) (q (q (w 0xa8c3544a8f8922 0x227e1ec889e9557 0x4bc0c78f850a09 0x2c8c4234c078d42) (w 0x207c76b87b69647 0x32067ce884698f7 0x2f8a6d8cb67093d 0x4c438f4be3878e)) (q (w 0x195419e90ca8e3f 0x338c2dc8c25028e 0x1a1c47f85e90802 0x17242824c258cc2) (w 0xd6a75dc12f0d66 0x335c2828329023a 0x22e44a586670b8e 0x198452486871d76)))) (q (q (q (w 0x22e432a4ebb97f2 0x2fe475d85b9180e 0x2c40044c078cc2 0xd6c5c08de305d6) (w 0x1f5a058c43f0442 0x398c5a942eb86a6 0x3446ae82eb0fa2 0x14140838149028e)) (q (w 0xd2c45c894b0b8e 0xe9414e88bb0162 0x335c21b843f0652 0x128c25e84d30b2a) (w 0x107c52485e30476 0x15743308687108e 0x30945f18c070316 0x2c61ae80590376))) (q (q (w 0x2a146908e670fad 0xe9411087e1053a 0x10fc1bc834b1d9e 0xc0445c8321086e) (w 0x195425e859519ae 0x16e45508a151682 0x301c3308a490162 0xd740dd8c2517c6)) (q (w 0x2f8c6038c8100b2 0x1640dd8c2506ba 0x195425e87208163 0x17a467185b91baa) (w 0xd7402c80b11662 0x2c60dd86610d0e 0x5264248e191649 0x62e70190531021))))) (q (q (q (q (w 0x171c1e684d309f9 0x363c2dc843d0bd2 0x1a1c524822d11ba 0xd7402c80b10cc2) (w 0x146c47f40b18376 0xbae428880a845b 0x1f0442a82cd1655 0x226c40b441f902a)) (q (w 0xc8c34289fe8e43 0xd7456885b91296 0x1640dd866119ae 0x13642ca843d086e) (w 0x3eda428c0b10a3a 0x168c175889b88d2 0x128c20842eb8b4a 0x1f846f185b90ca6))) (q (q (w 0xbac39e88e9083e 0x2864292850910a2 0x1640dd80b10cc2 0x56c57a44118aba) (w 0x3f3a20fc73d0f82 0x20942d285a308d2 0x28642088c29083e 0xde429285090aba)) (q (w 0x6ec33084d919ae 0x104602c80b10a3a 0x203c2d28b370e8d 0x335c1bc85090aba) (w 0x1640dd866109b2 0x14943d187bb03d6 0x2c428e84111076 0xe641ce8b0c8823)))) (q (q (q (w 0x16466b84111852 0x1984058851d09b2 0x14840dd8b310376 0x19ec3d840b18162) (w 0xe6636b87948377 0x20521cecf0b1055 0x423482a441191a6 0x2c4402441f945a)) (q (w 0x293413986368daf 0x87c0c4804b166a 0x3bcc20f8131037a 0x10f479d83130696) (w 0x20147678c7f0b36 0x2be42dc8acb097a 0x14748688d87144e 0x2d542cb80590162))) (q (q (w 0x1f2474e904a84e7 0x1eee3ff88090f66 0x21463e08b270fad 0x8dc13a83870551) (w 0x18dc11f85ef056a 0xad658987d50f8e 0xad464483990371 0x214439b891d1122)) (q (w 0x28242dc8c7f10b2 0x1f8469087bb068e 0x3b3c108821d0436 0x74456584a304e6) (w 0x361c57c843d087e 0x1648688a270b36 0x165c28e8b550162 0x215472786868423)))))) (q (q (q (q (q (w 0x262c34e865d0f1e 0xee438387090ede 0x1f0418f8815070a 0x21640e88273904a) (w 0x216215ac51d0412 0x564747427384e6 0x1e7c3e687e9073a 0x8ea1ccc80b0f6e)) (q (w 0x214434e84a30cba 0x1c1438388e90ede 0x34921cec38514c2 0x1e543ddc089021a) (w 0xe743d787b10f86 0xe6642c8399102a 0x144526829d1c55 0xdc0c482370096))) (q (q (w 0xc4c5f68b811de6 0x8641cc8349068a 0x1f8415a880504e6 0x2d54058855d1bc6) (w 0x24542cd81d10422 0x20fc02c85970a3a 0xf946bd8f3a84e7 0x201477981bd0a0a)) (q (w 0xaf419f8258856b 0xdbc1d7829d0462 0xf9402580510a0a 0x20147798f750312) (w 0x1994618851d056a 0x12f428e8a150c92 0x2c402c82731596 0x9ce108859716aa)))) (q (q (q (w 0xad628e89152139 0x256c27e84a310a1 0x6dc4b086db079e 0x1e3c3eb846d02b2) (w 0x1f0469081d110aa 0x1f8441f8859104a 0x1dcc10e851d1bc6 0x166c6c382731592)) (q (w 0x2d5402c8211056a 0x34f2108c5970a3a 0x3a8c6ca4273861e 0x183c1188ff8856b) (w 0xe760908b4e8733 0x9ce1b9827306e1 0x28b23e3c8a91371 0x38a2428c2530262))) (q (q (w 0x234e7158bbd00a2 0x2ea246ecbc31e75 0x35dc46949158626 0x2ea41a4841f0262) (w 0x1b5c63f88dd0626 0x2f0c2dc821119ea 0x5ac4cf441f80b2 0x27fe28f85b491bb)) (q (w 0x28661c481ff20b5 0x1ce21dac3b51029 0x1ce62c3858b0a3a 0x3c5a4b2c9650fad) (w 0x1772526c617048e 0x94630b83e104a2 0x378a57ac6171b71 0x23940d34b0d80b2))))) (q (q (q (q (w 0x13f42e686b291cb 0x1d3c44a4b1380b2 0x202c413879f03ee 0x3dac40a474f9042) (w 0x211c2d287470e1a 0x240b98fd103a2 0x5bc63c4b2b8a12 0x3e3c2264b2b9656)) (q (w 0x157459587e0966f 0x10fc2928bbf0e72 0x25944234b2b96fa 0x5540cd80c91a52) (w 0x3c8c3eb49658aba 0x211c2d287471122 0x1d3c4b28fd103a2 0x41c09680150fc2))) (q (q (w 0x141f08b290a0e 0x2df442e843f1656 0x2efc58985090a4a 0x84439c8b0d100a) (w 0x25962ae80b1083e 0xdc2589c765108d 0x22447a64b2b91ce 0x32439b8d291a42)) (q (w 0x15740aa819b0a7a 0x2ab400a83710e6f 0x2d563f08b6d169e 0x1cf44238b230b49) (w 0xdc40aa853d11d2 0x2cac5aa85090a4a 0x19442c98437087e 0x20144b284a309a6)))) (q (q (w 0x1641088739161a 0x1f5a4b2c55d0162 0x1c341da4b2ba00e 0xf3c59b872b076b) (w 0xddc18f865109fa 0x2403a8aef1452 0x1f844238bf90396 0xad400389b896ab)) (q (w 0x34844df42b59b2a 0x1344ed8815063e 0x164c1bb843704ea 0x12f426986510012) (w 0x2c44028059056a 0xd6442390510fc2 0x2014412805916aa 0x15ace050162)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,224851335921670),(5,1188999232510689289),(11,13355909257),(22,1080987069898670224),(24,65289410570967669760229511),(31,826971150172988688578250342470),(44,9261360021222312304846),(57,544755278406032920444406988938),(60,673463562802440916150167601159),(73,6494042137350181625991),(88,8966113035201688485947),(89,1085485721589465289),(99,435805674616520401644369838214),(103,37222603098597377640259602120770150536),(107,4317051569790614159411),(108,127242468005662085500534803),(110,544757697290793403921059741836),(118,8929174493463661822102),(138,824242854582894726),(140,7637672709877576908938),(157,1072082975572320985181528924174),(164,4868332964278993592984268131663904),(168,64987068462619518303322247),(174,1751932692720738310),(197,1008911879848984609),(198,1076465869292830766),(200,981886983952621703),(221,100066027954204),(226,7121159369465101688971),(233,864778000343957537),(234,1008893188419747873),(236,3579078221848289452046),(242,240188176272918688670088126495),(247,864776900026572833),(264,76171292748756839694975132),(278,1139534415615697111),(279,32946327979816185804161037),(285,75566866831524011221639378),(286,95662813470735),(289,1085468127255675049),(296,1040455773166362759),(300,55012618834602977764950150),(302,1013423729169260689),(313,75566829690313692289499290),(329,3579078226246335963158),(342,1059696320886729280101571313679),(343,747778050492341194612722188326),(346,56998128227832439011108602067321256612054303070493162797958338383231201624124),(351,12765561280206010277919),(363,71938207521027039251513483),(366,9224214307851964899467),(373,7140002453971008934284202261315672),(375,869293696008683665),(376,9298244511517197738153),(378,16779108398),(381,1080969475564880016),(382,864791196094308504),(385,86871888822305),(386,1013428677710078112),(388,8892402616801510686893),(398,134704335896755),(399,1080969473349263407),(402,66497856869826268782346380),(403,1080981022584717456),(408,9224466535821725835442),(422,85772108046369),(425,27808651527885493341773846),(437,8781492448434473623694),(448,1842040971433844776),(449,98967926202513),(459,8855419053355559501905),(460,1135039612752101545),(461,75566866831524011221598407),(462,1040450275608043655),(464,9335178535359059763357),(468,1135012671898730652),(469,71939240709850097386086598),(470,1135011022429847708),(472,1080959577744744497),(473,138550679928935),(474,238057152806960),(479,76473524199155795634692248),(482,216059672625224),(514,1094502817254269082),(515,7932856640005456601222),(516,1130537113307701449),(520,105563720744993),(521,2878034390303264292870),(522,1328611373198434314),(525,9224362949183415107723),(527,76171292838830481711227086),(528,619043167735414610379706351754),(533,981871590654828571),(538,62871706699349633019265160),(548,1040449725516931207),(551,12322780866295170981919),(552,66499000698579723998519450),(555,544759813907237043329574289551),(582,132505379938449),(590,1008923428546789520),(591,12987016787981905813536),(595,856689267197407851383156326406),(613,7018003428641322255550518705471498),(621,1126033512673779925),(641,123709018349725),(660,123709823328401),(665,14564294809),(666,1008925627905581208),(671,932356186829086862),(673,66801232157986431163744398),(677,14832722075),(696,37480131907821365445066780),(715,1135030266232520860),(716,12987016787981636993041),(726,123154966519841),(737,12322888955985366671374),(754,1135039612752437449),(760,134154848641193),(765,4132561611054912176172),(766,4575283473772280610860),(769,105563586494497),(773,131957301805227),(782,279803768724178321057532600345),(783,13577312604388730871887),(786,41543263520794938859953516844022350028),(789,15906513073),(792,571993284664942018605995933830),(797,4612203982417885093917),(800,9335178533160036696264),(807,1585355586030764112),(815,12953297041),(819,9335178534808968667314),(824,9298262528113656627335),(831,1837531326975754294),(848,569517707998561919610821795994),(849,75868987583448527729828048),(858,213856219643910),(859,71939572733228475556675718),(860,222652312666118),(861,3416349),(862,1842034374364004401),(863,3023169),(864,4422025854440556377974452540137486),(865,12483715223),(868,16040509615),(870,3481873),(871,3514641),(872,3547409),(873,3547417),(874,3187015),(875,8966113035201688486074),(876,3023135),(880,213310893555784),(881,1950141653927059470),(882,8302003221998886633617),(883,102815008776326),(884,5801338663746843266007961497813024),(887,1445681871819456526),(889,3481903),(891,34155991687194967395319822),(892,1441290432109043760),(893,3383611),(894,3416379),(896,1139540462795325640),(897,557139818393957665187208216715),(902,3547457),(903,3874275662226906251304),(904,27506161805062804009533446),(905,1824026575072108616),(906,64685206127272410331078795),(907,3579064710499651502097),(908,224306009833544),(909,11585118278274758623261),(910,179775788908616),(911,972895730502393991),(912,8855301932278463569979),(913,279807093454708262015361998880),(914,3023183),(915,3481935),(916,2744623),(918,3383639),(920,2842945),(921,2842911),(922,3514715),(923,167636889093130152201706462820306845893183928204410927),(924,8966158075046655615133),(925,871585958248612627274888347740),(929,1099011914909311159),(930,986403780672577675),(935,4868332964280764696585928882896943),(936,111526358554691710335696904),(937,720663361621205127),(939,139103053766856),(940,1441187618846146589),(941,986376289995956366),(943,10552217703737335218207),(944,1080969475564880044),(945,131956831862896),(946,594266230811630725347095994415),(947,7896026202252887867535),(948,95669055742107),(949,1035943925054292115),(951,3416445),(952,1126015917870137491),(953,1884353),(954,3383631),(958,1013431426757140633),(976,963870386419859479),(989,279798327561757784455820599321),(995,75566829685802944427016326),(1006,123709286916303),(1007,8264925050529462878257),(1009,9334975834338937225364),(1013,15436791990),(1016,15436529779),(1022,7896044216647773003834),(1036,133055269830720),(1044,133056343687246),(1051,16242229462),(1052,138553901891708),(1064,8966158069546815512711),(1070,14832836817),(1071,1071970524325290126),(1072,3383583),(1073,2629919),(1074,1445673074652561430),(1075,9335147007962980720844),(1076,1292568831210160160),(1077,932357836364963985),(1078,157784281055264),(1079,8264979067335235330075),(1080,119311441690777),(1081,3383599),(1082,12986944725439260139551),(1083,8486484160886587252763),(1084,29319808824921777947009053),(1085,279803768576604364068803043350),(1086,8855473062466563088465),(1087,8855148803293056737310),(1088,8781623074816718921863),(1089,111610229284998),(1090,1040449725315334286),(1091,8781627576767011668110),(1092,1139531116342493384),(1093,116562259992721),(1094,954876934080757899),(1095,9224362949183414616198),(1096,3547423),(1097,1126003273486254123),(1098,1441214007527989280),(1099,8855419025868775497821),(1100,1292559484488859662),(1101,72542633411202530060918817),(1102,12987016787981636935697),(1103,968386083560824967),(1104,10551947470165694996494),(1105,86441775180659589822799886),(1106,1008893187613794337),(1107,226503757791264),(1108,1094477525801844870),(1109,1013406134097330321),(1110,968374535870169230),(1111,1441220604597854256),(1112,1130536013192077488),(1113,118211527385238),(1114,8892366588004559020166),(1115,1364608281359892494),(1116,102266796662930),(1117,1139548161054187691),(1118,2629947),(1119,1013416029701955726),(1120,9224385467178196115610),(1121,1044962122311065775),(1122,1139548160987381938),(1123,19647258394216945615552526),(1124,1013424278857834649),(1125,842267148361449518),(1126,1013428124329910414),(1127,968361891486449817),(1128,932341340871843994),(1129,75566829690313692826280070),(1130,3514721),(1131,2892097),(1132,1445708812874547232),(1133,16779190318),(1134,968376734893449369),(1135,1292586425543950368),(1136,3121473),(1137,707150362641645626),(1138,465521977957035217378201403526),(1139,102814874558598),(1140,3383643),(1141,2892123),(1142,2842939),(1143,2580767),(1144,37783211917454912755327005),(1145,29319845686888028321480733),(1146,87421711769734),(1147,16175194339),(1148,1013430327178813600),(1149,1040449725382910154),(1150,986406530055225478),(1151,139103322218696),(1152,130305081319584),(1153,1139531116141191322),(1154,3099404326940615180298),(1155,1094495120471548102),(1156,4169256920475211399182),(1157,932332543839166598),(1158,8818507551366299836550),(1159,1013430876330262681),(1160,986406526565703831),(1161,120407194820742),(1162,9224466535823604932791),(1163,69520134534379144305860742),(1164,117660630564928),(1165,58034268782871860673167374),(1166,3547439),(1167,869290946961080477),(1168,138552827887740),(1169,1040432131183337622),(1170,8264789916147932979215),(1171,2892119),(1172,3514655),(1173,932333094467510411),(1174,932347937941610635),(1175,8781582520977380950175),(1176,788217906391629963),(1177,720663361889706131),(1178,1013412731167121555),(1179,56826413423925238221193367),(1180,1589797059895279630),(1181,413501292967003890497974697998),(1182,1589806406616612896),(1183,9224358440635716550794),(1184,788217356300238987),(1185,842269348257251467),(1186,932341340804694166),(1187,16778911919),(1188,986402131471908998),(1189,139104530219186),(1190,842273747645841542),(1191,16980492507),(1192,19647258394225192422604814),(1193,986406526632845459),(1194,8080624277619236593798),(1195,29319845686895725909377038),(1196,1589814654229069838),(1197,3416411),(1198,139104530268376),(1199,2744607),(1200,24181431293125797785845777),(1201,1085494517078286505),(1202,343045005842476648013287770518879357861979),(1203,589322330480304826479157575814),(1204,34156139261156903793066016),(1205,9224362949183415115915),(1206,1044962120432017583),(1207,1040432130981970062),(1208,71939572755750322387411149),(1209,1134992872366907451),(1210,8486340029205837258813),(1211,2398292919958622093326),(1212,8265123215508995563547),(1213,8781492448984833335435),(1214,932347939015483531),(1215,14508844000472858901004302),(1216,8855450584058294812829),(1217,972895731307430035),(1218,8486340030308973068315),(1219,7932924198398517813393),(1220,594283158208368342341235376270),(1221,3481969),(1222,1135030266030686301),(1223,1080987070167130256),(1224,1040445877024571527),(1225,1441187618040840209),(1226,2398292928205429145614),(1227,75566792796825545340256426),(1228,71939129979843309844152458),(1229,9298244511517264707756),(1230,716158662750707862),(1231,968361341596418201),(1232,864788446912544912),(1233,932332543839166602),(1234,4612208486566060326944),(1235,932345738851180687),(1236,5903674262249538666630),(1237,7969930299079226892424),(1238,968361341193633926),(1239,118208171532426),(1240,1126002722723913882),(1241,702640711069343775),(1242,2398346977998832664602),(1243,12081045676),(1244,9224214307853307166858),(1245,693273021171880193123770572810),(1246,113810124955694),(1248,824246153117778054),(1249,100615985488010),(1250,8781587041617827709063),(1251,8781487944834846146698),(1252,132505379938511),(1253,7969961829224621981831),(1254,1071960626908471438),(1255,1499200),(1256,1071953479747092526),(1257,1013416029702013078),(1258,1085491220020134095),(1259,8892118868581690892434),(1260,9335178535359059861691),(1261,4868293345967603203088656224075916),(1262,1076474122610204806),(1263,8966131047950527881366),(1264,8486470663288824971398),(1265,116008879734918),(1266,7969961830324536705174),(1267,1013428127551529110),(1268,1094495120404332698),(1269,1040449725315760270),(1270,968390482010407111),(1271,123709890977992),(1272,118211594215559),(1273,995413729243398294),(1274,995413729243439254),(1275,1094498968963571893),(1276,589328978649871918264292065414),(1277,8855301946026721869968),(1278,123709622509772),(1279,1013428127618302105),(1280,968389382498336903),(1281,1013430876397363357),(1282,15101272268),(1283,100616455241779),(1284,126458468417626),(1285,1135040162575352020),(1286,9224218816399797379226),(1287,1094507216106094805),(1288,9335178535360402260172),(1289,864791196027125912),(1290,1099010265910542536),(1291,1080969475564863632),(1292,1126006022265364637),(1293,932356186829086879),(1294,1085491219147604166),(1295,8486326530506415587462),(1296,240188176272882659873069162527),(1297,515043509754858294182025461899),(1298,16040878255),(1299,132506252378321),(1300,87421711687819),(1301,66498041301227763498385548),(1302,1094477526070509718),(1303,123709555318944),(1304,83022926962826),(1305,1094477526070542490),(1306,9224241334398806737050),(1307,8818412964777196601498),(1308,123709823721632),(1309,1139548160517701693),(1310,1013397337668722827),(1311,119310837670039),(1312,29319845722916825407553568),(1313,8781582533070666449035),(1314,1094495120471548054),(1315,1126033512673812693),(1316,16376332457),(1317,118211594494102),(1318,127006881996969),(1319,968374537145081902),(1320,1126020317460406426),(1321,10551929440923711389721),(1322,1094498968359362743),(1323,27808651491856696322809878),(1324,1013430876196315281),(1325,1071983718934585510),(1326,123709488251030),(1327,9224362949183415107788),(1328,1441220604597633053),(1329,1126033512673747122),(1330,15348200029416728420384),(1331,9224358428539813773471),(1332,34155733486843123370377230),(1333,1085498367583846576),(1334,10551947470165694996502),(1335,869298093920878737),(1336,9298244511517265076432),(1337,1071983720075288745),(1338,8523206506205483950226),(1339,1292586425275514912),(1340,29319698112917294823981070),(1341,24181431311140196295327758),(1342,10551803340134145040406),(1343,16309403835),(1344,711654513233231905),(1345,1558330689396105298),(1346,515043509127709532471063355532),(1347,1040449725517127830),(1348,12765709902292852490266),(1349,932341341543014542),(1350,1071971074416271499),(1351,1013428676904296593),(1352,29319845736440270149648410),(1353,29319698112917294823981078),(1354,1085494518957400233),(1355,309517654212968340240143351840),(1356,1099010816136118481),(1357,118761685926023),(1358,1071971074416656519),(1359,16779190503),(1360,8486475169637500305608),(1361,71939572733229025648525512),(1362,111225344855148633803726895),(1363,9003092098339768557768),(1364,123709823836368),(1365,9335178535360133439629),(1366,118761685377159),(1367,130857387704489),(1368,14351832623166603354135),(1369,1126033512673501365),(1370,71939646596776410226475208),(1371,8781690634858376126599),(1372,134156593717464),(1373,8781587041620982030471),(1374,72846562322416266622124232),(1375,139104530301148),(1376,1080992019110232231),(1377,1126033511599759541),(1378,8265118743802991411383),(1379,12765561280205473407007),(1380,1013428677173059743),(1381,8486515702034146640072),(1382,87420973490319),(1383,1040450275608510671),(1384,132506990731472),(1385,87971601760395),(1386,10551893412126692425745),(1387,827009236169709322316370542671),(1388,8523391177432659263695),(1389,8781632078167615832262),(1390,9298244511517264969932),(1391,106114483200145),(1392,309519165813032273038830600224),(1393,1292595222710714416),(1394,596756919013758955509357445152),(1395,119861331779735),(1396,75566866831521262576779476),(1397,544757696257681158551681302668),(1398,123708816728209),(1399,95669055742095),(1400,1085473625149415592),(1401,1094507216106094773),(1402,127008761045161),(1403,981886983818403975),(1404,1135039612752470224),(1405,97019654687312215718232095),(1406,118209782145162),(1407,1040449724778430602),(1408,1094498419207758029),(1409,1071983720075436198),(1410,1094507216106168533),(1411,1878069771875614780),(1412,309514329630174497402702397472),(1413,4612208486017445355549),(1414,73450766932766155022647471),(1415,1581228),(1416,827030387648830269847115128846),(1417,594278925418207446325822873647),(1418,589328979830612178112788103307),(1419,589328979978213152850253021384),(1420,157784281153568),(1421,118761684787223),(1422,8781442908837834277003),(1423,1008893188151312417),(1424,198467486580808),(1425,123158188458017),(1426,4169432579004432777248),(1427,12765709898993713274909),(1428,118211594018951),(1429,47754340973901202896142350),(1430,1071984270166999079),(1431,972895731106177177),(1432,139103053611165),(1433,1085466478122434705),(1434,132503232192657),(1435,12323505958480165519374),(1436,8929206035155875692742),(1437,1085494518957662409),(1438,1071983720075550921),(1439,76473450493247045351481520),(1440,1139544311555875029),(1441,972895730301067417),(1442,1139544311555645621),(1443,130305953980587),(1444,116009685147786),(1445,76471457997163262328856714),(1446,1139516821147566234),(1447,1040450275608019079),(1448,75566792792319196128297106),(1449,29319845686869884500394006),(1451,132506252443808),(1452,1085491220020125856),(1453,1089990971021205705),(1454,8929264583050610270409),(1455,619043167772330620927201624268),(1456,12684984487),(1457,1139514622124392616),(1458,121510733349021),(1459,194068164870176),(1460,3579082725450198777888),(1461,7711175922556344959008),(1462,1040450275608092807),(1463,3874275668825586860071),(1464,8892371099298955641000),(1465,9335178535360469369037),(1466,8929061901822569136274),(1467,8929264565456209174663),(1468,127008023060630),(1469,86441553765684210439553055),(1470,14564384972),(1471,127008761307337),(1472,1040450275608289415),(1473,12987070831177098764368),(1474,71939646596776410427867342),(1475,1135040162575392984),(1476,9298249016766092779736),(1477,1135040163179331785),(1478,12684984488),(1479,1441220604597854240),(1480,1094495670428213395),(1481,11806479192865622065184),(1482,70126220951342823417364654),(1483,70126220951342823417389230),(1484,138554707157193),(1485,842273746773524627),(1486,12282396844),(1487,139104663994536),(1488,123709488210123),(1489,76171255940843682332836040),(1490,1139514621654532253),(1491,139100905865373),(1493,8892393620597372199057),(1494,1085495067303846033),(1495,596756919013758955509357436960),(1496,9335178535360200933549),(1497,10551785325185745502233),(1498,1126030213669077197),(1499,1139544311086129367),(1500,626471110829816136789755789499),(1501,9224358440085692678298),(1502,9224466514930870706330),(1503,133604757168309),(1504,9335147008512400982216),(1506,932332544577454225),(1507,1044962122311327951),(1508,71939572746743123132670154),(1509,1090001967211135142),(1510,1139542662556877013),(1511,932325396946477190),(1512,113809252556943),(1513,1085495614979235974),(1514,139104664256712),(1515,9224218816399394660499),(1516,34156139337730741036646417),(1517,9224358436237267411083),(1518,8929206035155875651785),(1519,1071971074416402571),(1520,8966158069548157690003),(1521,1008927827197239452),(1522,10551929453568162258958),(1523,819750800968704143),(1524,121510599155912),(1525,972895731106373779),(1526,1094493471136735379),(1527,1126033512673747154),(1528,1126033512673763541),(1529,9298244511517264969931),(1530,1085494518219399373),(1531,1135039611477287116),(1532,1094493471136538771),(1533,1085498367650955433),(1534,914318695957930123),(1535,8781582533071002132619),(1536,851282596369686674),(1537,1099011914909573335),(1538,121510196502728),(1540,34155991763778153507848224),(1541,8781695141206782566535),(1542,1089990971155439762),(1543,1040450275608486035),(1544,1094495120403849351),(1545,1139543212782157992),(1546,100067437764751),(1547,130306356682952),(1548,1589832797848731696),(1549,34155991763778151293124625),(1550,1085487371528036553),(1551,824246703410593939),(1552,73450545562828421784527052),(1553,16980492475),(1554,626473226708259384671908585664),(1555,72846562326917117336223944),(1556,16980517057),(1557,1130536013125140678),(1558,123709622460623),(1559,1130531064517427412),(1561,9335178535360401998001),(1562,9334894775043940892811),(1563,824246703410585742),(1564,932333094467453073),(1565,97318457401482),(1566,12765561280206010277917),(1567,972895730904776839),(1568,48362899542837422411882630),(1569,4612122915974116933661),(1570,309514329630138468604877996049),(1571,309514329630138468605683433504),(1572,123158188507169),(1573,589325352868681384936845983882),(1574,14020088505352482938909),(1575,8781618566815152193671),(1576,851283145454321821),(1577,103916399558813),(1578,1842004685268148230),(1579,123709890822301),(1580,1013428677374443677),(1581,133606837903547),(1582,1139531114798727325),(1583,29319808829438023770046493),(1584,5132004284896811607564590490239115),(1585,309514329630138468605683425297),(1586,8892402596458196713614),(1587,8781582535272575656075),(1588,981904030141407378),(1589,69520872399639044158505094),(1590,1126020867820175507),(1591,1013397337870123150),(1592,1013412731167154318),(1593,936862535235526815),(1594,29319845736440270149992480),(1595,1013430876330262673),(1596,1094478076094660755),(1597,856720401243413320762238025787),(1598,128106460790951),(1599,133605830910133),(1600,1008911880251736097),(1601,1126003273486385299),(1602,8892402629995650326701),(1603,130306960498860),(1604,10551947455322220896270),(1605,10403111055),(1606,12987070831177367224352),(1607,7933036814230610911367),(1608,8781618567368733237383),(1609,1139531116342476954),(1610,1094498968963309715),(1611,71939166918371302432096395),(1612,113811198722191),(1613,1657454962584191024),(1614,972895730300936330),(1615,986406526565638286),(1616,9298023808193931911324),(1617,8929206034601757237383),(1618,98416425255046),(1619,4665494015382181712954255909929094),(1620,130304208887976),(1621,8265118723458603384976),(1622,8781487944834846253198),(1623,69521315270132644193656966),(1624,1094498968963571890),(1625,1089990971021189321),(1626,73450582456316567458594962),(1627,71937949280120804455039111),(1628,1135009371148263485),(1629,7933036814229268979851),(1630,71939609680754869359984774),(1631,11806208973588706598929),(1632,968391031765778567),(1633,67707557569739948162424879),(1634,968376734960574611),(1635,1040455773166624934),(1636,75566645362495540570570894),(1637,986376289995858059),(1638,1040449725651321031),(1639,69823804979453883109982342),(1640,599232499111764944048062873734),(1641,9261233907786281304210),(1642,16980533486),(1643,626473226745148367570164220060),(1644,42041784876348427154792627861454028955),(1645,106113677910032),(1646,594283158208386356740013293710),(1647,8781695141207319634086),(1648,102266461077675),(1649,128107534688406),(1650,8744666513181148037259),(1651,175934745837600),(1652,599232499111764944048062873743),(1653,102266259726479),(1654,1071983720074961031),(1655,986391685037899935),(1656,76472638732920062094139546),(1657,126456320933946),(1659,75566792936451978873495691),(1660,963870386017198219),(1661,824246153319137418),(1662,1089992620221554834),(1663,1126034063570550962),(1664,16779190479),(1665,8486511180284925698087),(1666,1135039611141693582),(1667,1085498367583994022),(1668,1013428677307007133),(1669,1040445877024710791),(1670,9335178522163913654445),(1671,71939129979843859599966346),(1672,130304812941480),(1673,1013430877001736352),(1674,121510666264714),(1675,1859699),(1676,1049465171377447046),(1677,1035947225669755014),(1678,1139544311555645623),(1679,1085498367919390921),(1680,927828394320977935),(1681,13577312602188029493265),(1682,34154552692529633180172302),(1683,8264843975289668640829),(1684,1008911880251637793),(1685,5801279234161443803717103689916438),(1686,8855274911783164182555),(1687,12987070831177165439005),(1688,19647073926776208520060942),(1689,119861130215514),(1690,7600923336362504347663),(1691,986391134678106271),(1692,788217906391621767),(1693,96217938935951),(1695,9224218816400669794443),(1696,133055739748507),(1697,824256598612434990),(1698,1085464278964977830),(1699,71939609680763667063554191),(1700,137451504312490),(1701,130854367387817),(1702,87421443252359),(1703,995415378779332754),(1704,69519986919886462005698694),(1705,75566645218362758362513550),(1706,1089998668676251814),(1707,990912328102273178),(1708,12081004697),(1709,96218677321870),(1710,1080977169931051089),(1711,9298172442926029996188),(1712,102815948431406),(1713,8006855307473752129680),(1714,8892402627797768110256),(1715,9224466535823470903446),(1716,71937949244087060774666378),(1717,8265123232005697019962),(1718,1860030631871332366),(1719,968361891486474387),(1720,73450730012249808406995078),(1721,6715407572583371096198),(1722,810745251451175057),(1724,968370137823658119),(1725,968374537145409671),(1726,1040455773300908239),(1727,1040455773166624915),(1728,8855301943827094438029),(1729,968383331963191431),(1730,510083890325488161882828259462),(1731,76170628652458287555674268),(1732,846779546430947482),(1733,98967926169768),(1734,12081045675),(1735,139104530301116),(1736,9335178535360401997996),(1737,9335151511560124850348),(1738,65289927304997658451706002),(1739,96217066512527),(1740,123709286916241),(1741,1085466478122492072),(1742,9335178530960275210428),(1743,71937949280123555516113068),(1744,1085497266528657584),(1745,132506990731440),(1746,7490215850328657715346),(1747,139104060137653),(1748,1085497268139327657),(1749,1085491220020134100),(1750,139104060407989),(1751,123709823746208),(1752,34155733486838174628413472),(1753,1409177),(1754,4908912642396202648349303235002568),(1755,981904029940023442),(1757,128108608520396),(1758,8043694749126906568850),(1759,16779108559),(1760,76171219038348886085648558),(1761,1085495067505451184),(1762,5091454329735835829346296296702086),(1763,9335151509361906786461),(1764,106114617442461),(1765,118761685573767),(1766,824246153117843594),(1767,7932924208295196156042),(1768,972895731106373770),(1769,8302021236950171861131),(1770,8597218685024632193230),(1771,123159664853081),(1772,1071953480082833547),(1773,8892344068353730928655),(1774,619043469819173951613336379526),(1775,8781632077617456857226),(1776,626473225306158197038409457805),(1777,16779108527),(1778,8855364996965891448886),(1779,106114953126033),(1780,8302025744398761451680),(1781,1013428127618662560),(1782,7600878300365559554063),(1783,12987016787981637378080),(1784,619039843189415175948126568586),(1785,73146875099735434166681735),(1786,126456320155706),(1787,4612208486566060097565),(1788,752189109372567687),(1789,1364644019581943840),(1790,12282331304),(1791,8781717634463827353766),(1792,16175194158),(1794,1499308),(1795,824246703410618515),(1796,1094475325906346131),(1797,4827783003981522143641270916038790),(1798,589328979830607654717857292422),(1799,7084252339176946802713),(1800,720663362090942603),(1801,16309403867),(1802,8855450582408893153424),(1803,824246703410593945),(1804,8265069165717538734161),(1805,932341339932188806),(1806,936862533691826311),(1807,824246153319178382),(1808,9298244511517264969869),(1809,9298023757610624966720),(1810,8043492070650799120522),(1811,589321724873593299405102047376),(1813,1094478076094898346),(1814,9335178533709792370861),(1815,1013431426757615773),(1816,1040455772025438313),(1817,343044506834266502988839716224238173159562),(1818,56826413428426639160983694),(1819,842273747646120104),(1820,1135041812513841332),(1821,619035913590084008211354206364),(1822,76171255940843682668413128),(1823,1099011913835569335),(1824,1094495120471548039),(1825,15089576277628300705802),(1826,990912328102273181),(1827,75564763632450092364177562),(1828,6899906541816393212058),(1829,6936818042713054355603),(1830,1139544861982556347),(1832,75566645218364407764328587),(1833,139100906021032),(1834,73146727512274246242238635),(1835,1094495120404078731),(1836,8523368657784717525126),(1837,10551929462364255281166),(1838,1099011912291958931),(1839,1139544860909068476),(1840,9224218816400804126867),(1841,981870484633411611),(1842,86446239585456102966550542),(1844,1884275),(1845,1982694),(1846,1139544861982597307),(1847,16242229430),(1848,16443080872),(1849,1491059),(1850,85768417288283),(1851,702645114417979425),(1852,711654509138894875),(1853,6862891406993494630427),(1854,1982646),(1855,7896044219949998620695),(1856,1441214007527866385),(1857,86864572850191),(1858,1013430876934234265),(1859,1085495067438088337),(1860,1094495120403939478),(1861,1094495120404390089),(1862,279803768724178316658479456278),(1863,19647258425742143007178777),(1864,720663361889624199),(1865,11806425149670160719904),(1866,1441187618913247257),(1867,197919140020263),(1868,99516406751371),(1869,8265069139324829949967),(1870,10588994098295986184221),(1871,292759816382890001),(1872,932341341542989959),(1874,1076485117055426698),(1875,10551749296938616569873),(1876,5801308950768048777645503533146144),(1877,1013416029702013070),(1878,7895918079570966880271),(1879,1837537373954220104),(1880,1288112508703596570),(1881,1040445877024596103),(1882,788217906391629969),(1883,106390084321065885076029457),(1884,8781582520977380950155),(1886,71938724056882700748931207),(1887,6752228994339786866833),(1888,8781636581767242694795),(1889,1085487920612253835),(1890,14020088509750865256508),(1891,1013428677307007121),(1892,13577312602188029632529),(1893,75566829861467523177136274),(1894,1094507216106168529),(1895,16779190447),(1896,1013428677642551441),(1897,309514329630138465305336471574),(1898,1013430876934668495),(1900,6936768500368373817357),(1901,1085498367181136048),(1902,139104530170044),(1903,1013431426086076573),(1904,123709018079389),(1905,1139545412074086607),(1906,950361788171845811),(1907,1139534415280013472),(1909,12322825909438941618190),(1911,66497856833793073716871316),(1912,120409073868934),(1913,623997344747949569275357003930),(1914,75564763609934842066780294),(1915,102816619585650),(1917,8781582520977380917383),(1918,14508844000472858901004305),(1919,19646778733835032893505553),(1920,1445673074652561422),(1921,1071953479478657070),(1922,1071953479747289134),(1923,1491031),(1924,2398346971400487747601),(1927,132506654843053),(1928,12323352894371313352751),(1930,132506788987052),(1932,515043810768819082324989821067),(1933,871585958027251671998940250144),(1934,8781492448434943303822),(1935,34155069282436736744677398),(1936,1040432130646196270),(1937,10551893420373096783894),(1938,86441406191725022686732313),(1939,16980549746),(1940,76473782557161118972428500),(1941,123157516910679),(1942,1950094375933706257),(1943,1589806405744066577),(1944,113257281757265),(1945,4868253706496062682078940643065888),(1946,23878683284360327426474001),(1947,126457663111246),(1948,1884215),(1949,1884342),(1950,126458871070816),(1951,7084387477404552478753),(1952,34155991763780352463994912),(1953,9298140877039728304144),(1954,8265136755452319170704),(1955,794777152295140920940162179086),(1957,8043492070650799079567),(1959,34155733486838174628306976),(1960,126456052187152),(1961,1585388571379499040),(1962,138542827675707),(1963,29319845736439718850330655),(1964,1753270),(1965,85766269542459),(1966,309514329630133965006056054801),(1969,126458468679770),(1970,126453501583376),(1972,86446239720618525129564192),(1974,8043744286519219970071),(1975,1657452763560935472),(1976,1855545173246074912),(1977,1022417731935420554),(1978,981871590655615111),(1979,96723363809133160428855328),(1980,8707655931444491026493),(1981,113261912186958),(1982,6863008500583537827867),(1983,1982551),(1984,37782510941182860168790047),(1985,19647073926784454924427278),(1987,62870046285209169762017416),(1988,1753143),(1989,4908885398647324667572932530233478),(1990,131945757810735),(1991,131947905556559),(1992,131955220553809),(1993,65591937173778705698422924),(1994,9298244511517264814256),(1995,138553095626845),(1996,41875144472763757057525538908229812372),(1997,9224471048769685110966),(1999,8043645193034236928064),(2000,1139543212379734221),(2001,10551803340134145040398),(2002,8486186877131357364311),(2003,1504315530608689166),(2004,7600896314764337471503),(2005,131951059410991),(2006,708177872841491411418101317646),(2007,10551974491763392094230),(2009,8892402629995583348912),(2010,126458199785502),(2012,864774697848676383),(2013,711652310518341665),(2014,126456052252696),(2015,79170139185167),(2016,12987642854850899410976),(2017,5801279234161443803774831741747232),(2018,9298140900131283918875),(2019,9298239962829606887517),(2020,9298122867041077305433),(2022,1035911483689214039),(2023,8855139800492855271457),(2024,465519862336850895076083253388),(2025,7600927850414807457873),(2026,133606166716623),(2027,8965959893569615552647),(2028,8818584116958682472598),(2029,8117414155483744403483),(2031,66498041301226114029617291),(2033,708167595791243854139286085654),(2034,16040878247),(2035,8117553796212875042955),(2036,708174246064032542235635736590),(2037,131956831314032),(2038,1080995317645164591),(2039,1089998117846769830),(2041,1040450275608486038),(2042,5801308950768048777592174132060182),(2043,8523373161384681005198),(2045,8043618171433854951451),(2046,111527207249060129654824974),(2047,279805884750195533073965260814),(2048,1035937327380496551),(2049,1753191),(2050,86446239585456102966550550),(2052,117658348314654),(2053,1884374),(2056,8855401009271242760281),(2057,8855139796093801996316),(2058,131956832125040),(2059,126458199769116),(2060,824246703410520199),(2062,6752228994339786801286),(2063,8523364149783822516363),(2064,8966104026349407748235),(2065,932332544376094859),(2067,8043483056850581823504),(2068,716158662213771398),(2069,1753203),(2070,1982678),(2071,932345738918355079),(2072,869297544030838929),(2073,708171221535739103332985470998),(2074,119857236893723),(2075,16040910894),(2076,76170370064718250629636177),(2077,1094495670428688586),(2078,8458383848191200402402401539301402),(2079,11584825526706189361181),(2080,11585118260681968443421),(2084,1878120897555611674),(2087,8892402600856377434251),(2088,864778000075071521),(2090,73450729886136376067539078),(2091,6752224489640446550161),(2092,69521167570066619963170950),(2094,554655172496277458115187900559),(2095,235299850911776),(2096,8781587041621317828747),(2097,968376736504135827),(2099,62871558931738411075223692),(2100,7932924206644854997131),(2101,824246153520562329),(2102,599232500292500697545736077446),(2103,1085481323207377038),(2104,175934745739296),(2105,75566829879486317652721811),(2106,599232500034115663481835536518),(2107,139104395944111),(2108,8892402616801443791046),(2109,71939572733228472402534534),(2110,1126033512673271955),(2111,1288116356994252822),(2113,1013397337870090382),(2114,1013430327245922507),(2115,7637789812264853946506),(2116,7637789816663504404615),(2117,15973703867),(2119,8929206034605582499975),(2120,1071983719471431846),(2121,1040450824827355302),(2122,1094507216106184915),(2123,986402128519151755),(2124,9224214307853374275723),(2125,9224362949183079178379),(2126,73451099014695726731665608),(2127,4462655056206179551408873255616652),(2128,9224466535823470682259),(2129,5132068673496845605837259496849564),(2130,8929237561452778873033),(2131,619036518643411236267651883142),(2132,76171255940832136789590160),(2133,1049465170840576134),(2135,39548995546995263852230228404205830286),(2136,8966158070098450620623),(2137,83566574952471),(2138,9335065932723656450247),(2139,702645114417717281),(2140,968361891486376071),(2141,1013430327178821832),(2143,7932942212797027139718),(2144,8855121781696299016225),(2145,119860459298951),(2146,73450766923757856256327884),(2149,619043773083822181927989199000),(2150,911196412064095052748571549750),(2151,72846562322416266823516366),(2153,1094498969097773234),(2154,1013430876934512799),(2155,1013428676837245085),(2156,569514986882342018429739950214),(2158,972895731106586825),(2159,954879131560116373),(2161,41875550106098430973608688668591390752),(2162,534854175943384603354314457224),(2163,1445775333328044058)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2573931,get4 s2573931 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2573931 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x35742d183b50e8d 0x33140048a29063e 0x20547498854876b 0x41442d287470e1a) (w 0x14944238379076a 0x6741bc82b50a12 0x8dc3f081a1034a 0x20144b28391071a)) (q (w 0x2c420f82110e72 0x246a15acb0d0aba 0x41c18f8d291a42 0x141c42e89db0396) (w 0x26e43288a9b1652 0x1f8415a800307c2 0x6740d283910342 0x2c4402896506f2))) (q (q (w 0x1641088739083e 0x214446941a5961a 0xed638683ba856b 0x3574327891b8e8e) (w 0x74418f8815108e 0x1f840b58a0d03fa 0x259632490ca8c9f 0x8dc4dfc3591b2a)) (q (w 0xdc41b988a90502 0x193c63f88e718f2 0x2ca62ae8739100a 0x5439b896506e1) (w 0x2d3c55684a30242 0x1f845948b6d1536 0x1ce4402843f086e 0x205239bc805056a)))) (q (q (q (w 0x2c8c49ec5a7127a 0x28a418f88471aba 0x72c57783771152 0x1e3a4b2c7e111ba) (w 0x9d40268f3513b6 0x1c4df83769537 0x20546948a9a937f 0x8dc4df804d13b6)) (q (w 0x25943f08c7f0f8e 0x31fc5ce839106f2 0x17ac2ec49658722 0xc1f08237193a) (w 0x6741c881a112ca 0x10fc21b88250e6e 0x157439c880518fe 0x259647387c68e6f))) (q (q (w 0x21243e987bb0f49 0x3c8a3ddc8110fde 0x1f643d589bf821a 0x3d3c40a47f58fea) (w 0x16943a388910fea 0x1c7e881d10f76 0x1d3c63f896511ce 0x149446985090fc2)) (q (w 0x7743dd464f8c9e 0x1eee40887d30f4a 0x14243a7816b0eca 0x211c6fd82b08ecb) (w 0xc7c0e7827500ea 0x7440fe812d06e6 0x3a3419c87f292cb 0x224c15749db8fae))))) (q (q (q (q (w 0x247444887f513b6 0x25943dd85a50e8e 0x1d3c3b28fd103a2 0x193c00288510fc2) (w 0x31fc21f87390aba 0x1cea157c5250a12 0x1bd43b788d50d3a 0x176411c82b30de2)) (q (w 0x194c18f85eb0cba 0x13e45738a29046e 0x72c0e487c700ea 0x2052327c7e118fe) (w 0x1c3444887f51d26 0x1eec82885a50e8e 0x149428487e10c9e 0x92c2ec464f904a))) (q (q (w 0x193c1f082370bd6 0x6741c881a1122a 0x31fc39b82af06f2 0x6945238593100a) (w 0x1642ae8739161a 0x20fc20f82110162 0x9cc0cd8dc8834b 0x2092157c38906aa)) (q (w 0x1f841ab855d1626 0xe2415782b51432 0x1640d28739100a 0x69620f82110162) (w 0x3cea157c16b1af1 0xecc42942b5834a 0x234c0ce8ef48767 0x29fa0cec3131af6)))) (q (q (q (w 0x16e4850819d0c36 0x84420f8805056a 0x2c602c81a50162 0x2a820cec19b0785) (w 0xd6a0d2c4d309b2 0x134c26f8bbf1492 0xad626f8a148423 0x107e24882090b69)) (q (w 0x193e3e081f11029 0x1bc63d781ed0ef5 0x309239bc5a7108d 0x41740e747398a3a) (w 0x1c34673473b8392 0x320442382eb0e8e 0x14242928ae70e76 0x335c66c8a1506f2))) (q (q (w 0x378c2dc8b410ca6 0x198436b855d1d9e 0x164058873917c6 0x24048822685d7) (w 0x2b9c0e78c610392 0x6943298cd92196 0x198402c860f11ee 0x2c436b8cd517c6)) (q (w 0x84626c82108e9f 0x1d841378acd0195 0x357449e4765846e 0x1eee423831f1cee) (w 0x39743a787e10eca 0xe3c1bc82eb0aba 0x10dc3308cd70726 0x1b5c1088595087e)))))) (q (q (q (q (q (w 0x1d3e02c80b10e72 0x1d9611b85ef1b51 0x1d8413780d10f75 0x1d9472982210fc2) (w 0xe4c21b843f0e9e 0x16541bc86a5071e 0x1b5c2ae821119ae 0x16405887390cc2)) (q (w 0x2d8c66b421185d6 0x1b5c02c81a505d7 0x10fe5f180b10cc2 0x10fc11d84d305d5) (w 0x8442928a4906a2 0x198436b80590e72 0x4cc67142118162 0xbae10588ff1eea))) (q (q (w 0x335c50a84d30475 0x320c1e182eb17c6 0xd5c6548c33169a 0x2df43438a49069e) (w 0x30a41c58e6d087a 0x198436b80590422 0x51c47242118162 0xc5c671889f028a)) (q (w 0x16e4153894b2196 0x1a1c2f485ed1b26 0x1644330839516fa 0x6745a641459662) (w 0x5141a78ca91866 0x2df42f886870bda 0x16341ca8bb91662 0x198410885910b1e)))) (q (q (q (w 0x51605880590dae 0x67640589770f99 0x8465de80511c55 0x2410883931c09) (w 0x198471f84bd10a2 0x51436b8d1d0b72 0x1bc202cc0590162 0x6946da40b19366)) (q (w 0x2d720a2c0591542 0x26d211dcc571c5e 0xbae12783430602 0x2f220a2c9ef0289) (w 0x14743088483210a 0xe601c8024887f 0x26da2c7caf3046d 0x17b415086870cca))) (q (q (w 0x195a2c8cedb1a3e 0x17c633184d31426 0x345217ec2fd0c6d 0x1ac46e28aa30006) (w 0x23fc50285908c6f 0x15dc57488f7144e 0x1a2433085850b12 0x1a1c2f688fe8b23)) (q (w 0x164633085910a3a 0x1e62352cf7b1039 0xf2c31246d78cfa 0x18963088dab0b5e) (w 0x39ea378c8ed1879 0x1e1a39cc1b514da 0x1f40dc474f9d5a 0x1d9620b88fa8ec3))))) (q (q (q (q (w 0x39623ccc0191945 0x3d1c44a47bb955a 0x1132428c089059a 0xcb471c48939636) (w 0x17c0d4489f9572 0x23962bb8b5a91a7 0x1c6211dc5790475 0x2aba476c5110a26)) (q (w 0xcb41ad49158b76 0x12262448fa0927b 0x8dc513860115a1 0x281455c83490cd6) (w 0x2e3a244c3450912 0x26de450896590c6 0x276e43087051725 0x32fa54dc7750899))) (q (q (w 0x1132557c1571e02 0x23c22f47298e52 0x2c4e0948982961b 0x1d542d3842d0c41) (w 0x30fa58dc46f0e7a 0x2242264b298262 0x11942b085a69683 0x2d5623a80b8969b)) (q (w 0x25b1cce30be5 0xc447254ba98212 0x2f0e3098c649773 0x6e2603c1771c8d) (w 0x309603d88999132 0x30c600180070269 0x29aa619c4bb150d 0x1040004a6b8c1e)))) (q (q (q (w 0xacc15880d50022 0x21844398f23036e 0x180464242b18112 0x31863358ab8987f) (w 0x319656882a114d5 0x3216002876b13c1 0x722651c68d153d 0x3040d84ce383fa)) (q (w 0x33d65ff80088183 0x3e1a68fc09d1785 0xa943044d3d811e 0x2c760038b1c9aef) (w 0x364e02f81690351 0x6e214cc299050d 0x25642d44da99122 0x355a6dcc46912b3))) (q (q (w 0x23478e4d578302 0x37ee7508e1a9b93 0x380e18880e306ed 0x386e3c181db0f39) (w 0x1092714c9990a7d 0x93c2ee4425809e 0xdae1b581ce9c7f 0x2d82725c48318c9)) (q (w 0x28b45198bbd052e 0x3142504b618d22 0x152e2a5845a9c9f 0xa8e14e82a301a1) (w 0x2e122a0c7330a81 0x2f2a5c2c5e30c1e 0x3832733c2b719aa 0xa1414480030142))))))) (q (q (q (q (q (q (w 0x35266a489968513 0x38362f782691b85 0x370c2ff85ed162d 0x2c5e308863314d6) (w 0x1a0435486370d5d 0x2c5c2f685e30c52 0x2f7c05080568c53 0x194a31bc41d151a)) (q (w 0x430c5e44b178d12 0x370e56d8b7d1a36 0xd82736c68b14bd 0x2d7a147c291051e) (w 0x15422142918aee 0x36642d94b5f808e 0x7747924e778412 0x3a363448f289cf7))) (q (q (w 0x3b9a750c8c30fc1 0x16c2751c209083e 0x1a1a756c58d0402 0x3aee55c8dd59baa) (w 0x1a1a260cdb50981 0x183c48a4db58cd6 0x1a1a48ac5ef12ba 0x189e31382370cda)) (q (w 0x3b5e0b285411141 0x1f8276dca990d5d 0x319411b4d4b9a96 0x245433688251392) (w 0x2e7a48acab918c2 0x18bc34386011c1a 0x17bc6094b9f8c22 0x3c545cf4c13973e)))) (q (q (q (w 0x30d60be8c349c1b 0x1abc1ad84d3165d 0x106445683cd0cd6 0x27c546845d162a) (w 0x30fc6c78e6e86b7 0x3b9e3088c131c1a 0x1e344c288611d4d 0xeec33987050faa)) (q (w 0x39341a58a8110ae 0xb1c77386811b8e 0x363c16d87e105da 0x30fc004835b0c66) (w 0x17b42f78c131c1a 0xd6e40a8611173e 0x18a2726c6810d51 0x3934345876b17d6))) (q (q (w 0xb6c5cf835b1cde 0x18cc7068c3f1b1e 0x20da1adc6111826 0x30fc6c7835b1102) (w 0xd6e60986111c1a 0x39ba314c7571cbd 0x335a3b5c35b068a 0x3b742f88b3111fe)) (q (w 0xd14314876b0d12 0xd6c33683510652 0xd6e5cf85ed0bde 0x3b022f8c9771029) (w 0x24541ad476b813e 0x1c2c46a873686b7 0x16c06984128e6f 0x654563800f00ee))))) (q (q (q (q (w 0x200439c8c89032e 0x1ef43e9878b12f2 0x23542d38e531076 0x1c2c43088e90d76) (w 0x20541db87050e0e 0x118c38083791a52 0x121c241847908fe 0x1804313400f86b6)) (q (w 0x16c5d2800e80b7 0x1d643de400f86b6 0x205202dc8111002 0x1cdc4028ce71eb6) (w 0x118c3008d9d0d1a 0x121c2418d2908fe 0x19ac76d4077846e 0x34e23f89c91662))) (q (q (w 0x3e1ad800f00ee 0x3c4e4866b1491 0x1ce43ff400f86b6 0x2a646d34077a00a) (w 0x1d1c448866d00ee 0x1e820cac4630b4e 0x211a0cbc10713ea 0xd441a28197032a)) (q (w 0x34c3148edb09a6 0x19b43eb89c90652 0x120c694847f001e 0x39ba007c35b090e) (w 0x157411b8601157e 0x3b8c76d83291492 0x2f0c50f40d38aba 0x41c03a83011652)))) (q (q (q (w 0x4014732835f106e 0x65673188610df6 0x16e02d83b71f3d 0x65614b83790329) (w 0x1ebc3e985650fa1 0x35ac02d8705032a 0x2afc34682370746 0xd2454c87010d4e)) (q (w 0x34a423c847f01a6 0xca41bc84870906 0x3c2ae8ee31db6 0x39ba007c35b122a) (w 0x73202dcd010d12 0x8dc19f8dc7044e 0x343a069c0a90586 0x18445e980230006))) (q (q (w 0x140958b74832b 0x1adc5898008832f 0x41ec0e544138846 0x33446e3812f044e) (w 0x65c2098007046e 0x1a1c1a48611032a 0x89a0cac34b068a 0x33a411b8d511b8e)) (q (w 0x65404f80a51382 0x121c30889c901a6 0x1a3423c847f0906 0x2a641a486890d16) (w 0xd2c1a286870c5a 0x3c771805b1a02 0x209402dc91506b6 0x6560ee8e8e81a7)))))) (q (q (q (q (q (w 0x17520cbc2cd1649 0x3b2a1adcab507ee 0xb54310441382de 0x189e0ee8a5288ff) (w 0xe441db81d70f6d 0x13bc0da462986f2 0x1aee0ac8bb289df 0x18ce24386110c65)) (q (w 0x31c2380c6911779 0x2baa39bc16b1d22 0x1a343564739864e 0x2ee05d8f928eb3) (w 0x179e2f3860f0c69 0xdca270c4e10205 0x278c5df49158712 0x27062e3868692f3))) (q (q (w 0xbe24f1c0891f05 0x1a1a4fac233046a 0x224377493d927a 0x8ba377c2cd112a) (w 0x2dc13083f5099a 0x166437b86210b4e 0x1b3c23a8b1b16aa 0x21cc3aa86f511aa)) (q (w 0x169a117c2cf0566 0x14bc54743f588ea 0x1b3e29488ff0a5f 0xa541508d8f1a91) (w 0x19ac3ee46f78d1a 0x3642547c5af0d56 0x117a54cc2350cda 0x1da41b74ab5982a)))) (q (q (q (w 0x3ac261437186e2 0xdc23b4c4d30a8e 0x8d434888f70662 0x43343f3430f861e) (w 0x2b1e4f785b08663 0x118258dcfab0565 0x27e41624b3180aa 0x16a4366874093f3)) (q (w 0xfe45f44b9f816e 0x155a1fcc45d08be 0x5125d2c5531b4a 0xd25d9caa90a3a) (w 0x99405e8013029a 0x16d420585db08be 0x185429685e907aa 0x185c676896e8027))) (q (q (w 0x2f643283b6806b 0x53642c85670f81 0x201a205c5311d8d 0x20422edc84102ca) (w 0x12e47374bbf9f72 0x18b402a825897a7 0x2f1c4f583db12c6 0x274001812f1976)) (q (w 0x258e1528c8684b3 0x410235dce9d0d75 0xffc2504beb91de 0x305634584229827) (w 0x2a9261fc67310ad 0x2b8c0db4aa58d7e 0x10d2571c07b08ea 0x1dc449f4435885e))))) (q (q (q (q (w 0x2f5a643c0070306 0x2a947494bd781c6 0x125e4c08496954b 0x28e24c0c2c50fc1) (w 0x47c08a4a398402 0x32260748f4a822b 0x368a060c0c50181 0x21a456a4cbb9b16)) (q (w 0x366c6a24ad585aa 0x2efa121c30b0486 0x41443d287d303ba 0xee44708ec4977f) (w 0x2bb41098dae91c3 0xb3440a4d4598ae 0xa6614c80ca9a93 0x36763ee8c2d1799))) (q (q (w 0x162434683931a19 0x341e3078d069a1b 0x36965be85330269 0x2092565cacb106d) (w 0x40444244da78c22 0x383626a84c69b5f 0x113a140c2810551 0x2382227cf2312be)) (q (w 0x1f6c3e88e4d859a 0x397e3ec87d30f96 0x20844058e4d103d 0x2042726c8271056) (w 0x38644244d279a4e 0x3e5c4234e199aba 0x6140b9898c9cdf 0x1f54784878c9d1f)))) (q (q (q (w 0x1840634e9d9026 0x3d3c41a40618006 0x1f7c58f8efc818f 0x188a3efc1b30f16) (w 0x13bc5934d499a92 0x1f5c474886102b2 0x1a5c7bb44ef8e0a 0xd246548cba964f)) (q (w 0x38ac1088f7512f2 0xdf43d986910e02 0x25e659383b706f2 0xc4c38083291de5) (w 0x294c03b81550d22 0x43c4bc870510c2 0x1ec43ca87b50f5e 0x19f427381d3202e))) (q (q (w 0x25e634b85371efe 0x13be2778a611029 0x21543eb88651129 0x241298a2d020e) (w 0x32a46c587e11b46 0x38ac0aa816f04fa 0x1a441c88bbd0422 0x21967bf8231046a)) (q (w 0x185c4918e511c49 0x32ee4308eb0964f 0x2c9c3f0834b12f1 0x1a5c29b88651de6) (w 0x8d4348881509de 0x104a34bcf7f0626 0x405c1c88bbd0b72 0x3dfc189869109ce)))))))) (q (q (q (q (q (q (q (w 0x104e27785370d2e 0x3c1a34bc2d90fc1 0x3b3463244138826 0x25e6236844c90cb) (w 0x20142098e051e0d 0x84c2428ee08827 0x139c1a387ea964f 0x5944b28a52977b)) (q (w 0x38941a587a69c4b 0x2ef440984e70fd6 0x2ef633c87d50cf2 0x2a446880e30399) (w 0x3946001907a9c4b 0x1864028896f20f5 0x2c740628a8c9d4f 0x2e6c0044b1d8c32))) (q (q (w 0x1f8215dc0a30576 0x13e468d4ec1849e 0x3d8c5de88529d9b 0x10bc22f4bbd8cf2) (w 0x2fac53e442f88c2 0x39fc77e4beb8f82 0x2aea73fc7810f92 0x3b1212bc2572002)) (q (w 0xd7c15fc2bf0c7e 0x1b6c37e895b0ede 0x18fe2b188a102ca 0x29fa4adc5cb1581) (w 0x845164abb9b4e 0x6c7eb4ac18046 0x380c14b8bd69b4f 0x2f5e5eb80089d8b)))) (q (q (q (w 0x26ce3eb89b31029 0x1f443d7903d0fb5 0x1c143838861036e 0x6dc81e86da9db7) (w 0x1f2c3da880f1036 0x2f5a76dcedb076e 0x3eec3e94bd78d22 0x295272fc7cb1cbe)) (q (w 0x380c0738ec51d4a 0x4152701c0070d22 0x2d8483e8a250b9e 0x1a440028e030686) (w 0x3f9453f4e038626 0x310a752c3130686 0x1e4c3bc8c438a1e 0x3a0c3c587830eee))) (q (q (w 0x20523bcc31f0e9e 0x1f7418f877912a2 0x74c30d845b1116 0x1414765854f0302) (w 0xe4c1c886830696 0x2d8411c8e0306f2 0x2b043f08a5514c6 0xcb411b82531b4e)) (q (w 0xd0c13286910caa 0x1de45954e838626 0x1f741a58b1f063e 0x6043ac845b1116) (w 0x3b2c3b481770a9e 0x1a4452a8a6302aa 0x9d46d38ac10626 0x1a0c5944b2b9c56))))) (q (q (q (q (w 0x38ac654861b1656 0x29fc70182531d06 0xcb41a1826516c2 0x1f8418986910caa) (w 0x23c647887cc9657 0x207c405882b0f6e 0x5f40c286150726 0x415411b821102e6)) (q (w 0x2aec1a38b2b0012 0x9945b08a7f1c06 0x197452a84a30686 0x1a447528655065a) (w 0x23c44154b2b8626 0x1edc1c9817d103e 0x2411b88e71de2 0x93430c818d1c56))) (q (q (w 0xcb459582ab0572 0x295432a84a30cba 0xd0c5b082651d4a 0x380c1898691068e) (w 0x1c14314418d94fe 0x1f340eb81b510c2 0x3bcc0aa880b0f6e 0x8d41c983130722)) (q (w 0x1f3a196c691068e 0x1ebc3e987971886 0x17c60e985f10f96 0x17c440d89770fb5) (w 0x222c3ee831f0ef2 0x4c47ba854f08b6 0x298c0838ac11b4e 0x16e452a83130d22)))) (q (q (q (w 0x2d4c492454f83a6 0x222c3ee8e8f1cbe 0x13ec76d845b08c6 0x4d40c280530096) (w 0xd2c0e9854f0012 0x295432a8a630cba 0x186430a87e10b72 0xde40838e03065a)) (q (w 0xc4c1c88ef302aa 0x1a441a382350726 0xcb40be8dcc865b 0x8d41c983911de6) (w 0x380c1898691068e 0xca455d818d173a 0x19e440e432d94fe 0x29fc6f186191046))) (q (q (w 0x1a441088bd70262 0x3b2a2f8c18d065a 0x18542a785b902ee 0x47c70183130d22) (w 0x189a2a7c12b0262 0x207416681dd10da 0x209c40587cd0f3e 0xdc414d8d8f0a9e)) (q (w 0x4c409585f10fc2 0x38ac0aa8bd7023e 0x63419687010422 0x1a441898abb14fe) (w 0x185441b411f868e 0xa420c6c11f104a 0x1ac42bb8a05151e 0xcb620b845a8523)))))) (q (q (q (q (q (w 0x29c1ee84170a7d 0x17c60c18b4a8a9f 0x17c2313c6130c69 0x2940e745f1800e) (w 0xf242568c928c53 0x189e2f786268c6b 0x604051812b039d 0x1f3e12687e08ef3)) (q (w 0x16e2228b7d00b5 0x4d2478c61120f1 0x1d5a492c4bf0972 0x2c344b34a8f8bd2) (w 0x2aee309904e92cf 0x2762108c6910421 0x198458b49d98d1a 0x2c5e61480d2961b))) (q (q (w 0x4a497c619125d 0x184c187401388fa 0x299e3498a66861f 0xbc2433c3cb10cd) (w 0x1a2433342f18c1e 0x2cae00290588ccf 0x426a621c61918cd 0x59c82b45758aea)) (q (w 0x32be0028cae98cf 0x364a68fc27f1a3d 0x82c39b4d9383fa 0x2f5e1088bd68e6f) (w 0x106a48bc005122d 0xc6ee441b92d6 0x9ce348827292d7 0x18da6dac5271b69)))) (q (q (q (w 0x1a4c60346378c32 0x2d2e0038b4a980f 0x34c26e6c2190815 0x8c40304d3183ba) (w 0x2c5658a8aa280c3 0x34aa203c26f080d 0x6cc7fa4d2b8366 0x397e1e4909c9bbb)) (q (w 0x6926a8c0051aa1 0x186471441a58792 0x189635886249c53 0x321a0ebc1d7155d) (w 0xa7437b4aaf8d26 0x321e0258ea68def 0x329a4b3c00312cd 0x5f47c54ca78152))) (q (q (w 0x1f1e34887c69d07 0x3ffa24bc3c9092d 0xb3c5714e8f88da 0x847668ec695c7) (w 0x82422e81cd0c2a 0x3a96242809908b6 0x25aa753c0211d99 0x1a4c67b496b8d22)) (q (w 0x321e0018c8699ef 0x32126e0c60f1b81 0xf2c24b4c858252 0xaee04e82ba892f) (w 0x424a747c07f1d1d 0x185c7334ecd87b6 0xb2c43481b69ccf 0x1494720486980f6))))) (q (q (q (q (w 0x3b9e2848dee9db7 0x42624cec16d1339 0x10f46c74ee9830a 0x17a472983cd0d56) (w 0x1aaa776c6610bd6 0x5ec57f4e539ca6 0x12e48108e890a0e 0x3bc6096850695ff)) (q (w 0x324277ac85d11f5 0x3fdc64e4c919116 0x331c67683db0006 0x305c22e4ef9999e) (w 0x191c27e4c1790be 0x3c1e10a85b09e03 0x1f82784c10f0f45 0x10c7e84bc39786))) (q (q (w 0x256e1fd895a9e17 0x1e9a786c07f0f21 0x363c7bf4f138cf2 0x20cc5de8df49e2b) (w 0x1e9c0878e9c9e2f 0x3ca636186569e3b 0x143c7e485630f45 0x3d1e27385a90b4e)) (q (w 0x3ae279fcf3f1001 0x198c1cd4eb98c32 0x14f439981b68737 0x1e8c08687ec8e67) (w 0x6ae7cc81aa9e93 0xe6612a82630731 0x1e0c3c98c470f11 0x311c3e54f4b8f02)))) (q (q (q (w 0x3d363e887c90fb6 0x1f3440f81650ff5 0x2ec65d886a69ebf 0x3d8640289731029) (w 0x39967328ffb036d 0x3d9e25e83170cb5 0x3dae00280070159 0x2afa7bdcfd30785)) (q (w 0x2afa688cedd1a22 0x3d2a152cedd054a 0x1e927c2c78b1aba 0xdf40ca47a59a62) (w 0x1fec405879f1f0f 0x1dea7c5c7e91ebe 0x3d343e587d905aa 0x1fdc69887ac9e9b))) (q (q (w 0x1e963d287ee9a63 0x20aa74dce9b0fa5 0x2244134f938ac6 0x128c35d4f998fb2) (w 0xe8633483a08d77 0xed2334cf93103d 0x32242a54f93858e 0x3e7685a84fc9913)) (q (w 0x1f826fdcdfb0589 0x7f480c4f9f8c32 0x3cc679886229f63 0x33f62ac8cfd0ab5) (w 0x2f6a54bc37d152d 0x1c7c0044bdb883a 0x136442e8c268e3f 0x169444d85a2984f))))))) (q (q (q (q (q (q (w 0x20440f6878a8b47 0x202a0f7c1ef0f7a 0xad244dc81708d2 0x11a440342b589b2) (w 0x189e17086269f6f 0x16942d484671d5d 0x272483080b288cf 0x38aa7dcc61107a6)) (q (w 0x23027ddc211050e 0x12446a24fcb82ee 0x14bc5f44fd39dc2 0x2fa612e8ec70a52) (w 0x12146cc8495092d 0x125e5768deb13fa 0x42ea576c34b043d 0x1a8c3174fd7887e))) (q (q (w 0x16434a46a38d62 0xc5434186589fbb 0x12f45f085b917da 0x183c6138b889fc3) (w 0x102c0e94fe58bc6 0x17ca058c1d10162 0xe92205c4010c5a 0xca434682ff1a8a)) (q (w 0x1a0435786a7077a 0x17a42f188ff04da 0x87c1a58e7c84db 0x130456543bd818a) (w 0x17cc34088c28be7 0x11dc1e385bb0be7 0x3652565c2fb0796 0x741f18f6b1c1a)))) (q (q (q (w 0x40b26a2c5dd058a 0x102c6a28c7d1672 0xef41078acb127a 0xf1c2dd82950462) (w 0x31417d84770796 0xcc435f8cbe877b 0x1f9c3d8877f0fca 0x24f42ef88570cee)) (q (w 0xef47568e850be6 0x1d6411882c705f6 0x3142dd868b0d62 0x1abc1e583c70b62) (w 0x1ab42d784770d12 0x16c41e0829d0542 0xf062008bd4877b 0xa8435686891cf9))) (q (q (w 0x2d6c41b440b853a 0xbec4618db5079a 0xef41e0840b068e 0x1a242dd868b0d5e) (w 0x1ab42d785b1018a 0x36d21dec29d0542 0x16bc1de8dab0c5a 0x16242c28dba877b)) (q (w 0xa741508f148783 0x17ce6c788568817 0x39aa205c40b1065 0x102c59c88ff07ae) (w 0x161414e82a11b1e 0x54a1dec3bd0aee 0x39e43d943d78656 0x56673187ff02b2))))) (q (q (q (q (w 0x20fa205c6611491 0xde41db46bf82ca 0x29260ee88148eb3 0x6a2565c1e115a9) (w 0x3df43f64ad581be 0x31f665d870497ab 0x40b223fc46d08fd 0x320c5d88e0d14ba)) (q (w 0x1ab414d836f067a 0x1c7a65dc68d0726 0x6141488641140a 0x343433586b31976) (w 0xdcc64186011762 0xe4c34686ad0536 0x1c7e16686208523 0x20da65dc62110a9))) (q (q (w 0x32226a2c68d1b7e 0x27cc7ce84f9025e 0x16142638d0d1a8a 0xe4c641837306de) (w 0x16342bb868d0536 0xa442c287dd0522 0x38347ce883693e7 0x28141488577122e)) (q (w 0xe4c4f986a9128e 0x245e686868d1b7e 0x3b147068f9d0319 0x1aa43598a05122e) (w 0x15dc1c98d0d13e6 0x63634684450522 0x11450283bd0501 0xef248bc3931a1a)))) (q (q (q (w 0x22ac03882a90d06 0xdcc19e89170312 0x186c730827d06de 0x343434686a90d66) (w 0xa442bb858d0726 0xaec71a4071831a 0xd040e182bc84fb 0x624359861b04fa)) (q (w 0x9f61b9836f1906 0x12c3598e350c35 0xa8414d827d06e6 0x16342bb818d00e2) (w 0x1c634683930522 0x40b447f89fd16b9 0xa442bb8d0d00e2 0x23fc5138da080e3))) (q (q (w 0x180450283bd0b0a 0x1c6686829100e2 0x1c4715829b1b1d 0x13c72c40718726) (w 0x63644088fb08be 0x2c6213ec6b11795 0x27a402c429186f6 0xaa60028d708543)) (q (w 0x29aa15dc6391715 0x1fba2c2cda30872 0xd1c82082b3066a 0x1b7c40886fd0de6) (w 0x1ec7d181d70db6 0x21243de87d3059e 0x186e05a81d51096 0x11d439e8d2f10b5)))))) (q (q (q (q (q (w 0x55c7d18a7910c2 0x1b1a354c7d700f6 0x17415981b91562 0x29e448e8891007a) (w 0x1d1c2fc85f7173e 0x16641678bd900f6 0x1f0c80987af0f8a 0x2d40ea861b0d52)) (q (w 0x11c41f785fa807b 0x1a742d38277099e 0x15bc1b083f5189a 0x1dbc37e815706fe) (w 0x3e8c430873d0db6 0xfc42fe405d80f6 0xfd4311828f0ad6 0x216c23a82cf15c6))) (q (q (w 0x1bf44c5873d00ba 0x3e8c36d86df10c2 0x1763eb807b02ae 0x2c008815d0d89) (w 0xacc0dc81b716aa 0x247444886d10276 0x6ea005c07b059e 0x8ac3da85e1068e)) (q (w 0x1d3474b822f12a2 0x18841f886990e26 0x1d1c3ae83f50c46 0x1f14167807b0016) (w 0x1743e190130f5e 0x2d40ea861b007a 0xfcc3a886228017 0x102c5c6403d87e2)))) (q (q (q (w 0x784434405d9dba 0x12bc28c85008277 0x206c0448d308377 0x2bc20eac7db1056) (w 0x22bc79f422b85e2 0x7a43de422f8776 0xa3e62b8a0284ef 0x27ba1b0ca8d2045)) (q (w 0xa9402e43f38a5e 0x1214241831e80bb 0x5b4748875a88e3 0x15ae30a8c0a899f) (w 0xd1c0e8902f177d 0x17ee09586288bf3 0x47a30dc615156d 0x30ec14c46a9888a))) (q (q (w 0x214c1c287be8533 0x16ec30d8836870b 0x38da362c445023e 0x3af2138c34304e2) (w 0xc12686190d8a 0x1b462188a9c8d8f 0x1b42389cbbd1065 0x185480546d1886e)) (q (w 0x1d462f1856a8e9b 0x2e4c42c47db90aa 0x186c7ea85ba9103 0x2bf47668b4e915f) (w 0x15aa48bc2530006 0x177c59249f38d0a 0xd2c2fc856b1407 0x1b1c3f089cf059a))))) (q (q (q (q (w 0x118c4c84ab1922e 0x2547b449919562 0x225438288611322 0x1b1455884631a16) (w 0x17e436387e1139e 0x1f6c45789170696 0x16bc3688ada9323 0x74459287da9563)) (q (w 0xec471985870b62 0x11840538ceb05f6 0x1f7423b88670846 0x8dc5588463090a) (w 0xd1c4f98991068a 0x177c2f583df0c2a 0x1b1400189cf0ad6 0x16ec3a888af122e))) (q (q (w 0x34542d7456b8c36 0x2e3c4318a6c8d8b 0x1f6e0028df28ea3 0x2ca2457c0032111) (w 0x15ac80549178a3a 0x271248bc9171323 0x1a1431749c58032 0x2a745be84330c5f)) (q (w 0x27ce30889911652 0x27cc23c8b7d1651 0x2ac633c8844953b 0x1d1c38689930f1d) (w 0x1f844e789f3090e 0x2a741a585f90d8e 0x3f342d44993922e 0x118c2b58ab11326)))) (q (q (q (w 0xd2c2fc883313e6 0x16a24c9c917153a 0xaac4f9c3b11236 0x21f62b5899310fa) (w 0x2ca4419834b1f49 0x21f643e856b0a12 0x1424155899313e5 0x21f433c88331652)) (q (w 0xcec3588cfe93e7 0x5444c48683153b 0x264c48b856b014a 0x2ac6594813107ba) (w 0x2afa12bca9d04ad 0x6ac0d480730882 0x95c0a880751cca 0x218446a85a50aba))) (q (q (w 0xeec08087050e16 0xc1a283490d06 0x264c1d8856b000a 0x8942848cc107ba) (w 0x245c1a38b290a4a 0x280425c8ab10322 0x2ac443f86a90262 0x30fc41989f308c6)) (q (w 0x21f415589930cf2 0x2df4445832c82a3 0x4c41ee8cc1211e 0x20dc0a880951652) (w 0xb1c7bc40958ad6 0x3f020c8c3bb076e 0xa940c8870b11aa 0x1b46478c050866))))))))) (q (q (q (q (q (q (q (q (w 0xa2c11b8b7d1116 0x47c28485210972 0x2ca40988a011982 0xd141a480951322) (w 0x5441558003088a 0x2560988c4e80db 0x262401280c308bd 0x1b1c594813107ba)) (q (w 0x1864053824d0586 0x211a061c993122e 0x245c06187e100da 0xd2c2fc406d939e) (w 0x205a036c91700da 0x30e40887830b32 0xe920a8c1311401 0x2d8212bc6ab1762))) (q (q (w 0x295476580eb01ce 0x28486c428b8626 0x1b942da43138006 0xe961d58458865b) (w 0x74c6408dcd1365 0x2f7c02b43ab868e 0x23c546841900c6 0x14be2978ac68ad7)) (q (w 0x1f822ccc09d0fc1 0x8cc4fd45f9996e 0x225446b8dee8d53 0x74c5f48c808d8f) (w 0x71a372c1d11366 0x2e3a0e3c1690116 0x2aa470c487d91ae 0x3a5c15948d788c6)))) (q (q (q (w 0x205248bc2cf0c46 0x29d24c4c78f05aa 0xfc43114993869e 0x296a48bc2cf122e) (w 0xf3402e8b6d0732 0x183c24e843916fa 0x27ce3078e128733 0x211c5918b091029)) (q (w 0xbc41a78af093f7 0x2f0442c89fb05e3 0x1474284853700b2 0xb1c28b85250a42) (w 0x19f4419867710ae 0x27cc41f49fb888a 0x27ee33b885713f6 0xbc440581f71611))) (q (q (w 0x309c40f8bc11056 0x183c410879f13e6 0x1494290851d0a12 0x28062f182c70a2e) (w 0x2df253acbf516f9 0x28065008a9d8b0a 0x29d450089fb1539 0x19dc42b867d1066)) (q (w 0x2cec3218ece93f7 0x161424683cd0732 0x27cc02c8da314d6 0xfdc7808b3a8733) (w 0x27ce3078add079a 0x8ac3238b2f1279 0x178c4ae8af31572 0x366c6e0422b84d2))))) (q (q (q (q (w 0x257457982690456 0x27241cc422b8bc6 0x2ae41158d6514d6 0x20cc2f189fb141e) (w 0x19dc42b83330cfa 0x25744f9422b8c1e 0x16145be8a0f1572 0x190c54f43998bc6)) (q (w 0x9a411b82db1b82 0x178c55c8af312ba 0x3e2c4f1881493e7 0x2efc0ea8e130fae) (w 0xd7433b88570666 0x147416382f10fc2 0x309c5e08a750a4a 0x148428b85e30c1e))) (q (q (w 0x215c115839913e6 0xccc33e88330cee 0x175427a865883ab 0x1c2c46a8f1a85e3) (w 0x195c423868f0df2 0x199419082f1212a 0x2c7c61382371782 0xb9c17082db05ca)) (q (w 0x149428b8a7503aa 0x27cc284851d0a42 0x20cc2f18399058e 0x19dc42b83330cfa) (w 0x2ad20eac22b0c1e 0xf6c5e38cc70c5a 0x7c627422b8c1e 0xb966638ccf17ce)))) (q (q (q (w 0x162178c42f0799 0x2174858462d95b2 0x18b602c862d1392 0x19624f9c51d0b69) (w 0x75479d49fb8d86 0x3ca428041d58666 0x1402500c4af0cc6 0x29d6257866313f6)) (q (w 0x2a822f7c5ef17f5 0x289c2478a9d895e 0x145c54e448f8a3a 0x43745504a9d8792) (w 0x195425e8c009563 0x2ad63308689161a 0x29b255bc5b91f35 0x49c5434ad9821a))) (q (q (w 0x3be4325800915c7 0x1acc052809f0152 0x2bc61ed8615110e 0xb422189010c11) (w 0x26bc045804316fa 0x1a243478fdd084a 0x195a480c1c10a3a 0x22e44808af38d06)) (q (w 0x2092480c12709ee 0xc645794b3b9f7e 0xd7409384f7069e 0x19f4419867710ae) (w 0x8e48484af38666 0x1ac43f08b3b1636 0x38642d48747123a 0xd3c16b491d8a12)))))) (q (q (q (q (q (w 0x2448e8a4d169f 0x2404093812d09f2 0x754579835d0d62 0x3ce428b8af10a3a) (w 0x19f4419867710ae 0x379c030491d8666 0x2474103834f161e 0x49c09685250012)) (q (w 0x3ce428b8af11202 0x19f4419835d03aa 0x240633b88570666 0x19543588ced0011) (w 0x7340b481670632 0x196248ec1ff0392 0x12c0c784bd01d2 0x3e9a526c1c9039a))) (q (q (w 0xc6407481cf00ea 0x20cc2838659079e 0x19dc42b83330cfa 0x25040044af386ba) (w 0x6fc6768be716ab 0x63c16b8cbc9717 0x17ac5c581cf15ee 0x195435885d50bba)) (q (w 0x293425e84f50632 0x2bca5c5caff123a 0x2e2c2d4873d0eea 0x2404284851715e2) (w 0x19f4419835d1e72 0x386433b88570666 0xd7448e8a4d040e 0x145c5788aff0a3a)))) (q (q (q (w 0x215c79c890103aa 0xccc33e88330cee 0x3e9a48ec34f0d06 0xd746ff87e11676) (w 0x2cec7814a4d8eea 0x32ac70c8fa700ea 0xa8c7bd4af3840e 0x1d47d384631aba)) (q (w 0x1cf43ba8af3039a 0xa8e284898d0b4a 0x7240e68169015d 0xa8c0ff891f15be) (w 0xf3c1f085d1002e 0x1a243258507161e 0x149428e81d50d62 0x247457f851715e2))) (q (q (w 0x19dc42b8f391202 0x5e199867d1066 0x1be0ff806f1455 0x169439f90352091) (w 0x2c3c152806f131a 0x141c25184bd0202 0xd3c00b86b30b9a 0x247457f8b7d00b2)) (q (w 0x19dc42b8af11202 0x149428e85091e72 0xccc33e88330a2e 0x16944b98b66802f) (w 0x95a037c98d102a 0x1a243308edd0652 0x14241ae805900de 0x5c33e88330a3a))))) (q (q (q (q (w 0x2b8a151c67710ae 0x29404f8009097a 0x244452849019fee 0x244634784b915fe) (w 0xc9618c8c010649 0x1cf403f840d1ad9 0x16a47a58e4d00ae 0xc7c1bc83a7052e)) (q (w 0x6bc3f081c11c32 0x4046f181ab1b26 0x231432b865d0cca 0x149428e850903aa) (w 0x5a419284f7002e 0x49c096800900ce 0x2df448882a300b2 0x215c79c85171202))) (q (q (w 0xd7433e88330cee 0x3c443f041ab8666 0xa5c4e68057064b 0xd7408081af074e) (w 0x110c1608324923b 0x8d430482ff16be 0x1cf43ba891d0466 0xb470c81c10b52)) (q (w 0x1ac43448a2915d6 0x2403381690356 0x14240ea812d024e 0xa8c00b85250a3a) (w 0x24045be891100b2 0x19f44198f390a2e 0x1cf20d5c67710ae 0x10942d48443149a)))) (q (q (q (w 0x73c17d802d1c32 0x19c0b489411452 0xf3c1f085d10012 0x754358864b0a0e) (w 0xa8c00b851d0a12 0x24045be891100b2 0x19f44198f390a2e 0xc960d5867710ae)) (q (w 0x16a43a3870d0df1 0x10960ea8e19063e 0x32ea0e3c1fd038d 0x2afc3a085f51316) (w 0x386418f84250b52 0x5a44a087e1038e 0x5c28e850903aa 0x2df448880590546))) (q (q (w 0x20cc79c85171202 0x6ac33b88570cfa 0x386418f8f32838f 0x9bc01280910df3) (w 0x8dc1bc87e10496 0x3b741d08de30bea 0x14240ea8abf054a 0x16415180170a3a)) (q (w 0x145c4808b7d1222 0x71c00483e1064a 0x19f441981ab1e72 0x1d4a012c67710ae) (w 0x378c3f0842503fa 0x14241928009004a 0x6ac15180170a3a 0x244428b8901038e))))))) (q (q (q (q (q (q (w 0x19dc42b8f3916fa 0x1092012c67d1066 0x5c28e850919c6 0x2df448882a302ce) (w 0x9479c85171202 0x215c33e88330356 0x7f437c424b8cee 0x11041bc80df0352)) (q (w 0x2afc76e88c50bea 0x14240ea824b0d12 0x59c02c80170a3a 0x24045be89110546) (w 0x20cc01284bd0a2e 0x3ce433b88570cfa 0x202c74087848497 0x1c343ba844d104e))) (q (q (w 0x38642d487470e7a 0x1f844e38075012e 0xf3c2e885cd0496 0x71c01284bd0a0e) (w 0x19dc42b89010356 0x142479c81d506ba 0x19f441985170a3a 0xb543c94025802e)) (q (w 0x6ae5c783bb10b6 0x59c03741c783aa 0x147428481cf193e 0x49c0128b0d002e) (w 0x215c33e8833097a 0x71c40a424b8cee 0x38642d487470e1a 0x2a1c1258097038f)))) (q (q (q (w 0x215c25e8127161a 0x142479c81d50cee 0x5c33e88330a3a 0x7540e3424b804a) (w 0xc960548ff68547 0xa8a212cab51db9 0x164212806f2052 0x9441258cb5064a)) (q (w 0x3ce41ae867710ae 0x20cc28b851d0a12 0x9400b83330cfa 0x32f451f89a88497) (w 0x9460fe8a292172 0x12f40b38ad50cb5 0x42e45be800900d6 0x7f412886b11452))) (q (q (w 0x19dc42b805900de 0x20cc28e85091e72 0x9400b83330cfa 0x49c6f8406f8496) (w 0x12e465a817b000e 0x185477c42518d1e 0x164212806e8547 0x94428b824b0546)) (q (w 0x215c1ae80251e72 0xccc33e88330cee 0xa8c02c8425038e 0x5c012824b04a2) (w 0x7541ae867710ae 0x145c28e85091e72 0x211c199867d1066 0x5e33e88330a3a))))) (q (q (q (q (w 0x12bc012c3db05e1 0x172c162406f959e 0xb5c11b893d04fe 0x13f44fd8b2f0cca) (w 0x27457a86170a02 0xb044c98814838f 0x1c341638b8f1bb2 0x127c2ef87471e82)) (q (w 0x1bc32288250d0e 0x3e5c004809d038e 0x2db45fc885510b2 0x94430b8b3d03aa) (w 0x378c33b885706ba 0x3ce4199867d1066 0x2624592424b802e 0x39dc23188150583))) (q (q (w 0x1645a788471552 0x2bd4128809d00de 0x185c59e835d14ea 0x191434385df0496) (w 0x20cc6f1867710ae 0x5c79c83330cfa 0x5c5b68bf90012 0x20cc33b88571e72)) (q (w 0x159c87342d78cfa 0x205c3e181ab02b6 0x28bc56482010412 0xb5c42d88491082) (w 0xf3412881d50946 0x185c59e835d14ea 0x19f441980171e72 0x92c33b88570666)))) (q (q (q (w 0x92c0e380088497 0x3ce400b8b6d17f2 0x20cc33b885706ba 0x13f20e3c3330cfa) (w 0x192c321824b9382 0x185c66a81c71bc6 0x19dc42b80171e72 0x1820e3c67d1066)) (q (w 0x2e92030c08b040e 0x81e25c868f1222 0x2df41e6839b09f9 0xb5e7d2884484a3) (w 0x381a178c6171c7d 0x143c63a43258402 0x10961048eb48737 0x7340e781ff15ed))) (q (q (w 0x1c9469145cb825a 0x9e01380788ba3 0x215a03cc107039d 0x30642d346598cb2) (w 0x125e10984968ccb 0x42e45148d6f0011 0xb3c49c83f48df3 0x1d4e05285ca8e4b)) (q (w 0x255a48ec5831c89 0x156c2ab840d0aba 0x1cf47a98552923f 0x6dc53d8861081a) (w 0x1ab248fc91f02aa 0x5a44984939968e 0xdbc1a48e3692af 0x178c1ad49738d1a)))))) (q (q (q (q (q (w 0xc84491499398ca 0x14fc02a8e289353 0x27365d488ec9383 0x2a224fdc24f1735) (w 0x1752515cb930e62 0x28fe53585e308aa 0x117c1de862b04d9 0xf6c5e38e670a3a)) (q (w 0x1d82136c5bb0c2e 0x17444bc45bb83b6 0x293630a8cde8ba3 0x72a53acf0f074d) (w 0x12bc5584a7b9e16 0x2ad64ea85af1b56 0x434a564c3c91f71 0xf6c0c64ad58b72))) (q (q (w 0x2bc6078b2a95bf 0x2572571caad0012 0x27ba1e0c05d0782 0x1d82578c0591d16) (w 0x126a3b0c07d1126 0x126e21b90a911ca 0x1a241e08661156d 0x185456f48e5868e)) (q (w 0x157c2b086e0956f 0xe543468a0c8abf 0x2df486246e182d6 0x215a2bec5810afa) (w 0x1f43f44a0d9962 0x185c3f54adf8efe 0x19244ec4af3868e 0x2bcc66a47698ed2)))) (q (q (q (w 0x11324ecc8331efe 0x198445d4af38e56 0xf042dc4aff8d1a 0x219c26185ab161a) (w 0x40b457f838b1906 0x1bdc1e145ab8d1a 0x3b721e1c38b068e 0xf0c2d586f78716)) (q (w 0x40b437b8577205a 0x173c01c45ab9852 0x1acc5f180090b9a 0x33bc0be81bf037a) (w 0x66c64182312062 0x17146114039946a 0x66c66b84d912ba 0x1da458686610b72))) (q (q (w 0xf0c2d58a351dba 0x1a348168aff06de 0x98438746f78716 0x4fc30f87af01ea) (w 0x262c52987f5027a 0x1d1c3a088910da6 0x14242d286d70d4a 0x36fc77683e90d0e)) (q (w 0xa3437b857b0eae 0x16f46c785f50aba 0x66c3d089d90fc2 0x2c3433085b90072) (w 0x5546148edd0ed2 0xf0c0e885ab146a 0x40b41ab8aff06de 0xd1c419838b0d1a))))) (q (q (q (q (w 0xd1c41985ab1e56 0x1a343308d908073 0x3d661480390716 0x19b44cb8e5506e1) (w 0x27641c5868d068e 0xe46c880f50072 0xe63468c290716 0x3b8207ac3470fe5)) (q (w 0x3f920cdc587144e 0x215a130c14515e2 0x316c42b428d8d22 0xf0e32d885686e3) (w 0x183c1f4ccd510ad 0xb3c0ed8c248b57 0x22fc0c78eaa8cb7 0x19b646288568cc3))) (q (q (w 0x38a2348c059157d 0xaa442b46a58042 0x14bc02c85288553 0x163a297c51f1d8e) (w 0xd146c5458f98ca 0xd24127896f0586 0x1bde1a38f588daf 0x1dda387c08d0fc1)) (q (w 0x1e5a3a0c77b03ba 0x7863a081f303c2 0x1d060b2837d06bd 0x1da620e8b651fcd) (w 0x3efa3cbcf0d104d 0x2cea174c82505d2 0xba6174834f05de 0x215a177c4b910ad)))) (q (q (q (w 0xc3442b44b98d1e 0x195632a8856861b 0x215a329c65310ad 0x22a442b46578cae) (w 0x194632888568d1f 0x215a325c64b10ad 0x190c42b464d8c9a 0x191e32388568c87)) (q (w 0x131a18dc6390635 0x1a2442b44c78c72 0x12be25788568d13 0x215a259c4b310ad) (w 0x18e426244b7896e 0x132631c84c8898b 0x215a25fc4bf10ad 0x192442b44bd897a))) (q (q (w 0x191632288568c93 0x215a34ac6390d29 0xc5c42b46638cc6 0xc5618a8856862f) (w 0x215a3d0c6391031 0x18e450547f593d2 0x22a652a88569033 0x215a45fca7f10ad)) (q (w 0x28b442b48c5957e 0x27665618856932f 0x215a433c86710ad 0x18e459c49e99602) (w 0x283e50788569417 0x215a516cb0510ad 0x298c42b4a35948e 0x294e5f88856948f)))))))) (q (q (q (q (q (q (q (w 0x2d7252ac6391711 0x241c42b4a638c72 0x29fe31c8b76920f 0x2e6255fcbb710ad) (w 0x18e45ad4ac38c72 0x2ba6574885695ff 0x2f72580cbed10ad 0x136c42b4b058c72)) (q (w 0x2c3e31c8cb289b7 0x215a204c40910ad 0x32d442b4b399722 0x2d1e31c8cd09677) (w 0x2dd24fbc9f710ad 0x347442b4b4f8c72 0x2d7631c8ba296b7 0x215a5afcc7f10ad))) (q (q (w 0x18e46744b7599b2 0x2e1e31c8b8696ef 0x35025c4cd6710ad 0x31e442b4b8b8c72) (w 0x252e4a58856971b 0x215a5c8ce1310ad 0x300c42b4b999c82 0x1d0e3a18856973f)) (q (w 0x19c25d1ce2b10ad 0x395c42b46718c72 0x101620288569753 0x215a5d8ce8910ad) (w 0x397442b4b45968a 0x2ef676e8856976f 0x20da559cab310ad 0x18e441448378c72)))) (q (q (q (w 0x2f2e31c90a49053 0x215a5ecd07310ad 0x428442b4bdd9cbe 0x2fa664a885697cf) (w 0x215a333c66710ad 0x18e483a4bed9842 0x1e6631c879897e3 0x423a076c63901d9)) (q (w 0x277c42b4bfb8c72 0x300631c906c93bf 0x215a601c6391d05 0x18e467b496b92d6) (w 0x303e83e88569817 0x215a02cc05910ad 0x84442b4c19a076 0x9ce13988568423))) (q (q (w 0x215a610d0c510ad 0x2fe442b43bf877e 0x309631c8e3c97f3 0x227a3e3c7c710ad) (w 0x18e46aa489f8c72 0x28ce5198856987f 0x1302210c6390841 0x3a3442b44c18c72)) (q (w 0x2c365868856989b 0x215a4aec95d10ad 0x2f0442b45918b22 0x316e31c8e389783) (w 0x215a380c70110ad 0x47c42b430f861e 0x21964328856823f 0x215a63aceed10ad))))) (q (q (q (q (w 0x2d8442b4c79a07a 0x2f5e5eb885696c3 0x30325a8c63916a1 0x3b6c42b4c0d8c72) (w 0x320e701885698ff 0x3fba492c92510ad 0x369c42b4c898c72 0x327e31c8e0c992b)) (q (w 0x215a5f0cbe110ad 0x2fbc42b4ac19582 0x32ae31c8cfc97df 0x215a152c2a510ad) (w 0xe8442b42a18542 0x32c668888568743 0x215a659cfbb10ad 0x3f8442b440b8816))) (q (q (w 0x32de7b38856996b 0x215a316c62d10ad 0x18e47f24207840e 0x240648088569977) (w 0x215a128c25110ad 0x18e43ed448f891e 0x330679488568fb7 0x215a037c06f10ad)) (q (w 0x280442b405d80ba 0x291652288569403 0x215a0ddc1bb10ad 0x2a7442b43998732) (w 0x24464888856953b 0x215a145c28b10ad 0x304442b4cd19c12 0x9b631c826c9823)))) (q (q (q (w 0x215a11dc6390475 0x2ad442b4cd59faa 0x2b5656a8856956b 0x215a1e0c3c110ad) (w 0x18e424d4af195e2 0x239647288568937 0x9f22bec57d10ad 0x1a4442b427d8c72)) (q (w 0x14be29788568c73 0x14a22c7c58f10ad 0x1c8440343f387e6 0x172e05185ca8d23) (w 0x334a0ffc1ff12ad 0x14359836b0046 0x2634548436b825a 0xe4c1b748579412))) (q (q (w 0x2d145ba8649046e 0x12bc15c8a250d62 0x554157884710ae 0x28c09681cd03a2) (w 0x1424122824d0c2e 0x144f88c0d0946 0x8c64e8d790302 0x8c64e851d0006)) (q (w 0x14741df42458006 0x1470a84c700b2 0x35e40c086190c26 0x4b40e68209119a) (w 0x9360968a5d0146 0x1c41b1836712e5 0x9366bc824d1af6 0x356c5b18d630d0d)))))) (q (q (q (q (q (w 0x35ec19083670ce2 0x184c1578d79132e 0x82410582450c2e 0x934051812d039a) (w 0xae670a84c6849b 0x93630b824d1e75 0xd1c190c34b044d 0x4b40e6824d0d92)) (q (w 0xaf2126c2af0146 0xd241a283671aea 0x91412686c91af6 0xdaa122c0a31af2) (w 0x39ca122c2450146 0x914373424d868e 0xd8e177893e855f 0x13740cf832f0209))) (q (q (w 0x12f428080ef0296 0x49c6628317171a 0x91433b8009020b 0x39a45b0414b855e) (w 0x2409387f313f6 0x52e15782450296 0x52c8348de31e75 0x19dc146419f855e)) (q (w 0xabc83487f3033e 0x1bc438d414b8296 0x9160b48940833f 0x24ba157cd7916a9) (w 0x2a44f5800900aa 0x31413684a0865f 0x9645ff841d15fe 0x407c639842f065e)))) (q (q (q (w 0xc30b83db13d6 0x32a204ec09d000e 0x345c3588a73068a 0x39ca12cce691ce6) (w 0x7543f9426d939e 0xa143138ca9068a 0x18243068439051a 0x201412c829b0d12)) (q (w 0x1a7a12cc259051a 0x248c7b6429b8ede 0x27ac815436b820e 0x1826345883e877f) (w 0x1a22306c21b2165 0x175a338c84d0ce6 0x345c35886710d0a 0x185475346718d12))) (q (q (w 0x70e0e183f90a96 0x2baa051c0a30fc1 0x1ca1fcc3cd0876 0x145426e8cf90176) (w 0x31bc0e483f90796 0x5b42bc8a390b66 0x143c53b40bb8402 0xa741d3469f9e4a)) (q (w 0x5b425c88c0874f 0x8546f48f068d93 0x162c23e8dea8de3 0x1bc610a86f118ae) (w 0x1d82364c2010d91 0xcc242bc8610eea 0xee2198c5df0bc6 0x30b468448c186f2))))) (q (q (q (q (w 0x162281c2150a06 0x14743f549418af2 0x19dc7938b9e92e7 0x18e24f8c67d1066) (w 0x1a2430089f11a02 0x27c633e88330cee 0x17cc31683931005 0x19ec33b8601054a)) (q (w 0x18b633e883303aa 0xa942f9829d167d 0x23dc3168a738c02 0x2eaa316c67713e2) (w 0x1a3471644938926 0x29de85b881493e3 0x124a59fc1690391 0xb6c5b844938bda))) (q (q (w 0x1f82118c2311b46 0x9fc75c4b4585b6 0x2dd62ff8fb296ab 0x2e366b790b90011) (w 0x20420fbc1f704ed 0x7de3d481f71c1e 0x283460780e51761 0x1fc2072c4b91676)) (q (w 0x14242d442778546 0x201c62f87c28547 0xb6c7388ab89677 0x433c15d42e185c2) (w 0x4c43ed4abd957a 0x2eae2ae849e8fb7 0x34a25fdc13117f5 0x302c2644bcf979e)))) (q (q (q (w 0x23c262fc445023e 0x116a446cac9111a 0x2852564c08f1116 0x222c2408c6f89aa) (w 0x2f44837845b13d6 0x34925e8c4f701ce 0x28457e4c7380ea 0x20540f08c729953)) (q (w 0x1f840918347020e 0x205c860897698e7 0x1d4091810718e6 0x23c41a387e1063e) (w 0x335e7b78a4c98e7 0x1f5c5e88ca918e5 0x41c4bb87d698e7 0x205c66b88129953))) (q (q (w 0x262c1a38a1d1952 0x25fc11c81b90dbe 0x1f5c62186730fc2 0x31cc257810700ea) (w 0x20440ec87b49953 0x6a44bb8cd7901e 0xd1c2318ca9044a 0x134c02580430246)) (q (w 0x2f4463984ad09ae 0x32a603a87d7020e 0x2adc22c86111429 0x13541e484f71952) (w 0x6a44d94ca998e6 0x409c2d34cd983a2 0x6a466b8cc30596 0x287422c822508c6))))))) (q (q (q (q (q (w 0x218418f873d0c22 0x1f8466c81b91952 0x41c621804b0086 0x1f5c5e88123068e) (w 0x134c26b84ad00ea 0x2ca4073800918e6 0x21847f141a989ee 0x19cc382811f124a)) (q (w 0x78474f83bb0f1a 0x2ca43eb8107088a 0xc7c4f5812309ee 0x19cc08f4925868e) (w 0x2052639c7f9143b 0x41bc29f87e1124a 0x6a61a38bd10352 0x3f8c29fc1650a81))) (q (q (w 0x1e3450e87890f02 0x10744e781e11d3e 0x186430a87e10012 0x249620684a3088a) (w 0x31ca50ece9f0f1d 0x107403d880f1dae 0x287400487831026 0x10341a384a3088a)) (q (w 0x2f460f08e1a943b 0x31ce6448a5b00dd 0x31cc11c8eff0f1d 0xd1c5e88a1d139e) (w 0x48c0d4892508be 0x39c3eb84f71652 0x14fc5364a1d820e 0x15419f82c48a7f)))) (q (q (q (w 0x13dc59489250012 0x48c50e87e101ce 0x220c08387d70352 0x6a427b8b2901ce) (w 0x13dc59480089107 0x39bc4d2492581ce 0x2c9c2c981af06f2 0x21840da80771f8a)) (q (w 0x181c32e81910e0a 0x12bc4a5865521be 0x2c1464f8a148323 0xd141a482370322) (w 0x16e435883770c22 0x14fc3fc41918c2a 0xd1c2518191101e 0x2efa0c8c6b106ee))) (q (q (w 0x19560e886078b6a 0x10341a384530322 0x14c024841d0832 0x12046398c6e8323) (w 0x64422f888b090e 0x13dc3eb80e7020e 0x23c19e833f0246 0x1540d489251106)) (q (w 0x4d20c8c1a9124a 0x4540c880e700da 0x6a62a185ae822b 0x345c52d84b30799) (w 0x18542ee89c5085e 0x14fc40044538032 0x14fc41f44819076 0x220e1a58c308a87))))) (q (q (q (w 0x1fe208ac1150322 0x4d2005c7830016 0x13ec07380210696 0x8344694115822a) (w 0x114c08a87ea826b 0x39c09c8021003e 0x18543f54191822a 0x8fc1678efc91a7)) (q (w 0x21543f9878f109a 0x234c687423f8fc2 0x4e400c80210006 0x64426183cb022a) (w 0x3d0c2d3413981ce 0x340c3ef41918f16 0x5645a947df9092 0xd4c40044818902))) (q (q (w 0x331c3f848d38b4e 0x45450ecb49124b 0x2c1609c82ef1a2e 0x4545828c4304ed) (w 0xbbc68b84ad09f6 0x107450e4b058272 0xbbc08a8d17160a 0x296c0124a1d8272)) (w 0x13dc0c68b490f76 0x3ddc61509f6 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,224851335921670),(5,41875550200184899299463985026981953583),(7,76473450394160155155742798),(9,127008694198473),(11,977368534273679392),(18,71939609631222971718238350),(19,673463562802440916150704545799),(22,1080987069898670224),(24,65289410570967669760229511),(26,8523413676186657964167),(28,139102583791803),(30,279801350429790208583092281358),(31,826971150172988688578250342470),(44,995415378846400626),(45,9335137987018622599360),(46,139102986633330),(48,58337164829529960352981131),(54,13893034119),(55,589329282135885583262109778034),(56,1139534413333717165),(57,544755278406032920444406988938),(59,86446239720617418101612566),(60,87421510336535),(73,6494042137350181625991),(74,8781618566817366786183),(78,5132021626334264303465242253418611),(81,87420772081710),(88,68009715170147407174836257),(89,1085485721589465289),(93,68010158004608361229951128),(94,2398346963154150572054),(96,66498631664601462463430801),(97,871582331471090706600543387680),(99,4868308172533060758422320203554848),(103,37222603098597377640259602120770150536),(105,1139543211372970062),(107,4317051569790614159411),(108,127242468005662085500534803),(110,544757697290793403921059741836),(114,8338914727845095194738),(118,7785363769252576936051),(122,1581110),(130,7932942212246935855218),(138,950373333110866071),(140,7637672709877576908938),(143,102816619053134),(154,66496713050082214595928203),(156,963886332626845847),(157,2398346971400487780369),(162,69521536658088626178605256),(164,4868332964278993592984268131663904),(165,118210050777247),(166,138548934844507),(168,968389382498607239),(172,8043618172539943247899),(174,1751932692720738310),(197,1008911879848984609),(198,71939609635728220680216774),(200,871585958248666644077842006032),(202,2398346975798534291481),(203,4169432579004432769056),(205,1085491220086784157),(206,510089330454440609912405016590),(207,37782326473739374294351901),(210,1035949424760234190),(212,557139214336988838378924982414),(213,96723363809126563359186976),(221,968391028141899890),(225,66801158357498784466034839),(226,7121159369465101688971),(227,788217349924118560),(233,864778000343957537),(234,16173719607),(235,19647221500728248306376718),(236,3579078221848289452046),(240,711652313672458273),(242,240188176272918688670088126495),(247,1008911880117420065),(251,1008911880117485601),(255,869290946021531787),(259,4685781378257443082445601746600050),(264,846779546564911218),(277,72846304045475188767637681),(278,1139534415615697111),(279,792349332072929272575654633520),(280,8892393620048824418477),(285,8523409193480435769459),(286,95662813470735),(287,594280738807008921461549424662),(289,72844680538322124993282214),(290,788217356501565579),(293,9003051564293250801874),(294,1581171),(296,75566387090065759529402482),(299,626473226745130338876258680988),(300,16846266539),(302,1013423729169260689),(304,5111763975229388287226410440442056),(310,942144),(312,8597025012095827361942),(313,6936818041063652671602),(315,68312241863055176149352563),(318,1130530513351917683),(320,71333560175304735051579531),(324,71939572733228474483179691),(325,75566202636138019198263410),(326,16845856882),(327,1013424278790725789),(328,1292568831142920221),(329,3579078226246335963158),(332,62870562857093628412641416),(333,1878069771338743868),(336,8154429267762761384050),(337,1585386372356243488),(338,139102986281074),(340,8486470661086043594866),(342,1059696320886729280101571313679),(343,7932888169051407433874),(344,124836680667673518697349151),(346,1080990369238917320),(348,594279228978066643760893263987),(349,1135039611745673331),(351,517286689366230118061172669833153459150879),(352,58033752512759366603513888),(363,8486511163792654278743),(366,9224214307851964899467),(368,1085494518286262447),(370,589329282504820464735093113000),(372,927847637989056527),(373,4685689757393953241241532473016346),(375,120410953375858),(376,1040455772025577647),(378,16779108398),(381,1080969475564880016),(382,596758434119136660111742107800),(385,86871888822305),(386,1013428677710078112),(388,8892402616801510686893),(390,100617462112370),(391,1085498914386649202),(393,8486434621845811880075),(394,100617327632498),(395,102816350888050),(397,819754100241612915),(398,134704335896755),(399,1080969473349263407),(400,8265006136766454005904),(402,1013410532143898771),(403,1080981022584717456),(406,8302007728897048887441),(407,571993285550394749589646360710),(408,911194297366356043617564491830),(422,85772108046369),(425,27808651527885493341773846),(429,71939646596776410226499790),(432,8781587041618364645515),(433,75565944368205788120957042),(437,571994192503022884788084400151),(440,132506654826610),(448,1842040971433844776),(449,98967926202513),(450,9298194926832661831741),(459,8855419053355559501905),(460,1085494518219145330),(461,240188176272914189469111025689),(462,1040450275608043655),(464,9335178522162302787698),(466,8781645594464123216070),(467,9298023808194401697969),(468,1135012671898730652),(469,932345738784112673),(470,1135011022429847708),(472,1080959577744744497),(473,138553901629564),(474,238048629882912),(478,1139534415279825069),(479,1040445326933213299),(480,1139537714419007602),(481,1126024165750882418),(482,216059672625224),(491,7969808679346279465096),(500,16980492402),(505,123709756219537),(506,12987016787981905428497),(508,4462655062553777987662172801679512),(514,1049459124130234482),(515,968357492835819654),(516,1130536011514323058),(517,139102717812850),(520,105563720744993),(521,58034269075629479643529248),(522,1328611373198434314),(525,1126020867820241035),(527,1013428676904345745),(528,619036216227448328139998052467),(530,1013406134097363089),(533,981871590654828571),(535,1071970524526592142),(538,7564079388915934544008),(543,8892366595152055836879),(548,1040449725516931207),(551,23879015370789649801011222),(552,66499000698579723998519450),(553,571994494623927941041799487623),(555,544759813907237043329574289551),(563,123323420671523352985853984),(568,8301976199303757439023),(575,13577312604387052888081),(576,2497980219367140759173912094650933789950468118),(580,1139543212379873463),(582,132505379938449),(583,72846267147483441855578226),(585,1085497266058666129),(587,123709487816849),(589,594279229088765124254954029171),(590,1008923428546789520),(591,12987016787981905813536),(595,856689267197407851383156326406),(599,118211795902578),(601,120410819158130),(603,117112149532786),(604,16846119026),(606,118211661160562),(607,120410684416114),(608,569518312498392242719450267763),(610,963886882650996851),(611,981901281160478835),(612,981902380672106611),(613,7018003428641322255550518705471498),(615,986376289995956359),(621,1126024166220931186),(624,995394484165582994),(631,58034269075629479643316253),(641,123708951240861),(660,123709823328401),(663,8302003195060381950066),(665,14564294809),(666,1008925627905581208),(671,27506087995559712257204246),(672,1292583126337929242),(673,65889482768324188554125334),(677,8154397743114857177230),(679,8080642292017880490119),(687,1747449987975569480),(693,8781587041621451612299),(696,37480131907821365445066780),(698,9224385467181216030859),(702,8523391177982414659698),(706,132506654974128),(711,8892371093803142283378),(712,1139543211977187442),(715,1135030266232520860),(716,87420772114478),(721,871582330290318916059782643791),(725,139104396042354),(726,123154966519841),(733,10551893411576533925905),(737,12322888955985366671374),(741,65894390138245979537924231),(744,34155991682703462462791694),(749,8855419042361449373723),(754,1135039612752437449),(755,1085494517749383337),(759,132507124760745),(760,9335038892432046801043),(761,139104060145778),(764,71937949280102662244720686),(765,932345738851205255),(766,4575283473772280610860),(769,105563586494497),(771,65289668969503738597408801),(772,16980598874),(773,131957301805227),(774,8301904116411758010391),(781,1040455772629557383),(782,279803768724178321057532600345),(783,13577312604388730871887),(786,8892407127548769296600),(787,132505111224489),(788,932332544376094855),(789,15906513073),(790,139104395567159),(791,1085498367919464656),(792,571993284664942018605995933830),(793,1085497266461343889),(794,1139531116678127770),(795,8080610766818475344011),(796,9335115470670290075762),(797,4612203982417885093917),(799,2535585955985303143781221217329166),(800,9335178533160036696264),(801,138005152817266),(802,138005152686194),(803,134705409843314),(804,134704335839346),(805,138003944726642),(806,138003944464498),(807,105563586043937),(808,124808731189362),(809,1126034062429536370),(810,7969930294128740073505),(811,1126034061355532402),(812,1099002567986659442),(813,34153888587224431340994577),(815,12953297041),(816,557138911256871090398849777802),(817,16443416690),(818,34155991763780352531103776),(819,1139528917520367730),(820,9298140911124588765262),(822,1139548158772527218),(824,139105067016358),(831,1837531326975754294),(836,16980598898),(839,842271545871089778),(840,8855301948774091194429),(842,1135045109437907059),(843,97318390079534),(847,240186664709775253519741476889),(848,569517707998561919610821795994),(849,1130536013192208592),(850,65894094909256763224178823),(852,1080969475833340048),(858,213856219643910),(859,71939572733228475556675718),(860,222652312666118),(861,63775449080547921094746137),(862,1842034374364004401),(863,119850727104539),(864,4422025854440556377974452540137486),(865,12483715223),(866,8302016736649281101962),(867,34155733468823776118824992),(868,1013430323353198706),(870,3481873),(871,139103321661585),(872,1071978221242261639),(873,3547417),(874,3187015),(875,1071983717189542030),(876,3023135),(880,1139513520800653469),(881,1950141653927059470),(882,7637816833862081413153),(883,102815008776326),(884,5801338663746843266007961497813024),(887,34155069282436737415774239),(888,1013428127551463581),(889,3481903),(891,1753281),(892,968361891486474385),(893,3383611),(894,3416379),(896,846779546565034098),(897,557139818393957665187208216715),(902,3547457),(903,79724190720046),(904,27506161805062804009533446),(905,76170813119897921514856480),(906,64685206127272410331078795),(907,3579064710499651502097),(908,224306009833544),(909,11585118278274758623261),(910,179775788908616),(911,13577312604387119996975),(912,8855301932278463569979),(913,279807093454708262015361998880),(914,279803768724034196522601160718),(915,3481935),(916,1364634672860545038),(918,3383639),(920,2842945),(921,27808651527870649867649038),(922,3514715),(923,8301904130712389525639),(924,326707630253518696933628729457309870325900),(925,554655172496268449266531500182),(928,94905288935630121780789279),(929,1099002566443196530),(930,986403780672577675),(934,16040771791),(935,7895918111459421577231),(936,37782289463144990367801366),(937,65894390201300223350005895),(939,139103053766856),(940,175934544551968),(941,986376289995956366),(943,10552217703737335218207),(944,6775032974612055878588697816588305),(945,131956831862896),(946,8523382168583667310797),(947,7896026202252887867535),(948,8080619774019407945867),(949,8781636581767242834059),(951,3416445),(952,1126015917870137491),(953,1884353),(954,3383631),(956,8080516178032161185927),(958,1013431426757140633),(971,8855364976076176875535),(972,981902925864427635),(976,117660630016064),(978,554652149332885408491537424398),(989,69823399137575663318524042),(995,6899865994574192230514),(999,100616522227758),(1005,7932937721842857205875),(1006,123709286916303),(1007,326709292092690155242341272977630969454614),(1009,9334975834338937225364),(1013,15436791990),(1016,15436529779),(1018,986406529451376754),(1022,7896044216647773003834),(1036,1135034663943438451),(1044,126457662562382),(1051,15436791923),(1052,138553901891708),(1064,34155069282441135797829663),(1067,1022603762376443580140264611857),(1070,14832836817),(1071,1071970524325290126),(1072,3383583),(1073,2629919),(1074,1085494518890209394),(1075,1139542662221308018),(1076,19647258389713345988214801),(1077,932357836364963985),(1078,157784281055264),(1079,8264979067335235330075),(1080,119311441690777),(1081,3383599),(1082,12986944725439260139551),(1083,8486484160886587252763),(1084,29319808824921777947009053),(1085,279803768576604364068803043350),(1086,1589839392301080608),(1087,8855148803293056737310),(1088,11807051150018298118176),(1089,963870936175665291),(1090,1040449725315334286),(1091,8781627576767011668110),(1092,1139531116342493384),(1093,116562259992721),(1094,8892299034010014236811),(1095,9224362949183414616198),(1096,3547423),(1097,100953275899579284265820174),(1098,1441214007527989280),(1099,8855419025868775497821),(1100,14508844018487257410486286),(1101,8855365002463449587776),(1102,12987016787981636935697),(1103,9298244507667900555379),(1104,10551947470165694996494),(1105,86441775180659589822799886),(1106,1008893187613794337),(1107,226503757791264),(1108,1017928977057505394),(1109,1013406134097330321),(1110,968374535870169230),(1111,932347389729431687),(1112,1130536013192077488),(1113,118211527385238),(1114,8892366588004559020166),(1115,1364608281359892494),(1116,102266796662930),(1117,1139548161054187691),(1118,2629947),(1119,15973441650),(1120,1441255788969852960),(1121,1044962122311065775),(1122,139104060407922),(1123,19647258394216945615552526),(1124,1013424278857834649),(1125,842267148361449518),(1126,1013428124329910414),(1127,968361891486449817),(1128,932341340871843994),(1129,58490575534829019647631834137311305750),(1130,3514721),(1131,8855428065509931876433),(1132,1445708812874547232),(1133,16779190318),(1134,968376734893449369),(1135,1292586425543950368),(1136,309520072249192106574746091552),(1137,707150362641645626),(1138,9335065929973400813682),(1139,102814874558598),(1140,3383643),(1141,2892123),(1142,1837521980254421017),(1143,2580767),(1144,1085484072322023622),(1145,29319845686888028321480733),(1146,87421711769734),(1147,16175194339),(1148,1013430327178813600),(1149,1040449725382910154),(1150,986406530055225478),(1151,139103322218696),(1152,69823472938063306794721394),(1153,1139531116141191322),(1154,3099404326940615180298),(1155,986407080079966322),(1156,4169256920475211399182),(1157,932332543839166598),(1158,8818507551366299836550),(1159,1013430876330262681),(1160,8523382168583465590898),(1161,120407194820742),(1162,9224241334398605303962),(1163,7464818142250168935740027347017742),(1164,117660630564928),(1165,194068164771872),(1166,1139531115805499549),(1167,5071144682122309160996953009676302),(1168,138552827887740),(1169,1040432131183337622),(1170,8338896709048270635123),(1171,2892119),(1172,3514655),(1173,932333094467510411),(1174,932347937941610635),(1175,932341891634380959),(1176,788217906391629963),(1177,720663361889706131),(1178,1013412731167121555),(1179,56826413423925238221193367),(1180,76473782453567331419783339),(1181,413501292967003890497974697998),(1182,8560262133286075433112),(1183,9224358440635716550794),(1184,8302030246898272804978),(1185,842269348257251467),(1186,932341340804694166),(1187,16778911919),(1188,986402131471908998),(1189,139103388975218),(1190,842273747645841542),(1191,16980492507),(1192,19647258394225192422604814),(1193,986406526632845459),(1194,8080624277619236593798),(1195,788217906391654539),(1196,29319698112943135964528654),(1197,131957033328807),(1198,139103791939698),(1199,2744607),(1200,24181431293125797785845777),(1201,15906611389),(1202,1292601816894627872),(1203,71938761044959085263569035),(1204,34156139261156903793066016),(1205,7932942225441410867314),(1206,1044962120432017583),(1207,1040432130981970062),(1208,71939572755750322387411149),(1209,126458938466486),(1210,8486340029205837258813),(1211,2398292919958622093326),(1212,12322933991431280402446),(1213,8781492448984833335435),(1214,932347939015483531),(1215,14508844000472858901004302),(1216,1071950180943773742),(1217,972895731307430035),(1218,8486340030308973068315),(1219,7932924198398517813393),(1220,105562780868657),(1221,3481969),(1222,1135030266030686301),(1223,1080987070167130256),(1224,117661637206151),(1225,72846562322416266622124205),(1226,2398292928205429145614),(1227,842273746773524594),(1228,71939129979843309844152458),(1229,9298244511517264707756),(1230,986375740105891990),(1231,968361341596418201),(1232,864788446912544912),(1233,932332543839166602),(1234,4612208486566060326944),(1235,932345738851180687),(1236,1040432131384664214),(1237,7969930299079226892424),(1238,968361341193633926),(1239,118208171532426),(1240,1126002722723913882),(1241,864778000343892001),(1242,2398346977998832664602),(1243,37782289463144990367801358),(1244,9224214307853307166858),(1245,693273021171880193123770572810),(1246,113810124955694),(1247,86441110935733452277014553),(1248,8043712770123626799246),(1249,100615985488010),(1250,1071971074416238727),(1251,8781487944834846146698),(1252,132505379938511),(1253,7969961829224621981831),(1254,240187269024894923367306575878),(1255,1499200),(1256,1071953479747092526),(1257,1013416029702013078),(1258,1085491220020134095),(1259,8892118868581690892434),(1260,1126015367845945458),(1261,10588994084000791658528),(1262,1076474122610204806),(1263,8302003222002040750194),(1264,8486470663288824971398),(1265,23878683261842879380979743),(1266,7969961830324536705174),(1267,1013428127551529110),(1268,1013430327111688306),(1269,1040449725315760270),(1270,968390482010407111),(1271,123709890977992),(1272,1139543211641364653),(1273,123709488234656),(1274,1080969475833340078),(1275,1017933926738862194),(1276,71939572589095693147291782),(1277,8523238035801190350995),(1278,123709622509772),(1279,1013428127618302105),(1280,9224344932586083532914),(1281,8596691689091371499552),(1282,15101272268),(1283,100616455241779),(1284,126458468417626),(1285,8043753311868605218931),(1286,1017933926738837618),(1287,1085494518286557298),(1288,9335178535360402260172),(1289,864791196027125912),(1290,1099010265910542536),(1291,1080969475564863632),(1292,1126006022265364637),(1293,932356186829086879),(1294,986404330763698327),(1295,8486326530506415587462),(1296,240188176272882659873069162527),(1297,515043509754858294182025461899),(1298,16040878255),(1299,132506252378321),(1300,87421711687819),(1301,2535541388329872973888874172645402),(1302,1085494518890537074),(1303,123709555318944),(1304,83022926962826),(1305,842273747041992818),(1306,1126024166489366642),(1307,8818412964777196601498),(1308,1013430875927601309),(1309,1139548160517701693),(1310,1013397337668722827),(1311,72846562322416266152116367),(1312,29319845722916825407553568),(1313,8781582533070666449035),(1314,986407080079573106),(1315,1126024165952209010),(1316,105555331112985),(1317,118211594494102),(1318,1044962121573064870),(1319,968374537145081902),(1320,1126020317460406426),(1321,1126024166086713458),(1322,9298244507668236140659),(1323,27808651491856696322809878),(1324,1013430876196315281),(1325,1071983718934585510),(1326,123709488251030),(1327,9224362949183415107788),(1328,1441220604597633053),(1329,8523377665534265466995),(1330,15348200029416728420384),(1331,986391685037965471),(1332,34155733486843123370377230),(1333,132506654998704),(1334,10551947470165694996502),(1335,869298093920878737),(1336,9298244511517265076432),(1337,9335137999663811371122),(1338,76171219006802245734318260),(1339,864776900563828769),(1340,29319698112917294823981070),(1341,3813538712263556332951467646402699),(1342,10551803340134145040406),(1343,8523233532200489115763),(1344,711654513233231905),(1345,1558330689396105298),(1346,515043509127709532471063355532),(1347,1040449725517127830),(1348,12765709902292852490266),(1349,932341341543014542),(1350,1071971074416271499),(1351,1139538814333329627),(1352,29319845736440270149648410),(1353,29319698112917294823981078),(1354,1085494518957400233),(1355,37782916774043986778521632),(1356,1139548160785875125),(1357,1860030631871299598),(1358,1035946126091075698),(1359,16779190503),(1360,8486475169637500305608),(1361,71939572733229025648525512),(1362,279807093454649707523289243680),(1363,9003092098339768557768),(1364,123709823836368),(1365,9335178535360133439629),(1366,118761685377159),(1367,986401580642582675),(1368,8486475169637500330190),(1369,1126024163938967666),(1370,72846267147486191104483442),(1371,1040450275608494287),(1372,134156593717464),(1373,1085468127255666827),(1374,623994626362154074815780733043),(1375,1139531116812361842),(1376,896319142465953906),(1377,138552492499059),(1378,8265118743802991411383),(1379,1013430327178756256),(1380,7822351843439678726283),(1381,34155069282443883503108113),(1382,87420973490319),(1383,1040450275608510671),(1384,132506990731472),(1385,87971601760395),(1386,1035949424625729650),(1387,827009236169709322316370542671),(1388,86441553675610017862246425),(1389,8781632078167615832262),(1390,9298244511517264969932),(1391,7600878292668978028559),(1392,309519165813032273038830600224),(1393,534855083633995103040919691402),(1394,596756919013758955509357445152),(1395,119861331779735),(1396,75566866754955670596518002),(1397,544757696257681158551681302668),(1398,7084373971557567135888),(1399,95669055742095),(1400,8302030246898474532978),(1401,1945599024791339022),(1402,127008761045161),(1403,981886983818403975),(1404,1135039612752470224),(1405,97019654687312215718232095),(1406,118209782145162),(1407,981902930294153331),(1408,972895729294139506),(1409,1071983720075436198),(1411,1878069771875614780),(1412,309514329630174497402702397472),(1413,4612208486017445355549),(1414,139103389237362),(1415,981902930159935603),(1416,827030387648830269847115128846),(1417,972895731307700371),(1418,71939572733229025648509067),(1419,139104395919438),(1420,157784281153568),(1421,11142914363599129722894),(1422,7637740264971633303691),(1423,1008893188151312417),(1424,198467486580808),(1425,123158188458017),(1426,4169432579004432777248),(1427,123708950945937),(1429,8486470650642897944723),(1430,1071984270166999079),(1431,972895731106177177),(1432,8781582533071740190859),(1433,1085466478122434705),(1434,132503232192657),(1435,12323505958480165519374),(1436,990912325082046578),(1437,4868238865723254535751849076211744),(1438,1071983720075550921),(1439,720663362091008139),(1440,12322785372643577421855),(1441,972895730301067417),(1442,132503030833198),(1443,569508639874179046496250413171),(1445,9334894775044343546003),(1446,12986944727088460570656),(1447,6863013045421294633075),(1448,75564763627946491797192819),(1449,29319845686869884500394006),(1450,932341891634405515),(1451,132506252443808),(1452,1085491220020125856),(1453,1139534963089530994),(1454,76171182108823694370996339),(1455,124257364779122),(1456,842273745968218226),(1457,8855486620552029077654),(1458,121510733349021),(1459,194068164870176),(1460,3579082725450198777888),(1461,7711175922556344959008),(1462,1040450275608092807),(1463,3874275668825586860071),(1464,8892371099298955641000),(1465,9335178535360469369037),(1466,9335137999663006326960),(1467,569508639874179046496250486899),(1468,127008023060630),(1469,86441553765684210439553055),(1470,14564384972),(1471,127008761307337),(1472,1040450275608289415),(1473,12987070831177098764368),(1474,8892371099301304778958),(1475,1135034664279015539),(1476,9224389968582155616370),(1477,121510196109427),(1478,7932820615057198162058),(1479,1441220604597854240),(1480,15973703794),(1481,11806479192865622065184),(1482,70126220951342823417364654),(1483,70126220951342823417389230),(1484,986407080079450226),(1485,842273746773524627),(1486,12282396844),(1487,1099002568590942322),(1488,123709488210123),(1489,846779546565165170),(1490,619036518643388704525888225426),(1491,139100905865373),(1492,986406527370879090),(1493,12987503185538090393632),(1494,1085495067303846033),(1495,596756919013758955509357436960),(1496,986406526230118514),(1497,8486515702034012422344),(1498,1126030213669077197),(1499,1098981125093744754),(1500,6936818045461833425043),(1501,9224358440085692678298),(1502,139102986403954),(1503,1008911880251703329),(1504,9335137989767737180274),(1505,1085462629361762350),(1506,932332544577454225),(1507,1044962122311327951),(1508,71939572746743123132670154),(1509,8302016736099458162803),(1510,1139542662556877013),(1511,554659706595276793534137548833),(1513,1035948325248590006),(1514,8043618185727237677083),(1515,6936818045460558168178),(1516,75566350246102362590699634),(1517,9224358438986046480523),(1518,8855473107004368265330),(1519,1071971074416402571),(1520,8523364149785433104498),(1521,1008927827197239452),(1522,10551929453568162258958),(1523,9224389968580343652466),(1524,1017933924591100018),(1525,47152718916728833154736150),(1526,68010157995617657871237234),(1527,1126024165952471154),(1528,569516195771272647961903939699),(1529,9298244511517264969931),(1530,1085494518219399373),(1531,1135039611477287116),(1532,972895727683526770),(1533,8043748803868984664179),(1534,914318695957930123),(1535,8781582533071002132619),(1536,569518312461471699435135221875),(1537,542274563620424977696712343667),(1538,121510196502728),(1539,8080516178031825715357),(1540,34155991763778153507848224),(1541,8080637788417044865139),(1542,981904029939548275),(1543,1126024162059640946),(1544,986406525491798130),(1545,8855446081008154804368),(1546,1139548708125892746),(1547,8781717648759559110798),(1548,990912328974811250),(1549,34155991763778151293124625),(1550,1085487371528036553),(1551,824246703410593939),(1552,69823546729544850863652978),(1553,16980492475),(1554,76171182108826443418501235),(1555,8892402627797499715784),(1556,16980517057),(1557,1130536013125140678),(1558,123709622460623),(1559,1130531064517427412),(1560,963857191877664907),(1561,8523382168583599734931),(1562,9334894775043940933771),(1563,824246703410585742),(1564,932333094467453073),(1565,97318457401482),(1566,12765561280206010277917),(1567,1044962120431878259),(1568,48362899542837422411882630),(1569,932356186829086859),(1570,309514329630138468604877996049),(1571,309514329630138468605683433504),(1572,123158188507169),(1573,589325352868681384936845983882),(1574,9335070434673949311090),(1575,8781618566815152193671),(1576,851283145454321821),(1577,103916399558813),(1578,1842004685268148230),(1579,123709890822301),(1580,1013428677374443677),(1581,1135041810433212531),(1582,1139531114798727325),(1583,64685316807729705762570379),(1584,1139543212379799765),(1585,309514329630138468605683425297),(1586,132506654998701),(1587,824246153520504977),(1588,981904030141407378),(1589,69520872399639044158505094),(1590,1126020867820175507),(1591,8855473102056431706312),(1592,1013412731167154318),(1593,589329282135885584362091364494),(1594,76473782512127871074918514),(1595,1013430876330262673),(1596,8458383828544200429253268336779290),(1597,856720401243413320762238025787),(1598,1445738495661563930),(1599,986406526162886770),(1600,1008911880251736097),(1601,1076463127560872050),(1602,8486470661088258408595),(1603,7896138809287613046923),(1605,10403111055),(1606,12987070831177367224352),(1607,7933036814230610911367),(1608,8781618569567756492935),(1609,1139531116342476954),(1610,842273745229897842),(1611,71939166918371302432096395),(1612,113811198722191),(1613,1657454962584191024),(1614,972895730300936330),(1615,1103501769634365555),(1616,9298023808193931911324),(1617,139104396042427),(1618,98416425255046),(1619,569518312424582728632111284358),(1621,75565944363699989470396531),(1622,8781487944834846253198),(1623,8486488680436113793171),(1624,1139531664084762738),(1625,6936818045462101983346),(1626,968387731620257906),(1627,9224389968580612087922),(1628,1135009371148263485),(1629,9298244507668236009587),(1630,71939609680754869359984774),(1631,11806208973588706598929),(1632,9224471030625058611314),(1633,67707557569739948162424879),(1634,968376734960574611),(1635,1040455773166624934),(1636,75566645362495540570570894),(1637,986376289995858059),(1638,1040449725651321031),(1639,69823804979453883109982342),(1640,824250001945419890),(1641,9261233907786281304210),(1642,127008291545202),(1645,106113677910032),(1646,594283158208386356740013293710),(1648,102266461077675),(1650,8744666513181148037259),(1651,175934745837600),(1655,986391685037899935),(1656,76472638732920062094139546),(1657,126456320933946),(1658,71938724110917649470472326),(1660,963870386017198219),(1661,824246153319137418),(1665,8486511180284925698087),(1666,1135039611141693582),(1667,132506655146150),(1668,1013428677307007133),(1669,1040445877024710791),(1673,1013430877001736352),(1675,1859699),(1676,1049465171377447046),(1677,1035947225669755014),(1679,1085463729074856075),(1680,927828394320977935),(1681,13577312602188029493265),(1683,8265006121920630620221),(1684,1008911880251637793),(1685,708163969013839053447290413078),(1686,8855274911783164182555),(1689,119861130215514),(1690,7600923336362504347663),(1691,986391134678106271),(1692,788217906391621767),(1693,96217938935951),(1694,62871780292669494613074056),(1695,9224218816400669794443),(1697,824256598612434990),(1699,71939609680763667063554191),(1700,13577668391508072071215),(1701,130854367338542),(1702,87421443252359),(1703,995415378779332754),(1704,8486326528306452881555),(1705,75566645218362758362513550),(1707,990912328102273183),(1708,12081004697),(1711,9298172442926029996188),(1712,102815948431406),(1716,71937949244087060774666378),(1717,8265123232005697019962),(1719,968361891486474387),(1721,6715407572583371096198),(1723,138554573168829),(1724,968370137823658119),(1726,1040455773300908239),(1727,1040455773166624915),(1728,8855301943827094438029),(1729,968383331963191431),(1730,510083890325488161882828259462),(1731,76170628652458287555674268),(1732,846779546430947482),(1733,98967926169768),(1734,12081045675),(1738,65289927304997658451706002),(1739,96217066512527),(1740,123709286916241),(1742,9335133491666540437711),(1743,71937949280123555516113068),(1745,132506990731440),(1746,8006805749185482211462),(1748,1950076232918024206),(1749,1085491220020134100),(1750,139104060407989),(1751,8855446079355061403737),(1752,34155733486838174628413472),(1753,1409177),(1755,981904029940023442),(1756,34155733468823776454246414),(1758,8043694749126906568850),(1759,16779108559),(1761,71939572751248372027482316),(1762,5091454329735835829346296296702086),(1763,9335151509361906786461),(1764,8781492448434943303819),(1765,118761685573767),(1767,7932924208295196156042),(1768,972895731106373770),(1769,8302021236950171861131),(1770,9003047054646242328782),(1771,123159664853081),(1773,8892344068353730928655),(1774,708167596529302768272017711126),(1775,8781632077617456857226),(1776,626473225306158197038409457805),(1777,16779108527),(1778,8855364996965891448886),(1781,1013428127618662560),(1782,7600878300365559554063),(1783,12987016787981637378080),(1784,619039843189415175948126568586),(1786,126456320155706),(1787,4612208486566060097565),(1788,752189109372567687),(1789,8781582520427289559186),(1790,12282331304),(1791,8781717634463827353766),(1792,16175194158),(1794,1499308),(1795,824246703410618515),(1797,4827783003981522143641270916038790),(1800,720663362090942603),(1803,824246703410593945),(1804,1080987069696835665),(1806,936862533691826311),(1807,824246153319178382),(1808,9298244511517264969869),(1809,9298023757610624966720),(1810,932341340871843987),(1811,589321724873593299405102047376),(1812,8043712770123626561674),(1815,1013431426757615773),(1816,1040455772025438313),(1819,842273747646120104),(1821,619035913590084008211354206364),(1825,15089576277628300705802),(1827,75564763632450092364177562),(1828,6899906541816393212058),(1829,1085494518890487981),(1831,72543814259587258091184289),(1832,8781686124661678760075),(1833,9335178535359059812520),(1837,10551929462364255281166),(1842,86446239720617418101612558),(1844,1884275),(1846,9335043413625672417484),(1849,1491059),(1850,85768417288283),(1851,1013430876665798801),(1853,86441406191734919298015257),(1855,35560621806667775719124744226172354592),(1858,1013430876934234265),(1859,1085495067438088337),(1863,4169432591649756012561),(1865,11806425149670160719904),(1866,1441187618913247257),(1868,99516406751371),(1869,8265069173412978876431),(1870,569510452340436130371662635030),(1871,292759816382890001),(1872,1044962122311065646),(1873,1139534415279677585),(1874,1013423729169129617),(1875,126458401448087),(1876,5801308950768048777645503533146144),(1878,1139534415279677597),(1879,1837537373954220104),(1880,1288112508703596570),(1881,1040445877024596103),(1883,106390084321065885076029457),(1884,932341891634380939),(1885,9003096594242143404238),(1887,6752228994339786866833),(1888,127005875298350),(1889,1085487920612253835),(1892,13577312602188029632529),(1895,16779190447),(1896,1013428677642551441),(1897,309514329630138465305336471574),(1898,1013430876934668495),(1900,6936768500368373817357),(1903,1013431426086076573),(1904,123709018079389),(1905,1139545412074086607),(1906,950361788171845811),(1907,12987485171139580911648),(1908,9224358427989453955211),(1909,12322825909438941618190),(1911,66497856833793073716871316),(1912,968389381894430855),(1913,623997344747949569275357003930),(1914,8523391176882903441610),(1915,102816619585650),(1916,589329282504820467485549969582),(1917,8781582520977380917383),(1921,1071953479478657070),(1922,1071953479747289134),(1923,1013430876934512797),(1924,8043465012764586795031),(1927,132506654843053),(1929,126454038454296),(1931,76170813119897923394715680),(1932,515043810768819082324989821067),(1934,38219199492695229375153081855194292255),(1935,34155069282436736744677398),(1936,1040432130646196270),(1937,10551893420373096783894),(1938,86441406191725022686732313),(1939,16980549746),(1942,1950094375933706257),(1943,1589806405744066577),(1944,13577731441902855397424),(1946,23878683284360327426474001),(1947,126457663111246),(1948,1884215),(1949,1884342),(1950,126458871070816),(1954,8265136755452319170704),(1955,871585958027008451779867836448),(1956,8043600154838469697559),(1958,343044507118220237439298888728319677956126),(1959,34155733486838174628306976),(1960,126456052187152),(1962,138542827675707),(1963,29319845736439718850330655),(1964,1753270),(1965,85766269542459),(1966,309514329630133965006056054801),(1967,8043708259925788049435),(1968,1135012671697158205),(1969,126458468679770),(1970,126453501583376),(1972,86446239720618525129564192),(1973,927828394523099279),(1976,1855545173246074912),(1977,1022417731935420554),(1978,981871590655615111),(1979,96723363809133160428855328),(1984,37782510941182860168790047),(1985,19647073926784454924427278),(1986,343044507239979073989135416893476788502544),(1987,37781330205429360616488985),(1988,1753143),(1990,131945757810735),(1991,131947905556559),(1992,131955220553809),(1993,238056146214944),(1994,9298244511517264814256),(1995,138553095626845),(1996,8855364983772758269967),(1999,16040714286),(2000,1139543212379734221),(2001,10551803340134145040398),(2004,7600896314764337471503),(2005,131951059410991),(2006,708177872841491411418101317646),(2007,10551974491763392094230),(2008,824246153520488583),(2010,126458199785502),(2011,8855274878243026100282),(2014,126456052252696),(2017,5801279234161443803774831741747232),(2018,9298140900131283918875),(2019,9298239962829606887517),(2020,9298122867041077305433),(2021,9224385467180008079517),(2023,8855139800492855271457),(2024,465519862336850895076083253388),(2025,123705796829329),(2027,72846267147485640811733192),(2028,8818584116958682472598),(2029,8117414155483744403483),(2031,66498041301226114029617291),(2033,708167595791243854139286085654),(2036,708174246064032542235635736590),(2037,131956831314032),(2038,1080995317645164591),(2041,1040450275608486038),(2046,111527207249060129654824974),(2049,1753191),(2052,117658348314654),(2053,1884374),(2058,131956832125040),(2059,126458199769116),(2060,824246703410520199),(2062,6752228994339786801286),(2063,8523364149783822516363),(2065,932332544376094859),(2068,716158662213771398),(2069,1753203),(2071,932345738918355079),(2073,708171221535739103332985470998),(2075,16040910894),(2076,76170370064718250629636177),(2079,11584825526706189361181),(2084,1878120897555611674),(2095,235299850911776),(2097,968376736504135827),(2099,62871558931738411075223692),(2100,7932924206644854997131),(2101,824246153520562329),(2104,175934745739296),(2107,139104395944111),(2111,1288116356994252822),(2113,1013397337870090382),(2114,1013430327245922507),(2115,7637789812264853946506),(2117,15973703867),(2123,986402128519151755),(2127,4462655056206179551408873255616652),(2129,5132068673496845605837259496849564),(2131,619036518643411236267651883142),(2133,1049465170840576134),(2135,39548995546995263852230228404205830286),(2137,83566574952471),(2140,968361891486376071),(2143,7932942212797027139718),(2154,1013430876934512799),(2155,1013428676837245085),(2159,954879131560116373),(2161,41875550106098430973608688668591390752),(2162,534854175943384603354314457224)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2573931 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2c163f6853f0fc9 0x8ac05089c11d71 0x31aa115cd17199e 0x8ac12d80a11382) (w 0x150c6b5422b993a 0x333c12d44818902 0x372474c823684b7 0x96c4ee8313048e)) (q (w 0xb8c75c4247803e 0x96c12384811902 0x103402a8053026a 0x8ac4c7808f08c2) (w 0x4cc4ee8adb08c6 0x128c0838c9d003e 0x345c07387d7022a 0x282c26984d70796))) (q (q (w 0x287409c84f709f6 0x4e408a8d17124a 0x98c35482368457 0x25f46a98c73122a) (w 0x6340b980a11382 0x99412a42478c2a 0x95416e8c7284ab 0x6341238ccf0ca2)) (q (w 0x12bc446828d0c2a 0xc0998173026a 0x13ec50e822b01ce 0x3cec08a813909ee) (w 0x1cf41fa4135822a 0x25fc4c688611a06 0x1ec02e82cf0372 0xc4c3f08f510ec6)))) (q (q (q (w 0x19245088ca084ab 0x96c029837684b7 0xcc06480cb042e 0x15402483cd1c76) (w 0x222c0478ac90832 0x19441bb4033851a 0x1542008bc7042f 0x634146846100de)) (q (w 0x85c667406f8c2a 0xa3400180a1009a 0x12c521406f80de 0xcc12a861500de) (w 0x287427b8107026a 0x8ac257888d0fae 0xc099813909f6 0x40a019c0e7022a))) (q (q (w 0xdd2037c4af06a2 0x40e0b981ad008e 0xe441bb8aef1661 0x91c66786510206) (w 0xa340b980030c2a 0x8fa081c4af111a 0x223408181358626 0x222c69e4103895e)) (q (w 0x5040a1806f0206 0x13ec27b81070066 0x8ac25787d7143a 0x45400181330272) (w 0x419c602403381ce 0x23c564805f041a 0x2adc09a406f9116 0x164c200895c8207))))) (q (q (q (q (w 0x22340818437079a 0x1be257806f095e 0x10dc55b8f271429 0x1bc2cb859517c6) (w 0x287427b81070066 0x8ac257888d0fae 0xc099813909f6 0x2822019c0e7022a)) (q (w 0x2012037ccf306a6 0x128c2ae883f06a6 0x1f842068c428207 0x22444748fe30a76) (w 0x20fc46987470e7a 0x18540c684631116 0x1be25784a300de 0x188a09aca1d107d))) (q (q (w 0x29342ef88551f56 0x27ac03a8b1b0472 0x50402e83b28283 0x310c3f088470ac6) (w 0x1b7c206898b0de6 0x20220a0ca6d0a7e 0x50e400856300ba 0x14fc0a0840d1591)) (q (w 0x223425181350286 0xcc081806f095e 0x13ec50e87d70456 0x41c08a813909ee) (w 0x1fbc2b183b2826b 0x2adc5048f3900ba 0x40c037813508c6 0x28743eb822b0066)))) (q (q (q (w 0x45409c84f709f6 0x419c1e64033820e 0x23c56484190092 0xd5c694406f9116) (w 0x4cc01981d100de 0x13ec08a80e70006 0xce09c822b095e 0x1be0048121163d)) (q (w 0x40e30889c91389 0x144448b85611641 0x227423a83f50a26 0x1cf408187630fbe) (w 0x1b7c430898b0de6 0x28247a8807b0372 0x48471487e11f7a 0x41c03780090032))) (q (q (w 0x287427d811501ce 0x12bc01987bb0fae 0x3dd2037c1390456 0x19241bb836f0332) (w 0x128c33d8a15160a 0xddc3248a14826b 0x5542a081b48283 0x20f429f88030282)) (q (w 0x108c1e38435026a 0x387414c86b1081a 0x646488103191e 0x4542518107002a) (w 0x1eec3eb8a1d09ee 0x12bc037888b0066 0x39c00481390456 0x5400441038066)))))) (q (q (q (q (q (w 0x39c22d8423086a 0x222c0198a1d09f6 0x4e411584af00de 0x39c518810303a2) (w 0x1f740d440158066 0x1b1422d4033895a 0x108c4f587f080df 0x1bc3ee8477095e)) (q (w 0x4540738a310066 0x5409c84fb09ee 0x4cc0a385b480df 0x39c08a806f0006) (w 0x40e09c84f7002a 0x1f7426981470b61 0x5409c84f70206 0x45403780030266))) (q (q (w 0x27434a401581ce 0x15468b89f90d66 0x13ec25680091436 0x1f74073812d0296) (w 0x1be00a80a90c32 0x1a4c353831b1de5 0x3bec4e3862b0d52 0x6f409b8cf9003e)) (q (w 0x16c4742820b0402 0x134426a8483090a 0x2a430c87dd09a6 0x39c03784c9002a) (w 0x4dc67c86a480df 0x1bc25784b31d0a 0x5426880e70152 0x3d62037c7dd09a6)))) (q (q (q (w 0x285204ec7dd095e 0x345c0738137199e 0x40c096902a8207 0x1354241847d040a) (w 0x1bc00a87dd09a2 0x134426985b1013a 0x27bc634406f8fba 0x81446485b50b66)) (q (w 0x284a04ec0e7026e 0x10c42cd894b0816 0x116c01985b9098e 0x8040e08ab709a6) (w 0x13ec2da85af0416 0x54073811d09ee 0x342c3f5403380de 0x1bc00a8033013a))) (q (q (w 0x15146df900a8067 0x4bc07385af1a9e 0x116a037c0150066 0x36fc7538949134e) (w 0x31a426884c50972 0x4bc09580e700de 0x20ca037c0150066 0x215204ec015025e)) (q (w 0x135434385df164a 0x134c26885b103a2 0xd1c3f08471102a 0x40e3ee848308c6) (w 0xb0c5aa824f0511 0x4e62688c6e826b 0x93c13f8a170585 0x1864004813912de))))) (q (q (q (q (w 0x134c2d881c10206 0x12143ee848309a2 0xd1c095806f08fa 0xce00a80e70066) (w 0x2a430c8135125d 0x107425c8cc880df 0x1c52081c4c3098a 0x40c1e483cb1c9e)) (q (w 0x317c64381cb00de 0x39c30c80a90012 0x54097812b0066 0x4d67a3884680df) (w 0x210209cc70b11aa 0x3a4c6618daf1676 0x4e440a81418772 0x1abc7b081f708c6))) (q (q (w 0x15c142860b052e 0x317c3f0809d0946 0x135423d80e7025e 0x46c1a3803309a6) (w 0x12cc03781cb017e 0x2fe00a8a291116 0x235429d8f471075 0x504382870b11d2)) (q (w 0x118c7b0898d102a 0x2fc206805d03ee 0x317c3f0809d0946 0x134c26880e7025e) (w 0x46c1a380331452 0x222c259806f002a 0x203a05fc09d0cea 0x1c3447481410a7a)))) (q (q (q (w 0x4d40fb87470e7a 0x132402e8f61131a 0x7dc05f815502fe 0x222c51484d109a6) (w 0x46c1a380330946 0x118c03787e1013a 0x39c00a812f18be 0x130c0bf8102817f)) (q (w 0xcc07380bf131e 0x4bc3a68015025e 0x270c00a40bf802a 0x40c04f80be8207) (w 0x249c27940bf802a 0x4bc3a641358b52 0x23040614139802a 0x26345e281af063e))) (q (q (w 0x1cb4386873d0b4a 0xfa46eb84f30e5e 0x72c02484d703a2 0xf3c26484c31a9e) (w 0x117c3b58a8d08ba 0xcc25181070272 0x1f8404e811b068e 0x2fc073812f013e)) (q (w 0xcc423806f002a 0x3c4a037c0151386 0x134426a850f1572 0x7e423189c90b52) (w 0x1ff42d08bae817f 0x13cc7a38fc9162a 0x130c1e783e90792 0x2fc3b5845f0992))))))) (q (q (q (q (q (q (w 0x1c14385872d11aa 0x317c04f86110946 0x7e416583bb03f2 0x19e455c878c817f) (w 0x121c4e484d109aa 0x135455c8b148187 0x1dac57384c30792 0x27409780e70186)) (q (w 0x54081806f0c22 0x2aec68f8dfc8187 0x46c08380bf0fc2 0x4bc081806f013a) (w 0x2fe06180e7002a 0x203c1f48e230735 0x128c206841d0992 0x4d209cc611068e))) (q (q (w 0x11742308463079e 0x62c3ce850f0272 0x27c06180b5017e 0x39c25181070206) (w 0x4bc08d83470066 0x1bc308809d002a 0x24c2037c033108e 0x333c200832f1c9e)) (q (w 0x114c4cc409d978e 0x7c03787eb0c2a 0x33e40108015014a 0x7e073806f026e) (w 0x2fe00a812d12a9 0x117c1e684010d0d 0x191435881c1085e 0x5427b84fb1416)))) (q (q (q (w 0x4b407386b119ea 0x30e05f801509f6 0x1bc0618dbf1e75 0x2ae404e40c3803e) (w 0x345c02987f1156e 0xf2c26a84af0846 0xcc07380bf0186 0x13dc00a812d00de)) (q (w 0x1bc7ac401f803e 0x7e00a801f023a 0x242a019cbd30fd5 0x255a04ec4610032) (w 0x13ec7ac40bf83f6 0x185404e40c380de 0x5400f80c301ce 0x540378f3a802b))) (q (q (w 0x13e428c8886802b 0x1be2dc8658803f 0x16204ec2bd0fc1 0xd1c49b40c3898e) (w 0x40e10a8a2e81cf 0x283207dc0fb034d 0x157465841358b72 0x107420c8db6826f)) (q (w 0x50627a8d1a8273 0x3cb45f280f51029 0x15741fa87471122 0x156c17785591066) (w 0x3fca07ac1e30972 0x2df40a1cacf002a 0x50a0b9cbf5028f 0x1a246f1418d8a3a))))) (q (q (q (q (w 0x69e2bd86408333 0x3c9c2dc84db15d1 0x1745b98b7c8353 0xfa20decf270d12) (w 0x40fa0e0c9970b9e 0x3bd40a141e386f6 0x8362ce8a5e83f3 0x58e0418163036d)) (q (w 0x9ca10bc1091c85 0x3664554422b98a2 0x91e7d89028847f 0x91a0dec0590379) (w 0xa7417c424798ce 0xe445ce4255950a 0x1ea212dcba3071a 0x24a142c81503ba))) (q (q (w 0x21b40db409385b2 0x12ec0948df08513 0x6942ab4299990a 0x218c74a41a5895a) (w 0x73a0eec1dd137e 0x60409682bd8122 0x1564636818685b3 0x74c24b81e0830f)) (q (w 0x7f44c342dd977e 0x1e0c0ed87ca85f3 0x3d320edc1e10f3a 0x136c626431390fe) (w 0xd4e0948c32865f 0x1c0028c671b09 0x27f21bac12502ce 0x345c55e438d94b2)))) (q (q (q (w 0xfd60a587e08737 0x10062ae805d1f2d 0x20c221ac2db0611 0x3bac2d442d785ae) (w 0x2fa400444538e56 0x1fcc5f3800888e3 0x19cc33d84b91066 0x27f460944778cf2)) (q (w 0x118422c84fd011e 0x27ac30a899888f7 0x120649187e088fb 0x130e4248daf0b45) (w 0x78e7d788ef03c5 0x3342262c51f165d 0x3f3c2d244c7849e 0x23645c744c9912e))) (q (q (w 0x36bc26444d78ac6 0x19dc08244c99092 0x1df4487410582f2 0x13d664188be89e7) (w 0x3e1a279c4f31a11 0x13ca27cc8070bb6 0x3e403944f3841e 0x37ac2c485b280e7)) (q (w 0x1466344866c81f3 0x140229fc67d1069 0x65440b4117822e 0x216c5de8379073e) (w 0x1cf42d28c8d0aba 0x6d414988610f86 0x562149c1df021a 0xa3465b41598366)))))) (q (q (q (q (q (w 0x15061a388b8873f 0x378a069c34701a5 0x1a241d04543851a 0xeae0d983aa8743) (w 0x353a145c28d0515 0x52c2e540c38186 0x16e614805a8a8b 0x394a2bdc6931f95)) (q (w 0x300c10845898d1a 0x66e0cd8b568b2b 0x1a7a2d0c615147d 0x120c6ce41df83be) (w 0x16ce30c8dfa8b47 0x31d22e5c60f1325 0x120c247460b8d12 0x9630a8024891f))) (q (q (w 0x2a1a315c00714f5 0x156a322c143181a 0x10740bf9097002a 0x2a3430a90148cb3) (w 0x1a4443487911116 0x5541a388170fb2 0x41fa336cc870fc2 0x235442385a909da)) (q (w 0x3a4c382870b10c2 0x32e234fc8330fc2 0x205434f83790be6 0x117460b84630fba) (w 0x107433c884d0c2a 0x19b402581551066 0x12cc0ba83470822 0x111408f84b90cb2)))) (q (q (q (w 0x1172336c2ef190e 0x12c33686111392 0x75a336c4b3083a 0x20143e0878f0596) (w 0x2f6c40a87e10fae 0x111408f834707aa 0x12cc4788ec30cb2 0x332405080750ab6)) (q (w 0x75e25c841d0c22 0x3d9234fc6791025 0x37d40ab837b10d2 0x1a7c3eb8833202e) (w 0x1f84352c8330822 0x1a9c2c18a708d4f 0x332405081d71a32 0x3b0c30889c911e2))) (q (q (w 0x111408f83470006 0x156c25987f50cb2 0x75e25c841d0ab2 0x2efc5e7888b1e31) (w 0x10445ed8579114a 0x12e4003800303a2 0x18dc67080ca8d8b 0x2b2402f83fd00ae)) (q (w 0x1cb620e808f1116 0x10743fa874d1991 0x24ec52d472f8972 0x18541ea845908c6) (w 0xec43f088472016 0x1cb439780750142 0x15743fa8445023e 0x12cc4e786c503ae))))) (q (q (q (q (w 0x196420e85590ab6 0x1c82396c3470972 0x8e473f89511212 0x21742018a5b21ca) (w 0xec430a83d508b2 0x1d405087e10d4e 0x111408f8347000e 0x339455580568e43)) (q (w 0xc7418690a31176 0x332430a8619143e 0x111408f83470006 0x196420e855b022a) (w 0x1c82186c1d70972 0x1674186808f0446 0x4543fa83c70e5a 0x12cc4e786c503ae))) (q (q (w 0x196420e85590ab6 0x211a08ac3470972 0x21543eb878f01ea 0x1f8420e8075011e) (w 0x3324486845a81eb 0x4545dd871501ea 0x10740eb87f50006 0x259a07ac4b90cb2)) (q (w 0x284353861507aa 0x1f744f7872f011e 0x1fd425980f50af2 0xd1c20e855b0ab2) (w 0x12e432c8445023e 0xf1c5f6900a81eb 0x107442f86150792 0x167208ac0f50096)))) (q (q (q (w 0x18542dc8115161a 0x10741e383c910be 0x1c0ba8ba50096 0x111408f80f50cda) (w 0x216a08ac4b90cb2 0x1db434e881b1d26 0x20141af86fb0e0a 0x194c1e1865d0602)) (q (w 0x18dc2dc86110fc2 0x1140aa8437151a 0x1c5d2855d0822 0x22247b084b90cb2) (w 0xd1c336841d022a 0x3d40ba8445023e 0xf342dc8a3483af 0x5d45d2811503ae))) (q (q (w 0x47c07a866d000e 0x75e25c8659088a 0x1c142d383b71021 0xd7c37f86fb11aa) (w 0x15742088155100a 0xd1c4448f6113de 0x137c32b830108c6 0x185422e8437079a)) (q (w 0x45420e804b03ae 0x47c0038175174a 0x3d43368659088a 0x21a440a40f58972) (w 0x325a08ac7d70f1e 0xf6c0a1888d09a2 0x75e07a902b0c22 0x18da111c67501e9)))))))) (q (q (q (q (q (q (q (w 0xf344e48bf100ce 0xc3b48015095a 0x2ce20e80b301ea 0x2614050813b0fc1) (w 0x10743b5845d0faa 0x1d1c44890328277 0x41c09781ef0b4e 0x12b428b856f0a02)) (q (w 0x118c24189c9108a 0xdf405987bf0276 0x200c409878d10a6 0xd1c11188330ce6) (w 0x75c3088ec301ea 0x39a2059c6112116 0x3d4025841d077e 0x7440e587d68277))) (q (q (w 0x27c4d941d78756 0x75e1a381d7011e 0x19d4734818d1065 0x9f42ac422381ea) (w 0x8e441983db03f2 0x10744a886751cd2 0xc7c111800b01ea 0x23c04f80a10fc2)) (q (w 0x4ec0eb80b300ea 0x21a2005c3471ec2 0x22b43c687d5130a 0x19d4339883313d6) (w 0x23e1a38f61102a 0x367a111c347142d 0x9f613f8223068a 0x15c5458d811d71)))) (q (q (q (w 0xd1c20e861904fa 0x15c04787e080af 0x75c05980f5083a 0xefa02bc13b0016) (w 0x23e00580f5083a 0xc35b86b11955 0x2d1a0ebc41d000e 0x1ac42ad827d802a)) (q (w 0x3d420e80070006 0x12b415a8554861b 0x217c22e888b056b 0x107404781d7061a) (w 0x4ec00580b301ea 0xad40eb408f80ae 0xefc1e680f5083a 0x23c30c886b10be))) (q (q (w 0x107409d800b00ae 0x2d72005c0b301ea 0x93c0eb8141095a 0x217c3b4801501da) (w 0xc05086191886 0x5d405980f5083a 0xf4c23d40578016 0x23e20e8769078e)) (q (w 0x2fc209dc8b308b1 0xc186808f002a 0x3d441b817501ea 0x75e81580f4811f) (w 0x75c0a18d171af9 0x3d40058057011e 0x7e4734400b8166 0x61420e86930ab2))))) (q (q (q (q (w 0x2e07a800b1816 0x546788b7d0a09 0x6143a289030c6a 0x2c07a841d1816) (w 0x33c4186813a80af 0x18d400a81f90eae 0x1c655855b0ab2 0x2c34580f5083a)) (q (w 0xffc27e408f80ae 0x2e2c3ab83d30a96 0x2cc13e85528167 0x1074003800313d6) (w 0x15c005868b01ea 0x3d4815808f0096 0x2e005868b128e 0x27ac005805118d5))) (q (q (w 0x15e0508003083a 0x27ac02b87f10fe9 0x15e00580a1083a 0x20cc4a386750971) (w 0x7e43f8405780ae 0x12b468b8276811f 0x10743fa80570016 0x15c047855480af)) (q (w 0x3d64005841d0fea 0x3943f540578016 0x61400585b90fe2 0x27ac7ac408f80ae) (w 0x15c025841d011e 0xbbc2ab400b8016 0xe7c07240578972 0x29c30c8c4e811f)))) (q (q (q (w 0x16e432884488167 0x16fc39482b281cb 0x3d67fe86230b82 0x4ee0be81691ec1) (w 0x75e0928cb50551 0x1e6a13bc9c70fc1 0x9f63fd87c91cf6 0xad64ae840b16c5)) (q (w 0x16a43a3870d20e1 0xc766fc8008861b 0x22821dfc469123d 0x221eac56311be) (w 0x2df455c43ff9866 0x1d4144440b8b0a 0x9a41638d8b12de 0x116617985e6883b))) (q (q (w 0x11ee08585611399 0x112c1e8840f0e39 0x169c39e8775089a 0x58c0dc810b08f6) (w 0x11a428985111122 0x17842fe861e8217 0x218445382d305a2 0x158c29c874b036e)) (q (w 0x112c5a685a7078a 0x42c39587470eba 0x42e23485130a22 0xed43ae85fd0c41) (w 0x188c36c81b485a3 0x85c00085e102be 0xf143a582d10452 0x14442b1856111da)))))) (q (q (q (q (q (w 0x21c04184690a26 0x23ac25340018216 0x36436e415f8b4e 0x85c0da40d981e6) (w 0x25b43f040f382c6 0x6d61a587a882c7 0xb4640781650ff1 0xb4e090802f07ad)) (q (w 0x1f021e2c5171401 0x7d43c781eb0cbe 0xe320f5c8470f52 0x29720facea3045a) (w 0x19840c78c8b01d6 0x42e40f58913092e 0x26b44e9422d83a2 0x74485c81eb045a))) (q (q (w 0x8b485c90be845b 0x19dc02c422d83a2 0x288c24589fd21aa 0x7d475280451abe) (w 0x2ff45148ccb147a 0xd1c3f981d1045a 0x147486a422d83d6 0x1f740e185b4871b)) (q (w 0xe3402c81f915aa 0x5fc02981cd0cee 0x15041a387f30096 0x14e0f581d1000e) (w 0x27c0f582a10719 0x74402981cb009e 0x14e1a387f30cee 0x70e28a8e2f15d5)))) (q (q (q (w 0x7e63e081e70f1d 0x13fa150c7a9045a 0x15e406183f7135e 0x3c1c2da858718ae) (w 0xa846b786f10a3a 0x14e0f581d100a6 0x2bc0268d890c55 0x5ac1c487370de2)) (q (w 0x7ac0e882a118e2 0x14e029822d0556 0x2ec116c5450011 0xa860ff8d6f068e) (w 0xa8486a85790459 0x126a0ffcd6f03fe 0x7e2116cac304c2 0x7ac3d481d103fe))) (q (q (w 0x35ca0fcc0530fc2 0x125c0fa83ad052e 0x42e453782e3012e 0x14c3f0814b03f2) (w 0x14e1a381d103d6 0x125c0f5414b8606 0x19dc4a0414b8296 0x2a0437883470fe6)) (q (w 0x7ae029814b163e 0x2c7c0f5851d0b61 0x14e0e880530296 0x7e442801f0285) (w 0xc629181210061 0x2ab2029c35700a5 0x34ec3f0414b8a4a 0x1414606850683d7))))) (q (q (q (q (w 0x7440a581cc83eb 0x7cc3c7414b825a 0x74485c87a9102a 0x76a0a5c14b00a6) (w 0xf644d541f9892e 0x1ac03483cd046e 0xbc55680c880d3 0x16d469441ff83a2)) (q (w 0x52c02981d103fe 0x52c02981d10c0e 0x52c029865483ff 0x315c0d1803084c3) (w 0x3f403440318b6e 0x34a401782d302a6 0x7fc13081210062 0xc60a5805303a2))) (q (q (w 0x74401885b51901 0x3122018c14b00a6 0x68e28f806980a6 0x74a018c14b0062) (w 0x14c0188bbf03f2 0x147c86b40318296 0x7440ed8d291366 0xc4201814b00a6)) (q (w 0x2efc24b81d283ff 0x14c0ff802f04c3 0x29243eb402f8296 0x7fe3d4814b00a6) (w 0xa861618d8d0589 0x15e462b80c31395 0x1407e87dd0b62 0x147c09081530062)))) (q (q (q (w 0xc601781d103fe 0x54c01884e10b61 0x7fc090851f07ae 0x1a4017800503a2) (w 0xc6004802f8296 0x15e40e8851f0b61 0x1a402981f900d2 0x52e02984108243)) (q (w 0x2ec2d841218242 0x366453b40bb8af2 0x7442d885b50ae6 0x374c004415380a6) (w 0x254c017815313fa 0x72408e812f0176 0x2ee017891303a2 0xc20a9c02f1225))) (q (q (w 0xd32018c1d112a6 0x1e0a0fcc1d1119e 0x233c3d481e71996 0x14c0fc87b50012) (w 0x79e0e88953005e 0x15e451c83f9051d 0x12b40a981e7119e 0x48205dc1d10176)) (q (w 0x4744ce40318062 0x744665818a82a7 0x2ec029803102a6 0x47462040318242) (w 0x14c01881f703de 0x2ec0e88953005e 0xbc09089130242 0x211c029864e8063))))))) (q (q (q (q (q (q (w 0x2ec0e886f88177 0x54e02988148243 0x324066826b006d 0x3360e88d6e8193) (w 0x220f3ca4b0799 0x2cfc066c02f019a 0x14c0c5811d03a2 0x315a090c0bb0242)) (q (w 0x34242d8805915fe 0x37aa0ffc9fd03f3 0x19c0e1426b83a2 0x16dc004851f02d2) (w 0xbc0e8858b1ade 0x14c28f8a7680cf 0xb4e0298a76858b 0xb160e882c50b69))) (q (q (w 0x19e162806704d5 0x9ae4cf8b590e71 0x3ab4135822d00b1 0x38444cf80430386) (w 0x74406681691256 0x3ac262406780ce 0x23340e4804b031e 0x74403382d3023a)) (q (w 0x16d2033c1210062 0x7a440a40cd83a2 0x147406641c38f82 0x24093898283d3) (w 0x122c4fe802f1b32 0x7a6033812103d2 0x28a43d480530385 0x2cba0e1c06703d2)))) (q (q (q (w 0x36644fe81c3060a 0x19c09081d10916 0x27f403180c88387 0xbc4ff85b50a36) (w 0x7a40e181d10116 0x2d02031c12100ce 0x125c208406792be 0x7e2064c06300a6)) (q (w 0x26cc28f803103a2 0x14c03180c903b6 0xc602980631892 0x1ba064c52500b9) (w 0x70e25781218cc6 0xf4c0f4c01509f9 0x27fc69441f993ce 0x8b602981d103b6))) (q (q (w 0x18c62480310199 0x26c3f040cd80a6 0x18c0d180cc858b 0x18c029822d04c2) (w 0x365c3f040318062 0x3361c187e080c7 0x27f20d1c2e70fc1 0x15ec0ff422d8916)) (q (w 0x147c2da8a2f0296 0xc402981d105ba 0x9aa034c15300d2 0x10c33b89f31282) (w 0x28f408e82d30396 0x5f40e4812f0fe6 0x2403481d10062 0x1a40e88cc5005e))))) (q (q (q (q (w 0x7fc6f5414b8062 0x52c496800882a7 0x7440188069198a 0x2ee05d802f805e) (w 0x2ec46e86f90315 0x14c0188069005e 0x7f45c6402f83a2 0x44c81440319452)) (q (w 0x14e6a688f50392 0xc75983df1895 0x7c402987c080d3 0x20546248b230b5a) (w 0xbc37b81d10b3e 0x2ee044891e80a7 0x44e25d81270a01 0x2e420a5c55d0835))) (q (q (w 0x19dc79d81f18c2e 0x20920ffc3470fe6 0x118c234840d11f6 0x21540868ed314ae) (w 0x3e5c0e381d50fae 0x22fc1f4880510b2 0x19dc79d8f590c2e 0x1fcc02981ff107e)) (q (w 0x7fe1ab87a9068e 0x23ec7cb84331189 0x16a42ae84630eca 0x6e4430873d0b4a) (w 0x345c48087d7021a 0x145c2178ef900ea 0x50c1ed81470a12 0x1ea41a387f300a6)))) (q (q (q (w 0xd1c79d81ff06ae 0x3cea130c3471eb2 0x9861a382610c2a 0x2df412883c91841) (w 0x1f5c0c08a5104d7 0x37bc3a38891137e 0x3cec54f82ef10aa 0xd1c3f980530cee)) (q (w 0x7fc3f083570f52 0x1a4c37b8261104a 0x6045d48a3685a7 0xd546ca8009046e) (w 0x19dc1778b99069e 0x1a4c35983470fe6 0xd5c55782d30a12 0xb4e37b81ff04c2))) (q (q (w 0x19dc00b89111841 0xb7405d87d685bb 0xbbc42a83c508d2 0x19dc79d81d50972) (w 0x14c37b82d3100a 0x98441283470fe6 0x100205dc1ff0fc2 0x14c30e887b0a12)) (q (w 0x98441281ff0fc2 0xd1c3f9810d0176 0x2012169c3570f52 0x1fcc33b81d506e2) (w 0xb8e1a382dd9e76 0x3c41f6800d0e21 0x29a409e813f01ee 0x1b4c1ab87a9166e)))))) (q (q (q (q (q (w 0x169c39e87750e8e 0xa3450c87c10aca 0x1fcc33b82d30fae 0x11a4029883f068e) (w 0x209405d82e310aa 0x336c0e5400d84c2 0x1f84006807500fe 0x1f5c130882503fe)) (q (w 0x19dc171885505a6 0x3bc2006c3470fe6 0x5f429e80090946 0x3cec2e6800d02aa) (w 0x1cf44748105117e 0x28643e085650b4e 0x19dc16987d7051a 0x14c41f83470fe6))) (q (q (w 0x1bdc171885508d2 0x3613088250176 0x1e3c00d8e311835 0x2a440aa82bd039e) (w 0x4b41f085070946 0x26ec3c740f180a6 0x1f5c1ab87a9038a 0xd1c3f9867705a6)) (q (w 0x15942d387470da6 0x21542348053107e 0x1424130882505c6 0x2ec37b8b7d084e) (w 0x1a0c32940f78076 0x240be80f709ee 0x7fc3f0800d01e2 0x1f042b281051e76)))) (q (q (q (w 0xb4c3eb828d1432 0x20fc1a387f30cee 0x2ec37b82e310aa 0x1d4392400d8a12) (w 0x5f40e280790f1e 0x41c0ff87e100a6 0x2a440aa89b880f3 0x3c428384a30ca2)) (q (w 0xce403c800907c2 0x14c284800d020e 0x41479d81ff0fc2 0xa3450c87c10aca) (w 0xb8c42a82d30fae 0x1bdc1a387f30cee 0x34fa006c0bb107e 0xd3c11b8009070e))) (q (q (w 0xa34006835516da 0xb4c3eb8f3b020a 0x19dc37b82e310aa 0x31e2006c3470fe6) (w 0x3f7c3e0815b06fe 0xc6440283c50202 0x1843c74079868e 0x18641282e900fe)) (q (w 0x3c6358864b1979 0x3c42518a8300f1 0x18459b83cf09fa 0x1cf439f877511d2) (w 0x169c11b800910b2 0x2db45fc834f00ba 0x201400b840106aa 0x11a416987d7001a))))) (q (q (q (q (w 0x3cec02c82e310aa 0xd1c3f980530cee 0x20940ff87e106ae 0x2ec37b883f04c2) (w 0x1866ff87e0801b 0x1e602e8a8f12b9 0x8da05dc87d1919 0xe4413940f18742)) (q (w 0x12cc5f740f78456 0x6cc7c08412820b 0x360068846827b 0x3d5a09fc86f1075) (w 0x1ec20e2c83f1f2e 0x34cc3f787e510f2 0xbaa0ffc8330cfa 0x1ef41bd83b718fa))) (q (q (w 0x13b427889588457 0x203c5bd880a84c3 0xb4e7c682b284e7 0xb8e12789a90541) (w 0xdf43a8810705d5 0xc0e7b58b4e85d3 0xab2174c16505d1 0xba43f042ad91aa)) (q (w 0x2844e0896e860b 0x2f218cc8af0012 0xc6205ec1591ec2 0x29e218cc3db17c2) (w 0x1d7c171433980ea 0xa24382807510c2 0xb8a1a6c1650776 0x1d408382e38c2e)))) (q (q (q (w 0xe26166828886ff 0x7c23e80070265 0x185404d8069110a 0x30c419480fa803f) (w 0xb8c1c1805100be 0x185c16189c712de 0xb8a02fc09b049e 0x169a034c24f0606)) (q (w 0x119a04dc4650ada 0x118c19c40fb91da 0xc0e1be88688587 0x1f8219cc7851056) (w 0x13ec076438d85e2 0x25bc02a89c68743 0xa440838a7c875b 0xf161be815705d6))) (q (q (w 0x186c00583530011 0x2247c7891e87af 0x253a1efc82507b3 0x2ec441943ed8c1e) (w 0x100625c8a9e87ef 0x76a201c61507d1 0x103e0e884f318ee 0x23a43b782bf0e81)) (q (w 0xdf438287070df6 0x315c71781f8857f 0x41c08883f68837 0x1e9c367878c8223) (w 0x2cc3f043f7908a 0xbbc0a880088167 0x223a0a8cbe90016 0x22bc3f044338972))))))))) (q (q (q (q (q (q (q (q (w 0x3a4a233c00908cb 0xc0409a447b90c6 0x18ca09ac6fd06be 0xa440db447d85ce) (w 0x129e43889e48523 0x55c2ab85790f69 0x3f1438b44c582aa 0x137e425882b0f26)) (q (w 0x13865be8c610799 0x89469080dd0d81 0x3c3c16d834b0fc2 0x98c6d682370462) (w 0x17fc21b843b058e 0x13841e585851f42 0x8e430781b3167a 0xb844d042319a0e))) (q (q (w 0xd6c2e58b8514d6 0x1aca131c5e30c1e 0x98c11882db8d2a 0x2dc2118cd170c1e) (w 0x116411b82e7068a 0x3182270cc6514d6 0x1384246835b0a2e 0x211a270c5e30c1e)) (q (w 0x13b64c68f611482 0x345c11884e105b5 0x17bc2c742318c1e 0x3d8414d42db8c1e) (w 0x8bc0d88707131a 0x13b20d8c3290656 0x8940d88a7501ba 0x29ac1638e2115f2)))) (q (q (q (w 0x2b741e58ad10bea 0x14242f185ab0c1e 0x190c35941b185b6 0x137c6d981b0845f) (w 0x6cc63282db0a12 0x1d840c841b18b56 0x21843ba88d51d52 0xeec3f087050e16)) (q (w 0x6cc1cc82c705c2 0x644117835a8323 0x16ac2f1860f1572 0x64611881b108c6) (w 0x1c341638b931009 0x21d41e687470b0a 0x64428485e509be 0x6c4231849d108e))) (q (q (w 0x37b20c8c2310b56 0x5541448fa903aa 0x1a8c71084ed035e 0xca454f83e90656) (w 0x8dc28487e1068a 0x116416d82c705ce 0x183c0d98c6514d6 0x6c60c882310bc6)) (q (w 0x8dc0ff83290181 0x30617682f31c0a 0x26347b08ae5108d 0x2a4c09e8f0883ff) (w 0x7fc0d78155108e 0x266c7ca82a710b2 0x20cc2d580c11b46 0x136429584dd0a12))))) (q (q (q (q (w 0x118c2468a0f0a2e 0x178c11881910362 0x215c3aa40c18c1e 0x646198877f0fd2) (w 0xb020d8c6170dad 0x1402117c8550bbe 0x25dc11c81070742 0x1f841d88d211212)) (q (w 0x2582118c1b31186 0x19dc3bf87e917aa 0x345c50583cf0462 0x8bc343866b2056) (w 0x8be0608e1910aa 0x52460485db14f1 0x6cc3f083b11a42 0x1a1411741499c32))) (q (q (w 0x21d41d8891a8463 0x1fcc68b88471186 0x8bc28482310cee 0x176a117c0c11c32) (w 0xb1c354841d164a 0x6cc12780691c4e 0x2104622885a80d3 0x1d5442b86688463)) (q (w 0x3e1411886230cca 0x30470c87e10762 0x1a433b81908537 0x8bc0608e190536) (w 0xdf456541918bbe 0x4fc3c5884b1092 0xa6a153c8011042 0x20cc2ef81910c2e)))) (q (q (q (w 0x30411782a70cea 0x1fb41ea87e48323 0x2652160c7f715be 0x10b41f884cd16de) (w 0x1d7438f88750b4e 0x3e141da82310e8e 0x1f841d8829b1a42 0xa9c41985bd0366)) (q (w 0x230a118c0c11c32 0xb04118829b9a2e 0xa9c33a81910cee 0x6460608e19045e) (w 0x1fcc0a4861700d1 0x30470c85090cee 0xec41da40698322 0x1fcc03485df0536))) (q (q (w 0x142443a86770e8e 0x386411782a70322 0x2346e840698182 0xbc40d8808d8742) (w 0x3e420a4c24f1a2e 0x1a046e341918182 0x93c115841d1bfe 0x8dc40085e90c2e)) (q (w 0x3a6c1c4422b8bd6 0xd14115822f8fc2 0x8c6424813f0366 0x8c4153c6770fdd) (w 0xa820c8c0c10322 0x185c1278d171a8e 0x93c3384231868a 0xe2442442c19bc6)))))) (q (q (q (q (q (w 0x1692170ce9b027e 0x4244e686b50abe 0x21443088d514da 0xa24382870b0102) (w 0x22543fd8f5f0f3e 0x6cc2348473059a 0x5243f088550213 0x8ba0a4c34b072e)) (q (w 0x52409f88490536 0x109c03480c10366 0x1a1c3358a63079a 0x19dc6f241498322) (w 0x5260608149054e 0xe5c42a846f0211 0x6cc16087e105c2 0x39cc0a485250182))) (q (q (w 0x2342ee4149a056 0x185c1278d170542 0x6460cb8854811b 0x1c3444888951fd1) (w 0x8be0448b410e56 0x23546ee89cd10e9 0x1c2c040808510c2 0xb3444a82890e0a)) (q (w 0x8bc4138f5f0f3e 0x282c1e683cf084e 0x6442ef86870cd6 0x211c1a58a630366) (w 0x2061a2808d0fc2 0x6cc2ed8f9914f1 0x21d43a3870d112a 0x1f8442380858a12)))) (q (q (q (w 0x20681580810582 0x1af4255830701b1 0x1c644e686b501e6 0x57c00085610abe) (w 0x42c2888083010e 0x20473940018a26 0x1a606080690292 0xdf4174823d0c7d)) (q (w 0x206234885b100e 0x19a41be82bf076d 0x204041c7fb1056 0x2bec3f04081872e) (w 0x212c1be82e9076e 0x23640088211076 0x216c1ea82e90479 0xdfc53c40d99082))) (q (q (w 0xd2c3d640f39526 0x16f417480f30002 0x2dea000c16509ce 0x43f082cd10da) (w 0x85c04381b88003 0xbaa079c16118aa 0x1e8c47680f31d62 0xfac75740f38696)) (q (w 0xb341588b4115c2 0x169c04d80f30fc2 0x21843ba88d510ea 0xdf41db87050e16) (w 0x201406c80011086 0x20e041881e8003 0x20404180012055 0x3040348e73011a))))) (q (q (q (q (w 0x1a67db87fa8003 0x1743f085250211 0x11bc34480591bc6 0xa9407887b68103) (w 0x20e7ab855d0aca 0x215423480811066 0x2061a4839700d2 0x1f841bc847b16f5)) (q (w 0x1a2402c8de3177a 0x169c2ae8bbc811b 0xed43d98747174e 0x201c7d482cd03b2) (w 0x3baa06cc1b30ffe 0x1b7c53c88330e4e 0x1f845bd8089011a 0x2360b286891bc6))) (q (q (w 0x21602c808500b9 0x20e1a4808d0105 0x22443082611e45 0x20cc041881f114e) (w 0x36442a82cd010a 0x378c3f088470102 0x1eaa040c6890692 0x17428485250526)) (q (w 0x1e7a041c53f00b2 0x2ef42928379032a 0x11a47c4805900ba 0xe5c03481650106) (w 0x16406440839bca 0xde45b38874810b 0x16402e8bbd0a12 0x20442380831eb2)))) (q (q (q (w 0x2a243988b8e8103 0x216c4b288a3088e 0x1a4412816508d2 0x135c42c4083872e) (w 0x20fc0408083100a 0x642380c10002 0x172040c6731005 0x20147ab855d0352)) (q (w 0x216434481bd1066 0x184c21a82368107 0x3061a2808d8c4e 0x3043f08089136d) (w 0x20cc54e8b6b104a 0x20c1be8f810ac6 0x20fc0008e69100a 0x254439585c28107))) (q (q (w 0xaa2060c089076a 0x473440c98252 0x224444981b881b3 0x3c639e87750e8e) (w 0x6cc7d482cd01e9 0x20e2079c8070ff6 0xd2465841099f02 0x158c6d888548217)) (q (w 0xd14085885906fa 0x5264128059100a 0x424344832f00b9 0x5244198f570aba) (w 0x20c00085b9100a 0x20e423883f01b2 0x604180011e75 0x20e65d852114a9))))))) (q (q (q (q (q (q (w 0x102c5be8c5b0a01 0x1cac7c980d98b0a 0xcfc63284631682 0x341c1f68345046e) (w 0xf3c46187e10692 0x183c2f18d170baa 0x52627082628213 0xd143078a731739)) (q (w 0xe6c68b814882bf 0x209430780010212 0x378c0c887e08213 0x177c7c780010d16) (w 0x88412a41498212 0x378430286ad0746 0x14845cb41618c82 0x38640b082368323))) (q (q (w 0x174c1d0416188c6 0x25443028a3a8353 0x6a42ec8239046e 0x247c42a82cd0d66) (w 0x6443ab864102c2 0x345c1a48149068a 0x378c3f0834b0112 0x42400081b30d16)) (q (w 0x127c7b08b668293 0x14020b0c55d16ca 0x1134284872b0dc6 0x42ba0d4c4691b72) (w 0x6a403a896f075a 0xf3c1d0885502c2 0x345c30b824f05e2 0xe842ee41a98bd2)))) (q (q (q (w 0x85e084885483b3 0x1f8410b8469032d 0x42400085df0352 0x14245ca41498292) (w 0x1d1c5a08def079e 0x11a416683b50e56 0x345c46187e110aa 0x209481581090292)) (q (w 0x52655f80788213 0xf7c42d83c50fc1 0x12e42be81610f86 0x30820b0c14905de) (w 0x6a61e383c90a42 0x1f8430b824f0759 0x21541df80750112 0x12e420081611832))) (q (q (w 0x114a0b0c1a905de 0x11a416683b50e8e 0x7c43f0808910aa 0x4240b084011066) (w 0x4264128001100a 0x58625685171541 0x39a210bc5210575 0xff406742218212)) (q (w 0xf344838ab10706 0x4c40918da506c6 0x2a740648bb114a2 0x33e25c82ef13b2) (w 0x15742848b990865 0x48e1778b531526 0x16e409181071711 0x1e040678155045f))))) (q (q (q (q (w 0x3241df807500fa 0x1a433c883305de 0x3b3c0d98803100e 0x3154117407d8972) (w 0x19fc23483bf010e 0x139c7678333109e 0x21e25c82ef0192 0x2ec42dc86c31419)) (q (w 0x48c23487c2819f 0x11dc083817503c6 0xc040aa82ef13c2 0x2e620f1c5b9141a) (w 0x2e7c0f1822f8d06 0x32404380cf0b72 0x88403e84b91d9e 0x42480580010212))) (q (q (w 0x21e3618bb080fb 0x17d470284931541 0x33e2d2869b0a12 0x33c2ae822f0865) (w 0x1b6c430876f0e7a 0x20240438155036e 0x2e7c58683c30cba 0x201c23587810b72)) (q (w 0xbbc06483bf123e 0x22440190030972 0x3c9c55f8eba810f 0xf3c48340cf85de) (w 0x4c46d2844f03c7 0x2ec4528840d020e 0xbbc25c81b30ab6 0xc047aa835e8263)))) (q (q (q (w 0x12e406785b90786 0x1b6c37e83d905de 0x3240988155036e 0x21c04484b905de) (w 0x42403e87e12016 0x375203ec0010442 0x21e1778f27157e 0x1f6423807d1049)) (q (w 0x39ca084cd1709c1 0x1574103422180fa 0x55447180e316a6 0x33043318c2114a2) (w 0x14dc5228b99020e 0x2a4a103c2ef0972 0x1e6c528810d02aa 0x81c284852516fa))) (q (q (w 0x1fcc17784b900d2 0x2d4c0a5800880d3 0x3084528815501c6 0x29140838cc10cc6) (w 0x21620a5c2ef0972 0x2e640a542078292 0x142443e8dee8297 0x215423482070296)) (q (w 0x42008069104a 0x1f47ac822100fa 0x54c269859a8003 0x183428085b1145e) (w 0x40c0a94069820e 0x1de0348077042a 0x2c2c2b3863d033d 0x147447280768207)))))) (q (q (q (q (q (w 0x13f425e813280ef 0x25843c7414b8a0a 0x192c6e585dc82a7 0x2faa0cfc4fd0d62) (w 0x22458d8859066a 0x52c0cf8de30fc2 0x23940348153079e 0x2aa423181b3068e)) (q (w 0x87410d8f0702b2 0x1bcc28e80590b62 0x19f441980770dbe 0x201441281d5049a) (w 0x9aa034c3470fe6 0x1de25c82ef13d2 0x1a41a381539eb2 0x1a61a387f30cee))) (q (q (w 0x5662d48c8d072d 0x3332034c0690019 0x67e2808505095a 0x960a185170049) (w 0x1bdc0a1851d0019 0x2c1ff406980d2 0x1d1c7a48da8840f 0x85653c85a902ca)) (q (w 0x1bda029c053108d 0x344a034c069005e 0x40aa10dc8f913de 0xbc7c44221805e) (w 0x30fa11ec7f3045f 0x7a4253424d879e 0x7a61e683d310e2 0x32b2034c0690ee5)))) (q (q (q (w 0x23440548e25063a 0x3adc42940a98c32 0x2ffc4d68506849f 0xf6c3a9890109a2) (w 0x201a12ac6150286 0x1ffc3c088091d6e 0x1a603487d684c3 0x1d9420b84371831)) (q (w 0x45e25d811684d7 0xb3c03f85c10565 0x3b9458642939d1e 0x16486a42a79296) (w 0x42140c342a98a3a 0x14b410d41878016 0x1c6c41f421b91f2 0x29c215fc8590f82))) (q (q (w 0x10fc7eb85af0bda 0x1f82160c6110906 0xaac05740a7814e 0x2ae15580aa815f) (w 0xbda143c2ab050d 0xa0c3f042cf8556 0x25e04b87e08507 0x1f8215bc2b70fc1)) (q (w 0xb7c3f040a18142 0xb8615582fa85bf 0x1f8213fc27f0fc1 0xaac4d042e78e2a) (w 0xbae51287e085d3 0x2d1a178c2ab0ee1 0xaac50f42f38556 0xbee1558b7685ef))))) (q (q (q (q (w 0x1f82183c2ab199d 0x275c3f0431d9a72 0x97612e87e08657 0x1f82197cc990fc1) (w 0x22ac3f04335928a 0xdfe65387e086b7 0x2eda1c1c2ab16e1 0x373c3f043898556)) (q (w 0xe861558aee872f 0x2f621d1c9470fc1 0xaac59543b18556 0xf161558bf08787) (w 0x1f821e9c2ab1aa1 0xaac31843d59262 0xf7e83487e087b3 0x1f821f5d0770fc1))) (q (q (w 0x250c3f043ed9576 0xffe39d87e087fb 0x26e2205caf50fc1 0xaac3e344358556) (w 0x114e1558c84888f 0x1f8222cce290fc1 0xaac5a5446b9a3e 0x124e46887e088ef)) (q (w 0x2aba01ac0350fc1 0xaac4fa44a78556 0x12f61558c3a8957 0x1f82268cee90fc1) (w 0x150c3f044d7963a 0x137e3bc87e089b3 0x1f82270cd9f0fc1 0xaac4b342438486)))) (q (q (q (w 0x13ce2a787e089db 0x1f8227dc2ab0be1 0x16cc3f044ff92f6 0x14461558cb28a0f) (w 0x1f82172c2ab05c9 0x35a43f041c7838e 0x14564ab87e08a27 0x1f82212c4250fc1)) (q (w 0x27ec3f0451b9af2 0x14861558ae28a3f 0x1f8205fc0bf0fc1 0xdac3f042af855e) (w 0x148e5aa87e086d7 0x1f82122c2450fc1 0x6643f04539995a 0x3de07b87e08333))) (q (q (w 0xa62049c0930fc1 0xaac1ba42998556 0x131e26387e086eb 0x1f8229ec6e50fc1) (w 0xa843f041f183e2 0x107620e87e08543 0x1f820c8c2ab0321 0x421c3f0429b8536)) (q (w 0x8c611887e08557 0x1f820d8c1b10fc1 0x389c3f043ad875a 0xb8e17187e08a7f) (w 0x1f8200fc01f0fc1 0xc643f040a98152 0x15063ed87e08633 0x1f8223ec47d0fc1)))))))) (q (q (q (q (q (q (w 0x2343f0405f80be 0x8ae11587e0811b 0x72a1a6c34d0fc1 0xbc0e881c90ece) (w 0x1a4105821a8a87 0x19dc201421b801a 0x19dc12a8f888a8b 0x3ce4034820b0436)) (q (w 0x19dc0a9421b801a 0x9560068f39068e 0x86c33b82a91eb1 0x9540068069068e) (w 0x40a034c3470fe6 0x24ca081c7ed0c76 0x3f4a10dc00902ce 0x2b0c61242558426))) (q (q (w 0x152e28e89f30b62 0x103e0e88edf081d 0x8046848c2d1dc1 0xaec0b083cc8a9f) (w 0xc7410d416196fa 0x33e205fc0bf03f6 0x23fc2d7421b8406 0x5ee0bd8334863b)) (q (w 0xc4e03483130fa5 0x14f22a9c0691029 0x8e4126453d881e 0x69e1e481a6849b) (w 0x13cc00a8b7d09f9 0x13f2059c0b307ba 0x18245be81a713da 0x105c44441a78a6e)))) (q (q (q (w 0x45a0d3c1a7078e 0x8b407c41178a4a 0x14f207cc2091d46 0xc8c54c422d80d2) (w 0x1a24199894b054e 0x2eac46242a78cee 0x2a9438585f511aa 0x17d439143239d26)) (q (w 0xde45de85f30aba 0xf2c48043238646 0x2279c1470286 0x14940a1455580d2) (w 0x16e433b81988abf 0x5241684561854e 0x226c69a891914f2 0x257428486150aaa))) (q (q (w 0x15840d983e90b8a 0xa9c2dc833300d2 0x16e20d9c8470cee 0x1f32168c2a70a8a) (w 0x1f2c3e987d90646 0x17403c80588a8b 0x151433e80171066 0x201403481b305a2)) (q (w 0x158415385b90cee 0xa9e42c81b380a6 0x23ec3c4840d03c9 0x85423184752072) (w 0x10bc00f850900ea 0x51c1ed814304d6 0x19dc03480010abe 0x3ce481b85530366))))) (q (q (q (q (w 0x71c199867d1066 0x20140e387d7100a 0x1eac13584f8803f 0x1f64000855f028e) (w 0x19f4419801f10b6 0x19dc0348f39038e 0x211c2a981b3100a 0x9ac56c883e803f)) (q (w 0x13cc0a387a90fae 0x78c01f41e58abe 0x311c1f885691f2e 0x37bc24f809b002e) (w 0x209479887d708d2 0x262c46a81e50aaa 0x1c2438588610eea 0x20cc1538b930e0a))) (q (q (w 0x201433b82cd0cfa 0x3ce400f85530366 0x7e029884710aa 0x6aa0d9c51d0781) (w 0x41fc19b835f117a 0x3d84215885912ca 0x154c0348529041e 0x14742d881c70ac2)) (q (w 0x3ce403b818d00b2 0x7c33e8833100a 0x16ec3c441e38cee 0x42cc0ca8ad91ebe) (w 0x1ea40d5870510c2 0x63442c837d03c6 0x19f44198f3900ee 0x15840e38677003e)))) (q (q (q (w 0x71c3eb8553100a 0x36c6ca4195900a 0x198c25784e514ba 0x16bc0f181951b32) (w 0x1dc0c6851d00b2 0x71c33e8f391066 0x7c40286770666 0x20544b28e6481b7)) (q (w 0x83c69088590fae 0xf0406d80690a52 0x63402c851d0b62 0x19dc4028f3900ee) (w 0x65633e8833003e 0x218410987050355 0x1a48598ddd017a 0x154c02c85b10782))) (q (q (w 0x3ce403b818d0a3a 0x65406d8677100a 0x1f5c33e8833003e 0x26940a6883e817b) (w 0x177c343865d10b2 0xee4384898b1a92 0xc7c7b0881510aa 0x16c423182090402)) (q (w 0x1dc0c680591552 0x3ce400b88330782 0x1a406d80bd0cfa 0x8bc00f88050cee) (w 0x1e3c0f687c0802f 0x175c1328382803f 0x6f205ec5e30c1e 0x75440240cf819e)))))) (q (q (q (q (w 0x8040cd4017802e 0x38045a2830881b7 0x41625c8104832b 0x18444e4897117ed) (w 0x105c22e41ab820a 0x1e3c0f987a8837b 0x272425a8450838f 0x3d1c2958a0e83ab)) (q (w 0x220f1c4631392 0x26f47cf81670bf2 0x5c3f941e5866a 0x79612281e483db) (w 0x2c4e1817b0011 0x7ce00a82b482f7 0x1382107c00b08e1 0x1f12109cf9f0a46))) (q (q (w 0x7a210ac98d11e6 0x6b40d7822501fa 0x12420c8a210aba 0x3f6034840d1b7a) (w 0x10ec1a5822501b9 0x117466e898f0942 0x11d410a80fd10be 0x1a440d88430f26)) (q (w 0x10a41f784ca81fb 0x2c2462388e1152e 0x20fc2b181651456 0x2e4c1be870511d2) (w 0x111403480fd102a 0x211c42a83130076 0xb1c1d380cd100a 0x1a465a80090426)))) (q (q (q (w 0x83c1a28f9f07d2 0x7b473485b900da 0x1b42dc820f1e2e 0x3e7c73481ed07d2) (w 0x1b42dc847081fb 0xcbc65a8f16835b 0x3f405081ad042b 0x39a47cf81ed07d2)) (q (w 0x79426b832081fb 0x4bc4568009039a 0x1b44de8069196a 0x198c2c9909e835b) (w 0x46c1a0806f044e 0xe9c0668981002a 0x1540248419066a 0x1c72883d50426))) (q (q (w 0xd140d686b706fe 0x7b403683e902f6 0x1a473480fd137a 0x371c3e040499f3e) (w 0x10742b2823700c2 0x273c0b287330456 0xa6c76086810692 0x6c403a88050fae)) (w 0x182441984a9068a 0x345c6df8b7f198e 0x1240f68ec11f3e 0xc3)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,4685791277847899815895538187108383),(5,14698537099),(6,1835201),(7,76473450394160155155742798),(9,127008694198473),(10,14161666199),(11,1523767),(15,85771571175457),(18,1040449725315743886),(19,673463562802440916150704545799),(22,1080987069898670224),(23,1761313),(24,118208171581585),(25,126458535764150),(26,8523413676186322133038),(28,139102583791803),(30,279801350429790208583092281358),(31,826971150172988688578250342470),(36,72544035688071785343205408),(41,1835041),(43,990912328974418034),(44,995415378846400626),(45,1139543211305984204),(46,139102986633330),(47,38385799326508025354556661432262467630),(48,5132043908650213288012755520307232),(49,80274080784430),(51,10588791429714879569951),(52,1581242),(54,13893034119),(56,1139534413333717165),(57,4462657536921223530864991035064458),(59,1040455223679311986),(60,1139537714016354418),(62,554659404363948011002140033055),(64,126456320385082),(65,9298244507668236132467),(66,9335034404227125551218),(67,9335088449622281666674),(70,1085484072388952110),(71,8338914727844826472562),(73,6383339152709354840110),(74,8781618566817366786183),(75,87420906364974),(77,12987070831176561827872),(78,792727004046802990),(80,113809051181102),(81,87420772081710),(83,113809051148334),(84,7637789804018046943278),(85,5829819724262903169071),(87,7600707155339020124207),(88,68009715170147407174836257),(89,986406529786765358),(93,37782510941183410327478304),(94,1085494518957391919),(95,87421711753262),(96,2089286283461090998871428260167711),(97,8154442781860782784658),(99,4868308172533060758422320203554848),(100,8486470661088258187378),(103,1139543211305975922),(105,1139543211372896334),(107,4317051569790614159411),(108,623994626103827574898491048051),(109,132506251944093),(110,544757697290793403921059741836),(114,8375790184001348624498),(115,58337607614449670245531799),(118,7785363769252576936051),(120,874050957662197947152369704974),(121,4868288392391437480103747749535775),(122,34155954793723862473629710),(123,6899838974626769027118),(124,1139534415212568721),(125,1010265462141119302712112185369),(129,65893172346853299598049309),(130,124259512524914),(132,9335137995814648029299),(133,1139531664286187634),(136,8080367521303252688919),(137,986407080079646867),(138,58034269161180827448770586),(139,120410952900755),(140,7637672709877576908938),(143,102816619053134),(144,1035945026377891954),(145,36391977464189806566101580000333611030),(152,36391977555809460539349934085079564319),(154,1032511514079277231324273270810),(155,1139509673046458461),(156,8006837301324398346379),(157,9298023791699646570557),(158,58033051464419825246535711),(159,8265123232001669980187),(160,1035947225468428422),(161,127008090284239),(162,69521536658088626178605256),(163,127008023109836),(164,1139537714016346226),(165,534855084039818960267346231410),(166,138548934844507),(168,8338914727846504489074),(169,1040455223679041650),(172,871582331249792817666055667744),(174,1751932692720738310),(175,9335137995815520755826),(176,623994626066952120393048621171),(177,1044962120432017454),(185,132506655056079),(189,8080606250023634649134),(195,5071159540429596757214337896267932),(197,1008911879848984609),(198,127008694264015),(200,8560329705974398525487),(202,1085484072388894766),(203,4169432579004432769056),(204,139103723995182),(205,132506251952285),(206,510089330454440609912405016590),(207,8523382169133892862102),(209,132503030603822),(210,75566350214594760002879642),(211,9335133485618555404495),(212,1040451924875878514),(213,623994626066983647790000365682),(217,1139537714418999410),(218,1499160),(221,968391028141899890),(222,8781636581767243210894),(224,76473081508807281145462898),(225,1035946126090846322),(226,76170369853034771941425183),(227,83572547919905),(233,864778000343957537),(234,596753597936247367525700157587),(235,8486470648442263855218),(236,4827785482279489265126480918397043),(237,864778000075456545),(238,23878683284364725808521241),(239,29319661219454987001913369),(240,711652313672458273),(241,479159448195181290078799175372521580716064),(243,968390482211733654),(244,968390482010407065),(245,87420973473838),(246,1523894),(247,1008911880117420065),(248,127008290783278),(249,626470203914054466487006650482),(250,8043748798918967836787),(251,1008911880117485601),(252,1013428677844263113),(255,343044673535470273236430106250778633576480),(259,8523382168583599734918),(262,5111786257847790164174259002900636),(263,8338914723446846963826),(264,846779546564911218),(265,62568774178110179411845166),(266,343042845583262644496558720657112611274784),(267,1135039611678564467),(269,64684246689392452439253131),(272,942113),(273,1080964527762538640),(278,8301967180557348880417),(279,450593),(280,8523359645636049657902),(285,8523409193480435769459),(286,1490977),(287,1013430876867559569),(289,72844680538322124657705006),(290,716158662482157614),(291,100615985537169),(293,9003051564293250801874),(294,1044962114861064231),(295,7140032171782591872310311928463377),(296,75566387090065759529402482),(298,15100780689),(299,626473226745130338876258680988),(300,16846266539),(301,842273747042017394),(302,1013423729169014830),(304,7140032174808780615930571496308768),(305,72846304045474638944796816),(310,942144),(312,8597025012095827361942),(313,5801308950768269715189291750260767),(315,8781487939885433176110),(318,5801279234161443785724697627803695),(319,95119232557102),(320,71333560175304735051579531),(321,102815813951534),(322,105563317084191),(323,94569476735023),(324,2398292919958622126094),(325,8338910223695779127410),(326,16845856882),(327,1013424278790725789),(328,19647221428670654268522510),(329,11142342383908612857873),(332,5071144683637488289635309183909935),(333,1044962119424827438),(336,1071955678501912622),(337,1585386372356243488),(338,139102986281074),(340,68010121102126210977357938),(341,7637789807315440975918),(342,874005314993922238866702680079),(343,7932816108708321968174),(344,124836680667673518697349151),(346,76473413563727351865589874),(347,97317987409966),(348,594279228978066643760893263987),(349,1135039611745673331),(350,716157013214765191),(351,11585690305252932673586),(352,9298244507118748786895),(353,63171650280566999824457754),(354,113809185431598),(359,7084346956007787855919),(361,11142914320168420425742),(363,8486511197880870289497),(364,8080642281019676958855),(365,1085494518286516338),(366,1974454),(367,97318121644078),(368,1080969475564634159),(369,1040432129304018990),(370,589329282504820464735093063727),(371,64685206127272410330783790),(372,864788446778097711),(373,16040878126),(375,120410953375858),(376,1126015917869916207),(377,569508639874070957905364803631),(378,16779108398),(379,8486326530504804843567),(380,968374535870193809),(381,569508639874070957905968783407),(382,596758434119136660111742107800),(385,309504657042841293923350167569),(386,4685689742280203780257419433869343),(387,69823804979453883109654575),(390,7083986621852203483168),(391,1085498914386649202),(393,5111761499046967445958431825199134),(394,100617327632498),(395,102816350888050),(396,571994192540046983378253004846),(397,819754100241612915),(398,1139534415280079048),(399,1080969473349263407),(400,8265006136766454005904),(401,626432118433662489287721345056),(402,1013410532143898771),(403,1080981022584717456),(405,8892109857533675585582),(406,8302007728897048887441),(407,113809252540462),(408,911194297366356043617564491830),(410,932332544376094766),(412,41874860400153510006591727773377880090),(422,39549218564333250593944073636814258207),(425,8523382168583600005267),(429,1013397337400287278),(432,8781587041618364645515),(433,75565944368205788120957042),(437,571994192503022838055887429655),(440,132506654826610),(442,7600882804521855770671),(447,569518312424582719834608943150),(448,1842040971433844776),(450,9298194926832661831741),(452,1098981123281535023),(454,1040455772025577518),(459,7932924208293585436718),(460,1085494518219145330),(461,76171219038348885280538739),(462,1040450275608043655),(463,1017931725836279922),(464,94569476775983),(465,16778911790),(466,8781645594464123216070),(467,9298023808194401697969),(468,1135012671898730652),(469,932345738648887327),(470,589329281656139619760046456878),(472,75566350246102360778489903),(473,138553901629564),(474,238048629882912),(478,1139534415279825069),(479,5071144682122899533368505380626446),(480,1139537714419007602),(481,8486470650642897723439),(482,569516195771272634766690508847),(489,8486326520609804279855),(490,720663361889591342),(491,8523413695980551921847),(492,571993284664878967660584419375),(495,7932924197848426307630),(500,16980492402),(501,139104395943982),(502,1085468126852767790),(505,123709756219537),(506,118210050646062),(507,9335088385292863995920),(508,4462655062553777987662172801679512),(510,842260551560159278),(511,554655171905959127009297874990),(512,132506655088754),(513,139103724757106),(514,1049459124130234482),(515,968357492835819654),(516,1130536011514323058),(517,127008760995886),(519,8301967183855884673057),(520,105563720744993),(521,58034269075629479643529248),(522,1328611373198434314),(525,1013431426623332509),(527,1013428676904345745),(528,619036216227448328139998052467),(530,1013397337668722734),(535,1071970524526592142),(537,8117553796209116758130),(538,9224214307851964858415),(543,8892366595152055836879),(547,6899775913785283199023),(548,1040449725516931207),(551,23879015370789649801011222),(553,8486470661088258187311),(555,544759813907237043329574289551),(556,8043712770121411936302),(562,932347389729103918),(563,7637789816661558247470),(565,1085462628623540270),(571,9334894775043001311279),(573,10588940040805330313248),(574,1085497266461089838),(575,13577312604387052888081),(576,1040432131183132718),(580,1139543212379873463),(582,132505379938449),(583,8892366595151787335794),(585,932333094467485742),(587,123709487816849),(589,594279229088765124254954029171),(590,1008923428546789520),(591,12987016787981905813536),(595,986401580642361391),(597,1080969475833339951),(599,118211795902578),(601,120410819158130),(603,117112149532786),(604,16846119026),(606,97318255804463),(607,120410684416114),(608,569518312498392242719450267763),(609,7140002459411986941418864359735375),(610,5071159540127033148248739541147675),(611,8523220008206661992494),(612,871582331471207838678326116464),(613,7018003428641322255550518705471498),(615,986376289995956359),(616,9224358427989453660206),(620,127006143299630),(621,1126024166220931186),(623,8080516178031087247406),(630,71938761044959084189671471),(631,58034269075629479643316253),(633,1040449725315407986),(634,102816619323506),(637,9335038892432046579759),(639,8781492448982820020270),(641,123708951240861),(643,932338592495321134),(648,6936818045461967290415),(649,71937949203550814965153838),(650,720663362090917934),(652,139102315233394),(653,968361341394935854),(655,8523238035799512604718),(656,534855083633995086548178124847),(663,8302003195060381950066),(665,14564294809),(666,1008925627905581208),(668,8781487939886305624110),(670,8301967183855883763745),(671,589321724873552762609939382318),(672,7932937721840172687406),(673,6715330999843625779233),(674,42041703699662245245306517899889082398),(677,76171182108828642374320243),(679,123708950962333),(681,1523776),(687,127008023109785),(693,8781587041621451612299),(696,37480131907821365445066780),(698,9224385467181216030859),(708,1139544860908806312),(712,1139543211977187442),(714,66195625441946408410243206),(715,1135030266232520860),(716,87420772114478),(720,8892371099300633378959),(721,1139537164663136463),(725,139104396042354),(744,34155991682703462462791694),(754,1135039612752437449),(761,139104060145778),(765,932345738851205255),(769,105563586494497),(772,16980598874),(773,9335101967018032062578),(786,8892407127548769296600),(788,932332544376094855),(790,139104395567159),(791,1085498367919464656),(796,9335115470670290075762),(801,138005152817266),(802,69823509831548701609443443),(803,134705409843314),(804,134704335839346),(806,138003944464498),(808,124808731189362),(811,1126034061355532402),(813,34153888587224431340994577),(817,16443416690),(819,1139528917520367730),(820,9298140911124588765262),(824,139105067016358),(831,1837531326975754294),(836,16980598898),(839,842271545871089778),(840,8855301948774091194429),(842,1135045109437907059),(843,97318390079534),(847,126456722808896),(848,569517707998561919610821795994),(850,569517102687011789821491413039),(852,1080969475833340048),(859,71939572733228475556675718),(860,222652312666118),(861,63775449080547921094746137),(863,119850727104539),(867,34155733468823776118824992),(868,1013430323353198706),(870,3481873),(872,1071978221242261639),(874,3187015),(880,1139513520800653469),(883,102815008776326),(884,5801338663746843266007961497813024),(887,34155069282436737415774239),(889,3481903),(893,3383611),(896,846779546565034098),(897,557139818393957665187208216715),(902,3547457),(903,79724190720046),(905,76170813119897921514856480),(914,279803768724034196522601160718),(915,3481935),(922,3514715),(929,1099002566443196530),(930,986403780672577675),(935,7895918111459421577231),(939,139103053766856),(940,175934544551968),(941,986376289995956366),(944,6775032974612055878588697816588305),(951,3416445),(954,3383631),(971,8855364976076176875535),(972,981902925864427635),(976,117660630016064),(978,554652149332885408491537424398),(999,100616522227758),(1006,123709286916303),(1009,9334975834338937225364),(1013,15436791990),(1016,15436529779),(1018,986406529451376754),(1022,7896044216647773003834),(1036,1135034663943438451),(1044,126457662562382),(1051,15436791923),(1052,138553901891708),(1064,34155069282441135797829663),(1067,1022603762376443580140264611857),(1070,14832836817),(1072,3383583),(1073,2629919),(1074,1085494518890209394),(1075,1139542662221308018),(1076,19647258389713345988214801),(1081,3383599),(1083,8486484160886587252763),(1086,1589839392301080608),(1088,11807051150018298118176),(1089,963870936175665291),(1090,1040449725315334286),(1098,1441214007527989280),(1100,14508844018487257410486286),(1101,8855365002463449587776),(1103,9298244507667900555379),(1104,10551947470165694996494),(1107,226503757791264),(1108,1017928977057505394),(1110,968374535870169230),(1112,1130536013192077488),(1113,118211527385238),(1114,8892366588004559020166),(1115,1364608281359892494),(1117,1139548161054187691),(1119,15973441650),(1123,19647258394216945615552526),(1125,842267148361449518),(1130,3514721),(1131,8855428065509931876433),(1133,16779190318),(1136,309520072249192106574746091552),(1139,102814874558598),(1140,3383643),(1147,16175194339),(1150,986406530055225478),(1151,139103322218696),(1154,3099404326940615180298),(1155,986407080079966322),(1156,4169256920475211399182),(1161,120407194820742),(1166,1139531115805499549),(1168,138552827887740),(1172,3514655),(1173,932333094467510411),(1174,932347937941610635),(1178,1013412731167121555),(1180,76473782453567331419783339),(1182,8560262133286075433112),(1183,9224358440635716550794),(1184,8302030246898272804978),(1189,139103388975218),(1190,842273747645841542),(1191,16980492507),(1192,19647258394225192422604814),(1197,131957033328807),(1198,139103791939698),(1200,24181431293125797785845777),(1201,15906611389),(1204,34156139261156903793066016),(1205,7932942225441410867314),(1209,126458938466486),(1210,8486340029205837258813),(1211,2398292919958622093326),(1212,12322933991431280402446),(1215,14508844000472858901004302),(1216,1071950180943773742),(1220,105562780868657),(1221,3481969),(1222,1135030266030686301),(1223,1080987070167130256),(1224,117661637206151),(1226,2398292928205429145614),(1227,842273746773524594),(1228,71939129979843309844152458),(1233,932332543839166602),(1240,1126002722723913882),(1242,2398346977998832664602),(1246,113810124955694),(1249,100615985488010),(1252,132505379938511),(1255,1499200),(1256,1071953479747092526),(1258,1085491220020134095),(1260,1126015367845945458),(1261,10588994084000791658528),(1263,8302003222002040750194),(1264,8486470663288824971398),(1265,23878683261842879380979743),(1267,1013428127551529110),(1271,123709890977992),(1272,1139543211641364653),(1273,123709488234656),(1275,1017933926738862194),(1281,8596691689091371499552),(1282,15101272268),(1283,100616455241779),(1285,8043753311868605218931),(1286,1017933926738837618),(1287,1085494518286557298),(1288,9335178535360402260172),(1290,1099010265910542536),(1299,132506252378321),(1302,1085494518890537074),(1305,842273747041992818),(1306,1126024166489366642),(1310,1013397337668722827),(1312,29319845722916825407553568),(1314,986407080079573106),(1315,1126024165952209010),(1319,968374537145081902),(1320,1126020317460406426),(1321,1126024166086713458),(1326,123709488251030),(1328,1441220604597633053),(1330,15348200029416728420384),(1331,986391685037965471),(1338,76171219006802245734318260),(1343,8523233532200489115763),(1345,1558330689396105298),(1347,1040449725517127830),(1354,1085494518957400233),(1356,1139548160785875125),(1357,1860030631871299598),(1358,1035946126091075698),(1359,16779190503),(1361,71939572733229025648525512),(1362,279807093454649707523289243680),(1363,9003092098339768557768),(1364,123709823836368),(1366,118761685377159),(1368,8486475169637500330190),(1369,1126024163938967666),(1370,72846267147486191104483442),(1372,134156593717464),(1374,623994626362154074815780733043),(1376,896319142465953906),(1377,138552492499059),(1378,8265118743802991411383),(1379,1013430327178756256),(1380,7822351843439678726283),(1382,87420973490319),(1384,132506990731472),(1385,87971601760395),(1387,827009236169709322316370542671),(1394,596756919013758955509357445152),(1396,75566866754955670596518002),(1398,7084373971557567135888),(1400,8302030246898474532978),(1401,1945599024791339022),(1403,981886983818403975),(1406,118209782145162),(1407,981902930294153331),(1408,972895729294139506),(1409,1071983720075436198),(1411,1878069771875614780),(1412,309514329630174497402702397472),(1414,139103389237362),(1415,981902930159935603),(1416,827030387648830269847115128846),(1417,972895731307700371),(1418,71939572733229025648509067),(1419,139104395919438),(1420,157784281153568),(1426,4169432579004432777248),(1427,123708950945937),(1430,1071984270166999079),(1433,1085466478122434705),(1434,132503232192657),(1436,990912325082046578),(1440,12322785372643577421855),(1441,972895730301067417),(1442,132503030833198),(1447,6863013045421294633075),(1448,75564763627946491797192819),(1451,132506252443808),(1453,1139534963089530994),(1454,76171182108823694370996339),(1455,124257364779122),(1456,842273745968218226),(1457,8855486620552029077654),(1458,121510733349021),(1460,3579082725450198777888),(1462,1040450275608092807),(1465,9335178535360469369037),(1466,9335137999663006326960),(1468,127008023060630),(1469,86441553765684210439553055),(1470,14564384972),(1471,127008761307337),(1472,1040450275608289415),(1473,12987070831177098764368),(1475,1135034664279015539),(1476,9224389968582155616370),(1479,1441220604597854240),(1480,15973703794),(1481,11806479192865622065184),(1485,842273746773524627),(1486,12282396844),(1487,1099002568590942322),(1488,123709488210123),(1489,846779546565165170),(1492,986406527370879090),(1494,1085495067303846033),(1496,986406526230118514),(1497,8486515702034012422344),(1498,1126030213669077197),(1500,6936818045461833425043),(1502,139102986403954),(1503,1008911880251703329),(1504,9335137989767737180274),(1505,1085462629361762350),(1506,932332544577454225),(1507,1044962122311327951),(1508,71939572746743123132670154),(1509,8302016736099458162803),(1510,1139542662556877013),(1515,6936818045460558168178),(1518,8855473107004368265330),(1519,1071971074416402571),(1520,8523364149785433104498),(1524,1017933924591100018),(1529,9298244511517264969931),(1531,1135039611477287116),(1533,8043748803868984664179),(1534,914318695957930123),(1536,569518312461471699435135221875),(1539,8080516178031825715357),(1543,1126024162059640946),(1544,986406525491798130),(1546,1139548708125892746),(1548,990912328974811250),(1550,1085487371528036553),(1551,824246703410593939),(1553,16980492475),(1554,76171182108826443418501235),(1555,8892402627797499715784),(1557,1130536013125140678),(1559,1130531064517427412),(1560,963857191877664907),(1562,9334894775043940933771),(1563,824246703410585742),(1564,932333094467453073),(1566,12765561280206010277917),(1567,1044962120431878259),(1571,309514329630138468605683433504),(1572,123158188507169),(1574,9335070434673949311090),(1577,103916399558813),(1579,123709890822301),(1580,1013428677374443677),(1582,1139531114798727325),(1585,309514329630138468605683425297),(1586,132506654998701),(1588,981904030141407378),(1596,8458383828544200429253268336779290),(1597,856720401243413320762238025787),(1599,986406526162886770),(1600,1008911880251736097),(1601,1076463127560872050),(1605,10403111055),(1606,12987070831177367224352),(1609,1139531116342476954),(1610,842273745229897842),(1613,1657454962584191024),(1614,972895730300936330),(1615,1103501769634365555),(1617,139104396042427),(1618,98416425255046),(1621,75565944363699989470396531),(1623,8486488680436113793171),(1624,1139531664084762738),(1626,968387731620257906),(1629,9298244507668236009587),(1631,11806208973588706598929),(1634,968376734960574611),(1635,1040455773166624934),(1641,9261233907786281304210),(1642,127008291545202),(1646,594283158208386356740013293710),(1651,175934745837600),(1655,986391685037899935),(1661,824246153319137418),(1666,1135039611141693582),(1667,132506655146150),(1675,1859699),(1680,927828394320977935),(1681,13577312602188029493265),(1683,8265006121920630620221),(1684,1008911880251637793),(1685,708163969013839053447290413078),(1686,8855274911783164182555),(1689,119861130215514),(1690,7600923336362504347663),(1691,986391134678106271),(1697,824256598612434990),(1699,71939609680763667063554191),(1701,130854367338542),(1703,995415378779332754),(1707,990912328102273183),(1708,12081004697),(1712,102815948431406),(1723,138554573168829),(1726,1040455773300908239),(1727,1040455773166624915),(1729,968383331963191431),(1731,76170628652458287555674268),(1738,65289927304997658451706002),(1740,123709286916241),(1749,1085491220020134100),(1751,8855446079355061403737),(1755,981904029940023442),(1759,16779108559),(1761,71939572751248372027482316),(1762,5091454329735835829346296296702086),(1770,9003047054646242328782),(1771,123159664853081),(1773,8892344068353730928655),(1775,8781632077617456857226),(1783,12987016787981637378080),(1787,4612208486566060097565),(1790,12282331304),(1792,16175194158),(1794,1499308),(1795,824246703410618515),(1797,4827783003981522143641270916038790),(1803,824246703410593945),(1804,1080987069696835665),(1807,824246153319178382),(1819,842273747646120104),(1827,75564763632450092364177562),(1828,6899906541816393212058),(1829,1085494518890487981),(1832,8781686124661678760075),(1837,10551929462364255281166),(1842,86446239720617418101612558),(1844,1884275),(1846,9335043413625672417484),(1849,1491059),(1850,85768417288283),(1851,1013430876665798801),(1858,1013430876934234265),(1859,1085495067438088337),(1865,11806425149670160719904),(1870,569510452340436130371662635030),(1871,292759816382890001),(1872,1044962122311065646),(1874,1013423729169129617),(1887,6752228994339786866833),(1888,127005875298350),(1892,13577312602188029632529),(1896,1013428677642551441),(1898,1013430876934668495),(1900,6936768500368373817357),(1905,1139545412074086607),(1907,12987485171139580911648),(1911,66497856833793073716871316),(1913,623997344747949569275357003930),(1915,102816619585650),(1921,1071953479478657070),(1922,1071953479747289134),(1923,1013430876934512797),(1924,8043465012764586795031),(1927,132506654843053),(1931,76170813119897923394715680),(1934,38219199492695229375153081855194292255),(1935,34155069282436736744677398),(1936,1040432130646196270),(1937,10551893420373096783894),(1938,86441406191725022686732313),(1939,16980549746),(1943,1589806405744066577),(1944,13577731441902855397424),(1946,23878683284360327426474001),(1947,126457663111246),(1949,1884342),(1950,126458871070816),(1954,8265136755452319170704),(1959,34155733486838174628306976),(1960,126456052187152),(1963,29319845736439718850330655),(1964,1753270),(1965,85766269542459),(1966,309514329630133965006056054801),(1967,8043708259925788049435),(1968,1135012671697158205),(1969,126458468679770),(1972,86446239720618525129564192),(1976,1855545173246074912),(1977,1022417731935420554),(1978,981871590655615111),(1979,96723363809133160428855328),(1985,19647073926784454924427278),(1986,343044507239979073989135416893476788502544),(1988,1753143),(1990,131945757810735),(1995,138553095626845),(1996,8855364983772758269967),(1999,16040714286),(2001,10551803340134145040398),(2006,708177872841491411418101317646),(2008,824246153520488583),(2010,126458199785502),(2014,126456052252696),(2017,5801279234161443803774831741747232),(2019,9298239962829606887517),(2024,465519862336850895076083253388),(2025,123705796829329),(2027,72846267147485640811733192),(2028,8818584116958682472598),(2029,8117414155483744403483),(2033,708167595791243854139286085654),(2037,131956831314032),(2038,1080995317645164591),(2049,1753191),(2052,117658348314654),(2053,1884374),(2058,131956832125040),(2059,126458199769116),(2060,824246703410520199),(2062,6752228994339786801286),(2063,8523364149783822516363),(2065,932332544376094859),(2068,716158662213771398),(2069,1753203),(2071,932345738918355079),(2075,16040910894),(2084,1878120897555611674),(2095,235299850911776),(2097,968376736504135827),(2101,824246153520562329),(2113,1013397337870090382),(2114,1013430327245922507),(2117,15973703867),(2127,4462655056206179551408873255616652),(2131,619036518643411236267651883142),(2133,1049465170840576134),(2137,83566574952471),(2154,1013430876934512799),(2159,954879131560116373),(2161,41875550106098430973608688668591390752)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2573931 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x331c17188830555 0x231a037cec11a2e 0xdf44c487a9021e 0x20141a5885510b2) (w 0x1bc03a82c50fae 0x18468b8cc71066 0x1a40f68ec1139e 0x31411140618092)) (q (w 0x9dc13f849317be 0x3b0479085391e06 0x3e7c03089bd03da 0xf1c01240618092) (w 0x220c13b40cd828e 0x7c418c80fd85c6 0x1240f68f9f1d82 0x2e3c42c41ad80c2))) (q (q (w 0x41c0dc88610e0a 0xc4c19783150902 0x20140d68075058a 0x1841f481f1139e) (w 0x6b602481ed1f3e 0x89c08083a7035d 0x3144c786a919ba 0xeb42498bdf008e)) (q (w 0x14e44c08f0304ee 0x6b44de834b098e 0x1840f68ec107d2 0x1267cf80690092) (w 0x3e7c0548e5107a9 0x122030c02f03a2 0x17c640404980a6 0x1fcc01781d11a52)))) (q (q (q (w 0x124a02fc069002e 0x2c4c5ae40c58a72 0x84a080c51d161e 0xe8c5028c15077a) (w 0xf1c5d083e6835b 0x8dc22f845d035a 0x119402483450b46 0x12ec52e41ad9f3e)) (q (w 0xcfc07741b18252 0x2b0c50a84e30676 0x15342a485af1daa 0x6c435b90850aa2) (w 0x1a5400582ab0012 0xd242328f9f035a 0xc720d6c0490746 0x20dc28e8b0f0b46))) (q (q (w 0x1241d1868b03cb 0x6c60d888368447 0x6b41118695065e 0x6b60f680490746) (w 0x1f741e68bdf0e05 0x2f740fc80091daa 0x6b4232851d196a 0x88e7cf804903da)) (q (w 0x8ae7cf8e0b08b1 0x12e41f482231e2d 0x88e0d68f9f0d66 0x88a132ccb50011) (w 0xfa435984b9042a 0x8567cf81ed035a 0x4bc00489df06c1 0x2602111cf9f196a))))) (q (q (q (q (w 0x394402a8335067e 0x5ec11186b706fe 0x11940d68215137a 0x6b60248f9f03da) (w 0x1a40d680610a79 0x228478441ad8092 0x87c2da42158372 0x11541a5868518b2)) (q (w 0x1bc1c68ea1058a 0x4c0f680691a2e 0x3f2037c1ad0092 0xb541a640fd9d82) (w 0x273c42d88430f26 0xb541b588c68447 0x21040048789062a 0x273c111830506fa))) (q (q (w 0x1d416280a10fae 0x7c40cc880501fa 0x3e7c024818d00de 0x1be0f68465035a) (w 0x9fc12e8d4b05fd 0x260413b8f03075a 0x7b4760806f137a 0x6b40248f9f00d2)) (q (w 0x1bc116804880df 0x1244de80c48093 0x1bc0e887f31d82 0x1267cf8017035a) (w 0x85c5be8b130799 0x1545e18dfc80df 0x11947cf86b70456 0x37f2062c04907d6)))) (q (q (q (w 0x145c0d6c479032a 0x31602480c500b6 0x218439e85a9108d 0x88c10a87d68447) (w 0x370c299883308c6 0x14241f58f9f00b6 0x3c0628075100a 0xd24222804900d2)) (q (w 0x11e4317405b83da 0x3c7cf805b0bfe 0x16e222804900d2 0x120c6e185ff0c5d) (w 0x1a400783eb00b6 0x16e0248f9f088a 0x20543e0856f16d1 0x1cc7b0884710b2))) (q (q (w 0x118c243834b044a 0xf9c2a4855108be 0x1a45fb806f0d6e 0x2c7cf80091a0a) (w 0x12446d805b0d2a 0x6f2111c1ed08ca 0x1a547cf822308f2 0x6f602488db00b6)) (q (w 0xf240b88b6500e5 0x1a54005846680e7 0x7b402488db00b6 0x88e7d1879482e3) (w 0x20543e081570521 0x1cc40287d700d2 0x1a45fb834b044a 0xf2c0d640738016)))))) (q (q (q (q (q (w 0x1d4162817100e6 0x16c34a8349037a 0xb040f6804911b6 0x12446d805b0d2a) (w 0x1a540628b1680b7 0x1b446d834902f6 0x124222805b137a 0x2d14109405b83da)) (q (w 0x1ce02483ed046e 0x482062c2650455 0x27240464121896e 0x2361a283150242) (w 0xd1403980c5065e 0x16c03688db0972 0x341a02dc1ed0092 0x115463240c59a2e))) (q (q (w 0xd1470281630542 0x7b402d8ec10bc6 0x312202dc0491f3e 0x16c03480610a7a) (w 0x18476080c480c3 0x18600b87f30092 0x14f402f808d0011 0x1b41a280730152)) (q (w 0x16c0e887f300c2 0x12600b80690092 0x4ac15e8fb115ed 0xbdc07482f280b7) (w 0xbda02fc12f115a 0x3a92030c125062a 0x4940e3800917fa 0x1ce0e881cd186e)))) (q (q (q (w 0x26404f901d003d 0x7e0e8884700e6 0x32d480f89a31109 0x24ac0044073825e) (w 0x46c61c408d9c0e 0x2340e881ef03ee 0x154a046c1d1205e 0x204a00fd02f003e)) (q (w 0x69a054c0690ce6 0x2c036883711fa 0x1b410740c583da 0x1a2426d8bcc8243) (w 0x16e409081ec82af 0xc320b1ce690243 0x1a4423878f08ea 0x14240a081391592))) (q (q (w 0x5418a8009056a 0x2c344a58157189a 0x39a40b185b900da 0x1242a982cd03da) (w 0x11bc47484ca82e3 0x59438288e108e6 0x2e4c1be8c470076 0x21640048f97107e)) (q (w 0x3c5c65a817b908e 0x12422282cd02e2 0x58c2a9880500da 0x2b220b1c1ed1cd2) (w 0x5415a81410272 0x4e60368b0d02ae 0x58e3eb816310a9 0x2ac2ae806b035d))))) (q (q (q (q (w 0x1c07085a506f2 0x399409f83b7028e 0x41c1038645150e 0x1c140db81b902aa) (w 0x1bd4439892911aa 0x142411c807505a6 0x20cc0a18cc7004a 0x1b468b867516fe)) (q (w 0x7b40b185530092 0x171c562895c804b 0x18546ef83cd085e 0x276409b406b9296) (w 0x31a46a7805c8157 0xc5425f851881c3 0x4de036800b0012 0x33427685090585))) (q (q (w 0x4fe30a83db0286 0x20cc07080ab1ead 0x20fc0048165027e 0x1a24024806d108e) (w 0x9409b81630692 0x852055c80503da 0xd2c03a889510c6 0x20cc28c84b700d6)) (q (w 0x2ac0038be1062a 0x58c0f68049026e 0x1ae40280250aa6 0x15742b78b390f81) (w 0x2e4c383876f0d3a 0x1974423885906fa 0x2418a84bf0cae 0xb34036800b0972)))) (q (q (q (w 0x11140bd40ab8092 0x2ac02482cd00da 0x154c012880500d6 0x714423413f83da) (w 0x4fc5f08833028f 0x7b4402806b0156 0x2154012855302c6 0x2c9c3e040258fae)) (q (w 0x1ae01280491ed2 0x2ae01280c503c9 0x2ac062c18d2055 0x6c400440ab804a) (w 0x940f6806d0016 0x19cc5c98852827f 0x3f8a0b1c8610e0a 0x13542428a5d020e))) (q (q (w 0x30945ae8a151552 0x20dc024851d1796 0x4fc05482cd02c6 0x2ac01280490102) (w 0x20601280c510aa 0x2ba400a89e7154d 0x1a2443385b9161a 0x2a609b84031e4e)) (q (w 0x2162055c0810241 0x3d847498707160e 0x28542ae841b0cba 0x14745ee81f91daa) (w 0x2a478b804900d2 0x2ac0f680250102 0x3b52055c8550aa6 0x2ce432b81870cc6))))))) (q (q (q (q (q (q (w 0x12e40f68315097e 0x1b400589ef0012 0x1aa009c01303da 0x20cc034883f09de) (w 0x2040558013031a 0x2e4c3828861004a 0x2040f680a910b2 0x154c1668805004a)) (q (w 0x4e3eb88550092 0x9609b81571899 0x4c035c0691891 0x7b403483ab081e) (w 0x2c2009c7d70026 0x3b8c3574081881e 0x8dc3008c651e1e 0x39a40b9902a8153))) (q (q (w 0x27241d240ab8026 0x2c3426d81411782 0x1a2409b8c1d0b72 0x1b42228069001e) (w 0x3e009861103da 0x2c62dc81510355 0x70c257833d0a01 0x452090cbf716fa)) (q (w 0x11e430880090ad6 0x21642a986bf06fa 0x20143898cb50242 0x1b4034800f0162) (w 0x2ac009804903da 0x27245da8ad0801f 0x12fc32b866317ee 0x2425c815f062a)))) (q (q (q (w 0x1172058c06d0016 0x51c402411597e6 0x5cc41980b10806 0x4c0f680ab001e) (w 0x34c15d40ab8fae 0x120c222843f1fae 0x3c7258e048163 0x1f5c00980ab03da)) (q (w 0x154a009c06b001f 0x1a400780130102 0x14940b48226801f 0xad48118ad30272) (w 0x941d8812f0012 0x3c02480690d12 0x1c147bb401380da 0x4ec180835f0df6))) (q (q (w 0x22b417b815502d2 0x3c04f8553025e 0x16e400988050012 0x1240f6806d1cd2) (w 0x1b4030900b00d2 0x3c0248e6903da 0x20cc09786448027 0xfa4359868b0cea)) (q (w 0x3c0f680130c2a 0x142c482853a804b 0x2c24239846f09d2 0x23a441f8f97188e) (w 0x201442c8b930e0a 0xec0248445059a 0x211c42a88330016 0x2404f80cd0aa6))))) (q (q (q (q (w 0x1b4009800f004a 0x35fc815402583da 0x4c30a83e91a2e 0x19d466a403b804a) (w 0x35fa035c3531066 0x3232039c0731a2e 0x235441f88591bae 0x1ac1a588950e16)) (q (w 0xec42a80490aa6 0x4c0f6802500e6 0xba2009c847001e 0x3a45ba82270fc6) (w 0x79c04c83d301be 0x17c17982f7078a 0x1a4097834b0a2e 0x111458b806d0092))) (q (q (w 0x20dc007861107d2 0x4c30881ed07d2 0xd1461380a8804b 0x307401285e30692) (w 0x18442228b17129e 0x89a012c1ed0026 0x307c03784570b02 0x244c00483c50132)) (q (w 0x1a4097834b00be 0x2c007806d0092 0x7b43598695106e 0xee01280130c22) (w 0x2642d08c65059d 0x2465d8e1f03aa 0xd246158b7f1226 0x345c34a800b0076)))) (q (q (q (w 0x1acc036804900d2 0x3c009861103da 0x11e41b0403b804a 0x4bc65a80090242) (w 0x1e3202fc06d0c22 0x2c54231848718c6 0x3d8c41c88030012 0x1b4034869f0cf2)) (q (w 0x184435984091722 0xec02f88330092 0x3c00981ed004a 0x1b4007804900c2) (w 0x1692030c03b03da 0x41ac3c087fd1e5e 0x2b947b0813b178a 0x20243ff80090ac6))) (q (q (w 0x94036804900d2 0x18440f6803b1722 0x4c0308173001e 0x3cbc3c9406b8aa6) (w 0x452040c48703c6 0x21f404040a98c22 0x2404f80a903c6 0x1b4024855300d6)) (q (w 0x184401d8b91004a 0x20cc2f181ed001e 0x1ae009806102e6 0x1c340b38f6119cd) (w 0x283c26e874701de 0x31944e481e3096e 0x49418a8349046e 0x1840b9883300d6)))))) (q (q (q (q (q (w 0x9401d8b91068a 0x3c009861100d2 0x1402009c84703da 0x20dc28e812f078a) (w 0x3c02481ed00da 0x192455340258026 0x4bc0fc8a5d05ee 0x7b4805806d0a3a)) (q (w 0x4c0078049004a 0x2fcc34289d48077 0x102402f8aa31b8a 0x1b435983e91722) (w 0x1844241802503da 0x96009800f0076 0x216201dc013018a 0x9430a803b07d2))) (q (q (w 0x1a7425280d68093 0x20fc15f814d187a 0x1dbc3e0804900bf 0x1c1438386fb11d2) (w 0x6344198017076e 0x3d844028b910aa6 0xec00783e90a9e 0x1a400980250c2a)) (q (w 0x167c0e8801e8027 0x4c00b87f3011a 0x1132007c069001e 0x642009c2b3049a) (w 0x32941cb401f8bd2 0x40dc2a081d90a02 0x1f440a40259d82 0xee0f6800f00d2)))) (q (q (q (w 0x4ac5a740498fae 0xaba030c0050f9e 0x1ae0978caf1226 0x3a840ec86850a01) (w 0x4bc73490371d82 0x20668b81ed0092 0x40aa046c00f1049 0x1ac60040818102)) (q (w 0x15040978b4f1d82 0x25d4156406b801e 0x14240b682b31bde 0x14140fa815510e6) (w 0x8c45688a70472 0xbec4148803169e 0x4bc007845305e6 0x324a055c2cd0ce6))) (q (q (w 0x3163458757214e 0x133421686990ae1 0x169c310803d0326 0x1e3c11389510b52) (w 0x2d3c56682391c32 0xd2c0e4853700d2 0x1d41da875d0e8e 0x29fc0978913115a)) (q (w 0x154c16680490156 0xf604081ed001e 0x3d843588b2d12a1 0xf400383750532) (w 0x31468b8f310bbe 0x22b403a83b50eba 0x29fc16680691226 0x3c2a980ab16f2))))) (q (q (q (q (w 0x7b4024812f0102 0x23473a849e807b 0x1d446a88ad02d2 0x182444a89090e16) (w 0x7d411c85d30d66 0x29fc0978b4f0012 0x140428486c6818b 0x2b5a069c12f01d6)) (q (w 0xed439587471dce 0x314046846901a6 0x2bca062c2cd025e 0x31ec3fd40d3876a) (w 0x2354280849f0946 0x1c14385850911d2 0x26347b08e931482 0x35e166800f00d2))) (q (q (w 0x1d439280d30cd1 0x8e40b483cf115a 0x240fa8e191f0a 0x35c1ba82f9169e) (w 0x2ac53f803d018a 0x1a40978553059a 0x1240f6800f0102 0xed201ec8552056)) (q (w 0x34a040cacd063e 0x2ae4138e190f2e 0x42a01ec03d108d 0x39452740c5868a) (w 0x12e417789e11712 0x128c54183de81a7 0x37e09789e10012 0x235406f849f103d)))) (q (q (q (w 0x4ec4c6905f0e6a 0x1a400483df048a 0x26d206fc12f001e 0x21640aa830106fa) (w 0x201406f851b149e 0x75c0698059018a 0x7b40978553001e 0xb8a06fc049007a)) (q (w 0x4bc06f84c703d6 0x37e024803d03da 0xb8c240864d1a8d 0x402a072cec1206e) (w 0x9fc70240df81be 0x131c28985991e42 0x37c81b80e99d82 0x37e01e804903da))) (q (q (w 0x12e417785b91711 0x3fb41f440ef825e 0x207c623882a822b 0x20f2090c00f0ff6) (w 0xed407a8747049e 0x38647c2812100fe 0x3bc08a80d705f2 0x7b40978553059a)) (q (w 0x37c01e804900d2 0x19e441140ef801e 0x13ac01f4115801e 0x23546f78b830a1a) (w 0x1dd4552870b0bee 0x311c453837d1726 0xc8c33c88391006 0x154c166811508d2)))))))) (q (q (q (q (q (q (q (w 0x37c01e80ef1066 0x2ec42248912807f 0x20fa077c12f05de 0x1d1c42c8261188e) (w 0xc8c06b82f9076a 0x4bc077808d08d2 0x1242a982cd03da 0xfe01e803f01be)) (q (w 0x6d2024c08b039d 0xfc41981ed0a1e 0x1d1c3868880807f 0xc8c166803f1bde) (w 0x37c2a9808d100a 0x12201ec855007a 0xf4423403f82fe 0x12628a8008807b))) (q (q (w 0xbac069833d1419 0x172069c4b90d66 0x34c80140d78a62 0x21340078e6903da) (w 0x2f7402c823e81bf 0x1f5c42b8704822b 0x20943c782d51726 0x235c42c8553100a)) (q (w 0x147402c81150216 0x39a401e8345001e 0x215480181ed01be 0x4ac841410b909a) (w 0xc9428a81eb0012 0x146c00441218402 0x4840c7900b026f 0xf40f6810b01be)))) (q (q (q (w 0x141445983e48243 0x147402c812f1552 0x3c001900b0273 0x39a406f81ed0216) (w 0x32480540df807a 0x7b400780df0242 0x3d8458340df9cd2 0x6dc0ba855d0db6)) (q (w 0x206c57e865d1552 0x4c46ea8ab1098a 0xbbc6578087148a 0x204c33c88330a3a) (w 0x1fe43e5880b1a6a 0x42e25c800f00d2 0x200c3c0846d01e5 0x3c40387c90ff6))) (q (q (w 0x19e478e40f381be 0x2ef41a5883306f2 0x15e40078069010e 0x2ac4554412184aa) (w 0x2a6a098c51d05de 0x2e4c74e870509e2 0x214a09dc67906fa 0x11b409d8fb50242)) (q (w 0x405433c88230f1a 0x348407981311066 0x1a42bc8255063e 0x37c0f68e690216) (w 0x34aa090c03d001e 0x3d840838e9310c6 0x1a428e8087148a 0x11ec374413b801e))))) (q (q (q (q (w 0x20cc80b867906f6 0x4d436d413f8276 0x1f0c80a8d2d1f46 0x3c0348f990d22) (w 0x20140908e6901be 0x4fc1f986a4826b 0x42c03481350276 0xf406f81ed1cd2)) (q (w 0x4863eb88050242 0x1a43fc82730f95 0xa4c3c14135801e 0x1b7c41986f3022a) (w 0x204c09a86730cf2 0xf403488171016 0x4d609080df001e 0x21dc16680890511))) (q (q (w 0x3c3398feb1052 0x454419413b81be 0x3c40180f30cf2 0x3ce09a8121007a) (w 0x208c0878089118d 0x19e416683f706f6 0x20cc80a8713202e 0x3c05a811504aa)) (q (w 0x3cc06f803d0b3e 0x2d609081350276 0x43e0078f5f0671 0x21dc3c6830310a5) (w 0x235c02e810f01ea 0x3cc01e851d00b2 0xc7c09081350276 0x37c05a8d2100d2)))) (q (q (q (w 0xde4434410f801e 0x1a242c6878d0d56 0x1c4c33c81651e4e 0x30209fc8331ec6) (w 0x209c427885b06fa 0x16446b810f00ba 0x3cc007803d0a3a 0xc7c09081350276)) (q (w 0x30603480df016a 0x2d4060813f0d49 0xf4034813b01e6 0x2d609a812101be) (w 0x45446b8d2101e9 0x3ed433982cd00b2 0x2d43ea87cd0fb2 0x3c01e8121026a))) (q (q (w 0x406400440b581be 0x156402780ae8183 0x15e40b6875b099e 0x8c5a740df8402) (w 0x4bc22981f51802 0x80457b4023801e 0x16409c8d830b62 0x14740978a450a0a)) (q (w 0x3c33986791066 0x8e011883681e7 0x2d4079c0f31099 0xa8205ac03d03da) (w 0xd1411880250e1e 0x3d841f486711a2e 0x40dc007806904aa 0x2d401e82f51d82)))))) (q (q (q (q (q (w 0x3d6503835e804b 0x1c144a886fb0472 0xdec65f815b00fe 0x2343e0878f107e) (w 0x19442ec410f859a 0x6c22486850686 0x420c1ec8aad003a 0x4bc08783750402)) (q (w 0x2d401e800f01de 0x27bc2458aa88037 0x1dea077cb79033e 0xb1c4bb819d0ba2) (w 0x41c09480630a7e 0x7642ef83cf14ba 0x1d468b8ea1071a 0x19d441983450542))) (q (q (w 0x40dc01e800f00d2 0x2d40f689cf1d82 0x12bc33184e480c7 0xd1455480ff1b32) (w 0x147402c8b010696 0x1eba07fc255001e 0x6e47d687d109de 0x39407e810700ea)) (q (w 0x1c1443080ff1066 0x1a412a8025076e 0xbd44e79037001e 0x2d4031819903e2) (w 0x1e22012c03d03da 0x1f5c4e78761060a 0xedc38288610eea 0x2164402837d104a)))) (q (q (q (w 0x3c28e805911ae 0x18c0cc81f1139e 0x9401e81ed016a 0x6444180ac81ff) (w 0x9407f80e501fa 0x40dc0f682f500c6 0x1f5a00cc0b5001e 0x3a4c38288611a56)) (q (w 0x122c2568e6d1ec2 0x27bc0838aa91b32 0x2d4007806901de 0x6401e82550a3a) (w 0x1f5c5bd883e804b 0x18e749870510c2 0x9404688051eb6 0x9542a98d17003e))) (q (q (w 0x19d44198019016a 0xf444b0401f807a 0x17843a486d502ba 0x9c691802b0052) (w 0x215c36587550172 0x1f2c405878308da 0x20cc00780690ff2 0x27cc24d85b0804b)) (q (w 0x215c41240298a3a 0x235c7b887d70f1e 0x94014821f0476 0x1ea400f831f1a42) (w 0x19d4419851d0696 0x2d42de800f00d2 0x7e01e801903da 0x3dc43eb82b11049))))) (q (q (q (q (w 0x139c33f8553059a 0x2d42de800f002e 0x88a012c01f0032 0x9f43eb8f250112) (w 0x3a4c38288611f86 0xf047b0802b8aa6 0x94419800f00d2 0xf405a8019003e)) (q (w 0xde45de8f60815b 0x27bc01580b980d2 0x9541f980ad0a5a 0x640128833001e) (w 0x2092015c01f007a 0x21843ba87d71622 0x348401288331ee2 0x640158553001e))) (q (q (w 0x16bc2bc8aec81cb 0x1a407284630b6a 0x396015803d03da 0x1ddc1da872b12f1) (w 0x2162077ce5b1e4a 0xedc5c98379177a 0x201407788610e0a 0x3be0078d21011a)) (q (w 0x14b429889ef0fae 0xac18f855301ca 0x7c012883300d2 0x2e2015c03d0032) (w 0x2e60348f6111fe 0x1c14430806304f9 0x14b404680b91d26 0x3c12a834b015a)))) (q (q (q (w 0xac2a980251066 0x6400f803d03da 0x20144ed821480c7 0x2b60078d21059a) (w 0xf0442c834b0fae 0xac2a980251066 0x2d400f803d03da 0x2162072c01900c6)) (q (w 0x1f5c07780ad11fe 0x18c072852d0a62 0x20cc0158553059a 0xf400c801f004a) (w 0x1ac3f9401990aa 0xf428e80170226 0x7e00c86751066 0x21643d881030fc9))) (q (q (w 0xd6c12a80f9025e 0x9633a8833002e 0x262c20583311279 0xb5465f87091a2e) (w 0x1f9c3f2877f0f62 0xae007801700d2 0x4bc76080ed14b9 0xa410282010056)) (q (w 0x2d4007801f004a 0x19d4419851d0032 0x107c563401f807a 0xcc400940258412) (w 0x1c2443987751316 0x11b403f8cbf0e0a 0x1f943f4877f0f62 0x3c00b80690fce))))))) (q (q (q (q (q (q (w 0x15d44ad8c2e8057 0x14140cf8b4f095a 0xac097800914ba 0x9418f80290402) (w 0x2db400780690226 0xf433a88330a3a 0x18e00f80b50032 0x177c3f382cd21c5)) (q (w 0xcb42318b87025e 0x82407c89f30b62 0x147400c801700d2 0x7c01e86751066) (w 0x3ac0578cfa815b 0x4bc52e82b9000e 0xc7c01482010056 0x2db400f8063015a))) (q (q (w 0x1a433a88330a3a 0x6401e80b5001e 0x14479087f2803f 0x25c25c80e3031e) (w 0x5c17a835b084a 0x14b44f78e768057 0x1a1a012c0250a4e 0x198c23182cd1406)) (q (w 0x1a476885b5102a 0x6412a802b0412 0x14605a803d003e 0x18e3e0805f10b1) (w 0x1c1c37d88e90ede 0x201440a8e930e0a 0x20cc73b80b911fe 0x14428e85270a5a)))) (q (q (q (w 0x1a412a802b004a 0x6401e80b5002e 0x54c01e4025803e 0x3b62015c0b5003e) (w 0x3cd423f80b704ea 0x209411b846d00fe 0x1c244c586cd0f1e 0xd241a285531d26)) (q (w 0xf047b083a90056 0xb8418f86c9001e 0x6401e84b905ea 0x9403480b5003e) (w 0x97c20a82408057 0x9c4a8844b04f2 0x11b403f8f351d92 0x20143c788250f52))) (q (q (w 0x1c243ba898b0d9a 0x109c2a98e930e0a 0x14b42988a050172 0x12e417a831f0056) (w 0x5c03485370d92 0xf405a85bd001e 0x9e012801f0032 0xae81b80e903d9)) (q (w 0x201442c837d0d39 0x197444a87070ede 0x157462b85e90d0e 0xf042a982010b62) (w 0x2d400c801f0056 0x17c4194051807a 0x201442c801b0f82 0x1c1c37d88e90ede))))) (q (q (q (q (w 0x1447b08e930e0a 0x1a400b83c10aa6 0x7c013802b03da 0x6401e8025016a) (w 0x9647f80c48037 0x4ac12980f51009 0xde438280090df6 0x5a41a280dd112a)) (q (w 0xa3c21d83f902aa 0x3c1ba820118ae 0x18c402405183da 0x1c1c37d88e90ede) (w 0x1447b08e930e0a 0x28144198553004a 0x1474293852d0a62 0x9c01581ed0036))) (q (q (w 0xf400b8069003e 0x6642a8019016a 0x74a00dc0691892 0x1a400d8fd30696) (w 0x5c00c87f303a2 0x1a41a581da8037 0x6c00b80190fe6 0xd2c12381f68037)) (q (w 0x7c1a5818a803f 0x7e00b87f300d2 0x1a47e9834b0c05 0x7c00b87f303a2) (w 0x154a00dc0190036 0x643f9834b038e 0x2ad200cc01b002e 0x12e478b401b80b2)))) (q (q (q (w 0x16342f68b86804b 0x3c5548bb31282 0x6a013c51d0032 0x14740f68e6901a6) (w 0xae01d8019001e 0x20dc46d83e90049 0x9600c8e010056 0x41c0858b191a55)) (q (w 0x1647b08a450fe6 0x33c2478ab5004e 0x5c034851d1cd2 0xec00780250032) (w 0x1fca012c7d72016 0x642f180170536 0xae04d80fa804f 0x1a4000807d0fdd))) (q (q (w 0x942a9800f002e 0x1947ed89608003 0x87c0048a75079e 0xd1411b84fd0f06) (w 0x118c24a8b1309c6 0x36ac55c8349113e 0x14745c08b571552 0x7b4244834b0106)) (q (w 0x3c40580190002 0x1a43d0802500d2 0x6e40338784802f 0x13f408383cf1d3e) (w 0x118c24a8ddb14ba 0x20c28e8aa9113e 0x7b42448027001e 0x5c00c80250002)))))) (q (q (q (q (q (w 0x3c0f684890736 0x400c80250c1e 0x219470281ec802f 0x640128001002e) (w 0x66c62440018fae 0x6403481d10822 0x381c02440018002 0x74475f818a802f)) (q (w 0x7b40308016804b 0x1a1445840178002 0x22d445984990a0a 0x8dc67d82b7032a) (w 0xd140b384b101da 0x4bc035824513c2 0xd2446d8027001e 0x6406d81ed00c2))) (q (q (w 0x20dc000801703fa 0x3d1484f4017804e 0x8dc6328f0f093a 0x9240e783450086) (w 0xbcc5a7816916f2 0x64018812f0012 0xd2c815800f06ea 0x40f6801901b6)) (q (w 0x5b4011403b802e 0x29fc09582fb039e 0x5c0f683750076 0x7b200bc001001e) (w 0x3ac1ff40238696 0x1a4097806b13c2 0x167c41b8061001e 0x8c000801703da)))) (q (q (q (w 0x289c0ca4023908e 0x14741a28b13046e 0x7b41a4801900d6 0x9c01188370002) (w 0x73400380ae8047 0x3c034822707b2 0x147444f4027825e 0x2cca01dc48914ba)) (q (w 0x3c08480d90692 0x19d4419812f068a 0x473481ed0032 0xf401d8026807b) (w 0x19d4419812f0696 0x6400081ed14fe 0x5e7348023002e 0x14e2011c12f1761))) (q (q (w 0x2409b80a30f9e 0x28b424787ea804f 0xbbc5c4403b944e 0x23dc80584b9025e) (w 0x7b425c8b91153e 0xf60008019002e 0x38040f680270001 0x131c06440278032)) (q (w 0x3c0978245004e 0x12600081ed002e 0x131c760832b1c09 0x17e02d902880a3) (w 0x7b2030c0e11619 0x313202fc00100be 0xfa412b88f7146a 0x1a406786891e4e))))) (q (q (q (q (w 0x6400b8345001e 0x5c028406383da 0x14600c800103da 0x211405f82d70175) (w 0x1444018f631072 0x1241f488330cf2 0xf42a9801f1c02 0x12600c80170002)) (q (w 0x33c1f488f700c1 0x19600b8019001e 0x19e41f8f5d0f1d 0x20142a98859011a) (w 0xf4007837500ca 0x1240f680010062 0x1ae8058031908e 0x381429a849918c9))) (q (q (w 0x190c55c85e50696 0x2a7c02f803104c6 0x1241ba806500d6 0x7b4000800f00d2) (w 0xc601e8019002e 0x12623583ed046d 0x5c00081d7004d 0xd14024900b03da)) (q (w 0x14400c800103da 0x2cd420380ca804f 0x123400488ad008a 0x2164033805b159a) (w 0x75c1a58805104a 0xd142a9812f153a 0x18c0078027108e 0x7b40008031007a)))) (q (q (q (w 0x3e8058019002e 0x18c00781ff10b1 0x7c2a9803d0062 0x3e00c800100d2) (w 0x400780f303d9 0x44328b9c8003 0x5c0f6800f068a 0x3e1ae80018032)) (q (w 0x200bcc230001 0xe3c00040198616 0x9e3478000803f 0x2018c3690001) (w 0x60c000403d830a 0x1260bb8000808b 0x2028c1810001 0xd9c000405b82fa))) (q (q (w 0x18e0b5800080bf 0x2032c1790001 0xdbc000406782de 0x1ae1b9800080d3) (w 0x203ec68d0001 0xddc0004083872a 0x25e1b68000811b 0x204dc00f04f5)) (q (w 0xa3400040a38d26 0x2d677b8000815b 0x205bcd610001 0xe2c00040b98506) (w 0x2fe1c380008177 0x2062c3170001 0xd9400040c98622 0x36e1c9800081a7))))))))) (q (q (q (q (q (q (q (q (w 0x206ec3910001 0x22a400040e38dce 0x3a649a800081cb 0x2075c8bf0001) (w 0xbc400040ed932e 0x3ce1b8800081df 0x207acb5b0001 0x2d7c00040f98e8a)) (q (w 0x3f6677800081f7 0x207fccd30001 0x2e6c000410398ba 0x42e66280008213) (w 0x2087ce370001 0x391c00041139c92 0x4d63a180008243 0x209bcba30001))) (q (q (w 0x239c00041398712 0x4fe62980008277 0x20a0c3c30001 0x844000414787fa) (w 0x55e779800082a3 0x20adc4350001 0x328c000415d888e 0x58e831800082bf)) (q (w 0x20b2ca330001 0x422c00041679772 0x5ae603800082d3 0x20b6cd570001) (w 0x30d4000416f88ee 0x5d6380800082e3 0x20bbc4a70001 0x3c2094179861e)))) (q (q (q (w 0x47e08f8000801f 0x20bdc4d10001 0x137c000417d89b2 0x606121800082ff) (w 0x20c1c9b10001 0x2d8400041858c16 0x6361408000830f 0x20c7cbd70001)) (q (w 0x299c000419196a2 0x65664180008327 0x20cccc950001 0x2b04000419b89f6) (w 0x67e27f8000833b 0x2038c0710001 0x162400041a78a22 0x6b61cf80008357))) (q (q (w 0x20d7c2710001 0xa2c00041b193e2 0xe601c8000836b 0x20dcc96b0001) (w 0x1b8400041bd8a3e 0x71669b80008387 0x20e3c5950001 0x232c00041cd8a42)) (q (w 0x39e073800083ab 0x20ebc3f50001 0x70400041d9925a 0x78e4a680008383) (w 0x207bc0f70001 0xb6400041e584b6 0x7ae48e800083cf 0x24e2000c4f50001))))) (q (q (q (q (w 0x28c04181eb0b06 0x7ae05183a28107 0x28c506805f06c5 0x16e405c81eb0fd6) (w 0x2cc013405f8fe2 0x16e43f5800b141a 0x21c3f540b38fe2 0x3562043c0b30fe2)) (q (w 0xc099820d01ba 0x1ac1b18bb114a2 0x48a05cc2ef0146 0x20943eb810d08d2) (w 0x9c63f87a9108e 0x41405c8155007a 0x1fcc0478a0d13ee 0x17c3f885b910aa))) (q (q (w 0x14c3f580870166 0x2644053809480bf 0x2dc6fe40879f3e 0x25602f808f8692) (w 0xa743e781990139 0x5ec1d780a78012 0x3d45f481371566 0x2540b58e69016a)) (q (w 0xd1c2dc80a30692 0x7c11b405f80be 0x17c05188da812b 0x2ce0c1816280bf) (w 0x274205cc0ad11b5 0x68c162847d04b2 0x412453241239f3e 0x5940f28155131a)))) (q (q (q (w 0x252c07284a3011e 0x47c05a805f0b72 0x3cec73480b910aa 0x4ec07b405f908e) (w 0x17c5df8c811a86 0xd1c1a48e69016a 0x940fb405f9e76 0x20e0418102804b)) (q (w 0x3de02f81d70fd5 0x78a081c1d72055 0x23c0e2833d028e 0x20dc0da413382fe) (w 0x4ce09981d70b72 0x155a02fc05f01ee 0x3de05185730966 0x2ac209dc2b90a01))) (q (q (w 0x2a9a0a3caff0982 0x2bfc558814709aa 0xfec50541478a3a 0x2ecc55483c9170e) (w 0x108a0a3c51d028e 0x27546e28aa30da2 0x76a0bfc4830576 0x20da0c1c1d304aa)) (q (w 0x23405b81d50166 0x28c043800b03c6 0x21e79d8445023e 0x13f419f84550541) (w 0x327c554866f14ba 0x2c3c5538c2516ba 0x111408f851d0202 0x47a059cf9f002e)))))) (q (q (q (q (q (w 0x17c0598445106e 0x3cea043cf3b010e 0x316457640b7811e 0xd1c28e8b0f13e6) (w 0x2c446d81230906 0x3cec222811f00be 0x2f243428bf28203 0x5c46d848302fe)) (q (w 0x47c02f80b11f3e 0xb9a058cf3b088a 0x40405880a11a0a 0x3e7c0438483002e) (w 0x43a043cf3b00be 0x78a050c2df0d2e 0x2840cf8f050f9e 0x6945b188188143))) (q (q (w 0x272058c0a30a3a 0x32ac210804f0676 0x43c038829d0162 0x1ac04680c9067a) (w 0x2760b283490146 0x1f4038810f0119 0x3260a388368163 0x2dc0b2809d0162)) (q (w 0x21c79d805f0692 0x125409f821e813b 0xd2c0a28bb316ae 0x21c1a3851d042e) (w 0x380400b834901d6 0x2dc04b8f3b00be 0x38040758837013a 0xcec0c04087813a)))) (q (q (q (w 0x3cec04e80b7010e 0x1c404a8068810f 0x2204ac34900fa 0x51a022c045007a) (w 0x20dc52780450166 0x21c79d805f012a 0x29c09b4045816e 0x45410f8d86812b)) (q (w 0x5ec0da851d0696 0x303c1d183af012a 0x3ec4a58a4703ca 0xd1c02280ad026e) (w 0x3cec02f80870b72 0x152c41b4045816e 0xf40f18093043e 0x21c05b83470092))) (q (q (w 0x43c038833b0696 0x3cec02f80b50692 0xe8c03880c9008a 0x11405a8031021e) (w 0x3cec1a4805f010e 0xc473480b88063 0x34ca018cf3b0266 0x3e4198921001e)) (q (w 0xf60188e7302f9 0x3f441f1813b0449 0x2840698507053e 0xd1c0de8343035e) (w 0x2c0c1c680350696 0x3a840b486b30d0a 0x23c0b28f051a2e 0xc481b8ec1068a))))) (q (q (q (q (w 0x4fc04b4045807a 0x23c1a48045067a 0xa470c4045807a 0x141c10f83e3164a) (w 0x41c0de83430142 0x1140e987d712ee 0xe347508b030bbe 0xd1c0b28d17006a)) (q (w 0xb1c03a834b139e 0xd14150808f1e0a 0x215401890371d82 0x1e648044029807a) (w 0xd603a82890012 0xd45df825503c1 0xd1c0f2816b00ce 0xb1c1a58349139e))) (q (q (w 0x12c0aa808f1e0a 0xd1481b82a10052 0xd6018803d1d82 0x322c0de81690311) (w 0xa84014804b006a 0x40dc01e8ec1068a 0x2d1411b40298062 0xd140478f050052)) (q (w 0x40dc01e8ec10692 0xc40be81030062 0x21cc3ba80128053 0x22540cb87050bbe) (w 0x8a404d4013859a 0x1ae437586ed0482 0x1bbc48482890082 0x99c1724031859a)))) (q (q (q (w 0xd630a8cc7178e 0x4a408482391329 0x3540088030807b 0xb340448289132a) (w 0x4e23480128023 0x4a40778fd902c5 0x211c04480128063 0xf8461f4041939e)) (q (w 0x104412404584a6 0x215473480291ce6 0xa40088f1e8083 0x39cc13685bd0666) (w 0x5a40644011904a 0xa40088fed002e 0x2a62008c8550082 0x443eb401f803e))) (q (q (w 0xacc0aa88b68023 0xbb414a8d21012e 0xcfc19d80d9058e 0x8e41a282371e1e) (w 0x57c6838349157a 0x447398d170c1e 0x9d403440118052 0xcf4463889906f2)) (q (w 0xe041db4041820e 0x1c1439e802b0592 0x1f5c0088e688057 0x156c02a808c8023) (w 0x50a025c0a3127e 0x1e84409805f9afa 0x25fa033c673068e 0xf411c8645020e))))))) (q (q (q (q (q (q (w 0x20cc01483d7198e 0x19c33a8029059a 0x17c41a403d9a2e 0xf668b8675007a) (w 0x20ca02fc33b012d 0x19d401e8075019a 0x1e1a01ece730022 0x1a616382cb1d0e)) (q (w 0x1d43a784870151 0x5cc11c8069132a 0x5c01e85e31a0e 0x19c33a80290c2a) (w 0x39a473980111a2e 0x22008c2210fae 0x1440cd842103ce 0xf603e80110052))) (q (q (w 0x24033c3e103e9 0x3d3a038c03100d3 0x20b441787b90aca 0x1c440e8835101a) (w 0xd240b889c3007a 0x4403e86b30052 0x7f40e1403d9ce6 0xa47f686b280e3)) (q (w 0x1c401e808780fa 0x4b40fa403d8022 0x14403280e307c2 0x1e1c03f801280e3) (w 0x207441a880d105e 0x1143428b808027 0x5c400980310012 0xa43598e730692)))) (q (q (q (w 0x21c01e807d0022 0x86c0e540318cea 0xa1a01ec08b039e 0x56c0c8831b046a) (w 0x20cc03887f0808b 0x3e341da40718cea 0x63464d80aa80fb 0x8dc07f80dd079e)) (q (w 0xd2c11381130242 0xb8418f8e190eba 0x22c026804300fa 0x22b44e783d90012) (w 0x19d44198349025e 0x1d448489ce80fb 0x4940848cfb0472 0x1d603e800710aa))) (q (q (w 0x30fc3428b6d0025 0x4ac67d82bd003a 0xa403a800304a6 0x4e33a8e730022) (w 0x1cac3a382a315ad 0x50409788ad0102 0x3fac409884508d2 0x19cc0098829106e)) (q (w 0x4e73980110052 0x1e8441780c71039 0x270c004802900ce 0x2112033c6750022) (w 0x20a47f588131e9e 0x1944c6867300ce 0x4c02d805100c6 0x4401480311ce6))))) (q (q (q (q (w 0xc64cc84608027 0x502033c0a30d62 0x4bc811800900e6 0x44815806d0052) (w 0x38c739801300e7 0x440098e7300da 0x2fec4c8401380a6 0x307c70b802480a7)) (q (w 0x16040b0402583a2 0x28c359860f0106 0x1d605e802880db 0x1f60098d170fe2) (w 0x140968d8303e9 0x684190407f8146 0xfc02781c702da 0x4bc45680090392))) (q (q (w 0x5aa01fd02b02ee 0x3814036813f1dde 0x53c11390df0692 0x7240e684ad0032) (w 0x24fc210815b039e 0xfc001812b057a 0x4401480a302ee 0x300200cc07d0026)) (q (w 0x57c41b403f825e 0xa40b78011007e 0x7d441b403f82be 0xfc09581cf003a) (w 0x44014816f02be 0x89c09f805e807f 0xd241a58d07009a 0x22b46008009159a)))) (q (q (q (w 0x8da02fc12f0392 0x2bc1a485e3175a 0x1c0a0834500de 0x22b4009802900be) (w 0x6401f8d170022 0x2af202fc01300fa 0x345c41b806d8c1e 0x1f400c803f00df)) (q (w 0x1ba02fc05f0026 0x4ac0e7801d03ea 0x6401f805f000a 0x66009801100fa) (w 0x6401483070fe1 0x19a00ed02b1a2e 0x29431480450042 0xa400e8003000a))) (q (q (w 0x4200ec0190022 0x184400b40219386 0x17e19f8d06807f 0x25c11b80dd044d) (w 0x1541a28349090e 0x17c68286b7162a 0x76404f803f067a 0x44097811b0042)) (q (w 0x6468b80130c22 0x4fc0b34021803a 0xd2c2d08227097a 0x26417b8009152a) (w 0x408c0e781c903c6 0x440148d170042 0x17ec00c801d0026 0x660088019003a)))))) (q (q (q (q (q (w 0x14402d812f00d1 0x4c0af806d00ca 0x345c03e80110032 0x38c00c401d9cd2) (w 0xf7401840218022 0x14402d8021014a 0x7430880110032 0x4e006902b0026)) (q (w 0x44014807f0089 0x7605781ce8033 0x2e1c40c83271551 0x82400e40218a3a) (w 0x1e003810b024e 0x1c004834902e1 0x42ac2e48168803b 0x1a82010c0210572))) (q (q (w 0x1414010889f042e 0x2b34097851d14ba 0x40ac003801d115a 0xa400880131ce6) (w 0x345c01a87f0800f 0x1cc81580070052 0x14745564007800e 0x140018018803b)) (q (w 0x40aa00cd02b000e 0x6409581cf003a 0x1e0098011000e 0x1c200cc01101c6) (w 0x16c00982090182 0x76008800700ca 0x38c0958a5d2055 0x1c02880650572)))) (q (q (q (w 0x341a009c0130022 0x4c00c8e6904a6 0x4e68b801d1ce6 0x14473980530031) (w 0x1e0098011000e 0x6dc0838155030d 0x1c08f80291e46 0x1c08f80290112)) (q (w 0x1e7444d81de8023 0x3ef2009c8111016 0x21841d98f3d0056 0x6604489771e46) (w 0x215416683230f49 0xa40448007019e 0x860038148803b 0x1fca018c55d0355))) (q (q (w 0xd6014885510a2 0xe6416389e30fe5 0x209401a8029000e 0xd67ac8815177e) (w 0x20545df801d1e6d 0x42cc00c401d806a 0x7441287f30052 0x1fac01a8815177e)) (q (w 0x151200cc7d7006a 0x760038029019e 0x19ec28e83c11025 0xd600c80070fce) (w 0xa442880cf10a9 0x3cda01fc7f3000e 0x1c01a803f0366 0x125c1c240358032))))) (q (q (q (q (w 0x215416383991ea2 0x19ec4f181dd1d3e 0x1c01490b310a2 0x12bc128403f8fe6) (w 0x2aa46cc84910916 0x1dc74f80590f0a 0xfc3f48f372166 0x2b43d48035102a)) (q (w 0x3d6400c8029000e 0x1a1a00cc7d7050a 0x16e40e0818509ee 0x199c07a85191e4e) (w 0xa201ac007016a 0x1d640d3403f912a 0x39450680c30362 0x21541f4819511ee))) (q (q (w 0x1c05a80290cce 0xd2401884c2808b 0x5c07a8f2711ee 0x205401f8045023e) (w 0x4443087050e7a 0xc65df80070032 0x760188bbf0039 0x747da8a9f0a89)) (q (w 0x1c05680290062 0x674282401d977e 0xde40a8800915fa 0x23dc09a8683076e) (w 0x1c05686b3032a 0x215400888610e0a 0x21843828815007e 0xc600c8bbf0022)))) (q (q (q (w 0x4c40784011025 0x2044406813d0cf2 0x7442c8bbf0052 0x61a009c031000e) (w 0xac7e380410092 0x36bc42484c302b2 0x7442c80ad0f56 0x4c01f80310e7a)) (q (w 0x22400888610e0a 0x645df8007023e 0x1240ba402b8052 0x29841db901706f2) (w 0x1acc54f88f7036a 0x7442c80ad0056 0x444308705000e 0x4c0188019177e))) (q (q (w 0x289c55440138fae 0x3945068a470186 0x2b4075800111ee 0xfa000c007016a) (w 0x4600888610e0a 0x442a88150fae 0x60098019005e 0xa40c38c3102b5)) (q (w 0x7600380b5015a 0x6d42a386830c49 0x215447b80e5026a 0x2b435981830022) (w 0x2054000801d0026 0x63eb80070032 0xf42a1800502b9 0xa40fb818b00c6)))))))) (q (q (q (q (q (w 0x281402e4005800e 0x2b4793859116e6 0x270c0c34011800e 0x712009c00700a2) (w 0x4e470280e11176 0x2b40148f270a32 0x57200cc007016a 0x32c0df808b0122)) (q (w 0x235c137826901a2 0x8dc220843912d2 0x1aac1528a1106f2 0x8431c80590bea) (w 0xbc0568f27003e 0xa40038855059a 0x15c2ae8f4e803b 0xbc003802900a2))) (q (q (w 0xbc7cb8f4e8043 0x215401480210057 0x440a8847003a 0x6840e54021904a) (w 0x154027820d01fa 0x1fd402b836314a2 0xbe056805105de 0xbc79e802b1e6d)) (q (w 0x847f68a9d002e 0xa440a800110aa 0x143c3634021800e 0x215442388250f52) (w 0xa440a8001000a 0x1616e80211066 0x14407e8ba906c5 0x1dc7c44021815a)))) (q (q (q (w 0x2b435980291fda 0xbf2015c005000e 0x4c4010840512c6 0x1acc0bc80f300a2) (w 0x3cc51387eb015a 0x402880f70056 0x863f98005000e 0xa47f6801d1f11)) (q (w 0x7600380ad0d66 0x1f0441f814d1bed 0x177c42c86870cba 0xb342318201164a) (w 0x16442a8aa90b62 0x7400380290a3a 0x840008815000a 0x763f9822f1f12))) (q (q (w 0x6e003851d0035 0x1c00e80f30fd6 0x32a002c021000a 0x10dc11984ab006e) (w 0x642ce83af078e 0x72c25981a1044e 0xe84023804b02da 0x8c001829700aa)) (q (w 0x14400981c50326 0x1405a80010052 0xd400c4003800e 0x31e200cc0050002) (w 0x763de883b1a4e 0xeec4c687071e9e 0x61c166815500c6 0x2b4014812f10aa))))) (q (w 0x1c42c811f016a 0x132424f801c8043 0x3ddc383870b11aa 0x61c0aa8063131a) (w 0x47c05a80ad0052 0x64010800710b2 0x440a80050006 0x7)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,113262583857304),(1,72543814246069858917859360),(2,113262584053912),(3,115),(5,14698537099),(6,1835201),(7,76170370380013660959653920),(8,16980517089),(9,120408805466250),(10,14161666199),(11,2072814),(12,139102046912664),(13,8892366595151988711630),(15,139105000095925),(18,8265006136766319771681),(19,98415552807026),(20,46),(22,1080987069898670224),(25,126458535764150),(28,16980295873),(29,1085491219281657970),(36,14698127515),(40,14698143899),(44,995415378846400626),(45,10671579275),(48,9335070434673948770418),(49,10671595675),(50,10671579283),(53,137451571331226),(58,132506655146166),(59,1040455223679311986),(60,1139537714016354418),(66,9335034404227125551218),(86,2056306),(90,12282388594),(93,16980123837),(95,12953559213),(98,12013690994),(107,1139534415548063858),(109,16980091053),(110,12684992669),(111,619038029800645193570372943919),(113,10671579270),(115,7121289988149288845463),(116,123705729687699),(117,1949810),(118,100616455241842),(120,874050957662197947152369704974),(121,16175128690),(122,139103389016178),(124,120410617757835),(130,124259512524914),(136,8080367521303252688919),(139,120410952900755),(140,7637672709877576908938),(143,12281856078),(154,134155586691186),(156,134150284525615),(165,534855084039818960267346231410),(169,1040455223679041650),(171,76171550872548589230588058),(173,1125997773713391663),(174,693630217910894639),(178,100616723710066),(182,120960977551519),(195,100615649935474),(199,846777345394131058),(201,120409141166239),(204,100614911615090),(206,109413688991858),(212,1040451924875878514),(214,124259243548786),(218,1017933376915955826),(220,968374535870046322),(221,968391028141899890),(226,120408470012063),(236,113810192195723),(244,968390482010407065),(249,626470203914054466487006650482),(251,1008911880117485601),(286,1490977),(293,9003051564293250801874),(296,75566387090065759529402482),(338,139102986281074),(340,68010121102126210977357938),(346,76473413563727351865589874),(365,1085494518286516338),(375,120410953375858),(399,1080969473349263407),(460,1085494518219145330),(462,1040450275608043655),(464,94569476775983),(473,138553901629564),(479,5071144682122899533368505380626446),(480,1139537714419007602),(505,123709756219537),(537,8117553796209116758130),(551,23879015370789649801011222),(582,132505379938449),(633,1040449725315407986),(641,123708951240861),(663,8302003195060381950066),(665,14564294809),(687,127008023109785),(715,1135030266232520860),(725,139104396042354),(761,139104060145778),(790,139104395567159),(803,134705409843314),(813,34153888587224431340994577),(861,63775449080547921094746137),(915,3481935),(1006,123709286916303),(1013,15436791990),(1018,986406529451376754),(1070,14832836817),(1101,8855365002463449587776),(1147,16175194339),(1155,986407080079966322),(1189,139103388975218),(1198,139103791939698),(1209,126458938466486),(1211,2398292919958622093326),(1249,100615985488010),(1265,23878683261842879380979743),(1273,123709488234656),(1286,1017933926738837618),(1287,1085494518286557298),(1306,1126024166489366642),(1310,1013397337668722827),(1320,1126020317460406426),(1321,1126024166086713458),(1364,123709823836368),(1372,134156593717464),(1400,8302030246898474532978),(1414,139103389237362),(1440,12322785372643577421855),(1441,972895730301067417),(1468,127008023060630),(1470,14564384972),(1487,1099002568590942322),(1502,139102986403954),(1544,986406525491798130),(1548,990912328974811250),(1563,824246703410585742),(1572,123158188507169),(1599,986406526162886770),(1614,972895730300936330),(1624,1139531664084762738),(1680,927828394320977935),(1690,7600923336362504347663),(1708,12081004697),(1723,138554573168829),(1738,65289927304997658451706002),(1755,981904029940023442),(1759,16779108559),(1794,1499308),(1858,1013430876934234265),(1923,1013430876934512797),(1937,10551893420373096783894),(1939,16980549746),(1949,1884342),(1960,126456052187152),(1964,1753270),(1977,1022417731935420554),(1978,981871590655615111),(1985,19647073926784454924427278),(1988,1753143),(2014,126456052252696),(2038,1080995317645164591),(2154,1013430876934512799)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2573931 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x16c0b282971c09 0xc095818f1386 0xe00380050002 0xc0fb80630049) (w 0x3d2001c0050002 0x1c00285ab0b72 0x4d43418c9c803b 0x1940048f73033a)) (q (w 0x6e4097815b01da 0x1c05a80ad0052 0x68419481568043 0x1541d0816d0396) (w 0x4c0e28193052e 0x1c05a80ad00a2 0x14001801d0052 0x23dc359401d8002))) (q (q (w 0x2b4010801d036a 0x1c00280030002 0x37c19483ae8007 0x7140c98a3d052e) (w 0x2d405680510026 0x55a009c029000e 0xca4702805b01ba 0x3b4095818f1386)) (q (w 0x2d405686b30b9e 0x8400981b50b72 0x1400080070032 0x1c07540018006) (w 0x1600080038c2a 0x3062009c00701e5 0x304420b845b10ba 0x36540138b7d07ba)))) (q (q (q (w 0x47c17781ad141a 0x2e0058007088a 0x4222811f1e75 0xefa000c005000e) (w 0x3400040058112 0x9d432d878e801b 0x14140a58f7501ce 0x8745a080bf079e)) (q (w 0x3c1c2d88463046e 0xd3c1aa80591552 0xd1c28e807710aa 0x2b400086b30c1e) (w 0x347c48029000e 0xa479186df0e4e 0x1fcc3d48825021a 0x6600083470fae))) (q (q (w 0xbbc5cf86831b29 0x3fb400d81ad068e 0x1c05680010d66 0x343f585b90052) (w 0x6600c8001068e 0x36dc15a40038006 0x2c586843d002a 0x184405d8bbd0be6)) (q (w 0xe400b85b9035a 0x6400180070002 0x1efc35d883c802b 0x6b40058d950faa) (w 0xecc7de89730cf6 0xd1c00685030fd6 0x6400385b9002a 0xd1c3f980030002))))) (q (q (q (q (w 0x294412840038002 0x1c05681a905de 0x36fc154800b80a2 0x47c48007015a) (w 0x43543ee8af0802b 0x2b428e89f314a6 0x16e43f5820b000e 0x340008347002a)) (q (w 0x41a387f30006 0x60008347047a 0x14cc1ac857f1961 0x1c056801f00f2) (w 0x1401440038002 0x21544128007015a 0x4003855f05de 0x1600988471f12))) (q (q (w 0x16e400380331619 0x3e4218859c801b 0x45c50680270866 0x4140008c7f05de) (w 0x342dc87eb000e 0x113c412400d800a 0x29441e7840d03d2 0x149417789070fea)) (q (w 0x4140148001015a 0x4443f580070b72 0x14003800d0092 0x92c7c440058fe6) (w 0x17a41e68a3509a6 0x17cc21e853312ba 0xd6411b82a501b6 0x4056801f1e4e)))) (q (q (q (w 0x3c42d3400d800e 0x157c44d8d351016 0x3c01480010a4a 0x2044407881b0ac6) (w 0x278c4124013800a 0x42af8855059a 0x4c006800f0052 0x3562006c005001a)) (q (w 0x4e00083510c5a 0x1404690810712ed 0xb6c1638647091a 0x157c1cc8a0f1572) (w 0x1c00080290a4a 0x1d40098815001e 0x212002c005001a 0x314030852503e6))) (q (q (w 0x4003894b161a 0x1fcc0028f3a801b 0xd2c00040058fae 0x1662480050027) (w 0x400385310781 0x400380d6802b 0x5600a8004802f 0x4400b85770019)) (q (w 0x3600280150b72 0x46002800702a5 0x1c10c852f001d 0x560028001001a) (w 0xc7c00bcf830fe5 0x348402c8aa90076 0x400380290abe 0x4440a8015000a)))))) (q (q (q (q (w 0x360068011001e 0x1400083f30029 0x1ec1658016800b 0x3400288151ea2) (w 0x4c11e87d70052 0x10f4299895c800b 0x36c03085f30b8a 0x185411b8085054a)) (q (w 0x1acc00f83590272 0x2b401480031e4e 0x3d62001c0070002 0x722005c0050016) (w 0x474292839d01c6 0x367ac80050002 0x1aa007c1d90231 0x10c02684431aee))) (q (q (w 0xf340ae81cf009e 0xe745bc81bb01c6 0x2b4014811d0a4a 0x140018001000e) (w 0x165c101802d1eb2 0xc000800d03f6 0x3d62001c00b000a 0x14003800309e6)) (q (w 0xe79d800701e6 0x8142da8af11eb1 0x1400085311d0a 0x3a40078003000e) (w 0x40028003040a 0x2d0c2dc81b48007 0x6741298c37029e 0x14403280090332)))) (w 0x46c076818700b6 0x400380050006 0xc1ab80008007 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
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
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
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
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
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
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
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
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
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
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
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
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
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
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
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
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  intro h53 h59 h92 h95 h111 h117 h124 h128
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u28 := (R u92 Z1394 92)
  have u34 := Z1712
  have u98 := Z1713
  have u123 := (R u59 Z3018 59)
  have u60 := (R u124 Z3071 124)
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
  have good : Claims4 f s2573931 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z4056,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z807,(R u98 Z1837 98),Z2794⟩,⟨Z314,Z1057,Z2044,(R u124 (R u92 Z3112 92) 124)⟩,⟨(R Z509 u66 66),Z1235,(R (R Z2219 u111 111) u123 123),Z3596⟩,⟨Z660,Z1513,Z2364,Z3902⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4105,(R u65 Z129 65),(R u65 Z129 65)⟩,Z826,(R (R Z1901 u97 97) u117 117),(R (R Z2883 u55 55) u64 64)⟩,⟨Z342,(R u82 Z1115 82),Z2063,Z3209⟩,⟨Z547,(R u92 (R u82 Z1316 82) 92),(R u124 Z2257 124),Z3663⟩,⟨Z713,Z1545,Z2446,Z3929⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4129,(R u1 Z211 1),(R u1 Z211 1)⟩,(R Z941 u17 17),(R u98 Z1950 98),(R u59 Z2928 59)⟩,⟨Z395,(R Z1179 u95 95),(R Z2111 u97 97),Z3337⟩,⟨Z592,Z1381,(R (R Z2302 u47 47) u61 61),Z3761⟩,⟨Z755,(R u92 Z1649 92),(R u59 Z2603 59),(R (R Z3956 u53 53) u117 117)⟩⟩,⟨⟨Z276,(R u18 Z986 18),(R Z2010 u111 111),(R u124 Z2992 124)⟩,⟨(R u65 Z441 65),Z1215,(R u98 Z2161 98),Z3465⟩,⟨Z632,(R (R Z1471 u31 31) u61 61),Z2331,Z3849⟩,⟨Z785,Z1792,(R (R Z2671 u50 50) u60 60),(R (R Z4029 u53 53) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4064,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,Z812,(R u98 Z1841 98),(R (R Z2801 u114 114) u117 117)⟩,⟨Z320,(R (R Z1074 u81 81) u117 117),Z2051,(R u127 Z3151 127)⟩,⟨Z513,(R Z1259 u17 17),Z2223,Z3617⟩,⟨Z666,Z1529,Z2369,Z3908⟩⟩,⟨⟨⟨Z158,Z4111,Z158,Z158⟩,(R u18 Z890 18),(R u34 Z1911 34),Z2898⟩,⟨Z346,Z1126,Z2076,(R Z3225 u128 128)⟩,⟨Z554,(R u92 (R u82 Z1325 82) 92),Z2262,Z3686⟩,⟨Z719,Z1549,(R (R Z2460 u47 47) u64 64),(R (R Z3935 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4137,(R u65 Z227 65),(R u65 Z227 65)⟩,Z952,(R (R Z1979 u47 47) u55 55),Z2948⟩,⟨Z401,Z1187,(R Z2116 u97 97),Z3373⟩,⟨(R u92 Z599 92),(R u124 (R u92 Z1429 92) 124),Z2310,Z3793⟩,⟨(R (R Z773 u95 95) u111 111),(R u98 Z1736 98),Z2626,Z3965⟩⟩,⟨⟨Z287,(R u92 (R u82 Z1007 82) 92),Z2019,Z2998⟩,⟨(R u65 Z449 65),Z1222,(R u59 Z2173 59),Z3500⟩,⟨Z646,Z1492,Z2341,Z3866⟩,⟨Z789,Z1799,(R u124 Z2681 124),Z4038⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4070,(R u1 Z102 1),(R u1 Z102 1)⟩,Z817,Z1867,(R u127 Z2840 127)⟩,⟨Z331,(R u18 Z1094 18),Z2055,(R u127 Z3163 127)⟩,⟨Z531,Z1273,Z2236,Z3632⟩,⟨Z670,Z1534,Z2375,Z3914⟩⟩,⟨⟨⟨Z176,Z4118,Z176,Z176⟩,(R u82 Z906 82),(R u98 Z1936 98),(R Z2907 u128 128)⟩,⟨Z350,(R (R Z1153 u31 31) u55 55),Z2094,(R u127 Z3254 127)⟩,⟨Z558,(R u82 Z1332 82),(R u124 Z2268 124),Z3733⟩,⟨Z723,Z1606,(R (R Z2484 u111 111) u128 128),Z3944⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4155,(R u65 Z237 65),(R u65 Z237 65)⟩,Z962,Z1985,Z2958⟩,⟨Z405,Z1197,(R u98 Z2145 98),Z3399⟩,⟨(R u92 Z611 92),(R u124 (R u92 Z1436 92) 124),Z2322,Z3813⟩,⟨Z777,(R Z1770 u33 33),Z2636,Z3971⟩⟩,⟨⟨(R Z295 u66 66),(R u92 (R u82 Z1011 82) 92),Z2026,(R Z3016 u114 114)⟩,⟨Z460,Z1226,(R u59 Z2190 59),Z3538⟩,⟨Z651,(R Z1496 u95 95),Z2354,Z3875⟩,⟨Z793,(R u34 Z1813 34),(R u124 Z2693 124),Z4044⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z4076,(R u65 Z125 65),(R u65 Z125 65)⟩,Z821,Z1882,(R u127 Z2852 127)⟩,⟨Z335,(R u82 Z1108 82),Z2059,Z3197⟩,⟨Z543,(R Z1282 u81 81),Z2253,Z3641⟩,⟨Z700,Z1539,Z2379,Z3923⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4123,(R Z193 u66 66),(R Z193 u66 66)⟩,Z917,(R u98 Z1943 98),Z2912⟩,⟨Z378,Z1168,Z2102,Z3325⟩,⟨Z564,(R u59 Z1361 59),Z2285,Z3745⟩,⟨(R (R Z749 u31 31) u47 47),(R (R Z1630 u31 31) u64 64),(R (R (R (R Z2537 u81 81) u97 97) u114 114) u117 117),Z3950⟩⟩,⟨⟨⟨Z247,(R (R Z4161 u53 53) u117 117),Z247,Z247⟩,(R Z967 u81 81),(R Z2005 u111 111),(R Z2962 u123 123)⟩,⟨Z429,Z1211,(R u98 Z2154 98),Z3460⟩,⟨Z622,(R u124 (R u92 Z1440 92) 124),(R Z2326 u111 111),Z3830⟩,⟨Z781,Z1781,(R Z2644 u123 123),Z3977⟩⟩,⟨⟨Z307,Z1037,Z2040,(R u63 (R u59 Z3035 59) 63)⟩,⟨Z492,Z1230,Z2205,Z3561⟩,⟨Z656,Z1500,Z2359,Z3896⟩,⟨Z797,(R u98 Z1827 98),Z2768,Z4050⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4059,(R u65 Z24 65),(R u65 Z24 65)⟩,Z808,(R u98 Z1838 98),Z2795⟩,⟨Z315,Z1063,Z2045,(R u124 (R u92 Z3113 92) 124)⟩,⟨(R Z510 u66 66),Z1236,(R Z2220 u123 123),Z3613⟩,⟨Z663,Z1515,Z2365,Z3903⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4108,(R u65 Z130 65),(R u65 Z130 65)⟩,Z827,(R (R Z1903 u97 97) u117 117),(R (R Z2884 u55 55) u64 64)⟩,⟨Z343,(R u82 Z1119 82),Z2064,Z3211⟩,⟨Z548,(R u82 Z1319 82),Z2258,Z3670⟩,⟨Z715,Z1546,(R (R Z2456 u47 47) u64 64),Z3930⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4132,(R u65 Z221 65),(R u65 Z221 65)⟩,Z948,Z1955,Z2943⟩,⟨Z398,(R Z1180 u95 95),(R Z2112 u97 97),Z3339⟩,⟨Z593,(R (R Z1393 u95 95) u123 123),Z2307,Z3762⟩,⟨Z761,(R (R Z1656 u95 95) u128 128),(R u59 Z2614 59),Z3957⟩⟩,⟨⟨Z277,(R u82 Z997 82),Z2011,(R u124 Z2994 124)⟩,⟨(R u65 Z443 65),Z1216,(R u98 Z2163 98),Z3467⟩,⟨Z633,Z1479,Z2332,Z3854⟩,⟨Z786,(R Z1794 u97 97),(R u124 Z2678 124),Z4030⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4067,(R u1 Z91 1),(R u1 Z91 1)⟩,Z813,Z1850,(R (R Z2802 u114 114) u117 117)⟩,⟨Z328,(R (R Z1075 u81 81) u117 117),Z2052,(R u127 Z3153 127)⟩,⟨Z517,Z1262,Z2224,Z3618⟩,⟨Z667,Z1530,Z2370,Z3909⟩⟩,⟨⟨⟨Z159,Z4113,Z159,Z159⟩,(R u18 Z891 18),(R u34 Z1917 34),Z2901⟩,⟨Z347,Z1129,Z2083,(R Z3226 u128 128)⟩,⟨Z555,(R u92 (R u82 Z1328 82) 92),(R u124 Z2265 124),Z3688⟩,⟨Z720,Z1550,Z2474,Z3936⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4140,(R u65 Z231 65),(R u65 Z231 65)⟩,Z953,(R (R Z1982 u47 47) u55 55),Z2955⟩,⟨Z402,Z1190,(R u34 Z2125 34),Z3392⟩,⟨Z604,(R u124 (R u92 Z1430 92) 124),Z2311,Z3794⟩,⟨(R (R Z774 u95 95) u111 111),(R u98 Z1739 98),Z2630,Z3966⟩⟩,⟨⟨Z288,(R u82 Z1008 82),Z2020,(R u124 Z3003 124)⟩,⟨(R u65 Z450 65),Z1223,(R u59 Z2178 59),Z3505⟩,⟨Z647,Z1493,Z2342,Z3868⟩,⟨Z790,(R u34 Z1802 34),(R u124 Z2682 124),Z4039⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4073,(R u65 Z115 65),(R u65 Z115 65)⟩,Z818,(R (R Z1875 u33 33) u53 53),(R u127 Z2841 127)⟩,⟨Z332,(R u18 Z1095 18),Z2056,(R u127 Z3166 127)⟩,⟨Z539,Z1274,Z2241,Z3633⟩,⟨Z671,Z1535,Z2376,Z3917⟩⟩,⟨⟨⟨Z185,(R (R Z4119 u53 53) u117 117),Z185,Z185⟩,(R u82 Z907 82),(R u98 Z1937 98),(R Z2909 u128 128)⟩,⟨Z351,(R (R Z1154 u31 31) u55 55),Z2096,(R (R u127 (R (R (R Z3263 u95 95) u111 111) u123 123) 127) u128 128)⟩,⟨Z559,Z1341,(R u124 Z2269 124),Z3735⟩,⟨Z724,(R (R Z1627 u28 28) u31 31),(R (R Z2485 u111 111) u128 128),Z3945⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4157,(R u65 Z238 65),(R u65 Z238 65)⟩,Z963,Z1987,(R Z2959 u123 123)⟩,⟨(R u1 Z408 1),Z1200,(R u98 Z2148 98),Z3405⟩,⟨Z613,(R u92 Z1437 92),(R Z2323 u111 111),Z3816⟩,⟨Z778,Z1777,Z2639,Z3972⟩⟩,⟨⟨(R Z296 u66 66),(R u82 Z1012 82),Z2028,(R u63 (R u59 Z3029 59) 63)⟩,⟨Z462,Z1227,(R Z2192 u47 47),Z3540⟩,⟨Z652,(R Z1497 u95 95),Z2356,Z3878⟩,⟨Z794,(R u34 Z1814 34),(R Z2696 u114 114),(R (R Z4045 u53 53) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z4078,(R u65 Z126 65),(R u65 Z126 65)⟩,Z822,Z1887,(R Z2855 u117 117)⟩,⟨Z336,(R u82 Z1109 82),Z2060,(R (R Z3198 u61 61) u64 64)⟩,⟨Z544,(R Z1285 u81 81),Z2254,Z3642⟩,⟨Z701,Z1540,Z2380,Z3924⟩⟩,⟨⟨⟨Z194,Z4124,Z194,Z194⟩,Z922,(R u98 Z1944 98),(R u59 Z2915 59)⟩,⟨Z383,Z1174,Z2103,Z3327⟩,⟨Z574,(R u92 Z1369 92),(R (R Z2297 u47 47) u61 61),Z3756⟩,⟨(R (R Z750 u31 31) u47 47),(R (R (R Z1631 u28 28) u31 31) u64 64),(R (R (R (R Z2539 u81 81) u97 97) u114 114) u117 117),Z3951⟩⟩,⟨⟨⟨Z262,Z4164,Z262,Z262⟩,(R Z969 u81 81),(R Z2006 u111 111),(R Z2964 u123 123)⟩,⟨(R u65 Z434 65),Z1212,(R u98 Z2157 98),Z3462⟩,⟨Z628,(R u92 Z1441 92),(R Z2328 u111 111),Z3831⟩,⟨Z782,Z1789,(R Z2645 u123 123),Z3980⟩⟩,⟨⟨Z308,(R (R Z1048 u17 17) u53 53),Z2041,(R u63 (R u59 Z3036 59) 63)⟩,⟨Z497,Z1232,Z2211,Z3589⟩,⟨Z657,Z1503,Z2361,Z3897⟩,⟨Z804,(R u98 Z1828 98),(R (R Z2776 u50 50) u53 53),Z4053⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4060 u53 53) u117 117),(R u65 Z25 65),(R u65 Z25 65)⟩,Z810,(R u98 Z1839 98),Z2799⟩,⟨Z317,(R (R Z1071 u81 81) u117 117),Z2046,(R u124 (R u92 Z3117 92) 124)⟩,⟨(R Z511 u66 66),Z1247,(R (R Z2221 u111 111) u123 123),Z3614⟩,⟨Z664,Z1516,Z2367,Z3906⟩⟩,⟨⟨⟨Z139,(R (R Z4109 u53 53) u117 117),Z139,Z139⟩,Z828,(R (R Z1904 u97 97) u117 117),Z2891⟩,⟨Z344,(R u82 Z1120 82),Z2065,Z3223⟩,⟨Z550,(R u82 Z1322 82),(R u124 Z2259 124),Z3680⟩,⟨Z717,Z1547,(R (R Z2458 u47 47) u64 64),Z3931⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4135,(R u65 Z225 65),(R u65 Z225 65)⟩,Z949,Z1958,Z2944⟩,⟨Z399,(R Z1181 u95 95),(R Z2114 u97 97),Z3351⟩,⟨(R u92 Z594 92),(R u124 (R u92 Z1424 92) 124),Z2308,Z3763⟩,⟨(R Z771 u95 95),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2621,Z3960⟩⟩,⟨⟨Z281,(R u92 (R u82 Z998 82) 92),Z2013,(R u124 Z2995 124)⟩,⟨(R u65 Z446 65),Z1217,Z2166,Z3488⟩,⟨Z634,Z1480,Z2333,Z3857⟩,⟨Z787,(R Z1795 u97 97),Z2679,Z4034⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4068,(R u1 Z92 1),(R u1 Z92 1)⟩,Z814,Z1852,(R (R Z2804 u114 114) u117 117)⟩,⟨Z329,Z1076,Z2053,(R u127 Z3154 127)⟩,⟨Z518,Z1265,Z2228,Z3619⟩,⟨Z668,Z1532,Z2371,Z3912⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4114,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u18 Z894 18),(R u34 Z1922 34),Z2904⟩,⟨Z348,Z1132,Z2091,(R Z3227 u128 128)⟩,⟨Z556,(R u92 (R u82 Z1329 82) 92),(R u124 Z2266 124),Z3716⟩,⟨Z721,Z1551,Z2476,Z3939⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z4153 u53 53) u117 117),(R u65 Z232 65),(R u65 Z232 65)⟩,Z960,(R (R Z1983 u47 47) u55 55),Z2956⟩,⟨Z403,Z1191,(R u34 Z2128 34),Z3395⟩,⟨(R u92 Z608 92),(R u92 Z1432 92),Z2319,Z3799⟩,⟨(R (R Z775 u95 95) u111 111),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2632,Z3969⟩⟩,⟨⟨Z289,(R u82 Z1009 82),Z2021,(R u124 Z3004 124)⟩,⟨(R u65 Z452 65),Z1224,(R u59 Z2180 59),Z3524⟩,⟨Z648,(R Z1494 u95 95),Z2343,Z3873⟩,⟨Z791,(R u34 Z1803 34),(R u124 Z2690 124),Z4040⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),(R (R Z4074 u53 53) u117 117),(R u65 Z116 65),(R u65 Z116 65)⟩,Z819,(R (R Z1877 u33 33) u53 53),(R u127 Z2849 127)⟩,⟨Z333,(R u82 Z1103 82),Z2057,(R Z3175 u117 117)⟩,⟨Z541,Z1277,Z2250,Z3635⟩,⟨Z694,Z1536,Z2377,Z3918⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4120,(R Z188 u66 66),(R Z188 u66 66)⟩,(R u82 Z910 82),(R u98 Z1938 98),(R Z2910 u128 128)⟩,⟨Z353,(R (R Z1155 u31 31) u55 55),Z2097,Z3317⟩,⟨Z560,(R u59 Z1356 59),Z2271,Z3739⟩,⟨(R (R Z747 u31 31) u47 47),(R (R (R Z1628 u28 28) u31 31) u64 64),(R (R Z2486 u111 111) u128 128),Z3946⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z4158 u53 53) u117 117),(R u65 Z239 65),(R u65 Z239 65)⟩,(R Z964 u81 81),Z1991,(R Z2960 u123 123)⟩,⟨(R u1 Z417 1),Z1202,(R u98 Z2151 98),Z3439⟩,⟨Z618,(R u124 (R u92 Z1438 92) 124),(R Z2324 u111 111),Z3826⟩,⟨Z779,Z1778,(R Z2641 u123 123),Z3975⟩⟩,⟨⟨Z300,Z1023,Z2031,(R u63 (R u59 Z3030 59) 63)⟩,⟨Z471,Z1228,Z2198,Z3542⟩,⟨Z653,Z1498,Z2357,Z3881⟩,⟨Z795,(R u34 Z1815 34),Z2753,Z4046⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),Z4103,(R u65 Z127 65),(R u65 Z127 65)⟩,Z823,Z1893,Z2859⟩,⟨Z340,(R u82 Z1113 82),Z2061,(R (R Z3200 u61 61) u64 64)⟩,⟨Z545,(R Z1286 u81 81),(R u124 Z2255 124),Z3644⟩,⟨Z707,Z1541,Z2381,Z3925⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4127,(R u1 Z199 1),(R u1 Z199 1)⟩,Z934,(R u98 Z1948 98),(R u59 Z2916 59)⟩,⟨Z384,(R Z1176 u95 95),Z2106,Z3328⟩,⟨(R Z588 u28 28),(R u92 Z1370 92),(R (R Z2299 u47 47) u61 61),Z3758⟩,⟨Z751,(R u92 Z1643 92),Z2594,Z3952⟩⟩,⟨⟨(R Z272 u2 2),(R u18 Z973 18),(R Z2008 u111 111),Z2965⟩,⟨(R u65 Z437 65),Z1213,(R u98 Z2158 98),Z3463⟩,⟨Z630,Z1447,Z2329,Z3832⟩,⟨Z783,Z1790,(R Z2646 u123 123),Z4019⟩⟩,⟨⟨Z309,Z1051,Z2042,(R u63 (R u59 Z3037 59) 63)⟩,⟨Z498,Z1233,(R (R Z2217 u111 111) u123 123),Z3591⟩,⟨Z658,Z1504,Z2362,Z3900⟩,⟨Z805,(R u98 Z1829 98),(R (R Z2778 u50 50) u53 53),Z4054⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z4061,(R u65 Z28 65),(R u65 Z28 65)⟩,Z811,(R u98 Z1840 98),(R (R Z2800 u114 114) u117 117)⟩,⟨Z318,(R (R Z1072 u81 81) u117 117),Z2047,(R (R u124 (R Z3118 u123 123) 124) u128 128)⟩,⟨Z512,Z1254,(R (R Z2222 u111 111) u123 123),Z3615⟩,⟨Z665,Z1528,Z2368,Z3907⟩⟩,⟨⟨⟨Z146,Z4110,Z146,Z146⟩,Z829,Z1905,Z2897⟩,⟨Z345,(R u82 Z1121 82),Z2070,(R Z3224 u128 128)⟩,⟨Z551,(R u82 Z1323 82),(R u124 Z2261 124),Z3684⟩,⟨Z718,Z1548,(R (R Z2459 u47 47) u64 64),Z3934⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z4136 u53 53) u117 117),(R u65 Z226 65),(R u65 Z226 65)⟩,Z950,Z1962,Z2946⟩,⟨Z400,Z1182,(R Z2115 u97 97),Z3372⟩,⟨(R u92 Z597 92),(R u124 (R u92 Z1427 92) 124),Z2309,Z3764⟩,⟨(R Z772 u111 111),(R u98 Z1735 98),Z2623,Z3964⟩⟩,⟨⟨Z282,(R u82 Z1000 82),Z2016,Z2997⟩,⟨(R u65 Z447 65),Z1218,Z2170,Z3496⟩,⟨Z645,Z1490,Z2339,Z3861⟩,⟨Z788,(R Z1796 u97 97),Z2680,Z4035⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4069,(R u1 Z99 1),(R u1 Z99 1)⟩,Z816,Z1854,(R u127 Z2837 127)⟩,⟨Z330,(R u18 Z1083 18),Z2054,(R u127 Z3162 127)⟩,⟨Z519,Z1268,Z2230,Z3620⟩,⟨Z669,Z1533,Z2374,(R (R Z3913 u53 53) u117 117)⟩⟩,⟨⟨⟨Z172,Z4115,Z172,Z172⟩,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z1932 98),(R Z2906 u128 128)⟩,⟨Z349,(R (R Z1151 u31 31) u55 55),Z2093,(R Z3229 u128 128)⟩,⟨Z557,(R u82 Z1331 82),Z2267,Z3724⟩,⟨Z722,Z1552,(R (R Z2482 u111 111) u128 128),Z3940⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4154,(R u65 Z233 65),(R u65 Z233 65)⟩,Z961,(R (R Z1984 u47 47) u55 55),Z2957⟩,⟨Z404,Z1192,(R u34 Z2131 34),Z3397⟩,⟨(R u92 Z610 92),(R u124 (R u92 Z1433 92) 124),Z2320,Z3800⟩,⟨(R (R Z776 u95 95) u111 111),Z1746,Z2633,Z3970⟩⟩,⟨⟨Z293,(R u92 (R u82 Z1010 82) 92),Z2025,(R u124 Z3007 124)⟩,⟨Z455,Z1225,(R u59 Z2186 59),Z3536⟩,⟨Z650,(R Z1495 u95 95),Z2345,Z3874⟩,⟨Z792,(R u34 Z1810 34),(R u124 Z2691 124),Z4041⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4075,(R u65 Z118 65),(R u65 Z118 65)⟩,Z820,Z1880,(R u127 Z2850 127)⟩,⟨Z334,(R u82 Z1107 82),Z2058,Z3177⟩,⟨Z542,Z1280,(R u124 Z2252 124),Z3639⟩,⟨Z695,Z1538,Z2378,Z3919⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4121,(R Z191 u66 66),(R Z191 u66 66)⟩,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z1942 98),(R Z2911 u128 128)⟩,⟨Z377,Z1161,Z2100,Z3318⟩,⟨Z562,(R u59 Z1357 59),Z2276,Z3741⟩,⟨(R (R Z748 u31 31) u47 47),(R (R (R Z1629 u28 28) u31 31) u64 64),(R Z2487 u128 128),Z3949⟩⟩,⟨⟨⟨Z244,(R (R Z4159 u53 53) u117 117),Z244,Z244⟩,(R Z966 u81 81),Z1997,(R Z2961 u123 123)⟩,⟨(R u1 Z426 1),Z1210,(R u98 Z2152 98),Z3452⟩,⟨Z621,(R u124 (R u92 Z1439 92) 124),(R Z2325 u111 111),Z3829⟩,⟨Z780,Z1780,(R Z2642 u123 123),(R (R Z3976 u53 53) u117 117)⟩⟩,⟨⟨Z302,Z1025,Z2039,(R u63 (R u59 Z3031 59) 63)⟩,⟨Z472,Z1229,Z2200,Z3543⟩,⟨Z654,(R Z1499 u95 95),Z2358,Z3895⟩,⟨Z796,(R u98 Z1826 98),Z2767,Z4049⟩⟩⟩,⟨⟨⟨⟨(R u65 Z128 65),Z4104,(R u65 Z128 65),(R u65 Z128 65)⟩,Z824,(R (R Z1899 u97 97) u117 117),(R (R Z2880 u55 55) u64 64)⟩,⟨Z341,(R u82 Z1114 82),Z2062,(R (R Z3201 u61 61) u64 64)⟩,⟨Z546,(R u18 Z1297 18),Z2256,Z3661⟩,⟨Z709,Z1542,Z2435,Z3928⟩⟩,⟨⟨⟨(R u1 Z207 1),(R (R Z4128 u53 53) u117 117),(R u1 Z207 1),(R u1 Z207 1)⟩,Z935,(R u98 Z1949 98),Z2922⟩,⟨Z394,(R Z1177 u95 95),Z2109,Z3335⟩,⟨(R Z590 u28 28),(R u92 Z1375 92),(R (R Z2300 u47 47) u61 61),Z3759⟩,⟨Z752,(R u92 Z1644 92),(R u59 Z2602 59),Z3955⟩⟩,⟨⟨Z275,(R u18 Z974 18),(R Z2009 u111 111),(R (R Z2989 u50 50) u60 60)⟩,⟨(R u65 Z440 65),Z1214,(R u98 Z2160 98),Z3464⟩,⟨Z631,(R (R Z1470 u31 31) u61 61),Z2330,Z3848⟩,⟨Z784,Z1791,Z2647,Z4025⟩⟩,⟨⟨Z310,Z1052,Z2043,(R (R u59 Z3042 59) u60 60)⟩,⟨(R Z506 u66 66),Z1234,(R Z2218 u111 111),Z3595⟩,⟨Z659,Z1510,Z2363,Z3901⟩,⟨Z806,(R u98 Z1836 98),Z2793,Z4055⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
