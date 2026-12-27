import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s2095307 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 2007219) (lf 123709622509769) (lf 3424537)) (node (lf 1187857) (lf 4228341815) (lf 15101321431) (lf 3539287)) (node (lf 10537361555) (lf 58829174300683) (lf 130307900137643) (lf 9664503824)) (node (lf 30239724199943) (lf 123709085524113) (lf 66528440393817) (lf 16241836086))) (node (node (lf 13355901063) (lf 1107986675685179542) (lf 51133398278171) (lf 3457327)) (node (lf 82814444134824463330082835) (lf 1663171) (lf 106390194929471083827036192) (lf 3309923)) (node (lf 85837127663781805736280084) (lf 6241787981) (lf 7449960527) (lf 10201374744)) (node (lf 129204361715851) (lf 8929206032956583854226) (lf 8255266875) (lf 14362001475))) (node (node (lf 10403029131) (lf 16711622809) (lf 53332555817037) (lf 3277117)) (node (lf 10256777027746147745798) (lf 12027628456416746422278) (lf 893029) (lf 3342709)) (node (lf 122056529363086) (lf 61028331806791) (lf 1108019665061036242) (lf 16241623068)) (node (lf 91277957943849737030778894) (lf 14564368533) (lf 1056831) (lf 123159127523406))) (node (node (lf 43433863553039) (lf 102816283967642) (lf 123709890863261) (lf 3162443)) (node (lf 101715094462601) (lf 99135754527527676485877768) (lf 1908841) (lf 3441023)) (node (lf 15100813457) (lf 1712209) (lf 1135043461982863572) (lf 119858445107246)) (node (lf 32439284424723) (lf 9076770979996205891734) (lf 3187075) (lf 138553095848026)))) (node (node (node (lf 1597579) (lf 1548437) (lf 136903762043033) (lf 3490077)) (node (lf 97316511015049) (lf 12685025441) (lf 14967070927) (lf 3473755)) (node (lf 102814874558611) (lf 129206509478091) (lf 129207784521898) (lf 138548129792016)) (node (lf 12282290311) (lf 50033618231379) (lf 113643749955258445145505848) (lf 13087752250))) (node (node (lf 40133315338247) (lf 66524279136297) (lf 104576584825607806998102042) (lf 3309875)) (node (lf 12013756563) (lf 827469) (lf 123710025179345) (lf 3342697)) (node (lf 8117414157133615939732) (lf 14832738507) (lf 15906709681) (lf 138548666662936)) (node (lf 128655344099466) (lf 6241820755) (lf 114852675792889672658419772) (lf 15033172035))) (node (node (lf 11476885643) (lf 33539064422427) (lf 68725987057693) (lf 3547567)) (node (lf 14429659287) (lf 14430052551) (lf 15638225063) (lf 3449251)) (node (lf 18143888220177) (lf 100949364644900102929465358) (lf 2007157) (lf 12214255651)) (node (lf 96768768688294) (lf 1761367) (lf 974959) (lf 138552290541646))) (node (node (lf 9731956875) (lf 68723570860061) (lf 8265136760400524181660) (lf 3408207)) (node (lf 7969822186296669536392) (lf 13490512009) (lf 1908937) (lf 83572547584016)) (node (lf 10805813393) (lf 53331750363153) (lf 7986667575) (lf 16241770542)) (node (lf 16308953267) (lf 53332287348821) (lf 3293443) (lf 136354475212896)))) (node (node (node (lf 4764852231) (lf 31339772796967) (lf 123709622395033) (lf 3227941)) (node (lf 7674638256168252850312) (lf 12617908384) (lf 1827023) (lf 3408225)) (node (lf 14698111123) (lf 120410416439435) (lf 68726792233005) (lf 100065759117336)) (node (lf 1400875) (lf 133605092925651) (lf 1121531563521933496) (lf 123157785346106))) (node (node (lf 109961364447366) (lf 12416639129) (lf 122610245066907) (lf 3424567)) (node (lf 15944596496403) (lf 1679561) (lf 1013431976714698912) (lf 3506539)) (node (lf 10805797007) (lf 15906513101) (lf 15839592624) (lf 102265050841116)) (node (lf 4094042157) (lf 6241820693) (lf 139104597410012) (lf 1982531))) (node (node (lf 1155085) (lf 94905178124558541550600218) (lf 123709890977949) (lf 3260741)) (node (lf 14429642899) (lf 14430036103) (lf 16577749191) (lf 3219847)) (node (lf 10805813401) (lf 122609573945487) (lf 139104933028083) (lf 1982499)) (node (lf 1450033) (lf 103367511432038389123694614) (lf 778303) (lf 128657222615126))) (node (node (lf 11745222795) (lf 12685107357) (lf 1826911) (lf 3277139)) (node (lf 32437539397651) (lf 15638143177) (lf 61030211084331) (lf 100065222246416)) (node (lf 15100813457) (lf 14027448521) (lf 16712130743) (lf 12214362166)) (node (lf 102816619585683) (lf 66526426882073) (lf 3482023) (lf 16643981413)))) (node (node (node (lf 10134610055) (lf 93696104730988573316399126) (lf 9150593986187843240088) (lf 3309867)) (node (lf 3422740499) (lf 614467) (lf 106390194929471084095537232) (lf 3514795)) (node (lf 120409073868947) (lf 8634004080183119200394) (lf 15906726093) (lf 113259898847256)) (node (lf 58827831861259) (lf 133605092909203) (lf 8389615723) (lf 136351925076026))) (node (node (lf 5033287691) (lf 136901614297241) (lf 999920078253801626) (lf 3391803)) (node (lf 1237015) (lf 1630279) (lf 16309379299) (lf 3285391)) (node (lf 14966595727) (lf 1695823) (lf 135806129692883) (lf 117658213859356)) (node (lf 91277957943850287122169894) (lf 14832804051) (lf 1139544861982818492) (lf 16912449603))) (node (node (lf 112159850864778) (lf 102816351084699) (lf 139103053766813) (lf 3211591)) (node (lf 7896026202252887867526) (lf 4899528713) (lf 135255501324454) (lf 3506557)) (node (lf 10805780625) (lf 936862535504150670) (lf 16980549875) (lf 11677491246)) (node (lf 1450159) (lf 135804116066455) (lf 8658067577) (lf 123159932829786))) (node (node (lf 13892706439) (lf 1548445) (lf 6376087639) (lf 3359063)) (node (lf 50031738724379) (lf 50033081294923) (lf 109412288176133265261412394) (lf 113259361976336)) (node (lf 335907) (lf 15101206733) (lf 2023639) (lf 119858981978166)) (node (lf 1089973376620322962) (lf 53332287234073) (lf 3211535) (lf 16644980856))))) (node (node (node (node (lf 1138823) (lf 1548473) (lf 136904298930391) (lf 3490073)) (node (lf 44532435656719) (lf 4228341807) (lf 15101321423) (lf 3359067)) (node (lf 10537361547) (lf 58829979607051) (lf 129758144512202) (lf 128652524994576)) (node (lf 100617059360903) (lf 15101206673) (lf 113643749955258445950943320) (lf 136351656640566))) (node (node (lf 13356032135) (lf 1107986125593821334) (lf 104576584825608357357961290) (lf 3506479)) (node (lf 10403111059) (lf 1728707) (lf 106390194929469984315408416) (lf 3342691)) (node (lf 85837127663781805736280076) (lf 7315529805) (lf 7449960495) (lf 128653061865496)) (node (lf 129205167022219) (lf 8929206034056095482002) (lf 8255135803) (lf 14362894422))) (node (node (lf 10403045515) (lf 1531963) (lf 68725987057755) (lf 3162431)) (node (lf 10268893331) (lf 12027664485213765386246) (lf 958565) (lf 3252619)) (node (lf 122056529330318) (lf 44535523106831) (lf 1108019665061036210) (lf 136349911810076)) (node (lf 97318524510375) (lf 16443482325) (lf 1007735) (lf 128656685744206))) (node (node (lf 43433863536651) (lf 1548349) (lf 139103322218653) (lf 3342667)) (node (lf 119307817394313) (lf 14027399367) (lf 66527500509225) (lf 3473791)) (node (lf 1843361) (lf 53331750412365) (lf 2023543) (lf 123156980039726)) (node (lf 1378133375235407890) (lf 9076798002144061472918) (lf 3195139) (lf 15033213024)))) (node (node (node (lf 106662426919046) (lf 2007229) (lf 136904298930389) (lf 3522845)) (node (lf 114908697059465) (lf 12416589985) (lf 1827035) (lf 3490139)) (node (lf 102814874558603) (lf 129207314784459) (lf 1941613) (lf 85772107743256)) (node (lf 100067236438150) (lf 50033618214931) (lf 136905641238745) (lf 113262180548666))) (node (node (lf 22541666230281) (lf 66524279136281) (lf 122610379350227) (lf 3326259)) (node (lf 14161240211) (lf 11953940565911115726914) (lf 123709890961617) (lf 3359083)) (node (lf 8117414157133615939724) (lf 15906480331) (lf 15906513073) (lf 10469269532)) (node (lf 4094009387) (lf 7852433491) (lf 114852675792889672658288700) (lf 15033983072))) (node (node (lf 13624369291) (lf 32439015923739) (lf 123709890978005) (lf 3178821)) (node (lf 118207768879239) (lf 14430101703) (lf 16577798343) (lf 3506553)) (node (lf 53328528777241) (lf 100949364644900102929432590) (lf 68727597867093) (lf 14362001443)) (node (lf 96768768688270) (lf 103367511432038939215151174) (lf 974911) (lf 119861129461846))) (node (node (lf 9731956871) (lf 68723570745373) (lf 9298167940976811344028) (lf 3457359)) (node (lf 7969822190145161576584) (lf 14564335817) (lf 16712016073) (lf 85771570872336)) (node (lf 15100813469) (lf 123709085573325) (lf 16712130803) (lf 136351119769646)) (node (lf 12550824083) (lf 53332287348809) (lf 3326211) (lf 138553498501216)))) (node (node (node (lf 9597689991) (lf 93696104730989123407855654) (lf 136904298930329) (lf 3260709)) (node (lf 1204243) (lf 12349472928) (lf 1843297) (lf 3440993)) (node (lf 12550627467) (lf 129206509461643) (lf 13429720636300764741676) (lf 102264782405656)) (node (lf 32438747504683) (lf 133605361361107) (lf 1121531563521802424) (lf 12483076154))) (node (node (lf 1138699) (lf 16711622839) (lf 999920078253867210) (lf 3506487)) (node (lf 46731190542357) (lf 1745097) (lf 1013431976446263456) (lf 3539307)) (node (lf 14966595739) (lf 14027432077) (lf 15839396016) (lf 10469531676)) (node (lf 7315365933) (lf 7852433429) (lf 139104597409980) (lf 1982659))) (node (node (lf 15944059559947) (lf 94905178124557991190806554) (lf 139103053766869) (lf 3293509)) (node (lf 12282159239) (lf 7896134315035445444742) (lf 15235342503) (lf 3375485)) (node (lf 10805813393) (lf 122609439694991) (lf 136905641320661) (lf 16643981347)) (node (lf 26941189365777) (lf 122610110882003) (lf 115457138689183988937637950) (lf 16242098262))) (node (node (lf 13892706443) (lf 16980091067) (lf 6510338139) (lf 3293523)) (node (lf 50029725442067) (lf 14564270217) (lf 59930564976683) (lf 102264245534736)) (node (lf 352291) (lf 15101206735) (lf 2023667) (lf 13087719478)) (node (lf 133603213631667) (lf 66526963769429) (lf 3514795) (lf 16242262122)))) (node (node (node (lf 11208351879) (lf 828762948696850582) (lf 9150562459341049888920) (lf 3326251)) (node (lf 5570224147) (lf 680003) (lf 106389051217826615441096736) (lf 3539297)) (node (lf 8043618171440365453450) (lf 8634058123378647646346) (lf 139104127639757) (lf 117657945423896)) (node (lf 90068884478223274941366282) (lf 133605361344659) (lf 8389615707) (lf 138550948364346))) (node (node (lf 2885902347) (lf 1515673) (lf 999919527894007962) (lf 3473723)) (node (lf 30238247673863) (lf 47834058006599) (lf 133056612294850) (lf 3482023)) (node (lf 10403111055) (lf 44535523139655) (lf 134706483716307) (lf 119857237147676)) (node (lf 91277957880799342247591950) (lf 16443416787) (lf 1056891) (lf 16913031292))) (node (node (lf 1171471) (lf 103366643826858) (lf 139103322218709) (lf 3260743)) (node (lf 1253401) (lf 5973352521) (lf 127558517047462) (lf 3359103)) (node (lf 1319065) (lf 999913480378728590) (lf 16980582645) (lf 13087653934)) (node (lf 11879702673) (lf 9076798002144061571270) (lf 8658067553) (lf 128657491050586))) (node (node (lf 113811198697607) (lf 2072765) (lf 6376087631) (lf 3408215)) (node (lf 50031738707987) (lf 58829979623499) (lf 109412288176132714901618730) (lf 117657408552976)) (node (lf 1315106069726691362) (lf 123709085556881) (lf 2023607) (lf 123157516910646)) (node (lf 1515699) (lf 66526963769369) (lf 3522833) (lf 16913416316))))) (node (node (node (node (lf 1204359) (lf 1515669) (lf 123709622509721) (lf 3522841)) (node (lf 44533509398537) (lf 4228309039) (lf 1843423) (lf 3391835)) (node (lf 12550643867) (lf 99740291179273090748661770) (lf 129758144512170) (lf 16241524752)) (node (lf 12282355879) (lf 8265082710607389065360) (lf 113643749955258445950943288) (lf 138550679928886))) (node (node (lf 7305658333200028598407) (lf 1515577) (lf 104576584825608357357961242) (lf 3522863)) (node (lf 12013723795) (lf 1859779) (lf 123710025212113) (lf 3178857)) (node (lf 6936696433977169445004) (lf 100344827939109294114947084) (lf 7449731119) (lf 16241590296)) (node (lf 102266259726474) (lf 1744981) (lf 2072701) (lf 14630469699))) (node (node (lf 11476787339) (lf 33539064487979) (lf 53332555816989) (lf 3277119)) (node (lf 10268893319) (lf 13893181639) (lf 16577798371) (lf 3375481)) (node (lf 122056126677134) (lf 61028197556295) (lf 1108019665060905138) (lf 138548935098396)) (node (lf 97318524477583) (lf 14832803989) (lf 1007727) (lf 16242032718))) (node (node (lf 43433863536647) (lf 33539064438813) (lf 139103053717661) (lf 3457357)) (node (lf 6789122479188201341064) (lf 14564270279) (lf 1621353596925313064) (lf 3506559)) (node (lf 10805813401) (lf 53331750412361) (lf 8121147479) (lf 11677769774)) (node (lf 12550856883) (lf 9076798001593970114710) (lf 3227907) (lf 128657893703776)))) (node (node (node (lf 1105927) (lf 2007189) (lf 123709622493337) (lf 3178789)) (node (lf 6493974569610265067656) (lf 12617973936) (lf 14967038159) (lf 3318163)) (node (lf 120407060603019) (lf 129206375243915) (lf 68726792478797) (lf 10200834072)) (node (lf 7046832169) (lf 12470386349580669698066) (lf 136905641107641) (lf 117660227125306))) (node (node (lf 40133852274697) (lf 66524279021593) (lf 121510733439131) (lf 3359031)) (node (lf 14161436819) (lf 1646787) (lf 123709890896033) (lf 3391851)) (node (lf 8117414157133615890572) (lf 13758980237) (lf 15638077617) (lf 95667980976156)) (node (lf 3020251149) (lf 7852466261) (lf 114852675792889672121417788) (lf 15704342595))) (node (node (lf 13624500363) (lf 94905178124558541550665770) (lf 123709890977997) (lf 3195205)) (node (lf 118209782161559) (lf 118211393151111) (lf 16577798311) (lf 3539321)) (node (lf 53328528777233) (lf 100949364644899552838074382) (lf 1675405039932047444) (lf 15033172003)) (node (lf 96768768655502) (lf 103367511432038939215151126) (lf 909407) (lf 123159664394326))) (node (node (lf 11745239183) (lf 1423205656064000028) (lf 9298167940976811278492) (lf 3490127)) (node (lf 7969822190145161560200) (lf 15638077641) (lf 16712016073) (lf 9663963152)) (node (lf 10805780625) (lf 14027448525) (lf 2040055) (lf 138550143057966)) (node (lf 16308986035) (lf 66526963769431) (lf 3350935) (lf 15704342629)))) (node (node (node (lf 11208302727) (lf 93696104730989123407855638) (lf 9150593986187843240136) (lf 3309861)) (node (lf 3422724115) (lf 103366442483872) (lf 53332555800657) (lf 3473761)) (node (lf 14698111115) (lf 129207314768011) (lf 13429788191944442740780) (lf 10201096216)) (node (lf 32438747488267) (lf 120410819158163) (lf 1121531562716496056) (lf 128655343566906))) (node (node (lf 2885787659) (lf 12416639129) (lf 8191345281055680184474) (lf 3522871)) (node (lf 10537312403) (lf 1745101) (lf 1859683) (lf 3244397)) (node (lf 10805764239) (lf 15906611405) (lf 15570960560) (lf 13087506460)) (node (lf 1433647) (lf 102762974726248130400632852) (lf 139104597278908) (lf 16643981379))) (node (node (lf 24740957921293) (lf 103916399648939) (lf 121510733455517) (lf 3342661)) (node (lf 14429642887) (lf 1646665) (lf 16577519783) (lf 3391869)) (node (lf 1319069) (lf 122609439662223) (lf 16712114419) (lf 100067235512366)) (node (lf 26941189333009) (lf 119311441748167) (lf 2023647) (lf 136353804124246))) (node (node (lf 113811198697611) (lf 16980091067) (lf 6510338135) (lf 3342675)) (node (lf 32437539397643) (lf 15638012041) (lf 109412288176133265261609034) (lf 9664225296)) (node (lf 417827) (lf 123709085573265) (lf 16577880279) (lf 113261912113206)) (node (lf 133602945163411) (lf 53332287332377) (lf 3547567) (lf 136355146301546)))) (node (node (node (lf 13355835527) (lf 1107986675685277862) (lf 9150593986187843141784) (lf 3408175)) (node (lf 5570256915) (lf 811075) (lf 106390194929471084095537184) (lf 3162467)) (node (lf 1286173) (lf 1679437) (lf 16980484301) (lf 119856968712216)) (node (lf 102816082649227) (lf 8043744303020015894674) (lf 8389615675) (lf 13825065027))) (node (node (lf 5033385995) (lf 2039993) (lf 1810525) (lf 3506491)) (node (lf 47832447000599) (lf 47833655336967) (lf 827491) (lf 3277173)) (node (lf 87971266216078) (lf 61028331806795) (lf 134706483716275) (lf 123155772080156)) (node (lf 91277957943850287122169870) (lf 14832836821) (lf 1056887) (lf 117661569302606))) (node (node (lf 25839664226315) (lf 103366643826842) (lf 123709890928797) (lf 3424585)) (node (lf 84628054252200188107210772) (lf 7047094345) (lf 135255501095078) (lf 3383707)) (node (lf 15100813465) (lf 999913480378695822) (lf 16712114389) (lf 113261375242286)) (node (lf 1450129) (lf 8191327264458147414166) (lf 8658034785) (lf 16242131034))) (node (node (lf 13892968591) (lf 16980091037) (lf 6376054863) (lf 3424599)) (node (lf 50031738707979) (lf 58829979639883) (lf 130307900334283) (lf 119856431841296)) (node (lf 1368103) (lf 14027432081) (lf 16577650871) (lf 12214640694)) (node (lf 1548467) (lf 123709622509781) (lf 3391763) (lf 138555109113976))))) (node (node (node (node (lf 1204363) (lf 2007225) (lf 136903762043081) (lf 3244315)) (node (lf 82209907429036952849072140) (lf 1432179320012849198) (lf 14967070935) (lf 3440987)) (node (lf 14698127515) (lf 120410416455883) (lf 129758144315562) (lf 136349106503696)) (node (lf 11745419399) (lf 1728595) (lf 113643749955258445950812216) (lf 12482797626))) (node (node (lf 13745036271623) (lf 31339772715033) (lf 104576584825608357357895706) (lf 3277107)) (node (lf 14161207443) (lf 696393) (lf 123710025212065) (lf 3211625)) (node (lf 8117288054694580748428) (lf 14027432139) (lf 15906709713) (lf 136349643374616)) (node (lf 128654538793098) (lf 5973385299) (lf 114852675792889672658419804) (lf 14631329882))) (node (node (lf 13624270987) (lf 33539064487963) (lf 68725718605853) (lf 3350935)) (node (lf 12282175639) (lf 113812943986823) (lf 15638225095) (lf 3424633)) (node (lf 1318945) (lf 100949364644900102929465414) (lf 1108019114164240562) (lf 11677319203)) (node (lf 96218744414351) (lf 9003002018649834406036) (lf 1007679) (lf 136353267253326))) (node (node (lf 9961448974183116652550) (lf 68723570860077) (lf 139103053652125) (lf 3359055)) (node (lf 7969822190145161576596) (lf 15638012103) (lf 2040041) (lf 3539327)) (node (lf 123705863938201) (lf 53331750412305) (lf 8121147447) (lf 128654538260526)) (node (lf 12282388627) (lf 1777753) (lf 3260675) (lf 16242180192)))) (node (node (node (lf 1543626759) (lf 1499191) (lf 136904298930377) (lf 3195173)) (node (lf 7674566190327676371080) (lf 12617973920) (lf 1827031) (lf 3375457)) (node (lf 12550627475) (lf 129207314800843) (lf 68726792478765) (lf 95667712540696)) (node (lf 7046897705) (lf 12470404363979179180050) (lf 1121531563521933528) (lf 119859250413626))) (node (node (lf 109960827576454) (lf 1515703) (lf 121510733373595) (lf 3408183)) (node (lf 7748434236364146507923) (lf 1745091) (lf 1013431976714764448) (lf 3457387)) (node (lf 10805797015) (lf 14832771277) (lf 15839592656) (lf 100066027552796)) (node (lf 7315234859) (lf 7852499029) (lf 139104127525053) (lf 15705071722))) (node (node (lf 7453250302387237781643) (lf 94905178124558541550665754) (lf 139103322218715) (lf 3227973)) (node (lf 12282159251) (lf 13893165191) (lf 15637995687) (lf 3187075)) (node (lf 53328528744465) (lf 122609573945543) (lf 1675407238955302996) (lf 15704342563)) (node (lf 96218677297294) (lf 103367511432038939215052822) (lf 909375) (lf 14362124374))) (node (node (lf 13892722831) (lf 1548475) (lf 9298154428528259072156) (lf 3162451)) (node (lf 1269787) (lf 14027399305) (lf 1925227) (lf 95667175669776)) (node (lf 15100813465) (lf 123709085573321) (lf 16712130775) (lf 102266795671606)) (node (lf 16308920467) (lf 53332287348761) (lf 3449251) (lf 1982565)))) (node (node (node (lf 13355786375) (lf 93696104730989123407757334) (lf 8265118743802991411352) (lf 3326245)) (node (lf 1812127763) (lf 581699) (lf 53332555735073) (lf 3490145)) (node (lf 14698373275) (lf 8043708269824413548682) (lf 16980484331) (lf 13087473688)) (node (lf 58827831894059) (lf 120410953375891) (lf 1121530463204868280) (lf 16241868858))) (node (node (lf 1812062219) (lf 16711622839) (lf 999920078253867162) (lf 3359035)) (node (lf 117108525703317) (lf 116561924391106) (lf 1594329250314862626) (lf 3342701)) (node (lf 14966595735) (lf 14832738445) (lf 129757943038128) (lf 113260167282716)) (node (lf 25841409253391) (lf 14564368595) (lf 139104060407996) (lf 16644595832))) (node (node (lf 42333143965709) (lf 103916399583387) (lf 139103053766861) (lf 3162439)) (node (lf 14429905047) (lf 7047028807) (lf 135255501324486) (lf 3416479)) (node (lf 15100813469) (lf 999913480378728646) (lf 139104664576213) (lf 102266258800686)) (node (lf 11879702673) (lf 119311441748119) (lf 2015454) (lf 138552827412566))) (node (node (lf 11745222791) (lf 139100906021021) (lf 6510338127) (lf 3391829)) (node (lf 50029725442059) (lf 1663051) (lf 109412288176133265261609002) (lf 13087408144)) (node (lf 811043) (lf 14027448465) (lf 16577880247) (lf 117659958689846)) (node (lf 133603213598867) (lf 66526963769417) (lf 3383707) (lf 138554169589866)))) (node (node (node (lf 11208417415) (lf 1107986675685277846) (lf 1794139) (lf 3440943)) (node (lf 5570453523) (lf 1630403) (lf 106390194929471084095471648) (lf 3260771)) (node (lf 33537051025429) (lf 7315497035) (lf 138554371817676) (lf 123155503644696)) (node (lf 129205167055019) (lf 8929188018558074372242) (lf 8255266907) (lf 13826023502))) (node (node (lf 9597722763) (lf 16711622809) (lf 53332555817045) (lf 3522875)) (node (lf 47832446984199) (lf 47834057990151) (lf 860261) (lf 3309941)) (node (lf 122056529363094) (lf 44535523139599) (lf 133605898215603) (lf 128653330300956)) (node (lf 91277957943850287122137102) (lf 16443449557) (lf 1056879) (lf 119860592590926))) (node (node (lf 43431850270727) (lf 103366643761306) (lf 139103322218701) (lf 3457353)) (node (lf 84628054252200188107210760) (lf 5436416009) (lf 135255098441894) (lf 3408255)) (node (lf 1319057) (lf 999912930287337614) (lf 16980549845) (lf 117659421818926)) (node (lf 1466419) (lf 9076798002144061571222) (lf 3162371) (lf 136354072559706))) (node (node (lf 7600842263877932630150) (lf 16980091037) (lf 15101321435) (lf 3490135)) (node (lf 10404224881745549475850) (lf 50033081278475) (lf 130307900334251) (lf 123154966773776)) (node (lf 30239724216359) (lf 15101206729) (lf 2039929) (lf 128655075131446)) (node (lf 1466517) (lf 136903762043093) (lf 3293463) (lf 1466517))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf6a3ffc2eb056d 0x1b2430f48018572 0x200e36486c68c3f 0x1a4a402c4b909ad) (w 0x1284363c6c70d92 0x174a404c587100f 0x1b122fbc5f70db6 0x1b74347480b8dba)) (q (w 0x1b6e36e86da901b 0x1284407c5d30d1e 0x18de36e86369023 0x18b236dc6db0d89) (w 0xc9c3ff480b9016 0x20560cf81ce9027 0xd7a372c6e50ba5 0xa9428148178572))) (q (q (w 0x16843c748198542 0x15943af481b8b3e 0x15a43c1481d8ed6 0x159c3bb481f8aca) (w 0x6f2410c81f0faa 0x58c0a14823832e 0x145c2974825890a 0x20a62738530904f)) (q (w 0x12bc25883b71025 0x20ae23f8439086e 0x1512416c18509b1 0x1044259482f8aa2) (w 0x1b5436b86909063 0x20d61b984b29067 0x50a41bc5790bad 0x32409f48398192)))) (q (q (q (w 0x1f40a0483b8ebe 0x20fe3d1800a907b 0x21063aa807d0ee9 0x19aa421c6990d2d) (w 0xdfc259466b8d76 0x19b634c866c908b 0x17bc31846238c46 0x1a0e36e86828bdf)) (q (w 0x166c3cd48478d1e 0x17cc31e48498f1e 0x213636b86389097 0x2a425c84b0d15) (w 0x1a0c369484f8f4e 0x214e348849e90a3 0x2a42ac7ab0015 0xdbc15b47898f12))) (q (q (w 0x12bc259845f08b6 0x2166165835690af 0xada370c6e10ba5 0x10e242dc45f08b6) (w 0x1f2a183c457060e 0x188242ec47b08fa 0xdac15b45f18be2 0xa84151843286d7)) (q (w 0x15f62be821e8c43 0x19f242fc5f30c65 0x1b7433c467d8d92 0x2a430c6c50cf3) (w 0x31c07248638ee6 0x17d43124865846a 0x219e0c282228c4b 0x1e0a434c457056d))))) (q (q (q (q (w 0x21ae3bd877707da 0x1b52436c6790d1d 0x1a5c24f46d58dae 0x1cc0a045f38be6) (w 0x21be03e81ca8d2f 0x1e62438c64b0555 0x2082439c78d0aca 0x185a43ac4050826)) (q (w 0x175a2f6c17b0bda 0x1c40a046178aee 0x21e6061813e90ef 0x96a43dc27304b9) (w 0x51243ec25d0092 0x1c43ae487f822e 0x43c427488180e6 0x512441c1170226))) (q (q (w 0x221e089888580e2 0x222603e84910289 0x222e3bd85670fd1 0x1412446c1d90519) (w 0x120c2eb488f8972 0x224e0c281cc9123 0x1a3c333c6dd0ccd 0x1a1636b8684912b)) (q (w 0x1e7c42d48978cf6 0x1db244cc37306fe 0x15442c7489b83b2 0x17643f4489d8ad6) (w 0x17743c1489f8bb6 0x187c31848a18ef6 0xa8419482b68c3f 0x1f6a318c4b106ae)))) (q (q (q (w 0x206e40d87950b46 0x2192451c20901d9 0x8d40b7828f0412 0x22963ad800a90cb) (w 0x72a453c79f0015 0x22ae03a88a9833a 0x22b617582f10a69 0x22be3af83ed0ed5)) (q (w 0x22c63b185230fc9 0x1cf43f584470fb1 0x1aae36e86aa9167 0x1f9a167c2cf06b9) (w 0x94236ec4750ae6 0x4fa45ac269032e 0x128a45bc0c902a2 0x1b142c444a38d8e))) (q (q (w 0x354068800a9173 0x15e42b987d29177 0x97236ec6dd117b 0x1f5245fc1fb0406) (w 0xbdc40b48c18af2 0x230e36785de902f 0x23160bd80010c1a 0x161a463c4e10b09)) (q (w 0x15ec3bb48c987f6 0x9bc14748cb8af2 0xbce179802e919b 0x2460c56d1181) (w 0x3622efc5e10bbe 0x51400180070af6 0x233e010835c8bc3 0x17822d4c5490b51)))))) (q (q (q (q (q (w 0x7322f0c5d5022a 0x202c2c448d183b2 0x1b5c30e480b842e 0x65c3b546398c72) (w 0xdc415b48d38f32 0x17d62fa863e91ab 0x232231fc22b0b0d 0xfec25188c98456)) (q (w 0x235e03c81428947 0x2366024804b0a11 0x1fa4115815b0e3d 0x2376187835e91b7) (w 0xe1246fc5750fcd 0x2386298853305da 0x238e02280470a11 0x1412472c6c70b11))) (q (q (w 0x8c0e648e78a2e 0x23ae28b85b091d3 0x50217ac2f50b2d 0x141a476c049008a) (w 0x114c43448ef8a2e 0x1abe35d86ae90d3 0x82c2d848f18c76 0x9ec2da48f38b6e)) (q (w 0x23de0cb84f891eb 0x23c627c88f104a1 0x1c6a356c6d70d59 0xd7247cc22b02b6) (w 0x142c2db48fb86e2 0x23fe2fa824c91fb 0x14ba480c4e90a5d 0xa8c21d49038a16)))) (q (q (q (w 0x1b3c33749058542 0x1982483c64b0cdf 0x58c09f46618d9e 0x242e13985b49213) (w 0xd7a486c17d042d 0x113415b490f8596 0x244e1de82b69223 0xada48ac07d06b5)) (q (w 0x6e248bc3fd0802 0x103c15b461f8c3e 0x163c1038594881f 0x246e22589109233) (w 0x73a48ec3f10b0d 0xdbc1b5491f8342 0xdbe1b9835686d7 0x20fa490c07d06bd))) (q (q (w 0xa42427c84f08f2 0x192a491c2930406 0x192e15580011186 0x2cc058802d004e) (w 0x9e0a480dd01be 0x11ba461c1e11189 0xada237c27304e2 0x1a40a0437f86fe)) (q (w 0x88e0f98222924b 0x249e259832f095d 0x24a615882b50836 0x21743df84790f79) (w 0x504051882490bb 0x12c417584ae9257 0x24be1df85b0925b 0x24c63d1847d0f3d))))) (q (q (q (q (w 0x24ce3e580f90e71 0x11b230fc61f0431 0x10e2235c46b056a 0xd5a236c4570616) (w 0x16d43b64935861e 0x10ec1948436926f 0x23262b388c89273 0x161a0f3c1e7043d)) (q (w 0x127236dc5d30db6 0x1a1436f480f901e 0x24f62e984231277 0x24fe23985db0886) (w 0x8b6015822d01bd 0x250617c82ff0c95 0x250e17682e309b9 0x10dc219804b0631))) (q (q (w 0x251e19a851e928b 0xdba4a4c11704b9 0xba4018436f8906 0x139c29a4017802e) (w 0xf3c43684a08063 0x252e0b2828e85d3 0x25361c583890c95 0xada4a7c56d0b21)) (q (w 0x103a208c411081a 0xde41bf440f8816 0x251e4a3852e92a3 0x254e100820b04b5) (w 0x201e1fd88070b11 0x255624682cb07c9 0x255e2cd8443084d 0x256621288470939)))) (q (q (q (w 0xc142f586470cc5 0x146c28146638002 0x256e0ac81428a37 0x151a4aec1070281) (w 0x25862a0895f8402 0x4f24b1c1e90a85 0xd1a4b2c06902b2 0x19fa4b3c4a1112a)) (q (w 0xfec24e485f90be 0x25ae13e828e92d3 0x203a36fc6df0ba5 0x9dc396496d8892) (w 0x25be22184450eda 0x203a49bc443126e 0x10f449b49718886 0x195632a82aa926f))) (q (q (w 0x25c24b9c02309b1 0x38404649718b36 0x386406862c811b 0x19fa316c22b0b11) (w 0x17d4373467f8d32 0x25d62e98253101b 0x18d24bbc23b0525 0x85437386358c92)) (q (w 0x2f411589798ba6 0x25f60b7828e92f7 0x25fe25c857312c1 0x1d5a4c0c847093d) (w 0x1a3435f4983822e 0x2616155854f0ca6 0xf324bbc1dd12ed 0x14224c3c6930cfa))))))) (q (q (q (q (q (q (w 0x15544b14989834a 0x193e32782aa92c7 0x135c26c802305a5 0x2636273858e9317) (w 0x137a4c7c3171311 0xc16989918316 0x12e40f481ed131e 0x264e24885d6931f)) (q (w 0xe441dd8543131e 0x1d6c28c82b70726 0x263e2b984b912fe 0x260a45dc75b1175) (w 0x7a42a249838502 0xf3c4368498932b 0x194e32982aa932f 0xaaa493c163124d))) (q (q (w 0x26661c78907920e 0x1a2a4cdc1dd0ddd 0x20342e9468b8d32 0x26761408756901b) (w 0x16c24cfc0b7078d 0x13418b49a188a6 0x93a4d1c5050a06 0x16c43b6480d901a)) (q (w 0x10922d8c43d0886 0x12ca49dc5d31276 0x9724d2c4b1077a 0x14c24d3c10504e2) (w 0x13842c149a989c2 0x1d6c40e898b115e 0x15cc2eb49ab8ed6 0x26be16583da935b)))) (q (q (q (w 0x8724d8c4e70a5d 0x164a4d9c21f003e 0xa8c1ce49b5846e 0xb4e14f82d2873b) (w 0xc5a1d0c2a30741 0xa8c1cf43178542 0xe8e15183a2873f 0xc6218dc2a10635)) (q (w 0xa8440943198542 0xc1e24483069027 0x216248ac4911229 0x12444904859891a) (w 0x26de2b6898c9243 0x249a4aac57912a9 0x15dc1114927890a 0x260e14289828447))) (q (q (w 0x13920cdc1730335 0x130c2a744e5897e 0xb0e14b82c28a9f 0x1532182c2990609) (w 0x5d40f1454d8986 0x1456260851483c7 0xe3a289c4c10a25 0xa6c1c6438f8536)) (q (w 0xb0614b82c0871b 0x232225bc177096d 0x1c448f48c98bba 0x255e2398956923f) (w 0x1f5242bc48310ad 0x1cc2f048f991f2 0x22d62ce88b48bc3 0x198a49fc59b127d))))) (q (q (q (q (w 0x177425146638532 0xba623a82e88947 0x259a4a0c2991281 0x11cc4b8447788ee) (w 0x253614d894c92cf 0x25624b8c475132d 0x120c318495988e6 0x25ee2b4897a8c63)) (q (w 0x22f4c5e90001 0x178c00045eb8bd6 0x17962f280008bc7 0x282000c5e70001) (w 0x18340bd40a18bfa 0x17f6307817a8bcf 0x5ea306c61102f5 0x18540bd460f8c26))) (q (q (w 0x1846322828682f7 0xaaa143c643050d 0x194415546138c9a 0x185632f82e08557) (w 0xc92170c65d05c1 0x19dc1da43258cca 0x190e37385d2876b 0x2822e9c6e30ba5)) (q (w 0x1b5c1da40a18dae 0x18063648600876b 0x1852170c6c905c1 0x1aec19246158d76) (w 0x180e34c8602864b 0x17ea304c6990c11 0x192430245fb8c92 0x182e324860a8c0b)))) (q (q (q (w 0x195a322c6cf0d39 0x1b3c14346498d9e 0x178e36885e2850f 0x184a2fec6d10bf9) (w 0x1b0c2f246138da2 0x1836361860c8bcb 0x1a7a326c6c30c9d 0x1ae432d464f8d72)) (q (w 0x635c80008ca3 0xaaa307c6b90c1d 0x1a342ff42ab8d72 0x195e34686728bff) (w 0x194a2f4c68d0bd1 0x191c30d46538d1a 0x18ae323862a8c37 0x12da2f5c6470bd5))) (q (q (w 0x2a25bc4bd053a 0x1ecc0054647854a 0x197639a800a8cb7 0x2a32fc7b70015) (w 0x1bdc00546658f5e 0x19de14188b48ce7 0x259a251c5670945 0x8dc3aa468d8bb6)) (q (w 0x1240d346998502 0x1a7e12e825b0d3b 0x1c05581a704c1 0x161c43083cc8d73) (w 0x150c1dd85468d77 0x1b0e023831a8777 0x14ba364c35d06ae 0x214421346cf8a3e)))))) (q (q (q (q (q (w 0x9a422380f90b5a 0x1b5e2a989b68da3 0x192e15f82bb0c95 0x40c0a0803f024d) (w 0x34c06786468dc7 0x1bde24289ac8dcf 0xe7239ac4b509e9 0x2b41ce47af814e)) (q (w 0x12dc2f586a2916b 0x265e02281a692cf 0x14d24dcc5550b21 0x8ec14749bb9336) (w 0x26fe1c38544937b 0x13724e0c2791379 0xaec4a649c382fa 0x271e002811a938b))) (q (q (w 0x7d60fa80cf043d 0x16da4e4c4e7128d 0x225c1e649cb84e6 0x2f435d49cd884a) (w 0x273e112828e8d77 0x1d5a4e8c6f70ed1 0x9dc2da46998d32 0x274e05e83cc84ef)) (q (w 0x1aea4eac01b0015 0x17ac35446bb8456 0x275e28b89a28d53 0x13924ecc57b0bad) (w 0x17f62fe86a78d4e 0x20e24edc06b0285 0x2e40a1483982ba 0x27761a583cf00b6)))) (q (q (q (w 0xf924efc605004d 0x138429749e1803a 0x1a1c40189e38b06 0xca428149e58846) (w 0x27a613e872c93cf 0x1d8421e84450b6e 0x16c1a649eb8a3a 0x12641b0852e93db)) (q (w 0x1b94421851d13d6 0x27ae3ae87670a42 0x10f422289e90b69 0xd8c30986a693d3) (w 0x155c4f4849905ba 0x63c4f582b7074a 0x200c421858309c2 0x148437086e50db6))) (q (q (w 0x1d643b2875b0ece 0x63e3b487610eba 0x14ec4b781a50a09 0x1a9e21e85b10b6e) (w 0x1a9c17b832713c9 0x12e44d18503061a 0x63c4c7897f070e 0x1da43b0876b0eb6)) (q (w 0x3ec325418f903a 0x77c1c3824f0796 0x66425a83bb0a82 0x98c27c84f5056e) (w 0x16d4285851d0eae 0x11041d785b1126e 0x1d643b2875b087a 0xbf429085490e8e))))) (q (q (q (q (w 0x13d40d785148d4f 0x12d435a893789f6 0xd941b185410c9a 0x108c24c83870712) (w 0x1a1435688430d4e 0x1b7c37285f50cfa 0x148417e86430dc2 0x15243b687590eca)) (q (w 0x23ac4f389a28d4f 0x1a9c3b3898f0972 0x1d7c40e818f0a92 0x1db43b0875d0eb6) (w 0x9f42db418f8ed2 0x1cb421e851d12df 0x142c39a49e5888a 0x155c1c885b10a82))) (q (q (w 0x16c63ad89e5056e 0xadc25a85570a81 0x14bc285851d09ea 0x108c24c838706c2) (w 0x210c2c184e10b62 0x1b9440186850d5a 0x14843ad86e10dbe 0x9f42da45b185fa)) (q (w 0x279439ac2b70aae 0x1d6c21e84450e5a 0x147413d85b293d3 0xe324f7c55913d7) (w 0xd941b18907920e 0x108c2138499013a 0x13d4358868b1086 0xe444ca49f18a16)))) (q (q (q (w 0x27bc4cac2b70aae 0x1d6c2d885670eaa 0x156447545b18ed2 0x12e44f9c5030652) (w 0x263c4bf8391056e 0x1dac3ad85b10ece 0x7f42d945b18ed2 0x12d429082fd13e2)) (q (w 0x25fc2a085450ece 0x27ac15b83a50722 0xf242d8854913d2 0x1d643b2875b031e) (w 0x1da43b687610eba 0x16c64f989a2831f 0x1d9c25c898f0eb6 0x63c4f8c59f13d7))) (q (q (w 0x63e3b4876d0ec2 0xd944a089ed0285 0xe2c1c480b9017e 0x19b41e583cf13ba) (w 0x1d9437086e50cfa 0x15cc0c749dd8e8e 0xbf449e418f8ed2 0xcec24c493d8a42)) (q (w 0x1a1442183cb0846 0x1b8436f86e50cfa 0xf2c1a0849893db 0x1a1c342867d0d22) (w 0x126443683ca8683 0xd04211833d068a 0x44161433d93da 0xd9c4cd85328587)))))))) (q (q (q (q (q (q (q (w 0x63c3b1434186c2 0x123c06483de831f 0x119423382b687bf 0x266e1c383de88cf) (w 0x266c49e49ed8846 0x140c17b84229337 0x27ce4bf84b9070e 0x27cc3b382fd13d9)) (q (w 0xe441ef49ed8aea 0x15d43ad851d056e 0x1b7c34289ec87bf 0x1d741fd870f07be) (w 0x1d5424789d887bf 0x27c43b083df0ace 0x1da43b588af0ec2 0x14844f543df8eda))) (q (q (w 0xe444cf49eb8eba 0xb0c1a3499f8aae 0x279415b49f18692 0x10f4222872d133e) (w 0x1c3c3b489eb07be 0x1d6c0c788af07f6 0x1db43b0876b0ec6 0xf7e1de892e831f)) (q (w 0x1d543af82bf13b9 0x17542bb85750bd6 0xd941b185410caa 0x126404e803b096a) (w 0x210c21384f509f2 0x1b9449e86850d5a 0x1d1c3ac87650dbe 0x151232ac2fd0b3e)))) (q (q (q (w 0x16d432a856303fa 0xe942ab83bd076e 0x263c28e8767056e 0x19561f3875b0a16) (w 0x19541ef89ef056d 0x1d8c3b489eb0eb6 0x1d840c7876d0eba 0x1d6c28e8734831f)) (q (w 0x1cb44b7876d0ed2 0x1d8c0c7843d088a 0xb0a0c7c76d0ec2 0x184c1a483470cb2) (w 0x144a161c3f7092a 0x13a426b44958d6a 0x1cd616485790cab 0x9f4497c1dd0521))) (q (q (w 0x277616484d6933f 0x63c4f681471301 0xf9c20f84930672 0x1dac1fd870f115e) (w 0x15d44cd418f8ed2 0x12e439a499b8ed2 0x27be24785d693db 0x263a4fac09d0719)) (q (w 0x27de3b4898f93da 0xfec387899b0ece 0xb8c29749f987ce 0xbb429849fb85ce) (w 0x83407442ed8a66 0x540f68543040e 0xb4406584df034a 0x25fc1868399114a))))) (q (q (q (q (w 0x223c25c85031346 0x1d6c4cd876713f2 0x15d41f3841f0672 0xfec3878769115e) (w 0x14744ca40cb8ed6 0x1a82074c5750eb6 0x27425b838d0cae 0x1aac4ab842309ea)) (q (w 0x8362d386d30d06 0xf8429f82310af9 0x3a439a82c90463 0x1d9c17e820d0eda) (w 0x1da42ba850b131e 0x62426f40e9819a 0xc341cc88a505a2 0x12e428189a312fe))) (q (q (w 0x63a164c5750eb6 0x159c3aa80e90682 0x1c3c06585c90b02 0x1dac1f683f307f6) (w 0x108a0c7c3e7115e 0x27c21f0c95713ea 0xf84344866b0682 0x184c15586590ce2)) (q (w 0x1d643b2820d0a1a 0x8c439a42ab85fa 0x1d9c155818f13f6 0x1d5406680e90592) (w 0x32c2e485670b02 0xfdc1f3841f0672 0x22bc2ba83f307da 0x1dac1fd870f0ed2)))) (q (q (q (w 0x3360ee85348197 0xadc2d3851d0ed9 0x142c3ad83a50756 0xd941b189070e6a) (w 0x13d424c809d096a 0x1ab436a8843084e 0x24f436f86e50d0a 0x27dc3b3852105fa)) (q (w 0xf243ac87650a16 0x6c00a808e81d3 0xd9c0a384df0dde 0x229424c849d05a2) (w 0xc3419683270d22 0x12e44f985030d0a 0x25fc1c88399056e 0x32c07485750eb6))) (q (q (w 0x23e3b489ed0ed2 0xd8c48383ab13c5 0x126404e836106ca 0x200c3428843084e) (w 0x24f437086df0dca 0x23c3b3852105fa 0x1d643b283c901d2 0x1da2047c0cb0ed6)) (q (w 0xcf4074c38712fe 0xf3c007834c831f 0x12dc27d4231857e 0x8c42ef803b05a3) (w 0xd8c32988710d42 0x210c213849906ca 0x19f434286ad0cda 0xbf437086df0dca)))))) (q (q (q (q (q (w 0xe240c787670a42 0x23c3af833d0716 0x32c3a387590eca 0x32e4c782c8811f) (w 0x20740c7c56313dd 0x27c2047c08f0593 0x19c432c838d054e 0x4404e80010bc6)) (q (w 0xd242138423006e 0x1a3c3338683068e 0x19b4161430d8932 0x1d9c29082fd0dca) (w 0xfb4221876d0a2e 0x10fc22087590eca 0xd0625c8502865b 0x1cb421e832d12dd))) (q (q (w 0x1dac221876d088a 0x1ab449b432d811e 0x1d9c17e82c30cd2 0x159c25b87550196) (w 0x1ad4350832d0b92 0xfdc1f6864d0ca6 0xce43ac8765115e 0x11043b4841f0ed6)) (q (w 0x32e047843f0886 0x13d425a873513d1 0x142c4c7876705fa 0x1ab44b784430eda) (w 0x1114396843d0dbe 0x1d9a161c4430eda 0xb0c29089eb13da 0x1db43b4841f0672)))) (q (q (q (w 0x160a161c08f0886 0x1a9c4d5432d8a9e 0x12dc350865305aa 0x1d9c17e84f5096a) (w 0x1d643b2850b0a2e 0x1db421f84410672 0x1d7c3b485730886 0x200c04780cb0586)) (q (w 0x25bc36f86ad0dc2 0x1db4222872d087a 0x275a065c08f0886 0x32c29087670972) (w 0x107c19c875b13ca 0x23c221876d0ed2 0x15642a1408f8592 0xe400785ea8197))) (q (q (w 0x2762161c34b068e 0x9ec4de42c98916 0x19d21f0c1470723 0xf3c04d838f0586) (w 0xcac18c42c38796 0x14fe28b88f287e7 0x160628c830b0a05 0x175a14ac1dd0529)) (q (w 0x23c3b086138916 0x175a047c7690ae6 0x121e3b48575090e 0x19362d588330939) (w 0x136227fc4ff09ad 0x1da2173c4df05ce 0x19662458657935a 0x16c2334c9870939))))) (q (q (q (q (w 0x1d6c28b88eb0a76 0x1db43b4833912fe 0x1d842cf87670b36 0x268a2d8c08f0cb2) (w 0x19d625c83410652 0x1da419c875b0a2e 0x167c3b3859b0eda 0x16c404786590ec2)) (q (w 0x9840fe825e811f 0xbac17888268b63 0x10e4055839e8cb3 0x1ad64a884b08d4f) (w 0x1d8a40ec4e90d9d 0x1ae2047c08f13a2 0x201235cc39f015a 0x191425b48af8ae6))) (q (q (w 0x228e451828e926f 0x120435a83fd095d 0x2076158881c87fb 0x10e24b7c6591089) (w 0x13a441349878632 0x15dc0f9821c931f 0x26560ee829283e7 0x1c3c034814f0ddd)) (q (w 0x4fc41d81411176 0x1b9241dc1470ebe 0x8dc14645f38be6 0x20ce41985ac9177) (w 0x266e2248269093e 0x136426b80230315 0x26ae2b685d69347 0x140a4ebc3b71025)))) (q (q (q (w 0xffc15b49e38a32 0x13ac4ee43ff880e 0xb944c544078ada 0x90414944eb89ae) (w 0x139c2b6891893bb 0xef419787fe93d3 0x27ae28c852e8fff 0x1642219c6a70865)) (q (w 0x27b62ad86a78466 0x209a28dc30b0a35 0x211c21349f192a2 0x25444f54847893a) (w 0x13ac1ea897e93d7 0xf563ad88050972 0x20162b5833909ce 0x23a4f9c08f0ed2))) (q (q (w 0x12e44d149f589ce 0x15ac2ca823713ef 0x27cc3b4808f13ea 0xb9417888ae93e7) (w 0xd841b389ba93f3 0x17243a38759061a 0xbf41e4830d8b86 0x27d422183e70ece)) (q (w 0x1da42b586a69377 0xbac40e49fd811e 0x87c063841713ff 0x27f42a9858d0a7a) (w 0x27d427585690eaa 0x1d7c04787690ad6 0x1d8c4f9876d1376 0xc3229ec75b0672))))))) (q (q (q (q (q (q (w 0xf241ff84e713ca 0xf9c3b382fd0eb6 0x139c3534553811e 0x23c3b4856b0aa2) (w 0x154c3af85690eaa 0x14f63b189f30a7a 0x110c3b382fd0619 0x142c155430d8eda)) (q (w 0xbf41fc83f5041a 0x904387420d8886 0x170c2e4830d041a 0x163c2a485950792) (w 0x15ac3b3876d13ea 0x1652106c08f0ed2 0x23c3b4856b046e 0x1d7c2b4875509ce))) (q (q (w 0x2632106c08f041a 0x15ac29e820d0aa2 0x27cc3b1808f0ed2 0xaae11b808e841b) (w 0x1da41558555129d 0x1d7c27385690eaa 0x23c1068761090e 0xaae19782b6841b)) (q (w 0xc362b5833907a9 0x255c077848f1075 0xbf4372868d0d16 0xf2440287670a42) (w 0x1d8c2cd8769011e 0x1da21eac3e7041a 0xb42186c08f061a 0x2534329803b0d42)))) (q (q (q (w 0x8c44ab836506c6 0x19fc34586ad0932 0x1b9436f868f0cda 0x1d9c29082fd0bee) (w 0xcf41c489f5061a 0x166c22183d50ebe 0x1d8c3a387590eca 0x26b201dc3e7041a)) (q (w 0xec3b0820d8916 0x97a01dc7690eda 0x8f42c842d1822e 0x15442b584e7061b) (w 0xee04787690076 0xec4fa856b1231 0x150a01dc769011e 0x101a047c541116a))) (q (q (w 0x15542c7433d8972 0xea1eac56b09da 0xb2c26b403b93a2 0x101e2ae859287f3) (w 0xc1643886610609 0x268a243c3ef13a5 0x278a11cc5950472 0x1b1c24e44ed8612)) (q (w 0x154e15984688a7b 0x153632986bf0a99 0x10da2aec3291225 0x109a2c6c5450152) (w 0x84a2c7c6e50d16 0xeb42a645c9844a 0xc4e189835a8cc3 0x14ba2d3c6610b4d))))) (q (q (q (q (w 0xddc06646618656 0x1b1e1db84168d4f 0x2352402c30906ad 0xf7c15b483b86da) (w 0xd721efc5170cb2 0x1b0e16588590d86 0x22d615882b50829 0x23561af804b0281)) (q (w 0xa42330c6610d9d 0xbdc1af491382aa 0x175427382389233 0x1d7424886568473) (w 0xfb4250403b8076 0xe561ca84369377 0xe820ccc19909f5 0x29c4d743a1876e))) (q (q (w 0xb2c2bc848d07c6 0x26be28e88f2886f 0x9424e9c4890bad 0xb94364484b9096) (w 0xb9432c86c893c7 0x58c25946598562 0x27ce13d828e93cb 0x16d24fac55b0b25)) (q (w 0x16ca4fec27b0ab6 0x162c15b827b066a 0x162e1de875b05e2 0x165e11e855b0b2d) (w 0x1d6e13d855b0b65 0x14a4500c23d0519 0x165e2cb827b0eb6 0x1da42b585510619)))) (q (q (q (w 0x1dac2cb89fd0b16 0x162e2ed876d0bba 0x1d8a2cbc27b0519 0x15642da458b8b16) (w 0x1ac633686b08eb7 0x26c24fec5f504a1 0x27442c549b1866a 0x9ec148403b8076)) (q (w 0x280e103828e8b17 0x20cc24e4a058b6a 0x53432648338892 0x12e42a1464d8892) (w 0x28260378142940f 0x1652505c0f90849 0x29c0054a0d8ae2 0x61c0e64a0f803e))) (q (q (w 0x1dfc29087749423 0x1dbc08b87789427 0x1c4250ac59d0b36 0x5343974a178192) (w 0x286e0cf82609433 0x1e0c43583fb142d 0x12e4284486b8926 0x28760eb81cc942f)) (q (w 0x151a50fc2690b59 0x68c1304a2184b2 0x118422e82b69447 0x289e08b843a944b) (w 0x98243fc5d510fd 0x116c2db4a2983fa 0x28ae457878088b7 0x22b2516c3670de1)))))) (q (q (q (q (q (w 0x62a517c75503b2 0x28aa0c5c01b038a 0x28ba515c2e505e2 0x28ae515877f0a46) (w 0x12ec26d818b0a69 0x15cc3c04a2f8ee6 0x13f627e84da9463 0x28bc0c5857309b9)) (q (w 0x16343644a2f8a6a 0xad41de83bf076e 0xcac0ec85328b1b 0x1e042b9858d056e) (w 0xd74023807b10c6 0x1d54515877306ae 0x1dfc29087750a46 0x14bc19583588b1b))) (q (q (w 0x120c45a84e7145e 0x14843ba858d091a 0x16d436748b58efe 0x1340e784c903fa) (w 0xd4e24483530636 0x1ec03a81ef10c5 0x15142a0835306b2 0x14843ba85230eaa)) (q (w 0x256203ac5d50efe 0x1d43c041ef888a 0xadc1de83bf076e 0x28ac3b9858d116a) (w 0xefc1db854080eb 0x12e42c082b706a7 0x14943aa458d8ae6 0x14cc44787750386)))) (q (q (q (w 0xd4c15b851909da 0x1e042b984b909be 0x1d603a8a2b0ee6 0x14c245ac9ad0f01) (w 0x1052517c4dd0386 0x141c51784e7091e 0xc9c1bc88b50baa 0x1d451582b50662)) (q (w 0x1e0220ac5250eaa 0x149c27f4a2f8682 0x12e43c044ff945e 0x1d42ea84ff0a12) (w 0x12843bd44ff916a 0x28be0ed83848a4f 0x1dcc515858d0f01 0x12a451781ca8b1b))) (q (q (w 0xc5c0d08047116a 0x1d5420a84ff0b1a 0x1d451583390a4a 0x12a60cf825e882b) (w 0x17543c084b906a5 0xdb415b44ff916a 0x1dd403a8a2b0ee6 0x73220ac4ff082a)) (q (w 0x7640e5458d8a5a 0x2104490831b009a 0xdb42918755083e 0x10543bf85210eea) (w 0x3444314a2f80ea 0xf962bc83e501aa 0x28ce08880c30289 0x31401280e30285))))) (q (q (q (q (w 0x965198863030e 0xf9401289ab0839 0x1d5442089210622 0xadc1db83730a46) (w 0x1dcc515807506da 0x1dd451787790912 0x9620a877f0a42 0x73203ac4cd0b19)) (q (w 0x7f42da40e389aa 0xf9627f82b68623 0xdb428c84c70a5d 0x1dcc1f2802509da) (w 0xef4488436d9456 0x7341aa85d6882b 0x76429a84cb099e 0x1dfc2918755004a))) (q (q (w 0xd3c2eb435586da 0xd5401287810ae6 0x102c4f5840e869f 0x1dfc3b983e486ab) (w 0xd3c3ba8a2b0a42 0x1dfc28c853286db 0x14943aa81d90a42 0x14c4263850287cb)) (q (w 0x941f2832703b2 0x14943aa836d0a32 0xd3c3ba85210efe 0x4140ab8140804b) (w 0x1f41ae434f890a 0xf961db87ae86db 0xf2a193c3270635 0x218a26ac429112e)))) (q (q (q (w 0xc5a27fc113021e 0xcae28485050656 0x10722c6c8950691 0x12c220cc4190566) (w 0x7dc12e441d86ea 0x244613c828e912f 0xf6601083d901b1 0xa4a4f5c2f1056d)) (q (w 0x2a412d4a2b82be 0xd9c3bd4a2f84be 0x1b45164a338de2 0x19da516c7551082) (w 0xb1415b4a3581f2 0x16742a74a37860e 0x18a631486bf03c6 0x28e61ed8a0f07c5))) (q (q (w 0x137c270817d1015 0x64005480b89ae 0x4440a24a3b814a 0x1b742eb4a3d81a2) (w 0xe841f146dd88e2 0x28fe23885d68743 0xaaa520c0a50015 0xaae21d84390772)) (q (w 0xc9c1ae4a4385c6 0x2482522c921064f 0x275c1f14a478596 0x13452349d786ba) (w 0x29260ce85b0948f 0x2482525c1850441 0x72a526c29f0542 0x2352523c07d148e))))))))) (q (q (q (q (q (q (q (q (w 0x34409f48d580e6 0x294616584de949f 0x290e1af8a4306b5 0x16d42d9833508d1) (w 0xbdc285850694a7 0x295e31281b894ab 0xb2c48789d712a9 0xa7425e88c492ab)) (q (w 0x6c00e84de897b 0x444053814493af 0x41c22c843894b3 0xc00380d894b7) (w 0x8740698a4094bb 0xee41cf4a5f8442 0x23ee16388fa94c3 0x12cc25889b1081d))) (q (q (w 0xb3e03c82ce9363 0x216a531c5730fb9 0x132c3184a65858a 0x28fc23c8a628997) (w 0x3cc05881208c63 0x7ec4f5859094c7 0x299e224849c93d7 0xf4c047858113d5)) (q (w 0x150415183530bae 0x164a1a9c56b0a86 0x15ac2a1835303f6 0xf4e47f864286a7) (w 0x17042228981084d 0x186247fc5d10b8e 0x75c38246198bd2 0x27ae14087889303)))) (q (q (q (w 0x29a606280770285 0x1de24f5c9eb10c5 0x21e2535c78f0502 0xa144ce48798222) (w 0x29b64d68796933b 0x72c0e4804313a9 0x235e24888d693ab 0x2752537c11304bd)) (q (w 0x150a538c25f145e 0xcc428f4a73840e 0x23fa53ac5310a6a 0x2a53bc2fd06ce) (w 0x29da53cc07100ee 0x14f42c34a7b81f2 0x29f60a68a768a7b 0xb4a056c0ad0875))) (q (q (w 0x12e426c4a7f85ce 0x2a0e101825a9503 0xe720acc15913b5 0x1f418c4a858772) (w 0x2a0a543c43b1272 0x11143a24a8383f6 0x29dc3c74a898886 0x1e543c586f30e62)) (q (w 0x3bc08981151517 0x43c0888a8a951b 0x29dc4414a8b81de 0x1994453865d0f12) (w 0x3bc5468a8b0ce6 0x44c08788548cbb 0x5740a148838f22 0x52c3874a8b890a))))) (q (q (q (q (w 0x17040f74a8d8e5a 0x133c29a41ef8b8e 0x1f7c1fd871c951f 0x29de53b87669523) (w 0x2a4e03b807113d5 0x2a563c884450e61 0xd224efc9df0d35 0x145c2984a978cce)) (q (w 0x27be2bc89ee9533 0xd1a54dc6a3096d 0xbf41a44a9d85fa 0x2a862ba85d6953f) (w 0x4b2527c101149d 0xcce23084b10666 0x1dc03680710ce5 0x10ec49c831888c3))) (q (q (w 0x35403b81448ce7 0x2a1c51e4939891e 0x241449c800b072e 0x67c0ce848f022e) (w 0x24e62218784872f 0x1d743968a770ec5 0x1de251ec6ef0ec2 0x2a8253bc761050a)) (q (w 0xa143bd4a87891e 0x123c32b4aa18ec6 0x1cec22487e08caf 0x170429e4a899512) (w 0x97a551c5d10b96 0x2a960898141008a 0x17442e585c71399 0x1ddc142875e939b)))) (q (q (q (w 0x50451d825c954f 0x2aa62b585d69477 0x1dfc25c8a210a11 0x1a0c21382f705fa) (w 0x12741c3868f0f02 0x1cbc0a5844503de 0xfbc45f80ef020a 0x124455087790eea)) (q (w 0x22d42ea84850916 0x17442e385c10e22 0x22d64f78aa70476 0x1d7403c849106bd) (w 0xb6415c82f71282 0x1a0c06f83cf084e 0x1a6c34786050cf2 0x273424e838b0712))) (q (q (w 0x171c2e083ef151a 0x1d9411285d10b96 0x8ec38780bd0e8e 0x41407789ef154e) (w 0x2294006898314ee 0x43c45a82850226 0x22d414289d0939b 0x16d24e6c9cd1542)) (q (w 0x1db41398a21840e 0x1cb44e6843d088e 0xa144c1810514ee 0x19a245ac8bf116a) (w 0x260e2e885cb0b82 0x23324e6caa51475 0xafc4e248b5916a 0x1bbc14286f0938b)))))) (q (q (q (q (q (w 0x22d60ec88b49477 0x29de17f82f91299 0xa4a546c27504b5 0x2922552c23b03b2) (w 0x9bc12e4aab8226 0x9c445f828e955b 0xcdc02c4aaf820a 0xcaa092c1250252)) (q (w 0x15244df432b833e 0x26fe05e82e8866f 0x22d645a826f0521 0x1512459ca891165) (w 0x225c0558a898ae6 0x2ace2168a849563 0xada4ebc9d71421 0x7321bdc37b0702))) (q (q (w 0x290455ac019003e 0x216c4348468956f 0xcbe1e18467065e 0x6a255cc2b50709) (w 0xa3255dc1cd008a 0x254440e4abd84e6 0x16da40ec2b3055a 0x2512197c5b3065e)) (q (w 0x168c5054abf88fe 0x2b0634e88be9417 0x156c186c56d0619 0x2b0e28b85b28ab7) (w 0x109a2adc4e70ab5 0x65c27b4ac585fa 0x1aee1f886ba958f 0x227c3f585dd0ff9)))) (q (q (q (w 0x2b262ea89e4913f 0x163e14180f90b1d 0x1c4a565c23b01cd 0x1e0a566c79907e2) (w 0x1c42567c3f10af6 0x2b3e1408acf0af6 0x1e0e3c183f10e21 0x15b41408acf1195)) (q (w 0x2b462428844959f 0x2b4415b83c31319 0x1dcc2428927095e 0x26364f78776924f) (w 0xf9c493877b07de 0xfbc140898c924f 0xa0449381630ef6 0x249c3c1898c924f))) (q (q (w 0x1e0e56782810e22 0x28320e2c1c50525 0xfc438f4927846e 0xfbc3f4498d87da) (w 0x1c6a506c98d0e4e 0x1f54568c7cd07f6 0x8042be4ad3941a 0x2b560eb81ca8afb)) (q (w 0x87256bc185039d 0xfbc3914ad9830a 0xfbc3f34adb8fca 0x1140e44add8e4a) (w 0x249e273892695bf 0x2b622dcc52b0b71 0x2b3c3c1888d03fa 0x15f2570c783045e))))) (q (q (q (q (w 0x1d7c34c89b501ae 0x1d8c1fd83ef0ed6 0x1e0c570870f13a2 0xa0c12183e7159e) (w 0x2b2c104828e81af 0xf9c3aa815b018e 0x7fc10f457d8476 0x56c1f380c71596)) (q (w 0x164c43546998476 0x1dec104820b1596 0x56c14783e70d32 0xbd401746998476) (w 0x82c56580ed10d6 0x8ec1f3877b0412 0x31c1048aca85eb 0x1a642ea8a6905ea))) (q (q (w 0x56c147829303ae 0xa0414183e70afa 0xba17ac0d70476 0x228c0eb857d85de) (w 0x8ec53484b30526 0xbd44e8815d090a 0x35e06b828307ce 0x211217acadf0399)) (q (w 0xa3234cc2b10822 0x1c44544783845e 0x43c0f5825c90d7 0x44c0ce825e9153) (w 0xa340e1825e936b 0xcae195865c9597 0x414466814702be 0x191c5268acb022e)))) (q (q (q (w 0x22a44da800b10aa 0x1976412824304de 0xcae12181170655 0x22a61f3859515a5) (w 0x26d409e828910d5 0x4cc45f49b58226 0x191c526832a9597 0x51408788830016)) (q (w 0x51c0aa815f1596 0x26d432e88250486 0xcac0c288b48657 0x2c52688a68657) (w 0x97c0ce8a408cbb 0x139c2ca49b584ba 0x20ae228882a8b2b 0x1bc2565c9170965))) (q (q (w 0x148c4114acf83ba 0x30c06288629047 0x12ee15284ba95bf 0xf92151c2a3141d) (w 0x15e41fc43d787ae 0xfe62b889ec87cb 0x296a487c48d121d 0x5944e049ed8916)) (q (w 0xb3e24882ce82cb 0x15724c6c98d15a1 0x31c56f455d8542 0x20e62478838941f) (w 0x25724d0c5571341 0x122c52c495d8916 0x566062815894b3 0x121a43cc48b10f1))))))) (q (q (q (q (q (q (w 0xbac32c44878ad2 0x196624888d485d7 0x2b1a25ec1770979 0x18844a248d58b42) (w 0x241e14d8906928b 0x1b0a368c59d0da1 0x130c2a646c3891a 0xc1614c83048a9b)) (q (w 0xaaa4aac48d12a9 0xa7c51b42ab920a 0x28de0a68a7a920b 0x8c235dc5690d75) (w 0x167c49e423188fa 0x266e2ce899a927b 0x135252dc56d1345 0x176c326447988f2))) (q (q (w 0x19362488a4489ab 0x163a521c4891485 0x159c405458f8b46 0x141402683169017) (w 0x15dc0fa43178a06 0x15de244893483eb 0x121a49ac57914a1 0x7dc558447588ea)) (q (w 0x121e29188d483ef 0x266a46ac47b1279 0x1f4326493d8bb6 0x12c217831a8c9b) (w 0x10be00c89e08637 0x149a4cdc2811461 0x17442e0814702c6 0x1cba293c28101ae)))) (q (q (q (w 0x53c0a687111382 0x35c2e885c10942 0x1d5403686f10a4e 0x175a4e0c2810506) (w 0x2786242899b9336 0x1a3c14089c10ef6 0x1de413e89389383 0x1cbc0eb895d0522)) (q (w 0x24e60a7814b0de2 0x75c37882791431 0x1c4411d8293051e 0x1dec24c84a11272) (w 0x1a3c29389c113c2 0x1d5406b85d10b82 0x1d5249cc2810506 0x248c140828303b2))) (q (q (w 0x24ae242892a9383 0x9e405a81010249 0xe244a040b5800e 0x17c15f834a824b) (w 0x22ba4f0c5d10b9e 0xaec16982e109c2 0x1e0409282d5005a 0x3e43bf8959084e)) (q (w 0x171c2e08a37088a 0x1df43a480d70ba2 0x56c38881470d06 0x55439781630ef6) (w 0xf2419c85270d26 0x27040af86f113c2 0x1449c86670502 0x122c4cd41258126))))) (q (q (q (q (w 0x496121812514d6 0xa0c3aa818711a1 0x4544f5899b8502 0x1d5412181251526) (w 0x3624f5c2810506 0x56c4f581451336 0x49454989c10792 0x122c14082830eaa)) (q (w 0x29dc21341258486 0x1de422280f912b2 0x17442e385c1024a 0x1a0c3be874901ae) (w 0x1cbc0b1877b028e 0x57c37889e102aa 0x24e433382811382 0x12e44b982d2824b))) (q (q (w 0x1e04457c8af0ae6 0x5543978a370efe 0x138416a83c90672 0xb4293869305c2) (w 0x49415d815f0de2 0x1c440b1877b01ae 0xb0c14089c102b6 0x172c09282a70576)) (q (w 0x1dc406b85d10b9e 0x24e433c86670e92 0xa0446581258502 0x4943bb848f0bae) (w 0x133c0e641258502 0xb0e00189c6854f 0x1dd4170c4911359 0xa043c08281024a)))) (q (q (q (w 0xa0c4688754824b 0x58c51945278502 0x1d540ec892302be 0x232e09282810506) (w 0xd8449cca8f06b9 0x1dd4248812512e7 0x76429382811196 0x149e14082830eaa)) (q (w 0x1dec465c1631245 0x4942938a2d03b2 0x49614082830eaa 0x17442e385c11065) (w 0x1d7424889d88503 0x20ce11785968a4f 0x266e3e483670e11 0x270637583670e6d))) (q (q (w 0x271e280804d0351 0x7224f5c8930249 0x33c0f34a199576 0x28f4074895883cf) (w 0x1d8439680f9088a 0x122c0a3815f02aa 0x20940a2813d0ec6 0xa0c06b85c70b82)) (q (w 0x276409b892292b3 0x27ae09289eb12b2 0x28b60fe857b043d 0x4bc092822f051a) (w 0x49411782929467 0x4924f5c9eb1466 0x185c3b44a3393b2 0x27ac2488283024a)))))) (q (q (q (q (q (w 0x28b230bc1251126 0x8bc491828d026a 0x1da230bc617024a 0x1244ea48938506) (w 0x2426242890893d7 0x692516c1030281 0x14142818a37809a 0x223c51b83408a07)) (q (w 0x12442458a3c8a0b 0x25ae0aa896a946f 0x244251ec22f051d 0x4cc4ac4a4582aa) (w 0x28cc24881370272 0x12e451b495993e6 0x1d840f4854301f2 0x4942bd848b1126))) (q (q (w 0x185c0ee86ef029a 0x26b414187630e5a 0x174426a85490ed2 0x77437785c704d2) (w 0xa0c30b872d0ec6 0x256444d40d781ae 0x2744141861701ae 0x35e092822f0506)) (q (w 0x35c141c22f1489 0x1e447d40d7824a 0x13562228846824b 0x87a423c20b0b21) (w 0x224e2b885910402 0x137a44dc57b1495 0xbf427d495994fe 0x35c0ec861693a3)))) (q (q (q (w 0x171c2e084d481af 0x9bc44644d58ba2 0x28ce1fd8aa28c2f 0x16aa51bc23b0c2d) (w 0xd9c403485190a2 0x201e2e885cb0b82 0xd72508c07b1421 0x972525c1cd099e)) (q (w 0x145c4e54a518146 0x1d0422387dc9397 0x1ec474835e94d7 0x2b412e48e98baa) (w 0x67c53840ad8232 0xf4029812294f7 0x17442e0896894ff 0x2a3e0f2821e92d3))) (q (q (w 0xcdc2d54a938af6 0x1b4c551c425066f 0x166c37285f70d16 0x15d424685d69563) (w 0x296e2738a5a8aeb 0xdfe226844b06fd 0x126a225c07d1495 0x126e03082fd0b1a)) (q (w 0x163601d80d70ead 0x23c255dc4e71345 0x35c2d081970a46 0x1e2c222849a91e3) (w 0x1cc43c8878f0de6 0x94224dc6dd0f2a 0xa143b74ac78b42 0xdf415b4ad181ae))))) (q (q (q (q (w 0x2b7e13985b286fb 0x203a570c0610f89 0x1f9c39285dd07f6 0x12ec4d14ae38dba) (w 0x5340a586e895cb 0x4a4020805895cf 0x17744084059825a 0x6c0d481ca8253)) (q (w 0x148454e401b8006 0x1dfc54f8774825b 0x6f43118348953b 0x295e52b86428c47) (w 0x124c3c583670935 0x1bcc0a687950a46 0x57c148449b8e62 0x203606b880c953f))) (q (q (w 0x2b62574c019027d 0x15643f34ad98baa 0x1f9a576c7eb15d7 0x4dc1474aef8aaa) (w 0x80410f820b15e3 0x227a579c2070baa 0x1fa2575caeb15de 0x2bbe2b387e70aaa)) (q (w 0x282576c59b15d9 0x17a40f0838b0162 0x64c0bf818102f6 0x18940de81bf032a) (w 0x2f407c86430dbe 0x1cf4292879100c2 0x1f6412e86ff0e3e 0x56c52287cd0f82)))) (q (q (q (w 0x1244245813302be 0x1f8c3d486dd091e 0x2a843b182010e9a 0xa3c579877b15de) (w 0x82c103828d03a2 0x2c624587d88143 0x2bac050474d95da 0x20ec41340a18e9a)) (q (w 0x131c402474d8ac2 0x145c48082b709da 0x15862b0883b0e9a 0x1f4a315c62b0d81) (w 0x22c01746c18ad2 0x148c3e1408b85de 0x22d43c547e38a4a 0x1b456a480581ae))) (q (q (w 0x22462b98890904f 0xd72418c15d1061 0x12141b58079058e 0x168c4258426858f) (w 0x12140b1814086d7 0x2b5618787bc9097 0x20fa4e6c9cd027d 0x12e43604aeb8212)) (q (w 0x2bbe036814095db 0x253a492c1031249 0x183424a494f89ce 0x18362738a74892b) (w 0x141a4fec9fd0c85 0x12ca28cc5190612 0xdea1bac48306ea 0x2bce25984af08ba)))))))) (q (q (q (q (q (q (q (w 0x17dc49f86d3066d 0x13cc21343378886 0x214421244f38b5a 0x151c2a183870a92) (w 0x2a8a2e6c5cd0b7e 0x248a428c6d50d0a 0x8ec4a541d783ae 0xb6c1d9854c927f)) (q (w 0x127c09085ab0646 0x486224849d0b5a 0x14d216dc4711359 0x7644914a4b9496) (w 0x1ce257ac1471547 0x2b4c0944af782ca 0x1f3436e87d51042 0x1f2c49985cc95f3))) (q (q (w 0x15cc3e886130972 0x9a417087bd0a42 0x5543e687390892 0x1e342ce892302c6) (w 0x1b1a2e6c1d90fa6 0x8f42c98545115a 0xd9c57c856b0aaa 0x1f3437d82e10f7a)) (q (w 0x248c0b1815f02b6 0x214a2c9c78d01ae 0x24cc3de885106ce 0x175c30984910f96) (w 0x9a422485db0b3a 0xd9c57c46c78e72 0x16742c948538f9a 0x1f4c0ec878d0b9a)))) (q (q (q (w 0x7ec146459395ea 0xa3a57cc1d90b9b 0x2bf60fe8afb83f6 0x164c57cc1fd15f1) (w 0x210c36981208b27 0x2bfe31e86370c12 0x231a57ec14715f9 0x5417948c78a92)) (q (w 0x80c10480e701ca 0xbce0c68584802b 0x282a13fc27f0eb5 0x102c2574a0b888a) (w 0x15442da4b018d6a 0x25f611d897c8aa3 0xa322dcc5b90961 0x26b43e94b039442))) (q (q (w 0x16d42ac87d2960b 0x2c1e2c987d704f6 0x128c3e885491585 0x214c38d83670a42) (w 0x2a7c0a3815b0df6 0x1f2c2d1827b0522 0x1f34248848b0f7a 0x10f43ea877701ae)) (q (w 0x1f5c5828b0703b2 0x162a251c78d0b26 0x2c1c0ec84a3094e 0x156c2c987d7160a) (w 0x17ca251c5930fae 0x129e06b85a3088a 0x16a22c5c4b91575 0x164e44783530a16))))) (q (q (q (q (w 0x14cc4568335056d 0x214e25b84868b53 0x268a2c9c4b90b25 0x223e25c85050a52) (w 0x8a6114817f0425 0x75437d4abb8bce 0x26942d484b0960b 0x6040bf88c2960f)) (q (w 0x20d2584c193032a 0xb843de48358906 0x8409e42e18a4a 0x24cc169801d02aa) (w 0x184c17384df0922 0xb4e07784b9135a 0x179c131850f0b59 0x3ec0aa85df0522))) (q (q (w 0x1f2c499844301fa 0x16743a587cf0f42 0xb4c3e8820d0bb6 0x1ce2173c1d10f9a) (w 0x98c134829102aa 0x5fc45e82e704a2 0x7040e8817d0302 0xb842ce80d7037a)) (q (w 0x1ce4569896c85cf 0x1b740a3815502b6 0x126226fc7cd0bb6 0xcdc19f894107ee) (w 0x9342d581df0a96 0x1b5442686e51086 0x35c2ed859d0dbe 0x91c55d43378886)))) (q (q (q (w 0x3ec2ef833704ce 0x122c3de87cb00ca 0xdc0a085d50922 0x1d2c3e787a101de) (w 0x167417086430c6a 0x35c3e685db0dba 0xe4461433780b6 0x1f2c0c0817f12ae)) (q (w 0x1ce40e8895d0372 0x98c13482670522 0x16c19b825304a2 0x1d2c3e787a105ce) (w 0x1b5442686e50d16 0xb8432186250dbe 0x1f342ed86dd0b3a 0xe34211426781ae))) (q (q (w 0x141c2f382f70cde 0x16b42d5850b0a96 0x122c3e5844301f6 0x92c1248229135a) (w 0x1b94345874b0f9e 0x190c31a86df0daa 0x176c36e859d05c2 0x64c0c880d70f9a)) (q (w 0x16b2114c1970fa2 0x1a2c221895714aa 0x176c36f86d50dca 0x1ac58288c28493) (w 0x10c088883f001a 0x1f3c3d0813f0286 0x9243e5848b0e96 0xa4c11282170172)))))) (q (q (q (q (q (w 0x203458481bf03a2 0x18943a587cf0f42 0x167417086430c6a 0x35c3e685db0dba) (w 0x1f440c981950322 0x22f4447424b832e 0x1ddc12582630522 0x1e340cb87d10fae)) (q (w 0x1c6a125c4a30ebe 0x85c41f822b018a 0x50405c80a3022a 0x922173c48b0286) (w 0xa3a124c59d01ae 0xcde13182450b92 0x6dc17387cb0492 0x1f44114824b00b6))) (q (q (w 0x137c1338191032e 0x35c17086430c6a 0x1674251875f0eee 0x1f342ed86dd0f1a) (w 0x1f4c41087d50fae 0x55430989328453 0xb9e11e828e84cf 0x834499838d84f2)) (q (w 0xb9a133c56b04ce 0x98c134873902aa 0x167436f884d04a2 0x9a409043f781ae) (w 0x1e840a381550e72 0x1b5437288430c12 0x35c2ed859d0dbe 0x92430987ca8243)))) (q (q (q (w 0x6dc19b82e10ad6 0x65c3e881210496 0x18d413383f70322 0x16743bb80d70c86) (w 0x1f342ed86dd0f1a 0xb84114857f0fae 0xb9a090c4a30ebe 0x99c3c641b784c6)) (q (w 0x176c57f42498452 0x93c0ef86c68497 0x1bec39c82690496 0x1e840a3815f02aa) (w 0xc32125c59d01ae 0x16ac2a4826789ce 0x16c0e881bc861b 0x1f2c39c895d1246))) (q (q (w 0x1b4c18684430892 0x94431d86370be2 0xb842ed859d01ae 0x1a0c4ab42e18ebe) (w 0x122c36982f70f96 0x2bb44d585930a12 0xb840c881970fa2 0x1ddc2ed859d0ebe)) (q (w 0x484124824b036e 0x1f5c251878d0ad6 0x8a42bf87cd0dba 0x148c0cb83d28243) (w 0x4843e941b781ae 0x8a645e85d68243 0x2112090c6f70241 0x4843e94249881e))))) (q (q (q (q (w 0x1f4428b85048243 0x484251875f0a46 0x150c46384d88497 0x1d32170c5730972) (w 0x16cc232846709d2 0x1f443de85170b6e 0xc363d185230a4a 0x1f2c27c845911f9)) (q (w 0x165a19bc0fd007a 0x24ca1e9c217044a 0x4f40a281550916 0xfde02d80ef0172) (w 0x6e40e081d107a6 0xf4e06b8197158e 0xa32232c24b0fa5 0x77c06544d9844a))) (q (q (w 0xf4c3e884b90ae6 0x18d436f884d0c4a 0xf4e2ee80d70c86 0xfdc0df81d10b2d) (w 0x20341098219044a 0x190c31a862507a6 0x24ca1e9c0d70bba 0x250c48043f7841a)) (q (w 0x121c28585b708ce 0xcdc2f486a1096e 0x9443e883f704fa 0x7841088b0905c2) (w 0x1d2c3e787a103be 0x5f42b980d70f46 0x12e447343f78302 0x9343e8819109bf)))) (q (q (q (w 0x21341e983f7036e 0x1b8440186df0d5a 0x11943e985dd01ae 0x128c3af87770f1a) (w 0x1f5441086dd0242 0x26841be41b78f9a 0x1bec28b853305da 0xdf60e887a303a6)) (q (w 0x1944c882c50f79 0x2622006c75f001a 0x230c019806315aa 0x7040dc837d001a) (w 0x35c3a587cf0f42 0x128c3af87770f1a 0x146c0ef83bb056e 0x363d184b90242))) (q (q (w 0x168c3e588bd0c25 0x156c0db878d06fb 0x64c0dc41b78242 0xa3a1e9c0d70362) (w 0xd621fbc22511f2 0xc240d28045098e 0x1224234851909da 0xf0c2b0874d1076)) (q (w 0x1ef428b85b70b66 0x1494125830d0fa2 0x128c3af87a30a46 0x92e0db82630242) (w 0x230c3e580390851 0xe1c2c2818d001a 0x12e42a185470a92 0x1a2c3a587cf0f42))))))) (q (q (q (q (q (q (w 0x77c37088030dca 0x18d410b800f0372 0x128c3af81c10eee 0x1e3406b86430c4a) (w 0x230c2a482f2801b 0x13ec28580390b66 0x2324060418d890e 0x150c35085490bfe)) (q (w 0x1f440c684b5096e 0x136410b800f001a 0x9140e081b903a2 0x1e840ef81e1048e) (w 0x1ab4131874b0f9e 0x1b8440186350dbe 0x190c31283d3117a 0x1f4c06b87d50bba))) (q (q (w 0x1f340db88210496 0x1ddc251875f0dba 0x84a006c1210f1a 0x98c3bb800d07ee) (w 0x92c3218635036e 0x1f343ea85dd1042 0x363c680d70dba 0x13e4243803912cd)) (q (w 0x35c0d881b31046 0x13ec18f8514801f 0x191435b84b7090e 0x1f4400785e70bda) (w 0x784122821105c2 0x1d2c3e787a103be 0x5fc0c0817d0b4a 0x3062b982d28073)))) (q (q (q (w 0xf42f586b70a29 0x169424384fb063e 0x3d419b8738831b 0x17ac54d818c8363) (w 0x1e8410a8097001e 0x98c0d880d70e96 0x9944a58738801f 0x3c4136409784c6)) (q (w 0x179c30785df0c82 0x894115871b012e 0x3043e881b1001e 0x1d2c3e787a112ea) (w 0x1b7c35682630b4a 0x35c32186350c4a 0x65c26f87d0801f 0x1ab401c800f0322))) (q (q (w 0x200c32186250dbe 0x6040be80d70dc2 0x92c00687d302fe 0x1e343ea88210bba) (w 0x484251875f0eee 0x156c0db87cd0dba 0x363c6837d0242 0x12c2007c5170a65)) (q (w 0x107201cc1610706 0xef42d4409782e2 0x3437b87d28183 0x58642d84ae8243) (w 0x290a0c6c4b912b1 0x6c628488e30092 0x9320dbc57112c5 0xbd455b41b9832e))))) (q (q (q (q (w 0x9160c2889b043a 0x91e10382030b65 0x87c21583b90f5d 0x92e0f485590a8a) (w 0xd22126c43d101d 0x7a4065426d80c2 0x872169c57b0972 0x23da170c1fd0406)) (q (w 0xbce29285a305fa 0x65c4118639158d 0x7f400a821a861b 0x24441178120802b) (w 0x1fcc29087c48437 0x16642cd87da863f 0xd66286894c866f 0x1f1a1bec5650ff1))) (q (q (w 0x127424f83ed06ce 0x110c2cd85aa877b 0xfde2cd87dc87a7 0xba220ec5990fe5) (w 0x10ae15d83eb06ca 0x253a232c5250f81 0xfb438344698402 0x26ea1dec3bd093a)) (q (w 0x26ea243c7431382 0x121c22487fd1336 0x67c2d843bd877a 0x128e137825a890f) (w 0x1fea263c4490e81 0x16643f243f787ee 0x137e070821489b3 0x128422183670f7d)))) (q (q (q (w 0x14943e244ed893a 0x14161fb803b101e 0x1fca283c5d51365 0x167c3f245158b3e) (w 0xfce28083f28a37 0x110c37e454b809a 0x2742ef45618e12 0x18c19f84270846)) (q (w 0x162c3ca457180ca 0x3e439b457f8baa 0x16743f045858f7e 0x130c25f85828b17) (w 0x160e4118702897f 0xa96152829f09ad 0x1f722c9c1ed0d3d 0x42c57545978a2a))) (q (q (w 0x17261f6868c8b53 0x49e22a80b7024d 0x1e6222ac5a30b15 0x1e6c3c788730b92) (w 0x172646987f48b17 0x177e248848b0f7d 0x17e22f5c4eb0471 0x181c07f45e38bc6)) (q (w 0x1de204ec09d0bca 0xdf43e940ff8916 0x1f842cf87f686fb 0x7b412e4337866e) (w 0x17e608189648bcb 0x150a2fec17f0bf9 0x253a2ffc5d503f6 0x3f42f446078aaa)))))) (q (q (q (q (q (w 0x183e25c83168c13 0x17ae27385d50bd5 0x2532304c0fb0c11 0xd944a6461386c6) (w 0x108c031806506c6 0x8e21a3c34d068e 0x10262f582398812 0x1fca2f5c15b051d)) (q (w 0x26f231cc7970b42 0x9c449f463b84e6 0x18241c484288c83 0xfb42708231065a) (w 0x342ad87f91346 0x1d443d885d5091e 0x12ec2d282fd0f2e 0x1b8433e85f70d8a))) (q (q (w 0x1a842e9866b0d0a 0x13ec25b864f0d7a 0xec3cb819705fa 0x18e436f86ad0fe6) (w 0x5fc03281c0865b 0x255c28785ed0c12 0x1a84351832d0ff6 0xbf417984fb096e)) (q (w 0x1d443d887ef0f02 0xec3f98797032e 0x189436f86ad0d0a 0x1f72032c6390c86) (w 0x1f8c03281c18916 0x1fe2032c03b0f8a 0x19436085670472 0x16b2032c7810976)))) (q (q (q (w 0x98c15d82bf06b2 0x18ec4de83470ff6 0x3dc247815b0fa6 0x1b4c342866b084e) (w 0x17dc36f85d311aa 0xec28a82fd088a 0x1d043f987510fde 0x1b020e0c1c10c82)) (q (w 0x1f1403281c1091e 0x1f9c01d87e30f02 0x1fdc2ad87f480cb 0x1eec204889e8383) (w 0x156c3fc42398bb6 0x19425d85dd0472 0x56c1c840658fce 0x1e642d087f48473))) (q (q (w 0xcb6245881a85e7 0xd1e3fa859f0fbd 0x150a1acc2410c0d 0x10262ea81fd0416) (w 0x1ff43a18a350fbd 0x1be2214c7990fea 0x160a041c0830686 0xf2c4e08083029a)) (q (w 0x10a41f6849b0932 0x22cc1de8545070e 0x18940b281fd0416 0x190c347867d109a) (w 0x206c2fb86e10dbe 0x123c245800d1042 0x7440ee87e30baa 0x8e401d828f0526))))) (q (q (q (q (w 0x20e11d806506b2 0x20a1dec59d0f29 0xd6444f408382b6 0x20e11c80650106) (w 0x8e62d085990f35 0xd663b785a10efd 0x164a1c2c3850d9d 0x20c032842984de)) (q (w 0x20e13789bc80cb 0x27f4058c0f90161 0x1fa4131873d0ace 0x27741488165113e) (w 0xc3225bc7910ef6 0xa3c39e82630162 0x1bfc11d816500c2 0xe4425b81d103ba))) (q (q (w 0x56c3c881970b42 0x1f943e0803b0fc6 0x1960ad808300ca 0x2c62ac824b0b69) (w 0x2652125c5d506fa 0x132420444b782da 0x14562ea8a7505c2 0x8d42c1c15b0525)) (q (w 0x31c00a45ed80ca 0x8d42f684b70512 0x19411a85eb00ca 0x1960ad8082802b) (w 0x56c45a8ad10b19 0xa3c0fe821e8107 0x8ec2ea815b018e 0x5600a80830bdb)))) (q (q (q (w 0x3e436f88510e09 0x1bf422a85690bb6 0x1bcc37887090dd6 0x223c3a046078baa) (w 0x253c40f463b8baa 0x19164a7889e8c83 0x11541fb857f0b15 0x18ec0a686450be6)) (q (w 0x190445984ef06ce 0x2ac43e2457f801a 0x177c3e485850bb6 0x1754303857f0f16) (w 0x15fe00686411166 0x15fc292888f0f89 0x1f9a2bfc03b0baa 0x3e432285d51562))) (q (w 0x1cf43f587d90a4a 0x19042bf87c10f22 0x59410581fd1166 0x123c245800d13e6) (w 0x98c041803b002a 0x3614984b7051e 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(6,37222907369406776789221461365496160350),(7,139103993200816),(11,13355909257),(13,8633913992795529732231),(18,119309226336310),(19,3122240455364105195389349438561857214248787978),(24,16711811248),(28,123709958094993),(29,95663820357678),(44,66498447197151379519078544),(50,1532057),(58,1112517215092334734),(65,819750799961473087),(69,114908562792582),(70,458091013175300982749267083404),(71,74357941011906633402073300),(75,1013431976714690705),(78,205517995937372217347250667526),(80,1103505068974784608),(86,8191340768108727459987),(88,626472017782430758993309139127),(90,87971467518096),(96,995414828620726448),(101,1139545961964257458),(102,15570960529),(107,516155),(112,2892087),(113,1112498521180070030),(116,129204293885998),(127,122607761047606),(144,117660227911766),(146,122059683864711),(147,66196547657538609962229900),(148,20273181399469107224385239513685278752),(150,100949253964441708053258310),(172,122056059527303),(176,76472860125376342553804960),(178,1286297),(189,1819509227992186914),(197,100067437764751),(198,74357904082383091088539782),(199,1761399),(204,896305464738879200474060775435),(205,10994736874783114616842),(216,71032730817082912136511627),(219,136905506963639),(220,777463220856599546766528233519),(224,128651182932074),(226,828758549912092815),(235,11745362065),(241,168229171781650),(243,135252279746707),(247,240187873930756292923244126234),(249,1094477526137757862),(250,133603012305043),(251,1099011912359174291),(262,1990875),(269,963872585577373782),(273,1094477526070509718),(276,1818710),(278,693282995252667918627511648273),(280,6937411064062484277705970576605191),(284,138550948356203),(290,9076671883760161390767),(291,16980476089),(292,75263934305755116376440992),(293,626472621507430256668948488311),(294,36722519834080605358813950987358158880),(307,2040052),(310,826977195171021643198180483089),(315,1139544860908806301),(319,139104530170013),(320,309517654397539365418002808861),(321,1499293),(323,1751934893556154414),(330,103366442352785),(337,116009685147786),(338,16510681283),(339,1049448126396883086),(341,8191340771957957787802),(352,1468216364308684806),(353,981886983818403975),(355,8301989710103244718215),(356,1794231),(359,13960339591),(360,120409141239978),(361,139104530292919),(365,1990751),(368,135252615291046),(371,16711647392),(372,2596440612436383308479007469862934),(373,9335052420275641114825),(374,15839338672),(377,1117021362931589240),(378,96768768655499),(386,262473514573395310948597170186),(387,1139531116141191322),(390,264937908971150433195214979086),(392,139104597278899),(393,8670969628123867496587),(395,8707921672962785788108),(396,1053955576194228362),(397,1053963822531436699),(399,133056612122735),(402,128452353245149422426865676),(403,579423041812259353445935464586),(405,56523739179593322934091839),(406,128657827250299),(407,9335115465721481019580),(409,68010268631032906560807060),(411,138554170359931),(414,1121529913650372809),(416,133606502392010),(419,1117021365079072888),(423,123707608768654),(425,1121530463943221474),(426,9187537022178238865602),(428,1053944579600900150),(437,1906774311216278323433512003518490),(438,999913480378695855),(439,123708951314630),(442,1013428677307007121),(445,1013426478418247825),(446,136355683942519),(447,1013431426891784386),(450,623992510520577284137031368848),(454,16711418013),(455,1522266157712302098),(456,16979853465),(458,8191345281055881117843),(459,986406528444915883),(462,981902380739747986),(463,1089988771796639890),(464,4990071992580751785762063203352722),(465,1089990970954113170),(474,126034796753829742013726740),(477,1108019114164265138),(478,1053944575775694954),(489,114852675792886372848328764),(490,136905506881737),(491,119861331779735),(492,9113587888804125139090),(495,1139539912905294018),(496,16979796001),(498,127558517186767),(505,1067466375008968842),(507,138554707230843),(508,139104932921527),(510,1013430876867412128),(511,1121515618656944322),(515,1121531561642729656),(516,133605831205053),(519,1121520016837673154),(520,1013429226861772953),(522,8302030249098034610370),(524,1117015867454570648),(526,133056611459195),(532,133606367781038),(533,316948316947796188837672386582),(535,9076798001593969664135),(537,73148203431966121018425546),(539,118761685901459),(549,8597182651829029568687),(554,138553095839803),(557,1139540463198052540),(560,96217066496016),(562,1008919573678522415),(563,1139532215182966941),(564,16711614643),(565,1135030266232520860),(566,9335110969269954388122),(567,8154442781860312883387),(570,12618009843415447429145),(571,2596420805395754710868862205214752),(572,2474746153001084556514479980462106),(579,129205167055002),(586,32947139744644018567708706),(589,38884340952089902338810253204984905775),(593,12550815914),(595,21270041529268013425878011383342432285),(596,1058449279075868826),(603,12349284497),(605,16242262243),(606,3652653506969536118790),(607,13872528070710259392600),(611,1089956880120029277),(613,611612807637960118602997235872),(618,240187873930720264126225162266),(620,1053965466496622688),(623,106692057291846387035947030),(626,197919140020264),(629,74357498213482722636710082),(630,58490453889899880895847191819340480529),(633,4237612559786820511574042027233526084966637594),(638,8744815164407733076134),(639,842273196279382070),(641,1062978719843827886),(642,23021349474891198272514183013320860211631880650784),(643,1004403884255756423),(649,1639370194860736556),(650,76171292807306381884842160),(652,129206509478058),(653,1053965466362183771),(659,100616991522862),(670,21270102396309607517792518952217673760),(671,16980467932),(677,130305953980587),(678,4427745545031283966018),(679,204517485224020),(680,1139547611231649980),(681,8265136760399987286172),(685,2072825),(686,121510599155912),(688,9298140877039728304144),(696,4337965912182658489893314112924264584725151759),(698,16309215439),(699,1058466322915647686),(702,114908629901446),(704,129207784661197),(705,12349472921),(710,102266259095598),(711,21270041529267106657726320818088435741),(713,1094503364929478830),(714,136905708208312),(715,133056612221051),(723,4237315833064344102634289852899956437501411394),(724,7896048723000072126550),(728,12550750362),(732,626471412655433664724085383328),(740,9150639005139001606187),(742,12617932976),(745,128150859795137595272052798),(752,9113677978392549589131),(753,9998432544218889142278),(754,133603280773274),(755,1747451633954258978),(756,14942159955973048975366),(757,12617973913),(758,14966775961),(759,3449143),(760,3481903),(761,21270122678717397780733520955170078752),(762,3547451),(763,124826313791197365041610814),(764,707149264204210315),(765,3547409),(766,259997634051999093893340913698),(767,1099011914909606073),(768,3449113),(769,3514649),(770,3547417),(772,122407096840672632358789126),(773,3547421),(774,138555177124016),(775,8966180598542149206220),(776,1801474489457229870),(777,136129065503738978077645951747797083570182),(778,128452205653182433972502536),(779,12550865071),(780,11031450212346624032774),(781,3350827),(783,19608344156405100255375249569831239702),(784,122060556427459),(785,18278791686639621810442803507880083470),(786,3547439),(788,14905523218638552064018),(789,3055923),(790,930969599633477182631983898649),(792,14630510679),(794,3547447),(795,3383611),(796,133056611958907),(799,930969599633477189229053665305),(801,130568711434366853621465150),(803,124804368777350),(804,3187015),(805,16617114724944771795730637837180223498),(806,8634058125027579388042),(808,3285319),(809,14942313105852063088706),(810,135255098466502),(811,14429831214),(812,113812742340747),(813,133050705985670),(814,788210208400785486),(815,1116972981198831736),(816,1135035764528775371),(817,262466865186225991416331452422),(818,1053922586415644778),(819,3383631),(820,21270041497080665636292930020198055958),(821,3481935),(822,3514703),(825,70730351788228314701971594),(826,73450951463258936370118850),(827,94905289007684416478355482),(828,3383639),(830,3449175),(831,3514711),(833,3383643),(834,3416411),(837,3514715),(838,309520677191744295699076333600),(843,999912927468404875),(844,8302034742800513499289),(846,128654538793115),(847,1053945679448522926),(851,15570952337),(852,13318846477486608433158),(853,3383659),(854,3416427),(855,3481963),(856,2974031),(858,8302034753247082201248),(860,73148646126798443791212718),(861,316949224343168704206558650393),(864,133055269232695),(865,8634058129426297249996),(868,70730351783723615630491846),(871,1135035764528775372),(872,316950432973840415854866948125),(874,3416445),(875,136905506881749),(877,21270122686147456569133365357963624504),(878,1835103),(879,125733008155908336922640446),(880,126941933975522966097346622),(881,8191345248616529952907),(882,129359785614752224446758974),(883,124806851911818),(891,1990881),(922,15168364745),(941,139104530170044),(961,12617965744),(964,837749804301860922),(1009,128656685785135),(1023,121510599205058),(1024,9076798002144061571143),(1025,3449209),(1026,927841589534507071),(1027,2454429082889389475370765016834065),(1028,21270102396309607517792516752657547296),(1029,40878345185219534017054552869594128406),(1030,2596450522304369832751454587600922),(1031,21270122678717397780733520955706949664),(1032,21270122678717397780733518756146823200),(1033,119311240405195),(1034,1058448728514674830),(1035,999912926259798087),(1036,15839617219),(1037,128657491705979),(1038,138554170417353),(1039,136351656632407),(1040,136353804632183),(1041,91277847263391892245962766),(1042,15100723342),(1043,11745443985),(1044,16712040624),(1045,8302021228151058964634),(1046,1108013066850066607),(1047,9335174032860487762098),(1048,1013431975909335193),(1049,16980041904),(1050,123709555335328),(1051,1818839),(1052,123709487784078),(1053,116562259992770),(1054,999912928475087002),(1056,819733752497750062),(1057,3514721),(1058,1013431976446206112),(1059,1121531562716274872),(1060,1135026965348048954),(1061,15100756110),(1062,3416379),(1063,8043744266731232739423),(1065,13357037043014613557295),(1066,1008886590141939808),(1067,9335065929974340403360),(1068,118211460325578),(1069,1139534415615557826),(1070,119861130412127),(1071,2810167),(1072,3088727),(1073,819735405792378934),(1074,123707340300424),(1075,1107986125593895062),(1076,1139532216458084546),(1077,102816149790859),(1078,2892119),(1079,113811266068650),(1080,14315123807345938333762),(1082,1013429225385042039),(1083,999895335282360459),(1084,120407261913235),(1085,139100771729562),(1086,103366643826827),(1087,1112509517034340494),(1088,78624410157102),(1089,1008891537675518010),(1090,999895334879674507),(1091,999901933358727307),(1092,113811198787734),(1093,1117015865104982112),(1094,12617973935),(1096,16309297359),(1097,1121523862913605782),(1098,2892111),(1099,1094478076094660755),(1100,1139534415615631438),(1102,1139547611231748312),(1103,138555109933185),(1104,1117015865105063990),(1105,972878685320454280),(1106,783706608773414958),(1107,927821796849270862),(1108,74357498204473872100819033),(1109,932347939015483531),(1110,14564270256),(1111,8966176093292985958600),(1112,1053965469784858720),(1113,1135030266030686301),(1114,102816552321087),(1115,999917325313589401),(1116,124524082331790107717861432),(1117,136901815623856),(1118,2023510),(1119,12550873242),(1120,16576872534),(1121,16616688732438838669006218255830958086),(1122,247607956756593337525648572422),(1125,1843376),(1126,12550865056),(1127,8191291231259122057351),(1128,11745411214),(1130,316948317316753594907674402878),(1131,113810192121991),(1132,129207784136843),(1133,9150593955393597546551),(1134,8670969634171181908110),(1135,135804720177248),(1136,8707872122370828664976),(1138,106692426492474327390945336),(1140,9113623928597871190151),(1141,139104597401820),(1142,122057267609739),(1143,139103993151658),(1144,32644945066126123295170586),(1145,16980476124),(1146,16980541660),(1149,999912930219769991),(1151,240187873635572358946872336410),(1152,15839396041),(1153,15570960493),(1154,9335038906177552965786),(1155,30226318708694410943070226),(1156,15100756118),(1157,139104597278907),(1158,93697912764113224678694934),(1159,118211393175694),(1161,12617908381),(1162,114363102478511),(1163,1013429227600052418),(1164,999912930018443339),(1165,1013431426891710658),(1166,930969599633477189228986564633),(1167,129204361674891),(1168,113813011087535),(1169,1441952),(1170,999887088743751819),(1171,16711876791),(1172,74961702850856956909060248),(1173,123705796747406),(1174,1013431976714641568),(1175,12617777297),(1176,117661570195551),(1178,124259244040358),(1179,3186787),(1180,8191291231260799983758),(1181,21270122678717397670044048764036431898),(1182,309517654397566396361548759069),(1184,2028466290842674116885172300431366),(1186,70730351792736862400528588),(1187,1135035764528881872),(1188,120409141239986),(1189,103366442328217),(1190,2028466291749516060052333485178886),(1191,16712106168),(1192,123709286916290),(1193,16443203754),(1194,1108003719725891726),(1195,12765709902292852490266),(1196,9076816015442455085190),(1197,999883239983292558),(1198,120407261945998),(1199,1108020214816850130),(1200,135256239522002),(1204,106389936675052950703570969),(1205,16980050077),(1207,9335110970919423123616),(1208,2596440612436530886939045735743510),(1209,8191286710618138198097),(1210,21270122678717397669908923180881625114),(1211,10738671761),(1212,21270122678717397669908921531949793302),(1213,21270122686145037905733796470563684377),(1214,15101034649),(1215,16309379282),(1216,133052786663440),(1217,240188176162233725026115518486),(1218,37481017396572899777249346),(1219,579423041886100374585972310154),(1220,8670987639222433071242),(1221,74357498213481072832348354),(1222,1008923974476701785),(1223,139103993200841),(1225,2015439),(1226,12349341841),(1227,128654538793103),(1228,247615211787444229074806390802),(1229,9298086833846011830353),(1230,102266258841655),(1231,139098959618193),(1232,1139544312226996437),(1233,1108013066850058414),(1234,1013431976244936864),(1235,12550815901),(1236,15839133801),(1237,2040030),(1238,1990878),(1239,16980345037),(1240,9187491980683265982624),(1242,58639839069350577686372486),(1243,16712106200),(1244,1121531563454824632),(1247,21270041497078852063060029194660741145),(1248,7600761199081552486428),(1249,135255501094951),(1250,2028466291749516073565333873770506),(1251,130305752514731),(1252,1135044011000307920),(1253,139103993299131),(1254,8191228170421394473114),(1255,12617777209),(1256,896305464738879200475201789994),(1257,16510574799),(1258,7158129430352400441490),(1259,1108009764959674503),(1260,1818807),(1261,999887088273989767),(1262,136901010129049),(1263,3936217655110472940055403155513522409217073162),(1264,100948516031621766676881415),(1265,579423041812304392191592726729),(1266,123709958062288),(1267,1062978719844114637),(1268,2040024),(1269,7158129430351393734795),(1270,139102919409821),(1271,215),(1272,9335110974767915237570),(1273,16980050080),(1274,1139547611432943800),(1275,9076892588182737436846),(1276,133606435135689),(1277,15839338695),(1278,21270122678717397669908923731241418778),(1279,138554170351817),(1280,16711647408),(1281,16443211936),(1282,139102986404000),(1283,1108019665061109938),(1284,999912927468372113),(1285,104575662488404121520398365),(1286,1117015863091470423),(1287,84122774093878),(1288,113811266068615),(1289,1053955574717079606),(1290,819740352722198582),(1291,133606435012778),(1292,1053944579198673062),(1293,1058448728716075162),(1294,96218408689806),(1295,940873120095352194018654511133),(1296,139102986404025),(1297,1058448728715903115),(1298,1013431425616593053),(1299,999919527894007995),(1300,103916399575194),(1301,12349472913),(1302,999887088743727243),(1303,103366643761299),(1304,16577380406),(1305,299616551934913566875400273945),(1307,12550791321),(1308,609133602681357529796647903370),(1309,819750799357239312),(1310,12617965728),(1311,2015327),(1312,873796744135131270),(1313,8080606260471344087182),(1314,1507485),(1315,968387731150725259),(1316,102816082509963),(1317,8191291231260800049294),(1318,13893132463),(1319,999917325514940563),(1320,846779546229465235),(1321,76473561110659443088392348),(1323,21270122678717397669908917133366345766),(1324,120410684416142),(1325,136904365752494),(1326,963870386017198219),(1327,9076671883760161308810),(1328,1089992620221554834),(1329,703177750965524787600633831443),(1330,9335065932723119513794),(1331,871548477895258300936769241117),(1332,999895335282352263),(1333,1089990967061094493),(1334,14899691578),(1335,103366643761291),(1336,7158183480145401471146),(1337,1108019114164035762),(1338,138554170474672),(1339,2028466291749516073564784185065478),(1340,106664373141647),(1341,8670843516337842946223),(1342,264948488215860274008162517009),(1343,703177750375228977241928114187),(1344,1108019114768400550),(1345,12550873258),(1346,995415378779332754),(1347,1990871),(1348,134156727763122),(1349,123705327009934),(1350,139100771729578),(1351,1107988325019869334),(1352,9150566928848098377817),(1353,102816686727318),(1354,8264979100320718872634),(1355,124825649582289029129912334),(1356,139103993397424),(1358,55500015417953798553689371923616022542),(1359,12617908369),(1360,1008906383766847551),(1361,1433760),(1362,11745362073),(1363,963870387493060671),(1364,16712098014),(1365,12550791307),(1366,12550815898),(1367,12550668445),(1369,995413179554291858),(1370,96768768532615),(1372,8265100726655300206736),(1374,139100771778736),(1375,579423948580465087757011222722),(1376,1053945129558458539),(1377,139104597401788),(1378,856691383371008017142481805338),(1380,135804787294416),(1381,68010268676079900903882912),(1382,9150422813659485626426),(1383,100067436838928),(1384,102266795712559),(1385,1117015867252736089),(1387,100617059385486),(1388,1004403884255756463),(1389,8634085116382599127127),(1390,1089994265327247447),(1391,139104597409979),(1392,1089984362675576847),(1393,40213690508615571774412528589986054176),(1394,9076888084033354252462),(1395,684626314707345437),(1396,999887088542408839),(1399,999895335282360465),(1400,122608164470935),(1401,68010268680575800996765841),(1402,1433633),(1403,117658012532764),(1404,1466543),(1405,12617932960),(1406,1466401),(1408,9187491980684071288992),(1409,139102986404016),(1411,68010268685087099487387808),(1412,2028404386284037923464322595741730)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2095307,get4 s2095307 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2095307 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x212200ac3670e09 0x56c006445588aa 0x1e5c2ce87fa801b 0x19411d800c8aff) (w 0x8042d9400d8bda 0x5b449145858a2e 0x1754058458b83ba 0x36248800c8163)) (q (w 0x177e3ee85a30f2d 0x17b63bc85a30edd 0x181e38c83fb0f8d 0x1e6231dc59f1589) (w 0xfec374464187f6 0x127c30383670e0e 0x92c1264645893a 0x156c2da85df15a6))) (q (q (w 0x4dc10f820103ca 0x8bc13d80b1051e 0x124c0da800d0baa 0x126a058c48f0916) (w 0x7942c2855b15a6 0xa3c09b815f043e 0x35c117827b12d6 0x124c0da800d0baa)) (q (w 0x92e248848f0916 0x14943f182d30f89 0x2c612584910162 0x92e38d814f0df5) (w 0x2b9c385814f0dd5 0xb4e11789f2849b 0x1ff2058c0b1028e 0x1c4a24dc72907f6)))) (q (q (q (w 0x110c4cd45858c82 0x6da320c4a1093a 0x126a0dbc7fb0972 0x126e32086450886) (w 0x253a320c2371489 0x9a4327c5ab0a92 0x11543c7873b0fc2 0x22cc24e86910daa)) (q (w 0x11a410f466f8926 0x175411b828f026e 0x98c11b864e8d47 0x1fdc50b87fa8c9f) (w 0x109c562819105ee 0x1d143e480f904a2 0x1a8c131864f0f36 0x17d434186d50cde))) (q (q (w 0x127434d868f0d22 0x124c14188b30922 0x19be2458455046e 0x175433784e71151) (w 0x124c24781b5001a 0x9bc578466f846e 0x8dc33781e5043e 0xdf4282466f8baa)) (q (w 0x7a410f4505836a 0x1a8e2ea828f026e 0x77415982b50709 0x15142648515073a) (w 0xb84204820b0972 0x123c24585d503fa 0x1a8c0fac1f50922 0x19bc56984910a0a))))) (q (q (q (q (w 0x22cc24781b5001a 0x8bc24584930506 0xa0e09b8a928417 0xa4c52281dd0499) (w 0x6d4006820b028e 0x2332105c22f0926 0x79c3c4424d846e 0xbdc0c88051009e)) (q (w 0x1841a481bb010e 0x1bcc0be818906ce 0x4cc0af81d10442 0x22ec027c1370272) (w 0x1e2c2ea8237051e 0x199c36a864f0922 0x1a3c34886250bf6 0x1e341f7849d0d36))) (q (q (w 0x6d4006879b0e26 0x123c2e785c701ae 0x122c24986411166 0xa0c12640518416) (w 0x52c0284087846e 0x190404387130e62 0x35c24981b5001a 0x13c14640518416)) (q (w 0x12443c585d5051e 0x13c0fa8796809f 0x1a6c2fd86250b9e 0x110c4b4868f0cce) (w 0x1c4c245878f0f36 0x1e6424981b5001a 0x8bc028820b01ae 0xa3c09b8a8e809f)))) (q (q (q (w 0x13c028c22f0baa 0x28f2027c04f04de 0x1c4c0a5873104f2 0x9bc0284189828e) (w 0x6d4006804f0312 0x2c410580d70926 0x1460b48994809f 0x2762058c2390779)) (q (w 0x9ec2a8404f809e 0x6ee28b85028313 0x1fda0f3c41d0ff5 0x13b2058c2390162) (w 0x126c2b087e11522 0x43421a41f58c8a 0x5600a87c4821b 0x82e3cd81970fed))) (q (q (w 0x8de3478367152d 0x1efa11cc5f71171 0x1e3a126c78b0b46 0xc3c4c44283952a) (w 0xe1606b879685c3 0x1e321decadb0fa1 0x69220ec71307de 0x4540a041a591da)) (q (w 0x1843e3443580d2 0x2b8438244c98e0e 0xc6e194831a89db 0x32045c0130115) (w 0x1244092400d88e2 0x93e06b824e824b 0x94a128c0d704a1 0x35c308425381ae)))))) (q (q (q (q (q (w 0xa1e06b82868a07 0x208a282c57912a9 0x122446e451581ae 0xdb6248836c8aa3) (w 0x4b22b0c4851061 0x121401c412d88f6 0x25e24180968073 0x2492239c4731415)) (q (w 0x122c21a45fb82a6 0x8ce1198892886b 0x1a62308c0a514a1 0x159448e4641855a) (w 0xc3606b830c8c8b 0x287a0dcc5a10371 0x53c403464f8b3a 0x112e248844a8cdf))) (q (q (w 0x12521b5c0d706d5 0x5d458444958982 0x1a6606b89748983 0x188a351c5dd1011) (w 0x5d446146238a4a 0x1af606b89fc82eb 0x13ca163c2b3058d 0x11ec2b844f38b32)) (q (w 0x12e42b985408ae3 0x20e2e880828a83 0x20b22e8c1631255 0x55405a46c78af6) (w 0x9162bd8244816b 0x18ea1e9c5db07a5 0x35c0dc447b88f6 0x18ee1b383488373)))) (q (q (q (w 0x261a37ec2b31571 0x19cc1cf83b9056a 0x10bc00e83a08e77 0x1bcc0a78712803b) (w 0x1c8c2d087128743 0x12cc4d2841a885f 0x1d2e566878c8837 0x219454580890525)) (q (w 0x1d12044c0c7046a 0x111c398423581f2 0x224017474d8f1e 0x19044328a8b0026) (w 0x10c03f4089818e 0x12c440984328f2b 0x1ebe20884b28867 0x1ef6257840d0d69))) (q (q (w 0x1e5641287951211 0x24a425989e30835 0x1f3e22784b08f97 0x1e363c683ed0f21) (w 0x3b2403c26f0b19 0x1e62076c4b30afa 0x16843f2457d8f1a 0x14ac2db478d8f22)) (q (w 0x118c13e84b10522 0x8740e1825a8a57 0x1b44ad41c383ca 0x96e08289cc843b) (w 0x10e41c3843d0cd1 0xeac18245b78876 0xc42182c427084a 0x16843c443118402))))) (q (q (q (q (w 0x2ac2a346698cca 0xaac2bb48098152 0x15ec51f42ab861e 0x5ae0b5852a9027) (w 0xd5a00ec0050039 0xe52295c29f0542 0x58c25843958222 0xc4a416c4711047)) (q (w 0x191c49a431380e6 0x10de16584371472 0x191e48b833111e5 0x136a418c163095d) (w 0x245a26dc35d0316 0xc2642c82a10612 0x113c172857713fd 0x216419486c2907f))) (q (q (w 0x21260b186dc8d87 0x28fa428c0d513b5 0x11c44f248598af2 0xe5c13048738dba) (w 0xad41c9894484c3 0x24c448d882c911f 0x20b642c885d0dba 0x1b7423888230d86)) (q (w 0x224e238852a90b3 0x21cc36e83091059 0x2124258430990b2 0x224c36e8471082a) (w 0xc264398309105a 0x1f4c41688910db9 0x208a184c3090c62 0x1b74238852b1236)))) (q (q (q (w 0x235a184c309105a 0x10044394415818a 0xc2436e885d105b 0xc2441686dc90b3) (w 0x43c23789cc905b 0xb1c3e58313109e 0x20b40908849125a 0x204c36e84710ac2)) (q (w 0xc2415982b1055a 0x1f12163c8590c62 0xb6c189c7d308fa 0x20fc41a446f905a) (w 0xab436e84710d6a 0x11bc16383090566 0x19dc3b742ad9092 0x13aa163c77f0e5e))) (q (q (w 0x11c44d5430989ce 0x57425742ad855a 0x11be0628a8a82bb 0xc4a238c91b111d) (w 0xdcc51f82db0af2 0xc5a156c2ad0dba 0x7644ea42db8a2e 0x1f82189c049000e)) (q (w 0x11f63fb87c908f6 0xdaa11ac2350fc1 0xbf415680f904d2 0x158611e8a4489d7) (w 0x55e51281571089 0x127a318c19709d5 0xab41b38061046e 0x19de2aa89b6846f))))))) (q (q (q (q (q (q (w 0x1f244cd826d0e11 0x14843df426d855a 0x77449146dd8fb6 0xe061c084b28f97) (w 0x204e3e085210fc9 0x154a416c51705d9 0x17743e345538562 0x17743f2483f8f82)) (q (w 0x90c2c681970b92 0x17743ec4849855a 0x5c41c0484f8fbe 0x1006200885a8703) (w 0x11ec01b805f0139 0x199c34183490846 0x14841b3849f0d1e 0x2a01bc2ad05fa))) (q (q (w 0x22da02fc10b0212 0x55412d409d891e 0x176c3e4410984e2 0xab449d410b8f82) (w 0x216611d888c84b7 0x21763c085670ff1 0x21ce3e385210fe9 0x223e3e485210fed)) (q (w 0xf2a29ec2ad0a79 0xab425043cb855a 0x1276156849c8943 0x1092213c2ad084d) (w 0xab42114425855a 0x127e156849e8847 0xf3a24cc2ad0931 0xab41e843cf855a)))) (q (q (q (w 0xf3615683cc87a3 0xd2a1a4c2ad0691 0xab41a6434b855a 0x203e156880e869b) (w 0x25ea448c2ad12f1 0xab42fb4893855a 0x1b6e15686da8bef 0x1b82321c2ad0c85)) (q (w 0xab436f46e1855a 0x1b9615686e48dbf 0x1aea2e9c2ad0ba5 0xab434c46bb855a) (w 0x1b4615686d08d33 0xea44dc2ad1279 0xab4408403b855a 0x163e156858e9023))) (q (q (w 0x17ca351c2ad0d45 0xab454e45f3855a 0x188e15686229153 0x20322c6c2ad0b19) (w 0xab41b5480d855a 0x4a6156812886d7 0x129a279c2ad09e5 0xab452b44a7855a)) (q (w 0x1af615686bc916f 0x13a24dc2ad0935 0xab431d404f855a 0x22e61568a668c77) (w 0x201a0fac2ad03e9 0xab411c4807855a 0xc1615683048473 0x87a156c2ad0b6d))))) (q (q (q (q (w 0x1fea2dbc1e51506 0xf9c4f448bb8ab6 0x12143d989b09187 0x8f420348c782c6) (w 0x231c3d989510816 0x19fc1e744078ada 0x231e0ec803a8817 0x101e203855504cd)) (q (w 0x721b5c0f906d5 0x65c311401d8032 0x63c360462385fa 0x63c4938780831f) (w 0xc2424188229193 0xd541bc84bb1392 0x1ecc4648403081e 0x139c1fc84e70ac6))) (q (q (w 0x2762184c18f0f02 0x1e04184837d0902 0x110424f4309831e 0x8bc122435586c6) (w 0x13c01d81d90f66 0x1f9c0c787810b7a 0x243a0c7c5cb0612 0x40432d4245809a)) (q (w 0x17e40ac8309827e 0x1ac034865a86fb 0x18e418a89ec80d7 0xe7a18ac5df0afe) (w 0x210c24c4127824e 0x17741f683f98dca 0x100c2b087f88807 0x42418a440f831e)))) (q (q (q (w 0x110c08687dc8213 0x9f405b87fb073e 0x103c21e812b0dc6 0x32404187d30212) (w 0x543928525018e 0x11c0a787690f8a 0x1c140388073007e 0x1c2fd8a2d0206)) (q (w 0x196a05bc1470f66 0x24ba063c0c50186 0x53c382814704f2 0x2de05b80c70e4a) (w 0x1040ee808d096d 0x31c03481410083 0x52c0a687250e0a 0x2360a380b70e82))) (q (q (w 0x2de0468147027d 0xf9c2ed844307f1 0x63c4b580eb0ff6 0x1f1400a85250476) (w 0x1e400980d70ed2 0x1e5c3ee85df00ee 0x414083837d0cb6 0x3ae0a180430202)) (q (w 0x1d040a6858b0e09 0x2340a380b701d6 0x4040358142816f 0x52c3828741027e) (w 0x23405b8725029e 0x404035408d828e 0x7741c18b06816f 0x1f9c0a387b315e6)))))) (q (q (q (q (q (w 0x130410b40eb811a 0xf0413c80588213 0x1ecc1fe86b51252 0x3ac04687e7071a) (w 0x6ac2fe412b828e 0x1b4c0de81bf0b5a 0x190c2fb82390c4a 0x1fbc3e284ed0a4a)) (q (w 0xa142ec818f0ea2 0x49432c865a8357 0x1da4297850b0356 0x2d449181d103b2) (w 0xbc44ec87810456 0x1fec1fb82d505ca 0x12ac2318a2508a2 0xe343fc812b087a))) (q (q (w 0x1f9c0a387b307ce 0x3ae39280eb011a 0x1ecc0758157095d 0x3ae04687e7028e) (w 0x49606b88b50f2d 0x1c12095c5af0a6d 0x3ac3a081490f96 0x6fa075c1470e4a)) (q (w 0x203435e86250982 0x1f1427685250c86 0x55e0c787b10fde 0xbc03980c701c9) (w 0x3e40ab841506b6 0x98c104826f0f2e 0x76411d8769051e 0x49406081d103ba)))) (q (q (q (w 0x1fec2ec89d90f02 0x1fe43a087dd07ee 0x289448d855d10b6 0x1ecc25984b10826) (w 0x2343f381470c82 0x31407640e581d6 0x12bc1e2823b01ce 0x3941c18951081a)) (q (w 0x2343f381470f66 0x44c511408d81d6 0x39e00389ea81cb 0x78a075c18102e9) (w 0x4fa076c54f0c56 0x54c3a0415782b6 0x176c45d87f882a7 0xd9c24f41ab8bba))) (q (q (w 0xc56193835e85ab 0x29e08c80a70ce5 0x87c0c181f10015 0x21b41e741198442) (w 0x17041f788b90443 0x225431d43278b96 0x173c2e08367093e 0xcae0c3832a86bf)) (q (w 0xdf642d84a5131d 0xe362958a650d91 0xa921cfc68b08f5 0x942152c56d09ce) (w 0x26ba0d7c1b3035e 0x10f423d41b388be 0x58642281608783 0xf1642d84ad131d))))) (q (q (q (q (w 0xe52054c0a90289 0xcba1cac2b710d2 0x135a1fcc5171032 0xa32206c98b05c6) (w 0x70e13785d50386 0x1c6a207c3770a65 0x5340a487cd12fa 0x12960a387ca88a3)) (q (w 0x92c37d814d15ed 0x25f4125c4a50f9a 0x4c432812104de 0x51c24280c50286) (w 0x2ba41a740138496 0x92c10d8485020a 0x1c6c0a48739028e 0x4e25286fb0026))) (q (q (w 0x1ce40a480890e35 0x129437d814704f2 0x2260a38a3d0496 0x16a409f80b501b1) (w 0xa3c11d84510e72 0x4c25286fb028e 0x48413780890242 0x4e12584850112)) (q (w 0x2263208a250f79 0x1dfa10dc4430939 0x211a125c7d10ad2 0x8f44dc42038406) (w 0x20843bb86c1069f 0x114641084e70ac6 0xe72255c6af0ba5 0x151c1dd80ab0862)))) (q (q (q (w 0xeee0f6840904ba 0x109a218c4850019 0x254c2d944b7888a 0xa9c32644d784ea) (w 0x59c04442a780fa 0x59e28b84d68113 0x135e55e8ac11505 0x14ae037849106b9)) (q (w 0x176c3ea84070f99 0x145c34e45378bb2 0x91e1238a83117e 0x242c54481f71565) (w 0x7b42ac81f790f6 0x4843e9854784e6 0x10b4055839c8ac7 0x9bc09040ab8772))) (q (q (w 0x179409989ac885b 0x4843e988b50b53 0x239445c45af885a 0x1f3456987390bf3) (w 0x4c0b1815b02aa 0xa4414682250faa 0x158c3eb853708a2 0x1146273842d09c2)) (q (w 0x22f44d684b90775 0x1f4c0da81ed0d3e 0x231c216c42d0242 0x1f4a228c5af08a2) (w 0x10a60ec81210852 0x11443e988bd13ed 0x21ba214c42903b2 0x158c2288a75033e)))))))) (q (q (q (q (q (q (q (w 0x484216875f0852 0x15cc25c840c8243 0x10a429a8a750242 0x1e8c3e9856308a2) (w 0x246c1db8abe8243 0x246c257440d856e 0x1dba206c5d5081a 0x2902214c0d7116a)) (q (w 0x10b640a8a1b003e 0x2ad211bc525046d 0x11242f9445183b2 0x3e425b45378bb6) (w 0x102e20586e4896f 0x292421680a70e75 0x10b62ea811710fe 0x15722b1c94d0795))) (q (q (w 0xb961ad835d05ca 0x219a135c26b0bcd 0x6140f9455d8af6 0x12ae25584fa83e7) (w 0x165227dc6250c85 0x8bc0e1457b8ada 0x16562b98a808387 0xa6414e84f50f59)) (q (w 0x16be120857a89eb 0x179e2bf844f0bbd 0x1fcc31c8197116d 0x1f4a2fec797031e) (w 0x101c3fc462b8a0a 0xf144b746598bb2 0x6c234ec7b310b6 0x22fc4b541b1861e)))) (q (q (q (w 0x80456f46c1820a 0x177c34e89ca8d93 0x165a34ec3f70b2e 0x1a741fb87b306fa) (w 0x177c1fb85971396 0xfdc4e585de86fb 0x9d453d469d8b2e 0x59c2cb46e38f66)) (q (w 0x14f20b3c5df07ee 0x56c392822b07f6 0x2b7c3fc828f0a92 0x1e0428b855b048e) (w 0x59c0cf803b009e 0x170c2e385bb04e6 0x1f9c2cb83f70bbe 0x59e34e843d06fa))) (q (q (w 0x1c940a586c10e81 0x1f9c1fb85df001a 0x91e0b3808d06fa 0x1c9234ec14f1301) (w 0x91c371869d0722 0xdf43f38167028e 0x59e2cb83f70bbe 0x29ba123c5170d91)) (q (w 0x19e423a41a38346 0x3063ff80c086fb 0x229432f85dd009d 0x21c43e861110aa) (w 0x79428385d5043e 0x21e11781c304de 0x70e1178af915b1 0x1cf20f2c5a30fb1))))) (q (q (q (q (w 0x1f943f587c10c62 0xfde45987910fb2 0x19ac3c181dd04d9 0x11f41b5868904c6) (w 0x82c11a874505fa 0x42c3cd87e10fee 0x22cc1fb804f0bb6 0x12443f1822f148a)) (q (w 0x9b604381c30b1a 0x154c29482af1315 0xc442d98a530976 0x123c10f820103d2) (w 0x9ec419813702aa 0x1754248826d05a6 0x4dc10f426d845e 0xb4c13d8ac30402))) (q (q (w 0x227a10fc22f0baa 0x163402785db036e 0x21c0e1826d043e 0x281a0dbc7e7010f) (w 0x21c05081b703d2 0x21e13681c30baa 0x172442485dd0f21 0x20fc2ad810a8143)) (q (w 0x21e24580868217 0xefc4568951082d 0x6de4a7857b0062 0x23420e1c0bd064d) (w 0x4443c481e98046 0x35c21d8a27022a 0x87e248807d1242 0x1e44389841d137d)))) (q (q (q (w 0x235c412814702b6 0x1e2416680210242 0x170406b8a43022a 0x9b615c820f0b96) (w 0x56c44483d90bad 0x296413688b5022e 0x1244526820f043e 0x1f448a83611242)) (q (w 0x84189800a843f 0x293441e81430146 0x9b6490849100fa 0xfbc157c0bd079d) (w 0xb341658120859b 0x1c4c24f868f0cf2 0x58c0ad82830f22 0x35c136814702aa))) (q (q (w 0xae410785cb0b82 0x87c48a83611242 0x9b61658a5c843f 0x48417489ab1419) (w 0x84136800b01a2 0x29342e585c10172 0x58c0a382b90922 0x9b610788b502b6)) (q (w 0x221c08781e90015 0x1f4526826d028a 0x24541b089210922 0x35c0f4888284db) (w 0xa0e0b1892100fa 0x26d42eb828901c5 0x9bc50040218042 0xa0c010888881c7)))))) (q (q (q (q (q (w 0x248410f88b504da 0x1f42488a4d041e 0x2934555800a8043 0x2ad432e421f88a2) (w 0x1842136c1d91156 0x21ba136c26d04de 0x7a418a819f03b2 0x221c08b810f0016)) (q (w 0x1244526826d028a 0x28c0a141e980fa 0x9b603e8491107a 0x3bc08888ff0f1d) (w 0x28443c4428381ae 0x7640e5804d01ae 0x18b43cc42cb80fa 0x35c29884e109ce))) (q (q (w 0xb02169c5cb0b82 0xb4a188c6270ca2 0x12843498803138e 0xa0c44480d1083a) (w 0x56c398871312e6 0x9b43c8814702aa 0x7340e582cb0ba2 0x8417b81e903b2)) (q (w 0x170406b849100fa 0x4bc19588148043 0x7a613784a90262 0x17e2136c0d70f16) (w 0xa0e3e48a7509c2 0x1e2c2e585c104e6 0x170414142cb81ae 0x10f44b442838b96)))) (q (q (q (w 0x1b2c10388430b6a 0x172c2e084e10b12 0x122c08b82ac85a7 0xfcc351854914a6) (w 0x14d429883610dfa 0x2f41418a7105a6 0xb2c44689ef0242 0x17043e386070456)) (q (w 0x57c0a3879f0b96 0x58c3e081550e6e 0x83c402815b0e32 0x35c3c581d910d6) (w 0x35c3c581d901c6 0x83c010880504da 0x9b614288068043 0xfbc0e1881709a9))) (q (q (w 0x4c408b81210ec2 0xa3445f89ef01de 0x20c387849104da 0x1d8c0aa872d028e) (w 0x35c3ab88b502c6 0x11d20e1c285041e 0x19e4041870f01d2 0x55439688b90d1e)) (q (w 0x22d40a381630ec6 0x83c06b82850eae 0x15d43b440e98b82 0x1db2141c28504db) (w 0x83c141812101d2 0xa0c09083ef050a 0x58c3b180830e1e 0x83c06b8757116a))))) (q (q (q (q (w 0x8ac51940e9850a 0x2b0c21e876b0a92 0x3a44e582730ab6 0x1d8c0a380830e1e) (w 0x1d5c10788b502c6 0x164a074c0d7050a 0x1da40e182838512 0x83c06b8757116a)) (q (w 0xa143ae876d01d2 0xfbc4f78aa68387 0x58c3b180830e1e 0xb2e06b8757116a) (w 0xa0e06b82830ead 0x127417d830313bd 0x45c3b0844509aa 0xa0c55e88bf01de))) (q (q (w 0x1d643a385c10456 0x51c041870f0eca 0x554396815f0dde 0x1d9c45a81630ec6) (w 0xa1416580d70eae 0x2aa43b54283841e 0x48405e84910506 0x20c38780e904da)) (q (w 0x70c3b48285041e 0x8614280210eba 0x3a601085270ea9 0x276424284910f81) (w 0x264a027c5c1009e 0x13c0e1c7751462 0x70a027c02101d2 0x12444ec80218042)))) (q (q (q (w 0x60c11187c481d3 0x1e2c3cf810f0016 0x3a4027802101ae 0x175445f81188307) (w 0x840278183028a 0x35c074878b0f3e 0x229c0f8855c8233 0x3a43c5811900ee)) (q (w 0x466010804f01ae 0x221c0ce85d50b6d 0x1e2c010804f0232 0x2b5a08cc0d701d2) (w 0x33c4538881033a 0x3a43c5811901a6 0x35c02781b50042 0x13e0c7840a8043))) (q (q (w 0x1c1a067c6590ff5 0x216a069c6ff0bba 0x215c3e784b105d6 0x17643e340e986e6) (w 0x276424280868233 0x1ee03d88fa810f 0x9820c1c2071119 0x60c2da41c3822e)) (q (w 0x60e31c81e704ea 0x10b20f8c48b0b2d 0x196c474839700ee 0x6740f885d7015a) (w 0x165c0f3827514e2 0x2a056c6390f66 0xc6412e81eb00f6 0x29c40ce80ad0636))))))) (q (q (q (q (q (q (w 0x7c43d9886908ae 0x79c31c818304ea 0x1a7a03dc1d90b2e 0x18e403d85b50402) (w 0x79c31c827303ce 0x1ec26b8638815b 0x1342d8418383ce 0x241426d42238632)) (q (w 0x13a421d822306e2 0x115c2bc84bb0d72 0x21a422989d9022e 0x18e42eb87b3015a) (w 0x60c0f881e70b2e 0xfb424e407b80f6 0xefc3238432815b 0x7ca0c1c4af0f9e))) (q (q (w 0x9bc03d869f045e 0x79c164881a83cf 0x1bcc2d0870283cf 0x155c1c98a8883e3) (w 0x7ce40d80b100f6 0x113c23f86210d6a 0x2c2111c0b11036 0x14e42eb422f91ea)) (q (w 0x206c03d8371128a 0x23cc1178331056e 0x10d4334422f8162 0x7cc117426182b2) (w 0x1cc42d0873e83e7 0x206c43c8260845f 0x5340f8814b085e 0x18840f941f1828e)))) (q (q (q (w 0x2c40f8822f08b2 0x51c111878d1036 0x1ea0f9c81b0916 0x206c058845904fe) (w 0x7c619681f1045e 0x8be13e8a2112d5 0xcb40f887cf0f19 0x51c058881b03e6)) (q (w 0x7ce28d87d883e3 0x97402481d9034d 0x51c1398a8d0522 0x9bc0f841a783e2) (w 0x7c40d383371292 0x56421a8664834f 0x124441e41f190f2 0x9b64f0802084c3))) (q (q (w 0xe0213ac5db1171 0x24073427f890a 0xa0e23f87ce81cf 0x12da10dc5db0435) (w 0x15a416642c98b46 0xb3653e80208597 0x2742169c66f0041 0x111c27542eb8b3e)) (q (w 0x29e00380a685f7 0xeea181c35f0041 0x120c07443138baa 0xc66246843681d3) (w 0x188a18dc5dd0a79 0x1594201432781ae 0xe062408aca86bf 0x2b8a1c9c5dd0bf1))))) (q (q (q (q (w 0x130c1824397831e 0xde2cf8036860b 0xd3a1ddc19f0395 0x1484175434f8ad6) (w 0xc662bc831885d7 0x6c2155c4890555 0x122c1ca40098012 0x170c2dd863e8363)) (q (w 0xefe26c87ea872b 0xcdc24589ad00f5 0xecc04a80ec866f 0x8ac1ca80dd042a) (w 0xfc42e185c7017a 0x1b1434086350c0a 0x2a3419b40ed8cf2 0xf6613989488767))) (q (q (w 0x1ec54480ab0b69 0xcdc12b8559066e 0xcdc43d807b0766 0x194c31440ab8792) (w 0x1fb42d0879284af 0x1eb42d087868767 0xcdc0c4807a87e7 0xb7404a82568313)) (q (w 0x162406e8215075e 0x624179822b0d76 0x1274250843d0642 0x181431a868f0d8a) (w 0x16ec23a86810cf2 0xecc0d385c30b8e 0x2ac1ac80bd07e6 0x26620c4c3ef03ce)))) (q (q (q (w 0x85416582d9012a 0x18d433c80df01ba 0xea436686c50c0a 0x1a8c18d85870642) (w 0xbcc544822b0a92 0x1ec2e185c70b76 0xecc40d841f034e 0x79c1ac80bd07e6)) (q (w 0x20ba04ac38707de 0x6241c380950ad6 0x256055833700f6 0x10bc0ad8391066d) (w 0x88a04ac0ab012a 0x2ac04a878d02c6 0x2ae13981f6812b 0x2aa0c4c3ed0635))) (q (q (w 0x2a1c03d40ab8ab2 0x2560f380950242 0x1cf20d3c53b07b5 0xf7c55f41e781f2) (w 0x188435a8379076e 0x12bc0fbc28308fe 0x1f7c2ec87e08447 0x1c242ec870684af)) (q (w 0xb6613d875a8507 0xbce3cc85d90f35 0x3e411a85d90e85 0x1a141e0423584ae) (w 0x14541b0861d0962 0x147c299431b864e 0xd66472821a866f 0x241a1d4c1ed0945)))))) (q (q (q (q (q (w 0x1ac41a443a7874e 0x206c0f680948767 0x298421d41ed82ce 0x192435243b78872) (w 0x86442f83d08783 0xf4653587fa8433 0x15fa1fbc23d13e9 0x102e55484038ab6)) (q (w 0x100c4fc83d50805 0x139c45743d58162 0x1154058848907aa 0x156c201840b091e) (w 0xd4e2aa83528163 0x2c43cc85a30fbd 0x100e0a8895c87ab 0xd22052c0a503f1))) (q (q (w 0x148439f440b85fa 0x58c45a44178e6e 0x21c397441d810e 0x57c4e0442d8456) (w 0x2a1c37d443382aa 0x10ee2b4818f086f 0x1c1c2b888c70061 0xfd41fd868b10e2)) (q (w 0x1b941b0836306ca 0x1bd421d85f3101e 0x21c37886ed0e02 0x166429085db0dd2) (w 0x20021fac6ff0892 0x1bec460834d091e 0xf9c1f783fb0cda 0xfd421d880f0dca)))) (q (q (q (w 0x14842ed8423070e 0xbf437f84490b32 0xfd604386e90de2 0xd841b289030b4d) (w 0xd5424e856709ce 0x1b4c36f849b093e 0xfd434186850d1e 0x169419c87010dea)) (q (w 0x11242cc85210bb6 0x56c04386f10dfe 0x178c03343f5828e 0x199c1a4812d0022) (w 0x127c07b80f30d1e 0x19e17e852111fe 0x72c382889708c1 0x16b4077819104c6))) (q (q (w 0x1aac36a847b09f2 0x148434786910d06 0x1bea229c2fd0b32 0x114c24e83ef13de) (w 0x19c1b085330a16 0x1bcc0ec815b0dd2 0xfd406b82851476 0x1bb437a80870de2)) (q (w 0x51c37f84490bb6 0xfd613785e480cf 0x1a2c23d870501de 0x111c2cc85210dca) (w 0x176c45a843b08a7 0x21c37886ff00ce 0x1bc42b4843680cf 0x114c2038282886f))))) (q (q (q (q (w 0x21c2d28705086e 0xa0a033c067083a 0x14d428586d109ce 0x16c20583610a66) (w 0x1a240ec866b0396 0x6440cb847b0076 0x1bcc06b82fb01f2 0xbf429085a500ce)) (q (w 0xcc40184067888e 0x12e440442fb9052 0x145c4f382da8663 0x203426086bc85b7) (w 0xd9c0a78810886f 0x122c574895c8877 0x19fc1e64453820e 0x116600c88ce88af))) (q (q (w 0x1ca20f2c1e50f21 0x702230c71d0b36 0xff20e0c5dd0bb6 0x34432f447d8802) (w 0x2a1c090448181aa 0x83e107818f0ad2 0x6764da819d1451 0x1cd2246c1d901cd)) (q (w 0x1b3c15b82e3034e 0x227415b833d091e 0xbec1ff86d7136e 0x73a0d3c4e7054a) (w 0x175c09c81370656 0x26742144137833e 0x2b442c64139916a 0x15cc25c808e839f)))) (q (q (q (w 0x2cc1da85490f02 0x7bc0798941074a 0xfbc13682bb129a 0x1d243be86910792) (w 0xbe439780830e22 0x22a41a5823705fe 0x1a3c333828500c2 0x107c0aa88b3093e)) (q (w 0x173c19c81470b82 0x840af8a3b06ce 0x169409c81631542 0x27bc09040b3810e) (w 0x2ce04380b303df 0x21c05986570241 0x14343078766854b 0xc7402b83250a16))) (q (q (w 0x29dc47f80f7129a 0xb2c23a82bb0ed2 0x1c3c39682a504da 0x2cc3aa87650e8e) (w 0x1a3c34a86670cf2 0x22cc51d8367093e 0x58c0aa815f1542 0x107c0418139028e)) (q (w 0x8419c85a50b82 0x257c2a04083810e 0xfbc05e8983070e 0x2ce25c85730296) (w 0x6840e382a30279 0x109417b80ef0a12 0x12e44bf83870846 0x314161813c8273))))))))) (q (q (q (q (q (q (q (q (w 0x71409e40c580ee 0xcc446c811a827b 0x15f20e2c4b90ae6 0x2e41eb83cd0cee) (w 0xe1c33e81c5027a 0x256409c897f0d0e 0x1c4c11d815b018a 0x15cc1e485cb01ae)) (q (w 0x8419c841f0972 0x15cc09b88b4818b 0x1dbc05980c4826f 0x21c06b859b026e) (w 0x47422184930106 0xfbc05e89828167 0x7a445a40c58296 0x20c04380b3070a))) (q (q (w 0x1d02059c08703de 0x21c45a8155026e 0x291410385fe823b 0x1cc41c284b9135a) (w 0x2cc04180d7023a 0x4762478a4e8167 0x2a09bc131090d 0xa240c381a3145e)) (q (w 0x1eac09b83bb102a 0x21c45a819f02c6 0x1e442428a6c8017 0x2cc06b80830016) (w 0x2ce0ec8a748017 0x4de00580830b4a 0x1614140413989ce 0x56c13187910e62)))) (q (q (q (w 0xa340a3816302aa 0xb4a09ec0d70526 0x1c4c298822b09c2 0x56c379850b0f22) (w 0xa4c515813d02c6 0x21c3b7808303b2 0x4f606b81390f32 0x1d34379884305a9)) (q (w 0x5540af86cb0f22 0x248c2c4814702c6 0x16940ec8a7509c2 0x27bc11d874b044a) (w 0x107c09c8799027a 0x842e585c101ae 0xef209cc00b0106 0x3dc47f413d93de))) (q (q (w 0x185a07bc02105fe 0x2f40f741a3844a 0x1fb438181a3004e 0x9e04388b502be) (w 0x13e4175850f0979 0x166c0ec81cb0322 0x8417e80830b9e 0x5142478120838b)) (q (w 0x7120e3c0b9017a 0x11ec02d801101e6 0x3dc013812d0816 0x2c04180210b9e) (w 0x16940b181551166 0x199c34d8605083e 0x86c34786ab0d06 0x21c09c88b5028e))))) (q (q (q (q (w 0x840338702804f 0x4e445a815f0016 0x298c0e24067810e 0x9ac096805b0022) (w 0xa1c3be877f1152 0x182c33386ab004e 0x173c10d869b0d1e 0x2c04181b50672)) (q (w 0x16940b181551166 0x19c1b380f7083e 0x4e445a81470042 0x29242404027810e) (w 0xe1c1ed83dd0ade 0x11ec21182b901de 0x4f424782fd025a 0xf9c1fd83ef0242))) (q (q (w 0x199c0ad81630042 0x170424f868f0d06 0x4f604388b5028e 0x3cc00885111189) (w 0x23fc23b8303064a 0x9c15482f900ae 0x127c34a80f70b9e 0xd9c09e81470b82)) (q (w 0x554459802100ce 0x107c04388b502c6 0x1694041800b0272 0xbac3a740278b36) (w 0x1eb20b9c17302ee 0x9c0bbc297025a 0x1a3c33386ab02e6 0x17040338367093e)))) (q (q (q (w 0x22cc0a3800b0042 0x4e445a816302aa 0x9e20f85a5010e 0x1ccc37580370e7d) (w 0x89c06f40378e56 0x3cc0008503038e 0x11ec02d801101de 0x842e7812d0816)) (q (w 0x38c3fa401182f2 0x440d181d905a6 0xdc07b802b036a 0x1a6c30280d702be) (w 0x127c34786830cce 0x554459802106ce 0x51c2e0841f02c6 0x199c0bb8087116a))) (q (q (w 0xd9c24f813d0d1e 0x166c01b8067004e 0x20c01085c101ae 0x22cc0af81470016) (w 0x4e445a816302aa 0x4620f85a5010e 0x81c087839d1511 0x9bc44685e515f2)) (q (w 0x1bf419b40278792 0x8419c8027056a 0x21c45a816302be 0x2c20f87e703b2) (w 0x4e445a81630022 0x2e04185a5010e 0x9e24788df0bad 0x58c008800b0242)))))) (q (q (q (q (q (w 0x2e0438139116a 0x8944f7898d0725 0x9bc071888d0e4e 0x2c38f870b03b2) (w 0x58c0a380830b96 0x4e445a815b02aa 0x138409b400b810e 0xfec1ac400b8016)) (q (w 0x1a3c18f85f68023 0x2c2cd85a50936 0xde00887248057 0x9bc2d4885d0055) (w 0x2b4a015c147010e 0x236c4098239004e 0xac445877b0fd2 0x166c44f886b054e))) (q (q (w 0x29d427080870016 0x139c51b85a5083e 0x248c0af85a514ea 0xff41bf8380804f) (w 0x196c45e801c8057 0x149427d81bc803b 0x19e0c787c509da 0xb1448084fd06ad)) (q (w 0x20e28c82b709d2 0x20c40e84cb128d 0xdcc4d284b10bae 0x12c4172818b0906) (w 0x1ecc2418373106a 0x17ec08e865a8107 0xdcc48a40e390a2 0x43c32d40f3861e)))) (q (q (q (w 0x1dc038865a81ef 0xeec16687f2823b 0x3bc08b81310fba 0x35c3cb841d0fce) (w 0x57c38281550e82 0xa143b481d9024a 0x312096c0870f02 0x70c33987d3070e)) (q (w 0x2c22487dd0916 0x4b450d887b0ff6 0x1c943a081d910d6 0x56c0aa87690fce) (w 0x1e040928285083a 0xce406b8797010e 0x1e02062caf90042 0x1da41428125810e))) (q (q (w 0x2b7446040c5818a 0x3140c7880f072e 0x20ea096c7e70356 0xb3c2358419078e) (w 0x1f1412389ab0746 0x148c29287f30af2 0x4cc2eb865b025a 0x1f9c222825f0226)) (q (w 0x1f740a3816302b6 0xb44147874102ce 0x7ec0ff81eb148a 0x1da43d9826f0402) (w 0x12140b189cc826f 0x9d411584de827b 0x1fec3fc8a0d017a 0x175c12389ab117a))))) (q (q (q (q (w 0x148c03387f30922 0x1da4062818f0b8a 0x6440ef80870f02 0x96409e87e70356) (w 0x1c940af81470f66 0x2bec0aa874102b6 0x9540fd828d03a2 0x224c3fc4173826e)) (q (w 0x12442eb88bd0ada 0x21c3c080c500ce 0x112411b87c482ef 0xedc3fd82f7061e) (w 0x59c4f782470916 0x7ac0b9817700f6 0x1c140fd828d03a2 0x5540af87250e82))) (q (q (w 0x6ac57d814702b6 0x96412a813d0fce 0x1da43d981370322 0x8ac3fc413783be) (w 0x5ce4d587f8827b 0x5e60a589a70e81 0x11243ee83d90ff5 0x280c485418b888a)) (q (w 0x68e21e83d104e6 0x57c03780170121 0x5e0ee83770a56 0x39416780f704b9) (w 0x175a037c5230fe6 0x1be248806f025a 0x3bc0988919084d 0x2f44b882b904ba)))) (q (q (q (w 0x1a3c114868315ba 0x62c0378361093e 0x63c24881630fce 0x59c39280870f02) (w 0x1da409b80650fba 0x5541378741028e 0x78c016831080df 0xf341e78181013e)) (q (w 0x19e410b821501be 0x1a3c11586050c6a 0x26ac24e87f90d36 0x63c1148add017a) (w 0x90c0438781018a 0xce424887e70e4a 0x1da403280170e0a 0x9c45018276805b))) (q (q (w 0x10f422181a30ff6 0x1bc3ee87e7005a 0xb14280836e805b 0xb9c41b841b1202) (w 0xb94041826f132e 0x12c425980e90182 0x21c3d9848306e6 0xb2037c06f00ca)) (q (w 0x4dc03787e702f2 0x1f9a016c0650e4a 0x1c940468179090a 0x19c0c88a8280df) (w 0x314148828f03a2 0x59c0b1826f125e 0x1fcc4e587fa8123 0x127c205843d0886))))))) (q (q (q (q (q (q (w 0x1f1429284ed002a 0x7741378a9e813f 0x1bc04887e7013e 0x1494372866d1086) (w 0x59c3ee802d0f8a 0x4dc3b480c5031e 0x4dc556402d80ca 0x1fcc291864280cb)) (q (w 0x1be062818f00f6 0xb6016811700c9 0xf7c4e583c502c1 0x9cc24281b30d3e) (w 0xb40d587e7019e 0x3a2016c7b3026e 0x33c3d9806582c6 0x23ca048c1ab0fce))) (q (q (w 0x23c41b5850b087a 0xc6a04fc29104c6 0x1f140e881dd09da 0xbf40cb8163013e) (w 0x1d0407c80910f8a 0x1f9c067848502d6 0x2463ee87970356 0x13144f8827b08b5)) (q (w 0x1fcc28b85d70376 0x12143b487b30122 0xb40d587e7019e 0x6bc35088528123) (w 0x1a640f081750bd2 0x16c02e884b01de 0x22dc0de818102fe 0x1e043f787b10ea2)))) (q (q (q (w 0x17d43128197010e 0x174c35784ef00de 0x1be0c780c50a46 0x1c9204fc0ef1095) (w 0x1e043d980bd0112 0x273a044c485010e 0x130421b889104c6 0x190c31281bd037e)) (q (w 0x89421b821681cb 0x4b6148829304c6 0x190c31a80e503a2 0x404081801c81cb) (w 0x22448488250fa6 0x1fbc3d880e50172 0x12140b180870f02 0x760c78167018a))) (q (q (w 0x28b432d837308b1 0x16c27685d1104a 0x1e5c2428163003a 0x5fc304817a803b) (w 0x6f40df81930302 0x85a044c6430c4a 0xa4c112889101d6 0x2240e881d503a6)) (q (w 0x27c484805b0172 0x18d400e80ef01fa 0x1fbc3d887510c86 0x21c3c080c5031e) (w 0x58c38287dd02ce 0x1da401687970122 0x6940418b06803b 0x1f140748373106a))))) (q (q (q (q (w 0x1ecc00e80898a4a 0xb42428163010e 0x1ecc044401d8ed2 0xb42428163010e) (w 0x3a404140898ed2 0x6940b180870f66 0xb424281631246 0x242416187948107)) (q (w 0x20c27680e50172 0x743a080f90112 0x63c3f787b102c6 0x1e5c0438781018a) (w 0xb404887dd02ce 0x5fc462401d8ed2 0x6fc0ca81930302 0x1ec43a881d1037a))) (q (q (w 0x21c3c080c50fde 0x16c04980839246 0x242441280430236 0x190c31281710172) (w 0x63c0b380c50a4a 0x18d409640438f2e 0x10c044c1dd0c86 0x3140c787ef0f62)) (q (w 0x5c40b380870f02 0x1e5c3a080f90a4a 0x2dc41240438fba 0x222049c0b91212) (w 0x21c3c087ef0f62 0x63c292809302e2 0x16c0414089818a 0x10c04480fb013e)))) (q (q (q (w 0x63c29286430c4a 0x1f740b38797018a 0x774060404382e2 0x10c3e28375012e) (w 0x1da43d9801d02e2 0xda00ec091005a 0x248c0b687250456 0x138428b87f90ff6)) (q (w 0x1a9c20783770062 0x63c29187f303ba 0xde04680870f02 0xcba021c8370fa5) (w 0x14bc1b8808384f6 0x175c0dd8517098a 0x1da43d985230fe6 0x16c0724089805a))) (q (q (w 0x10843a0835d02aa 0xf3422283610572 0xfb40568129009e 0x1fbc3d8855b0ff2) (w 0x124404680870f02 0x63c37288430cfe 0x9044b54093818a 0x25e1f687410ff2)) (q (w 0x11143a0823b12d5 0x1fe405e80ad0e4a 0x21c3c0855b0126 0x1b944218491011a) (w 0x1da404480c5031e 0x1f740b3802d0f2e 0x124400e87e70122 0xc8c2a640898f8a)))))) (q (q (q (q (q (w 0xa3c13183d30b5a 0xfa40ad87f90482 0x1b541f58add07da 0x1ec436f868d0be6) (w 0x1f9c22180c5031e 0x85c15c89c28127 0x27e05e822b0596 0xb5c16083c109c9)) (q (w 0xb2c10b80110302 0xfb405e822b045a 0x19e434d86350c0a 0x4622180ad0d1e) (w 0xa427182bd0c29 0xc14331849506d2 0x15c02980550716 0x193c16484730246))) (q (q (w 0x1d440b2874101f2 0x1a6c305869507da 0x1b541e9868f0d06 0x98c22180ad0d22) (w 0x1c940ad823b051e 0x1c144d587f90022 0x1fec0498523006e 0x1da4062818f0112)) (q (w 0xb43cb80870f02 0x1f9c04887dd02ce 0x1f14248808d003a 0x463e284910086) (w 0x11cc4078365074d 0x1a2c3f78445094e 0x63c372884306aa 0x9f45024029818a)))) (q (q (q (w 0x17cc21e84430ff6 0xce40aa80e3002a 0x234062818f0a4a 0x57c0724037891e) (w 0xa419f80150136 0x11142c784a708e6 0x23401b874101f2 0x1e043f787b1091e)) (q (w 0x1b943458339010e 0x1f4c062818f0a4a 0xd2407e86128053 0x1494372866d01ca) (w 0x110424c403794ee 0xdc0318343129a 0xb2c23a82bb057e 0x10c43928add017a))) (q (q (w 0x1ec43a88147011a 0x19fc04387810fde 0x63c29286e51086 0x1f9c0088029018a) (w 0x59c3ee8091003a 0x14e3b4802d0f2e 0x11141a18433006d 0x203c408842b057e)) (q (w 0x2b7405e82cb08ea 0x1fbc3d887510e4a 0x19fc19c80870f02 0x1494062818f0dca) (w 0x5201bc7e70052 0x204202ac3390b16 0xdc02a84a7012e 0xa402980930ff6))))) (q (q (q (q (w 0x743f380110a4a 0x63c0b387dd0122 0xb43cb8769018a 0xfc093810c8023) (w 0x1ac03f809d008e 0x1d04201810708a6 0x21e41c887fb0892 0x7621e80110916)) (q (w 0x1d0429b83f70ff5 0xfec3fc88c10ac2 0xf9c00e872515ba 0x124c19c85f31022) (w 0x1494008848b011a 0x3140d5818f0ed2 0x743e58014803b 0x4bc1f1401d8672))) (q (q (w 0xae421c87d31182 0xf9c56e83fb087a 0x10ec2f9834b05ee 0x5427687250c76) (w 0x740af815b0e0a 0x3140c786e50cda 0x124c3b485250672 0x44245808d0356)) (q (w 0x152413d8ac2803b 0x1c941fd822b0d46 0x63c0af815b002a 0x23419c80870f02) (w 0x15fc03d80110916 0xb400e80b10ff2 0x18ec17b88ee8053 0xfec250868f0cce)))) (q (q (q (w 0x1c143fc81ab0a4a 0xde19c84ed002a 0x2a6201fc3910afd 0x7742eb81bb098a) (w 0x69401f8725006e 0x1ec2bf80b10052 0x1da4245808d003a 0x1ef200ec011005a)) (q (w 0xa623f86411236 0x23aa01bc7b302de 0x1ec2bf85e70306 0x113c111403f88fe) (w 0x424033404788fe 0x7440ee80bd1126 0x113401589230fa6 0x190c31a87ef0f62))) (q (q (w 0x63c3cb8047019e 0x8ac3d9803f018a 0x1c9404387810ff2 0x139401e86a88057) (w 0x3940f082d7057e 0x224c027822d0692 0x1c142768239017a 0xe41b083e70fa6)) (q (w 0xac25884af07fa 0x1ec43a887f90456 0x1b9433686030fde 0x1e5c2928047019e) (w 0xdc392847f011a 0xce400e87e7007e 0x1e043d9802d0022 0x63c0628769010e)))))))) (q (q (q (q (q (q (w 0x1134124891a8057 0x1ecc015847f1602 0x58c008801d0fce 0xb8200ec01d0fce) (w 0xdc415540098012 0x15dc03c865b0222 0x15e426885e10aa2 0x1f1401689d30012)) (q (w 0x2606d8011003a 0x1fe436d83ab071d 0x15b456e84750ce2 0x60402e88bd0002) (w 0x17f40de81e10422 0x1e043d8875102ee 0x65c04080db010e 0x17c4370867d0f2e))) (q (q (w 0x148c3f381ab0ba6 0x63c03d80c50fe6 0x8ac04280de8003 0x2b7405e87f90252) (w 0x180406d88bd0ada 0x3143f381ab0dc2 0x21c3c08001031e 0x1fcc291807b083e)) (q (w 0x33c0e8806e8003 0x2b2407484b10182 0x175c000837302c6 0x122404687970f66) (w 0x1f1400487f300f6 0x443b4802d003a 0x7400b87c48003 0x6000870501b6)))) (q (q (q (w 0x21e432d81150d2d 0x1c940088489082a 0x56c00e87c50002 0xc22000c0010e4a) (w 0x7c40a4009818e 0x2408188768023 0x26000815114d2 0x193410d82b90441)) (q (w 0x5e000818f0fba 0x196c520810f1435 0x4200ec0010f66 0x46000801d00ee) (w 0xc7c21d8a1d0e09 0x4062818f0f8a 0x2b7410f807b0356 0x1dc06a801f0fa6))) (q (q (w 0x1c942498001000a 0x1fea00ec011018e 0x9bc43d8949002e 0x290400880b9011a) (w 0x3443e98add0f66 0x196c0878493018e 0x54c5774017803a 0x10ec3ee8705088a)) (q (w 0x1f1418f80a7101e 0x3443e98add002e 0x1ec00e865b021e 0x63c06380110e4a) (w 0x124c0468001018a 0xc0ce40118356 0x5e3d980010226 0x4200ec4cf0cc1))))) (q (q (q (q (w 0x7640134011802e 0x7e13789b4802f 0x212a013c48d0001 0x1f9c013800100e2) (w 0x741ad40118022 0x196c051801e803b 0x4600087b30022 0x4600884510001)) (q (w 0x1e0200fc22b042d 0x9e05c80bd0466 0x67c54189530b21 0x33c3f3402b8baa) (w 0x764000402d8356 0x144c30d86b6806f 0xd402b84f10336 0xd609185ad035a))) (q (q (w 0x3cc1b9801d06b9 0x1fec1e884490fce 0x1244000807d0e82 0xd636a8034803b) (w 0x18d4414813d042d 0x127c44d869b0a16 0xb43fd80c5031e 0x2e405e862a807b)) (q (w 0x1e0449c8361007a 0x7640e6817d010e 0x1f9c392801d0002 0x7640b1815b039a) (w 0x1f43a081470f2e 0x153200ec4910002 0xd941b183ad07f6 0x1b4c24f82750b56)))) (q (q (q (w 0x5201fc4490d1e 0x7644d4404782be 0x63c11583fb0b12 0xa2c4a7404f8002) (w 0x200c02787f91052 0x142c023849f0d26 0x51c2d585ad0a92 0x11e3a087e70892)) (q (w 0xfec0ed80310ff1 0x127c13a8361002a 0x1e0402386d91086 0x51c00088d1030a) (w 0x1c943a087e70892 0x13e3a0826902b6 0x1c92029c3f1055d 0x21c0ad8781008e))) (q (q (w 0x5424f86910daa 0x1f9c027844900da 0x1d04134801d02c6 0x1fec0a387970002) (w 0x1862016c57f005a 0x93c0d7819b0132 0x1f4000404784a2 0x248c0aa802c809f)) (q (w 0x1562d28243006e 0x248a02bc1551245 0x13344e9405d805a 0x3c29a8a19063e) (w 0x32428240638002 0xfb41fd87d30e4a 0x124449c83610942 0x418f804f039a)))))) (q (q (q (q (w 0x20b404140679086 0x1fe40338517001e 0x20c2035c7b30ab6 0x20b40d9885b07be) (w 0x292a037c4850f66 0x1bc18f804f06e6 0x1ac3f384850002 0x1fec128863d006e)) (q (w 0x133c1b6406b80aa 0x3c29a8a19063e 0x91418c406f8002 0x1fe41f68a110fa6) (w 0x1ecc027855b0396 0xfe203cc3e70002 0x2f43e94081905a 0x1384392821707ca))) (q (q (w 0x7342c4815b02fa 0x3140c7804f00f2 0x89404387810522 0x18cc36584bb111a) (w 0xc7c1b987e700ce 0x4040855b0ff2 0x1ac0ec826300de 0x1543fd82430002)) (q (w 0x10f40b18396809f 0x1fe411d82070b6a 0xdc2ad888d0522 0x63c02786bd04c6) (w 0x1543fd8001018a 0x7640b1829080cf 0x9ec0d587e70002 0x19e03380550ff6)))) (q (q (q (w 0x1ecc41688690a7d 0x7640b3807b00d7 0x1543fd800100ce 0xfb42d787f880ab) (w 0x1f4c24983e715ba 0x19e24287e7091e 0x411f82031119 0x1d02037c4e70baa)) (q (w 0xba41a282c90ac2 0x1e5c0378725004e 0x1f4c3ee84e70056 0xc7c250868f0d06) (w 0x6ac06280671022 0xd9c0c7848b02ce 0x123c24287e70f8a 0x1572013c0010922))) (q (w 0x247c52f86e703f6 0x27c3c081850d8e 0x4062818f0f66 0x1f9c24787d30baa) (w 0x2b890a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1982638),(4,133055806415001),(5,8389353535),(6,123160269013145),(7,139103993200816),(8,133055806660759),(9,14362001441),(10,1089984369185792081),(11,8634085135628683419739),(13,8633913992795529732231),(14,9298248998071374717084),(15,767559398716689967781463138326),(16,639039),(18,119309226336310),(19,1121529363087753233),(20,1013430325702033561),(21,846844687551502846938210836505),(22,1135040159487893660),(24,16711811248),(26,312062388658177574337356503205130870903863127562207249),(27,1982641),(28,15101296785),(29,11677450286),(30,23021349417705648235077504096291622469293209493526),(31,560806610869242433587018258229966793842713),(32,48362751964381782796779659),(33,16242163798),(35,28683330126456805725019873205296576615349806514182),(39,599201669141857207166947295258),(40,12349317265),(41,103367622220589221632466969),(42,1089903548235513882),(43,1441949),(44,66498447197151379519078544),(46,1135040159488016540),(47,873801142584434822),(49,76473487301159650810265711),(50,139103322104002),(51,16242171993),(53,1139543762404073648),(58,1112517215092334734),(61,16242262139),(64,1139539912368292016),(67,183),(69,14026924169),(70,16242163745),(71,74357941011906633402073300),(74,15704932475),(80,74962034901242087692312619),(82,1089973376620322967),(84,999897533634470030),(85,1139544310750339250),(89,138554170474671),(90,10537296016),(96,121510599082160),(98,1982527),(99,133051175854218),(101,1139545961964257458),(102,15570960529),(105,1117015862554927120),(107,516155),(112,2892087),(115,96768768565387),(116,1139534414675984544),(118,6957173540361199186782824117305369),(123,1089973924563861638),(127,122607761047606),(133,123159127793742),(140,1117005965943611470),(142,133052652208271),(144,14362787926),(146,1982518),(149,9335097457920578134192),(156,102262970736703),(171,122056126701718),(172,122056059527303),(174,1013431976714764441),(176,9335065933273479266464),(178,1286297),(179,16242131067),(181,139103322226845),(185,16242163832),(196,299617157098822182934086615072),(198,74357904082383091088539782),(199,1982583),(204,896305464738879200474060775435),(211,1121531563454685360),(213,16241401953),(216,9335038901779036651667),(219,9187442425692591358104),(220,11585037196439035723823),(224,128651518361697),(227,6715308475241908609047),(231,102266796621887),(235,11745362065),(242,1008926175781675104),(243,8264843959346414444571),(246,15705260155),(248,70730351788200823354433642),(249,1053965472737747040),(250,58491143595840572172175143684769849376),(251,76472860116370793707454624),(261,9298212957725321977899),(262,1990875),(263,974903),(268,2393539759583294891717242340556822),(269,12987070831177367224352),(270,999895334812565649),(279,16980344989),(280,6937411064062484277705970576605191),(282,76171477202652687275352091),(284,2596450523211359417449391061450808),(293,1053959972763656298),(294,981897980947685454),(296,11585104750433446215706),(297,11585104749883086422042),(299,1135043460169998426),(301,2596450522304369823761299306692634),(304,113811198836890),(307,2040052),(319,123709555286161),(321,1135043455203942416),(330,103366442352785),(337,116009685147786),(342,302207133539606031787214812046776286314518),(353,981886983818403975),(355,6369256027706776000641441565368346),(357,12618009843414642122777),(364,16980533468),(365,9335110971469111967950),(370,8191349783555661750414),(372,2596440612436383308479007469862934),(373,13355924648408021327914),(374,15839338672),(377,1135043458022514746),(378,96768768655499),(387,1139531116141191322),(390,32340979549718945017839630),(393,1094498969231999163),(394,70730351783723065270190218),(395,8707921672962785788108),(399,133056612122735),(403,264946674421302480245042307086),(406,128657827250299),(407,9335115465721481019580),(409,68010268631032906560807060),(416,133606502392010),(419,1117021365079072888),(422,12322920480632667160590),(423,16712098024),(425,136905507037410),(431,302093943650396725571251470398),(439,123708951314630),(445,1013426478418247825),(446,15237447501882203758617),(448,8302003221452083970208),(454,5132029053672526878334303860285644),(458,113643565487816607464349721),(459,4908897767164986788864317614178336),(462,981902380739747986),(463,15827788350986566361114),(464,6862873421734660751393),(468,16308986026),(473,13392831637457912545294),(478,8634085150470546735193),(479,1135035763991208032),(485,12618104419557713788998),(486,12618104419557713788950),(487,12618104419557713690646),(488,1135040161635336285),(490,119859250684024),(496,16979796001),(505,128655343706179),(506,16308986010),(510,1013430876867412128),(512,9335065932723790733506),(515,2040033),(516,133605831205053),(518,5010334596050506107764486566330528),(520,1013429226861772953),(522,113810192146567),(523,1053955572972249116),(529,12765696388745191374922),(531,12765696388745191309338),(532,100066296062006),(533,316948316947796188837672386582),(534,702628066148712473),(535,1053944577587634200),(538,120407261847691),(549,1049453076279591087),(554,138553096355963),(555,15827837888383175770134),(560,1135026963066347544),(562,1008919573678522415),(563,1139532215182966941),(564,16711614643),(565,1135030266232520860),(566,9335110969269954388122),(567,123705326944391),(568,4929204957636010165084883179339970),(570,12618009843415447429145),(572,2474746153001084556514479980462106),(573,12765628834750780792858),(574,9335065930524633088160),(588,12987084341976316444752),(590,12987084341976316444704),(591,12987084341976316379168),(592,12987084341976047943712),(594,1187873),(597,2596450522304369891319141471076394),(605,16242262243),(607,13872528070710259392600),(611,1089956880120029277),(612,9150512881256066572303),(633,63145347830456800377835441619514777626),(634,13356496618756112220227),(639,842273196279382070),(671,16980467932),(675,139104530120891),(677,130305953980587),(679,204517485224020),(681,1008927827197239452),(685,2072825),(689,3813588058843119104646487105776688494496792582),(703,138554706968699),(704,129207784661197),(705,12349472921),(706,9150422813660022513722),(709,1253521),(710,12483674158),(714,133606435258534),(732,626471412655433664724085383328),(742,12617932976),(754,133603280773274),(757,12617973913),(758,981886985562972214),(759,3449143),(762,3547451),(763,15237587132714522099774),(769,3514649),(770,3547417),(773,3547421),(774,138555177124016),(783,19608344156405100255375249569831239702),(786,3547439),(788,14905523218638552064018),(794,3547447),(795,3383611),(801,15938563407515485061182),(802,113643749955257344492765209),(805,16617114724944771795730637837180223498),(809,14942313105852063088706),(810,135255098466502),(813,133050705985670),(818,1053922586415644778),(822,3514703),(825,70730351788228314701971594),(826,73450951463258936370118850),(828,3383639),(831,3514711),(833,3383643),(834,3416411),(837,3514715),(838,309520677191744295699076333600),(847,1053945679448522926),(854,3416427),(858,8302034753247082201248),(861,38690090862199362336251929),(865,8634071641874916573391),(877,2596450523211359444474287360557112),(878,1053962173397459034),(879,15348267597156779409470),(880,15495841549746455822398),(882,15790989454925808648254),(891,1990881),(966,1053965470590263392),(970,8301962670360115675270),(983,68010268644552503817666713),(990,8302034753245873963161),(997,1310865),(1009,128656685785135),(1023,121510599205058),(1025,3449209),(1029,40878345185219534017054552869594128406),(1031,2596450522304369846279847602012192),(1032,2596450522304369846277648041885728),(1033,1053965471932342368),(1037,128657491705979),(1038,138554170417353),(1039,136351656632407),(1040,136353804632183),(1041,123709958095056),(1043,11745443985),(1045,8302021228151058964634),(1050,123709555335328),(1051,1818839),(1052,123709487784078),(1056,819733752497750062),(1057,3514721),(1061,15100756110),(1062,3416379),(1063,1117015867520983130),(1066,1008886590141939808),(1068,12617900185),(1069,1139534415615557826),(1072,3088727),(1073,819735405792378934),(1077,102816149790859),(1078,2892119),(1079,113811266068650),(1080,14315123807345938333762),(1081,1117021364273741935),(1082,1013429225385042039),(1084,120407261913235),(1090,999895334879674507),(1092,113811198787734),(1094,12617973935),(1095,1135035762783256687),(1096,2596450522304369688634067220054038),(1100,1139534415615631438),(1101,37782916796570231252451357),(1103,138555109933185),(1104,1117015865105063990),(1105,972878685320454280),(1111,8966176093292985958600),(1112,1053965469784858720),(1113,1135030266030686301),(1114,102816552321087),(1118,2023510),(1119,12550873242),(1121,2039897),(1122,247607956756593337525648572422),(1123,11878776878),(1125,1843376),(1128,11745411214),(1130,316948317316753594907674402878),(1133,9150593955393597546551),(1136,8707872122370828664976),(1156,15100756118),(1158,93697912764113224678694934),(1161,12617908381),(1165,1013431426891710658),(1169,1441952),(1172,74961702850856956909060248),(1175,12617777297),(1179,3186787),(1189,103366442328217),(1190,2028466291749516060052333485178886),(1192,123709286916290),(1195,12765709902292852490266),(1200,135256239522002),(1205,16980050077),(1211,10738671761),(1215,16309379282),(1218,37481017396572899777249346),(1231,139098959618193),(1232,1139544312226996437),(1233,1108013066850058414),(1234,1013431976244936864),(1237,2040030),(1238,1990878),(1250,2028466291749516073565333873770506),(1258,7158129430352400441490),(1259,1108009764959674503),(1262,136901010129049),(1271,215),(1277,15839338695),(1284,999912927468372113),(1287,84122774093878),(1288,113811266068615),(1289,1053955574717079606),(1290,819740352722198582),(1291,133606435012778),(1292,1053944579198673062),(1298,1013431425616593053),(1307,12550791321),(1313,8080606260471344087182),(1314,1507485),(1315,968387731150725259),(1317,8191291231260800049294),(1325,136904365752494),(1326,963870386017198219),(1337,1108019114164035762),(1338,138554170474672),(1339,2028466291749516073564784185065478),(1340,106664373141647),(1341,8670843516337842946223),(1343,703177750375228977241928114187),(1346,995415378779332754),(1347,1990871),(1348,134156727763122),(1349,123705327009934),(1356,139103993397424),(1359,12617908369),(1361,1433760),(1362,11745362073),(1367,12550668445),(1383,100067436838928),(1385,1117015867252736089),(1394,9076888084033354252462),(1402,1433633),(1404,1466543),(1405,12617932960),(1406,1466401),(1409,139102986404016)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2095307 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x13842c4822b0249 0x1f9c0d5818f0056 0x7642c1402b890a 0x76411d858280df) (w 0xac392800100f3 0x19e440180270ff2 0x1a6c34786930c6a 0x19c40884a1063e)) (q (w 0x122c0b380c5031e 0x12443e283670356 0x1c92013c4850fce 0x9c0a3814f154a) (w 0x9e24287e70002 0xae0ed815f1245 0x9e00080270e0a 0x63c40883ed02e5))) (q (q (w 0x6ac013808d018a 0xc2021c0270086 0xc6021803706c2 0x89439283fb0471) (w 0x63c13d828d10b2 0x1fe40d58001018a 0xdc29a84e10062 0xe5a033c04306c2)) (q (w 0x3140b68169098e 0x1fe42498027011a 0x19c3fd89230062 0xc60218037002a) (w 0xdc018844b0a69 0xc6000804306c2 0x59c03d806b0afd 0x19e1378a7a8087)))) (q (q (q (w 0x403d87b30086 0x20400740318062 0xc601b8030801f 0x362021c15504c1) (w 0xc1c1b885790362 0x1f7400e80630bae 0x3bc07c888904c2 0x2343d9824300aa)) (q (w 0x44378191004e 0x3dc444401d8e82 0x9c000801110d6 0x74077804280c7) (w 0x614031879700aa 0x1f40c881cd1422 0x9c046800110de 0x2a6200ec0370062))) (q (q (w 0x15a021c5d7099a 0x152c4704063806e 0x22f405e82ad0616 0x26ac2eb883715a6) (w 0x1b402a80f90fba 0x63c0e481cd0322 0x124c013808d0002 0xc7c39280370356)) (q (w 0x21c3c080630e82 0x172035c031003a 0x9c031806b0086 0x90c018831f006e) (w 0x182c53f405d803a 0x2ec34d8957008e 0xf424f86370d06 0xf44134803f1136))))) (q (q (q (q (w 0x4443fd87410fba 0x10c38280150202 0x72441389d502fa 0x174077804f0322) (w 0x1ec43a880870f02 0x23400081b50f66 0xdc2e281ab004e 0x1f14290831f0e4a)) (q (w 0x1e5a01ec031003a 0x7418f803d00ce 0xdc01880010f66 0x9c0088157003b) (w 0x8c18a831e8023 0x47432d819f039a 0x4408b810f13aa 0x9c00087b310d6))) (q (q (w 0x13a008c0370062 0x418f886f0322 0x17140d58027011a 0x443cb80370062) (w 0x21bc0c880548047 0xdc0088797011a 0xf607780270002 0x1a6c348860b0069)) (q (w 0x1fec1e88269093e 0x7244ea80430222 0xf400a804f0322 0x31c10e87050046) (w 0x6d43d980ef01ce 0x17140d5808d0002 0x243a080370062 0x443cb8027003a)))) (q (q (q (w 0x30c016813e802b 0x72c0e4811d0086 0xd601380090002 0xb4236851711c1) (w 0x3e410e813f0fba 0x6440d08055018e 0x124c0468001006a 0x740048741006e)) (q (w 0x540088797004e 0x22240d080c6805b 0xdc000802d10de 0x290a016c015003a) (w 0x3e406387dd009a 0x8c437807d1112 0x1e5c00a802d063e 0x7400487410022))) (q (q (w 0x9c00087b3006e 0x232c3f340018062 0x1eba000c0370002 0x26b4000400982de) (w 0x11041b184988023 0x17742ad8726802b 0x2aa00ec5db0e52 0xa341d488bf04b2)) (q (w 0x8e00081d904e6 0x4200ec01d0e3d 0x57c50440278922 0x151c000402d8922) (w 0xd624280108063 0xde22784850719 0x58201ec55b0141 0x58201fc48508fa)))))) (q (q (q (q (q (w 0x113c24280e903ee 0x70401a87e48087 0x1e442ed820a808f 0x11c0cb81b5007a) (w 0x297400c807e807b 0x6604389091096 0xb0c3ca80a301b1 0x4aa00cc0870032)) (q (w 0x1eda023c92f03ba 0x1f22026c7bb0bb2 0xd401e404f8232 0xf40c883a8807b) (w 0x27bc018403d8002 0x1760e087e480ab 0x11a2031c5eb0039 0x16ca033c89f047a))) (q (q (w 0x2a1c25d89a30a52 0x19c0da857900d7 0x18a036c201010e 0x48404388a1017a) (w 0x156c0fd808700da 0x294054406380ce 0x132424889ad03f2 0x2312036c08700b6)) (q (w 0x94c13280f501e2 0x6f430e884d0372 0x16ec0bf818100da 0x1ed40ef85c10b7e) (w 0x156c3cc87530fe2 0x16fc2de861e80db 0x1b43a1407b8b82 0x1ec0fd805d148a)))) (q (q (q (w 0x77c043855b1142 0x47c129406d807a 0x180c42680dd0372 0x2b4c10a86330c5e) (w 0x56c46d873d003a 0x1e441478147148a 0x16ec018806d0bba 0x7440ef85c10b7a)) (q (w 0x7ec04388a103ba 0xf402e80670ab6 0x21c035401d80c6 0x19c00e85790402) (w 0x58c57d401d836a 0xcbc299401d803a 0x1732031c2b10a3a 0x12ea00ec1fd003a))) (q (q (w 0x21c2738a5b069e 0x1ae44f81b500cf 0x232c035406d880e 0x1fdc2ec87f480f7) (w 0x6d4137869e80ff 0x8d423d4081803a 0x10f448d8a2504ae 0x12142584083809a)) (q (w 0x2b92042c32706c2 0x24a42968471081a 0x11fc01484b10d6a 0x20c1fe808504ae) (w 0x1840de861d0d0a 0x21c2e085bf0672 0xf40e88163036a 0x1ec0ee8283009a))))) (q (q (q (q (w 0x1b404082f300fe 0xa3a014c06b103a 0x16c11d830d04c6 0xb943618929046a) (w 0x12c415b891b144a 0x120c1b98835134a 0xbcc40e8029009e 0x1b4026807f0102)) (q (w 0x1ac03d81d102c6 0xa841b7879e8053 0x117c01b404d853e 0x58c0b040378052) (w 0x62027c485009a 0x100401880c103ba 0x6d40048037009e 0x113c22f804d090a))) (q (q (w 0xde014889908c6 0x62027c0650051 0x58402180310822 0xe0c0b1816b007e) (w 0x6d4027882306f2 0xa401b804d090a 0x9ec2af85b48033 0x201bc51d056e)) (q (w 0x17743db403f85b2 0x9c08540438f56 0x15cc00040198032 0x14cc176832e809b) (w 0x18454f80d2809f 0x16ec1d984f880cb 0x834000406b8b7e 0x1ac17e884f00db)))) (q (q (q (w 0x17400c803d06c2 0x2035c0290ab6 0x1fe2d9807b8ab2 0x13dc25a804d1345) (w 0x7440de861d0d5a 0x16fc2dd84e90a6a 0x17401e81b50b82 0x2a22040c06b010e)) (q (w 0xdc15b83c30772 0x6f40e8853300c6 0x12d427b86b30c4a 0x20400085730196) (w 0x17042df85bb00d6 0x10c02e801d007a 0x76014855b04f6 0x18403281dd01a5))) (q (q (w 0x74285807e806f 0x156c00c827b006e 0x6600086f70052 0x115a00eca170001) (w 0x19d40004029870e 0xf64578000806f 0x202ec16f0f79 0x176c3dd40638aaa)) (q (w 0x18c13340658f56 0x9ec28b807e80c7 0xd4031889f0032 0x764021804e8033) (w 0x13e2e080190076 0xee4035ca890001 0x2be428e8043056e 0x6401d888d040e))))))) (q (q (q (q (q (q (w 0x154a021c04f0b82 0x6401d81d91226 0x16d4021806d0b82 0x6401d888d040e) (w 0x20dc01140438b82 0x8e2e080190076 0x175c01184cd1431 0x12b4242800f0a6a)) (q (w 0x170400c803b0522 0xec0ec80431606 0x9ec2ad85c10032 0x170400c88c6801f) (w 0x64551803a8047 0x3c44f81630b82 0x10c0ad89dc8087 0x170400c803b03b2))) (q (q (w 0x19411e81b6809f 0x13c021800f080e 0x7640d3400f8046 0x6401d856b001e) (w 0x3e00080430b82 0x19ca00cc5e50001 0x14a418b40238916 0x25842ca839d056a)) (q (w 0x175400289d7030e 0xc4a002c4b9091e 0x1ca2021c4b9091e 0x1e6a027c7230b32) (w 0x150c00040658272 0x2062a2800080ff 0x1282041c4b90001 0x3c24e4085801e)))) (q (q (q (w 0x23600785888113 0x2048c39b0001 0x3c24c40938732 0x26600782e8812f) (w 0x224204dc00f101d 0x25fc000409d801e 0x28600785f6813f 0x190a051c00f0db5)) (q (w 0x3c37040a5801e 0x2a600786de814f 0x2352055c00f0dc9 0x3c35d40ad801e) (w 0x2de4d080008163 0x205dc3410001 0x3c408408f811e 0x316007880a8183))) (q (q (w 0x1912063ca730001 0x258400040c9801e 0x33e00784f28197 0x10aa068c00f097d) (w 0x102400040d3801e 0x36e00781f481ab 0x96a071c00f0471 0xc4c00040e5801e)) (q (w 0x3ae00784aa81d3 0x2078c3530001 0xea400040f387ea 0x3de0c6800081eb) (w 0x2007c00f0029 0x10c0004005800a 0x56242815c8003 0x10e3bc800b0f09))))) (q (q (q (q (w 0x2c223839f0155 0x82405740fb8a42 0x33c12841018126 0x167407c844704d2) (w 0x173c291803a819f 0xec00587608207 0x1943c7400b8eda 0x4ec172406581ae)) (q (w 0x10d443141098922 0x1c44378815910f2 0xc43c240ff81fe 0x1cbc0a5877a8217) (w 0x4363b9846710b6 0x52c378899f0e5d 0x11a087c147029e 0x1bc413f837b05e2))) (q (q (w 0x1dec231872f0292 0x1c4408682b3021e 0x11e1f081470ee6 0xe60a580390ef5) (w 0xf8438880470e5e 0x4340a3899e821b 0x9f410385b8821b 0x44611d8710821f)) (q (w 0x53c3bd8485021d 0x1bc402381470222 0x9f4489896b021a 0x1dec242805c821f) (w 0x1cbc0a4814d0e22 0x11c08686f1021e 0x121435a40478ee6 0x17615a81470ee6)))) (q (q (q (w 0x1bc2086c1d70019 0x52c388814d0b16 0x176397805d0ef6 0x1c42087c14712ed) (w 0xe6397810f0072 0x1c443bd84110029 0xe43788149029a 0x5602e872f0ee6)) (q (w 0x52c0a6841f01fd 0x11c0a3877b08d6 0x11ba01cc72f002a 0x228c177802f0116) (w 0x121420982410966 0x3ec00e877e805f 0x1dcc3ff88350eea 0x51c01788391042))) (q (q (w 0x1243c28a1501de 0x283c08a87790096 0x1bc40a487111516 0x11c01c884b094a) (w 0x1dfa00ec72f002a 0xcd43ba80fb006e 0x7400484b30212 0x3bc50a81150ef2)) (q (w 0x2a2c4258821141e 0x11c3c287731072 0x524388802f090a 0x5401c84a50de2) (w 0xf3a00ec1470e5e 0x1dd405c83cd138a 0xcc03980710f2a 0xe3a4877d0006)))))) (q (q (q (q (q (w 0x10f423d80bb0efd 0xb1a017c3350652 0x210420a84ff0176 0x55c077802f0eea) (w 0x1a2c2fa8003141e 0x166c05580a50cfe 0x101443a87790242 0xca419a83e7004a)) (q (w 0x24259831d089a 0x11c3c284290ee6 0x1bc40a48711090a 0x1cbc00a8039094a) (w 0x228a001c01d028e 0x1ffc00e808b0476 0x52438887730006 0x1cbc00a84a50de2))) (q (q (w 0x260b28003828e 0xa00ac1df0101 0x1dec0a78acf00ae 0x1aa004c0090e22) (w 0x11744a88381150a 0xccc0ee80b500b2 0x29140fd8207040a 0xc0a3877304f2)) (q (w 0xc02b8009090a 0x74083882a803b 0x2400181470ee6 0x1b7422284168007) (w 0x764fd86548013 0x1e42012c1e70fb1 0x152400a402f8742 0x2dc00e82b6802b)))) (q (q (q (w 0x20c2c0804d0a2e 0xce1428042803b 0x1e4401783670109 0x8606b86f30042) (w 0xbe1e688610119 0x134c10c81df00fd 0x1f6201bc17d0572 0x1f0201cc0cf00da)) (q (w 0x18940de8061004e 0x22c437f8197014a 0x7440ec81dd0076 0x83c06b878d0fca) (w 0x10e3c880870ef6 0x8ac25a82b90189 0x2b4c1758053017a 0x1f6409087c10e3e))) (q (q (w 0x1b44f78491001a 0x156c3f4804d0022 0x1dec10780390fd6 0x35c01d8197010e) (w 0x7e05e801e8073 0x1a2c33f80390fc9 0x17d405086d30156 0x22c405486ad014a)) (q (w 0x21c3bd820f01ae 0xe402b873c8073 0x221452380d88073 0x6a400d800701ce) (w 0x124403e886f039a 0x1140e3890c800f 0x11e0d480e705ea 0x7c05780930241))))) (q (q (q (q (w 0x5f453c81350262 0x17bc02381c90396 0x1fa40038813014e 0x1c7c11e8af9040a) (w 0x1eac112892302b6 0x21c3bd820f01ae 0x10c3c687910072 0x77c0808120800f)) (q (w 0x35c10b8213017a 0x156c3064047841e 0x17bc02388db0093 0x4d40988855014e) (w 0x5f400d881300e2 0x35c0e4886f0396 0xa4c043877b041e 0x1c037871f051a))) (q (q (w 0x1e343c880430072 0x94403680248037 0x236c10b862f109a 0x1140e3817d0092) (w 0x6440d480e705ea 0x1dec10780d70036 0x1c7c1498057010e 0x1e343c8803900de)) (q (w 0x10c003828d04c6 0x6e4f78031000f 0x292c53a80750bad 0x124403e801b03b2) (w 0x122c1518144804b 0x21ac3ec81170046 0x1c0ec88d1002e 0x8a01cc7eb004a)))) (q (q (q (w 0x1c00b87d90122 0x1c403b813110aa 0x9455187eb0072 0x1e3f281030036) (w 0x29dc19d80bf079d 0x125c1b280e5084e 0x15a4055868b0cfe 0x138402684dc8037)) (q (w 0x65c07a87868047 0xa642cc80eb0322 0x40c2b38285053a 0xfc40174025836a) (w 0x1c542708225017a 0x9bc51b8a75111a 0x1ee4012875903b2 0x4424780310f42))) (q (q (w 0x962b384ef0536 0x156c27380b300cd 0x9627780250f6a 0x1634081819701d5) (w 0x13bc1f9829d0532 0x1e72017c78701ae 0x16c299834d06a2 0x64427a81cb0a16)) (q (w 0x2a4075866d0d5a 0xa7414c82970156 0x12443ce403989de 0x13bc1f980390a42) (w 0x83c01781d901ae 0x9600880250f0e 0x1eb404180e90021 0x1ee2017c9ef004a)))))))) (q (q (q (q (q (q (w 0x108c21e8443045e 0x19ec07c86850e66 0x1ed41f683cb08f2 0xa6c14c829701e2) (w 0x122c3d487a50b46 0x27bc3d08011090a 0x20c0178787041e 0x1dc2012c0250f5a)) (q (w 0x2772012c025010e 0xc43f5402f82da 0x110421f89848073 0xe1c0354043804a) (w 0x48423a8af900f6 0x1dbc03c871313de 0x21b4010404581ae 0x1e43c88585008a))) (q (q (w 0x21c06b802b0ab6 0x192010c1d91196 0x42010c02100da 0x22d413780190266) (w 0x2a010c0870042 0x21c010806d0066 0x8402a81ce8017 0x14fa005c00b010e)) (q (w 0x20c06a402185b6 0xfbc042402b911a 0x116012864a8067 0x85a023c00b0429) (w 0x2c04d40498016 0x156005868c8097 0x28202cc00b0139 0x2c051405b8016)))) (q (q (q (w 0x18600580a480bb 0x2aa032c00b0151 0x2c05640678016 0x1be012865280db) (w 0xea012c02510e1 0x2c060403b8016 0x1ce00580c480e3 0xd7a03ac00b01c5)) (q (w 0x2c01b40778016 0x7e005801e806f 0x11a005c00b0035 0x5402c401b83be) (w 0x1594029401580ba 0x7e2b2801e80a7 0x3da02cc5650311 0xc040cc404d809a))) (q (q (w 0x1494551803a80f7 0xd9c3e586e880fb 0x1f40338843012e 0xc3938567028e) (w 0x1ca438e844308c2 0x1fe04180c680fb 0x149425280270df1 0x9e0a78af50076)) (q (w 0x25a040c0830195 0x9c23240859086 0xbe0ee802e8117 0xa52048cafd0129) (w 0x24e11d8279028e 0x1fd40be802300e9 0x2f4112823d0092 0x92c03086350efe))))) (q (q (q (q (w 0xb2c15c8051010e 0xef401380670cfe 0x4c24980930e46 0x21c125877f0122) (w 0x252c391402393de 0x9e40118703029e 0x1c0c0a787230476 0x122c0f840238046)) (q (w 0x50402081428093 0x534381814700d2 0x8c39f814b0e46 0x19c00580848083) (w 0x1f0c077803b0fc6 0x30c016813f043a 0x1d3c0ac80410cca 0x1dfc04880130fda))) (q (q (w 0x11144f780870496 0x52c39180490fb6 0x1cfc0a3814d0e06 0xbc3fa402d8046) (w 0x1c8c086802d07da 0x1cfc0a6814b0e06 0x51c4f780130046 0x10f401f40138926)) (q (w 0x18d400d806a8047 0x22402c869b0a92 0x224070801e8037 0x15c50c800902fa) (w 0x3ca004c1d90062 0x230c569402d820a 0x23a017c485091e 0x1754041803d0566)))) (q (q (q (w 0xf62458491091e 0x15402580230ff9 0x207c01787df07aa 0x8e24780870242) (w 0x11143c2896b0859 0x894115877900aa 0x36a01fc121103e 0x12442a785a5019a)) (q (w 0xb741d7806f0d7e 0xfc03a805d09c2 0xd8442186c501a2 0x1c4033805b0642) (w 0x48440f802f0096 0xfe011848f010e 0xae4020c08300e5 0x8ac05e85d50596))) (q (q (w 0x18a41b1806e8093 0x3441ca83b103c2 0x37402380330112 0x181431a868f0d8a) (w 0x124340867901da 0x8ac248824d01a6 0x11542f685a5017a 0x207c0178023007e)) (q (w 0x8e24780870242 0x8e011881b007d 0xdf2010c0830041 0x22400d868f070e) (w 0x35403f828c8037 0x20c01d81d915f2 0x12443e380338a4a 0x1754020403f8baa)))))) (q (q (q (q (q (w 0xea023c2b90083 0x8ac3ba85250056 0x1dd2015c087044a 0x10a028c5d50066) (w 0x86c06880c905be 0x1a3c36280df0112 0x26434086790c0a 0x2f402380bd0596)) (q (w 0x1efa021c48f0242 0xac02880430066 0xbc2ea803f0922 0x123c0438121103e) (w 0x110c447402b8046 0x2f4115801b0012 0x21cc3f18a130076 0x8c01584910dba))) (q (q (w 0x21c090881f005e 0xc43fe4009891e 0x22011c7df00aa 0xb4459402b8002) (w 0x2f4115801b0062 0x8c02a810b005b 0x21c090881f0012 0x1de201fc48f005e)) (q (w 0xbc011803f005a 0x123c0438121103e 0x5c08140238012 0x1ff2016c77f0216) (w 0x1fd40188103002e 0xc4248888e802f 0x5c115801b0886 0xbc015802d017a)))) (q (q (q (w 0x123c0438121103e 0x17a00bc0230012 0x76413780191422 0x1f6c00d81031166) (w 0x2f401880010dba 0x1e9c3ef87790456 0xbc0048023002e 0x123c0438121103e)) (q (w 0x19c01480148003 0x11c02940098baa 0x7cc2d1859b01da 0x5605e822b0fb2) (w 0x7c002817d0099 0x1a0429286350076 0xae424880530f82 0x2f400a80090082))) (q (q (w 0x1dec115848f0242 0x2f400a8009000e 0x123c090877b0456 0x207c01780010fd2) (w 0x122c24780870242 0x11d41c380808003 0x2abc1ea80670cfe 0x51c40f85d50e86)) (q (w 0x123c04381210006 0x56000814b004e 0x2342a484e10079 0x12433c86c5072a) (w 0x5411580090456 0xc05e881f005e 0x9c24780870242 0x24dc03d40158002))))) (q (q (q (q (w 0xaec1c4894d004a 0xb2c23a800f0462 0x210c356879905fa 0x2abc3e3866d0cfe) (w 0x1d0c248806700ca 0x1f7c3f88753068e 0xc0a3881f005e 0x9c24780870242)) (q (w 0x122c00a80130296 0x7b4004400f8002 0x122c00a800f0456 0x2f440f802f004e) (w 0x21c09080010006 0x166c01c400f891e 0x4e3ec848f03ca 0xe1c01b85490161))) (q (q (w 0x104002809f009a 0x24248808b0076 0x207c01785d50026 0x8ac2478121017a) (w 0x4001800f0fd2 0xefa002c48b010e 0x1c004832d0062 0x3c3f4822b000a)) (q (w 0x207c0008003017a 0xbc24780870242 0xce40104001890a 0xe0008717003a) (w 0xc002c4910e31 0x8bc38540038002 0x152003c43d088a 0x121438f807d0066)))) (q (q (q (w 0x159401785d50e3a 0x21c247871b0e4e 0x122c00080030e52 0x10ba001c001000a) (w 0x1ca2004c04f0062 0x1c7402a804b000e 0xbc242848b0e3e 0x2438d87270aca)) (q (w 0x3e24780010006 0x1c8c00785210009 0x158a002c0010006 0xd9407e8231008a) (w 0xe241c5800b06c6 0x1dc389866d0cfe 0x1c018806700da 0x1c7403e852105fa))) (q (q (w 0x1244245871f0e32 0x1c440048005090a 0x15940018723010e 0x1c84386871b0e4e) (w 0x18c017848f0002 0x403c800c8003 0x11006a 0x0)) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1.H4 := by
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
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
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z885 := (m.upC 17 0 [16, 19] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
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
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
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
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1724 := (m.upC 33 0 [37, 49] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1755 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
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
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h57 h79 h86 h90 h95 h96 h115 h120 h125
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u90 (R u82 Z903 82) 90)
  have u84 := (R u90 (R u82 Z907 82) 90)
  have u114 := (R u90 (R u82 Z914 82) 90)
  have u26 := (R u90 Z1288 90)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u51 := (R u115 Z2594 115)
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u120 (R u96 Z3299 96) 120) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u119 := (R u127 (R u120 (R u115 Z2837 115) 120) 127)
  have good : Claims4 f s2095307 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u90 (R u82 Z1323 82) 90),Z2254,Z3434⟩,⟨Z353,(R u63 Z1566 63),(R u127 Z2414 127),Z3724⟩,⟨(R u79 Z645 79),Z1868,Z2736,Z3910⟩,⟨Z934,Z2055,Z3074,(R Z4047 u57 57)⟩⟩,⟨⟨(R u65 Z129 65),(R Z1392 u95 95),Z2283,Z3540⟩,⟨Z429,(R u98 (R u65 Z1692 65) 98),Z2460,Z3773⟩,⟨Z694,(R u34 Z1916 34),(R u63 Z2820 63),Z3932⟩,⟨Z1065,Z2115,(R u63 Z3139 63),Z4081⟩⟩,⟨⟨(R u65 Z225 65),(R u96 Z1439 96),Z2331,Z3602⟩,⟨(R Z534 u15 15),(R Z1769 u51 51),(R u34 (R u18 Z2560 18) 34),Z3849⟩,⟨(R (R u79 Z774 79) u95 95),Z1964,(R Z2959 u125 125),(R Z3958 u57 57)⟩,⟨Z1155,(R u98 Z2158 98),(R u63 Z3236 63),Z4105⟩⟩,⟨⟨Z310,(R (R Z1499 u95 95) u125 125),Z2370,Z3661⟩,⟨Z599,Z1824,Z2647,Z3883⟩,⟨(R u79 Z812 79),Z2011,(R Z3012 u114 114),Z4024⟩,⟨Z1247,Z2220,Z3318,Z4132⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u90 (R u82 Z1331 82) 90),Z2259,Z3456⟩,⟨Z385,(R u96 Z1646 96),(R u127 Z2422 127),Z3738⟩,⟨Z650,Z1881,(R (R Z2752 u119 119) u125 125),Z3917⟩,⟨(R u115 Z963 115),Z2065,Z3096,Z4052⟩⟩,⟨⟨Z148,Z1403,Z2302,Z3560⟩,⟨(R u65 Z449 65),(R u34 Z1724 34),Z2466,Z3800⟩,⟨Z720,(R u98 Z1936 98),(R u120 Z2898 120),Z3939⟩,⟨(R (R Z1074 u81 81) u86 86),(R u34 Z2122 34),Z3199,Z4085⟩⟩,⟨⟨(R u65 Z237 65),Z1455,Z2345,Z3620⟩,⟨(R u79 Z545 79),(R u115 Z1780 115),(R u115 Z2624 115),Z3861⟩,⟨Z788,Z1982,Z2965,Z3983⟩,⟨(R (R Z1177 u95 95) u119 119),Z2170,(R u63 Z3241 63),Z4113⟩⟩,⟨⟨(R u79 Z328 79),Z1510,Z2377,Z3682⟩,⟨Z615,(R u98 Z1829 98),(R u120 (R u115 Z2679 115) 120),Z3895⟩,⟨(R u96 Z817 96),Z2029,(R u63 Z3037 63),(R Z4031 u57 57)⟩,⟨(R u90 Z1265 90),Z2224,Z3325,Z4139⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1343,Z2267,Z3491⟩,⟨Z404,(R (R u96 (R Z1656 u95 95) 96) u128 128),(R u127 (R u79 Z2428 79) 127),Z3759⟩,⟨(R u79 Z657 79),Z1893,Z2773,Z3923⟩,⟨Z1023,Z2093,(R Z3119 u128 128),Z4056⟩⟩,⟨⟨(R (R Z191 u66 66) u84 84),(R u90 Z1423 90),Z2315,Z3575⟩,⟨Z460,(R u98 Z1735 98),(R Z2485 u128 128),Z3808⟩,⟨(R u79 Z752 79),(R u98 Z1943 98),(R (R u120 (R Z2907 u119 119) 120) u128 128),Z3945⟩,⟨(R u18 Z1087 18),(R u34 Z2135 34),(R (R Z3224 u125 125) u128 128),(R Z4097 u57 57)⟩⟩,⟨⟨Z247,Z1471,Z2359,Z3637⟩,⟨(R u79 Z551 79),(R u115 Z1792 115),(R u115 Z2634 115),Z3868⟩,⟨(R u79 Z804 79),Z1993,Z2992,(R Z4011 u57 57)⟩,⟨Z1182,Z2196,(R u63 Z3246 63),Z4119⟩⟩,⟨⟨(R u79 Z340 79),(R u96 Z1529 96),Z2382,Z3703⟩,⟨Z624,(R u98 Z1839 98),Z2704,Z3901⟩,⟨(R u96 Z823 96),(R u120 Z2043 120),(R u127 Z3051 127),Z4036⟩,⟨Z1273,Z2233,Z3335,Z4149⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1367,Z2272,Z3524⟩,⟨(R u1 Z420 1),(R u34 (R u1 Z1666 1) 34),Z2456,Z3763⟩,⟨Z663,Z1901,(R u120 Z2782 120),Z3928⟩,⟨Z1043,Z2106,(R u63 Z3126 63),Z4063⟩⟩,⟨⟨(R u1 Z207 1),Z1430,(R Z2326 u125 125),Z3591⟩,⟨Z512,Z1746,(R u115 Z2525 115),Z3823⟩,⟨(R u79 Z759 79),Z1958,Z2941,Z3950⟩,⟨Z1151,(R u98 Z2148 98),(R Z3229 u128 128),Z4101⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),Z1490,Z2365,Z3644⟩,⟨Z562,(R u34 Z1803 34),(R (R u115 Z2642 115) u119 119),Z3878⟩,⟨(R u79 Z808 79),(R Z2007 u119 119),(R u90 Z2998 90),Z4020⟩,⟨(R u120 (R u96 Z1217 96) 120),Z2216,(R u63 Z3265 63),Z4124⟩⟩,⟨⟨(R u79 Z344 79),(R u96 (R u90 Z1538 90) 96),(R u63 Z2394 63),Z3716⟩,⟨Z628,Z1854,Z2724,Z3906⟩,⟨(R u18 Z885 18),(R u120 Z2051 120),(R u127 (R u115 Z3061 115) 127),Z4040⟩,⟨(R Z1287 u81 81),Z2241,Z3384,(R Z4165 u57 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u90 (R u82 Z1325 82) 90),Z2255,Z3437⟩,⟨Z362,(R u63 Z1568 63),(R u127 Z2416 127),Z3733⟩,⟨(R u79 Z646 79),Z1872,(R (R Z2747 u119 119) u125 125),Z3913⟩,⟨Z960,(R u120 Z2057 120),Z3092,Z4048⟩⟩,⟨⟨(R u65 Z130 65),(R Z1393 u95 95),Z2297,Z3542⟩,⟨(R u65 Z443 65),(R u98 (R u65 Z1694 65) 98),Z2461,Z3774⟩,⟨Z695,(R u34 Z1917 34),(R u63 Z2821 63),Z3935⟩,⟨Z1069,Z2116,(R u63 Z3140 63),Z4082⟩⟩,⟨⟨(R u65 Z231 65),Z1447,Z2332,Z3606⟩,⟨(R u79 Z539 79),(R Z1770 u51 51),(R u34 (R u18 Z2561 18) 34),Z3854⟩,⟨(R (R u79 Z775 79) u95 95),Z1965,(R Z2960 u125 125),Z3959⟩,⟨Z1156,(R u98 Z2160 98),(R u63 Z3237 63),Z4109⟩⟩,⟨⟨Z316,Z1500,Z2371,Z3670⟩,⟨Z609,(R u98 Z1826 98),Z2667,Z3884⟩,⟨(R u96 (R u79 Z813 79) 96),Z2013,Z3018,Z4025⟩,⟨(R (R Z1260 u26 26) u57 57),Z2221,Z3319,Z4133⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),(R u90 (R u82 Z1332 82) 90),Z2261,Z3458⟩,⟨Z386,(R u96 Z1649 96),(R u127 (R u79 Z2424 79) 127),Z3739⟩,⟨Z652,Z1886,Z2753,Z3918⟩,⟨(R (R Z964 u81 81) u84 84),Z2077,Z3111,Z4053⟩⟩,⟨⟨Z158,Z1404,Z2303,Z3561⟩,⟨(R u65 Z450 65),(R u34 (R Z1729 u2 2) 34),Z2472,Z3801⟩,⟨Z721,(R u98 Z1937 98),(R u120 Z2901 120),Z3941⟩,⟨(R u18 Z1081 18),(R u34 Z2125 34),Z3200,Z4086⟩⟩,⟨⟨(R u65 Z238 65),Z1464,Z2356,Z3632⟩,⟨Z547,(R u115 Z1789 115),(R u115 Z2628 115),Z3863⟩,⟨Z790,Z1983,Z2977,Z3995⟩,⟨(R (R Z1179 u95 95) u119 119),Z2191,(R u63 Z3243 63),Z4114⟩⟩,⟨⟨(R u79 Z331 79),Z1520,Z2378,Z3684⟩,⟨Z616,(R u98 Z1836 98),(R u115 Z2681 115),Z3896⟩,⟨(R u96 Z819 96),Z2039,(R u127 Z3045 127),Z4032⟩,⟨(R u90 Z1267 90),Z2228,Z3327,Z4140⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1363,Z2268,Z3493⟩,⟨Z406,(R (R u96 (R Z1657 u95 95) 96) u128 128),Z2435,Z3760⟩,⟨(R u79 Z658 79),Z1894,(R Z2776 u56 56),Z3924⟩,⟨Z1025,Z2096,(R Z3120 u128 128),Z4057⟩⟩,⟨⟨Z194,(R u90 Z1424 90),(R Z2323 u125 125),Z3578⟩,⟨Z472,(R u98 Z1736 98),(R Z2486 u128 128),Z3809⟩,⟨(R u79 Z754 79),(R u98 Z1944 98),(R (R u120 (R Z2909 u119 119) 120) u128 128),Z3947⟩,⟨(R u18 Z1094 18),(R u34 Z2137 34),(R (R Z3225 u125 125) u128 128),(R Z4098 u57 57)⟩⟩,⟨⟨Z249,Z1473,Z2361,Z3639⟩,⟨(R u79 Z555 79),Z1794,(R u115 Z2636 115),Z3873⟩,⟨(R u79 Z805 79),Z1999,Z2994,Z4013⟩,⟨Z1185,Z2197,(R u63 Z3247 63),(R Z4121 u57 57)⟩⟩,⟨⟨(R u79 Z341 79),(R u96 Z1530 96),(R u63 Z2385 63),Z3704⟩,⟨Z625,(R u98 Z1840 98),Z2710,Z3902⟩,⟨(R u18 (R u1 Z836 1) 18),(R u120 Z2045 120),(R u127 (R u115 Z3055 115) 127),Z4037⟩,⟨Z1274,Z2235,Z3337,(R Z4159 u57 57)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z1388 u95 95),Z2273,Z3525⟩,⟨(R u1 Z421 1),(R u34 (R u1 Z1668 1) 34),Z2457,Z3764⟩,⟨Z669,Z1903,Z2787,Z3929⟩,⟨Z1046,Z2109,(R u63 Z3127 63),Z4064⟩⟩,⟨⟨(R u1 Z211 1),(R u96 (R u90 Z1432 90) 96),(R Z2328 u125 125),Z3594⟩,⟨Z520,Z1751,(R (R Z2539 u81 81) u114 114),Z3830⟩,⟨(R u79 Z761 79),Z1959,Z2946,Z3951⟩,⟨Z1152,(R u98 Z2151 98),(R u63 Z3232 63),Z4102⟩⟩,⟨⟨Z300,(R (R Z1495 u95 95) u125 125),Z2367,Z3647⟩,⟨Z565,(R u34 Z1810 34),(R (R u115 Z2643 115) u119 119),Z3880⟩,⟨(R u96 (R u79 Z809 79) 96),(R Z2008 u119 119),(R u90 Z3004 90),Z4021⟩,⟨(R u120 Z1218 120),Z2217,(R u63 Z3267 63),Z4128⟩⟩,⟨⟨Z345,(R u96 (R u90 Z1539 90) 96),(R u63 Z2396 63),Z3718⟩,⟨Z637,Z1860,Z2726,Z3907⟩,⟨(R (R u18 (R Z900 u2 2) 18) u26 26),Z2052,(R u127 (R u115 Z3062 115) 127),Z4041⟩,⟨(R u90 (R u82 Z1316 82) 90),Z2242,Z3399,(R Z4166 u57 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u90 (R u82 Z1328 82) 90),Z2256,Z3439⟩,⟨Z372,(R u63 Z1571 63),(R u127 (R u79 Z2418 79) 127),Z3735⟩,⟨(R u79 Z647 79),Z1875,(R (R Z2748 u119 119) u125 125),(R Z3915 u57 57)⟩,⟨(R u115 Z961 115),Z2059,Z3093,Z4049⟩⟩,⟨⟨Z139,Z1394,Z2299,Z3543⟩,⟨(R u65 Z446 65),(R u98 (R u65 Z1695 65) 98),Z2463,Z3793⟩,⟨Z718,Z1929,(R u63 Z2826 63),(R Z3937 u57 57)⟩,⟨(R (R Z1070 u81 81) u86 86),Z2117,Z3177,Z4083⟩⟩,⟨⟨(R u65 Z232 65),Z1452,Z2333,Z3610⟩,⟨(R u79 Z543 79),(R u115 Z1778 115),(R u115 Z2622 115),Z3858⟩,⟨(R (R u79 Z776 79) u95 95),Z1970,(R Z2961 u125 125),Z3960⟩,⟨Z1161,(R u98 Z2161 98),(R u63 Z3238 63),(R Z4111 u57 57)⟩⟩,⟨⟨Z319,Z1508,Z2374,Z3675⟩,⟨Z612,(R u98 Z1827 98),(R (R Z2670 u51 51) u56 56),Z3885⟩,⟨(R u96 Z815 96),Z2016,(R u63 Z3024 63),Z4026⟩,⟨(R u90 Z1262 90),Z2222,Z3321,Z4136⟩⟩⟩,⟨⟨⟨Z88,(R u90 (R u82 Z1334 82) 90),Z2262,Z3488⟩,⟨Z400,(R (R u96 (R Z1654 u95 95) 96) u128 128),(R u127 Z2425 127),Z3756⟩,⟨Z653,Z1888,Z2761,Z3920⟩,⟨(R u18 Z983 18),(R Z2088 u57 57),Z3113,Z4054⟩⟩,⟨⟨Z159,Z1414,Z2309,Z3572⟩,⟨(R u65 Z452 65),(R u98 Z1730 98),Z2476,Z3803⟩,⟨Z723,(R u98 Z1938 98),(R u120 Z2904 120),Z3943⟩,⟨(R u18 Z1082 18),(R u34 Z2131 34),Z3201,Z4093⟩⟩,⟨⟨(R u65 Z239 65),Z1469,Z2357,Z3633⟩,⟨Z548,Z1790,(R u115 Z2629 115),Z3864⟩,⟨Z792,Z1984,(R (R Z2989 u26 26) u57 57),Z3999⟩,⟨(R (R Z1180 u95 95) u119 119),Z2193,(R u63 Z3244 63),Z4115⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z1526 u26 26) u32 32),Z2379,Z3686⟩,⟨Z617,(R u98 Z1837 98),(R u120 Z2690 120),Z3898⟩,⟨(R u96 Z820 96),(R u120 Z2040 120),(R u127 (R u115 Z3049 115) 127),Z4033⟩,⟨(R u90 Z1268 90),Z2229,Z3328,Z4143⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1364,Z2270,Z3495⟩,⟨(R u1 Z414 1),(R (R u96 Z1658 96) u128 128),Z2446,Z3761⟩,⟨(R u79 Z659 79),Z1898,(R Z2779 u56 56),Z3926⟩,⟨Z1037,Z2097,(R Z3122 u128 128),Z4060⟩⟩,⟨⟨(R u1 Z200 1),(R u96 Z1426 96),Z2324,Z3579⟩,⟨(R u90 Z491 90),(R u98 Z1739 98),Z2488,Z3813⟩,⟨(R u79 Z755 79),(R u98 Z1948 98),(R (R u120 (R Z2910 u119 119) 120) u128 128),Z3948⟩,⟨Z1129,Z2140,(R (R Z3226 u125 125) u128 128),Z4099⟩⟩,⟨⟨Z261,Z1478,Z2362,Z3641⟩,⟨(R u79 Z556 79),Z1799,(R u115 Z2640 115),Z3874⟩,⟨(R u96 (R u79 Z806 79) 96),Z2002,(R u90 Z2995 90),Z4017⟩,⟨Z1188,Z2198,(R u127 Z3258 127),Z4122⟩⟩,⟨⟨Z342,(R u90 Z1533 90),(R u63 Z2388 63),Z3706⟩,⟨Z626,(R u98 Z1841 98),Z2721,Z3904⟩,⟨(R u18 (R u1 Z838 1) 18),Z2046,(R u127 Z3056 127),Z4038⟩,⟨Z1277,Z2236,Z3339,Z4160⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z1389 u95 95),Z2274,Z3538⟩,⟨(R u1 Z424 1),(R u34 (R u1 Z1669 1) 34),Z2458,Z3765⟩,⟨Z671,Z1905,(R u120 Z2793 120),Z3930⟩,⟨Z1063,Z2112,(R u63 Z3128 63),Z4079⟩⟩,⟨⟨(R u1 Z212 1),(R u96 (R u90 Z1433 90) 96),Z2329,Z3595⟩,⟨Z522,Z1755,(R u34 (R u18 Z2551 18) 34),Z3847⟩,⟨(R (R u79 Z771 79) u95 95),Z1961,Z2947,Z3952⟩,⟨Z1153,(R u98 Z2154 98),(R u63 Z3233 63),Z4103⟩⟩,⟨⟨Z303,(R (R Z1496 u95 95) u125 125),Z2368,Z3654⟩,⟨Z588,(R u34 Z1811 34),(R (R u115 Z2645 115) u119 119),Z3881⟩,⟨(R u79 Z810 79),(R Z2009 u119 119),(R u90 Z3007 90),Z4022⟩,⟨(R u120 (R u96 Z1228 96) 120),Z2218,(R u63 Z3270 63),(R Z4130 u57 57)⟩⟩,⟨⟨(R u79 Z346 79),(R u96 Z1542 96),(R u63 Z2399 63),Z3719⟩,⟨Z638,Z1866,Z2732,Z3908⟩,⟨Z917,(R u120 Z2053 120),(R u127 Z3063 127),Z4042⟩,⟨(R u90 (R u82 Z1319 82) 90),Z2250,Z3403,Z4167⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u90 (R u82 Z1329 82) 90),Z2257,Z3445⟩,⟨Z377,(R (R Z1574 u15 15) u32 32),(R u127 Z2420 127),Z3737⟩,⟨(R u79 Z648 79),Z1880,(R (R Z2750 u119 119) u125 125),Z3916⟩,⟨(R u115 Z962 115),Z2064,Z3094,Z4051⟩⟩,⟨⟨Z146,Z1402,Z2300,Z3559⟩,⟨(R u65 Z447 65),(R u34 Z1720 34),Z2465,Z3794⟩,⟨Z719,(R u98 Z1932 98),(R u120 Z2897 120),Z3938⟩,⟨(R (R Z1072 u81 81) u86 86),(R u34 Z2119 34),Z3198,Z4084⟩⟩,⟨⟨(R u65 Z233 65),Z1453,Z2339,Z3613⟩,⟨(R u79 Z544 79),Z1779,(R u115 Z2623 115),Z3860⟩,⟨Z777,Z1979,(R Z2964 u125 125),Z3981⟩,⟨Z1167,Z2166,(R u63 Z3240 63),Z4112⟩⟩,⟨⟨(R Z321 u15 15),Z1509,Z2375,Z3680⟩,⟨Z614,(R u98 Z1828 98),(R u120 (R u115 Z2678 115) 120),Z3886⟩,⟨Z816,Z2020,(R u63 Z3025 63),Z4029⟩,⟨(R u90 Z1264 90),Z2223,Z3323,(R Z4138 u57 57)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1341,Z2266,Z3489⟩,⟨Z401,(R (R u96 (R Z1655 u95 95) 96) u128 128),(R u127 (R u79 Z2427 79) 127),Z3758⟩,⟨(R u79 Z656 79),Z1892,Z2762,Z3922⟩,⟨(R u18 Z985 18),(R Z2089 u57 57),(R Z3118 u128 128),Z4055⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),(R u96 (R u90 Z1421 90) 96),Z2311,Z3574⟩,⟨Z455,(R u98 Z1732 98),(R Z2484 u128 128),Z3806⟩,⟨(R u79 Z751 79),(R u98 Z1942 98),(R (R u120 (R Z2906 u119 119) 120) u128 128),Z3944⟩,⟨(R u18 Z1083 18),(R u34 Z2134 34),Z3223,Z4094⟩⟩,⟨⟨Z244,Z1470,Z2358,Z3635⟩,⟨(R u79 Z550 79),(R u115 Z1791 115),(R u115 Z2630 115),Z3866⟩,⟨Z795,Z1989,(R (R Z2990 u26 26) u57 57),Z4007⟩,⟨(R (R Z1181 u95 95) u119 119),Z2195,(R u63 Z3245 63),Z4116⟩⟩,⟨⟨(R u79 Z335 79),(R u96 (R u90 Z1527 90) 96),Z2380,Z3697⟩,⟨Z618,(R u98 Z1838 98),Z2700,Z3900⟩,⟨(R u96 Z822 96),Z2042,(R u127 Z3050 127),Z4034⟩,⟨(R u90 Z1271 90),Z2230,Z3333,(R Z4147 u57 57)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1366,Z2271,Z3496⟩,⟨(R u1 Z417 1),(R u34 (R u1 Z1663 1) 34),Z2450,Z3762⟩,⟨(R u79 Z660 79),Z1900,(R u120 Z2781 120),Z3927⟩,⟨Z1038,Z2103,(R Z3123 u128 128),(R Z4062 u57 57)⟩⟩,⟨⟨(R u1 Z205 1),(R u96 Z1427 96),(R Z2325 u125 125),Z3589⟩,⟨Z498,(R (R u98 (R Z1745 u66 66) 98) u114 114),(R (R Z2512 u51 51) u57 57),Z3817⟩,⟨(R u79 Z757 79),(R u98 Z1949 98),(R (R u120 Z2911 120) u128 128),Z3949⟩,⟨Z1141,(R u98 Z2145 98),(R (R Z3227 u125 125) u128 128),Z4100⟩⟩,⟨⟨Z262,Z1481,Z2363,Z3642⟩,⟨(R u79 Z557 79),(R u34 Z1802 34),(R (R u115 Z2641 115) u119 119),Z3875⟩,⟨(R u79 Z807 79),(R Z2005 u119 119),Z2997,Z4018⟩,⟨(R u96 Z1216 96),Z2200,(R (R u127 (R (R (R Z3263 u95 95) u119 119) u125 125) 127) u128 128),Z4123⟩⟩,⟨⟨(R u79 Z343 79),Z1536,(R u63 Z2390 63),Z3708⟩,⟨Z627,Z1852,Z2722,Z3905⟩,⟨(R u18 (R u1 Z840 1) 18),(R u120 Z2047 120),(R u127 Z3057 127),Z4039⟩,⟨Z1280,Z2240,Z3341,Z4161⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z1390 u95 95),Z2276,Z3539⟩,⟨(R u1 Z426 1),(R u98 (R u65 Z1689 65) 98),Z2459,Z3771⟩,⟨Z677,(R u34 Z1911 34),(R (R Z2804 u86 86) u114 114),Z3931⟩,⟨Z1064,Z2114,(R u63 Z3138 63),Z4080⟩⟩,⟨⟨(R u65 Z221 65),(R u90 Z1436 90),Z2330,Z3596⟩,⟨Z532,Z1764,(R u34 (R u18 Z2557 18) 34),Z3848⟩,⟨(R (R u79 Z773 79) u95 95),Z1962,Z2958,Z3956⟩,⟨Z1154,(R u98 Z2157 98),(R u63 Z3234 63),Z4104⟩⟩,⟨⟨Z307,(R (R Z1497 u95 95) u125 125),Z2369,Z3656⟩,⟨Z590,(R u34 Z1812 34),(R (R u115 Z2646 115) u119 119),Z3882⟩,⟨(R u96 (R u79 Z811 79) 96),(R Z2010 u119 119),(R u90 Z3010 90),Z4023⟩,⟨Z1235,Z2219,Z3317,Z4131⟩⟩,⟨⟨Z349,(R u90 Z1545 90),(R u127 Z2411 127),Z3722⟩,⟨(R Z639 u15 15),Z1867,Z2733,Z3909⟩,⟨Z922,(R u120 Z2054 120),Z3071,Z4045⟩,⟨(R u90 (R u82 Z1322 82) 90),Z2252,Z3428,(R u90 (R u82 Z1322 82) 90)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
