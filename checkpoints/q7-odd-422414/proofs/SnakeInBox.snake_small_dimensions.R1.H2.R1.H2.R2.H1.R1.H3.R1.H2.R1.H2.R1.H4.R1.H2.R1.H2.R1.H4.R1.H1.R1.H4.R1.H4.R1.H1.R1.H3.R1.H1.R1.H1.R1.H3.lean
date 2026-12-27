import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s1314897 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 12483584058) (lf 155655) (lf 155655)) (lf 129205167055019) (lf 132506252353737) (lf 134156727894194)) (node (node (lf 113809185431691) (lf 16241942642) (lf 113809185431691) (lf 113809185431691)) (lf 12685058227) (lf 66526963769417) (lf 3244301)) (node (node (lf 84628054144109948558278664) (lf 138554572243056) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 16980091053) (lf 1794263) (lf 3539291)) (node (lf 123705863954589) (lf 14564270217) (lf 9150634525732254580904) (lf 9664503824))) (node (node (node (lf 11208351879) (lf 16107462768) (lf 11208351879) (lf 11208351879)) (lf 15906218125) (lf 133605092925651) (lf 139104664576181)) (node (node (lf 114910844559497) (lf 119861129461846) (lf 114910844559497) (lf 114910844559497)) (lf 66524279021593) (lf 136903761928345) (lf 3522847)) (node (lf 50031738724379) (lf 811075) (lf 15101304993) (lf 3342697)) (node (lf 1368227) (lf 5436448843) (lf 68727060930637) (lf 113259898847256))) (node (node (node (lf 5033385995) (lf 131953073193006) (lf 5033385995) (lf 5033385995)) (lf 132503030849709) (lf 14295916693) (lf 136905641238745)) (node (node (lf 14161207443) (lf 133055537627226) (lf 14161207443) (lf 14161207443)) (lf 136901614182553) (lf 53332555817045) (lf 3506491)) (node (lf 103914654638235) (lf 1026937276964864194) (lf 958565) (lf 3309941)) (node (lf 11745435815) (lf 5436465227) (lf 925799) (lf 113260167282716))) (node (node (node (lf 918828891648401546) (lf 136351925076026) (lf 918828891648401546) (lf 918828891648401546)) (lf 11289920812058490978322) (lf 119311441649815) (lf 139104597410012)) (node (node (lf 47830433718279) (lf 16242221170) (lf 47830433718279) (lf 47830433718279)) (lf 68723570860085) (lf 139103322218709) (lf 3359055)) (node (lf 10805829783) (lf 8486430125394151096454) (lf 127008761233574) (lf 3506557)) (node (lf 12416589993) (lf 62128917192783) (lf 132507057856689) (lf 13087522846)))) (node (node (node (node (lf 1335431) (lf 14362001443) (lf 1335431) (lf 1335431)) (lf 8633859947400709554314) (lf 8265082710607389065360) (lf 68727597867123)) (node (node (lf 113811198713999) (lf 16913031292) (lf 113811198713999) (lf 113811198713999)) (lf 16443187381) (lf 119311441764505) (lf 3293461)) (node (lf 88520954929289) (lf 9298010295745849426076) (lf 1761439) (lf 3408225)) (node (lf 10805813401) (lf 58829979639883) (lf 7181459531) (lf 131951059927056))) (node (node (node (lf 13356032135) (lf 16912769148) (lf 13356032135) (lf 13356032135)) (lf 97318524510375) (lf 133605361344659) (lf 136905641074869)) (node (node (lf 7674638256168252833928) (lf 126458199326806) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1515689) (lf 1558296054712647754) (lf 3309861)) (node (lf 87421711769739) (lf 1859779) (lf 123709622460577) (lf 3211631)) (node (lf 10773348927599370633250) (lf 7315529805) (lf 132507057873101) (lf 15369175064))) (node (node (node (lf 13624254603) (lf 12482797626) (lf 13624254603) (lf 13624254603)) (lf 16174686383) (lf 16443482325) (lf 136905573990584)) (node (node (lf 1220629) (lf 15369764960) (lf 1220629) (lf 1220629)) (lf 1414163272303001626) (lf 68725718605909) (lf 3178821)) (node (lf 8117288054694580748428) (lf 56630687948871) (lf 2007269) (lf 3408249)) (node (lf 127004935774343) (lf 5302214671) (lf 876623) (lf 15369207836))) (node (node (node (lf 43431850270731) (lf 14362001475) (lf 43431850270731) (lf 43431850270731)) (lf 133603213615283) (lf 14430036119) (lf 3162371)) (node (node (lf 10671562903) (lf 16913309820) (lf 10671562903) (lf 10671562903)) (lf 12685107381) (lf 139103322218653) (lf 3244369)) (node (lf 1318945) (lf 7047028807) (lf 66528037642281) (lf 85771570872336)) (node (lf 15637749897) (lf 53331750395921) (lf 132506722107568) (lf 123155906297886)))) (node (node (node (node (lf 1597579) (lf 15033172003) (lf 1597579) (lf 1597579)) (lf 7315365933) (lf 50033618231379) (lf 68727597867061)) (node (node (lf 7600770206283894702214) (lf 13825253454) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 12416606375) (lf 119311441666201) (lf 3375389)) (node (lf 7969714099905612644488) (lf 12617973936) (lf 53332287299617) (lf 3514795)) (node (lf 15100813469) (lf 129206509478091) (lf 130307900137643) (lf 85772107743256))) (node (node (node (lf 40133852274697) (lf 113261375242286) (lf 40133852274697) (lf 40133852274697)) (lf 96768768688294) (lf 5973385299) (lf 9150688575524852891828)) (node (node (lf 5570224147) (lf 136353804124246) (lf 5570224147) (lf 5570224147)) (lf 16711622825) (lf 1558295504352788506) (lf 3326251)) (node (lf 120409073885339) (lf 1679555) (lf 106993846205060452603936802) (lf 3482023)) (node (lf 1417385) (lf 14832738507) (lf 130307900154029) (lf 133051108442136))) (node (node (node (lf 11476885643) (lf 119859250413626) (lf 11476885643) (lf 11476885643)) (lf 132503030833297) (lf 1540279456911474758) (lf 1711436585663037532)) (node (node (lf 99516339626131) (lf 133055940280416) (lf 99516339626131) (lf 99516339626131)) (lf 103916399648923) (lf 68725987057741) (lf 3293509)) (node (lf 1302559) (lf 127007486189767) (lf 6913024071) (lf 3506553)) (node (lf 15503515783) (lf 14027448519) (lf 647215) (lf 133051376877596))) (node (node (node (lf 43432789811215) (lf 15033172035) (lf 43432789811215) (lf 43432789811215)) (lf 133603213598867) (lf 66526426882133) (lf 3293443)) (node (node (lf 10671546515) (lf 136354877866086) (lf 10671546515) (lf 10671546515)) (lf 103916399665309) (lf 8265136760400524181660) (lf 3408215)) (node (lf 18144022437905) (lf 99135754527527676485877768) (lf 132506789404841) (lf 95667175669776)) (node (lf 58827831894059) (lf 101553901283135817486237712) (lf 1666395641519816754) (lf 128653464518686)))) (node (node (node (node (lf 1543626759) (lf 15436374118) (lf 1543626759) (lf 1543626759)) (lf 15906218155) (lf 50033618214931) (lf 139104933028083)) (node (node (lf 82209907429036952849072140) (lf 131955220676686) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 12349489302) (lf 136903762026649) (lf 3359007)) (node (lf 1269787) (lf 103366442483872) (lf 1585320401054597152) (lf 3309923)) (node (lf 8264866511433774596240) (lf 129207314768011) (lf 129758144315562) (lf 95667712540696))) (node (node (node (lf 1006739467) (lf 11677769774) (lf 1006739467) (lf 1006739467)) (lf 1450033) (lf 7852433429) (lf 1693419988130267224)) (node (node (lf 12013707411) (lf 15369715802) (lf 12013707411) (lf 12013707411)) (lf 136901614280857) (lf 14698569931) (lf 3309875)) (node (lf 8043492070650799079562) (lf 1876169) (lf 8929278099347788546210) (lf 3473779)) (node (lf 1876141) (lf 15906513101) (lf 8855504637150434525356) (lf 10940022812))) (node (node (node (lf 15944059559947) (lf 126456320278586) (lf 15944059559947) (lf 15944059559947)) (lf 16174686353) (lf 14564384979) (lf 139104664527069)) (node (node (lf 1237015) (lf 15436914790) (lf 1237015) (lf 1237015)) (lf 103366643826842) (lf 139103322218715) (lf 3342663)) (node (lf 1288047087694594062) (lf 127008023109831) (lf 127008828350631) (lf 3375485)) (node (lf 11879653543) (lf 936862535504150670) (lf 7584194641) (lf 10940039198))) (node (node (node (lf 43433863667727) (lf 15704342595) (lf 43433863667727) (lf 43433863667727)) (lf 4094107701) (lf 66526426882121) (lf 3482023)) (node (node (lf 7895918115861830975622) (lf 136355146301546) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 139100906021021) (lf 1843419) (lf 3359067)) (node (lf 53328528777241) (lf 13490512009) (lf 136905372803241) (lf 113259361976336)) (node (lf 102815948431499) (lf 132505178595473) (lf 134706483716275) (lf 138549069316126))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 1597603) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 129204361715851) (lf 123709085524113) (lf 134156727763122)) (node (node (lf 96216999387271) (lf 16643981379) (lf 96216999387271) (lf 96216999387271)) (lf 12148170901) (lf 66526963769369) (lf 3244303)) (node (node (lf 84628054252200188107210772) (lf 136355683172466) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 16980091037) (lf 1794255) (lf 3244381)) (node (lf 10805829785) (lf 15638012041) (lf 9150666052578913616040) (lf 15369109520))) (node (node (node (lf 13355835527) (lf 16241680498) (lf 13355835527) (lf 13355835527)) (lf 1433647) (lf 133605361361107) (lf 134706483601589)) (node (node (lf 114910844690577) (lf 123159664394326) (lf 114910844690577) (lf 114910844690577)) (lf 1515701) (lf 8265118743802991411352) (lf 3178789)) (node (lf 50029859659795) (lf 1630403) (lf 15101272273) (lf 3244397)) (node (lf 1400995) (lf 6241755211) (lf 68727060930605) (lf 117657945423896))) (node (node (node (lf 5033517067) (lf 133052584837166) (lf 5033517067) (lf 5033517067)) (lf 11879702697) (lf 14832836821) (lf 136905641238713)) (node (node (lf 12013756563) (lf 136354072559706) (lf 12013756563) (lf 12013756563)) (lf 1531963) (lf 53332555817037) (lf 3522875)) (node (lf 121506840682651) (lf 1630279) (lf 1876195) (lf 3342709)) (node (lf 127005338443943) (lf 5436465223) (lf 925775) (lf 117658213859356))) (node (node (node (lf 918828892453707914) (lf 138550948364346) (lf 918828892453707914) (lf 918828892453707914)) (lf 12550840499) (lf 14430134471) (lf 139104597409980)) (node (node (lf 47830836371475) (lf 16643981413) (lf 47830836371475) (lf 47830836371475)) (lf 68723570860077) (lf 123709890928797) (lf 3440975)) (node (lf 10805829775) (lf 8486466154191170060422) (lf 1908841) (lf 3539325)) (node (lf 15637815465) (lf 53331750412305) (lf 132506990739664) (lf 113260301500446)))) (node (node (node (node (lf 1597575) (lf 14362632278) (lf 1597575) (lf 1597575)) (lf 8633913990596238000266) (lf 8855378520966094717072) (lf 68727329415253)) (node (node (lf 113811198697611) (lf 117661569302606) (lf 113811198697611) (lf 113811198697611)) (lf 16443220149) (lf 123709622509769) (lf 3326229)) (node (lf 119307817394327) (lf 12685090993) (lf 1695903) (lf 3440993)) (node (lf 123705863938201) (lf 50033081278475) (lf 7181262891) (lf 133050571571216))) (node (node (node (lf 1122313) (lf 102266258800686) (lf 1122313) (lf 1122313)) (lf 97318524510351) (lf 8043744303020015894674) (lf 139104664330421)) (node (node (lf 1543675923) (lf 128657222615126) (lf 1543675923) (lf 1543675923)) (lf 1515673) (lf 12765561280206010400794) (lf 3326245)) (node (lf 102815008792731) (lf 630857) (lf 1013430876934635680) (lf 3244399)) (node (lf 1384611) (lf 5436448781) (lf 132507057873069) (lf 126454038577176))) (node (node (node (lf 10403045515) (lf 13087752250) (lf 10403045515) (lf 10403045515)) (lf 132503030849681) (lf 16443416725) (lf 136904768684216)) (node (node (lf 15944596496403) (lf 126458870415456) (lf 15944596496403) (lf 15944596496403)) (lf 1414163272302936090) (lf 68725718605901) (lf 3195205)) (node (lf 8117414157133615939732) (lf 47834057990151) (lf 1892455) (lf 3424633)) (node (lf 11745419399) (lf 5302181903) (lf 876591) (lf 126454307012636))) (node (node (node (lf 17043571204103) (lf 14362894422) (lf 17043571204103) (lf 17043571204103)) (lf 12550824083) (lf 972895731106496662) (lf 3195139)) (node (node (lf 10268893319) (lf 128658296356966) (lf 10268893319) (lf 10268893319)) (lf 12685107373) (lf 139103053717661) (lf 3162451)) (node (lf 18144022470681) (lf 4899528713) (lf 108807456308923179341512744) (lf 86871082516496)) (node (lf 8560118009301034123400) (lf 62128917192777) (lf 1990771) (lf 10604027934)))) (node (node (node (node (lf 1335443) (lf 15033720928) (lf 1335443) (lf 1335443)) (lf 7315234829) (lf 63227757764691) (lf 112434528969722038816768052)) (node (node (lf 7600842271574581174410) (lf 15369617486) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 12416606359) (lf 136903762043033) (lf 3391773)) (node (lf 7969822190145161576596) (lf 12617973920) (lf 1585320401323098192) (lf 3539297)) (node (lf 10805780625) (lf 129207314784459) (lf 129207851638955) (lf 86871619387416))) (node (node (node (lf 900812294115631238) (lf 117659421818926) (lf 900812294115631238) (lf 900812294115631238)) (lf 96768768688270) (lf 6241820755) (lf 9298262528114529304756)) (node (node (lf 3422773267) (lf 138552827412566) (lf 3422773267) (lf 3422773267)) (lf 16711622809) (lf 14832853203) (lf 3408175)) (node (lf 102815008776331) (lf 1745091) (lf 133606435250403) (lf 3359091)) (node (lf 1482921) (lf 15906480331) (lf 139104396091597) (lf 136349643374616))) (node (node (node (lf 13624369291) (lf 123157785346106) (lf 13624369291) (lf 13624369291)) (lf 11879653521) (lf 1540279456911474710) (lf 1711436585663037500)) (node (node (lf 117108525703317) (lf 136354475212896) (lf 117108525703317) (lf 117108525703317)) (lf 102816351084699) (lf 68725987057693) (lf 3342661)) (node (lf 18144022421519) (lf 113812943986823) (lf 128108608643271) (lf 3539321)) (node (lf 8486285992611741450374) (lf 14027448463) (lf 13503521123394619293742) (lf 136349911810076))) (node (node (node (lf 43433863553039) (lf 15033983072) (lf 43433863553039) (lf 43433863553039)) (lf 8929061900174174208146) (lf 53332287348809) (lf 3326211)) (node (node (lf 14429642899) (lf 138553901154406) (lf 14429642899) (lf 14429642899)) (lf 139100906021045) (lf 9298167940976811344028) (lf 3424599)) (node (lf 53328528793625) (lf 14027399367) (lf 136904835915977) (lf 102264245534736)) (node (lf 90068884478223274941366282) (lf 132505178595533) (lf 1666395641519685682) (lf 131951999451166)))) (node (node (node (node (lf 4764917767) (lf 15704342563) (lf 4764917767) (lf 4764917767)) (lf 12685025453) (lf 63227757748243) (lf 136905641320661)) (node (node (lf 82209907429036952849072136) (lf 133054732320846) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 12349390998) (lf 136904298930377) (lf 3408159)) (node (lf 32437673631771) (lf 581699) (lf 12986944727638820388896) (lf 3211625)) (node (lf 352291) (lf 8043708269824413548682) (lf 129207784521898) (lf 102264782405656))) (node (node (node (lf 1812045835) (lf 15369355310) (lf 1812045835) (lf 1812045835)) (lf 62125695688721) (lf 14564368595) (lf 1693419988130267192)) (node (node (lf 14161191059) (lf 126458467762266) (lf 14161191059) (lf 14161191059)) (lf 12416524441) (lf 14698504347) (lf 3326259)) (node (lf 1286173) (lf 1745101) (lf 827491) (lf 3506547)) (node (lf 1876149) (lf 15906611405) (lf 9298226494919463764140) (lf 95667980976156))) (node (node (node (lf 24740957921293) (lf 128655343566906) (lf 24740957921293) (lf 24740957921293)) (lf 8855234388183685070992) (lf 119311441748167) (lf 139104664527037)) (node (node (lf 17044108140563) (lf 15705350250) (lf 17044108140563) (lf 17044108140563)) (lf 103366643761306) (lf 139103053766869) (lf 3457353)) (node (lf 1288047087694561294) (lf 127007486173319) (lf 127558852821190) (lf 3391869)) (node (lf 12416524455) (lf 1712209) (lf 7584161873) (lf 95668115193886))) (node (node (node (lf 81605370723237347941498886) (lf 15705071722) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 7852204085) (lf 66526426882073) (lf 3514795)) (node (node (lf 1253401) (lf 138554169589866) (lf 1253401) (lf 1253401)) (lf 12685058205) (lf 1843415) (lf 3391835)) (node (lf 53328528777233) (lf 14564335817) (lf 132506789159081) (lf 117657408552976)) (node (lf 129205167038635) (lf 132506252353741) (lf 134706483585203) (lf 11677319203))))) (node (node (node (node (node (lf 1138823) (lf 13825064995) (lf 1138823) (lf 1138823)) (lf 129205167022219) (lf 132505178546321) (lf 133605831098546)) (node (node (lf 113809185431687) (lf 16644595832) (lf 113809185431687) (lf 113809185431687)) (lf 16443154611) (lf 123709622509781) (lf 3375377)) (node (node (lf 84628054252200188107210760) (lf 138554706460786) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 139100905971869) (lf 1794207) (lf 3318163)) (node (lf 10805829777) (lf 1663051) (lf 1925227) (lf 126453501706256))) (node (node (node (lf 11208417415) (lf 16643981347) (lf 11208417415) (lf 11208417415)) (lf 3154468879) (lf 133604958691475) (lf 139104933028053)) (node (node (lf 7674566190327676371080) (lf 14362124374) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12416622745) (lf 9150593986187708924056) (lf 3195173)) (node (lf 50029859659787) (lf 1663171) (lf 15101272225) (lf 3309933)) (node (lf 1466531) (lf 7315497035) (lf 110016382146554406048989228) (lf 119856968712216))) (node (node (node (lf 9597722763) (lf 136351119769646) (lf 9597722763) (lf 9597722763)) (lf 132503030849705) (lf 16443449557) (lf 136905574121688)) (node (node (lf 14161240211) (lf 138553095848026) (lf 14161240211) (lf 14161240211)) (lf 33539064487979) (lf 68725987057755) (lf 3350935)) (node (lf 121506840682645) (lf 47834058006599) (lf 1908965) (lf 3252619)) (node (lf 11342766215) (lf 5436465167) (lf 925743) (lf 119857237147676))) (node (node (node (lf 1171471) (lf 13825065027) (lf 1171471) (lf 1171471)) (lf 12148170899) (lf 14430134423) (lf 139104597278908)) (node (node (lf 47830836371463) (lf 16644874360) (lf 47830836371463) (lf 47830836371463)) (lf 68723570860061) (lf 139103322218701) (lf 3457359)) (node (lf 10671546511) (lf 1646665) (lf 66528037642343) (lf 3383707)) (node (lf 12416524425) (lf 62127843434513) (lf 132506990739632) (lf 117658348077086)))) (node (node (node (node (lf 1204363) (lf 14630469667) (lf 1204363) (lf 1204363)) (lf 1417261) (lf 8855446076609772716176) (lf 68727329415221)) (node (node (lf 113811198697607) (lf 119860592590926) (lf 113811198697607) (lf 113811198697607)) (lf 16443154581) (lf 136904298930391) (lf 3424537)) (node (lf 119307817394325) (lf 12685025441) (lf 1008926177661403294) (lf 3473761)) (node (lf 10805813393) (lf 58829979607051) (lf 130307900334283) (lf 136349106503696))) (node (node (node (lf 13745036271623) (lf 11677491246) (lf 13745036271623) (lf 13745036271623)) (lf 96218744414351) (lf 8929188018558074372242) (lf 9298276040563618513108)) (node (node (lf 1812127763) (lf 131955757547606) (lf 1812127763) (lf 1812127763)) (lf 2039993) (lf 1558296054712647706) (lf 3244331)) (node (lf 102814874558611) (lf 11953940565911115726914) (lf 1859683) (lf 3285391)) (node (lf 1417379) (lf 7315496973) (lf 139104127639757) (lf 128653061865496))) (node (node (node (lf 11476787339) (lf 113262180548666) (lf 11476787339) (lf 11476787339)) (lf 11879686289) (lf 1761367) (lf 1121530463204868280)) (node (node (lf 29139004497941) (lf 128657893703776) (lf 29139004497941) (lf 29139004497941)) (lf 1414162721943142426) (lf 68725718605853) (lf 3227973)) (node (lf 8117414157133615939724) (lf 56630687883271) (lf 57731273482311) (lf 3449251)) (node (lf 15503581351) (lf 12322785372643846045710) (lf 843855) (lf 128653330300956))) (node (node (node (lf 43431850270727) (lf 14630469699) (lf 43431850270727) (lf 43431850270727)) (lf 16308986035) (lf 1777753) (lf 3227907)) (node (node (lf 118207768879239) (lf 131956831289446) (lf 118207768879239) (lf 118207768879239)) (lf 12685107357) (lf 139103053652125) (lf 3277139)) (node (lf 18144022470673) (lf 5973352521) (lf 136905372803303) (lf 9663963152)) (node (lf 1400875) (lf 53331750363153) (lf 64329148424243) (lf 15369224222)))) (node (node (node (node (lf 1597587) (lf 1876131) (lf 1597587) (lf 1597587)) (lf 11879686315) (lf 63228026200147) (lf 112434676543674628493180980)) (node (node (lf 7600842271574581174406) (lf 126457662455886) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 12013854871) (lf 136904298930389) (lf 3490077)) (node (lf 7969822186296669536392) (lf 12617908384) (lf 1585320401323098144) (lf 3162467)) (node (lf 15100813465) (lf 129206375243915) (lf 129758144512202) (lf 10200834072))) (node (node (node (lf 900812294652502150) (lf 119858445107246) (lf 900812294652502150) (lf 900812294652502150)) (lf 96768768655502) (lf 7852433491) (lf 9298276040562678857908)) (node (node (lf 5570453523) (lf 123159932829786) (lf 5570453523) (lf 5570453523)) (lf 12416622745) (lf 14832853195) (lf 3506479)) (node (lf 120409073868947) (lf 1679561) (lf 8634112179769926238370) (lf 3391859)) (node (lf 1876137) (lf 13758980237) (lf 139104396091565) (lf 138548666662936))) (node (node (node (lf 13624500363) (lf 12483076154) (lf 13624500363) (lf 13624500363)) (lf 16174686377) (lf 1540279456911376406) (lf 1711436585662906428)) (node (node (lf 954862087250813074) (lf 138553498501216) (lf 954862087250813074) (lf 954862087250813074)) (lf 846779546229620890) (lf 105181121517887267174711324) (lf 3162439)) (node (lf 10551681742394114621454) (lf 127008023060679) (lf 128108608643239) (lf 3187075)) (node (lf 1384489) (lf 13893198023) (lf 1974385) (lf 138548935098396))) (node (node (node (lf 25840603750411) (lf 1876163) (lf 25840603750411) (lf 25840603750411)) (lf 1482805) (lf 66526963769431) (lf 3350935)) (node (node (lf 10671546503) (lf 131957099724906) (lf 10671546503) (lf 10671546503)) (lf 103916399599773) (lf 9298167940976811278492) (lf 3490135)) (node (lf 53328528793617) (lf 14564270279) (lf 136904835915945) (lf 9664225296)) (node (lf 102816082665643) (lf 132505178595529) (lf 1666395090623021106) (lf 133051511095326)))) (node (node (node (node (lf 11208302727) (lf 15704809578) (lf 11208302727) (lf 11208302727)) (lf 15906250925) (lf 63228026183699) (lf 136905641320629)) (node (node (lf 97317584773263) (lf 136353267253326) (lf 97317584773263) (lf 97317584773263)) (lf 11946737814) (lf 123709622395033) (lf 3440927)) (node (lf 50029859676187) (lf 614467) (lf 15101305049) (lf 3228009)) (node (lf 417827) (lf 8634004080183119200394) (lf 1941613) (lf 10201096216))) (node (node (node (lf 2885787659) (lf 126455514972206) (lf 2885787659) (lf 2885787659)) (lf 11879702701) (lf 14832804051) (lf 1693419988130136120)) (node (node (lf 10403111059) (lf 128657491050586) (lf 10403111059) (lf 10403111059)) (lf 16711622825) (lf 990912328639266970) (lf 3359035)) (node (lf 85837127663781805736280084) (lf 1876173) (lf 860261) (lf 3539315)) (node (lf 1026919682631073954) (lf 15906480269) (lf 9298240007367613317292) (lf 102265050841116))) (node (node (node (lf 9887797121270329483274) (lf 131953878499386) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 1466419) (lf 119311441748119) (lf 139104664395965)) (node (node (lf 17044108140551) (lf 16107044965) (lf 17044108140551) (lf 17044108140551)) (lf 102816283967642) (lf 139103053766861) (lf 3162443)) (node (lf 1288046537603203086) (lf 127008023044231) (lf 127558852821158) (lf 3416479)) (node (lf 11342766217) (lf 53331750412365) (lf 13577312604388730732592) (lf 102265185058846))) (node (node (node (lf 87420906365067) (lf 16107044931) (lf 87420906365067) (lf 87420906365067)) (lf 7852236853) (lf 66526963769429) (lf 3547567)) (node (node (lf 48929945346069) (lf 133057014022256) (lf 48929945346069) (lf 48929945346069)) (lf 16980091061) (lf 1843407) (lf 3440987)) (node (lf 53328528744465) (lf 15638077641) (lf 136904835670185) (lf 119856431841296)) (node (lf 129204227498123) (lf 123709085556881) (lf 133605898215603) (lf 11678277678))))) (node (node (node (node (node (lf 1204359) (lf 13825761358) (lf 1204359) (lf 1204359)) (lf 6862972516324592599178) (lf 132506252353681) (lf 2007157)) (node (node (lf 96217938927759) (lf 16912449603) (lf 96217938927759) (lf 96217938927759)) (lf 12685090997) (lf 136903762043093) (lf 3522833)) (node (node (lf 88520954929301) (lf 138555109113976) (lf 88520954929301) (lf 88520954929301)) (lf 139100905906333) (lf 1761487) (lf 3375457)) (node (lf 15100813471) (lf 50033081294923) (lf 7315742795) (lf 128652524994576))) (node (node (node (lf 13355901063) (lf 16644333688) (lf 13355901063) (lf 13355901063)) (lf 11142049619144025096206) (lf 133605092909203) (lf 139104933028021)) (node (node (lf 7674638247921714299016) (lf 15369683030) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 16711622837) (lf 1794139) (lf 3227941)) (node (lf 50031738740763) (lf 1728707) (lf 15101206689) (lf 3342701)) (node (lf 1859747) (lf 6241787981) (lf 139104396091627) (lf 123155503644696))) (node (node (node (lf 11476770955) (lf 138550143057966) (lf 11476770955) (lf 11476770955)) (lf 11879702673) (lf 14564368533) (lf 136905574121656)) (node (node (lf 14161436819) (lf 15033213024) (lf 14161436819) (lf 14161436819)) (lf 1414163272303001642) (lf 53332555816989) (lf 3547567)) (node (lf 121508719763613) (lf 56630687899719) (lf 1941733) (lf 3375481)) (node (lf 15503532199) (lf 5302214727) (lf 876647) (lf 123155772080156))) (node (node (node (lf 17043571204107) (lf 13826023502) (lf 17043571204107) (lf 17043571204107)) (lf 16308936883) (lf 118211661586583) (lf 139104060407996)) (node (node (lf 10268893331) (lf 16912449637) (lf 10268893331) (lf 10268893331)) (lf 68723570745373) (lf 123709890863261) (lf 3211601)) (node (lf 720663361889681550) (lf 5436416071) (lf 66528037642313) (lf 83572547584016)) (node (lf 15637881001) (lf 62128917192781) (lf 132506990543024) (lf 119857371365406)))) (node (node (node (node (lf 1335435) (lf 14631067738) (lf 1335435) (lf 1335435)) (lf 4094009387) (lf 1728595) (lf 68727597867093)) (node (node (lf 6420178585566483398790) (lf 123159127523406) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 9002857885867424759956) (lf 136903762043081) (lf 3522841)) (node (lf 6789122479188201341064) (lf 12416589985) (lf 1843297) (lf 3490145)) (node (lf 123705863938193) (lf 99740291179273090748661770) (lf 130307900334251) (lf 138548129792016))) (node (node (node (lf 22541666230281) (lf 13087653934) (lf 22541666230281) (lf 22541666230281)) (lf 792729753094504590) (lf 1744981) (lf 9298276040563618513076)) (node (node (lf 3422740499) (lf 133055269191766) (lf 3422740499) (lf 3422740499)) (lf 12416524441) (lf 1558296054712582170) (lf 3309867)) (node (lf 102814874558603) (lf 1646787) (lf 63229100089443) (lf 3457393)) (node (lf 1482915) (lf 14027432139) (lf 139104127639725) (lf 131951596797976))) (node (node (node (lf 13624270987) (lf 117660227125306) (lf 13624270987) (lf 13624270987)) (lf 16174686381) (lf 48934106488855) (lf 2072701)) (node (node (lf 10182981059645553156114) (lf 131956428636256) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 103916399648939) (lf 68725987057749) (lf 3260741)) (node (lf 8117414155484147122316) (lf 98531217785703672605851654) (lf 7047274567) (lf 3473785)) (node (lf 127005338427527) (lf 14027448523) (lf 843823) (lf 131951865233436))) (node (node (node (lf 25840603766799) (lf 14631329882) (lf 25840603766799) (lf 25840603766799)) (lf 16308920467) (lf 53332287348821) (lf 3260675)) (node (node (lf 14429659287) (lf 133056342933606) (lf 14429659287) (lf 14429659287)) (lf 16980091067) (lf 9298167940976811344076) (lf 3359063)) (node (lf 53328528793629) (lf 7047094345) (lf 132506789404873) (lf 10939924496)) (node (lf 32438747488267) (lf 62128917192721) (lf 1666395641519816786) (lf 126454441230366)))) (node (node (node (node (lf 873787397950750854) (lf 15435874339) (lf 873787397950750854) (lf 873787397950750854)) (lf 12684992683) (lf 63228026216531) (lf 112434676557187076642734132)) (node (node (lf 1187857) (lf 128656685744206) (lf 1187857) (lf 1187857)) (lf 12349489318) (lf 123709622493337) (lf 3522845)) (node (lf 7969822190145161576584) (lf 12349472928) (lf 1585320401323032608) (lf 3195235)) (node (lf 15100813457) (lf 129206509461643) (lf 129758144512170) (lf 10939990040))) (node (node (node (lf 1138699) (lf 123156980039726) (lf 1138699) (lf 1138699)) (lf 96218677297294) (lf 7852466261) (lf 2039929)) (node (node (lf 10134659219) (lf 14630559834) (lf 10134659219) (lf 10134659219)) (lf 16711622837) (lf 121510733439179) (lf 3277107)) (node (lf 120409073868939) (lf 1745097) (lf 8929260084949279064226) (lf 3424627)) (node (lf 1482925) (lf 14832771277) (lf 132507057627309) (lf 86871887822876))) (node (node (node (lf 7453250302387237781643) (lf 15369453626) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 132503030800529) (lf 1540278906820018198) (lf 1711436585126035516)) (node (node (lf 954862087519248530) (lf 15435874405) (lf 954862087519248530) (lf 954862087519248530)) (lf 103366643826858) (lf 123709890978005) (lf 3211591)) (node (lf 1288047087694594070) (lf 127007083520135) (lf 128108608413863) (lf 3219847)) (node (lf 7046897705) (lf 13893197967) (lf 7584194665) (lf 10603487262))) (node (node (node (lf 25840603750407) (lf 15436636262) (lf 25840603750407) (lf 25840603750407)) (lf 7852171315) (lf 53332287348761) (lf 3449251)) (node (node (lf 14429642887) (lf 133056611369066) (lf 14429642887) (lf 14429642887)) (lf 139100906021037) (lf 9298167940976408625308) (lf 3539287)) (node (lf 18143888220177) (lf 15638012103) (lf 136905372803273) (lf 13087408144)) (node (lf 129204361732267) (lf 132506252353743) (lf 134706483716307) (lf 136350046027806)))) (node (node (node (node (lf 10134610055) (lf 16107044899) (lf 10134610055) (lf 10134610055)) (lf 15906349229) (lf 102158438020455122562727954) (lf 139104664576213)) (node (node (lf 114909770817679) (lf 138552290541646) (lf 114909770817679) (lf 114909770817679)) (lf 1515577) (lf 136904298930329) (lf 3490079)) (node (lf 50029725442067) (lf 680003) (lf 15101305041) (lf 3309929)) (node (lf 811043) (lf 1679437) (lf 68727060930667) (lf 13087473688))) (node (node (node (lf 5033287691) (lf 128654538260526) (lf 5033287691) (lf 5033287691)) (lf 97318524526737) (lf 16443416787) (lf 1693419987324829752)) (node (node (lf 12013723795) (lf 131956025983066) (lf 12013723795) (lf 12013723795)) (lf 16711622809) (lf 1810525) (lf 3391803)) (node (lf 85837127663781805736280076) (lf 1876181) (lf 893029) (lf 3277173)) (node (lf 1368103) (lf 1695823) (lf 925803) (lf 13087506460))) (node (node (node (lf 86321394720907) (lf 133053390143546) (lf 86321394720907) (lf 86321394720907)) (lf 11289668610479358230546) (lf 14564384919) (lf 139104127525053)) (node (node (lf 47830836387863) (lf 16108003440) (lf 47830836387863) (lf 47830836387863)) (lf 1548349) (lf 139103053766813) (lf 3342667)) (node (lf 10805829787) (lf 7896134315035445444742) (lf 127558852591782) (lf 3441021)) (node (lf 15637749927) (lf 53331750412361) (lf 132507057856721) (lf 10603749406))) (node (node (node (lf 96216999387275) (lf 16107724912) (lf 96216999387275) (lf 96216999387275)) (lf 12416622771) (lf 53332287332377) (lf 3383707)) (node (node (lf 31338296188951) (lf 136355548954736) (lf 31338296188951) (lf 31338296188951)) (lf 12684992669) (lf 1843359) (lf 3490139)) (node (lf 10805829789) (lf 15638143177) (lf 8855486620552901755048) (lf 123154966773776)) (node (lf 102816082649227) (lf 132505178579089) (lf 134156727894226) (lf 12482723875))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8ee3bf823b106d 0x24262e085c31129 0x20f2485c37b0681 0x2102486c8ed0b8a) (w 0x243648685c10b9e 0x1eba487c7650d31 0x244647f88cf0906 0x1292489c74d0e95)) (q (w 0x14cc2ad491586f6 0x24662488340922f 0x1d2c48dc74d0e15 0x18f448fc519123b) (w 0x248e2b286389243 0x56c492c90f0e0d 0x19dc3a5863c924f 0x1af63b286bc8cef))) (q (q (w 0xfbc3c249298e0e 0x76c14c492b91da 0x24be0ef8582925b 0x1a82498c3af1215) (w 0x80411b49338cfa 0x24de1368298926b 0x24e607581cb0535 0xb5a49dc5f70b29)) (q (w 0x36414c493d84da 0xc941948594927f 0x16fc2e388ec9283 0x251609381589287) (w 0x251e0d28271002d 0x194a4a4c2890c69 0x1662170c61105c2 0x198a4a5c233009e)))) (q (q (q (w 0x178a4a6c2170432 0x7342ae494f8b4e 0x254e30c860292a3 0x1c224aac2b50379) (w 0x5a4abc75b0eba 0x1d624acc86b1016 0x1c44387467f8cfe 0x1b9639886e492b7)) (q (w 0x239415f849f0c99 0xc5a326c5450a92 0x19fc34c495d84aa 0x2586492851692bf) (w 0x1c1c4b1c7650df1 0x259e33d86c092cb 0x1a6c35fc75d0d7d 0x259e4b386fe92d3))) (q (q (w 0x203e437880f002d 0x5a4b5c9630eb1 0x5a4b6c8291112 0x5a409c81310e6) (w 0xc22400c84b1002 0x25be18983170436 0x1aac19686750da5 0x1394270834092e3)) (q (w 0x25d610e831492e7 0x24624aac2bb12a9 0x73411844898912 0x205640a80169233) (w 0x19824bbc25d0591 0x1bca4bcc5470a92 0x25f634e897b8e9a 0x1d94377497f88aa))))) (q (q (q (q (w 0xc524c1c7471303 0x261e1808985847a 0x1c1a4c4c4dd0681 0x1d743ad498b9302) (w 0x19ee33d869e931b 0x6f234fc1df0379 0x20a4423898f847a 0x25fc0aa499191d2)) (q (w 0x264412188469327 0x229c40581bc9323 0x2656364832c9017 0x265e2a385490cc5) (w 0x20a647488290379 0x26663f985c30fc5 0x266e2e285cf0ad5 0x19d60d486750d55))) (q (q (w 0x1922355c04b046d 0x90c4c7499d8c32 0xc4410a82d6931f 0x187434f499f85d6) (w 0x684324864b0a92 0x268602882d68d3f 0x8042cc49a385b2 0x269e1248310934b)) (q (w 0x1b824d4c5330b2d 0x1d7437d46e18eca 0x24024d6c6f11357 0x24024d7c8f30ada) (w 0x22a24d8c8470492 0x21024d9c8ad0ada 0x6f24dac83d0ada 0x1924325828b03c6)))) (q (q (q (w 0x93c18a49b78436 0x6840d282969373 0x127c32689b71377 0x65418983170c6e) (w 0xa0414b464d8556 0x26f64bf815a936f 0x21fa4dfc7db1066 0x263a4e0c8770b82)) (q (w 0x263e4dd81cd136e 0x26de3f985bf0fe1 0x8da4ddc1cd0abd 0x17343f149c3839a) (w 0x17243f849c58fde 0x1f724e4c7e3138f 0xca42b049cb84da 0x1aac16d49cd8646))) (q (q (w 0x20bc00b46ab83fe 0x173445449cf8ffa 0x201c00b49d19116 0xa0c06b480790ce) (w 0x1f1c08e88b481af 0x150c2a485fe93a7 0x74e0d081d293ab 0x16024ebc1df0bd1)) (q (w 0x27662f385e506fa 0x276e2e385c111e9 0x27760e082430469 0x277e174826305ad) (w 0x27862a285490c8d 0x278e073826b0531 0x27961bd837f0bd1 0x210233cc6790e5d)))))) (q (q (q (q (q (w 0x20fa397c8f50b96 0x1cbe39785c50b7e 0x279e41984751089 0x20dc4f4c5cb1199) (w 0x235426688b493d7 0x87c2cc49ed8f8e 0xee42de49ef842e 0xcec20649f18a8e)) (q (w 0x1d3439b49f3866e 0x27d63b287328e6f 0xc2233fc67f0e65 0x151c2dd4733850e) (w 0x27e64c6874893ef 0x1a8c4fdc7550cd1 0xb62351c1a90006 0x1d7439a49fd85be))) (q (q (w 0x27fe4fa87468e6b 0xc4233bc6770ebd 0x120c28d4a01842a 0x280e0e582368a37) (w 0x82a502c6090be5 0xc241884a07842a 0x282e1fa83409413 0x195a33ec67d0d85)) (q (w 0x150c29b46c38b3a 0x1af43ac4537834e 0x144029859a941b 0x134027859a941f) (w 0x284e2d385969423 0x198250ac44909e1 0x136c4c44a178b4e 0x286614286649313)))) (q (q (q (w 0x286e10b821b0465 0x199250ec1d90465 0xaa41884a1f85de 0x288e2b785e29443) (w 0x178a512c2ef05b5 0x11243334a278b3a 0x1b243aa86ea9453 0x28ae303863c8dd7)) (q (w 0x227a516c7550db9 0x158c31f4a2f8c12 0x28ce1a8855a9463 0xd02496c92d03a5) (w 0x78c2c04a358886 0xd0251bc5e30bce 0x10f41a04a398936 0x192c14486329477))) (q (q (w 0x11ec31e4a3d8c8a 0x19240f3857e947f 0x78c3254a418c8a 0x291610182369487) (w 0x25d64f8821f12e9 0x5a4f8c92d0539 0xc523cbc79f0f2e 0x1b22523c317050e)) (q (w 0x27ee196800313f6 0xd020d5c1ab002d 0x9b414e4a498802 0x293613682dc9497) (w 0x6a2527c2eb05b5 0xab4325497192e2 0x294e222866094a3 0x295645081210f85))))) (q (q (q (q (w 0xd7a29ac5430a69 0xcec27a4a5786ea 0xfbc28c44f389e6 0x7ec0ed81bc89eb) (w 0xb7414c829d050e 0x17fa52cc26d05b2 0x8145264a5b8892 0x136626c8664949b)) (q (w 0x297632281e70c91 0x297e07980f7002d 0x55c530c9250a29 0x299606f815694c7) (w 0x1812533c2e50595 0x99414c4a6984da 0x29b63ae869a94d7 0xbe01782a10209))) (q (q (w 0x4161c3838b13f5 0xa861be83730abd 0xb2a1c3c5330bfd 0xe2e08d8a6512d2) (w 0x1984143821f0379 0x16ea537c64914ba 0x181c31c45bb8776 0x9542f24a718ac6)) (q (w 0x29d62b685e894e7 0x29de22a898b0a31 0xc4a53cc12702ad 0x29b437d4a7b8312) (w 0x49c2578a7914db 0x1ac2df83f094fb 0x1b743738003071e 0x1b2c3aa87570cd2)))) (q (q (q (w 0xe8401f832d0d92 0x10444fd406b878a 0x125451c46698832 0x1b761fd8a488d93) (w 0x1b9e1c4811d095d 0x17a42f1821d0b75 0xa1414582d68b77 0x292649285189473)) (q (w 0x29fe03883e302b2 0x18fa540c11b02ad 0x15962b28483123e 0x299406f847712fd) (w 0x2a0e26284ae923f 0x145250eca1d046d 0x1cea4b2c4ad12ca 0x2a1637f85ef0e22))) (q (q (w 0xe3c33986c50dbd 0x9b44154a878006 0x2a2e13686009513 0x6f432585af0c69) (w 0x181414281c70522 0xddc215855d0bfe 0x165c1af8a57066e 0x16ac2c14a578a66)) (q (w 0x188c30d81bd151b 0x6f43248a8c951f 0x180421d82670522 0x77c1a08a8f0bfe) (w 0x2a462e18840951b 0x156c2b08a8d0ade 0x14cc417883b0ffa 0x49c52c882a951b))))))) (q (q (q (q (q (q (w 0x1d643b286f91506 0x187c42384c50ca2 0x17fc41b83410c0e 0x13ec1aa84690fb6) (w 0x2a3452b850908c6 0x14c2ce8831106a 0xe141cb8399072a 0x20ec3fe859b0b2e)) (q (w 0x295e0068533105e 0x9640de82fd0b79 0x2a36189831713de 0x211a549c2d91055) (w 0x16ac0de4a958b4e 0x2974520827f152f 0x246c28a4a998c92 0x1941ec46f38de6))) (q (q (w 0x142c53b89bf07b6 0x13f441b85071066 0x1c4c4998a649237 0xf6c3dd8519023a) (w 0x20402b83d900be 0x140c41a85071066 0x1f6c27e883702e6 0xfe4486405f8a16)) (q (w 0x56a040c08107b2 0x1944dfc45312fa 0xf6c1f483d90cd2 0x286050810e8cd3) (w 0x25d253bca4902ad 0x180a4bac3130606 0x2a6e30d84871532 0x1eea4bfc97f02ad)))) (q (q (q (w 0x5cc0bc87db0252 0x186c1c38a9a8253 0x2a762e688309537 0x157254fc83d0a0e) (w 0x2a8e0e38aa18ae2 0x188c30f81bd0b7a 0x14cc52b85ff03fa 0x2a9619d883b0ffa)) (q (w 0xd343344aa7953e 0x29dc3b88347868e 0x37c02f8173123e 0x2a6423684990f32) (w 0x186c2ff86030b1e 0x20e43fe87fb105a 0x20d441e80371076 0x20dc28587db0a06))) (q (q (w 0x7cc166405f89fa 0xb8432b826105c6 0x1c3c38886c10ec2 0x169c42384c50a2a) (w 0x1c1435786b9121a 0x39407180030ce2 0x16742c287fb105a 0xd1c53b42e3824e)) (q (w 0x2043b882e31236 0xdc41c87fb105a 0x49c27e8837107a 0x140c41a850b0fb6) (w 0xd1e129831685c7 0x1e643b882ab151a 0xb8c0b4817302ea 0x49c02f884513ce))))) (q (q (q (q (w 0x13f441a87db106e 0x20ec3fe85030a16 0x20ac419833b0bd6 0x6140b3405f949a) (w 0x7640e9407d80fa 0xd8c02f8a9c82cf 0x2a9441e8aa7105e 0xd3606f8a7680bf)) (q (w 0x11b424c87990252 0x1ff430d86031532 0x19a63ed81191076 0x180c13682e31055) (w 0x1d8426286510c0e 0x1c3c2d38711108e 0x17ac0408519081a 0x140c41a833b0b3a))) (q (q (w 0x2061ed84fd106e 0x25d2171c3030625 0x1dc43dd83f90556 0x4a40ba816f0f32) (w 0x21144f3808102d2 0x1f6c41b83db0cd2 0x20cc28584fd07b2 0xd8c02f8a9d0096)) (q (w 0x2a9441e882f154e 0xb7c0a787ba80bf 0x2063288653099a 0x295c094c5cd1079) (w 0x17c1cb80551062 0x131454a890c80bf 0x1a643b287070a2a 0x864103436394f2)))) (q (q (q (w 0x1036302859b128e 0x141c52f836108d5 0xa5c0b385e886c3 0xa7c420856307b6) (w 0x18f449186390a26 0x1d6c3ae87490e12 0x59e41e84c50ca2 0x20d4334c5031539)) (q (w 0x21144f381670d33 0x13f454e4167907a 0x59c48dc8370d5f 0x186c30f884706c2) (w 0x9bc3018607088a 0x16742068533107a 0x1ff4417805f002e 0x19444b58a8282cf))) (q (q (w 0x1f6c41b84c5024e 0x140c28584fd106a 0x1036137801686c3 0x20bc2c686050ffa) (w 0x20aa02fc05f02ce 0x1eea0b3c7db06c6 0x131c42382f985f2 0x9b40b34363898a)) (q (w 0x20d43ed80df02e6 0x1e6454e85030a16 0x11b43648499106e 0x2a6c30188331532) (w 0x20bc41d87fd0c36 0x4e2491c83d0676 0x163c16b82dd05da 0x1c0028a6904da)))))) (q (q (q (q (q (w 0x1e6406c811292eb 0x153c0b4817308aa 0x18e431e8515053e 0x1d743a487090de2) (w 0x211c26286510eb6 0x181c222861f0896 0x2a56157829a94bf 0x16ac4864a9b838a)) (q (w 0x37c3cc8a9b037a 0x20ec3fe816701b2 0xaac5464aa58fb6 0x1e643b880eb1536) (w 0x2a940b4817302ea 0x25d452f860304ce 0xcec2ce883b0ffa 0x25d63ed8835107a))) (q (q (w 0x25d252fc2ed14f5 0x13f4419883713ce 0x211428385030a16 0x1b4e369832c92eb) (w 0x2a72546c30314f5 0x20f402f892312ea 0xd84534882a9247 0xe1419d882f0736)) (q (w 0x19a430f88470c0e 0x20f4491858d0bfe 0xd8602f80050b3a 0x6f42de81c91541) (w 0x19a6014855c8393 0x7240d88a8f0ab6 0x14cc2ff86230c3e 0x1ff402f83610676)))) (q (q (q (w 0x5cc0b3405f9076 0x2a5c52041678fb6 0xf6c28b436194ba 0x25d638886f49247) (w 0xc5a547c205128d 0xacc324495592aa 0x18ea550c799152f 0xb941644aa5853e)) (q (w 0x2aa60ca8312954f 0x1572555c2550621 0x24940ac4aad838e 0x9c14d4aaf8a2e) (w 0x2ace158864a9563 0xa5c14c802503a5 0x243255bc1b3156b 0x20bc02f83410b52))) (q (q (w 0x15d45564ab99076 0xa140de8635155b 0x2ae429985ff0c0a 0x17c1a085ad0b62) (w 0x17e417883b0ffa 0xc5255cc2b30f31 0x9644aa4abb82d2 0x5d40b987710f32)) (q (w 0x255641d87fd02d2 0xa5a55ec97b08a5 0xb5c0b34abf8552 0x1e642c7847701be) (w 0x2a6414382b90c02 0x10ec3fe864906c2 0x20cc2118835087e 0x24342d483410842))))) (q (q (q (q (w 0x1f6c02f883b105e 0x20c427e88370a16 0x29620b3c83d0b9a 0x1d94377845301b2) (w 0x46409387071056 0x59c4f389650a2a 0x1f6c41b8955098a 0x1734418850b09fa)) (q (w 0x20d42d5840f0ffa 0x20cc2d388470846 0x24342d483410842 0x20f402f883b105e) (w 0xd86060829882cf 0x15d42ae81db0c95 0xd042d881bc94b3 0x192454cc43f0c3a))) (q (q (w 0x1802560c53314b2 0x2b1630e8ac384ce 0x10ec21e8a6f0cc9 0x29be2d686190682) (w 0x108441984771571 0x9fc0de85b10682 0x29645608a990c02 0x2a43b84ab988da)) (q (w 0x144c28a83ef02d2 0x19443ad875d0e12 0x1b3419640a9898a 0x7740ec80a88d9b) (w 0x15d41dc83bd0aba 0x181c21f8a990682 0x211c0b385330b3a 0x20ec417805f14de)))) (q (q (q (w 0x170c41840a98ffa 0x1452560c5070eb7 0x1be43b287071576 0x87c2cd83850952) (w 0xcec2de821d0432 0x18040638ac10856 0x59c299840f0152 0x211c26284a71082)) (q (w 0x20ec417805f14de 0x59c2998ab90ffa 0x1ff441d882f00be 0x156c2ba8a988153) (w 0x1c063835f0c02 0x1452b46f98a66 0x16f410c859b0736 0x13ec37c842b0676))) (q (q (w 0x129c054883709fa 0x17c53781670a66 0x2a63fe883b105e 0x1be641a85030eb5) (w 0x6f2054c8410152 0xe5c1af4a5784ce 0x156c2ae8029002e 0x6c410c85830b36)) (q (w 0x1574014835e94df 0x2ae62b18a998ab6 0x24be2ad892f0ac1 0x211c30086070101) (w 0xef406280c70176 0xd0421585ad0776 0x17c2ce882f1076 0x20625381670a66)))))))) (q (q (q (q (q (q (q (w 0x7b441581270595 0xd6c3ed859b151e 0x14cc417850b07aa 0x16f4332875b05be) (w 0x10fc21e8a6f0c02 0x1b04040833b084a 0x1bd43b287110eb2 0x20cc4f384510dde)) (q (w 0x103c41787fd08c6 0x24bc1a1884100be 0x20ec0b385330152 0x17a040c8410df2) (w 0x79c55846f588c6 0x2a641af858303be 0x24bc41786f509fa 0x20ec0b385330152))) (q (q (w 0x1912040c081106e 0x15c452b40a98ada 0xa37ac5331532 0x19b422884530036) (w 0x1cac3b287450dde 0x174c38381250246 0x279c4aa851512ca 0x13f43ed8837098a)) (q (w 0x2a437a83bf0a16 0x10fc41a88330c02 0xd0421184210876 0x169c2d585a9108e) (w 0x1fec41680810baa 0x1614417883b0ffa 0x14cc2a5805f081e 0xab414d405f82ce)))) (q (q (q (w 0x59e30c86608103 0x1bbe41581270599 0x192c37ac1df0afd 0x187413386028df3) (w 0x1d9609384ae8e57 0xcb252bc2ad052d 0xa1431a46d18da2 0x20aa537c5ff0c0a)) (q (w 0x247431c4ab185de 0x12fc30385131583 0x6f2563c6670cc6 0x179c2bc82150e56) (w 0xe441f985990bc6 0x17c4178341121a 0x56a564c7fd1076 0x2b2e36380d90d42))) (q (q (w 0x2b2641e8ac91539 0x24da566c2590ee1 0xbe44154acf8566 0x199a17cc127023a) (w 0x2b4e3dd8ad18606 0x2b2451b83f31539 0x20bc1a0883d00be 0xcb2564c90d1076)) (q (w 0x5d456646eb8dd6 0x1bfe38886fe95ab 0x2b5e23684771541 0x9b43508a791055) (w 0x5cc28a87130d8e 0x11b424c879901be 0x145c49482cc8d43 0x179c41583db024e))))) (q (q (q (q (w 0x27bc10a81fb1576 0x179a494c59903da 0x6f449483cf049e 0x1a8452e864904fe) (w 0x1734418850b0fb6 0x20ec3fe84c5121a 0x180c12e883d00be 0x2a7c4198ac90c36)) (q (w 0x6f2350c83d1236 0x110c1408a5d0602 0x1a8442381670cc6 0x180c02f883b0ffa) (w 0x20f434c8ac90c36 0x165402a839a8d33 0x198442346a18b2e 0x20f248dc4bf098a))) (q (q (w 0x9b43774929953a 0x1c3c38886c104ba 0x1dc40f681750a32 0xf6c1e783f90b32) (w 0x20dc4f3890d146e 0x142c27e88350fb6 0x20ec30189290a06 0x6f2377c05f0d32)) (q (w 0x1abc41e4a9d849e 0x85453981bc8d5f 0x1d4431c85630bca 0x144c2cc870f0e22) (w 0x243451b83db079e 0x24a42818835098a 0x211c357883713ce 0x1bbc30386230c3e)))) (q (q (q (w 0x1a64422883b0ffa 0x1a6654f805f1592 0x1bbe09582ed05b1 0x1032387c4f90735) (w 0x85c103492986b6 0x20bc3874a9f859e 0x1c3e19d84fd00aa 0x15d43218a010379)) (q (w 0x29bc27d8a991403 0xd041d883910cce 0xa14417883b0e1e 0x165402a8a9f0bfe) (w 0x1a644d485330c0a 0x18e2387c7fd00be 0x2a644f38ac98ac6 0x210256cc845105e))) (q (q (w 0x24bc4948adb8eb6 0x154417883b0ffa 0x179c1ed85189253 0x1d3410a870b1576) (w 0x2b642b8874b037a 0xe6c2808a9913ce 0x2a7c142882f1076 0x186c49487fd00aa)) (q (w 0x17fc30388370676 0x15c454e474b8c0a 0xf541e7855b0bce 0x1ff430d89290e96) (w 0x181414289a91076 0x17c29985950bfe 0x28021eac70f0d32 0x1c3e142883b0ffa)))))) (q (q (q (q (q (w 0x156c2ae80290819 0x17fc3338a6f0e1e 0x26a43028055153e 0xf541a083b10ffa) (w 0x14cc2ca883b105e 0x178a1eac69900be 0xab4323440d8ada 0x1c40cb87708d33)) (q (w 0x1bec3ae869b02b2 0x5a43dd811d095a 0x1c3e03881588df7 0x1d2e14c8025052d) (w 0x19223fec0710ee1 0xca429b4929855a 0x2e605c80d68a6f 0x9ca06bc1a70a69))) (q (q (w 0x15243164273834a 0x10ae193842a8a6b 0x18ca316c5490c61 0x69c29c46318a92) (w 0xd7e191835e8a73 0x82a103c1a3040d 0x68c104420b8346 0xe6e192839a8413)) (q (w 0x18ba216c3270859 0x15244a4462f8a92 0x18d62a486348c67 0xe722dcc5470b71) (w 0xc94498439d864a 0x15fe2a2857e925f 0x16f22c1c5450b05 0x15142c045bd8a8e)))) (q (q (q (w 0x24c60d18a068b03 0x15aa0f9c19b03e5 0x150430a456b8a7a 0xe3e18e838e8c2b) (w 0x184a30bc5410c2d 0x67413046138a82 0x6760ce825e84c3 0x107a12fc53f0b49)) (q (w 0xc6c1a7441f863e 0x14c60cf8530869f 0x2a6a2d2c53d1335 0xc2c4c7494981d6) (w 0x266e18e8a86931f 0x722082c31d0209 0x19c400141c98012 0x19ce33980028ce3))) (q (q (w 0xa335c66b0005 0x19bc001466d8cda 0x19be35281a88007 0x6a2352c6a70351) (w 0x1b2c19641a98d52 0xcb6367832c8d4f 0x174a1b8c6db06e1 0x1d7434945d38e52)) (q (w 0x1a363a6868c8d27 0x1a521b8c73106e1 0x1b1c34346958e22 0x1a3e363868e8d0f) (w 0x1c5234bc6c70d2d 0x1d5436a46a98eaa 0x1b2e3ab87168d8f 0x19ba335c7570cd5))))) (q (q (q (q (w 0x1d5c353466f8eae 0x1b3e3a2871c8d4f 0x1a92336c7450cd9 0x1d1436646a58e8a) (w 0xe39680028d9b 0x1a22196c72d0659 0x1c1433846898e0a 0x1b4638286d08ce3)) (q (w 0x1ac2345c6c50d15 0x1b1435d46b18d8a 0x19ce36286728d77 0x5a0d0c1a1002d) (w 0x69c00b41af835e 0x68e0d18016834f 0x5a0d2c1a5002d 0x1f6400b41ad835a))) (q (q (w 0x1b5640c80168d8b 0x5a36dc823002d 0x1ee400b47059042 0x1c5641380168e23) (w 0x5a38bc81d002d 0x240de40178ede 0x3e00781bc8013 0x6f2009c0130379)) (q (w 0xc8429841bd9006 0x21d440a45318a76 0x35e19480d68e3b 0x69a29cc5430a71) (w 0x21d40de41a78652 0x1b163f086c4837b 0x1b6a36ac8770da9 0x21fc38246db9102)))) (q (q (q (w 0x1c463df87108e0b 0x1c5a38ac8850e29 0x1ddc00b471790f6 0xe2e0b5838a802f) (w 0x247a394c17514fd 0x151c0e4472d82e6 0x6941ae842a8393 0x85c0094731818e)) (q (w 0x190c31982890cce 0x18042b081df0532 0x1c06080c706be 0xe6c19d83b10856) (w 0x13ec27e84f91532 0x14cc4d4859500aa 0x20bc02f83d50d5e 0x1afc16446af9076))) (q (q (w 0x6c42c085e88e8b 0x2a9a3a6c9f7043a 0x31c30047558242 0x3c00481a48eaf) (w 0x1d5e3ab842a8ebb 0x179a3b7c12714c9 0x14410447778776 0x1ee616c82d7036e)) (q (w 0x1efe16c80510271 0xb7416c82170411 0x200e18483128fb3 0x2a2a40aca6d02b1) (w 0x1d1434d48198c32 0x207621e8a5a8e8b 0x2086300843f0c09 0x27da411c5c71079))))))) (q (q (q (q (q (q (w 0x209e2f185e9043a 0x39443bc0e30ce5 0x25ac257488182b6 0xb9426681210cae) (w 0x280630d80a8923f 0x20c2503c2ff0629 0x1abc41f84fd0b92 0x296e2968ab88d5f)) (q (w 0x160a53fc0c10855 0x195a543c29b03ce 0x244e74a9b85be 0x93c54ec00f0026) (w 0xc4c18a82bb056a 0x103c3014a9f9076 0x299255cc25d154f 0x1e643dd8add823a))) (q (q (w 0x2b7e0b481950322 0x2a72570c5c9107d 0xa62571c21b03c6 0x16ea572c26f01e2) (w 0x167c4204ae78ada 0x1a7423d8abc95d3 0x2bae0e889ce957b 0x20d2576c6070bfd)) (q (w 0x10740824aef89f2 0x2bce25684af15e3 0x12b257ac59d0ca1 0x26b4229496b92d6) (w 0x105c23d80df095a 0x167c350883e935b 0x17bc328852d0b3a 0x1bf44b187370eb2)))) (q (q (q (w 0x1f6c20b811d095a 0x13ec27e84ff1066 0x20d427187bb097e 0x210c422860909ae) (w 0xd0427088470d5e 0x2bde420882f1076 0x1944296859d0d41 0x258c39b87590bde)) (q (w 0xc4a57cc4ad0dfa 0x18ec16f8afb853e 0x244c3ac85630caa 0x2be437e8963104e) (w 0x1f6c20b811d095a 0x13f427f85211066 0x182457b851f09f6 0x138442384bf108a))) (q (q (w 0x135c41a84e30f76 0x210c417883b0682 0x110c49444d78d5e 0x20bc41d83410892) (w 0xaf454e44d789ae 0x12b2271c83b056e 0x1e6408e8a6514da 0x5a40c381950fb6)) (q (w 0x195c2ce85e68a3f 0x4844b586548c77 0x17b4256496b85ca 0x179a57bc6550eaa) (w 0x13f43ad4af98b56 0x112c0a5475b9082 0xbe408e86650f76 0x25f40aa414b8232))))) (q (q (q (q (w 0x3d407889ce82ab 0x2bf62ce859492fb 0x16f257fc4fb1065 0x2af2580c59b0432) (w 0x1f6c20b8adf01be 0x2af60ca8799030e 0x24fa56fc0210341 0xa7c2f9845304ba)) (q (w 0xd2c26589fa9607 0x115c32a81250246 0x24cc4ba875f02ba 0x105c39e873b0e6e) (w 0x1a842ef8a988697 0x38c08283cc960b 0xd2c37280e5089e 0x2c1429685ef0e72))) (q (q (w 0x17342e4883d107e 0x1fec41688390c12 0x20bc41d8341085e 0x210c20b83db094e) (w 0x101c3b880710d5e 0xd2e41984791062 0x14b4227c6070bdd 0x1cd42d38b050cc2)) (q (w 0x172434d883d107e 0x1eec0b681590b9a 0x20ec1a0814b0606 0x20cc20b84a7105e) (w 0x1c7a0a5c83100e2 0x75c2b584cb0da2 0x18f431c8655068a 0x25d43a4875f08a2)))) (q (q (q (w 0x17bc39d87350e6e 0x20f441f8b050a5a 0x18241a585cd0b92 0x20e416f814b108e) (w 0x1f6c2ea84a7105a 0x105c203877109fe 0x13f441884fb1066 0x1abc42184d70a56)) (q (w 0x20bc41d8341085e 0x37c0b889be8297 0x52c54f434b88f6 0x20c4038834b0f32) (w 0x101c3b8841709fa 0x20cc27f87db0a56 0x1abc42184d709f6 0x17ba0a5c75b108a))) (q (q (w 0x296c31c44cb8e6a 0x285c42346e58bde 0x20f441f86e50c12 0x1cd43a385cd0b92) (w 0x37c22986f11302 0x13f427f88310fb6 0x20cc20b846d105e 0x111426b86af1086)) (q (w 0xd0424284970f32 0x21140a5882f1076 0x1b44392414b8eb6 0x125e108848584be) (w 0x19bc372c71b0ad5 0x210c55e8afe8cdf 0x15442f747398d5e 0x1ce40a5475b88a2)))))) (q (q (q (q (q (w 0x1c44c9414b908a 0x1c41a543498692 0x264e0b88a648e73 0x25aa0a5c14b15dd) (w 0x1824423496b899a 0x168c2d0897094b7 0xc4c10d825a8b43 0x18a457145a3862e)) (q (w 0x192c32483170626 0xc524b8c83b055a 0x264a55ec24f05d6 0x12544b84ae39266) (w 0x20bc41d83410296 0x16bc1438a9c92e3 0x297432486610cca 0x147a577c83b0c4a))) (q (q (w 0x105c0c887bb099a 0x2bbc42384fb1066 0xd040a5849509ae 0x20d44b8882f1076) (w 0x20c457086af1086 0x135e08c81568297 0x52e27c84fd0295 0x147e266812115ed)) (q (w 0x165441f8a9f15d1 0x194432a852d05be 0x258c39b87590bde 0x26b425687990dfa) (w 0x1eec423811d0c12 0xeec1d884e712e6 0x52c41d882f097e 0x139e3578843082e)))) (q (q (q (w 0x25c608e84cd0959 0x139c29583fb1521 0x13ec27f88330fb6 0xfee42288310296) (w 0x1e62273c28b0ccd 0x63c0c587710e72 0x1eec26686fa8317 0x1bee145862c831f)) (q (w 0x20fc2d98667142e 0x211c2e185c91082 0x1f6c20b818b031e 0x148427d84ff1066) (w 0x2114418814b0676 0x20d41fd86af1086 0x1ce654284a887f7 0xbb4542c2ab14f5))) (q (q (w 0x18e42b185e295d3 0x1b4257bc6fd1226 0x14c425487190992 0x11442f783c7068a) (w 0x18e43a3898113ea 0x178c51b85630a96 0xe7c2c285a915ee 0x2b6c57084170c12)) (q (w 0x20ec27d85231066 0x20c40a5882d1072 0x2114357884308da 0x2c1657b84a88993) (w 0x52c2d685b30e5d 0x198437d8666960f 0x1abc19d8b070df7 0x1324423814b09ca))))) (q (q (q (q (w 0xc4a1fdc3fb106a 0x1e6418184c98556 0x14243ed44e582e6 0x2c261d88594960f) (w 0x2b4e25f84c715a5 0x165a585cae11061 0x17dc1b18307040e 0x131c48d86670f76)) (q (w 0xebc582491b897e 0x14cc0944b05870a 0xe5448d8b04961b 0x103c58686a10b2a) (w 0x20bc585805f07aa 0x210c41a8831108a 0x285c58486a09237 0x172441f805f161a))) (q (q (w 0x20c4417891b0c0e 0x2b4248dc843108e 0x131c3dd84bf0b66 0x2a7641d8a9c960b) (w 0x2a72584c3030cc9 0x179c2b8821b05fa 0x198433183b70bc6 0x93c54e4b0b8b66)) (q (w 0x28dc1db8a16961f 0x2b6a588c5330bee 0xd8c333491b9236 0x188454e4363897e) (w 0x28dc2f18a170ae2 0x165c1d783b103f6 0x20ec41786a10b2a 0x169c5704b1380be)))) (q (q (q (w 0x178c12b8408962b 0x2b4a58bc5710bca 0x2c5641b8831162a 0x1c2422883c30a25) (w 0x2c6637e89ab12f6 0xf1c289898b08a1 0x2c6658c84a90782 0x20cc20b8adb162a)) (q (w 0x2a7256dc831106e 0x18ac19d8307162e 0x285c37d8667162b 0x172441e883f0b4e) (w 0x1eec2e188410b9a 0x20c441b84bf098e 0x75c2b54b178bd6 0xf8c56685e69637))) (q (q (w 0x2c7e2898b1d87b6 0x170c42089ab0e12 0x198c17c8b069643 0x27d42f78b238c0e) (w 0x1654289852d0e0e 0x12a425683850782 0x2a72592c5c9107e 0x2ca610d8b2794e6)) (q (w 0x285c37d86670c56 0x1022595c5a70bca 0x2cac1db8b2d84b2 0x18e42b185e50bc6) (w 0x2c8c595c5a7108a 0x169c2f5870b1226 0x7b41668ab09647 0x181c2f685990cc6))))))))) (q (q (q (q (q (q (q (q (w 0x244c2578b2b070a 0x1c4c3858b230cfa 0x169c5908b25163e 0x170c42085c9107e) (w 0x20c441b8adb162e 0x2c62558c5eb108e 0x2ac448d4adb882e 0x2b4a48dc835106e)) (q (w 0x1724420883f0b4e 0x13b41a04ab18b86 0x2c5e3338ad389d6 0x20bc0b787bb0606) (w 0x2c7428b4b1f9076 0x2c8e15d8a9c9643 0x2c1a595c2fd062e 0x1eea597c5a7163e))) (q (q (w 0x20bc08e82f9162e 0xf240ac4b319076 0x169c59884af1667 0x170c42085c9107e) (w 0x1c1c4b187131266 0x2cbc5908b35960e 0x1724420883f0b4e 0x20d44188ab10b86)) (q (w 0x103c2544b2193ce 0x16541c284a8965f 0x2cde1ea8533081e 0x81c2f3821b0ccd) (w 0x16541ca83af0762 0x17c3508b130b2e 0x20f4420883f0a66 0x20bc2e685c30b92)))) (q (q (q (w 0x2c8448d4b139062 0x2a5248dc847106e 0x110c5294a95838e 0x2c861288a9c94a7) (w 0xad43164b3984ae 0x13c41818a7b0cc6 0x169c19a83370df6 0x1e6428788471236)) (q (w 0x2a9259dc8450906 0x2b542f283190ac6 0x195416f8a9e8633 0x1954108825e954b) (w 0x645794b3d8ca2 0x1c8c12f4af382b2 0xd542b7855a967f 0x19442b18a269683))) (q (q (w 0xefc59d4b438c72 0x172441f85eb094e 0x178c2b7891a9677 0x2cec4204b4587b6) (w 0x25543ed4b3b8b86 0x16ac5a4c509168f 0xbfc3dd4b4b907e 0x2c1c0b78319169b)) (q (w 0x2d2c3af89131692 0xc663048aa50c12 0x2a960938af314f1 0x1b42579cb331505) (w 0x14c43508719073e 0xb6412e85f10a5a 0x2a944158af30232 0x167416f85090fb6))))) (q (q (q (q (w 0x27d44c686510caa 0x1c1c384893312c6 0x20bc18c85170e26 0xefc3fd882d1072) (w 0x17342e4883f094e 0xbd459143198c12 0x67416c829904ea 0x364415825d0f76)) (q (w 0x2a942f88119023a 0x258c4fa815902b6 0x2cf43b187591266 0x1ce420e85090fb6) (w 0x1c8c35b87190a62 0xf74366832d0da2 0x20e428883c1078a 0x17342e487fb105a))) (q (q (w 0x4740c487ba8a23 0x258c0c187db15e6 0x145c38987071266 0x1824288831902d2) (w 0x12042e188411676 0x120c3cc89e708fa 0x3bc2354319908a 0x179456a8b3506aa)) (q (w 0x1f6c2e4883f0b4e 0x14462e6883d0a12 0x14442b78b1f1669 0x20fc2d385090fb6) (w 0x14462e6883d0b92 0xefc28884911235 0x2c9420784a70a1e 0x21042d3870712c6)))) (q (q (q (w 0x172441f83190b86 0x96418a4491908e 0x1dc43dd83030a23 0x1d8e0b4817d02f2) (w 0x10143ed87fd02b5 0x11ac2f1850901b2 0x173441e83550ade 0x20fc42385a7166a)) (q (w 0x1ff638989330b92 0x294c25289151445 0x12443cc87630ffa 0x1c1c4b18b25081e) (w 0x211c2d383190a1e 0x172441f85c31082 0x144a248c5cd107a 0x12442d3850f168a))) (q (q (w 0x210425383bf108e 0x20fc2e6883d0b86 0xc6456d88330b92 0x75c35386e48923) (w 0x12a431c863d082a 0x1d643af89631226 0x1b3420a84a88dcb 0x2cf42ce872315ee)) (q (w 0xf7c1ee86e50ca2 0x17242e683db0782 0xcac59e46e58c12 0x19d439087270ad6) (w 0x18f410881d704f2 0x244c32886550c72 0x144c384870b131a 0x124430486e50ad7)))))) (q (q (q (q (q (w 0x21143fd882d1072 0x17242e685c31082 0xcdc58a43198632 0x169c37d86610cce) (w 0x17342e4883d107e 0x131426388470f76 0x170c4208319097e 0xc6628783bf0bd6)) (q (w 0x5a40b784e50f75 0x13962998b408923 0x4a2372c2b51539 0x210c02f872789ca) (w 0x178a3afc5c9107e 0x20f23fec37706e6 0x211c2e68b1309ca 0x20fc54884a7077e))) (q (q (w 0xc6442189e70b92 0x179c1be85e4922b 0x18cc14681149237 0x2a7400e82690c02) (w 0x8542b88561040e 0x179c2f1835d01da 0xcec1d78427139e 0x165435083d5072a)) (q (w 0x20f44d4853309ca 0x1d7c48a864f0b9a 0xefc41785c9107e 0x210c4f3846d094e) (w 0x211424187990632 0xa9414c40ed9522 0x245612c85e889cb 0x1dc4010801d0149)))) (q (q (q (w 0xd741f181690ac2 0x1c244e785130a2a 0x26ac1ca83b5075e 0x20f42998b370b2a) (w 0x108421383410b9a 0x1d7c41d882f07aa 0x210418c884301da 0x210442187270b86)) (q (w 0xe5657083190b86 0x4a41dac53314dd 0x20ec2d3805f066e 0x170c42083191086) (w 0xe544198b19081e 0x1a82393cae101da 0x20bc1ea8335161a 0x103c42184a7077e))) (q (q (w 0x20cc3938ae11632 0x3b60768319072a 0x211a18cc5330b29 0x3b607684c51562) (w 0x9ee31f827b0c29 0xe5630f84210bfd 0x2c2213dc27b0c71 0x188430046158c0e)) (q (w 0x71c14d472784ce 0x1e6406f87da8ebf 0x2a961898a7b02fe 0x1022558c29f05be) (w 0xcec2f185e51672 0x18e42b186fb066e 0x199c33086070516 0xbf43324af3908a))))) (q (q (q (q (w 0x2c261a1855a95ef 0x114422a80b1083d 0x9645958a9e961b 0x1e640b4817b0ee2) (w 0x14143ed4a9f8ec6 0x245a0a9c1531627 0x245a58ac05f0ade 0x2a741a085710ffa)) (q (w 0x85c145861f0726 0x199c33089a90632 0x2c6641d882f0b4e 0x255428c83c51101) (w 0x24cc38585050fb6 0x273c37b897b006e 0x1b4c207842908a2 0xd941a1835714de))) (q (q (w 0x17c2d58b15066e 0x1fec41688391076 0x2c6429989e71066 0x2c32440c5c9107e) (w 0x1bae1e183df0dd6 0x20bc1a0842307a9 0xd5c4e74b0d9076 0x15bc53789170852)) (q (w 0x1541c98b0d066e 0x134444089a90632 0x20ec2998b19108e 0x22062e4883f097e) (w 0x2c7428c8301153d 0x20e4366870309aa 0x179254fc847105a 0xdc454e85630436)))) (q (q (q (w 0x444089802b03ca 0x1e641a2845501b2 0xf7c28c81690ec6 0x146458f8b128057) (w 0x256c0158a9f074e 0x1d1c3a787511302 0xa2c222844b066e 0x199c33086fb15e6)) (q (w 0x143c1df88470b4e 0x20d44f38833097e 0x18e458d863c8057 0xb7c0c683148223) (w 0x1eec1f1877104b2 0x14145a3411389a6 0x44c1b8c51903cb 0x1d444c6895b0ca6))) (q (q (w 0x1a9c38d81110e92 0x13442ea882d1072 0x20fc2d5859d0c12 0x2ac431e41138b92) (w 0x1c2c4c689130ca6 0x279c41988450e12 0x16ac4f383710b3a 0xdc64f3883308aa)) (q (w 0x18f416f816915f5 0x1c2c3a386530a32 0x1bc44bd8981131a 0x44c1ef834506e2) (w 0x18244f388330b3a 0x134c3dd88451086 0x20fc41a88810056 0x3b42e6883d0b92))))))) (q (q (q (q (q (q (w 0x166410a8aba8227 0x11540a983cc86e3 0x194c16f89b882a7 0x5a40f2820d04be) (w 0x1d444c6895b0a32 0x1c6c39181110e92 0x20b441c86a70d9a 0x97e30485c90baa)) (q (w 0x93c55282fb1539 0x158c14f85e514e6 0x1c2c48986390c7a 0x18244f388330a32) (w 0x85c1b8474f908a 0x2821b8c59903ca 0x17943cc840901a6 0x158c14f80ff0bc6))) (q (q (w 0x1b8c48986390c7a 0xe141c981530682 0x3643a7816906e2 0x97c1b2834508aa) (w 0xefc41d882f163a 0x13444f388330a1e 0x1eec42288430c12 0x20d4440802b09a6)) (q (w 0x173441e85c9107e 0x442050c11301da 0x2c4a069c6a70e36 0x17941ed851915aa) (w 0x1d1c31c85630bc6 0x2844bd89810e16 0x210c01586090226 0x20f44f388451102)))) (q (q (q (w 0x20d42e4883f0b9a 0x2c6437d402b81da 0x10bc26788470b4e 0x20f42e4883f0056) (w 0x12fc07688350b9a 0x2861298a9c8057 0x3fe366870309a9 0x44e14f83031549)) (q (w 0x1652015c02b1521 0xc5a0a9c5a90726 0x1404015425f84b2 0x2cf2015c0ed106a) (w 0x34c3918749131a 0x1c8a1a2c6090d9a 0x1d1c59e81110d9e 0x11443788981131a))) (q (q (w 0xf7c1ee83450826 0x18242e485cd0786 0x17242e686090ad6 0x1dc42b88b20868b) (w 0xf6c1f1894f0bce 0x18ac3a8895b0a26 0x169c50b8af30df6 0x20f441f8345108e)) (q (w 0x20b441c85cd0b92 0x143c42283bf0ff6 0x170c41985eb1082 0xbf459344138056) (w 0x1a433944d58436 0x16c20d809900da 0x75c39086751606 0x18b431e811104ea))))) (q (q (q (q (w 0x135456386630c0e 0x1a1c4c089f51226 0x1c4c383870b02f6 0xf6c20285130ee2) (w 0x246c3dd894f0472 0x262426f83650ade 0x20fc42385a709b6 0x17342e48345107a)) (q (w 0x20b441c883b105e 0x3b441a88450ff6 0xac2e188411066 0x1baa034c4130bd6) (w 0xf7c2e680d31306 0x19d4390406d87ba 0x444108827903ae 0x194432a86390c7a))) (q (q (w 0x1bc44c0898d0e8e 0x10bc1da840f08a2 0xf7c1e185cd00da 0x7942d5831880db) (w 0x20fc07688350972 0x14542e6883d0b92 0x17fc375897b0e16 0xf7403686070c1e)) (q (w 0x1fec41688391076 0x211c2998833108a 0x21042e4883f1632 0x1a4421802b0b86) (w 0x3b441a85cd107a 0x75c1b2866e80db 0x18f456c821104f2 0x20e432886550c72)))) (q (q (q (w 0x79641e88450ff6 0x15bc18c83931619 0x2bb213cc917162a 0x244c22881e5081e) (w 0x1c243858981131a 0x1b442385130e0e 0x14cc41983bf1632 0x172441f82790686)) (q (w 0x1a442185cd107a 0x20d401585c31082 0x2943b8406d81da 0xf8c0b48047009a) (w 0xd5c2898515139e 0x17c385837906e6 0x114418c859b12f6 0x14cc2078429096e))) (q (q (w 0x169c3fe40a58686 0x207405283b507aa 0x20fc299827900da 0x20ec2e685c9107a) (w 0xac2e188411066 0x3b441a80691086 0x19544ab85148057 0xed419b83d480d3)) (q (w 0x1404015406d9076 0x2cf2015c0ed106a 0x279a052c6d10e4a 0x3b441a802b0a02) (w 0x3b61428a9c8057 0x16f20f2c0b90229 0x166c02f8219066a 0x157213cc5330632)))))) (q (q (q (q (q (w 0x180a1a2c56106ee 0x18cc55b437784da 0xbf433143798c6a 0x169c49d8a168787) (w 0xc641d886a087bb 0x25840ab43df8a66 0xdec1bf894e8827 0x10be09782da8837)) (q (w 0x62c3ed44b7840a 0x156c41e41818302 0x180414482988317 0x16ac06080c70026) (w 0x1a8421585e903b2 0x14cc036856f068a 0xcdc19a883b105e 0x1b41c28b2e89ab))) (q (q (w 0x3421544db84f2 0x13e41fd456b8736 0x1734296818a87f7 0x114c37887350bde) (w 0xdd41bf879901be 0x63a0c5c46d093a 0xac41b88450302 0x4120c0c833082e)) (q (w 0x115c23880af01ca 0x12a42f983c708a2 0x1d644c0896313ea 0x15bc2f1859d0ca2) (w 0x14ac25f85cd107a 0xd94200818b0302 0x1f6c41a841707f6 0x210c30484ff09f2)))) (q (q (q (w 0x21141df87fb1072 0xac41b8833108e 0x15bc26a88268303 0xcd420084f90252) (w 0x20dc1df81810d5e 0xb7c32a41818056 0x63e0fd85bc8317 0x16520c0c1811521)) (q (w 0xb6a0c7c59b031e 0x209a1b2c2eb03f6 0x2d0a24ec3350ade 0x17ba26ac98d1226) (w 0x13ec0c0466f8a62 0x1bea0c0c02b106e 0x15bc29b46cf8b66 0x2b842d3894f0d42))) (q (q (w 0xfec19a882f0802 0x20dc27c83bf0302 0xa5a1fdca910056 0x15bc4a746e384da) (w 0x17342e4883d107e 0xfec35784010dd7 0xae0c0802b106e 0x2a420c0c29f126d)) (q (w 0x1bac420402b8056 0x181c32343fb8b86 0x1ab635681f28803 0x9ca357c2ad0621) (w 0x1bae14e829b04fe 0x20d2381c46d0c91 0x2c8420447219626 0x1c8e2f285e303c2))))) (q (q (q (q (w 0xd02392c5a90b29 0x156a3a4c48f090e 0xd0c396474f8ae6 0x76c08c87990abe) (w 0x163454e84bd0582 0x10fc54c87230b56 0x192c31483370676 0x20bc2b680a9147a)) (q (w 0x2a4441988371076 0x14040158721077e 0xdd454c472d906a 0xdec59647518ab6) (w 0xe4c2c685e50bc6 0x12641a04763877e 0x5cc1a647fd8942 0x126425e87990232))) (q (q (w 0x18c21a6c46d0876 0xacc3238299050a 0x220606c80df0f32 0x29dc4aa85ab06e1) (w 0x1a621b8c4bd0232 0x1bc439a85ef0c0e 0x22041b8840f08a6 0x210c2808833069a)) (q (w 0x29d21a6c56d08da 0xdc61ed83e3159a 0x1d442968763069a 0x20dc1df882f0ada) (w 0x2821a6c5010056 0x29ec18b82ff05f6 0xd3454840a1857e 0xd3639088350e5a)))) (q (q (q (w 0x4a234cc2bf062d 0xdc4015434d869a 0x2a42248a3c86e3 0x138c32347218ada) (w 0x16742d586510c0e 0xedc48544e3897e 0x138c2f1472d8886 0x144c384898d0e5a)) (q (w 0x15b41b8872108da 0x12fc423883b105e 0x15dc51e43718056 0x16a42f144e3866e) (w 0x1d8e31886488e43 0xd3409483711521 0x78454e434d906e 0x189c325821b06e3))) (q (q (w 0x285c2b686670bca 0x27bc33348818b4e 0xd0249bc5af1217 0x189c594493b8b5a) (w 0x285c2b686670bca 0xac5488a9f8b4e 0x2ade15f864a9563 0x2ac61a68ab10251)) (q (w 0x246c563c1e1161d 0x192c31386591522 0x20ec4c485730c8a 0xfea566c02b105e) (w 0xfee41d882f0e5a 0x26241fd8acd0251 0x20ec417834d1562 0xa9c323434d906a)))))))) (q (q (q (q (q (q (q (w 0xd3457043fb8c4e 0x16bc17b8666869b 0x2b362ba8ab29563 0xd3641a84f90699) (w 0x1c8c16085ab1539 0x138c51e864b0c52 0x20f4420856d0152 0xefc41d85cd0b86)) (q (w 0xcec2b68a3c95b3 0x170c56c883d1082 0x1c8a56cc83b0b9a 0x181c314833b15ea) (w 0x15b40548a3d0c96 0xa72576c8471076 0x2b643cc4af384d6 0x210c0158adb08ee))) (q (q (w 0x20dc1a68847098a 0x7841ed8a7495eb 0x16ac4ad8a9d0a2e 0x2bb419d87230ec2) (w 0x5cc51e864b0c52 0x1e642b680a909c6 0x170c56c883d1082 0x20dc1df883b0b9a)) (q (w 0x29d615386488e47 0xbc6178826305b1 0x1f6a56cc28b0c61 0x2bd441985090e46) (w 0xd3442384c50056 0xc1c3334723906e 0xe1439c4aed8b5e 0x1a8410a852d0b32)))) (q (q (q (w 0x189c0f083b7153a 0x12fc325894f0c0e 0x22042b680a90bca 0x105c253882f0b4e) (w 0x113e298844e8e73 0xac1df87391521 0x192c3138ac68e73 0x169c2b680a90bca)) (q (w 0x14b452c48818056 0x181c31385ef153a 0x1c8c4408a90958f 0x22063138a9c8e47) (w 0x4a2391c7230251 0x52c19d8a3d0ada 0xac391883b09c6 0xcdc19d814a89c7))) (q (q (w 0x138e2718a908297 0x26d62e685c31369 0x18c257ac5370b29 0x138a57dc57f0366) (w 0x138e1a688430e72 0x4a239cc62714e9 0x138e3918aff09c6 0x2a72391ca510055)) (q (w 0x2b8257fc305060e 0x33c08044e389c6 0xdac01d89fa8203 0x26c1e68099005a) (w 0xec0388b068077 0x2a0c2548415083a 0xe7c3fd882d1072 0x5f4417883b0e92))))) (q (q (q (q (w 0x2b6c41984930f32 0x1c4c343802b1086 0x144c38389630dc2 0x138c236834d098a) (w 0x26620a8af08077 0xdae41d892f0b29 0x17d430580b30209 0xdaa059c0990bde)) (q (w 0x26425680b30a5a 0xf2404d802d0062 0x1a1c4b189f50076 0x1dc4389870702fa) (w 0xf6c1ff82390a26 0x20fc2d485e30bca 0x15b43fd88390b92 0x20ec3a485c31082))) (q (q (w 0x124c3cc8487105e 0x13142368adb1066 0x138c0158843069a 0x1eec57f86648063) (w 0x1eea01dc4bf098e 0x26625f84c715da 0x2a7a059c9b50055 0x170c420894f0e5a)) (q (w 0x138c015883b105e 0x2b8401888470166 0x1c82018c129106e 0x1b240a58a910dba) (w 0xac018882f1076 0xae57080b309c6 0xdd43a8845b07a9 0xc641789170a66)))) (q (q (q (w 0x1272082c61d14e9 0x16dc54e414b86f6 0xdae30c8928869b 0x4a21e6c26d05b1) (w 0x2b8401583bf0062 0xae454e402b8166 0x19441ed8a268063 0x131438387590a26)) (q (w 0x2cc01587228253 0x17a42d583708057 0x16d433140b38bc6 0xffe3ab85fe86e3) (w 0x2ad220ec2eb0621 0xb9428f445b84da 0x12760f1857e890f 0x171c397856d1079))) (q (q (w 0x16a41a044e3907e 0x16de1c883408a3f 0x266c36c832b069d 0x104195c0ad0ce6) (w 0x114425484ad0036 0x864103460b88a6 0x1b663128a408d0f 0x1b62370c4eb15dd)) (q (w 0x28b41c746d9866e 0x181c54b4721932a 0x185a3abc6510e47 0x185e2f785f504ee) (w 0x1d5a497c6250681 0x289e3cc8721074a 0x113a3abc5d90ead 0x21042e980a90d96)))))) (q (q (q (q (q (w 0x16bc331444f8a96 0x1c642988616945b 0x185e19686d10e7e 0x1144229801b0655) (w 0x11dc513432b8082 0x104195847308de 0x258c4c684a9095a 0x20e438387091302)) (q (w 0x105c41b87fb105a 0x29238cc8470a96 0x29641688390e46 0x2a742d582510bcd) (w 0x181c3248a5d0572 0xfa41d487710ca2 0x2962c28517014a 0xd3a128c0410e41))) (q (q (w 0x1c8e22984510036 0x182431c85d70ca1 0xd042d686fa8baf 0x182e20b860a8df7) (w 0x4a239fc1690625 0x135438541299592 0x1d1c09444d58e12 0x26044fa875a8253)) (q (w 0x1d6e20b86090252 0x174c4fa86cb0cdd 0x1754304875b0252 0x152c57a45d3882e) (w 0x244c2eb466f870a 0x144c384870b131a 0x1b2e1c887248baf 0x1452392c6090ca9)))) (q (q (q (w 0xcdc278475b923a 0x19444fc8638923b 0x18242eb85d90bb6 0x27e61c28af48baf) (w 0x105c305866f0951 0x19be4b189810b0a 0xd02513c05f166d 0x273c1ea8a75884a)) (q (w 0x20ec417835b06a2 0x2a5e15683129523 0x2a7e36887410c25 0x180a51ac3b11469) (w 0x289a564ca791512 0x2b6e2b1891706a2 0xf541a0842515d5 0x2a4448b85610ae6))) (q (q (w 0x14cc13c8391072e 0x29e213cc83b105e 0x10dc54f4a919266 0x9f632b865104fa) (w 0x10de136892d1495 0xffa0c5c6070315 0xfcc505492d8c82 0xfd42bb88269417)) (q (w 0x18740594a9f8682 0xd32570c6450c96 0x17a4413861d03c2 0x15b4054864b0bc6) (w 0xb341708260869b 0xc2c585870d6e 0x49c0728067095e 0xecc3a642e1928a))))) (q (q (q (q (w 0x2bae06c829a8e9b 0x25923a6c74d146d 0x49c53c82e10162 0xb862b88a728163) (w 0x28ce299856f1465 0x1c1c4c089630c15 0x1d5c28b460b8a2a 0x26ac4b187090eb2)) (q (w 0x86407647578952 0x155c2cd8595052e 0x14b457e40ed8aa6 0x27d44c685ef0ca2) (w 0x12b2577c7070e12 0xf9c3908041102a 0xf640328aef0a2e 0x1924325860701da))) (q (q (w 0x1f6c41c8acd0566 0xe1423784730a16 0x279c23b87990eae 0x16142a5860b08da) (w 0x20cc20b882d0ff6 0x20c428188350a0e 0x49439040418056 0x279c38c851681db)) (q (w 0x10430583db08da 0x1fec416890d0b82 0x211c2818835106e 0x20c428388331086) (w 0x1062c288410056 0x1d5e42289e70bad 0x1eea020c0410e5d 0x5bc3cc87710142)))) (q (q (q (w 0x1040b4817302ea 0x141c41b88410eae 0xac418850b0fb6 0x672020c843108e) (w 0x183400185f50d6e 0x1674328801b0aa2 0x19bc4c6845108a6 0x1c1c384898113ea)) (q (w 0x182c0918125024e 0x161420b89650a2a 0x192c31480b28007 0x20ec2b680a9147a) (w 0x192452e80308037 0x8642ce86510c0e 0x12a41c2859b0b2a 0x1c1c3848963131a))) (q (q (w 0x4941d0899a8063 0x56425480e501c6 0x2a6487896302b6 0x2962ea87590149) (w 0x12a4256812300d5 0x145c05289630152 0x20e400d85370062 0x11cc23784770f32)) (q (w 0x20b43fd800308da 0x141c41984170b0a 0x140c41a88471086 0xac418850b0fb6) (w 0x1c6429b80308037 0x1e6400d83db0a2e 0x1614001846d08ee 0x1f6c41b87fb105a))))))) (q (q (q (w 0x210c20b88470a16 0x141c4198503106a 0xe020802b1062 0x260441e8b0908a1) (w 0x145438385c709c6 0x2ada00dc83f082e 0x11dc3cc88230ada 0x14e400d846d00d7)) (q (w 0x20dc4178003107e 0x20cc28188351086 0x10401588310a0e 0x12a42c485ee8007) (w 0x4a42e9896313ea 0xc42289e70c12 0x210c20b8847106e 0x141c4198503106a))) (q (q (w 0xe020802b1062 0x25540b78b4d1575 0x20dc020800315aa 0xac418850b0fb6) (w 0xac13c88308007 0x136a00dc72f121a 0x1cbc020c90d12c6 0x6c4f385150e0e)) (w 0x20c428188350a0e 0x1b8056 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,9298249007416417681454),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(13,623995230898594082319757590560),(21,11677589550),(23,693282995252667918627511648273),(24,3936420487828764974785683730000784539177861166),(29,626471410773622507199491956782),(32,68626507063708112744191676223329099822),(47,8966185102140568354862),(52,37783211944482009621430304),(53,5050916743696615696921485722181678),(54,623996742166823858300951838766),(62,716157013214765195),(64,16711467158),(76,626468690690550892281985720366),(80,75262052458610579360325678),(88,10491820594001481746895511090589070576117716216165727206995824636416221201),(89,596758131887681752606023467054),(92,116560246309013),(105,511804786775564539325184919369362346410050),(107,15705358563),(118,144296340770332491392641808998737805303835),(127,2515266406971510306941989988876316),(128,381162111102365693441758055586132855504904),(130,136905506881717),(136,931039717331005828323848421448),(137,76470978264675920302686231),(165,9298244509318174679241),(169,1085496717980950733),(170,12654610566797003505678),(179,1139547611231781084),(192,133603213361209),(197,1711502561259790428),(199,76171182131347189529133243),(206,1378133375302656018),(208,873790146729820294),(209,873792345753075846),(210,873796743799586950),(211,124804368777350),(212,14905419600110310195234),(213,873791246241448070),(214,873793445264703622),(215,873797843311214726),(222,107214464712872),(228,623993417178057513059625566343),(233,1035923583082487942),(242,534854176828931903333271257224),(249,10994736874783114616842),(259,837765199746654346),(260,1053937981860438154),(261,1053944578930204810),(285,8264925050529462878257),(296,2150183031385254387290908018622491),(303,132503500488849),(304,1378164161628233746),(313,1089973376486105234),(317,931043344219167655751412547668),(318,517249969341432039186687935647780430217282),(336,127007620407462),(368,132506990731433),(369,139100570255517),(376,102816485187738),(380,76471531743561523539468315),(396,1094504467595583690),(405,465523892287811651469759242549489471602715),(406,14794739153262386675778),(418,127008761258150),(419,101166412464273),(420,2089306092920087586909012038434833),(421,36573216146123571549315086),(422,41875732788927864769848757044360101934),(423,12027736546106405347334),(431,963883583378350214),(432,116010826219667),(433,626468993401625645455355109422),(434,129205167038618),(437,139104933011672),(440,1139544862318100653),(443,134156727763131),(444,76171477324290564715593902),(451,1099011915513651410),(453,26296350451642499535708185),(455,12175328513094859710474),(458,1139544311555875029),(461,981897982156300426),(462,1053955576194228362),(474,623996742166823858302160109778),(481,139104597409973),(486,133603280773274),(490,8966176081197418266670),(494,76473524293741835720483018),(495,601710194387062244390360170690),(509,139104932921525),(511,9003105606939157643476),(512,136904768422005),(518,1121528814205984976),(521,29319845686869884500394006),(525,1139543212648243401),(526,102816686669997),(527,12470512453668838203410),(533,981902380739747986),(534,1089988771796639890),(535,846779545692643467),(539,8966153550553152667782),(551,503659279950129192565362111039099829338158),(557,8966153550553823953064),(578,2271899778577775247328590166507564),(579,940939013525403965817992208413),(580,8412692696941886718105),(584,9334836180961596809247),(587,2271899778577775247328590166507581),(590,1080992019110232241),(603,1058449279075721355),(612,12617777305),(613,1878064824006230098),(618,874058513190518806631391395928),(619,1288114707726852118),(620,1139544861244612796),(621,470992671531085351392234073580056909406254),(625,1121524965713494062),(626,99517748945046),(627,1139545411738632373),(633,1135030266232520860),(634,12987016787981636993041),(648,132503768924305),(653,106389936675052951844421657),(655,72846525446943617089863874),(664,194620672491619),(666,1135043461982863572),(667,16242229475),(668,133056612294850),(690,299615645461932312132019552281),(693,65894353330339971014951115),(703,1080992019110232232),(704,1117020816129196200),(705,1117024664621220008),(720,20771479616325677961960456857401491490),(721,8855265913380808163472),(722,1621353595046060072),(731,71032804572534009650282690),(732,1080994218401956012),(733,76171219020335037466517712),(734,1135039063399170220),(747,37783396492999085485949016),(773,1282437145588709876344517400990511179273355296),(777,13724918087124272185396),(778,139102986150005),(779,4125806661722910743014263376529046391998709826),(790,1117027414004367540),(791,1135043461982863540),(792,1135041812513849524),(793,1135043461982617785),(794,1135043461982617780),(797,114856845130878787506634812),(806,16711950489),(820,1044962122311196807),(821,14499438098204019736582),(822,14647012050793696149510),(823,4605433316044745673825652450326202199090675746),(824,14942159955973048975366),(825,15089733908562725388294),(826,15089887040847405711394),(827,1715937986266988600),(828,3481969),(829,3514655),(830,3547451),(831,3121523),(835,1067455377946534026),(836,3318037),(837,3350805),(838,3449113),(839,3547417),(841,3416349),(842,3514653),(843,3547421),(844,136901010129049),(847,9187573042176412975271),(848,71335294344911141176180930),(849,2028404384168011861222355525255174),(850,14647165183078376472610),(851,14499591248083033849922),(852,3187043),(853,846779546028261515),(854,14610298713230186733578),(855,16711647408),(856,3350827),(861,3350835),(862,3383611),(863,3416379),(865,1711498158918041660),(866,711649014735487006),(867,3187015),(868,9187505493132019597506),(869,1085496717980852429),(870,14647165200672710262850),(871,76473708765689470978261197),(872,14942313105852063088706),(873,15052993570294320398402),(874,1035908187906162790),(876,76473745650164372365574357),(877,1089951383434608754),(878,8892357587952331268290),(880,626472924181616039037750190126),(881,133603213639846),(882,6826079028176972095534),(883,104576031414278396255133725),(885,1089973375546343570),(887,102816283877533),(889,1544788004676763680),(890,8855486620552901755047),(892,616566683599825468032359530663),(893,5132063721132041249216388648206530),(895,3514715),(897,136905573728345),(898,1080944184179867760),(903,10551893412126692425745),(904,702641815480746012),(906,1116972981198831736),(907,1053922586415644778),(910,125903880405126),(912,2150183031385254387290908018622474),(913,846849518089030855946956030024),(914,14020088512500852293692),(915,139104530219189),(916,3579064710499651502097),(917,136905506832565),(918,1026942225639678146),(919,16108044462),(920,571994192429384540482069487754),(921,9298010295746184970396),(922,3416435),(923,3449203),(924,139104932790453),(927,12617973793),(930,1292566082363998234),(932,9187505488733838868674),(933,12349489287),(934,5111781311226121239412233716981960),(935,1121523315976511686),(936,70126220951343373106135234),(938,11585118278274758623261),(941,1697910392007360544),(942,68915929865480813025755282),(943,127005942423702),(945,76171514204260216671240372),(946,12765561280205473407007),(951,86441553801713006451875865),(955,1085489020191482032),(971,684627416971264024),(988,8633923006042501169326),(991,539798683541831705747122258066),(1004,8633918497494601515146),(1022,9187505488733100589209),(1024,837749804301860922),(1025,76169189653278356986396828),(1027,927821796849270862),(1029,963869287847886934),(1031,981864992377716826),(1033,1008886590141939808),(1036,1139547611231699131),(1038,133605831188693),(1040,133605831123122),(1041,126455515013166),(1043,9298244509318241714380),(1044,1135006073687965820),(1083,1012661248707141040212998701062),(1088,76473745672651580418359342),(1156,15436726385),(1157,9335115480016474423469),(1158,16108011694),(1159,3383583),(1160,9150666047626010296409),(1161,3449209),(1162,132506722107537),(1163,1094503917638443206),(1164,127005405601962),(1165,132506990485680),(1166,8265136760399987286172),(1167,4612172457219889520669),(1168,36574286124865180886564896),(1169,1585381974309830688),(1170,2892063),(1171,1589788262728384526),(1172,16712106200),(1173,8855473062466563088465),(1174,616567590404861637347895853268),(1175,76473745672681269380055234),(1176,1053944579265749130),(1177,3547423),(1178,1058448728514674830),(1179,1139539913106604205),(1180,101166815060103),(1181,76473302905787504613982402),(1182,133603280773290),(1183,12349489175),(1184,15839617219),(1185,16108011627),(1186,10551947470165694996494),(1187,8965991420966902775942),(1188,11342651527),(1189,8707921645472109117579),(1190,139104596893867),(1191,1139543212648366288),(1192,127558852821167),(1193,1139547611231568050),(1194,72844200873391524008960031),(1195,3121505),(1196,963850593868234838),(1197,3514721),(1198,132503500562592),(1199,3121439),(1200,1292586425543950368),(1201,3383643),(1202,29319845736440270149648410),(1203,2842939),(1204,2580767),(1205,4612208486017445355549),(1206,1134987379708313724),(1207,9297996783847455588508),(1208,12765709898993713274909),(1209,9335079445721964413122),(1210,3514711),(1211,1414228693312036890),(1212,16980418780),(1213,3449175),(1214,783713756471443502),(1215,26599578080260235488083990),(1216,3383639),(1217,3088727),(1218,103365838479520),(1219,139099966382240),(1220,9335079443522806939842),(1221,2892119),(1222,3416445),(1223,1040456870933176495),(1224,1135006074023149614),(1225,10551929440373620023313),(1226,14315123807345938333762),(1227,16980418748),(1228,131955221053470),(1230,1139547611231617208),(1231,102816686686381),(1232,846779546229497995),(1233,103366643826827),(1234,1062978718233223343),(1235,132503769120943),(1236,1094504467595583658),(1237,3416411),(1238,299616249518986732073845473305),(1239,9298280537558256320614),(1240,1135004421198839854),(1241,9187528005075795230806),(1242,1121524411997478958),(1243,131957100101662),(1244,132503769030816),(1245,127558852591791),(1246,26599578080260235488051214),(1247,26599578134303431016497166),(1248,16108011715),(1249,127005338452110),(1250,126457662914590),(1251,128653464297502),(1252,128656686170142),(1253,1094473126345392158),(1254,15503745190),(1255,783706608773414958),(1256,126458200178774),(1257,8265123215508995563547),(1258,16309330130),(1259,1085481871218122919),(1260,74962293209726508034556072),(1261,16108044391),(1262,11745435790),(1263,12550840490),(1264,16711983288),(1265,102816686481555),(1266,132505715417264),(1267,9150548926544216793134),(1268,128657893621807),(1269,128657894260832),(1270,9298167939323382202461),(1271,129206173802669),(1272,1035925782508257414),(1273,1080987070167130256),(1274,3383667),(1275,1135037413930401964),(1276,1090000867968204875),(1277,2028448957264014187361744988487686),(1278,102816283836477),(1279,3088755),(1280,9187573055923462799573),(1281,96218677100679),(1282,13651153631026661179442),(1283,96768634388637),(1284,76169189653278357254930588),(1285,8892357580805304344770),(1286,3121467),(1287,129207784136843),(1288,129207784038539),(1289,1139543212648317098),(1290,9039913523944877555868),(1291,1139544862318485724),(1292,1139531664621740211),(1293,103915594293390),(1294,96218677321870),(1295,139104597278907),(1296,12617908393),(1297,1085497268072218825),(1298,139100771664026),(1299,7018315432755485860436456906645550),(1300,1139545411738575036),(1301,1693488158186602552),(1302,1139544861915447469),(1303,9298086821201158496334),(1304,1693481561116835896),(1305,8966203116541158482121),(1306,8412710712439840768194),(1307,74962293209726508034818248),(1308,134702725243050),(1309,8412710709141372993730),(1310,76171514204269013838266580),(1311,13872496542762007986201),(1312,75264635363109006095352008),(1313,1121515066820534441),(1314,1058442130840731787),(1315,12148146336),(1316,1292586425275514912),(1317,133603213492374),(1318,1094503914617913483),(1319,102815948423322),(1320,16712007896),(1321,139104060383445),(1322,8043744272225300602907),(1323,16711565478),(1324,1121523315976634537),(1325,9297942706013082640430),(1326,136905573990569),(1327,102816686514329),(1328,1292586425544015904),(1329,29319845722898681519357974),(1330,10551929440923711389721),(1331,11585118260681431556122),(1332,133605831098555),(1333,101167217688723),(1334,2842911),(1335,76171477315282266889027794),(1336,1693488165703065688),(1337,132506990739625),(1338,73450656207258018903507091),(1339,29319698112917294823981078),(1340,10551947470165694996502),(1341,103366442328217),(1342,27808651491856696322809878),(1343,981902380739747991),(1344,10551803340134145040406),(1345,12765709902292852490266),(1346,12617752729),(1347,9150666052577034289302),(1348,1094473127419133998),(1349,134156727894203),(1350,139100570230937),(1351,73450914385104509913620614),(1352,15975290227836303171606),(1353,6936777508116310212654),(1354,127004935659670),(1355,16711647392),(1356,70126220951341723301773506),(1357,1711471770639106140),(1358,810743601982406702),(1359,5111783787106199801156788100366530),(1360,9187577545775368224792),(1361,132506655146153),(1362,56826302707419348990279703),(1363,134156727500883),(1364,123707676098713),(1365,132503769120937),(1366,136904701657257),(1367,29319845686869884500393998),(1368,1139539913106481325),(1369,136904768684201),(1370,1035929081311772840),(1371,136904768684185),(1372,134156726722611),(1373,12617908257),(1374,132503701921952),(1375,11946762406),(1376,1589837196700745816),(1377,134156727894197),(1378,136905506963637),(1379,503659944929282275642226633700442706165806),(1380,47524850358956367581995917674912407574),(1381,1950141653927059470),(1382,136904701575337),(1383,1121529910428639382),(1384,139104060407965),(1385,9335079443521531822237),(1387,75264635065798303836463150),(1388,1135041812513849533),(1389,57494040025132940426949879158067126318),(1390,86441553801698162977775641),(1391,873790146729861258),(1392,5050921703014810276826392575721518),(1393,15975272198044228198417),(1394,133603012108435),(1395,623997044324487282064988283088),(1396,12550643865),(1397,12349390871),(1398,1139539913106366621),(1401,102815478497427),(1403,139104597278901),(1404,1085496716772638893),(1405,623995835435588178280642674888),(1407,9334903777295393333294),(1408,76171182140359338062610634),(1410,626470505222982950395367350318),(1413,76473561187227783109394478),(1416,344406966321081349538580940974790129852616),(1419,76473265980758765432438941),(1432,626468993881240988070113959963),(1439,14610325769466728251436)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1314897,get4 s1314897 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1314897 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2ca052ca33144d 0x180c323882b04d2 0x194406f860714f2 0x178c250859d0f32) (w 0xf541fa857715c2 0x1c244c687131266 0x20ac56787988153 0x114c09380d901be)) (q (w 0x2604054840f12ca 0xac41885150e0e 0xe9454d40b3908e 0x17f4390882b05b2) (w 0xc408c8125024e 0x263420784a9095a 0x1c1c38480a912c6 0x1614418882d1072))) (q (q (w 0x12b41d080ec8063 0x1b2c1a040a98952 0xafc324861b0bee 0xf6c570857707aa) (w 0x11dc3cc80310a2e 0x2cc236847308de 0xac418883b105e 0x186c5644031908e)) (q (w 0x20cc3cc84a301be 0xafc20086508167 0x2a7c1f985e30b3a 0x211c41d882f0932) (w 0x128c21d80b281db 0x1c4c499814b01da 0x138c28a8709131a 0xc441f85c7107a)))) (q (q (q (w 0x140c41a80030036 0x141c419850b0fb6 0x2ce41b802b1062 0x3b61a683f3153d) (w 0x171c41e80b31402 0xc441f883b105e 0x140c41a80030036 0x141c419850b0fb6)) (q (w 0x2ce41b802b1062 0x191441e861b01d9 0x20ec41784e30b8e 0xc4059846d107e) (w 0x142c3ed85071066 0xac4188503106a 0xc641b80030036 0xfc107866d0d59))) (q (q (w 0x12bc16682c901ca 0x20ac4a2812714f2 0x181c301825d04da 0x10641ea83f509aa) (w 0x24cc3fd882d081e 0x258c2c287130cfa 0xac41885150e0e 0x20ac0c0863e807f)) (q (w 0x114409380d90a9e 0x20f401f896508a6 0x26040158831014a 0x1c2c489870712c6) (w 0x49c544403f8a2a 0xb640c58602814b 0x464093882b04da 0x9b4058882a8167))))) (q (q (q (q (w 0x181c341860300f6 0x161c07286510cda 0x12bc0ac8157071a 0x20b420784190166) (w 0x24cc2f5802b0ff6 0x1c1c4b187130cfa 0x1ee28a8709131a 0x20ac32b826d13f9)) (q (w 0x12a408c81270b0e 0xfc41f807b12ca 0x1c1c3848963131a 0xc442289e70a2a) (w 0x141c41988370036 0x20d4423850b0fb6 0xc01588310a06 0xc626d890c8037))) (q (q (w 0xfe207806d1219 0xc637889ab0061 0x2a9416f85d90cad 0xfc01884530556) (w 0x10438387590a26 0x1eec0b98799108e 0x1b92018c84102de 0x2aec1898253049a)) (q (w 0x1dc40b9879902d2 0xc4397403f82ea 0x279c01f82ff12aa 0x1e643b887bb0142) (w 0x5a40b9817502de 0x20cc41b80030036 0x20d428587db0a0e 0xe01588310a06)))) (q (q (q (w 0x191200dc5c10c15 0x7ec1a08ac70ae6 0x1eec1cf82db0dc2 0x49c08e86171056) (w 0x24342e0811905f2 0x20bc4b189f5095a 0x193c41688391076 0xc62c286371082)) (q (w 0x1bf439b85c10c2d 0x1c1c28b83e70152 0x11b4239846f0062 0x20b441c85850036) (w 0x105c327802b0ff6 0x6a018c6371082 0x1cbc2c2803113ce 0xac3fd882d1082))) (q (q (w 0x19bc383401b9066 0x113c4fc40318a2a 0xac4b189f50952 0x1922020c5851086) (w 0x14dc15f86cb125e 0xf6c4a7856d0aee 0x20bc02087070a2e 0x175401588311076)) (q (w 0x11dc3cc89e70b4e 0x20b42d3803108da 0x210c20b802b0ff6 0x9742fa40319066) (w 0x20ac25482d90b12 0xbe4093896313ea 0x14544b287070232 0x1b636887408083)))))) (q (q (q (q (q (w 0x104236806b13cd 0x105c00d8031107e 0x1f6c28388331086 0x20c428188350a16) (w 0xcac254401b8056 0x14cc2ff840f12ca 0x26042c2890d0b82 0xc628a870712c6)) (q (w 0xac3fd882d0c32 0x2b6c31c40419082 0x20b4018890d0c0e 0x210401588310ff6) (w 0x1c2c489870712c6 0x20cc02088450a2a 0x141c281801b106a 0x13c2018c02b1062))) (q (q (w 0x26a457f83910db2 0x253433181670b32 0x297415c8a9d0b5e 0x11dc30c87990c92) (w 0x20ec018846d13ce 0x20c428388330a06 0x20dc001801b0056 0x11dc30c8aa08063)) (q (w 0x1cba020c46d13ce 0x10ac1ea40318062 0xa6420d8a5304de 0x1e6406c82b30c92) (w 0x198c17c8a6502ae 0x169c41a88330c32 0x198c57f84f080d7 0x15ec31c8607142e)))) (q (q (q (w 0xcdc1fa894f0ac6 0x28ea03dc5a7066a 0xe142ca83dd1622 0xf54598840f0956) (w 0x244c035884500f6 0x1c1c385893312c6 0x20ec41785150e26 0x169c41a850b0fb6)) (q (w 0xc41b801b0062 0xac41885070a06 0x20c428388330082 0x20dc001801b0056) (w 0x37c53c8a888083 0x1ac553845280d7 0x2c2c3fe879901be 0x24cc4c0883d0c8a))) (q (q (w 0x1c4c38385c709c6 0x20fc41d882f0a2a 0x1ae30c8ad70c32 0x162c13682cd1055) (w 0x1ee12e80a5095e 0x46417c81271525 0x180c14f8a2a8143 0x12b406c840f0532)) (q (w 0x244c03d80a102ae 0x1c2c499867d12c6 0x279c28a87130e0e 0x10441f806b108a) (w 0x20cc41b801b0062 0x20d428587db0a0e 0xc01588310a06 0x142c3ed80030922))))) (q (q (q (q (w 0xe41b802b1062 0x34a00dc4750a31 0x1d1c28c863906de 0x140c41a40318e0e) (w 0xac4188847098a 0x157a020c003106e 0xe5c103406b83b2 0x2641b185950b2e)) (q (w 0x141c419407b8b4e 0x1462050c02b1062 0xfac2b380a59582 0x265436387228153) (w 0x2c44ba873a8163 0x181c2f940b38c2e 0x71c12e803b01a7 0x1e64159829b0532))) (q (q (w 0x27d422980d901be 0xfac28c87071302 0x20b441c86370166 0x105c26084c30c9e) (w 0xea059c54b0b0a 0x18fc303829f0ebe 0x2c406c83690152 0x2604489845308a2)) (q (w 0x20b441c87070e16 0x2a62a584c10986 0x14c439a86150bdd 0x265405886a90de2) (w 0x2114054851907d6 0x210428587db0166 0xac418882d1072 0x1eec26084c3097e)))) (q (q (q (w 0x105c41b8003098e 0x161441a88430142 0x2b42059c54b0082 0x1eec25f80b30b4e) (w 0x20d441b8003098e 0x1ec48640b38082 0x20c4059853701db 0x20dc00180410056)) (q (w 0xfec54e40b3906a 0x17a42f181d9043a 0x25ec385851907b6 0x156c2ae834308a2) (w 0xcec36741298ada 0xda4089863e8297 0x244c22984510162 0x1464383870b1302))) (q (q (w 0x152c416883907b6 0x2a72089c129108a 0xd04333862b0b6a 0x15c42b78aff0076) (w 0x1eec25f883b105e 0x18ac54e4181898e 0x76410e83410076 0x17a42f1855d06a2)) (q (w 0x44c0a581810ab6 0x20c441d872f0252 0x130c02084bf0056 0xc26387bb0982) (w 0x210c0508417106e 0x20bc0598539106a 0x2ce059883f1046 0x44e2ba82c10c95))))))) (q (q (q (q (q (q (w 0x4a604c88810075 0x4a455b856d0e5d 0x44e41b80030226 0x10401580ed1061) (w 0x20fa076c003106e 0x20f429b80ed0b8e 0x279c23b87990226 0x28422680b308da)) (q (w 0x2860208837106a 0x282059c3510e9d 0x28601588310a06 0xa142ad81df1539) (w 0x18142ff8351068a 0x17a076c53307aa 0x17e29981670166 0x1d1c13d85db0a31))) (q (q (w 0x25ec4c087410e16 0x253a058c0b10da2 0x2bfc1ea857b07ea 0x169c50b86670bee) (w 0x131c3dd84bf00f6 0x14641f580b080f7 0x17c20788450152 0x20b441c854b01da)) (q (w 0x130c2f5864f097e 0x1ec42080990982 0x20dc00180410142 0x20cc486802b1062) (w 0x28441a807b0a0e 0x20c441b80030082 0xac4323405f8056 0x784575815680f7)))) (q (q (q (w 0x199401d82f903b2 0xd440354099897e 0x187c3108341153a 0x178c2f485b50132) (w 0x1ae0c0883b105e 0x157c30f81c70075 0x1ac1fa83d10682 0x142c3ed883b105e)) (q (w 0xc4422406b8302 0xc0c33286070c32 0x1754582806b121e 0x20b441c854b0e5e) (w 0x130c02080a1097e 0xc26387bb0982 0x208c0158831106e 0xc641a805f107e))) (q (q (w 0xee30c8a5d0075 0x11b401d850713cd 0xc02080a1106a 0xac41888370062) (w 0xee19d85b88063 0xac41885030061 0x17e20b84528063 0x142c3ed8303007d)) (q (w 0x10400184c70f76 0xac41888370062 0x105c2284003906a 0x20c428180028063) (w 0x105c4df40038056 0x259c165403f81be 0x1ae06f815a8083 0xa04cc9730df5))))) (q (q (q (q (w 0xe015883109fa 0xae330872d0c89 0x1992050c5ad0cc1 0xa8c18940a98c42) (w 0x2ce26586f08163 0x18c2076c21d0cc5 0x4a63238113888a 0x1a20b3c28b0c8d)) (q (w 0x18020c0c4d302f6 0x19dc32a418b8a66 0xae609084ac84f3 0x68217cc2a31539) (w 0x1662195c0250182 0x1440d1434d8406 0xdbe299859a86c7 0x16821c6c2e50cad))) (q (q (w 0x19c21e8c5670ad2 0x2592091c123024a 0x20c11a43d5898e 0xfae120823287bb) (w 0x8da1fac43b0855 0x26f2200c2351262 0x12fc28a441b81be 0x124621d8a7e889f)) (q (w 0x166c2cb83b30735 0x1b6036827a8957 0x94c13dc2bb062d 0xad615a83128997) (w 0x93450344d585f6 0x9c613882d889b7 0x2c02271c2fb0625 0x1802289c3190a66)))) (q (q (q (w 0xc5a298c2690c3a 0x70c118454b830a 0xb6c06182d68a9f 0x159e10d85e68aa3) (w 0x1eda2b4c11d02b1 0x2bec520458982f6 0x7c0d2458b947a 0x9044ec45a1817e)) (q (w 0x158c4a845d38362 0x176e1d784088bb3 0xa6a2f5c0bf0349 0x68411b45fd839a) (w 0x1a1c2ca460d8346 0xeec27846158b36 0x239230bc6650cc6 0x1cd42f9462b93c2))) (q (q (w 0x19c614286628cdf 0xc86190853b0d45 0x17229dc24f0839 0x16f202ec66d0d02) (w 0x8c2b0466d843e 0x3d42f546778042 0x2342340c29b052e 0x76450446838c06)) (q (w 0x3d40e981b30362 0x9e2343c299052e 0x147a13cc6090906 0x16c351451f93ca) (w 0x32c09e405980b2 0xecc2cd405b823e 0x1e43b5411f8b2e 0x1bc3bc46a380e6)))))) (q (q (q (q (q (w 0x1f02351c6a30fc6 0x1aa642687e30236 0x165a356c4d30a29 0x19b416d46b78b56) (w 0x1b6a336c11f0b2e 0x1b2e470800f0012 0x1b3e121823d0011 0x1b66121823d0eb9)) (q (w 0x1b6e11882170415 0x215c00780091001 0x68c0d082308dc3 0x1b960de800f0012) (w 0x8cc118804b15bd 0x1bee20b89648de3 0x1bc2370c0130dc1 0x4c37247198aa2))) (q (q (w 0x1c6638c82da8dcb 0x1fb4004800f0d89 0x18b23a0c7ed0026 0x199c3a7c6630892) (w 0x180441086328eaf 0x17a41dc89f68ee3 0x1d6c31e47fb8bca 0x20061a2835e8eb7)) (q (w 0x8c240ac28705ad 0x2ac2411c1e103b6 0x1d3e17b85af0e9e 0x1002415ca290c59) (w 0x165a416c23703ee 0x9fc40a482f8b5e 0x18be415862e902b 0x20ae1f183ef1131)))) (q (q (q (w 0x20d626284c70fa9 0x1e663dd81790f31 0x1eee3e984830f21 0x20e646184830f49) (w 0x179241ec6dd0bd1 0xf8c28c483f8b4e 0x22060fc82da9083 0x20d43e284d31189)) (q (w 0x24c6517889a925f 0x25363c786090f15 0x17a4aac6190cc5 0x85416d46f38de6) (w 0xba41894967862a 0x26f61dd85b89337 0x2a9a4dfc2010955 0x24bc4f649e78c0e))) (q (q (w 0x27e615e831693db 0x26f633189bd0cc9 0x27f627c84fb0855 0xff61fe84030681) (w 0x100e00f80250469 0x17aa503c2190e81 0xa6c14b84038806 0x25cc4c484f09413)) (q (w 0x289e2248ad3076e 0x191c324837f0de9 0x111419b86f88deb 0x102237cc6f50c62) (w 0x14416c4a298676 0x28ae142828b1472 0x28be10c821d0461 0x14da519c3e10a2d))))) (q (q (q (q (w 0xbbc1884a3b8bf2 0x169c2738a16947b 0x198c513866689cf 0x294e2b685e4944f) (w 0x246a52ec301144d 0x27ba544c5b5049e 0x2a2452e4a93870a 0x29762da87ed0fc2)) (q (w 0x28f2544c5791565 0x169c3314a9b857a 0x2a2439c8740953f 0x2a963208af69543) (w 0x110c1a085b30785 0x15dc3208741154a 0x2a843f687e10af2 0x2a9612a85e88787))) (q (q (w 0x16cc1a0862500f5 0x1fb43f082550bca 0x2a843a08aa506f6 0xdee1e183fb0786) (w 0x1fba1c4c389095d 0x1d241fa43c38ada 0xfee26287e687eb 0x1874550c1c70e81)) (q (w 0x1d0255dc5330bfe 0x14cc30e8ac1955a 0x18041338ac0958f 0x29d2560c533158e) (w 0x7f418c86c50722 0x1fb43f08ac10432 0x1b1253ac35106b6 0x47c1cb8341084a)))) (q (q (q (w 0x1fb43f08a750b36 0x29d61a8835b0a66 0x2aec3a085750ab9 0xe4418c85b11577) (w 0x17fc30d861d0682 0x14cc3f687e114ea 0x11e412845b186a2 0x114425484ad08e2)) (q (w 0x19443ac898112c6 0x1f9c0a787b7099a 0x1fac3ef8429018a 0x10aa062c40f0fca) (w 0xa2c06242518a06 0x2ec1ff86070c6a 0x1fe453782510852 0x16741dd83bd0b5a))) (q (q (w 0xcec1cf83910632 0xefc29985850fda 0x5a40a440bb8fee 0x1c1c3aa85150f6e) (w 0x114437b89810cfa 0x13f43f484c508ea 0x17143f940c58ff2 0x1f6c06285a70293)) (q (w 0x80c02880470fba 0xe5c18c859b151e 0x110421287e70d8a 0x1f943f0840f0846) (w 0x14cc410825d103a 0x8645518740818b 0x14cc18c859b0a26 0x87c0a787b684a3)))))))) (q (q (q (q (q (q (q (w 0x16742de891f0442 0x9bc362439f8ff2 0x187c1288397084b 0x208406285ff0c46) (w 0x16c43fb80bb0682 0x1f841ac835b06a2 0x2ee1a185330fda 0x199c2f3821b0e81)) (q (w 0x79c14d40c58ae2 0x18840628a8686a3 0xebc3988a6f07fe 0x1fb41ef839b0676) (w 0x2a6401380290b22 0x9bc362835706ba 0x14cc3f080bb00aa 0xd662e887da818b))) (q (q (w 0x188c1a8874103ee 0xe4c1a084230bfe 0xa40138a99018a 0x9bc362835d06ae) (w 0x1f8c29987ed0fc2 0x10aa062c0550176 0x1b12220c35f000e 0x1102228c35d084e)) (q (w 0x1b12254c3410726 0xcd41ab86a10852 0x181441084510952 0x1f842c88055018a) (w 0x31605d85330fda 0x15ac21483990d89 0xa142d78aa08ad7 0x15ac2ff860514de)))) (q (q (q (w 0xcdc1aa8357068a 0x47c2cb80bb0fda 0xd7a2d8c533018a 0x160a350c0070a02) (w 0x72454c81b10d6e 0x187c35086c506ba 0xe6421185ff0c46 0x16c41a085970176)) (q (w 0x1f843f680c5023e 0xe7c4e5435d8a66 0x20742cb87410d6e 0x1fb408f83411042) (w 0x16f21cfc5330fc2 0x112c1cf81b11546 0x10841ca85ff0c46 0xe6c002805306be))) (q (q (w 0x16c41a0835d0fce 0xe140628597023e 0x2ec29987ed0fc2 0x17fc3118250818b) (w 0x14cc19d8421072a 0x99c3b8829884a3 0x71c1a8855c86bb 0x29bc233835d0e82)) (q (w 0xd7c12883410b5a 0x2ec3f687e1000a 0x3142cd83190432 0x24ec53743518a66) (w 0x1fb43f0845104a2 0x94606283190a66 0xd0422085ad14dd 0x99c0e4435d8a66))))) (q (q (q (q (w 0xcec2cd83190432 0x26621cfc5331042 0xd7c1ae839f0b4e 0x1fb43f0835104a2) (w 0x94606283190176 0x17fc311861f0391 0x26620e4c33b0846 0xd7c0e4834102a6)) (q (w 0x86405d87ed0fc2 0x14cc062859b0632 0x726128850104a2 0x166c3f1820306b1) (w 0x94629980bb018a 0x29bc06186590979 0x30e21485ff0c0a 0xc6410c86211541))) (q (q (w 0xa621a8c5330b36 0x18cc06383598656 0x30c1ff835114de 0xd5c1a282510d8a) (w 0xc640e4833706aa 0x14cc3f687e1018a 0x86452c87408187 0xd5c2b583190b36)) (q (w 0x2ec299833506ea 0x316061861d0c36 0x47c18c8575140d 0x3141a084a91532) (w 0x14cc3f687e108a2 0x30c30e861b0176 0xc6410c8aba818b 0x26620e4c0c30a66)))) (q (q (q (w 0x7241d783b3081a 0x1fb43f08341023e 0x30c30e861b0176 0xd5c21241c98a66) (w 0x14cc06286050392 0x7262998ac2818b 0x12e4128c33b0735 0x17fc41686150952)) (q (w 0x7243a0826d0a66 0x19dc0148a990aea 0x114406386c506ae 0x1f8406285ff0c02) (w 0x30c05d85330fda 0x118c2b9835e8053 0x1f842ff83f50c8a 0x47c00680050fda))) (q (q (w 0xa40fe859b0732 0x31605d85330186 0x15cc1a282910c95 0x31430d834106ea) (w 0x2ab43a081fd023e 0xa43f687e104ce 0x15aa062c5330186 0x166c08f834106aa)) (q (w 0x1405d87ed0fc2 0x31441086050052 0x2ec4cc41c98a66 0xd044f28a588177) (w 0x15740ec80bb0b52 0x7f418c87410aea 0x208430e81c900aa 0x30c01480c50c02)))))) (q (q (q (q (q (w 0xa629987ed0fc2 0x2ee2d4856f0681 0x2ec2c183350a25 0x208430e80c38c42) (w 0xc643a082670c02 0x1fb43f0805503fa 0x245c299856103be 0x73c36240c58052)) (q (w 0x17fc3008207018e 0x81a0e4c61d0a62 0x31c13486c5039e 0x30a0fec5ff0c02) (w 0x1d040e481fd0c46 0x1fb43f082190b22 0x245c299856103be 0x29ba061c0c50052))) (q (q (w 0xa14144862106b2 0x6dc0e481fd0c46 0x14cc2b087ed0fc2 0xa620e4c0c50052) (w 0x10fc2fd86350c86 0x158419589170392 0x1f8406285330052 0xd460e886c483fb)) (q (w 0x7f43004355818e 0x158432780c506aa 0xd420fec0290a66 0x199a1a8c56104de) (w 0x5243ed4355897e 0x7243a081f706af 0x245c299856103be 0x29742f343598052)))) (q (q (q (w 0x18140fe87f906b2 0x7243a0821506a2 0x15840ef80c50186 0x30e01489170a66) (w 0x15840e685c50fb5 0x31629987f30052 0x2ec3a082671041 0x1fb43f080c50d6e)) (q (w 0xa448b856103be 0xa629980c30b2e 0x107205dc1950991 0x68452b40c3855a) (w 0x7261be8582818b 0x7f646484750c55 0xd4623a847b0f4d 0xd443d9847711a5))) (q (q (w 0x228c24187a286b3 0xdd6154831686bb 0x31c139437d8486 0x102a1cfc2850bf6) (w 0x22c21d9c3370676 0x222a1fac35906ba 0xa5a211c7a108ee 0x19fc3294425850a)) (q (w 0x8f41808310887f 0x112e02682308883 0xa6c14b80bf04e5 0xbfc17d874088a3) (w 0x12a6101894a88cf 0x182225c44b0469 0x17443f144b9877a 0x1d02289c7db0993))))) (q (q (q (q (w 0x1fd2298c255049e 0x16c63f7856b8052 0x1fec32384450a3d 0x77c11a451f8c96) (w 0xafc554464383c6 0x11b432583f48d43 0x151425186448d8b 0x1cc619c8549067e)) (q (w 0x28e2358c6b10dbd 0x181c14746df8402 0xb2432a80c904ba 0x1a4c35f898d027a) (w 0xca429c40c985ca 0xcae193832a8a73 0x26d222ec45d0921 0x62426a46938ba2))) (q (q (w 0x1fae0c984ca89ab 0x28d21a8c35106b9 0x4c3ae435d864a 0x24ee0b58adc8ebb) (w 0x1d3a0cfc19f0641 0x27545374321836e 0x1c8618e87208e9f 0xf4237ac9e10de9)) (q (w 0x1404a43d18a7a 0x1541cd40938126 0x1d7204ac5950b2e 0x6e42e9475d837a) (w 0x1b8642b86e08ba7 0x18d641086350c01 0x245c299866906bd 0xa8c17e83108cd3)))) (q (q (q (w 0x227c1f1878e9297 0x1da41f187c0936b 0x112c10c820a9397 0xa8c1884a078462) (w 0x1b9252cc6e5146b 0x27da537c2a90546 0x3c453549f7866a 0x29d6140829881e3)) (q (w 0xcf4543c5470129 0xbe615482f8951f 0x74a550c9131461 0x1792554c273000e) (w 0x174a55dc5450a8e 0x2b0610f82171232 0x2b0e0e681c113b1 0x1602563c01f0535))) (q (q (w 0x73437a458193ee 0x2b260de81a093ef 0x1bc2567c9f70535 0xd142c146f180a2) (w 0x168414b43458aba 0x2b4607880128b43 0x165c2ca8055040d 0x15410a820695ab)) (q (w 0xb8a02ac9a90632 0x5fc27142e382fe 0x2b6e2b6864695af 0x1a0634081cb0341) (w 0xf963bf83e5111d 0xa6256ec265052d 0xc4a56fc647050a 0xb943924ae188ce))))))) (q (q (q (q (q (q (w 0x165c08f85bc95d7 0x1836009860c95df 0x90c0de86cf001e 0x4c38a4af1847a) (w 0x239457ac009001e 0x2006400856095ef 0x2bee005850912b1 0x234445a805f1145)) (q (w 0x22bc30488b295fb 0x2c0605e813895ff 0x662581c3830069 0x18a1fbc3f907ee) (w 0x2240534b05877a 0x2c2614882d6960f 0x2c2e17582e90dc9 0x2b62586c24f0185))) (q (q (w 0x1abc5288647088a 0x1d7412a8a9b0af2 0xab44f0826304da 0x2f416c4a9b961a) (w 0x1ee617487b895b3 0xa62510c2551441 0x149c4eb4b0f81de 0x2c4e13687709623)) (q (w 0x35a58ac5b50ccd 0x9b43718635038e 0x16d431783709633 0x47426689ac86e3) (w 0x2c7601380f89637 0x116e22d81d90dc5 0x23a2537c54314dd 0x2c7e47288e10c12)))) (q (q (q (w 0x1c544b686090d95 0x2c7c004800f0026 0x25b6584822e8e2b 0x240078013034d) (w 0x98c3ae4b098a86 0x3c00981a09643 0x8f420e4b23837a 0x19fe33f85f2964b)) (q (w 0x2c9e480860911f9 0xc4411881c11615 0x2cae11483109653 0x2ca2596c2e913be) (w 0x6d41218311059e 0x2cbe12183109653 0x14c09c4b31857a 0x63a029c55105b6))) (q (q (w 0x2cce19483250662 0x4f406580cd00b1 0xe5c2cd4059827e 0x33612582328197) (w 0xb7416d82f51641 0x2cd613186d88497 0x2cde12682531641 0xa6459cc0bd05b9)) (q (w 0x2cf62368a509677 0x9b437180250531 0x71459082989683 0x118407c4b43804a) (w 0x7ec49e832088c3 0x11ec02f4b4585d6 0x1d5c01d862c968f 0x110c324403b937a))))) (q (q (q (q (w 0x78c51e4b498c4a 0x2d362cd85b89697 0xf62010c021158d 0x98c318435386a6) (w 0x12c50d4ac784da 0x112a5a7c2d705ba 0x2f414c4b518436 0x2cea5a9c26b05aa)) (q (w 0x284449a4b3b84d6 0x2d560ca83169423 0x2d5e01d821d0ead 0xa622c0c5810ff5) (w 0x73414b4b5981e6 0xa6c0e38b2096b7 0xb3c1884b5d8532 0x42c22f80f896bf))) (q (q (w 0x78c0ec8a510536 0xb6435783131642 0x7042e787da96c3 0xba43a081c70fde) (w 0x279c32a4b6385d6 0xfdc2f449e7895a 0x14544ab872496cb 0xaa45b1829692af)) (q (w 0x2d8e17582e90e82 0x15e45b3c12914a1 0x15d40948acc96d3 0x7ac0848b648253) (w 0x2d740e38571062e 0x1fcc3f787e304aa 0x1f6c2e285cf0ba2 0x1d0415487ed1652)))) (q (q (q (w 0x2d8c17682eb05d2 0x153e121854e8fb7 0x4a25b1c5c10fdd 0x8042a74129857a) (w 0x2d5615d8b548a9f 0x2c2221fc43f0be1 0x1ee323807b056e 0x2d9615382b11611)) (q (w 0x1ea400780130f2d 0x1c5a3cbc7a90012 0x236c009800f0012 0x2db60fa855096d7) (w 0x2dbe00980090345 0xaa45b8cb090c69 0x141c4464b73855a 0x244034b758a02))) (q (q (w 0x2dde4498013001e 0x2de62e785cb11d5 0x5644a2811b0f89 0x198c2f0864696f7) (w 0x68414b4b7d8622 0x2412781bd16ff 0x189c3ae8013001e 0x93c5558b7d0a92)) (q (w 0x245bf4aab8622 0x4c5c0c00f16fb 0x2df25c1c75d037a 0x18ac007875d0026) (w 0xbf418081bd0c6e 0x196c5394b7d9556 0x2df455585790c8e 0x2df630c86469557)))))) (q (q (q (q (q (w 0xb5a5c2c2ad1555 0xbbc3314b8785de 0x2e2e55d86e49713 0x3c00980091025) (w 0x5ec0bc8766971b 0x48409387b6971f 0x2e4e08e87bc9723 0x1e6c3ee80df109d)) (q (w 0x5c40b9877e972b 0x2e5e007801682e3 0x1b525c6c8c91719 0x236400780130012) (w 0x2e6e17e83129733 0x17a2365c0130d95 0x1e44934b9d87f2 0x61418a4b9f9466))) (q (q (w 0x20be0fd882e9743 0x16f25d1c1fb1279 0x2b640d043bd877a 0xa64012828b1456) (w 0x961428289052e 0x18742b68b3d15f9 0x12c41d18720967b 0x105c23c8471095a)) (q (w 0x228c46388d115fa 0x29fc1da4471916a 0x234c23886210c46 0x1bc11381ef167a) (w 0x172c46782590efe 0x26ac4bd89eb0b8a 0x49c53c869b0d3a 0x223c2838503116a)))) (q (q (q (w 0x58411c87e90ba2 0x1ad4189831102d2 0x2ad441b828b1192 0x36414b81bf0366) (w 0x214c14482850532 0x29e20f7c873004a 0x140c3f488b50e7e 0xa6406c828b0a16)) (q (w 0xc4a1dac2850512 0x1cfc0ad447182c2 0x11e6144828b00f2 0x223c23c84710fd1) (w 0x214c0f7867b076a 0x21cc14c80d9004a 0x20dc144828b050a 0xed6283888e83df))) (q (q (w 0x11e629a8a0b129d 0x98430986bb0e85 0x181c381426184ee 0x191213bc6550a2a) (w 0x225a29ac5490a8a 0x188e2e886138b96 0x8c2322c2470629 0x1d3a35dc2d70522)) (q (w 0x1c0e19483270666 0x12ba39fc24d0629 0x73451740418082 0x2cf603781588e87) (w 0x133c3684ba5824e 0x134426786d28da3 0x2ea61cc859a974f 0x2d3a268c4d10da1))))) (q (q (q (q (w 0x131428b46d183fe 0x19de33b8800969f 0xa625d5c4d30f85 0x1e40ac4bad95b2) (w 0x2ec624f8648975f 0x1f0a352c6a5167d 0xe442cc4b3f8236 0x12fc2954bb38b52)) (q (w 0x2084215452b88da 0x26ac4f348218c0a 0xbfc40549e7931a 0x2ede50d8732976b) (w 0x2d3a5dac2fb1769 0xdb44fd4b4f87de 0xe421c80ab0032 0x145428b86550756))) (q (q (w 0x4fc09e815902ae 0x1a5433d895b0eb2 0x134c16486c10d7a 0x104a01cc2e50236) (w 0x269a055c127098a 0x2b4a1d5c28104fe 0x10e62da86671236 0xae234ac91b1311)) (q (w 0x171c45449fb898e 0x2eee30c86649773 0x9ea491c9230bcd 0xeec1a0427b8306) (w 0x25125dec5e713ca 0x49c1644bbf9266 0x2e7612c8b9c9783 0x19525e1c24f15f1)))) (q (q (q (w 0x18945054bc5898a 0xae2d3840d0056 0x174445689b31116 0x22a443588a70b8a) (w 0x2b4c2b784789367 0x169c333866309d6 0x174445688ab1116 0x21ac45385c50b96)) (q (w 0x172c4d988aa88f3 0x1342a983d889d7 0x169c2f3404d840e 0x26ce2218bbc8aa7) (w 0x2ef6262812713cd 0x16624bbc12712ee 0x100a5e3c215043a 0x7342fe82970896))) (q (q (w 0x1bd414286f88807 0x2f2e14386629793 0x2f2a5e6cac30461 0x10f453f42898512) (w 0x188430182990966 0x112c50444b384ce 0x2df41bf849c9413 0x14cc393449d933a)) (q (w 0x10162028a228e4f 0x2c5a53fc5d11115 0x12843254405880a 0xa5a250c2b30ae6) (w 0x251258bc281050e 0x173c2754bcb80f2 0x2f3e0e0845089d7 0x2f462628a611749))))))))) (q (q (q (q (q (q (q (q (w 0x17228fc51f0bc9 0x3741d6803d0426 0x4fc165865701b6 0x1a5c33e898d1502) (w 0xb9438987091266 0x92455a403d8236 0x1f5202ec2ad0ada 0x23aa06dc7d10c12)) (q (w 0x53a06ec94313b6 0x105c2f9413f8972 0x1fc430585b08427 0x28221d6c5cb0b9e) (w 0x10ba25cc00b0396 0x182c2b5442f83fe 0xefc26283ac8ad7 0x1f5c226850d0fce))) (q (q (w 0x14cc41043ad8fbe 0x1e14305878b04da 0x13142e585cf0f0e 0x1134286877d077e) (w 0x22fa2d8c76d0eea 0x276e44c89438a06 0x2400781a10539 0x2f4e59081bd0026)) (q (w 0x2c4c1f187151241 0x2bdc5848b7708ea 0xf8c44e4921853e 0x2f5628a851708ea) (w 0x2142f38b05014d 0xb4c119408587f2 0x56406c80650532 0xb6a169c11902ae)))) (q (q (q (w 0x2f5e10f8b058432 0x182420b867f0e49 0x2f664f388d08cff 0x26344f688b50e4a) (w 0x55c409869b026e 0x235414c80d901d6 0x9da5edc9e30232 0x243c383869b131a)) (q (w 0xc6c18f845684ef 0x1a8c281877c8637 0x15e42f4445780de 0x10b621684bc97bb) (w 0x145428c83ed174d 0x12162c38484974f 0x26dc3f9802916c5 0xc2e588fa8b0f))) (q (q (w 0x2c825b1c1f503f6 0x17f40e08bc90482 0x364001829b05a6 0x27840ac815700de) (w 0x2872169c26d0232 0x15e428f4a1d8116 0x23cc29988fa97bf 0x211a5f0c5cd0b92)) (q (w 0x17242e888fb0402 0xc36f8ada908f 0x17443e587cf0f9a 0x1b7e2e685c30b92) (w 0x192c303846d0301 0x14143e24be38c8e 0x2f9641a84d30f6e 0x294e10f821b14a5))))) (q (q (q (q (w 0x1bf4324873701a5 0x105c4b284ad08da 0x23411b40d3823a 0x232c56d88ce811b) (w 0x17cc2e785c50c0e 0x97413688d1082e 0x153c3ae45f38e7a 0x172436f87cb0f9a)) (q (w 0x2c944f087c10b9a 0x1b7e16782308a9f 0x240a39bc60b0fe9 0x11d43c64be7882e) (w 0x22625f4cbd50a2a 0x6a5f5c5c90b7e 0x6a5f6c7d31396 0x2fb42698907136a))) (q (q (w 0x924372401b97d2 0x2f7e12a8bde97d3 0x1212019c3830065 0x240c13e89e70422) (w 0x2d3c1f48a83082e 0x1f4c3c6811d12e2 0x11d4239846f11c6 0x1c1c18d85170a2a)) (q (w 0x243c4d5898d12f6 0x1e22108c69b0d3a 0x9f6415877907c2 0xe0e58685791641) (w 0x11b445f8473956e 0x121628b851507de 0x203c29b82cf0195 0x2c844a4812916c2)))) (q (q (q (w 0xaac4f089e306ca 0x1fea415c26304da 0x22ec59282490ada 0x16fc2e38003117e) (w 0xb4c41588bd0b96 0x1df424287131266 0x23f2242c2ab13c2 0x1e2a415c7cf01a6)) (q (w 0x20aa5f6c76901a6 0x14545a7846d08e6 0x9b412e82ab13c2 0x1b642e2800297df) (w 0x195419982df0d5e 0xe0c3038ac71056 0x27844f18ab71252 0x98c136825d0556))) (q (q (w 0x20ae5f78709131a 0x2fc620e8215149d 0x191c0ef8bf39642 0x20ac08581130536) (w 0x2fbc389893305a6 0x9b4131848517da 0x64c0c4816904ba 0x121615589e10306)) (q (w 0x6f2415ca2b001d 0x4e40d082d905d2 0x2adc49481df1056 0xa5c4cf810b01d6) (w 0x278c0c181890532 0x2312515c2ab13c2 0x121448287d501a6 0x1434515825d04da)))))) (q (q (q (q (q (w 0x6240b4844d13da 0x11ca069c2ab0306 0x145c28a827d08da 0x12160ef829a88e7) (w 0x181c49486470216 0x25245b082df0caa 0x278c0c18bf11642 0xa5b0c2ab13c2)) (q (w 0x1abc00b86a30d9e 0xb44169813702b2 0x24cc4c68b610232 0x5a423987130e12) (w 0x27844f181830326 0x5e13185030556 0x153c169c5d10005 0x62400b84d30f82))) (q (q (w 0x246200bc5030556 0x211c47980031322 0x2d9a239c5cd0ba2 0x11cc44f43838706) (w 0x140c131801708e7 0x6f45968002802f 0x20ac40381a10ba2 0x3ac55b892903be)) (q (w 0xa6414b899f0216 0x278c0698503002e 0x21da00bc2ab13c2 0x5640ab801900ce) (w 0x105c4b887011266 0x240c46186d3023a 0x220c47188250fa6 0xfa41f6847508de)))) (q (q (q (w 0x1b9200cc5170a2a 0xc59289dd15e2 0x29ca033c06500de 0xc4448682df0d86) (w 0x2d740ec81df0382 0x46414d8bf11642 0x19c0ad815901b2 0x1c4c3848933131a)) (q (w 0x34e13682630032 0x11d4237c11d0df5 0x1e343b4877d0f16 0x258c20b89708a9f) (w 0x1c1c45c87c911c2 0x27b42a7801901a6 0x173c44a401984da 0x1b0e00180d38ba2))) (q (q (w 0x2fc45908b5d0382 0x56406c81190536 0x1bee131806702b6 0x224c54c85cd11b1) (w 0x150c19c854510ea 0xc29685d8908f 0x17442f886390f0a 0x1e2c4a684750b9a)) (q (w 0x211c37d878d0ef2 0x1c2c49989f51226 0x140c00d87130e0e 0x9b412e844d0032) (w 0x27b423788c48033 0x11ca237c9050faa 0x241c23a846f0a06 0x6613682630032))))) (q (q (q (q (w 0x230c08e821102ad 0x2c22108c4750fa6 0x20840d08a4d1632 0x153a237c2970e06) (w 0x19542378b1f00ce 0x46416c82df05d2 0x24cc4c6815b02ae 0x84428a87130e12)) (q (w 0xa6406c899f089a 0x11ce00c89ed0423 0x277459681ff1591 0x1a8c08c800305ba) (w 0x24cc0ad815700ca 0x267c14b801b0e26 0x298a2ecc29901b2 0x231423a86fb823a))) (q (q (w 0x27b423987d5120e 0x36407585d90a06 0x5a400b80190532 0x278c0c181930312) (w 0x14c41ab40178556 0x1fb43f082630db2 0xb5c075836286af 0xc441ab829905b2)) (q (w 0x60c00b87db0fc2 0x1b7a00bc2ab13c6 0x7041b1cb310486 0x11ce59289e11642) (w 0x14541f7847511fd 0x24cc2f945d98a2e 0x174444745f38ad2 0x22d443bc5030dbf)))) (q (q (q (w 0x232403385f31233 0x11ce239883704c6 0x15a420b866f0d35 0x2c945948be88be7) (w 0x17442e18003119e 0x233a337c2631192 0x19bc44749918b86 0x18242f988b50a06)) (q (w 0x2324033847311a6 0x2354131825d0556 0x19e3f4826d11a2 0x2adc49481df1055) (w 0xb7410289ea88e7 0x2e340e082df17b6 0x3ac40989a305d2 0xa5c4cf89e30532))) (q (q (w 0x204c23988d30556 0xa5c4cf810b01d6 0xaac4f180670532 0x23243e3877f0fd2) (w 0x6240c98183002e 0x140c461401782d2 0x11ce28a8bd508ea 0x17ce0a3814305b1)) (q (w 0x19e3bf80670f8d 0x191c221837f0945 0x15d4486466f8c92 0x17144ed482b8af2) (w 0x170c47a49db8ba2 0x1ada531c897149b 0x173c30546b783f6 0x223444d84c50b96))))))) (q (q (q (q (q (q (w 0x1744564c865100a 0x37c03c815a9633 0x1744564889e963f 0x3c5b74ac98006) (w 0x3c09c4b29837a 0xc942db4b318026 0x179c45f45b78b2a 0x173c1e187f296c3)) (q (w 0x12fc57643c38b8a 0x2dbe38985150e5e 0x11d437985a706a9 0x1e343c587890f0e) (w 0x276c2d388bc86ab 0x169c47c478b8b96 0x169c3f84bd591fe 0x2f6e2e285cb0fe6))) (q (q (w 0x21e440d84c70c15 0x2f4a40dc8f70f9a 0x198a43cc2af054a 0xa625f4c2f3004a) (w 0x131c37d487990f2 0x181c25f875a8df7 0x8225f6c6630cce 0x1b2a104c2d71346)) (q (w 0x2ca42cb46cb91c2 0xbdc5824bef9612 0x17142d38898960b 0x2c525fac5d10c46) (w 0x171444c4b1585ee 0xe642cc4bf78ba2 0x9b4582875697f3 0x2c164cb82d90eba)))) (q (q (q (w 0xcf419f84f112f1 0x6c417b8b0497f7 0x240426288be960b 0x1e3c262877c97fb) (w 0x2b2e565871297ff 0x4e21fdc3fb0ff1 0x22fa600c0a70096 0x3fa601c7cf023a)) (q (w 0x2cc416e40ff916e 0x1a543334b319652 0x21e659088788d2b 0x3016160882b0c95) (w 0x1fbc2068a5d06f5 0x17142e78bdb0fe6 0x1fe423a83ac86f7 0x297628585030fee))) (q (q (w 0x9dc12e893f1501 0x71c485875c927f 0x18c426e85b30726 0x1ff414d829915be) (w 0x192c334810b0932 0x2254250856d15b6 0x188c2e78bf710ce 0xe4e15989e10ba2)) (q (w 0x154250c3cf0bcd 0x114202ac5a70632 0x12fc30544dd838e 0x22642a988968b67) (w 0x150429e86389217 0x154c48d85da8a7b 0x69a2a0c5a70b32 0x9b45a088211346))))) (q (q (q (q (w 0x19541d4849695bf 0xc8c2ad43a98ca2 0x69c41043238652 0x2ad224bc26d1682) (w 0x1c09c4c079642 0x7ec2cb4c09800a 0x111c05c4c0b97ae 0x206a087c117021e)) (q (w 0x45e47c88bd08ea 0x7aa40dc75d1661 0x225412b8571038e 0x201a12bc5cf17ee) (w 0x220209ac137026a 0x4c5cb42f585ea 0xa143ae48818012 0xa6c00e810e9663))) (q (q (w 0x179a00ec0eb0e96 0x12f2087c91b0bb6 0xccc192833109ee 0x15e432544f7864e) (w 0x2e063ae8b80972f 0xfc25bfc1a516fd 0xd9c26186cd0dd2 0x114c22a85150866)) (q (w 0x25ec383853d0636 0x29dc34e890f1226 0xd9e093847514f2 0xfc62f38bd71641) (w 0x130e43c82af16b9 0xb5c4d1874b0345 0xa6407388208a7b 0x1ba656386488d9b)))) (q (q (q (w 0x1f9a43cc3df0ccd 0x2232606c5030a16 0x303e60687e30a0a 0x2fd443388791129) (w 0x1d5a43cc5d10b9e 0xb045cb46718ce2 0x225c2cf88988583 0x3c58484aa972f)) (q (w 0x3046282850b1652 0x3c00480130e21 0x10362d4840c8e23 0x3c00480130e09) (w 0x304e51d86f48b53 0x305647d84c51179 0x305e2cb821715a9 0x246c2248ad309e1))) (q (q (w 0x185260cc6630cce 0x18561948011064a 0x305c2ca83b10ccd 0x30764f686569837) (w 0x16da60dcc1b0129 0x199a2dbc3410b5a 0x307e2ca8c17096a 0x1032015c56d0055)) (q (w 0x192c24c87fd1416 0x1b9a206c2b30ada 0x87c2f24499898e 0x308613781a48dcf) (w 0x27ba60dcc1f1835 0x85459444a18942 0x1f8c1f1876a983f 0x309618083709847)))))) (q (q (q (q (q (w 0x5bc613c11b02b1 0x23d45c288f89853 0xaec5c648f591f6 0x1d7400988209857) (w 0x1f8c5d28778985b 0x1f3403c8c28985f 0x30a642d88970fe2 0x1f1403c816f16f5)) (q (w 0x30c6428888d0fce 0x30ce18082fd1611 0x30d626389610ad1 0x30de0b781750ed1) (w 0x30e618082fd15ed 0x30ee0db82fd1379 0x30b261ec75d1041 0x1802616c5050a12))) (q (q (w 0x2daa300c2810516 0x31063008c3f8b96 0x3102621c5691861 0x1fe2620c2ff1612) (w 0x209a622c863128a 0xcf42a288278812 0x2c246164c478672 0x2dc63ae8b70985b)) (q (w 0x312640d85011015 0x30aa625c2e90569 0xc5418b8a470602 0x2e3417e82b49857) (w 0xad66158255049e 0x79607781e5161d 0x2a542b8810903d5 0x12cc3324109838e)))) (q (q (q (w 0x6dc12d44b38c42 0x64c12f4c2b8366 0x2c5c2aa860084bf 0x313655d87fb1706) (w 0x162661b85890ed5 0x30de42680790fb9 0x168c627c1d90535 0xaac0c180e9062e)) (q (w 0x314e2e1885c98a3 0xb4459b807d0e39 0xc4c18b801d0532 0x278c0c180e918a2) (w 0x2e3203ec2ab14be 0x64c265824d1896 0x76403382968997 0x5b418985a305de))) (q (q (w 0x1f43f484cb0efe 0x19e1558a5f0f8e 0x305a03ec6230005 0x304458484cb8a8e) (w 0x315e0b78a8098ab 0x52c02885f70979 0x26242048207142e 0xc4448d8593042e)) (q (w 0x2e1430a85410aa6 0x52e2d38c1b0a86 0x15062d5810f13dd 0x2b522fbcc430f79) (w 0x31665848c110a8e 0x316e33183b11429 0x2f7c160849310d5 0x30445848a8e8583))))) (q (q (q (q (w 0x21ae0c185051896 0x24cc62ec1590991 0x2c24547881a98bf 0x3186492801a951f) (w 0xc4a631c1750f05 0x21ae0c1886b05d6 0x222a632c4d31465 0xa0462a4c678036)) (q (w 0xc5c18982990436 0x31a6155818301d2 0x31ae2d38c331835 0x150655d85411705) (w 0x86c58484cb0eb9 0x56a265c2810a82 0x17443f1888b18c2 0x318c5c045418d46))) (q (q (w 0xaac2c484d508ce 0xa2c56d85409703 0x2e042e88b7709aa 0x1b7c4f782ab04be) (w 0x36407381a10732 0xa5c55a874b0a1a 0x31ac2658b0f0532 0xc155861504be)) (q (w 0xc5fb807d18d2 0x1d2c07381a08997 0x223a2a0c299052e 0x2cc43314b819322) (w 0x1f72598c5a717f6 0x145c4e58c430eaa 0x19ec4ad8c31188a 0x1a8c35986b50d7e)))) (q (q (q (w 0x227c01c87c08d67 0x219444887e31397 0x89c2e8819b109a 0x2dea359c6a30d66) (w 0x23543e382e50e8a 0x1acc42987e913a6 0x2cc2359c6a313da 0x316c3334c43849e)) (q (w 0x310c12d821d178e 0xa6c12e81bf0d66 0xc28680ef161e 0x5a453d807d18d2) (w 0xc4411c83130326 0x145a359c2ab0996 0x89c1ed86b512b6 0xa5c0f68a23037e))) (q (q (w 0x188414285990a6e 0x12fc25a898903de 0x199c33185431612 0x5a400185a71836) (w 0x93c30a82390626 0x32434d44b58622 0x1f04354815b09a6 0x21343f18b77113e)) (q (w 0xa6406c86df0ba2 0xc44127816914f6 0x64c35186b3096a 0x31a426580030626) (w 0x319a4c4c07d0556 0x243c38385d10726 0x1a8c0b484c902b6 0x1d121c9c5010326)))))))) (q (q (q (q (q (q (q (w 0x1f1c172815b0236 0xe4c42987e911aa 0x5a4155829b01b2 0xe4e12e81930d46) (w 0x24a43fe853702a5 0x213a0a9c2ab15b6 0x99c0a94a23967e 0xaac4f0875d050a)) (q (w 0x56400d8a2282a7 0x272a59fc67b12b6 0x66c42688651122 0x2cfc35a82270ba2) (w 0x1b7c12e86a30992 0x26241c981bf02a6 0x29ec30a824f096a 0x1a8c188823902d2))) (q (q (w 0xaac26583130326 0x1404001807d18d2 0x54e0018bf70d66 0x2a642cb82cf1569) (w 0xce42a285470a02 0x2e0c58481bd151e 0x2f1a0cdc2e905d6 0x98c54781fb00a6)) (q (w 0x273a0dfc50d161e 0xb644d181350ba2 0x265c00b41358e96 0x89e1318b211016) (w 0x89c1b284bb178d 0xc440df8501026a 0x297c435819b0626 0xaac03e815313c6)))) (q (q (q (w 0x9ec12a8c5082a7 0x20fc5fb419b8fd6 0x77c18b81890612 0x1434077829b03b2) (w 0x6c40d982ab00fa 0x6fe00181530336 0xc5c113c25517ed 0xe4e155818904f7)) (q (w 0xe6619283990355 0x1fac155814b17ed 0xc0df83930612 0x54c0d981b100fa) (w 0x52e0018153044e 0xc0a582270621 0x7920a5c1530556 0xc9424485db066e))) (q (q (w 0x2bbc2cd811f0bd2 0x14dc51e8311059e 0x9b40ec81df03ba 0x3bc587829b152a) (w 0x297c3f581b50362 0x4244e841bf8556 0xaac12a8317002e 0x15a0eec2ef037e)) (q (w 0x4dc1028bf9077a 0xbbc0ee8b330356 0x6fc28683990362 0x15e4a482ab13c6) (w 0x9540d5cbf70005 0x24c0a580570622 0xaac0a987eb0336 0xfcc2f3405780fa))))) (q (q (q (q (w 0x2bd444285b51832 0x305a03ecabb0a06 0x1345d940939866 0x188427885370722) (w 0x93c56a8bef09aa 0x15245058553129e 0x24c33386630892 0x13630a85030b4e)) (q (w 0x24e12785ab0941 0x199c33183911429 0x64c12d821d178e 0x52e28183130622) (w 0x54e6258abd1035 0x1a64189821b1035 0x66e15f89e11896 0x22b41f7806f1869))) (q (q (w 0x1dec3e187e51142 0x5a40c98017037f 0x303426387b683bb 0x5c18441e58a16) (w 0x89e18b83110312 0xafe18082fd1705 0x278c16c89a30271 0x93c285804d1662)) (q (w 0x2a345fd82bf0622 0x22aa026c2ab0a06 0x172c0268117822e 0x93c5c184b30b9e) (w 0x2e1412f80030b12 0xc442858507077e 0x140c5468bfb057e 0x2e1a1c9c2ab00ae)))) (q (q (q (w 0x52c39743f384ba 0x2a345fd82bf0726 0x52e15580570a06 0x30d20dfc1bf1065) (w 0x1f2c2a9806f07b6 0x2de43f788bb0f0a 0xaac54685890b9e 0xc5c084850b0a06)) (q (w 0xaac02b82550006 0x2dea1c9c14b0fd6 0x301447f4489924a 0x36437d846d08ea) (w 0x276c3f987cf152a 0x1fac2c485c5121a 0xe4c1558a8d0296 0x6fc00180570a16))) (q (q (w 0x52c3f585890726 0x15c28585030a0e 0x27aa0a5c2ab151a 0x1360a58057009a) (w 0x1340dfc5c5119d 0x232a026c14b106e 0xad408483938b9e 0x1340df82ab04aa)) (q (w 0x1622026c14b106e 0x29ea084c16915c2 0x5c0a9414b88ce 0x142c52e87e4856b) (w 0x173c3f744a18a0e 0xb942508be30ada 0x1dac08482b50fba 0x1f943f6850304be)))))) (q (q (q (q (q (w 0x1edc02687f90a0e 0x15c28582ab0296 0x42602b850b0292 0x2c242a38c17187d) (w 0x297c53d82ff1706 0x9da0a4c2ab09aa 0x1dec4278ba505ca 0x10320a5c7c31166)) (q (w 0x1e143c3840d8c2a 0x1f2c20687cc896b 0x181c46b83a8881b 0x2adc324856d135e) (w 0x145418e841108da 0x263438384af095a 0xfb434d890f1356 0x103408e8c350ad2))) (q (q (w 0x173c2e584b500de 0x16242ea85070296 0xaac4f0850b04be 0xb9413b8b7a8297) (w 0x21443e288c508ae 0x97c2c485030296 0x28aa0a5c50b0556 0x52c0a98b0d1642)) (q (w 0x142c0a482ab13c2 0x974366414b8a06 0x1e143c380390a66 0x1e043b6854f0ee6) (w 0x54e3b4878f0eea 0x1ef43e9847517a1 0xb944bb431d8faa 0x11d4481890710c2)))) (q (q (q (w 0x1c1c2568515082e 0x1a6c48786bf1356 0x1bc18e811d0ad2 0x54e2e585cf02a6) (w 0x2ef44c68aff0751 0x97434d847d0902 0xb945d28bd1186a 0x213c458806f0072)) (q (w 0x202443488a50ef6 0x172c0a987c31166 0x115c2448472881b 0x103442888a10efa) (w 0x74108440d8b12 0xad400b801911d2 0x278c12f858913da 0xb7c4f3401d8556))) (q (q (w 0xea2108c26d15be 0x10c41088aff0b96 0x263438384ad0a2a 0x1a6c48783ed1356) (w 0x1f0c08e8159186a 0x22c445288691166 0x1dec108c8a100de 0x52c20689e3003a)) (q (w 0xaac2ea825f0b12 0x142c0a489ed0212 0x15c281804d0a0e 0x5bc2e287ce803b) (w 0x740a481090297 0xe4172893e8753 0x21f43e7885d08e7 0x11f6480881f11ba))))) (q (q (q (q (w 0x22dc406886d08e5 0x11ce42887c5118a 0xaac1d485c508f9 0x1340a489ed0212) (w 0xea600e80570a06 0x5241d481dd0335 0x141c281804d0a16 0x29d20cdc01d00ae)) (q (w 0x9341b38b8301b2 0xc4c46f885d11fe 0x25c0c985c5062e 0x276c0a482ab02a6) (w 0x54c2e288ac82a7 0x27b408483bf0296 0x140c02685070292 0x4260cd801d00ae))) (q (q (w 0x9345c185c511bd 0x77418b8c4b0b46 0x141c0a4801d0212 0x142c02682ab0a06) (w 0x5d45e8401d80ae 0x17e4556890c8213 0x17143c441498c8e 0x13145e088628297)) (q (w 0x243c35f87070bb2 0x5d4037815b0d36 0x2aa0a9c9db0296 0x213c3bd83ef02ea) (w 0x54c45988a1115a 0x36412e81490b0e 0x76414d829708a2 0xc5c16f825503c6)))) (q (q (q (w 0x141c0c48a5f14f6 0x6cc28582ab0a06 0x42c18941498fd6 0x2f8c528829b05be) (w 0x1edc11381e303b2 0x1f943fc876b0942 0x6c40d982ab0a0e 0x54e28587eb0b12)) (q (w 0x44c08586e31005 0x76452886470536 0x6c40d982ab03c6 0xc2416081dc8227) (w 0x44c3578317044e 0x6d40d881b30556 0x642e2840c8227 0xaac11381d9052e))) (q (q (w 0x16244f681b10366 0x142c08981530fd6 0x84200cc5070a06 0x30d41f7840d13c6) (w 0x1f0c450877b00de 0x16240a981130032 0x743f5814913da 0x13415585030a0e)) (q (w 0xc4200cc0570a16 0x1d140ae401d849e 0xa5c03780d904ba 0x1fac0ec877f0536) (w 0xb7c17f8127171a 0x297c53d831710a6 0x44e15584d50312 0x1d54243825d17b1))))))) (q (q (w 0xb9435f89ab131a 0x1dfc0b68ba48293 0x1a6c2e288cf04be 0x19c18b41498292) (w 0x52442982b5002e 0x141c45188c90556 0x44c3e389d313da 0x1fa428188b511aa)) (w 0x142c02680030032 0x1780ae 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1425454),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,123156980629657),(12,1008901984311058479),(13,7140032177226189398194071995605024),(14,132503769120941),(16,12349202567),(18,134703195054261),(20,1094503917570736158),(21,626472924403062546214413787330),(23,693282995252667918627511648273),(24,12618090910408166268998),(25,1049431081818857606),(28,20771215915279992755492794126762762269),(29,626472622208523650349258932396),(30,480499473145944359174848778923432426545168),(31,284753715345052483775252078606),(32,27808651491857247890653210),(38,139103254724761),(41,65893947393870761792094364),(42,626471111014333124269242269870),(43,123159128162457),(44,25942769225118331704186684376394212782683042488326),(45,703177750965524787600633831443),(46,9187564044322604458152),(47,12618090910408166268950),(52,37783211944482009621430304),(53,10551929440923711381518),(54,511805285337479959051515661745160391819330),(61,1121530463204958380),(62,42041866001034476514098571148405309560),(64,16711467158),(66,4888573274855399165251401295134855),(70,932341341542989959),(73,1085496716705636525),(74,8707921672962785788108),(76,5132063721132041249219137427275970),(80,1139544861915709645),(82,36574286156395326617550880),(84,1139544311153000629),(85,309514329630138465305336471574),(88,12617949344),(89,1544798451580813394),(92,116560246309013),(93,15101034649),(97,136901748457645),(98,9187352344901400477830),(100,69289822828910869351608530264234631194),(101,1058470171138932875),(102,1085463728873414798),(105,15436726319),(107,15705358563),(109,9298248970029465772060),(110,16108044518),(118,1139544858761240749),(120,101167217762451),(127,4421872330836653025046226767724572),(128,381162111102365693441758055586132855504904),(130,136905506881717),(132,309514329630174494103362068497),(135,72846488503903778537603216),(136,931039717331005828323848421448),(139,337600321879067103255729466710700696649760),(143,129207784546474),(145,122407096840658888262115334),(148,9298280542513239851177),(154,542280003823524759820440027282),(159,4807475826508591366795195292188810),(165,131951059394576),(170,12654610566797003505678),(179,1121523863249158325),(184,1008885483583037465),(192,37783211944479808718872593),(197,1099011915513651378),(199,76171182131347189529133243),(206,1378133375302656018),(207,29922832695026112912244742),(208,873790146729820294),(209,873792345753075846),(210,873796743799586950),(211,124804368777350),(212,14905419600110310195234),(213,16107815086),(214,873793445264703622),(215,873797843311214726),(222,107214464712872),(223,131956428505135),(228,1117024664621293736),(233,1035923583082487942),(242,932330891282980894),(247,1103505066156212320),(249,10994736874783114616842),(254,1031447472318914647),(259,837765199746654346),(260,8633923006042299809964),(261,1053944578930204810),(265,13651113095329869389874),(275,623989486434942641609551061079),(285,8264925050529462878257),(293,8412557564211637756058),(296,981901830581215370),(299,62266468873160588358434863),(304,4427745561524495081490),(312,1094478076094660755),(313,1089973376486105234),(315,710652844971044110869247524896),(316,309521584070576447955929595929),(317,927842689650786351),(318,1080977169931051089),(324,139104060121269),(336,127007620407462),(348,12765561280206010277917),(351,1139536062735384744),(361,1425487),(368,132506990731433),(369,139100570247325),(376,102816485187738),(378,842268248611438731),(380,101716503920686),(396,1094504467595583690),(397,188022327369750),(398,2810231486030559284874593769269077532907634705),(400,9335169527061300076717),(401,15571148995),(405,116009685147786),(406,14794739153262386675778),(418,9150666051479267508390),(419,101166412464273),(420,2089306092920087586909012038434833),(421,36573216146123571549315086),(422,1062978718233125003),(423,12027736546106405347334),(424,1008923974476701785),(425,7674777890850203615367),(426,23112760262124091149679008536705657348355757621264),(427,6899888525218055077918),(428,1117015863091470423),(430,1026942225639629000),(431,963883583378350214),(432,116010826219667),(433,9187320820255711109286),(434,129205167038618),(435,164715276749294268076870468052390275891216),(437,139104933011672),(439,1094503917571096746),(440,76473708765689468830515373),(442,11812544672),(443,134156727763131),(444,76171477324290564715593902),(445,1139547605525979166),(446,11745435808),(449,5111783787408689510463731888718003),(451,1099011915513651410),(452,12765628834750780792858),(453,26296350451642499535708185),(454,14020088505352482938909),(455,12175328513094859710474),(457,126458870366255),(458,1139544311555875029),(460,8670956114573656211590),(461,981897982156300426),(462,1053955576194228362),(463,134704335896755),(469,132503299317935),(470,37222805838498075430566857117234626590),(473,1080981022584717456),(474,123159731503182),(478,1135039063398908045),(481,1121524410923474974),(486,133603280773274),(488,2535600816102142132265419658395682),(490,29319808829438021958082586),(494,792729752825897095),(495,601710194387062244390360170690),(498,8265069165717538734161),(501,1085463729074946190),(504,596756015381959132575931105434),(505,139100771663923),(506,1117015867252736089),(507,72845492303137862524829848),(509,9298140884736309698590),(510,8412728724089973784721),(511,9003105606939157643476),(512,8633913992245169733770),(513,1040438178899951791),(514,5132046388157954950503711359869073),(521,29319845686869884500394006),(525,26599578080260235488075790),(526,102816686669997),(527,12470512453668838203410),(529,7896134288640320413774),(530,134702523916454),(533,981902380739747986),(534,599229478014840648822615654546),(535,846779546028187787),(539,8966153550553152667782),(540,626470506071623299811903905949),(543,37783212025555599678210098),(544,139100570378413),(549,96768768655499),(551,1585388571379564576),(552,1089973376754548902),(555,5829819695119737282575),(557,8966153550553823977646),(558,119861331779735),(560,65591568229887283272237190),(563,851272699154243614),(567,23021416411157025209913612361663547944782550679686),(568,103366442344599),(569,343046002499700639584647572492423683899423),(572,5132063721131893612195808310640687),(574,343046002945913650864984389376006536036383),(578,128105454051478),(579,940939013525403965817992208413),(584,981904030141407383),(587,73450287285877996671615114),(588,104576031436796394391986205),(590,76473745663680668939780273),(592,623996741465721409032203534366),(596,1062978716488294539),(597,8670987648019868237962),(601,9335146993666846294197),(603,1058449279075721355),(604,101166882349191),(609,8523422685584734494870),(612,113260301246494),(616,122408351372412926619615298),(618,12147990681),(619,1288114707726852118),(620,1139544861244612796),(621,95118494507153),(622,8929264565456276455593),(625,101167217770653),(626,99517748945046),(627,1139543212648267957),(629,1139547609284395055),(633,1135030266232520860),(634,12987016787981636993041),(635,9298167939875755753626),(648,132503768924305),(649,113261375897630),(653,106389936675052951844421657),(655,5111783787106126014170596113776812),(661,1013424276105830489),(664,1085466478122352670),(666,16711983320),(667,16242229475),(668,16242262243),(669,132503702012077),(670,7158183480145938366610),(672,873799494726262922),(677,101166882218129),(680,103366643761299),(681,1139543212648169648),(690,299615645461932312132019552281),(691,1085497266528559277),(692,10551947455322220896270),(693,1440718677569096674396300891420515189666193717238954197022),(703,1080992019110232232),(704,5111781311226231937892171847663784),(705,1117024664621220008),(707,133606770196510),(708,711654512695975969),(709,5111783787408652626005325860470984),(720,7158165454200341913738),(721,8855265913380808163472),(722,1621353595046060072),(724,8855464075063215849584),(728,20463453958416746364141104457382736582520483348496),(729,2464388891940757478950471738584567898133774368),(731,626468692683038006252437831874),(732,1080994218401956012),(733,76171219020335037466517712),(734,1135039063399170220),(745,9150670557827942441133),(747,37783396492999085485949016),(749,8265082710607321956496),(757,873796744135131270),(761,995398333932773533),(763,3189303323845227978463814813693004512841949198),(766,127005942472854),(768,133605830926517),(773,1282437145588709876344517400990511179273355296),(774,4624869764775942602002249773301894),(777,128656685514799),(779,76473561110659443088392348),(785,15705161775),(789,15369437304),(790,1117027414004367540),(791,9150688575525389566132),(792,1135041812513849524),(793,1135043461982617785),(794,9298276039463032750258),(797,114856845130878787506634812),(801,128104850071694),(802,103365838373009),(806,16711950489),(820,73450914556265487358607560),(821,14499438098204019736582),(822,76171182131347188388020378),(823,75264635291046463315312792),(824,9335169527061367193779),(825,15089733908562725388294),(826,15089887040847405711394),(827,8523413693231168536719),(828,3481969),(829,3514655),(830,3547451),(831,309521584070553929409848901682),(832,7158165459148681134218),(833,9003020029747459407968),(835,623991299897477055346306703516),(836,3318037),(837,3350805),(838,3449113),(839,3547417),(841,136904835448911),(842,626470506366924344422225641648),(843,3547421),(847,9187573042176412975271),(848,136904298692761),(849,927828394320977935),(850,2271899778577775211286597128749090),(851,14499591248083033849922),(852,7600896314770914394139),(853,846779546028261515),(854,12987070831177165439005),(855,16711647408),(856,2711851),(859,1085496717980688557),(861,6936818046561747853482),(862,3383611),(863,3416379),(865,15436726446),(866,8560298174177856389209),(867,3187015),(868,9187505493132019597506),(869,1089970077414260850),(870,73450582451812417941160089),(871,1026919682966675591),(872,842270998598623371),(873,15052993570294320398402),(874,1035908187906162790),(876,68915929865480813361356946),(877,70729134154481968390389898),(878,8892357587952331268290),(879,123159127523375),(880,837768498281513018),(881,133603213639846),(882,8412526042313250930856),(883,1085495066230128813),(884,76171514087164425658630323),(885,1089973375546343570),(887,102816283877533),(888,7158129430351393734795),(889,284755528881373903497283764246),(890,9187577558973266985127),(892,5111783787408652626005323712725159),(893,29319808829410534100279318),(895,3514715),(897,138555110088899),(898,1080944184179867760),(903,10551893412126692425745),(904,8412526040113757782044),(906,76171477310752275358351477),(907,1053922586415644778),(908,7158183480145401471146),(910,125903880405126),(912,262473514573395310948597170186),(913,846849518089030855946956030024),(914,14020088512500852293692),(915,1139544312159985845),(916,3579064710499651502097),(917,136905506832565),(918,1026942225639678146),(919,16108044462),(920,1121522216330772632),(921,9298010295746184970396),(922,3416435),(923,181100332382595184690009052202415170545644598450192414),(924,139104932790453),(927,103365704155281),(928,810742502202261534),(929,130307631472813),(932,9187505488733838868674),(933,12349489287),(934,5111781311226121239412233716981960),(935,9298276039463033012434),(936,70126220951343373106135234),(938,11585118278274758623261),(939,9335169527061367193780),(941,36574286124867380446691360),(942,1026919683100868776),(943,127005942423702),(945,76171514204260216671240372),(946,12765561280205473407007),(951,86441553801713006451875865),(952,9298276039463032791218),(955,1085489020191482032),(965,1139541012483096623),(971,810742502202212376),(972,6420169582762187407393),(988,1053945129290055854),(989,9150287705671201398812),(991,539798683541831705747122258066),(1004,8633918497494601515146),(1005,103916399476766),(1013,11342651537),(1021,9298244509318241452204),(1022,9187505488733100589209),(1024,8523413693231168536710),(1027,927821796849270862),(1029,963869287847886934),(1031,981864992377716826),(1033,1008886590141939808),(1034,102816753819818),(1036,1139547611231699131),(1037,564566551271195428713596698780),(1038,133605831188693),(1040,8966135553199758000274),(1041,101716571013289),(1043,5111763977949877245752796574711952),(1044,1135006073687965820),(1045,136904835449001),(1046,6862977020473640075402),(1047,1139539913509134509),(1050,1134992874514653275),(1052,9150566928848098377817),(1054,72846340947976033335263408),(1055,1139543212648366256),(1056,12986944725439192760337),(1059,15369683150),(1083,123159999938607),(1084,76473524266710891167711279),(1088,8412526040113757683728),(1146,1053910490579599466),(1156,15436726385),(1157,76472232863998246252265550),(1158,16108011694),(1159,3383583),(1160,9150666047626010296409),(1161,3449209),(1162,132506722107537),(1163,1094503917638443206),(1164,123151745499183),(1165,132506990485680),(1166,8265136760399987286172),(1167,4612172457219889520669),(1168,2810231489354258246938945303516555253203075089),(1169,106394364519677170971017248),(1170,2892063),(1171,1589788262728384526),(1172,16712106200),(1173,8855473062466563088465),(1174,616567590404861637347895853268),(1175,1135026963334570077),(1176,9298248997517256466510),(1177,3547423),(1178,1058448728514674830),(1179,1139539913106604205),(1180,101166815060103),(1181,10551947485558790660121),(1182,133603280773290),(1184,15839617219),(1185,131955287785562),(1186,10551947470165694996494),(1187,8965991420966902775942),(1189,16980025520),(1190,9298248963432396005392),(1191,1139543212648366288),(1192,127558852821167),(1193,1139547611231568050),(1194,1139547611231781052),(1195,309521584070576447957808676896),(1196,963850593868234838),(1197,3514721),(1198,132503500562592),(1199,3121439),(1200,1292586425543950368),(1201,3383643),(1202,29319845736440270149648410),(1203,846779545893994650),(1204,2580767),(1205,4612208486017445355549),(1206,56826413437433838415724686),(1207,9297996783847455588508),(1208,12765709898993713274909),(1209,9335079445721964413122),(1210,3514711),(1211,8458542304514273450104985848602655),(1212,16980418780),(1213,3449175),(1214,783713756471443502),(1215,26599578080260235488083990),(1216,3383639),(1217,3088727),(1218,103365838479520),(1219,139099966382240),(1221,2892119),(1222,3416445),(1223,1040456870933176495),(1224,131956428505167),(1225,10551929440373620023313),(1226,14315123807345938333762),(1227,16980418748),(1228,131955221053470),(1229,102816686710944),(1230,1139547611231617208),(1231,102816686686381),(1232,846779546229497995),(1233,103366643826827),(1234,1062978718233223343),(1235,132503769120943),(1236,1094504467595583658),(1237,3416411),(1238,299616249518986732073845473305),(1240,1135004421198839854),(1241,72846193342493847952310448),(1242,9298086833846011830353),(1243,131957100101662),(1244,132503769030816),(1245,127558852591791),(1246,9335151511563211866284),(1247,71032730812578761746538634),(1248,16108011715),(1249,127005338452110),(1250,126457662914590),(1251,128653464297502),(1252,128656686170142),(1254,15503745190),(1255,783706608773414958),(1256,126458200178774),(1257,8265123215508995563547),(1258,16309330130),(1259,1085481871218122919),(1260,74962293209726508034556072),(1261,16106864687),(1262,11745435790),(1263,12550840490),(1264,16711983288),(1266,132505715417264),(1267,1032515441575152628765896966170),(1268,128657893621807),(1269,128657894260832),(1270,1135030266030686301),(1271,129206173802669),(1272,1035925782508257414),(1273,1080987070167130256),(1274,3383667),(1275,9187577558970179903655),(1276,136901010202784),(1277,12765583798204147130397),(1278,123709286932626),(1279,3088755),(1280,9187573055923462799573),(1281,96218677100679),(1282,13651153631026661179442),(1283,8744810635517526139046),(1284,873799494592225446),(1286,3121467),(1287,129207784136843),(1288,8670987630975357599883),(1289,1139543212648317098),(1291,1139544862318485724),(1292,1139531664621740211),(1293,103915594293390),(1294,932341341543014539),(1295,139104597278907),(1296,16174776489),(1297,7896044218846057586715),(1298,139100771664026),(1299,76473265980763713637466300),(1300,8265100726655300206736),(1302,1139544861915447469),(1303,130303873360038),(1304,1693481561116835896),(1305,12987016787981905813536),(1306,12617949360),(1307,74962293209726508034818248),(1308,134702725243050),(1309,134705611301043),(1310,139100771778736),(1311,13872496542762007986201),(1312,75264635363109006095352008),(1313,1121515066820534441),(1314,1058442130840731787),(1315,12148146336),(1316,1292586425275514912),(1317,133603213492374),(1318,131957099675727),(1319,102815948423322),(1320,16712007896),(1321,1121528813870096557),(1322,8043744272225300602907),(1323,16711565478),(1324,8412562071110269894824),(1325,9297942706013082640430),(1328,1292586425544015904),(1329,131957100494954),(1330,10551929440923711389721),(1331,11585118260681431556122),(1332,133605831098555),(1333,101167217688723),(1334,2842911),(1335,1022418832051265708),(1336,1693488165703065688),(1337,132506990739625),(1338,103916198338710),(1339,29319698112917294823981078),(1340,10551947470165694996502),(1342,27808651491856696322809878),(1343,117661569302575),(1344,10551803340134145040406),(1345,12765709902292852490266),(1346,12617752729),(1347,8671001163217602461900),(1348,136905372663977),(1349,134156727894203),(1352,15975290227836303171606),(1353,129205301256267),(1355,16711647392),(1356,70126220951341723301773506),(1357,136905372426419),(1358,810743601982406702),(1359,1139544862318485692),(1360,1896143544348508216),(1361,132506655146153),(1362,132506722107561),(1363,134156727500883),(1364,599232499111751435999570624679),(1365,139104932995256),(1367,29319845686869884500393998),(1368,1139539913106481325),(1369,136904768684201),(1370,1035929081311772840),(1372,134156726722611),(1373,16175112368),(1374,132503701921952),(1375,11946762406),(1376,9150670531985795309741),(1377,74962293209725405033259175),(1378,136905506963637),(1379,1135041810500378803),(1380,5111766448993293082123084239659040),(1381,1589853683737419790),(1382,136904701575337),(1383,9187577558970179903638),(1384,8412544054512267288723),(1385,9335079443521531822237),(1386,8707921672960638042284),(1387,101167217762461),(1388,846779546229465235),(1389,1121530463808970936),(1390,101167217819795),(1391,73450287285878546629066898),(1393,15975272198044228198417),(1394,133603012108435),(1395,623997044324487282064988283088),(1396,12550643865),(1397,114852565094406981989916701),(1398,1139539913106366621),(1399,9298240006267967209642),(1400,1026919682966675598),(1401,102815478497427),(1403,1116991675178483832),(1404,1085496716772638893),(1405,878289348310679638),(1406,846824135148410040490903928854),(1408,8043492070650799120522),(1409,1049431082355728518),(1410,9335169496821039210650),(1411,62871780364736984255660168),(1412,124806650757288),(1413,8412566580757278351528),(1414,136905372426413),(1415,118209849475225),(1416,8892344050212528251041),(1417,9298276039463032807609),(1418,1139543211641364653),(1419,12685058214),(1420,4908882928205124501464468920066080),(1421,309521584070549423607439925273),(1422,7896102766745155199122),(1423,86441406191725022686732313),(1424,1026923531391565992),(1425,8412526040113757872262),(1426,102816686661805),(1427,9298249016208954138736),(1428,1026919682631098536),(1429,846777896760860839),(1430,842274297536176295),(1431,103366442475689),(1433,1135039063264878779),(1434,68915929897006010752950418),(1435,1026923531391606929),(1436,842270998262898835),(1437,102816686620819),(1438,10551749296938616569873),(1440,133603213639815),(1441,8412557571908487667847),(1442,1139547060938694829),(1443,103367622207080622914215958),(1444,1139547609755197624),(1445,1139538811380236457),(1446,72544293951494368339001514),(1447,106390084321065885076029457),(1448,851276548451647627),(1449,846779546632274067),(1450,123706870669465),(1451,626472622208523650349258932401),(1452,118209849475219),(1453,127005942497455),(1454,8523422685585539956886),(1455,842274297401966763),(1456,8707845101870696497242),(1457,1135009922045796476),(1458,136904432885932),(1459,9298280542513306992820),(1460,76171514204273958687506601),(1461,1053941280395296874),(1462,846779546028318867),(1463,8762627418979369448588766626906144),(1464,76171477315282263801692328),(1465,9298253489575971668140),(1466,14429143118),(1467,927840490828922958),(1468,15705358383),(1470,1139547611231748280),(1471,873799492578656390),(1472,131956429406304),(1473,1026921882191233192),(1474,16980582641),(1475,139100771729578),(1476,139104597409979),(1477,8892141388229699272872),(1478,1008905284121591904),(1479,684626314707345437),(1480,711654509138894875),(1481,6862891406993494630427),(1482,7896044219949998620695),(1483,8855491110951476633678),(1484,1035926881885814886),(1485,139100570427552),(1486,132506722099345),(1487,279803768724178316658479456278),(1488,103365905473681),(1489,1094503914685292717),(1490,86441553675605619815735313),(1491,8276094665860160089353457924046865),(1492,1058470171944239243),(1493,7895909093815544946774),(1494,846779546632339603),(1495,10551893420373096783898),(1496,1121530462734844057),(1498,963874235381686358),(1499,76169300342752747478810766),(1500,126458199367766),(1501,1139547611231649980),(1503,15975290227836303171598),(1505,132506923434157),(1506,14020088509750865256508),(1507,129206173704365),(1508,5111783787408652626005323712716967),(1509,86441553765684210439553055),(1510,74962293209725405033259178),(1511,8929061902373264679081),(1513,8412557569709464420502),(1514,9335169524304802873450),(1515,130304678666394),(1517,1139541008456212510),(1518,1121528812326486185),(1519,623997044324460240123305754793),(1520,1135040711994867791),(1522,9297861643417470869534),(1523,9150674997646566547539),(1524,1139540461117464757),(1525,16107815019),(1526,626468993438280442822187745312),(1527,8707921674059747000488),(1528,102816686645402),(1529,8412557571908957438106),(1530,139104127402031),(1531,16107814959),(1533,1139536614840287388),(1534,9298239996914467348573),(1535,9298140877039728304144),(1536,36225682062139169238487847251502792840),(1537,8855419025868774957083),(1539,69521647185413086167531688),(1540,981871590655615111),(1541,1058470169796780186),(1542,13892272158),(1543,6040436766),(1544,8670996634326120333471),(1545,75264487744118767924699303),(1546,9298212975316300472413),(1547,8707921672960839467182),(1550,940910600448647946072283250748),(1551,1026919682966642856),(1552,1094481374092542086),(1553,7600770206280807227422),(1554,9335169527061702672557),(1555,10551803340134145040398),(1556,5801348564849305909820899254345775),(1557,1080963428250927248),(1558,8966144539505473159327),(1559,5801279225698446264863704062746656),(1560,5801308950768048777652101878333487),(1561,139103456174248),(1562,29319808793381737081315342),(1563,7600896314764337471503),(1564,1139547057851531384),(1565,1139544862251368629),(1566,4929190102657622598936509646438546),(1568,73450877469094515328655407),(1570,708177871660773671217211375630),(1571,76171219020333387930517648),(1572,564557181837802967308845678678),(1574,41875611089516366971630733439259738280),(1575,101166949408918),(1577,131953878229050),(1578,581888947072105059453028860063),(1579,10551974491763392094230),(1580,71031254901898485949595807),(1582,86445796872598936122245134),(1583,130873820743436558292697102),(1586,106390084321065884270723101)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1314897 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6c41138255037d 0x228c15580170366 0x13400180190a0e 0x19bc332401780ae) (w 0x13618286270033 0x1e943cd8bcb0f25 0x19bc5dd40578f42 0xac3d640678c32)) (q (w 0x15aa015c79f0f56 0x1fbc3f887e507ea 0x1f7c0f2837b181a 0x172c2e785d10fae) (w 0xac3d741138a0e 0x94c1518af68057 0x63418a8313049a 0x4c5848c3c8293))) (q (q (w 0xe9c21980fe82a7 0x1c1c28c851507da 0x1df41a5815b121e 0x3fe43680df08ae) (w 0x4c0078009101d 0x1d9c12687968337 0x11420eec17502e6 0x7960e3857516fa)) (q (w 0x84646186fb0fa5 0xa62113c75f057d 0x2cdc16c89a31602 0x97e18883130332) (w 0xad60b9816f0f21 0xad43c981790f6d 0x1f3c2d382e0856b 0x22ea160c7cb0f9a)))) (q (q (q (w 0x173c4ed878b05c2 0x1eac06f88a8860b 0xc1437d80d9044e 0x88c00b82bf0582) (w 0x2fec2e285cb0b9e 0x284c38242278a1e 0x2dac009800f0012 0x89c1548c331652)) (q (w 0x17142e5830105fa 0x1bea113c50f17f6 0x1ebc45687cf01be 0x143c111801713b6) (w 0x9640cc42c18b8a 0xdc2182c3130622 0x1c4402acb4500aa 0x2fb21bdc7cb0f9a))) (q (q (w 0x140c10886fb0f16 0x143c111801707ea 0x1543d643a98a0e 0x22aa206c7970f56) (w 0x37c40588a900aa 0xaa41bd83a9081a 0xb04182829f0546 0x173c28383f5044e)) (q (w 0x44c2818bfb0b96 0x1562878223002e 0x13ac01584770581 0x44c02a82ad1556) (w 0x173c2838223002e 0x140c5fd85c50b96 0x88c00b82b50a1e 0x2fc58e40558a1e))))) (q (q (q (q (w 0x243414d82970abe 0x44e12a81d903c6 0x2dbc0378bbf10b9 0x276c12d8789168a) (w 0x89e2e282230e5e 0x243c2738707089d 0x1bc01f815b11ee 0x230a1aac0df06aa)) (q (w 0x12cc1aa40ff81fe 0x143c111801707ea 0xdee4cb8b8286ab 0xfd4327835501fd) (w 0x3fe2878223002e 0x1eb43d885b309cd 0x3fc3ca879d0f4a 0x143c111801707ea))) (q (q (w 0x11e445440ff8966 0x93c1bd84b301fe 0xc440c68113044e 0x17142e585cf0626) (w 0x5c1fa83030276 0x16a207fc50f0446 0x2a4442e422791be 0x37c1138b4516de)) (q (w 0x5c39789db0f5e 0xd562e2850f0446 0x2bdc5b585a717d9 0x16d45f6807c8753) (w 0xfd418183a9049e 0x1f6283850f002e 0xaa403e83551159 0xfd407f829f0546)))) (q (q (q (w 0xefc2878223002e 0x17142e585070a06 0x16cc576407d80aa 0x11dc089837b11fa) (w 0x19c4ed881f10fa 0xac35788f5009a 0xab455584eb0e62 0x193c28782230c6e)) (q (w 0x172c2e78507077e 0x1cda015c3030b8a 0x1fc43338029097e 0x1f7c5ed87d70fde) (w 0xfd403e87e70fca 0x143c11180170056 0x173c2838503077e 0xa602a83030b96))) (q (q (w 0xaa40ee85310fe5 0x5a418983150546 0x171402a83030052 0xa62878223002e) (w 0xae58f83e11491 0x4d2026ca23175d 0xc4459b829915b2 0x1e84241889c80ab)) (q (w 0xdc434a887880cf 0x188c5bb8301049e 0xb845c288671126 0x2fd42e785d1112a) (w 0xbf4182407d97ee 0x5c5fb807d0546 0x1cfa07fc50f0446 0x22e40cd4135831a)))))) (q (q (q (q (q (w 0xb8624188608337 0x1d9a1aac1430ccd 0x19c1f1878d0906 0x2e921b8c5150a2e) (w 0x21341b8888d124a 0x2fa425f84df0ef2 0x219c2738b85080a 0x2fd403e88951126)) (q (w 0x173c2e8862317ee 0xc0c2878223002e 0xaa40ee437b81fe 0x5a418983150546) (w 0x143c111801706f6 0xa426480ff0606 0x3fe1268ba08053 0x265c5908b29170d))) (q (q (w 0x12fc305889a86f7 0x108c44584e70e4e 0x22544028865181e 0x172c3118bf700fa) (w 0x313a1d4c5cf0ba2 0xaa4189831102c2 0x10360c28346880b 0x544284850b0751)) (q (w 0xea62878223002e 0x1f2219c7831101 0x1da203ec50b0546 0x113e5c7879102fa) (w 0x11e63cb81790e21 0xb8c1898bfb057d 0x5a4282850f00fa 0x1034227407d8752)))) (q (q (q (w 0xea403e82a905c6 0x1f62878223002e 0x14242828ae515bd 0xa603e8028857f) (w 0x1f61b782190631 0xea63a081350ed5 0x2ffc26281351051 0x129c28c851507c6)) (q (w 0x12065d2877a881b 0x143c61785070942 0x12ce283884c8913 0x12d65bb85071015) (w 0x131444f85071165 0x122448787070a2a 0x12ce259884e8977 0x174425a81350976))) (q (q (w 0x1e5c09a87668977 0x49c5d28a65098f 0x24045e188288997 0x17141ed84c5182a) (w 0x1c1c28c85150b96 0x1dca275c4a7121e 0x4d42a7c15b00de 0x13ac26586e1172a)) (q (w 0x12ec226850d0942 0x129c2878223002e 0x1ed424189068977 0x52424187968997) (w 0x52615682a3026a 0xfd428385d100cd 0x88c00b84bb0ad7 0x12ee15682a30a1e))))) (q (q (q (q (w 0x16a63ee8c370bed 0x1f0c2d9cba50079 0x1e8c459880910d2 0xefc28384a10966) (w 0x143c4f68223002e 0x17663898933094e 0x1f8c44f88050b65 0x25942e8831f0f82)) (q (w 0x176402b85a91722 0x5c28a87131266 0x129c28789ed0446 0xb86170879a8b67) (w 0x143c11180170ad5 0x1e4453387b48ad7 0x2e444a28a65044a 0x1e6c49d87bc844b))) (q (q (w 0x19f428684a1044a 0x16cc389844d1266 0x12ec4f6856b0a2a 0x143c1118017094e) (w 0x2dd444544bb855a 0x66c09a877c8bef 0x202c09a877a8c17 0x17da30ac60b0a02)) (q (w 0x2c7c3fc46998ba2 0x1a8c0ad46b38f6a 0x1e845bb80df026a 0x1c4c49985d1181e) (w 0x93c57c86228d6b 0x17445bb813504fa 0x1a6435a851907b6 0xa8c2878223002e)))) (q (q (q (w 0x184433a46b58976 0x1c1c31e802f174e 0x1a7448789130d1a 0x37c106806f02b6) (w 0x66c461860b1142 0x20343d2886d116e 0x140c28384a1118a 0x143c11180170d6a)) (q (w 0x12ec15682a3053e 0xfd428088388ceb 0x1343f246b58a1e 0x1362fb8c310a02) (w 0x27b42808bab1165 0x141c45047278a1e 0x24cc026c04d0a06 0x1cde39385150e26))) (q (q (w 0x1cfe3d086a914c9 0x21443e280df18ad 0x303c39f85030f4a 0x1cdc38989330ba2) (w 0x143c11180170d6a 0x2f9458f87908e6f 0x88c00b86b309a6 0x134c44f47458a1e)) (q (w 0x1db62e8875f8f82 0x1cdc28a89ed0a06 0x5c25d86b50cea 0x12ee156850f0446) (w 0x5e40be83a90f6d 0x5a418a81dd0f26 0x88c00b82a30976 0x122425944bb8a1e))))))) (q (q (q (q (q (q (w 0x122638989330ba2 0x131445985071369 0x19d624485190a2a 0x49c5d28a650ecd) (w 0x1e06037815a8eeb 0x11343ba8b950a9d 0xbc38d85a48a9f 0x37c3538b4700da)) (q (w 0x221c473890707da 0x13042628bff0f6a 0x1c1c28c8515074e 0x243c489868d12f6) (w 0x1434250854f0d3a 0x88c00b8675089a 0xdc2036c4a70a1e 0x132c2838489098a))) (q (q (w 0x5c03683f506b2 0x2132036c50f0446 0x144c49989450ba2 0xd6638982230d46) (w 0x120625984810fc9 0x1fe43c984770759 0x141c1d6c4810a9e 0x1c4c4998359077e)) (q (w 0x129c2878223002e 0x145426289b486b3 0xa145c144818a32 0x29444f0824f00ba) (w 0x11b45fb84899252 0x122445644c18902 0x1dec0848b4f08da 0x42625987e51166)))) (q (q (q (w 0x2b1413385331569 0x241412788290a9f 0x172c01f8901182a 0x2ffc3da806f09ea) (w 0x88c28a84c507f6 0x2d3c3b343fb894e 0x11dc24487af0f6a 0x141c08483fb08da)) (q (w 0x1b41ac84c1077e 0x4262878223002e 0x1744607806b0f41 0x1c4c49986a30d32) (w 0x228422b806a86b3 0x17443d0406b8f4a 0xfee499815b01be 0x5c35186990a26))) (q (q (w 0x3032289c50f0446 0x144c281850700d6 0x88c00b87131266 0x14043bd406b8a1e) (w 0x144e2fb83e30efa 0xd3c3048001083d 0x1b5c37685cf0222 0x37c19684550e3e)) (q (w 0xd2c1f684d10d4e 0x227444887a110ca 0x1bdc3a985d10ef2 0x5c35a816907f6) (w 0x17541d3850f0446 0x63428984cf04fa 0x14644da8c230626 0x88c00b86b506e2))))) (q (q (q (q (w 0x63435181690a1e 0x140445f41118626 0x17142368489115a 0x402196c5130a32) (w 0x11541a78001005a 0x1a7434680018b9e 0x37c34586c702b6 0x21945d383ed132a)) (q (w 0x17443bc88910f42 0x93c2678b8304ea 0x14541d3827d136a 0xfec37b89e10a32) (w 0x4062878223002e 0x4041a7c5d10845 0x11342878223002e 0x1f8c23b88408203))) (q (q (w 0xcb408087930ed6 0x88c00b86a30222 0x424035813b0a1e 0xc441898169031a) (w 0x9d400041018976 0x1a344bd8b830d8e 0x133c34e824f132a 0x22fc34583a707da)) (q (w 0x2e9c28c851502b6 0x115c23b80df09ea 0x21b445b877d1142 0x303446288b90f4a) (w 0x4041df85030a0e 0x4ec0c6810900d6 0x5a42878223002e 0x625d83110626)))) (q (q (q (w 0x1ae48084d30f9d 0x1f8c3f98be51465 0x27b423941018ff2 0xd041c8872e8213) (w 0x15cc5fb83d9064a 0x18a414b8ab50aae 0x29444948b83050a 0x1454236856b0a6a)) (q (w 0xf2088c8350446 0x2f2c3e0889f100a 0x1d0201ec7131266 0xf43fc87b70192) (w 0x16a45c884ad063e 0x1c24253883500ae 0x1c1c4b187131266 0xb0423e8910807b))) (q (q (w 0x143c11180170b8a 0x3221a0c835063f 0x1f743db87411722 0xf428383410ff2) (w 0x276c41a81110e12 0x25c126809d0146 0x5a400083050332 0x5c25d83130622)) (q (w 0x2ff2000c50f0446 0x9f42818bff09ea 0x44a01ec5190a2a 0xc4412a8bf70a0e) (w 0x5c000809d8552 0x1e0a000c50f0446 0xbc45c18b7707c6 0x144c226850d0262)))))) (q (q (q (q (q (w 0x122435a40a38a1e 0x93c051851908da 0xcb4226850c8147 0xf45f886b50262) (w 0x5c0cc80a304b6 0x237a051c50f0446 0x27b43af805507c2 0x63428785190a2a)) (q (w 0x44618882590626 0x1ad429a805504bd 0x28c0c6811108da 0x42878223002e) (w 0x132a02ac3110626 0x1304051c371098a 0x143c11180170902 0x224c51988de8223))) (q (q (w 0x63412c883504be 0x5c02a84a70222 0xc4c000850f0446 0x4b429e40558622) (w 0x66c088cb2105e2 0x11dc0c6803d049e 0x21bc3d288a104be 0xc44189850f1172)) (q (w 0x222408888288227 0x12241fa411191d2 0x444262851508da 0x446188850f049e) (w 0xc163da84771165 0x1c0449981570785 0x3641c283051506 0x841ad829b07b2)))) (q (q (q (w 0x27cc2bf81a503a2 0x24a431883370666 0x9ac1368119025e 0x2fc423686c507ea) (w 0x30ac12d803d133e 0xc4418981990222 0x15428185070226 0x143c11180170002)) (q (w 0x14540fe88a68223 0x4440c6883504be 0x15428185070226 0x143c11180170626) (w 0x2aec1f840558002 0x24843c18bd28223 0xb641498111049e 0x113400d850d0262))) (q (q (w 0xa8c287803d0a26 0x6e28c83db055a 0xac088c259044d 0xea430a831516ee) (w 0x5c0c68135098e 0xae04b850f0446 0x1db204bc24d0221 0x1ad428a801b0056)) (q (w 0x42878223002e 0x6e02a82ad0546 0x227a015c0a30901 0x145441a84c5081a) (w 0x15445818c008147 0x2f5c10c82211812 0x245455d85e71036 0x145c488809707b6))))) (q (q (q (q (w 0x52403388351466 0x6c253802b0146 0x42878223002e 0x6e02a82ad0546) (w 0x1a741278aa10bd1 0x4d4037815b007a 0x182c46188a101be 0x14641ed87a50336)) (q (w 0x5c1fa851513da 0x135a051c50f0446 0x37c5b182db09d6 0x13143da88b31052) (w 0x12841fa85150146 0xab400d85030a0e 0x5c02a829f0546 0x6e000850f0446))) (q (q (w 0xc4402ac25917ed 0xbc408c8c5e8147 0x44e2e88b768223 0x4445fb8149849e) (w 0x5c05186a30332 0x28e18883130446 0x37c0c6845702b5 0x22e43d288a104be)) (q (w 0xc4c1118017181a 0x3e2088c5070a06 0x98c09682990e96 0x37c3c041fd85e2) (w 0x2e0c29887970f06 0x1d9a178c24f096a 0xcb60ac8a6500de 0xd063bd8b3d0fc9)))) (q (q (q (w 0x4641a0832d06ad 0x96c4cf8bf104d6 0x5c0cc81fd05e2 0x229a0fec50f0446) (w 0x1fb43d487c91276 0x4440fe818d04be 0x28c1df85030a0e 0x88c00b83130622)) (q (w 0x202a051c9330a1e 0x1e5c5bb8501163e 0x188a088c19b0e82 0x46462e41fd86ca) (w 0xa8c499811303fa 0x400d87130146 0x4d4089425f8d46 0x6c38980a30546))) (q (q (w 0x17da12fc25f0002 0x55c03c87a101be 0x46426482f182b2 0x88c00b811103fa) (w 0x28c15189330a1e 0x446000801b0e26 0x7f62b485d10f81 0x2fdc0fd85ab0b31)) (q (w 0x47425783850c46 0x20d40fe80790f82 0x97c08881130992 0xa8c38389631266) (w 0x400d87130146 0x2c4c38a8a3e8223 0x1e5c5848af7096a 0x37c3d641fd853e)))))))) (q (q (q (q (q (q (q (w 0x4641b285cb1156 0x253212fc15902b6 0x28fc2d8811904e2 0x1d9c3bd878d14ca) (w 0x9c628783f50f1e 0x9b42e785cb022d 0x29a08bc2d906ca 0xfe458185e70442)) (q (w 0x45c60482c1173a 0x1bc1388135049a 0xfd40fe825f00ca 0xefc28185070942) (w 0xa7c15182ad0222 0x1c2c49989130146 0x88c00b801b0e26 0x5c04e80010a1e))) (q (q (w 0x1daa000c50f0446 0x1e4c3a0817d049a 0xc5415182a903ba 0x5c00081690626) (w 0xe72000c50f0446 0x2f42de84bd15aa 0x19bc19d843b001a 0x117c251850d01f2)) (q (w 0x191c2aa8adb0ae6 0xa6455a874b1252 0x6dc140828b162e 0x108c3af85148037) (w 0x1e4463287ae813b 0x22b43938a328147 0x28e18280a308ee 0x1404053c5d10139)))) (q (q (q (w 0x4462878223002e 0x444084c50f0211 0x4045f289228223 0x1e6a088c1110ff2) (w 0x1cfc58f87910236 0x24cc02684c905e2 0x88c00b81110e26 0x87c10d82ff0a1e)) (q (w 0x2bc339404d8002 0x315c369807500ee 0x9dc23f89450072 0x2014432884d0f82) (w 0xf9c44f88910f42 0x179c080847d1466 0x145428b83db06da 0x20d42878223002e))) (q (q (w 0xe144f78c2880eb 0x2e4416584af03e2 0x24cc33e89630b52 0x20d403a87130e0e) (w 0x86c10f804d094e 0x278400d8b8305fe 0xb7c2878223002e 0x1db428a401b8002)) (q (w 0x88c00b804d8d6a 0x15ac28a40758a1e 0x132203ac075106a 0x24cc25385a914f2) (w 0x36403a87130e6e 0x417d82810532 0x5c39b804c80eb 0x16ca026c50f0446))))) (q (q (q (q (w 0x129c2b5850d089a 0x13608982ff009a 0x4287801b00ea 0x140c0848c0c8037) (w 0x1554577872e80eb 0x1de111864715b6 0x1bec18e83670f79 0x145439b85c50bb2)) (q (w 0x1dc25083f50422 0x36407c800d040e 0x27b414c8ab50e96 0xbec140828b162e) (w 0x143c1118017036e 0x140c28383bf0002 0x11dc3f240778036 0xf6c2f3831f0f26))) (q (q (w 0x88c00b85150a2e 0xfdc2f340af8a1e 0x16c21a82608203 0x195424382b90eaa) (w 0x1fe43c987dd0f6e 0x258c4c68101063e 0x1c1c38486970cfa 0x1d418b80af0e26)) (q (w 0xbfc10d821f13da 0x5c31b89e11706 0x416f850f0446 0x1dc00d85030a0e) (w 0x27b439b851480b7 0x1d6287819b05fe 0x1b8406f84eb14f1 0xfd417f8bb50f2e)))) (q (q (q (w 0x40416040af8a1e 0xc2410d821f062e 0x12841fa8075015e 0x140c283807700b6) (w 0x143c11180170036 0x255c470401b8002 0x18ac54584d30906 0x1e5c58485490f92)) (q (w 0xbb41758b831052 0x88c00b801b05d2 0x6e00082df0a1e 0x216a026c50f0099) (w 0xb0433e82250126 0x145438984eb0b96 0x2bc41a85b30e66 0x141c25083f500ea))) (q (q (w 0x88c00b804d0a06 0x140c089404d8a1e 0x2c4c365827913da 0x20a43cb8b0915ee) (w 0xab402682ed05d6 0x5c00d829f0546 0x416f850f0446 0xbfc0b987968037)) (q (w 0x6c15a82fb08ce 0x42878223002e 0x13612a8bdc8037 0x16e129818d13f1) (w 0x146401e83db0099 0x12f41cc862280eb 0x7c408f88bc80ef 0x21bc163874903da)))))) (q (q (q (q (q (w 0x51c03b850d10a2 0x27e41cf85f904de 0x974528864716ce 0xa640ef81c503b2) (w 0x56c08c80d90536 0x143c111801705e2 0xaa40da81b305be 0x1de02d86a305da)) (q (w 0x1dc3f08bdf17ed 0x1d438989330cfa 0x415481b50362 0x294203bc01b00b6) (w 0x1dc049c46d1056 0x121203bc01b0446 0xaa4494864708be 0x26345e28c44815f))) (q (q (w 0x42638987091266 0x181c08480930901 0x1dc253850d015e 0x143c111805b0d46) (w 0x4176801b05be 0x17fc303865280ef 0x103c25e874d0b1a 0x1a744c6897b08a6)) (q (w 0x26d406c815b0d36 0xa6c22886a30a26 0x15c42bd8141031a 0x17a418b859d03be) (w 0x6cc16f82550bce 0xbb400d82a9036a 0x12fc28c83db0002 0x5c03b86b50a2a)))) (q (q (q (w 0xc5a049c50f0446 0xf2084c253031a 0x6c15481090126 0x88c00b80770d6a) (w 0x88c00b83590a1e 0x6c15481090a1e 0x174444640938992 0x1dc03680930223)) (q (w 0xaa4084800105da 0x249c01e40778036 0x22845ef847701be 0x303422b886f0f4a) (w 0x6c42878223002e 0xf62838503036a 0x1d418284c504ed 0xf41d6890f0e0e))) (q (q (w 0xefc2878223002e 0x114201ec5030a0e 0x22f40e38571122e 0x173c2e589db1176) (w 0x1e94450841b0686 0x5c1fa81b308ae 0x1284036850f0446 0x1dc2818507007a)) (q (w 0xb7c28782ed0212 0xf600d82a90002 0x7640f186e316cd 0x1aa036c2a90366) (w 0x14641f083db009a 0x1d7a035c09d0a2a 0x227a03ac7270e8a 0xb0203bc8b30d66))))) (q (q (q (q (w 0xbc408c84f717be 0x5c03587131266 0x1f6c15481b50446 0x6c40d9803d0612) (w 0x1404000850f0036 0x1e4565829a80d7 0x108c0ef85790146 0x5c280806b0d8a)) (q (w 0xc243ed82a90446 0x6c0d881b3007a 0x2f22035c0010a1e 0xa6c14c8b5d04da) (w 0x2f7c45f8b9f01b2 0x1ac44689ed10de 0xc243ed82a9036a 0x6c0d881b3007a))) (q (q (w 0x23ea035c0010a1e 0x26ac3ea889f0932 0x24e41a869b04ee 0x55c03c811d0f81) (w 0x28ec336809302b6 0xa5c06c82cf05a2 0x294402681df0536 0x145c23683db159a)) (q (w 0x1f6c15482df0a2a 0x40d881b30612 0x1434057803d106a 0x6c287806b094e) (w 0xc9c5348b66809b 0x6cc5ef85790652 0x24e15481b50362 0x227c04ec0790ad1)))) (q (q (q (w 0x263432a80a38faa 0x13438987091266 0x20d428680af0c0e 0x1f6c16f806b094e) (w 0x6c40d9803d0612 0x136000850f0036 0xaa4287882b0d89 0x24c02685070582)) (q (w 0xc243ed8223002e 0x6c0d881b3007a 0x29a026c0010a1e 0x88c00b8501007a) (w 0x174412b406b8a1e 0x195c2ce8a7303d2 0x95418b81990552 0x1c244c682a905be))) (q (q (w 0x24cc280807700ea 0x6c01e806b0e26 0x143c11180170002 0xf6c31d406b97ee) (w 0x1c1c28a85170996 0x1d634d890f131a 0x36410886fb01b5 0x29cc0ef829b0dc6)) (q (w 0xaa432a86570b3a 0x27b428a8709131a 0x1f6c08880a30a1e 0x1d40d881b30612) (w 0x1ac4f6801b04aa 0x416f804d007a 0x1de2878223002e 0x1ad4033809d0f75))))))) (q (q (q (q (q (q (w 0x5c12a807500ee 0xc243ed82df0446 0x400d81b10366 0x143c03589ed009a) (w 0xf84488406b807a 0x143c28a851700ce 0x1ae0358bf680eb 0x2fc07c80050109)) (q (w 0x77c0f4829b052e 0x95418b8199173a 0xfd416082a90362 0x1f6c026806b0a0e) (w 0x88c00b803d0612 0x6c40d980010a1e 0x5f43c940018036 0x5cc3b3403d82ea))) (q (q (w 0x42401ec03d0ed6 0x6c1548001056a 0x62878223002e 0xc4c56b82ff1705) (w 0x6e0bf82ad13c2 0x25c62a8c471705 0x2b5c18b82ed05fe 0x17540bf850b0626)) (q (w 0x142c2828110809b 0x1de2e8889e80d7 0x1c52042c1490629 0xbfc32a8c551882) (w 0x1c244c6808505be 0x1ac03b84c50a2a 0x5c1fa817f0a16 0x1ae284850f0446)))) (q (q (q (w 0x9b44058b191051 0xa8c03586ef157a 0x5c00d83f5009a 0x1424282850f0446) (w 0x6e000817f0a16 0x6c035c2a912b9 0x142c5fb800102fe 0x2b244e8401b8002)) (q (w 0x2e0c142826715b6 0x1abc0b0824f0532 0x142c28485050626 0x102203bc2ad13c2) (w 0x86c18b85e7030a 0x128c140833b0612 0x191c56d837f0d0e 0x195c303859d1252))) (q (q (w 0x21616f82ad0caa 0x23ec482836f0d0d 0x105c12e81ed070a 0xb2416584af0712) (w 0x1f5444f81210572 0xb7c04288631166 0x258c4c6811100ee 0x1c4c38387090cfa)) (q (w 0x142411180170a2a 0x143c00d89ed0a16 0xd3c0008505055a 0x142c2848223002e) (w 0x11c203bc0010a1e 0x2c845c1829905d2 0xab44f08077161a 0x2b2453f40778002))))) (q (q (q (q (w 0x316462340858446 0x93c14c826716e2 0xc4c1888161030a 0xcec41340978a16) (w 0x31342158259066e 0x1a1c29986030aaa 0xa0458b86010516 0x142c2848505036e)) (q (w 0x26a4311409d95ca 0x28e10f821713b2 0x27418481b90436 0xfd42858085012e) (w 0x1424111801700ee 0x4282850f0036 0xba42a1800e812f 0xafc24b899f1042))) (q (q (w 0x14242828ae504da 0x5c1fa8085012e 0x142c28780770446 0x25e00085050a12) (w 0x1f204ec84716e1 0x188c44a85ab021e 0x21407f85cf0ba2 0x143c111801707ea)) (q (w 0x141412785090a16 0x93c0dc80a30002 0x21404b82a3013a 0x143c111801707ea) (w 0x1414284850b00ee 0x42858bf70002 0x57c5f88b5c80ef 0x9b437c409782c2)))) (q (q (q (w 0x58404b829b0532 0x6cc049806d13f2 0x11ba049c2a9036a 0x9b45a084970266) (w 0x24c1fa808515ca 0x6c415484050612 0x5c00d80770366 0x1424282850f0446)) (q (w 0x113a00dc0010a16 0x170c113405580aa 0x2b5c0268b7700ef 0x1f02026c50b0a1e) (w 0x152042c7a102f2 0xc4c18b821b009a 0x5c00d81690a16 0x136000850f0446))) (q (q (w 0x142c1278c590c45 0x142c18a8bf70446 0x3154311405582d2 0x21204bc50b0446) (w 0x142c04b82ff0ba2 0x1542878223002e 0x6c000804d0546 0x113c09582da809b)) (q (w 0xa8c08980ff042a 0x1560b48313062a 0x11e43cb81790f91 0x15417682e905d6) (w 0x143c1118017009a 0x13600d80010a16 0x5a402682a904f5 0x6000850b0036)))))) (q (q (q (q (q (w 0x259a00dcb1708a1 0x2026c17f0256 0x18ac3ae40018052 0x1560db8c248053) (w 0x2312042c2eb1745 0x1d745b94097988a 0x35c3b8409d8546 0x29e1db84ee8147)) (q (w 0x2dca057c18d09b5 0x3dc0d340db8546 0xbec51a40ff81e6 0x43e2b68b668213) (w 0x238c48380390fa5 0x4464308883104a 0x301a089c1b309b9 0x45e15689e1161a))) (q (q (w 0x1d8a095c2630f71 0x2d9c2bf833706fe 0x4d61568ab504c6 0x50615481b316d1) (w 0x27c200ec3010039 0x28620a4c75d0012 0x3b44de417585fa 0x267422e85fe81db)) (q (w 0xc04516417d8c32 0x7a630c86f483bb 0xa5c55a81d90621 0xa6c0ec8b2083e3) (w 0xbbc4cb8a3d0532 0x526154814883fb 0x6c412a85710ff5 0x31600980c4840f)))) (q (q (q (w 0xc4a108c21d04b5 0x39c535422585fe 0x1f4c0b7811081cf 0x2ad4554845084af) (w 0x2a0453c87c484b7 0x71c0f1855c84bf 0x9e63e4871084e3 0xc4c528810b03f9)) (q (w 0x2dfa13dc2ab05de 0xc5215fc325072e 0x26e2160c24f0dce 0x8841de42c785fe) (w 0xb4609782f48443 0x132178c01115f5 0x2e1402a404d85fe 0xbd605f8ad880ab))) (q (q (w 0x172094c1b30251 0x6dc582405d8af2 0x5065c28140860b 0x1a9218ecabb13b1) (w 0xac40f2431f8a7e 0xcb643c862283cb 0x2d9a01cc16f0071 0x278437c4341855a)) (q (w 0xd5e4f08bc8869f 0x2f7a1acc1b90871 0x2aec28f435b970a 0x1660bb805886cb) (w 0xd820bbc01505e1 0x6cc0f240c7818e 0xbc61518b2c83cb 0x1bea1b0cabb1365))))) (q (q (q (q (w 0x5bc61a436782de 0xc1e183835886e3 0x28a21acc1b506b5 0x4841ea435b866e) (w 0xdd612983748723 0x7f21ccc2a31735 0x52617789970292 0x2a021cfc67d0591)) (q (w 0xb941c543a781be 0xea619385fe8717 0x3121d6c2a31335 0x6f40148009001e) (w 0x278431b82e900da 0xd02036c21b055a 0x191a062c1b303c6 0xab4140828b00ba))) (q (q (w 0xc6e18d886880bb 0x24f418a821506f5 0x5521bdc39905de 0x8a414b4155823a) (w 0x7341a243bd85ae 0x213c23a88528787 0x23b42e6889887ab 0x273420143e19212)) (q (w 0x2ee445543e7839a 0xfc62c0831c87db 0x223a1fcc98d0719 0x103646583fb8b9a) (w 0x150c584898f0161 0x2c611e82430786 0xc1248a471715 0xe9c3f7441f80d6)))) (q (q (q (w 0x22a442c87ab0f96 0x235423a88b28847 0x10e617f89848857 0x73418a844b0db5) (w 0x171c45e40b18162 0x8ec467443b9176 0x18d211dc185030e 0x115e13680d70256)) (q (w 0x10fe304852f087d 0x2e32233c3ef17fd 0x444469446f85fe 0xb2455c82b88223) (w 0x2f3a15cc6bd12c6 0x8f418844718366 0xaa4089447385fe 0xb9408d82c88227))) (q (q (w 0xaa4121840288f3 0x11fe15184e288fb 0xc5a240c4cd15d5 0x172444a44858556) (w 0x125e2e088588913 0x11d446744a190ba 0x2d1a25dc8ff115a 0xaa4372415582aa)) (q (w 0xf561ea88608983 0x1f2a263c243062d 0xdea264c7ef1502 0xc541898b570552) (w 0x2d62267c39905de 0x2c841de44d184d6 0x136e1358b3489af 0x112a26ec4a910b5))))))))) (q (q (q (q (q (q (q (q (w 0x9bc5ac44e38382 0x1c142e086d489d7 0x37406583e089ef 0x143e1018ba88197) (w 0xb72210c4210c05 0x332289c20104d6 0x171c38b407f80fe 0x91427140cd8daa)) (q (w 0x147e0e0823089c7 0x16ac2e94245848a 0x21642e6884c8a7f 0x122624488ea8aa3) (w 0x12242e385cd112d 0x1fbc2e387f08913 0x15ae40e84ee8aaf 0x1812210c61f0841))) (q (q (w 0x178a2bdc26f084e 0xe322c0c5450a8e 0x22343e0884d099a 0x11e4426438d972e) (w 0x210a2c6c7e30f82 0x2fac52645a594b6 0x16c650385e68b53 0x29b42d9c1270959)) (q (w 0xd6c05345d394f2 0x1e9c0b887e88bb3 0xb94020403d807a 0x2fac44b40418242) (w 0x17de2a18a8682e3 0x182e19a833709dd 0x223230ac25513f1 0x16c230fc8bd0b92)))) (q (q (q (w 0xeec2b54629839a 0x1c3a2b5c3df0a66 0x1dda31ac3e312c2 0x2804053463b876e) (w 0x420f40a795ce 0x92430980028ca7 0xedc1dd8a368c27 0x207453789a68cab)) (q (w 0x18ec20f84ef028e 0x400182490a7e 0x1764314467389e6 0x180c1d58b09015e) (w 0x13bc21e8449103a 0xc10382490c76 0x188e27986230912 0x13bc22489290ce5))) (q (q (w 0x103400182490c76 0xb0c311856b01a6 0x2fac531462389f6 0x1a1e36c82308ceb) (w 0xf82345c6230ce9 0x188c34584fb0ad6 0x1a2e29a8a408c47 0x1a3615e8a4313f1)) (q (w 0x1a6644f85c31201 0xb7c357861302e1 0x1c4c384867d12ee 0x1e843f181730a2a) (w 0x131a0b8c46d097e 0x135421c8b090576 0x1d3c00b81738312 0x182c22c84f3094a))))) (q (q (q (q (w 0xaee31184430a3a 0x178c06b86410bfd 0x2232263c9d515ce 0x22fa0b8c88f02e2) (w 0x16a40b846138b7e 0x110c27783bb098e 0x124c22c89d50e5a 0x188c28e85090576)) (q (w 0x22d45e587e882e3 0xd8412486c28c83 0xa6c609829886c3 0x16541b086a5855a) (w 0xeec15d81710ad6 0x182c277872d06ba 0x116428e845f13aa 0x1a620b8c6230886))) (q (q (w 0xd761dd8459098e 0xd742b585cd11e5 0x1cb427d84ef0576 0x110c0b888e9113e) (w 0x172446641718c46 0x118c2ad42bb911e 0xd762a1854513aa 0x13c21b0c5a71235)) (q (w 0xf7c29983bb072a 0x118e19a891c87bf 0x2c221cfc39f0e25 0x44f444c78c42) (w 0x5a4322803c8c47 0x131a03ac0750d33 0x2543318255049e 0x16c21b0c5a706c2)))) (q (q (q (w 0x30cc3ae8a2f144e 0x108406b847d039a 0x252c31d84f1103a 0x13ec2318bfb0492) (w 0x16c63118002898f 0x13ec0b882c3098e 0x1fdc28d87e8898f 0x19ec4ad825f00ae)) (q (w 0x2e4416440578586 0xb0c00088b48587 0x36400180570d82 0x77c0b4829b1412) (w 0x20fc03587eb0552 0x96416f8c3304ba 0xf6c1ad8a270842 0x169c51b84f1012a))) (q (q (w 0x12fc26383df0caa 0x118c0b88bfb0a12 0xf7c1f0405789f6 0x13ec0b880570cea) (w 0x2aec18386e480af 0xc0c51082491296 0xd6c196800286b7 0x15e0b880570606)) (q (w 0x13b42fb836115a5 0x15c33a432d8606 0x14cc23e83c286b7 0x15c1ad81ab07c2) (w 0xd6e0b8836b00af 0xa1b0c48b12e5 0x2ae4256436b8002 0x1c4c33e8b910586)))))) (q (q (q (q (q (w 0xae2210c70712c6 0x15d403d42b98242 0x254c2ff875d01ae 0x2e1461d830108b2) (w 0x110c30b84f1067a 0x15c24681710c32 0xc0c4cb407b86b6 0x5c403d845995a6)) (q (w 0x1ee1ad8057091e 0x1cc04d802d00b1 0x61411d877f07ca 0x21c4463831702d2) (w 0xb6467888f1022 0x26ac1618ab90b65 0x5ac320869b0d7e 0x223c001802d0fd2))) (q (q (w 0xae434886850242 0x12740f48a090f8e 0x1e9c5c681d5057a 0xb630c81dd170a) (w 0x142415a84210a29 0x123423682fd005a 0xb616f84930c32 0xb444685cd1175)) (q (w 0x110c25f83df0c2e 0x15c0b88619091a 0x123c22c807b06b6 0xb60b8835b00ae) (w 0xcc419984fb09e1 0xccc27d84ee80af 0x9245e640598662 0xb3400181ed00ea)))) (q (q (q (w 0x19f43838001150a 0x21ec1c4870112c6 0x186427488730b2a 0x15c02c86590cba) (w 0x5dc12e87e1024e 0x21bc43386050bfe 0xca41938875064a 0xb625f844d005a)) (q (w 0x15e3e0816b0f41 0x1663e089710fc5 0x2b9a039c4fb09e5 0x110c25284ef067a) (w 0x7d43ae40758c16 0x51c2f982db04d2 0x172442d407b8286 0x15c403d809b909a))) (q (q (w 0x1ee2ec85810b76 0xf72053c535014d 0x251c3ec4171839e 0x74407b8a4a82ef) (w 0x14409681a2839f 0x1d2096c93d079a 0x110c24984ef076e 0x1ec21c4075814e)) (q (w 0xeac1038b71015e 0x110c30180d71402 0x13bc21e8449103a 0x92427d8abb0c76) (w 0x4429407b805a 0x26a053c00309f6 0x9a45b8409b805a 0x50c1e641a38412))))) (q (q (q (q (w 0x81c1ae81a3058e 0x1ec04d845705da 0x13ec03a409b80e6 0xbb4510811680eb) (w 0x1ec04d8075014e 0xa5a03ac073005a 0x1ee1368b65038e 0x3a04dc1cf0259)) (q (w 0x1d433a40a785a2 0x15ac339885280eb 0x314c03a802d09f6 0x26920d1c02d109a) (w 0xdda0eac3bb0762 0x13bc0f4c43d0892 0x68c03a84fb03aa 0xcf419f84ee840f))) (q (q (w 0x21406d853c8413 0xde41bb842705da 0x13ec2b5826d03d2 0x1d403981a3040e) (w 0x1d24224868a81b7 0x68e104860b09de 0x51e4d381470ca5 0x1664352820301fd)) (q (w 0x68c1dd83b10b2a 0x40018473028e 0x14f20a3c2ad10a6 0x13ac0a3826d05da) (w 0x36c27d856b055a 0x1ce03a8073005a 0x1d617787bf170d 0x165206dc4270bf6)))) (q (q (q (w 0xe5427883b10776 0x68e0f0849c828f 0x1461e680511279 0x10da103c2f71745) (w 0x312407f8a4b038a 0x7542cc8be9040a 0xf7c27883bb0762 0x7a42268bfb028e)) (q (w 0x142427d8073040e 0x7562e4884c828f 0x216c27d83df0aa1 0x826016807303aa) (w 0x216c104832d18a5 0x1cc016884d03aa 0x1564252846a83ab 0x15ec57982ab01ae))) (q (q (w 0x1d406d84d101e6 0x7a4136861708c6 0x1ac1bd407585de 0x142403a85f3099e) (w 0x754136807309f6 0xe6407b814880eb 0x51c2f9809b025a 0x2e1c03a80850402)) (q (w 0x1cc0ea826d05de 0xbdc03d8b0880eb 0x73c0d3805105e6 0x18641bb84271032) (w 0x267422e829880a3 0x14406b820716ca 0x186440c826d06ee 0x3fc25480d680a3))))))) (q (q (q (q (q (q (w 0x2b3c23e824302fa 0xbf418080030dc2 0x214c1dd89550002 0x2e1449483610e92) (w 0x18640288857055a 0x146016807300ea 0xca41938a691095 0x2272016c02d00a2)) (q (w 0x172447c40519262 0x1204506875480e7 0xf241e08aae80eb 0x5641e2851680f7) (w 0x1c044b189330e0e 0x1fda03dc07b095e 0x205414c40858222 0xa6a04dcbd31642))) (q (q (w 0x26e04d81c11046 0x1aaa06dc01f1405 0xca41d440ff96a2 0x10626680408223) (w 0x4b62d58bc70bcd 0xb1a0a3c61b1251 0x15141a041498322 0x2ad4140825a82b3)) (q (w 0xe2c4264117822e 0x227c3e087e30f42 0x69e292864882fb 0x227c446841700b1) (w 0x29e45c940599116 0xba417a41cf82ae 0x295c5a180f90026 0x5044f08b210532)))) (q (q (q (w 0x56a0eac2ad161a 0x14c2cd41e980e2 0x109432440538402 0x7dc29c4207854e) (w 0x8fc0b882311002 0x8ee58781988413 0x8f411fc1f70461 0x4c6098824a84b7)) (q (w 0xf642b085930a71 0x1400680f884d3 0xb0e2da8566854f 0x1bc2163c3d10cad) (w 0x43406a42d1801a 0x53c0a684470506 0x3416d82d9008e 0xe0401a4047825e))) (q (q (w 0x8ac1148268806b 0x4361358b3881ab 0x1b420a6c0db01f1 0x682134c0ff0522) (w 0xa6c14c81cb04d6 0x18244c18a3e85b3 0xac414c42f3968e 0xcb63048a3e864f)) (q (w 0x13fc4df842f00a5 0x1a0a029c4fd09f2 0x2bda19fc40f082e 0xb0c2f185e703c6) (w 0x3c004860c8587 0xd7612e82cc86b7 0x21ea191c56d0645 0x73c42843619282))))) (q (q (q (q (w 0x171c46641cf84be 0x16541d7809486ef 0xac40e08a0886f3 0x157c0b8835e86f7) (w 0x7845fb83e11062 0xecc19b81e703b6 0xd1a0b8c4fd09f6 0x5c427e83b30a4e)) (q (w 0x2a641b9855a82e3 0xd7c011893483b7 0x20c44dd855906e6 0x219c0e481db17ee) (w 0x13f41f0867509f6 0x1c01386ea83c3 0x15641b9835f03cf 0x76c29981e11376))) (q (q (w 0x19d427d88670392 0x13f45fb883107c2 0x264c0b987a083b7 0x25ac39e87c11266) (w 0x105c44f80510bde 0x213444d8099024e 0xde44d283190a5a 0x1de420583b9075e)) (q (w 0x5c40e183fd0542 0x19d41f0883103b6 0x2234449886717ee 0x13fc3f1888b09f2) (w 0x2ca204cc4fd09f6 0x65c18b417183ee 0x11ec06f845282e7 0x18040e1800e83b7)))) (q (q (q (w 0x14c0278a111436 0x13f4299836f0956 0x1de2029c20109f2 0x194118834b048e) (w 0x70e20b89c3039a 0x1cd402c83f30be9 0x4740ae869b1356 0x105c3f18ae90f82)) (q (w 0x804032888d1116 0x36411e84c283c3 0x19dc118852d03c2 0x80444989c3039a) (w 0x14c44d81c30f42 0x13e444688930402 0x227427f87e31116 0x20c41f0867509f6))) (q (q (w 0x14aa029c4fd17ee 0x55c02f85b302d2 0x49c33d89750dfe 0x190c2ae41c3882e) (w 0x2dda0f0c3450cee 0x24dc58b858f1046 0x12fc1c286650cc2 0xa8609385b30962)) (q (w 0x270c15782a502e1 0x5740ed80650f42 0x1c0437e893312f6 0x14412e8b5b0542) (w 0x1cec2f785f50c0e 0x49c44e88930386 0x14b40e684ff0fc6 0x222c299889b082e)))))) (q (q (q (q (q (w 0x13e427e888d09f6 0x824048882c82bb 0x1c00682af0eba 0xa7437587a104fe) (w 0x57406c80df0bfa 0x21340e681e10a66 0x19d41f0883100a6 0x222c449809917ee)) (q (w 0x13fc27e87e309f6 0xe3c35881f2800f 0x12c410780430746 0x1bfc16682c90b66) (w 0x17d439e873b0cfa 0x36c0484043824e 0x7dc10482a7046e 0xa745ad8b650566))) (q (q (w 0x1614021825d0a72 0x105c3f1852d0a72 0x10e111888b1136 0x10c2b081e71001) (w 0x13e4003888d09fe 0x73427e84fb109a 0x2a5c292864a8087 0x13f4484889880a7)) (q (w 0x191c24d857e8133 0x10c04c415d8c92 0xc52021c4fd0356 0x186418081dd01da) (w 0x5c611e81aa81db 0x8d20e1c2ad000d 0x94c0b941dd95e2 0x6ac121837a82e7)))) (q (q (q (w 0x13f4003886716ee 0x1cfc4af838c83c3 0xbec299889f00ae 0x125418983ff05fa) (w 0x187408281a702ba 0x13ec44584f90366 0x1c27f84fd0fc6 0x3b20aec1c30086)) (q (w 0x892076c619034e 0xb144f341e78322 0x49c35f858d04ba 0x1f0426687e3109a) (w 0x15c34d873e83e7 0x227c0f3817d03e6 0x3ec0ae81e101da 0x1f8c27d888b111a))) (q (q (w 0x13e427e800709fe 0x2dda02bc1c30086 0x187418b868d0436 0x2ec424f81950d42) (w 0x15c3d040ed89fa 0x10c00384fd01da 0x5c45bb40438386 0xc4c18a82bd056e)) (q (w 0x24ec3e0819105da 0x13ec44584f9111a 0x1c27f84fd0fc6 0x37c3d040578086) (w 0x3b6236849f00be 0xa9c07c80bd02ed 0x17e45a08b5b0532 0x2cc07640fb8cd2))))) (q (q (q (q (w 0x3ec44d40b3882e 0x1d44303852d0166 0x192c323849f0936 0x223443380990386) (w 0x1f8c27d888b09f2 0x10c00384ff09fa 0x19d429989088133 0x24b2059c4fd1132)) (q (w 0x3ee27d84f9092a 0x186c53480c713f9 0x1c05980fb0c92 0x19d2059c0990086) (w 0x28436440c789fa 0x2dda050c6490a3a 0x20bc05086271696 0x3ee27e889310ce))) (q (q (w 0x9619d80250c61 0x31c07d8867012a 0x13f402184f90166 0x9204ac0070132) (w 0x2cc06380fb10ce 0x1c04c84fd0086 0xe6c5078c0a804b 0x254012818f0b7a)) (q (w 0x26427c80c701f6 0x9627e80070086 0x1b2408f82010355 0x224c43380250c92) (w 0x31c27e8043000e 0x1bdc4998056804b 0x19245d880ed0f42 0x223400384ff0fc6)))) (q (q (q (w 0x222c059889b09f2 0x2f1a02bc4fd09f6 0x18c45bb80a704a2 0x1641008a390462) (w 0x1cec5fb86ff1062 0x13fc02b86070bde 0x226c20b80431126 0x13f444684fb1116)) (q (w 0x15d429680c709f2 0x2cc29b8555000e 0x2dda02bc0250132 0x2844b986271562) (w 0x14dc2b9857500ae 0x219c05980c7004a 0x10c00384fd1126 0x1e00382ad0132))) (q (q (w 0x180a012c2eb05ad 0x2cba021c28b0502 0x135c18840578552 0x24204acb2500ae) (w 0x2664ee81c10896 0x2860dd82e90129 0x7a2053c19108fd 0x6543b4879101be)) (q (w 0x14f2059c169032e 0xa076c2e9175a 0xefc2e889d116b6 0x47e151826701f7) (w 0xe64290817501f5 0x69c458415d8546 0xa14427831300ea 0xa8c12e82630502)))))))) (q (q (q (q (q (q (w 0x22cc07d80a70f86 0xa8c08f88af02ba 0xefc25381510a1a 0x3ee262851480eb) (w 0x1c6208fc28702cd 0x5760fa82eb047a 0x5a0b3c0170945 0xfbc28b4171832a)) (q (w 0x13842b7883c82ef 0x262c02f41ab92e6 0x17d20e1c4770a32 0x1b5c0ce87230a9a) (w 0x494091866b0d72 0x114c07180e5024e 0xc60188369082e 0xbac0e082e9044d))) (q (q (w 0xb541488b2481c7 0xa62072c0e303ea 0x39459082270546 0x2db2072c1c111be) (w 0x8f44b6412381c6 0x237c04a412583ea 0x48c382804b024a 0x48e07181cb01ca)) (q (w 0x89c4d082a305b1 0x237c43f81231642 0x38e07280e30382 0x1302072cb2b16a5) (w 0x9ac36c8a0902ba 0x21fc46f80e304c6 0x89a071c0e3053a 0x92091c2a30552)))) (q (q (q (w 0x38c149812303ea 0x89a091c297004b 0x48c0e082e9133e 0xa543434123804a) (w 0x237c43f812304c6 0x8ba091c0e3021a 0x237c43f804b0db2 0x8ba092c2db05ae)) (q (w 0x4942f5801f0d9e 0x48c16b8263052a 0x38c46f887f021a 0xba44ee835a821b) (w 0x4340fa88df10fe 0x8b41158a088247 0x434012887f0246 0x9411685a08247))) (q (q (w 0x38e071887f03fe 0x237c11a84db052d 0x434071802510fe 0x72c072870481c7) (w 0x940ff812301c6 0x3dc3824025821a 0x16d418e40e381e6 0x13640cc40e58362)) (q (w 0x43632f865909be 0xab454b806d062d 0x48e4b4847880db 0x282092cb0b14b1) (w 0xbac35d40a18546 0x576592823d03ea 0x6761cb82030b35 0x7862a981e3129d))))) (q (q (q (q (w 0x222420185c111e5 0x140c2e6889e83cf 0xf6c1b881f5918a 0x80e1f585e700ca) (w 0x235410181e71201 0x23cc0c181950ff2 0xbfc20183170faa 0x87c10b88890556)) (q (w 0x32c2f541e78436 0xc442c582cf0666 0x78c2be8537147a 0x7c1368141159a) (w 0x80e528829313c2 0x2cdc047804b05b5 0x107459282eb042a 0x98c101808f8eba))) (q (q (w 0x80e14989e1003e 0x278400f8263011d 0x11842af408f8526 0x6c4094857504f6) (w 0x4a40a0890c8253 0xa5400f8203011e 0x23c1b1826d04d6 0xdfc374401f852a)) (q (w 0x9b45b3857f066e 0x9043ae408f84c6 0x4a613182450462 0x3342e385a706c1) (w 0x7a066c6d51382 0x193407c420382ca 0x1744403420f89f6 0x83c00b80f90a0e)))) (q (q (q (w 0x98c0ee826b139e 0x80c135871d052a 0x427f8872841f 0x83c4be826b034a) (w 0x128c5218c1e842b 0x85427f8237046a 0x80c107850901d2 0x69438e832f0666)) (q (w 0xa54149826304d6 0xa5413181dc834b 0xa4c4f081a50042 0x52e037814a8407) (w 0x28f2107cb851219 0xd540cc4215966e 0x2fc451e85a30422 0x854112c2f7170a))) (q (q (w 0x83c5b342158012 0xa54136837f0abe 0x6941498203004e 0x15f410a420f84c6) (w 0x83c324864b158e 0xa4c10189e101ea 0x98c0d280eb066e 0x14dc41780c6841f)) (q (w 0x15f42bb85730012 0x1b24324864b158e 0x9b419a8337041e 0x27840d2800b04c6) (w 0x2c54063420f8526 0x78c02940c79562 0x31c3ae82ef147a 0x2784005826312e6)))))) (q (w 0x14dc0c740538526 0xcec3ae839b0aea 0x69c09c8ac717e2 0x9ac0ea806d0322) (w 0x278407b80eb01ea 0x14c5b384fd09f2 0xa4c13681a5041e 0x5384c6)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,794671),(1,1425454),(3,16107970638),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,15033811097),(12,626472924513693461712236642456),(13,1089975026156241062),(14,139104395657389),(15,9187320820254570111119),(16,12349202567),(18,131953946124400),(20,6789212565475876470904),(21,7140032177226189380179673486155808),(22,1094496220117393614),(23,693282995252667918627511648273),(24,33801038947253415467010962254603651053070863032347),(25,1049431081818857606),(26,977373488317800582),(28,2535548817783202240660741470543901),(29,626472622208523650349258932396),(30,1008893188151312417),(31,284753715345052483775252078606),(32,4612095886679368613917),(33,133604757184693),(35,8117544776917985763467),(38,102815948333213),(40,9298276038911934242894),(41,75264303254138042124001418),(42,139104463233197),(43,12617900201),(44,7018337710537631101633530939990094),(45,136900540342417),(46,1121528811051458737),(47,12618090910408166268950),(51,9150512885652569923662),(52,37783211944482009621430304),(53,16174620832),(54,138555176738976),(57,136355146301519),(58,7896021665113793224735),(59,1080962878159519823),(61,29319845736435318991872026),(62,1094503917571096749),(63,1085463728873414795),(64,16711467158),(66,5111781306086415294320222111416352),(70,932341341542989959),(71,623997044287575755326850752680),(73,1135044007845765279),(74,1026924081684349103),(75,708177872841491411418101317646),(76,62266173752290202386301062),(77,8412557566960685367446),(78,9298253513215807160488),(80,12550840495),(81,76171477315285565692125362),(82,36574286156395326617550880),(83,15100977309),(84,1139544311153000629),(85,309514329630138465305336471574),(87,11611119761),(88,74962256307231708297945248),(89,708169710489145041243779358748),(92,116560246309013),(93,15101034649),(97,136901748457645),(98,1135044011536818345),(100,69289822828910869351608530264234631194),(101,1080990369574109323),(102,9335088436423511064710),(105,15436726319),(106,599232802154984686535585423531),(107,15705358563),(109,96218677174407),(110,16108044518),(113,1080982118203474032),(114,9335169526511208628397),(115,101167217713299),(118,873801144396587186),(120,101167217762451),(125,12987070831177367224352),(127,842269349196906635),(128,596758433196655324194147631256),(130,136905506881717),(132,12148146333),(134,626469296887661843296864632976),(135,76171514204273961841655988),(136,16376553667),(137,133056410632361),(139,616567288468572637323330961576),(143,136904768463029),(145,10588994080701652656157),(146,8412557567510642524328),(148,72846193189350567685996710),(149,128655411290286),(150,1085496716772851885),(152,8412701688745696755869),(154,623997044361407791257663946920),(159,4807475826508591366795195292188810),(160,136905439977641),(163,136905506881749),(164,132506252058781),(165,1080943078560489487),(166,64683988475507267463209106),(169,73450656238788712510881960),(170,20106906138682654987015912187284865038),(172,1135044011537244340),(174,12550791341),(179,8265118743802991411374),(184,11678261401),(185,123707407540369),(186,139102986346675),(187,12987016787981905428497),(190,5111677307637287009360625198022698),(192,37783211944479808718872593),(197,1099011915513651378),(205,981883686357368922),(206,1058470171138973835),(207,29922832695026112912244742),(208,873790146729820294),(209,76473745663680668939722921),(210,9187320820254100242566),(211,1121530462734844065),(212,14905419600110310195234),(213,626470506182456906985476997296),(214,873793445264703622),(215,873797843311214726),(222,107214464712872),(223,131956428505135),(225,284755528844462396549617623062),(228,1117024664621293736),(231,86446239720617418101612566),(233,1035923583082487942),(234,75264561580627512039555224),(237,12618117929806504124441),(238,1026919682832384142),(240,1139543212648169641),(242,1139547610426065065),(243,9298010289698065555580),(244,10551893412126692392977),(247,1103505066156212320),(248,1035931280737714350),(249,69290938415909944297086473273910870059),(250,138546787442778),(254,1139513522411372694),(257,9187320820255710961802),(259,136903694655654),(260,599232802376341099175820443793),(261,1053944578930204810),(263,9187383875048809095306),(264,8855504605810728960144),(265,13651113095329869389874),(272,138554573168781),(274,344407132089081326941154089328395292967056),(275,1080962878159519856),(285,554662124151858197853025566864),(287,1058442681200779430),(290,132502896591017),(293,8412557564211637756058),(299,623996740063539188497021026335),(301,129204361732262),(303,86446239585456102966550550),(304,4427745561524495081490),(308,842274846889320587),(312,127008761061545),(313,1089973376486105234),(315,710652844971044110869247524896),(316,810742502202245148),(317,9335174025160147959961),(318,1080977169931051089),(324,139104060121269),(339,963857191877664907),(346,711654513232846881),(348,1022612225890252600466699935773),(349,128657894522976),(351,8670902071379134398598),(352,132506721820832),(353,626472622171612133509746294904),(355,517249969361711972003271486653584172810274),(360,873795096478441611),(361,1425487),(368,9150422813660022513722),(369,139100570247325),(376,102816485335207),(377,309521584070549423609117614102),(378,103366643605651),(380,101716503920686),(386,1139547057717354650),(387,9335137975471669878941),(397,188030850195478),(398,9150670557827942449320),(399,277331515939561726010775109666),(400,9335169527061300076717),(401,136905372786883),(403,136901144420502),(405,116009685147786),(406,113643639274792352479641625),(415,73752739939530917873901651),(416,1135044011537268916),(418,9150666051479267508390),(420,2089306092920087586909012038434833),(421,36573216146123571549315086),(422,1062978718233125003),(423,623997044361407791257462669479),(424,1008923974476701785),(425,7674777890850203615367),(427,623997044361407791257462661287),(428,9187564022882530328745),(429,68915929865478614002499726),(430,1414228693244788762),(434,623997044324478254521815269548),(435,3579078226246335963158),(437,1425505),(442,11342708881),(443,128657893679200),(446,11745435808),(449,5111783787408689510463731888718003),(451,1099011915513651410),(452,12765628834750780792858),(456,29319808829438023770046493),(457,126458870366255),(460,16980025504),(462,1053955576194228362),(463,1589803657770450970),(467,86441406101644783734988825),(469,132503299317935),(470,12550840480),(474,123159731503182),(478,6936818046012126273711),(481,9150666051479267565736),(488,2535600816102142132265419658395682),(490,9150593984536695742522),(496,16108011726),(499,127005942481071),(501,1085463729074946190),(502,128658297241686),(504,623996742093032377854448730280),(506,1117015867252736089),(507,72845492303137862524829848),(508,15385147566806989758493),(509,123159127580768),(512,8633913992245169733770),(513,1040438178899951791),(514,12617851039),(518,126458871267424),(521,29319845686869884500394006),(525,26599578080260235488075790),(526,102816686669997),(527,132502695182382),(529,5801338663746843266007961497813024),(533,9298167937122211668057),(534,599229478014840648822615654546),(537,810742502202146832),(540,96218878574749),(541,128658297274458),(543,309521584070625995801053593650),(544,139100570378413),(549,96768768655499),(551,702645114417979425),(552,1089973376754548902),(557,8966153550553823977646),(563,76170370064718250629636177),(567,8264992624318774222944),(568,1089973376754507945),(569,101166815223965),(572,11585118260681968443421),(575,12148015261),(578,11812470937),(579,940939013525403965817992208413),(580,15705358542),(584,981904030141407383),(587,126456320368698),(588,104576031436796394391986205),(592,131956831895610),(601,102260353384506),(602,810742502201671758),(603,1058449279075721355),(604,101166882349191),(605,9150666047630171045977),(612,708171221535739103332985470998),(613,9298275989428407902297),(615,9335169525961721340064),(618,12147990681),(622,71333486338788292274503738),(625,132502896582795),(626,99517748945046),(627,1139543212648267957),(634,12987016787981636993041),(635,1080990364205138054),(647,1058470171944280203),(648,132503768924305),(649,1058448728514576531),(655,96768768688297),(664,1085466478122352670),(666,16711983320),(667,16242229475),(668,16242262243),(669,132503702012077),(671,9150670557278186627245),(672,873799494726262922),(677,101166882218129),(679,75264598447077568617496744),(680,126457663143994),(681,1139543212648169648),(683,128658296782878),(690,299615645461932312132019552281),(692,10551947455322220896270),(704,16175112400),(705,1117024664621220008),(707,133606770196510),(708,711654512695975969),(722,9298248979925070422062),(724,131957100494927),(728,15705309358),(731,626468692683038006252437831874),(732,1080994218401956012),(734,1135039063399170220),(745,27808651527885493341773846),(747,37783396492999085485949016),(749,8265082710607321956496),(757,873796744135131270),(766,127005942472854),(768,133605830926517),(773,1135030266232520905),(777,131956025942106),(778,136905372278944),(783,128657491869786),(785,15705309231),(788,72846414748453779461767343),(789,15369437304),(790,1117027414004367540),(791,9150688575525389566132),(793,1135043461982617785),(794,29319845682366284873023505),(797,132505983885488),(802,103365838373009),(806,16711950489),(822,76171182131347188388020378),(823,75264635291046463315312792),(824,9335169527061367193779),(826,16108044494),(828,3481969),(829,3514655),(830,3547451),(831,309521584070553929409848901682),(832,7158165459148681134218),(836,3318037),(838,136903694557344),(839,3547417),(841,136904835448911),(842,626470506366924344422225641648),(843,3547421),(844,8264988117969696653345),(847,9187573042176412975271),(849,927828394320977935),(852,7600896314770914394139),(854,12987070831177165439005),(855,16711647408),(858,1116976276981891161),(859,1085496717980688557),(863,3416379),(865,15436726446),(869,1089970077414260850),(870,73450582451812417941160089),(876,68915929865480813361356946),(878,8892357587952331268290),(879,123159127523375),(880,837768498281513018),(882,8412526042313250930856),(889,284755528881373903497283764246),(890,9187577558973266985127),(897,138555110088899),(906,76171477310752275358351477),(912,262473514573395310948597170186),(914,14020088512500852293692),(915,1134992874514653270),(916,3579064710499651502097),(917,136905506832565),(919,16108044462),(920,1121522216330772632),(924,139104932790453),(927,47524079486250547640523421628393324575),(928,810742502202261534),(929,130307631472813),(932,9187505488733838868674),(933,12349489287),(938,11585118278274758623261),(939,9335169527061367193780),(941,36574286124867380446691360),(942,1026919683100868776),(943,9298086840441269624910),(946,12765561280205473407007),(951,86441553801713006451875865),(971,810742502202212376),(972,6420169582762187407393),(1022,9187505488733100589209),(1024,8523413693231168536710),(1029,963869287847886934),(1033,1008886590141939808),(1040,8966135553199758000274),(1044,1135006073687965820),(1059,15369683150),(1083,123159999938607),(1157,76472232863998246252265550),(1158,16108011694),(1159,3383583),(1161,3449209),(1163,1094503917638443206),(1164,123151745499183),(1165,132506990485680),(1167,4612172457219889520669),(1170,2892063),(1171,1589788262728384526),(1172,16712106200),(1173,8855473062466563088465),(1175,1135026963334570077),(1176,9298248997517256466510),(1177,3547423),(1180,101166815060103),(1181,10551947485558790660121),(1182,133603280773290),(1184,15839617219),(1185,131955287785562),(1186,10551947470165694996494),(1189,16980025520),(1192,127558852821167),(1195,309521584070576447957808676896),(1196,963850593868234838),(1197,3514721),(1200,1292586425543950368),(1201,3383643),(1202,29319845736440270149648410),(1207,9297996783847455588508),(1208,12765709898993713274909),(1212,16980418780),(1213,3449175),(1215,26599578080260235488083990),(1216,3383639),(1219,139099966382240),(1222,3416445),(1223,1040456870933176495),(1224,131956428505167),(1227,16980418748),(1228,131955221053470),(1231,102816686686381),(1233,103366643826827),(1235,132503769120943),(1237,3416411),(1238,299616249518986732073845473305),(1240,1135004421198839854),(1243,131957100101662),(1245,127558852591791),(1249,127005338452110),(1250,126457662914590),(1251,128653464297502),(1252,128656686170142),(1254,15503745190),(1255,783706608773414958),(1256,126458200178774),(1257,8265123215508995563547),(1259,1085481871218122919),(1262,11745435790),(1263,12550840490),(1264,16711983288),(1266,132505715417264),(1267,1032515441575152628765896966170),(1268,128657893621807),(1269,128657894260832),(1270,1135030266030686301),(1271,129206173802669),(1273,1080987070167130256),(1274,3383667),(1275,9187577558970179903655),(1276,136901010202784),(1277,12765583798204147130397),(1279,3088755),(1282,13651153631026661179442),(1284,873799494592225446),(1287,129207784136843),(1291,1139544862318485724),(1293,103915594293390),(1294,932341341543014539),(1295,139104597278907),(1296,16174776489),(1297,7896044218846057586715),(1298,139100771664026),(1303,130303873360038),(1304,1693481561116835896),(1306,12617949360),(1310,139100771778736),(1311,13872496542762007986201),(1314,1058442130840731787),(1315,12148146336),(1319,102815948423322),(1320,16712007896),(1321,1121528813870096557),(1322,8043744272225300602907),(1323,16711565478),(1328,1292586425544015904),(1330,10551929440923711389721),(1336,1693488165703065688),(1338,103916198338710),(1339,29319698112917294823981078),(1340,10551947470165694996502),(1342,27808651491856696322809878),(1344,10551803340134145040406),(1348,136905372663977),(1349,134156727894203),(1353,129205301256267),(1355,16711647392),(1357,136905372426419),(1358,810743601982406702),(1359,1139544862318485692),(1361,132506655146153),(1362,132506722107561),(1363,134156727500883),(1369,136904768684201),(1370,1035929081311772840),(1373,16175112368),(1374,132503701921952),(1375,11946762406),(1376,9150670531985795309741),(1377,74962293209725405033259175),(1382,136904701575337),(1383,9187577558970179903638),(1384,8412544054512267288723),(1385,9335079443521531822237),(1386,8707921672960638042284),(1387,101167217762461),(1389,1121530463808970936),(1390,101167217819795),(1393,15975272198044228198417),(1399,9298240006267967209642),(1403,1116991675178483832),(1406,846824135148410040490903928854),(1411,62871780364736984255660168),(1412,124806650757288),(1413,8412566580757278351528),(1414,136905372426413),(1415,118209849475225),(1416,8892344050212528251041),(1419,12685058214),(1421,309521584070549423607439925273),(1424,1026923531391565992),(1425,8412526040113757872262),(1426,102816686661805),(1427,9298249016208954138736),(1428,1026919682631098536),(1433,1135039063264878779),(1435,1026923531391606929),(1437,102816686620819),(1441,8412557571908487667847),(1444,1139547609755197624),(1446,72544293951494368339001514),(1447,106390084321065885076029457),(1450,123706870669465),(1453,127005942497455),(1454,8523422685585539956886),(1455,842274297401966763),(1456,8707845101870696497242),(1459,9298280542513306992820),(1460,76171514204273958687506601),(1461,1053941280395296874),(1464,76171477315282263801692328),(1467,927840490828922958),(1468,15705358383),(1471,873799492578656390),(1472,131956429406304),(1473,1026921882191233192),(1474,16980582641),(1476,139104597409979),(1478,1008905284121591904),(1480,711654509138894875),(1482,7896044219949998620695),(1484,1035926881885814886),(1499,76169300342752747478810766),(1509,86441553765684210439553055),(1514,9335169524304802873450),(1520,1135040711994867791),(1523,9150674997646566547539),(1527,8707921674059747000488),(1528,102816686645402),(1529,8412557571908957438106),(1530,139104127402031),(1531,16107814959),(1533,1139536614840287388),(1535,9298140877039728304144),(1537,8855419025868774957083),(1543,6040436766),(1544,8670996634326120333471),(1546,9298212975316300472413),(1547,8707921672960839467182),(1550,940910600448647946072283250748),(1551,1026919682966642856),(1552,1094481374092542086),(1555,10551803340134145040398),(1558,8966144539505473159327),(1564,1139547057851531384),(1565,1139544862251368629)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1314897 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc2e785c911d5 0x14e42b081d5000e 0x3d414a826d00a6 0x69401380f701d6) (w 0x2cdc18b40538406 0x34a063c169007a 0x189450f41398a06 0x14dc4f085b71692)) (q (w 0x754480418f8a1a 0x83c005818f0b8a 0x9b45bc829301d6 0x69407b80f50272) (w 0x1adc00440f580a6 0x2d7c57741398af2 0x4e404781b103c6 0x2de407a864f16ce))) (q (q (w 0x14dc14989e104c6 0x80c001826d034a 0x55c49280fa81eb 0x6fa07dc7e51166) (w 0x63e00181398002 0x63a107c0010dbd 0x14c07a855f0ada 0x69401382950406)) (q (w 0x1b645af822e80a7 0x2784131838281eb 0x6965c2826d0526 0x3e2094c1ff0251) (w 0x92a101c7490ffa 0xa4c5f9412f825e 0x101210ac0530266 0x24e10a809305de)))) (q (q (q (w 0x7ac22283810945 0x24a0f5c64b0c8e 0x3d2049c29313c2 0x4414a826304d6) (w 0x7c029829313c2 0x11a10ac0030126 0x2fdc10a404789da 0x11a42b041a5834a)) (q (w 0x13ec07c42159002 0x141c0b880f8845f 0x3d40d2800500da 0x444f08093003e) (w 0x98c149829500a6 0x5c40cc423584d6 0x28f44f08c1f025e 0x662097c2ef0626))) (q (q (w 0x294413d8203008e 0x1409781b103c6 0xc4c51e89e10022 0x28f459b84fd05de) (w 0x9ac00f80f5046a 0x14c008829504c6 0xa4c4f081a50126 0x814507866c803f)) (q (w 0x14e27e818e808f 0x270c11b8291011d 0x14c0ff808b143a 0xa444f0835a80a7) (w 0x22c271823707d6 0x24e008826303fe 0x3d614d810f03a5 0x752087c2b116d1))))) (q (q (q (q (w 0x141c0298093002e 0x3d2029c26d09fa 0x43c002801f055a 0x1022049c26d04c6) (w 0xcf429a85810a46 0xa4429d40f58672 0x1fc07a81290136 0x14c00f809303fe)) (q (w 0x9a40e6834e80ff 0x56404d409381fe 0x98c13681ff0126 0x7c0404093803e) (w 0x3d65ae83568137 0x9b404d829113c2 0x11c33a409b803e 0xa440e98b670aaa))) (q (q (w 0x14c002826304da 0x1fc049809b0362 0xa6a002c01f0102 0x1d74158810f01ea) (w 0x11e00f826304da 0x14e4f082b30e61 0x14c02381f9149d 0x14099850909fe)) (q (w 0x1fe0af8bf0800b 0xc0e880011025 0x2c3409a80050536 0x9ac13682ad003e) (w 0x22d2002c15d0362 0x228c098814b007e 0x6643f488d10f4e 0xc60f8b370002)))) (q (q (q (w 0x14ec20e8313018e 0xbac0dc81b104c6 0x9b40ae801707ea 0x140c4474081800a) (w 0xbcc48c4093916a 0x23543d388a301be 0x446987e911a2 0x20414f8003002e)) (q (w 0x160ae826d000a 0x57415683210e5d 0x1d5a040c26d00aa 0x107410e8b37044a) (w 0x6c4131826d0102 0x57400b82eb0372 0x26e2e1888e8103 0x400288cf0a0e))) (q (q (w 0x2fc4189800302be 0x31e175815d0a76 0x141c07ac20f0005 0x2812002c15d000a) (w 0x228c20b832d13fe 0x234446a87a7116a 0x16943ad40ff91a6 0x3fc0008799108a)) (q (w 0x141402683f513da 0xa7c15680050a12 0x5c136825d018e 0x57c267400582ba) (w 0x13602a8321060a 0x134156807f152d 0x9b417580050102 0x9c2af890c800b)))))) (q (q (q (q (q (w 0x13631683330bd6 0x28942c782711219 0x12dc0268a1f0286 0x7c0cc86710076) (w 0x7f40ec81e3166e 0x288400b83130622 0x1d7402b84050552 0x98c13682ef132e)) (q (w 0x170446c403b800a 0x90c01285430786 0xc4409c8003012a 0x2e340008a9c809b) (w 0xc440268a210492 0x19fa026c00504c6 0x141445188b513da 0x228a03fc8d50a12))) (q (q (w 0x274c4d685d1076a 0x234446988b513da 0x1fc3f488770103 0x446988d10f4e) (w 0xb7c01d826d04ba 0x1fe00b800305da 0x9241228abb1615 0x10fa03fc2cf00fe)) (q (w 0x2bbc46c8b6b0b3e 0x1b2c58480290786 0xa612e875d1052 0x9401482430a3d) (w 0x1fc0c7826304da 0x1402682df059e 0x8042cb40258076 0x27d42f8852f11b6)))) (q (q (q (w 0x236417c863d0e8e 0x151c2ae80010906 0x2bdc38a87970a8a 0x1d743658b09171a) (w 0xa7c14882ab0552 0x98c136825d004a 0x11a012c03b000a 0x9431b82ad0c56)) (q (w 0x2e0a002c0050076 0x2cca012c0a10382 0x81417a81af0646 0x74c4ef82e90256) (w 0x18dc31580251706 0x27944864029855a 0x191c22f861b0946 0x71c0ec8b671566))) (q (q (w 0x1d2c01481b303be 0x267c01280170532 0x1452b86370c56 0x44e7403b855a) (w 0x1364d182f51026 0x1d2c012803b05de 0x295c315899f0532 0xee0028637055a)) (q (w 0x143a5804d0531 0xc0008392809b 0x1341748b83038e 0x1414b899f004a) (w 0x8a41f880dc804b 0x6d405e8b3b0a26 0x237c5a78432809b 0x92412388b902de))))) (q (q (q (q (w 0x4cc16881370fda 0x1340d081ff05ba 0x134c392876112b6 0xa5c16f82ed0f92) (w 0x1b2c43a874b0532 0x267c0dd85431516 0x151c5c488e9036a 0x441d8b5b0a92)) (q (w 0xef4188404d91ca 0x2324000883b009a 0x9601d8005004a 0x237a01dc2491575) (w 0x254446c803b0b82 0x1514464800105f2 0x13601285430372 0x494594830b05ad))) (q (q (w 0x1fe15482a302ba 0xa8c5c6800105f1 0x44f540958552 0x25417582d703f6) (w 0x94002804d00fe 0x94026807f0006 0x165c06e4005800a 0x2d6c4d382290a6e)) (q (w 0xa244a58285052e 0x2e0a012c6630c42 0x141c016404d8882 0x181c3ad402d8a02) (w 0x30b203fc04d053e 0x1fc0b48699130e 0x134155802d07ea 0x199c25f80250c5e)))) (q (q (q (w 0x964cb80570cc6 0x90c0e082a91411 0x28244a0820a809b 0x704154844b0462) (w 0xc2c5c1407f8486 0x170c46f40958dca 0xbf404a80c78076 0x2fec28188930602)) (q (w 0xc0c17e807f012a 0x9600280250602 0xaa423881111411 0xbf404a82430382) (w 0x2562a383010cb6 0x9240d0834509ed 0x1b9400781bd1612 0x22ea004c0090026))) (q (q (w 0x1fbc40b88a90062 0x17042ee82cd11de 0x27d433c831b0942 0x1c341ed867d1302) (w 0xd4c1df87130e0e 0x2b4c2868515068a 0xfd40f685910b1e 0x36c0108199021a)) (q (w 0x16742a380eb01ee 0x8e40b4827500ae 0x58406c894b048e 0x99c12e83990536) (w 0x2544d382851876 0x5d425f8005004a 0x2662007c2a3052e 0x145c389893302b6))))))) (q (q (q (q (q (q (w 0x2914045806504fa 0x91c0b4800f16fe 0x58406c8add1296 0xa1461d83990536) (w 0x140128095134e 0xa8c14b8175097e 0x9f44b0815a801f 0x4e522808b00ca)) (q (w 0x22b408686f3117d 0x2dfc07180eb0976 0x3c47e87f30026 0x2b744a5824702d2) (w 0xe6414d816101b2 0x269c1428c3b04ce 0x12fc0028025012a 0x3e151829702ea))) (q (q (w 0x2c00889cd0199 0x3e1518add001e 0xca419283311699 0xa3c32c813e8027) (w 0xa640cc80bd016e 0x2dfc13280f101ce 0x7342d680dc8063 0x2415189a7001e)) (q (w 0x1404a854700ae 0x53c11d40b7804a 0x283c0ce850d0092 0xa3429b850f0b36) (w 0xa640b086650c42 0x51408381988093 0x5840248659051e 0x14dc06540498532)))) (q (q (q (w 0x2dc2dc804904ce 0x8a40098031039a 0x91c00781cb134e 0x241cc82a31296) (w 0x1404a854700ae 0x16bc06e4009804a 0x170c426400f8b6a 0x1d0c007401390ba)) (q (w 0x260128009001f 0x140c3fb876f1185 0x170c44e40258a16 0x1c4c49980250093) (w 0x1443088ff0a2a 0x12fc3d9898702d2 0xb41fa80091162 0x199c0db86630c5e))) (q (q (w 0x11041558301001e 0x18ec34a84f0805b 0x199c224802d060e 0x8f4180800f0cc6) (w 0x3e00488e5110a 0x3640b081570fed 0x1704478402d82d2 0x24cc01685fd016f)) (q (w 0x23fc3c681770e26 0x252c0b489a7048e 0x15c57b83990546 0x1fa016c00f0012) (w 0x2da066cc39012a 0xb425f817516b6 0x2bdc15189a711fe 0x1400780cd00ae))))) (q (q (q (q (w 0xb8c3e9402d8012 0xb409381210fee 0x15c57b82a310c2 0x240078005019a) (w 0x230c2818048805b 0xa8c4d388ff005a 0x3c066805715ee 0x1ab2004c0050012)) (q (w 0x1ecc35a83a7124a 0x1fdc0b785011162 0x1212007c8c30a0a 0x1e34123800f0326) (w 0x134c08d816f0c6a 0x140c44e85050fee 0x10e457b400f9186 0x1462016c47f06fa))) (q (q (w 0xf8c03880df124e 0x6243c687b30d6a 0x1f4c0168169031a 0x1fdc44e88b1001e) (w 0x230c28285030a02 0xfd45308024801f 0x18d444e85071162 0x1e343d987f7024e)) (q (w 0x5a40c6818902fe 0x218400784c5005a 0x960048907000a 0xdb41f484110e41) (w 0x29f42e983670b8e 0x22c406c88f10826 0x141c14c8b5b006e 0x97444e82ab0a82)))) (q (q (q (w 0x54412b86350332 0x484262888511c6 0x241c00780250fa6 0x5a400288610012) (w 0xae4481402d8f1a 0x60438384170c0e 0x22c41fa802b0722 0x1fdc284850b0306)) (q (w 0x3c262878d005a 0x218401287d305ca 0x5a40048907000a 0x10d42f682608057) (w 0x13141c88069016a 0x1ec44e402d85ca 0xb4024c3f50a0e 0x6140c987f7010a))) (q (q (w 0x48426281690056 0x241c00780250fa6 0xae00288610012 0x4f415580fd0f65) (w 0x1c0406c86970532 0x2d609089fb0ba6 0x2c3c0218be71161 0x103c155831312de)) (q (w 0x21412e80b50092 0x241c17284c50fee 0x1443087d30242 0xc4c53a896e8093) (w 0x14241fa82ab01d2 0xe7a024c0050092 0xb9402486ad005a 0x21843e98121120e)))))) (q (q (q (q (q (w 0x91c2a5402d800a 0x1ecc3c687f70556 0xb40bc817b02de 0x3c01287d30056) (w 0x240028861120e 0x13940748588801f 0xc5c4b782470502 0x960b482ab0626)) (q (w 0x21c3228bb70a95 0x9422782b5048e 0x17045cc402582d2 0x89c016c3c30057) (w 0x11fc21c841f1612 0x5a41be80250093 0xdf402440858006 0x2b8c25a40498006))) (q (q (w 0x49c28a86350e26 0x1e5c21987410906 0x11c43818a08810f 0x2d612181c10552) (w 0x299437280c70969 0x1d040438127048e 0x120c28a87131266 0x30445b540878f2e)) (q (w 0x142c5bb85c9108e 0xaa043c0870a12 0x151401d88df12a2 0x131404382ab1706) (w 0x2d437088291612 0xe8421887208057 0x174c1b385c706da 0x364454841314fa)))) (q (q (q (w 0xe412e829916b6 0x20243e1803700ea 0x25643f288a510d2 0xf8201ccb910546) (w 0x141c07783ab0bfa 0x139201dc2a3161e 0x60c07483130502 0x1d543e840758546)) (q (w 0x279a043c25d04ce 0x55c3db87f505ca 0x19f4043829901b2 0x1c4c38484171266) (w 0xe423a851512ca 0x139201ccb910546 0x105c06c890504ce 0x1f54459896506ce))) (q (q (w 0x2e4401c842b0ff2 0x24e4073803b00ea 0xa8c004800f09aa 0x99c5f088208073) (w 0x142c5688905113e 0xe9c1c887f9082e 0x2de22681bb094e 0x1f5456b876f0ff1)) (q (w 0x1c4c49982a3016e 0x49c03d40b78a2a 0x142428387f9113e 0x1ed426580b71166) (w 0x7b406584f6816f 0x99c0e582cd0a6e 0x17f412e83ab04ca 0x29e406c82990536))))) (q (q (q (q (w 0x19f449982a3024e 0x2d6a063c5150e26 0xa8c4cc89c50756 0x32e06387e50a0e) (w 0x141c093807b00cd 0x32c24183510f26 0x22ba033c039001e 0x103c4ab80c90086)) (q (w 0x14544b282e50e12 0x2b5c1a88a550f86 0x129c00780670a12 0xf82033c0390546) (w 0xa645ad8161083e 0x1824109407b8a16 0x2b5c03d825d010e 0x10c3fa40cb8546))) (q (q (w 0x25940648487081e 0x1c4c33e8b910f6e 0x1c244c6870712c6 0x175c3fa40c98a2a) (w 0xbec4d385870fe6 0x19f44fa80cb0192 0x145406387130e0e 0xe405b806708ea)) (q (w 0x21401582a3016a 0x140018009001e 0x141c06f88b28073 0x1ca4233889f14ee) (w 0x1fe43c789b1024e 0x63418887b50996 0x12417d84d515ae 0x129c01c84c513da)))) (q (q (q (w 0x3c042802b0546 0xe600280030012 0x217c1338b5b092d 0x170c25981db082e) (w 0x13544d3879b10ba 0x260401582a305f6 0x218c26285150e0e 0x2400780850072)) (q (w 0x73a033c0050006 0x14133829901b2 0xe2418f40b78546 0x12cc0eb83a507a2) (w 0x1d6c31c865105ce 0x18244ab8417082a 0x47425780b710be 0x129c03387bd12e2))) (q (q (w 0x1ffc424802b04ea 0x1c1c4b187131266 0x1c2c4898709131a 0xe443184c50a2a) (w 0xc004800f010a 0x75c0cf4067800a 0x25942f780ad01c2 0x17c196863905ce)) (q (w 0x26043048957082e 0x1c2c489870713ea 0x1ea02fc4c50a2a 0xdc02f885f04ce) (w 0x1a0442787bd0f36 0x142456b8ad100ea 0x6ec05a80670fba 0x21401582a304ea)))))))) (q (q (q (q (q (q (q (w 0xe4431884b001e 0xde00280030012 0xdc170803b07a9 0x3c042802b0072) (w 0xae00280030012 0x286c04885c909b9 0xc5c1888193043e 0xaac49c85090a0e)) (q (w 0x11d417083d50966 0xde002823d001e 0x286c24c84dd0121 0xc443de8193043e) (w 0xaac49c8473062e 0x1f7428384b3047a 0x216a01cc84f0a12 0x47424c84af1526))) (q (q (w 0x8f423983110f7a 0x213c28487dd0966 0x16642d580128077 0x12bc42d838503ee) (w 0x217202fc11d0932 0x73442c853f0aca 0x172442d81f70462 0x1ef4057877307c6)) (q (w 0x1e6c01d829f00be 0x142428387dd0072 0xe611e884f0966 0x10640d48689019d) (w 0xbc081860f0c22 0x1e6c5ca8a3f03b6 0x2bc0c4829f0ee6 0x83409d804908e6)))) (q (q (q (w 0x1c4c34787ff10aa 0x113438589131302 0x145438389630072 0xc0428863098a) (w 0x24ec3cd402f82a2 0x279c0458c208077 0x24e418882df1436 0x105c42f803b0556)) (q (w 0xbc3de811d12e2 0x212c11e81510a1a 0x113438989330e12 0x145438389630072) (w 0xac43184c5006e 0x2400784a7010a 0xc5a017c0050006 0x286a01dc2ab0306))) (q (q (w 0x8f418b831102c6 0xa440fb80a28093 0x6dc0ee8233039a 0x217202fc23d0372) (w 0xc5416082df058e 0x18442b1805f02c6 0x28fc31f885f0c1e 0x1e6c024829f065a)) (q (w 0xe401787dd0076 0x1c2c4b1898d1226 0xdc28a87070e12 0x218c42487ff098a) (w 0x8f4004800f010a 0xbe00280030056 0x2b0c01bc1cd07c1 0xc5410b821f0462))))) (q (q (q (q (w 0xe6285823d0372 0x8640fb8ac301b9 0xee0ee8233039a 0x6e40db803902c6) (w 0x6dc01d4039847a 0x298201dc23d0372 0xaac4a2805f86a2 0x27bc29b83110b0e)) (q (w 0x37428383d70b36 0x8f40e6822d07c2 0x141c02f406780ca 0x26dc33a82ab128a) (w 0x8c410b81f70622 0x17e032823d00ce 0x179c09687430aad 0x8fa033c3d307ae))) (q (q (w 0x27144e48075839a 0x141c244406780ce 0x4b42f3874307da 0x14541c283db08ea) (w 0x26ac38387650a2e 0x19c4a2869b121e 0x8f4007805f00ca 0x17a202fc03b0072)) (q (w 0x146448083db1462 0x132c489870709ea 0x1a74487829f17fe 0x25c23980af0312) (w 0x1402f84c513da 0xe411e800f0012 0xe601d8065094e 0xe421c892f00bd)))) (q (q (q (w 0x129c042802b005e 0xbe00280030012 0x187c2df83d316c1 0x77411881f7117a) (w 0x6e40db8743039a 0x14fc21d4039847a 0xee45d85c1117e 0xc741f040398072)) (q (w 0x2d4188821f00bf 0x140c11e80050012 0x2bc0f4878480cf 0x1eac3f7842301be) (w 0x145438989330b9a 0x5a421c802480f7 0x17e517805e804b 0x1e840288aa703b5))) (q (q (w 0x1d6c03d8607181e 0x19c14f82910556 0x1454383898100be 0x9411e80b508ea) (w 0xe428085030a0a 0x27440028009001e 0x14601c85010a06 0x18fc2b185e50ce9)) (q (w 0x1ad428a870b1226 0x28240fb829f0556 0x1d0c0e689cd0462 0x3c01c850300a2) (w 0x140048025047a 0x12f419d839c8073 0xa7430180bd0c66 0x9f2028c42904de)))))) (q (q (q (q (q (w 0x1c2c28c83db0bce 0x26ec2b1863f1226 0x282414f80830046 0x822011c1cd139a) (w 0x2bc497850100a2 0x12fc01181ad0122 0x2734504844b0e86 0x85c18a816303ee)) (q (w 0x7340ee823d0462 0x184a011c1b70372 0x140c1e98c150bce 0x7743a180250046) (w 0x8c40fb81b70372 0x8f450482ab0d6a 0xf82011c1cd139a 0x8c40e680518a7e))) (q (q (w 0x122202fc23d03ee 0x2401c802300a2 0x3c111802f000a 0x144281803a80a3) (w 0x3c01780390046 0x8e11180050012 0x27b40cc827703cd 0xc5c23985030112)) (q (w 0x9450d82df0092 0x1abc00282ad0882 0x27bc2444039847a 0x246c2f3809f0bb6) (w 0xab418b8037043e 0x85c11881cd1436 0x8c01c823d0d5e 0x1f5461387f8806f)))) (q (q (q (w 0x309c4e2403990c6 0x154450d80650092 0x1f2c2e687c08077 0x294201dc4730076) (w 0xa5423681150066 0x186c36680690172 0x27dc1a780d70c0e 0x27b40cc85e713de)) (q (w 0x141c04483d307ae 0x73401c803b0a06 0x286c012823100ca 0x12416f8217043e) (w 0x110423983170972 0x6dc00282ad0d5e 0x9601b823d0362 0x77411982191585))) (q (q (w 0x8e01280228067 0x233a012c3d307f5 0x232c01285e70b82 0x1abc201821f1436) (w 0x8c439823d055a 0xde2e088ca804b 0x8c40fb85bf1199 0x8f44678037039a)) (q (w 0x6dc01940398046 0xaea019c23d0372 0x179c1e9840d00ea 0x9401c8033047a) (w 0xddc46540258046 0xe401287430b56 0x140c20640238046 0x2e34151828116b6))))) (q (q (q (q (w 0x96011800500fe 0x16540f683850081 0xfdc28640338b2e 0x179c22f810b02c2) (w 0x1bd4494841f0492 0xdda01cc0230446 0x1f1c46a85370066 0xd32019c8b51196)) (q (w 0x304195840d057e 0xcc300804301ae 0x2d6c3a58299004a 0xbf417d8281162e) (w 0x1fc5c682a310a6 0x228a012c023000a 0x2d6c01b40338a0e 0x233a01dc8cf04ce))) (q (q (w 0x7a40494041806e 0x140c04d404994f2 0x8542cc853880a3 0x5342f58507009e) (w 0xb340f6823701b6 0x135402888b5024e 0x1a6c35f84790f8e 0x198c3f488d50092)) (q (w 0x97414280d902c2 0x7345ad85fd15ba 0x5a43bf803b0082 0x28d418988cf048e) (w 0x2e341518025134e 0x214c439802300fe 0x4245c64025800a 0x2e04011824909c6)))) (q (q (q (w 0x3bc07b81991026 0xee0b0850d01e6 0x235416f82fb1839 0x146151894b0622) (w 0x291413385390785 0xa8c0e68b5b040e 0x204c045803700cb 0xa8c49c80e70216)) (q (w 0x8c439804d171a 0xeec0a74067919e 0x34405e85bd0442 0xa9c0cc80f90062) (w 0x7b41ae403182c2 0x1a60e5808d0e96 0x14418680670061 0x141c4c680250b3a))) (q (q (w 0x22d4093803b00d2 0x1dfc024869b0d7e 0x5a40b087e901b2 0x21cc0268b8d0546) (w 0x9600288530046 0x23543e3833f12e1 0x269c4a582fb0516 0x228c01282490756)) (q (w 0xa8c45a803b0a0e 0x8c439804d171a 0x1dfc024869b1356 0x5a40b087e901b2) (w 0x1032012c00510a6 0xa8c43982490806 0x94281888f1322 0x8c439804d171a))))))) (q (q (q (q (q (q (w 0x8cc044840c804b 0x1a6c35f82cb03da 0x1f1c16f811b1502 0x91c0c683110806) (w 0x5a40b087e9004a 0x2e34151800510a6 0x3640118873009a 0x233c4c78036804b)) (q (w 0x88c20f83170626 0x1345c682a31192 0x102018c02310e6 0x9414c85fd0756) (w 0x1345c682a30062 0x372012c02310e6 0x14dc004822915de 0xa041338acf146a))) (q (q (w 0xa642fe83ab050a 0xa8c01280230536 0xf842e089428063 0xee28183e0806f) (w 0xbc01b80499176 0xde12480250446 0x1ef201dc2490075 0x1e6c4b184d512e2)) (q (w 0xfbc5a781c30e0e 0x1dcc3ee884f082e 0x217442f886310a2 0x105c26285d280a3) (w 0x22fc3f988fd115a 0x14602885c11362 0x14439584910209 0x3640128223000a)))) (q (q (q (w 0xc4123824902c2 0x141c1f0405182d2 0xdc124803b00a2 0x117c08580188077) (w 0x12200cc7390c4e 0x23cc49587ef0156 0xdc00c803b10b2 0x141868249048e)) (q (w 0x58406c82a3004a 0x1ab200cc1690062 0x9dc383800f08ea 0x132445484d3121e) (w 0x1442c88f30f96 0x140c354403b804a 0x1f12024c15704be 0x1c1c35687c10a06))) (q (q (w 0x17346078049121e 0x140c4e8404988ea 0x1240fa40519142 0x140c2a8404980a2) (w 0xbc0b4804910a2 0x941118005001e 0xc4416f82fb0076 0x3640b080191296)) (q (w 0x12615181690062 0x1f9451180fb00a1 0x14342ef8b0680a3 0x9da01cc6f50072) (w 0x303c39f889f0ebe 0x129c28180510b9a 0xa9c19d80630072 0x42c01a84a30332))))) (q (q (q (q (w 0x1bd4494857708da 0x1401d8049023e 0x3640d980250046 0x252c0b4803102c2) (w 0x2c5c17d82df0972 0xa8c00c83110516 0x230435a8956806b 0x24a4007802f118a)) (q (w 0x117c07787270086 0xd4226850108ca 0xc4416f82fb0516 0x9411180191296) (w 0x660b480310546 0x16f419d83bb0859 0x13c29c850d0b32 0x241e1822b0116))) (q (q (w 0x6bc10380650096 0x8c49c80ef0216 0xc40b081b3004a 0x2734201824915ba) (w 0x645ad8267039a 0x170c59340358546 0xd4c13e80a51262 0x3c1fa85830392)) (q (w 0x4a007c563004a 0x1464389867d059a 0x3540a7827d0232 0x128c19d89f300c2) (w 0x24a4337857308da 0x163c2c98663001e 0x10040f689bb0ac2 0xa9c0a68021004e)))) (q (q (q (w 0x94011800501f2 0x2b740dd898f0366 0xa0c142825d0492 0xd40cc8b5b04ce) (w 0x91c0b4803102c2 0x640e689cd0806 0x1140a7400f8546 0x160c032804b0c16)) (q (w 0x26ec10381af0012 0x1404234845f01ee 0xa0c01a8199001e 0x263c56e8249048e) (w 0x7344e6840316b6 0x9401881610032 0x3e15181bb0366 0xa2c4c786f5006d))) (q (q (w 0x107c18b8313162e 0x88c0dd82a3001e 0x14c5c1400f8046 0x4e0078023055a) (w 0x107c1138b09005a 0x8c007837d0446 0xab43158b828033 0x66c01580278c6e)) (q (w 0x88c1be80190a02 0x6600780250046 0xc2425c805b0131 0x15c121807f012a) (w 0x18dc156862b1706 0x66a015c5070a12 0xac004802f016a 0x8c11180050a02)))))) (q (q (q (q (q (w 0x1b92015c00f004a 0x211c016cb83061e 0xbc05a819b0a06 0x8c11180050012) (w 0xac00c800f004a 0x540c480f88013 0xc2425c829b02ca 0x277403f804d012a)) (q (w 0x4c02b82430382 0x640158009055a 0x260028023001e 0xcd419d81671565) (w 0xd6414b85bd03be 0x5c07c8015017e 0x16f2007c2ad0012 0x186c251833513ca))) (q (q (w 0x77c55986470682 0x2400b800f0536 0xab431b862b1706 0x17e460b8622801f) (w 0xa6c0ef86470682 0x140048003064e 0x40204013855a 0xd6414b81c70033)) (q (w 0x4c07c8015017e 0x2e0c00b8003001e 0xc240bf86370c56 0xab41888009000a) (w 0x7ac2ba8018801f 0x3c00581c506b2 0x2e0c00480170006 0x2e15686370c56)))) (q (q (q (w 0x17e400082710081 0x31412a8abf0c8e 0xc00581d903c6 0x18dc3158b830012) (w 0x2b3400c400b855a 0x24001845f1512 0xab431b862b1706 0x71c069400f8016)) (q (w 0x2c283800f0536 0x18ac5c180090006 0x27a2005c2ad0c6e 0x128c19a85bd182e) (w 0x186c000845f0bf2 0x31455f829b0c8e 0x2a5c03581d903c6 0xc005868d13f2))) (q (q (w 0x2e0c0048017000a 0x2e15686370c56 0x3e0ec81a308a1 0x7945c280091219) (w 0x18ac5c1800b000a 0xca005c2ad0c6e 0x2f2c53c888f01be 0x240df80028027)) (q (w 0x66126854a802b 0x642ed89ef13d1 0x6600480030a16 0x1b0403c867b184d) (w 0x1fa40808479111e 0x179c55a825d0032 0x87c52987c71236 0xc4446a816905fe))))) (q (q (q (q (w 0x54127801d062e 0x5c002800310a6 0x2c0d882ad0012 0x2e00480030002) (w 0x142c00ac00901e9 0x8e00087e88033 0x960b483750079 0x2a8a015c009031d)) (q (w 0xa017c1130a66 0x1f1a018c00910ee 0x5ac012851108de 0x640118169007a) (w 0x5c3d3802b0006 0xbc1c940258012 0xac5c685cb119a 0xbe00280090006))) (q (q (w 0xf3c06f807d15f9 0x141c2f383f51146 0x27ac465888f0b56 0xbc12785cf0ba2) (w 0x22d4009869d12f6 0x2c00c80230062 0x14429802b0006 0x9400480170f4e)) (q (w 0x2e00480030002 0x7ba009c0090b61 0xc17e8a9f0002 0x153a000c0090016) (w 0x241b540238366 0x2b542f08a34804b 0x2b6c3238537022e 0xa8c0db81b30046)))) (q (q (q (w 0xfd401f88a28047 0x1bc2e8888f0a0e 0xc4c12c81690efe 0x2c1518003146a) (w 0xbe00480170f4e 0x234401782fb0101 0x1fa400b87a70006 0x940f78023116a)) (q (w 0x400280090016 0x62c55a40018026 0x940f7800104ce 0x2c15181b30012) (w 0x3d2000c0190026 0x600480010a06 0x2e0cb8247062d 0x4e54b82ef00d9))) (q (q (w 0xa6459281c11641 0x48c54040178536 0xa6c12e80d90033 0xc4a011c2ad14ae) (w 0x2dda012c2a3162e 0x2a5c18b805d049e 0x226a017c2ad00d6 0x1cfc4d6869b13ce)) (q (w 0xb7c266889d0f42 0x1f040b481a7032a 0x28d4140828b113e 0xa8c4a580a7148e) (w 0x223409384fb1116 0x13fc3f1884d09f2 0x7cc44d403189fa 0x5f439f89ad0d36))))))))) (q (q (q (q (q (q (w 0x5b444e82ab0f42 0x149c3bc802f062e 0x49c27d888b080e 0x133427f87e3109a) (w 0x13e444687c1113e 0x1a6a017c00109fa 0x2ec0b4873f07f2 0x179c2ce821f062a)) (q (w 0x1f8c44f84cd005e 0x13e4446884d09fe 0x5243e084fb1116 0x199a017c00109fa) (w 0xc0407285b50356 0x224c433802f170a 0x242a017c00109fa 0x149c0c883090b96))) (q (q (w 0x134510806b0006 0x1754018802f16ee 0xbe00084fd10ce 0x41cc852109cd) (w 0x226c04389e68063 0x227c02c82e5099a 0x225c35f89ab0062 0x5b461385cb0d36)) (q (w 0x2ddc35180a70f82 0x96412a80030ef2 0x49c0178249049e 0x13ec3f1884d111a) (w 0x427f84fd09f2 0x1e003802a8003 0x31404740018002 0xab435781f108b6)))) (q (q (q (w 0x72c1788b228057 0x5c00f82970382 0x5e15689e1164a 0x7e52b801f0535) (w 0x1494002402f855a 0xbc00982ad0d3e 0xce0008007161a 0xa6401981410051)) (q (w 0xbc58680471686 0x415689e1170a 0xc40954029800e 0x1545108b770142) (w 0x1427e800705de 0xa8c076402f8002 0x224c4338b771642 0xce000800509fa))) (q (q (w 0x5c43e08b1b0f41 0x1c0ae8abd0292 0x227444d84fb1116 0x223427f87e30052) (w 0x13f4017889f09f2 0xd2a017c001000a 0xc3d087790d46 0xaa412a8b5502e6)) (q (w 0x105c0178033009a 0x226c44e87e3111a 0x13f427c888b10ce 0x400284ff09f6) (w 0x2afa014c029000e 0xbe12a806b1622 0x149c49e82190bcd 0xcc55e824f05d6))))) (q (q (q (q (w 0x9b40038005005e 0x16a2000c0010052 0xbbc04a4005877e 0xa6154809c800f) (w 0xbe0b580df02a9 0xd92019c2430131 0xefc00a40358ada 0xde27c80158002)) (q (w 0xe601885310aa5 0xee000824905a5 0x3644c083c708a9 0x1f7414c8759123e) (w 0xb7c17482810cae 0x133400082a3146a 0x1342b886c2807b 0x16742d5803d0e82))) (q (q (w 0x1fe401d85e70bd2 0x1f8400083bf0072 0x6443db80370fce 0x13ec3f2847b0a4e) (w 0x61c0ca87930fee 0x540c389c7002a 0x41df89990002 0x1f0a01cc015030e)) (q (w 0x15a427d81910166 0x10c4d3403d82d2 0x2d6c153832b07c2 0x2dc41338299052e) (w 0x211c0c381950052 0x1c0c02684fb077e 0x5400085d10006 0x41df805e8053)))) (q (q (q (w 0x1eac58d88ee807f 0x23cc3e588bb11e2 0x6442e404193a2 0x26c406c825d0f9e) (w 0xf9c2fe8b5b134e 0xb415180a1162e 0x1040e689cd009a 0x6540b480370052)) (q (w 0xefc42380390322 0xc2e185cd09f6 0x6600a80010ba2 0xfc002862911d5) (w 0xc00c823d02ba 0x149c2e485cd0ba2 0x2fba00cc0150002 0xc433381e10602))) (q (q (w 0x22b42d385210a4e 0xbc3cb4029914e 0xb6405819b04f2 0x95417789d70035) (w 0x199a00dc2a91442 0x23fc5ea80310586 0x149c00085c30b0a 0xfe00c80150a42)) (q (w 0x23f2020c5c30001 0x1ebc3e788ad005e 0xc34317402f917e 0xc450b85530b4e) (w 0x6440ca8037005e 0x148427d80190072 0x10401f80150a4e 0x7841278152805f)))))) (q (q (q (q (q (w 0x29c448b40438aa6 0x244c1a188ed070e 0x1a7420d8349081e 0xf423d80df0696) (w 0x22fc60187af0f12 0x65c0c8819502d2 0x1140188042808b 0xfc020802f0052)) (q (w 0x13ec01c80370002 0x5429089790a4e 0x2a945c140298032 0x18e414f8563003a) (w 0x1eb200ec47b147e 0x1a74489801d0b92 0x37c3d2401d8002 0x6540b4815b007a))) (q (q (w 0x1c5fa8002805f 0x7430386610cca 0xdc00083bf005e 0x25e42938039032a) (w 0xa400c80150a42 0x1c2e488aa800f 0xa400a84fb0002 0x1c17e80a8800f)) (q (w 0x1cc2908019000a 0x1e00080150052 0xa8c17e89a705a5 0xb4365401d8002) (w 0x1402a801d0036 0x149c0148073000e 0x65401b800109f6 0x6401c80150322)))) (q (q (q (w 0x37c1e5897e800b 0x5a427d877b08f6 0x4740ca87670f1a 0x1c43be81910ed2) (w 0xdc01c8001000a 0xc52002c015032e 0xb4c002824f1582 0x174420f40078002)) (q (w 0x1e0028001000e 0x6600380770001 0xbac18a823d05a5 0xb4a00dc0050002) (w 0x6c00c801d86fa 0x660028001075a 0xf8200dc5d10001 0x96c03b4029877e))) (q (q (w 0xa405881cd004a 0x400d800306fa 0xe0038019000a 0x6cc00182ad001d) (w 0x1e0f28002800b 0x12007c0270005 0xe640078005800e 0x6600182ad062e)) (q (w 0xa2c08f89f70d25 0x86c000800f004a 0xc54b82ad062e 0x200dc001003a) (w 0x734169401d8052 0x24043f98023004b 0xc00087cf10ba 0x6c0c8818702d2))))) (q (q (q (q (w 0x8e00085c3003a 0xab40118025003d 0x3a012c0010006 0xc06186af05d2) (w 0xc00b802a804f 0x2aca012c0250046 0xc3401381df0a4a 0x6c011801f004a)) (q (w 0x199a00dc003055a 0x7340cb82110a42 0x7c00982ef03b2 0x7400d8003055a) (w 0x7e16980008027 0x640078627034d 0x4c002801f0882 0x1600d8003055a))) (q (q (w 0x28f41808007001d 0x7400286af1296 0x2400182ad0036 0xa002c00105a6) (w 0x294c01a4007802e 0x14a40a386dc8013 0x9cc007821f0bce 0x5431b862b0756)) (q (w 0x92418b8007134e 0x1e00182ad000a 0x34003822f0531 0x61c01980910022) (w 0xefc124800b062e 0x5432680050002 0x600182ad0042 0xc5c10d805d001d)))) (q (q (q (w 0xc1568a970c2a 0xec0024007800a 0x1400083ea8017 0xc00586af042e) (w 0xc54d80048003 0x87c29385e6801b 0xa040c8800d0612 0x2c00186af170a)) (q (w 0x360028015000e 0x17a2004c3230011 0x1c0028a510a52 0x46001800b002a) (w 0x15e4007828b034d 0x5400380050022 0xc156800b0d5e 0x6c40008ab4800f))) (q (w 0x1abc0068009000e 0xab40028b850016 0x6 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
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
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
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
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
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
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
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
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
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
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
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
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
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
  intro h55 h91 h96 h123 h125 h128
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u27 := (R u91 Z1341 91)
  have u34 := Z1712
  have u98 := Z1713
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u61 := (R u63 (R u55 Z3238 55) 63)
  have u59 := (R u63 (R u55 Z3241 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u95 := (R u127 (R u96 (R u91 Z1586 91) 96) 127)
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have good : Claims4 f s1314897 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3986,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1064,Z2054,(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z330,Z4098,Z330,Z330⟩,(R u82 Z1319 82),Z2240,Z3375⟩,⟨⟨Z587,Z4164,Z587,Z587⟩,(R u96 Z1541 96),(R u127 (R u111 Z2420 111) 127),Z3741⟩,⟨Z807,(R u98 Z1840 98),Z2697,Z3910⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4010,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1121 82),Z2093,Z2998⟩,⟨⟨Z398,Z4114,Z398,Z398⟩,Z1414,Z2269,Z3467⟩,⟨Z628,(R u34 (R u1 Z1669 1) 34),(R u111 Z2465 111),Z3800⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1906 34),Z2767,Z3928⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4030,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1212,(R u98 Z2152 98),Z3111⟩,⟨⟨(R u65 Z447 65),Z4130,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1440,Z2330,Z3595⟩,⟨Z700,(R u98 (R Z1745 u66 66) 98),(R u34 (R u18 Z2561 18) 34),Z3848⟩,⟨(R u91 Z948 91),(R u55 Z1961 55),(R u63 (R u55 Z2811 55) 63),Z3949⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4063,(R Z296 u66 66),(R Z296 u66 66)⟩,(R Z1259 u27 27),Z2205,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z521,Z4148,Z521,Z521⟩,Z1507,Z2367,Z3680⟩,⟨(R u111 Z757 111),Z1795,(R (R Z2646 u119 119) u123 123),Z3878⟩,⟨(R u82 Z1007 82),Z2019,Z2898,Z3968⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3995,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1072,Z2059,Z2966⟩,⟨⟨Z336,Z4102,Z336,Z336⟩,(R u82 Z1329 82),Z2253,Z3418⟩,⟨Z596,Z1551,(R u127 (R u111 Z2427 111) 127),Z3759⟩,⟨(R u96 Z815 96),Z1866,(R u55 Z2712 55),Z3914⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4016,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1156,Z2109,Z3007⟩,⟨⟨Z405,Z4118,Z405,Z405⟩,(R u96 (R u91 Z1425 91) 96),(R (R Z2297 u47 47) u61 61),Z3495⟩,⟨Z646,(R u98 (R u65 Z1695 65) 98),Z2479,Z3820⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1917 34),Z2782,Z3933⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4051,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u96 Z1217 96),(R u98 Z2160 98),(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z459,Z4134,Z459,Z459⟩,(R (R Z1470 u31 31) u61 61),Z2335,Z3632⟩,⟨Z719,Z1763,(R u98 (R u82 Z2587 82) 98),Z3859⟩,⟨Z953,(R u55 Z1974 55),(R u63 (R u55 Z2820 55) 63),Z3954⟩⟩,⟨⟨⟨Z304,Z4081,Z304,Z304⟩,Z1268,(R u111 Z2214 111),Z3317⟩,⟨⟨(R u91 Z544 91),Z4152,(R u91 Z544 91),(R u91 Z544 91)⟩,(R u96 Z1527 96),Z2371,Z3691⟩,⟨Z777,(R u34 Z1802 34),Z2665,Z3896⟩,⟨(R u82 Z1012 82),Z2026,(R (R Z2910 u119 119) u128 128),Z3972⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3999,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u18 Z1094 18),Z2065,Z2978⟩,⟨⟨Z348,Z4106,Z348,Z348⟩,(R u91 Z1369 91),Z2258,Z3451⟩,⟨Z613,(R (R u96 (R Z1654 u95 95) 96) u128 128),Z2453,Z3763⟩,⟨(R u96 Z819 96),Z1881,Z2736,Z3918⟩⟩,⟨⟨⟨Z159,Z4022,Z159,Z159⟩,(R (R Z1177 u95 95) u119 119),(R u34 Z2119 34),Z3015⟩,⟨⟨(R u1 Z421 1),Z4122,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u91 Z1429 91),(R (R Z2302 u47 47) u61 61),Z3525⟩,⟨Z654,(R u98 Z1731 98),Z2511,Z3830⟩,⟨(R u82 Z906 82),(R u98 Z1936 98),Z2789,Z3937⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4055,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1224,(R (R Z2191 u47 47) u59 59),(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z491,Z4138,Z491,Z491⟩,Z1479,Z2343,Z3639⟩,⟨Z724,Z1778,(R u55 Z2606 55),Z3863⟩,⟨(R u91 Z963 91),(R u111 Z1989 111),(R u63 (R u55 Z2826 55) 63),Z3958⟩⟩,⟨⟨⟨Z309,Z4085,Z309,Z309⟩,Z1280,Z2226,Z3325⟩,⟨⟨(R u91 Z550 91),Z4156,(R u91 Z550 91),(R u91 Z550 91)⟩,Z1532,Z2377,Z3718⟩,⟨Z782,Z1824,Z2680,Z3900⟩,⟨Z1038,Z2034,(R (R Z2934 u59 59) u61 61),Z3976⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4006,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1109 82),Z2077,Z2992⟩,⟨⟨Z377,Z4110,Z377,Z377⟩,(R (R (R u91 Z1390 91) u95 95) u123 123),Z2265,Z3460⟩,⟨Z618,(R (R u96 Z1658 96) u128 128),(R (R Z2460 u47 47) u64 64),Z3773⟩,⟨Z825,Z1898,(R (R Z2750 u119 119) u125 125),Z3922⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4026,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1182,(R u34 Z2137 34),(R (R Z3092 u59 59) u64 64)⟩,⟨⟨(R u65 Z440 65),Z4126,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1436,(R u111 Z2313 111),Z3560⟩,⟨Z666,(R u98 Z1737 98),Z2539,Z3839⟩,⟨(R u82 Z912 82),(R u98 Z1943 98),Z2802,Z3942⟩⟩,⟨⟨⟨Z249,Z4059,Z249,Z249⟩,(R u96 Z1228 96),(R u111 Z2197 111),Z3220⟩,⟨⟨Z512,Z4142,Z512,Z512⟩,(R (R Z1496 u95 95) u125 125),Z2358,Z3651⟩,⟨(R (R Z748 u31 31) u47 47),Z1789,Z2636,Z3873⟩,⟨(R u82 Z997 82),(R Z2007 u119 119),(R u55 Z2862 55),Z3962⟩⟩,⟨⟨⟨Z320,Z4093,Z320,Z320⟩,(R u18 Z1299 18),Z2231,Z3335⟩,⟨⟨Z560,Z4160,Z560,Z560⟩,Z1536,(R u127 (R u111 Z2411 111) 127),Z3733⟩,⟨Z790,(R u98 Z1829 98),Z2691,Z3906⟩,⟨Z1057,Z2047,Z2947,Z3980⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3992,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1065,Z2055,(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z332,Z4099,Z332,Z332⟩,(R u82 Z1322 82),Z2242,Z3385⟩,⟨⟨Z588,Z4165,Z588,Z588⟩,(R u96 Z1542 96),(R u127 (R u111 Z2422 111) 127),Z3745⟩,⟨(R u96 Z809 96),(R u98 Z1841 98),Z2699,Z3911⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4012,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1129,Z2096,Z3001⟩,⟨⟨Z399,Z4115,Z399,Z399⟩,(R u96 (R u91 Z1421 91) 96),Z2271,Z3488⟩,⟨Z631,(R u98 (R u65 Z1689 65) 98),(R u111 Z2466 111),Z3813⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1910 34),Z2768,Z3929⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4031,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u96 Z1213 96),(R u98 Z2154 98),Z3112⟩,⟨⟨(R u65 Z449 65),Z4131,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1447,Z2331,Z3596⟩,⟨Z701,Z1746,(R u98 (R u82 Z2577 82) 98),Z3849⟩,⟨Z950,(R u55 Z1964 55),(R u63 (R u55 Z2814 55) 63),Z3950⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4064,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u91 Z1262 91),(R u111 Z2207 111),(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z525,Z4149,Z525,Z525⟩,Z1509,Z2368,Z3683⟩,⟨(R u111 Z759 111),Z1796,Z2647,Z3879⟩,⟨(R u82 Z1009 82),Z2020,(R (R Z2906 u119 119) u128 128),Z3969⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3996,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1074,Z2060,Z2971⟩,⟨⟨Z342,Z4103,Z342,Z342⟩,(R u82 Z1332 82),Z2254,Z3420⟩,⟨Z598,(R u96 Z1643 96),(R u127 (R u111 Z2428 111) 127),Z3760⟩,⟨Z816,Z1867,(R u55 Z2716 55),Z3915⟩⟩,⟨⟨⟨Z141,Z4018,Z141,Z141⟩,Z1158,Z2112,Z3010⟩,⟨⟨(R u1 Z408 1),Z4119,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u96 (R u91 Z1426 91) 96),(R Z2298 u47 47),Z3496⟩,⟨Z647,(R u34 Z1719 34),(R Z2487 u128 128),Z3821⟩,⟨(R u82 Z901 82),(R u34 Z1918 34),Z2783,Z3934⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4052,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1218,(R u98 Z2163 98),(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z460,Z4135,Z460,Z460⟩,(R (R Z1471 u31 31) u61 61),Z2337,Z3633⟩,⟨Z720,Z1764,Z2594,Z3860⟩,⟨(R u91 Z960 91),(R u55 Z1977 55),(R u63 (R u55 Z2821 55) 63),Z3955⟩⟩,⟨⟨⟨Z305,Z4082,Z305,Z305⟩,(R u91 Z1273 91),(R Z2220 u123 123),Z3319⟩,⟨⟨(R u91 Z546 91),Z4153,(R u91 Z546 91),(R u91 Z546 91)⟩,(R u96 Z1528 96),Z2374,Z3697⟩,⟨Z778,(R u34 Z1803 34),Z2670,Z3897⟩,⟨Z1021,Z2028,Z2912,Z3973⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4000,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 Z1095 18),Z2067,Z2989⟩,⟨⟨Z350,Z4107,Z350,Z350⟩,(R u91 Z1370 91),Z2259,Z3452⟩,⟨Z614,(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R Z2456 u47 47) u64 64),Z3764⟩,⟨(R u96 Z820 96),Z1886,Z2745,Z3919⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4023,(R Z190 u66 66),(R Z190 u66 66)⟩,(R (R Z1179 u95 95) u119 119),(R u34 Z2122 34),Z3016⟩,⟨⟨(R u1 Z423 1),Z4123,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u91 Z1430 91),(R u111 Z2303 111),Z3538⟩,⟨Z658,(R u98 Z1732 98),Z2525,Z3833⟩,⟨(R u82 Z907 82),(R u98 Z1937 98),Z2793,Z3938⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4056,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u96 Z1225 96),(R (R Z2193 u47 47) u59 59),(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z498,Z4139,Z498,Z498⟩,Z1490,Z2345,Z3641⟩,⟨Z729,Z1779,Z2623,Z3864⟩,⟨Z966,(R u111 Z1993 111),(R u55 Z2829 55),Z3959⟩⟩,⟨⟨⟨Z310,Z4086,Z310,Z310⟩,Z1286,Z2228,Z3327⟩,⟨⟨(R u91 Z554 91),Z4157,(R u91 Z554 91),(R u91 Z554 91)⟩,Z1533,Z2378,Z3719⟩,⟨Z784,(R u98 Z1826 98),Z2681,Z3902⟩,⟨Z1046,Z2040,(R (R Z2935 u59 59) u61 61),Z3977⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4007,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1113 82),Z2080,Z2994⟩,⟨⟨Z378,Z4111,Z378,Z378⟩,(R (R (R u91 Z1392 91) u95 95) u123 123),Z2266,Z3462⟩,⟨Z621,(R u34 (R u1 Z1663 1) 34),(R Z2461 u64 64),Z3794⟩,⟨(R u18 (R u1 Z836 1) 18),Z1900,(R (R Z2752 u119 119) u125 125),Z3924⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4027,(R u1 Z199 1),(R u1 Z199 1)⟩,Z1192,(R u98 Z2145 98),(R (R Z3093 u59 59) u64 64)⟩,⟨⟨(R u65 Z441 65),Z4127,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u96 Z1437 96),(R u111 Z2317 111),Z3561⟩,⟨Z671,(R u98 Z1739 98),(R u34 (R u18 Z2551 18) 34),Z3840⟩,⟨(R u82 Z914 82),(R u98 Z1948 98),Z2804,Z3943⟩⟩,⟨⟨⟨Z261,Z4060,Z261,Z261⟩,Z1231,Z2198,Z3221⟩,⟨⟨Z513,Z4144,Z513,Z513⟩,(R (R Z1497 u95 95) u125 125),Z2361,Z3656⟩,⟨(R (R Z749 u31 31) u47 47),Z1791,(R (R Z2641 u119 119) u123 123),Z3874⟩,⟨(R u82 Z998 82),Z2011,(R u55 Z2865 55),Z3963⟩⟩,⟨⟨⟨Z323,Z4094,Z323,Z323⟩,(R u18 Z1303 18),Z2233,Z3337⟩,⟨⟨Z565,Z4161,Z565,Z565⟩,(R u96 Z1538 96),(R u127 (R u111 Z2414 111) 127),Z3735⟩,⟨Z792,(R u98 Z1836 98),Z2692,Z3907⟩,⟨Z1058,Z2051,Z2948,Z3981⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3993,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1069,Z2056,(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z333,Z4100,Z333,Z333⟩,(R u82 Z1323 82),Z2250,Z3392⟩,⟨⟨Z590,Z4166,Z590,Z590⟩,Z1545,(R u127 (R u111 Z2424 111) 127),Z3756⟩,⟨(R u96 Z811 96),Z1852,Z2700,Z3912⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4013,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u55 Z1145 55),Z2100,Z3003⟩,⟨⟨Z401,Z4116,Z401,Z401⟩,(R u91 Z1423 91),Z2275,Z3489⟩,⟨Z633,(R u98 (R u65 Z1692 65) 98),(R u111 Z2468 111),Z3816⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1911 34),Z2776,Z3930⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4032,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1215,(R u98 Z2157 98),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨(R u65 Z450 65),Z4132,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1452,Z2332,Z3613⟩,⟨Z710,Z1751,(R u98 (R u82 Z2583 82) 98),Z3854⟩,⟨(R u91 Z951 91),(R u55 Z1968 55),(R u63 (R u55 Z2815 55) 63),Z3951⟩⟩,⟨⟨⟨Z300,Z4079,Z300,Z300⟩,(R u91 Z1264 91),(R u111 Z2209 111),(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z530,Z4150,Z530,Z530⟩,Z1510,Z2369,Z3684⟩,⟨(R u111 Z768 111),Z1799,Z2652,Z3881⟩,⟨(R u82 Z1010 82),Z2021,(R (R Z2907 u119 119) u128 128),Z3970⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3997,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1076,Z2063,Z2972⟩,⟨⟨Z345,Z4104,Z345,Z345⟩,(R u82 Z1334 82),Z2255,Z3434⟩,⟨Z604,(R u96 Z1646 96),(R u111 Z2430 111),Z3761⟩,⟨(R u96 Z817 96),Z1872,Z2732,Z3916⟩⟩,⟨⟨⟨Z146,Z4020,Z146,Z146⟩,Z1167,Z2114,Z3012⟩,⟨⟨(R u1 Z417 1),Z4120,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u96 (R u91 Z1427 91) 96),(R (R Z2299 u47 47) u61 61),Z3521⟩,⟨Z650,(R u34 (R Z1729 u2 2) 34),Z2488,Z3823⟩,⟨(R u82 Z902 82),(R u34 Z1924 34),Z2787,Z3935⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4053,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u96 Z1222 96),Z2170,(R Z3123 u128 128)⟩,⟨⟨Z471,Z4136,Z471,Z471⟩,(R (R Z1473 u31 31) u61 61),Z2339,Z3635⟩,⟨Z721,Z1766,Z2597,Z3861⟩,⟨(R u91 Z961 91),(R Z1980 u47 47),(R u63 (R u55 Z2823 55) 63),Z3956⟩⟩,⟨⟨⟨Z307,Z4083,Z307,Z307⟩,(R u91 Z1274 91),Z2223,Z3321⟩,⟨⟨Z547,Z4154,Z547,Z547⟩,(R u96 Z1529 96),Z2375,Z3703⟩,⟨Z779,(R u34 Z1810 34),Z2678,Z3898⟩,⟨Z1023,Z2029,Z2922,Z3974⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4004,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u82 Z1103 82),Z2070,Z2990⟩,⟨⟨Z351,Z4108,Z351,Z351⟩,(R u91 Z1381 91),Z2261,Z3456⟩,⟨Z615,(R (R u96 (R Z1656 u95 95) 96) u128 128),(R (R Z2458 u47 47) u64 64),Z3765⟩,⟨(R u96 Z822 96),Z1888,(R (R Z2747 u119 119) u125 125),Z3920⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4024,(R Z191 u66 66),(R Z191 u66 66)⟩,(R (R Z1180 u95 95) u119 119),(R u34 Z2125 34),Z3017⟩,⟨⟨(R u1 Z426 1),Z4124,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u96 Z1432 96),(R u111 Z2304 111),Z3542⟩,⟨Z663,(R u98 Z1735 98),Z2537,Z3835⟩,⟨(R u82 Z909 82),(R u98 Z1938 98),Z2794,Z3939⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4057,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u96 Z1226 96),(R (R Z2195 u47 47) u59 59),(R (R Z3200 u61 61) u64 64)⟩,⟨⟨(R Z509 u66 66),Z4140,(R Z509 u66 66),(R Z509 u66 66)⟩,(R Z1494 u95 95),Z2354,Z3642⟩,⟨(R Z746 u47 47),Z1780,Z2624,Z3866⟩,⟨Z970,(R u111 Z1995 111),Z2859,Z3960⟩⟩,⟨⟨⟨Z314,Z4090,Z314,Z314⟩,Z1288,Z2229,Z3328⟩,⟨⟨(R u91 Z555 91),Z4158,(R u91 Z555 91),(R u91 Z555 91)⟩,Z1534,Z2379,Z3722⟩,⟨Z786,(R u98 Z1827 98),Z2682,Z3904⟩,⟨Z1051,Z2043,(R (R Z2938 u59 59) u61 61),Z3978⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4008,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z1115 82),Z2083,Z2995⟩,⟨⟨Z387,Z4112,Z387,Z387⟩,(R (R (R u91 Z1393 91) u95 95) u123 123),Z2267,Z3463⟩,⟨Z622,(R u34 (R u1 Z1666 1) 34),(R u111 Z2462 111),Z3795⟩,⟨(R u18 (R u1 Z838 1) 18),Z1901,Z2753,Z3926⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4028,(R u1 Z200 1),(R u1 Z200 1)⟩,(R u96 Z1210 96),(R u98 Z2148 98),(R (R Z3094 u59 59) u64 64)⟩,⟨⟨(R u65 Z443 65),Z4128,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u96 Z1438 96),(R Z2327 u125 125),Z3589⟩,⟨Z694,(R u98 Z1740 98),(R u34 (R u18 Z2557 18) 34),Z3841⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1950 98),Z2805,Z3945⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4061,(R Z270 u2 2),(R Z270 u2 2)⟩,Z1235,Z2200,Z3222⟩,⟨⟨Z517,Z4145,Z517,Z517⟩,(R (R Z1499 u95 95) u125 125),Z2363,Z3661⟩,⟨(R (R Z750 u31 31) u47 47),Z1792,(R (R Z2642 u119 119) u123 123),Z3875⟩,⟨(R u82 Z999 82),Z2013,(R Z2885 u64 64),Z3965⟩⟩,⟨⟨⟨Z328,Z4095,Z328,Z328⟩,(R u18 Z1306 18),Z2235,Z3339⟩,⟨⟨Z569,Z4162,Z569,Z569⟩,(R u96 Z1539 96),(R u127 (R u111 Z2416 111) 127),Z3737⟩,⟨Z795,(R u98 Z1837 98),Z2693,Z3908⟩,⟨Z1059,Z2052,Z2958,Z3982⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3994,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1070,Z2057,Z2965⟩,⟨⟨Z334,Z4101,Z334,Z334⟩,(R u82 Z1325 82),Z2252,Z3399⟩,⟨⟨Z592,Z4167,Z592,Z592⟩,Z1546,(R u127 (R u111 Z2425 111) 127),Z3758⟩,⟨(R u96 Z813 96),Z1854,(R u55 Z2703 55),Z3913⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4014,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1150 u31 31),Z2106,Z3004⟩,⟨⟨Z402,Z4117,Z402,Z402⟩,(R u91 Z1424 91),Z2276,Z3491⟩,⟨Z634,(R u98 (R u65 Z1694 65) 98),(R u111 Z2470 111),Z3817⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1916 34),Z2781,Z3931⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4033,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u96 Z1216 96),(R u98 Z2158 98),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨(R u65 Z452 65),Z4133,(R u65 Z452 65),(R u65 Z452 65)⟩,(R (R Z1469 u31 31) u61 61),Z2333,Z3620⟩,⟨Z713,Z1754,(R u98 (R u82 Z2586 82) 98),Z3858⟩,⟨(R u91 Z952 91),(R u55 Z1970 55),(R u63 (R u55 Z2817 55) 63),Z3952⟩⟩,⟨⟨⟨Z302,Z4080,Z302,Z302⟩,(R u91 Z1265 91),Z2211,(R (R Z3227 u125 125) u128 128)⟩,⟨⟨(R u91 Z541 91),Z4151,(R u91 Z541 91),(R u91 Z541 91)⟩,Z1520,Z2370,Z3690⟩,⟨(R Z771 u95 95),(R u34 Z1800 34),Z2664,Z3895⟩,⟨(R u82 Z1011 82),Z2025,(R (R Z2909 u119 119) u128 128),Z3971⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3998,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 Z1081 18),Z2064,Z2977⟩,⟨⟨Z347,Z4105,Z347,Z347⟩,Z1337,Z2257,Z3439⟩,⟨Z612,(R u96 Z1649 96),Z2435,Z3762⟩,⟨Z818,Z1875,Z2733,Z3917⟩⟩,⟨⟨⟨Z158,Z4021,Z158,Z158⟩,(R Z1176 u95 95),Z2117,Z3013⟩,⟨⟨(R u1 Z420 1),Z4121,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u91 Z1428 91),(R (R Z2300 u47 47) u61 61),Z3524⟩,⟨Z652,(R u98 Z1730 98),Z2499,Z3829⟩,⟨(R u82 Z903 82),(R u98 Z1932 98),Z2788,Z3936⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4054,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u96 Z1223 96),Z2179,Z3177⟩,⟨⟨(R Z484 u2 2),Z4137,(R Z484 u2 2),(R Z484 u2 2)⟩,Z1478,Z2341,Z3637⟩,⟨Z722,Z1769,(R u55 Z2600 55),Z3862⟩,⟨Z962,(R u111 Z1986 111),(R u63 (R u55 Z2824 55) 63),Z3957⟩⟩,⟨⟨⟨Z308,Z4084,Z308,Z308⟩,(R u91 Z1277 91),Z2224,Z3323⟩,⟨⟨(R u91 Z548 91),Z4155,(R u91 Z548 91),(R u91 Z548 91)⟩,(R u96 Z1530 96),Z2376,Z3716⟩,⟨Z781,(R u34 Z1811 34),Z2679,Z3899⟩,⟨Z1037,Z2031,(R (R Z2933 u59 59) u61 61),Z3975⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4005,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u82 Z1107 82),Z2076,Z2991⟩,⟨⟨Z353,Z4109,Z353,Z353⟩,(R (R (R u91 Z1389 91) u95 95) u123 123),Z2262,Z3458⟩,⟨Z616,(R (R u96 (R Z1657 u95 95) 96) u128 128),(R (R Z2459 u47 47) u64 64),Z3767⟩,⟨(R u96 Z823 96),Z1894,(R (R Z2748 u119 119) u125 125),Z3921⟩⟩,⟨⟨⟨Z194,Z4025,Z194,Z194⟩,(R (R Z1181 u95 95) u119 119),(R u34 Z2131 34),Z3071⟩,⟨⟨(R u65 Z434 65),Z4125,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u96 Z1433 96),Z2307,Z3559⟩,⟨Z664,(R u98 Z1736 98),Z2538,Z3837⟩,⟨(R u82 Z910 82),(R u98 Z1942 98),Z2795,Z3940⟩⟩,⟨⟨⟨Z244,Z4058,Z244,Z244⟩,Z1227,(R (R Z2196 u47 47) u59 59),(R (R Z3201 u61 61) u64 64)⟩,⟨⟨(R Z510 u66 66),Z4141,(R Z510 u66 66),(R Z510 u66 66)⟩,(R (R Z1495 u95 95) u125 125),Z2356,Z3644⟩,⟨(R (R Z747 u31 31) u47 47),Z1782,Z2630,Z3868⟩,⟨(R u18 Z985 18),(R u111 Z1999 111),(R u55 Z2860 55),Z3961⟩⟩,⟨⟨⟨Z317,Z4092,Z317,Z317⟩,(R u18 Z1297 18),Z2230,Z3333⟩,⟨⟨(R u91 Z558 91),Z4159,(R u91 Z558 91),(R u91 Z558 91)⟩,Z1535,Z2381,Z3724⟩,⟨Z788,(R u98 Z1828 98),Z2690,Z3905⟩,⟨Z1053,Z2045,Z2946,Z3979⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z4009,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1120 82),Z2089,Z2997⟩,⟨⟨Z388,Z4113,Z388,Z388⟩,Z1394,Z2268,Z3465⟩,⟨Z625,(R u34 (R u1 Z1668 1) 34),(R u111 Z2463 111),Z3799⟩,⟨(R u18 (R u1 Z840 1) 18),Z1905,Z2755,Z3927⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4029,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1211,(R u98 Z2151 98),(R (R Z3096 u59 59) u64 64)⟩,⟨⟨(R u65 Z446 65),Z4129,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u96 Z1439 96),Z2329,Z3591⟩,⟨Z695,(R u98 Z1742 98),(R u34 (R u18 Z2560 18) 34),Z3847⟩,⟨Z917,Z1958,(R u63 (R u55 Z2808 55) 63),Z3948⟩⟩,⟨⟨⟨Z275,Z4062,Z275,Z275⟩,(R Z1256 u27 27),(R u111 Z2203 111),Z3223⟩,⟨⟨Z519,Z4146,Z519,Z519⟩,Z1500,Z2365,Z3670⟩,⟨(R u111 Z754 111),Z1794,(R (R Z2645 u119 119) u123 123),Z3876⟩,⟨(R u82 Z1000 82),Z2016,Z2897,Z3967⟩⟩,⟨⟨⟨Z329,Z4096,Z329,Z329⟩,(R u82 Z1316 82),Z2236,Z3341⟩,⟨⟨Z571,Z4163,Z571,Z571⟩,(R u96 Z1540 96),(R u127 (R u111 Z2418 111) 127),Z3739⟩,⟨(R u96 Z806 96),(R u98 Z1839 98),Z2696,Z3909⟩,⟨Z1063,Z2053,(R (R Z2959 u123 123) u125 125),Z3985⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
