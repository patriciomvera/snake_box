import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s2404526 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 3482023) (lf 141838208024582) (lf 141838208024582)) (lf 129205167022219) (lf 53331750412361) (lf 132507192107241)) (node (node (lf 13892706439) (lf 1277980) (lf 13892706439) (lf 13892706439)) (lf 63225475784723) (lf 53332287348809) (lf 16577880279)) (node (node (lf 1253401) (lf 131956831289446) (lf 1253401) (lf 1253401)) (lf 101717107875993) (lf 106390194929471084095537232) (lf 1056863)) (node (lf 15100813465) (lf 113812943986823) (lf 109412288176133265261609034) (lf 3277113))) (node (node (node (lf 13355901063) (lf 3408249) (lf 13355901063) (lf 13355901063)) (lf 12685025453) (lf 132506252353743) (lf 64329148555347)) (node (node (lf 114909770817673) (lf 102266795671606) (lf 114909770817673) (lf 114909770817673)) (lf 1482805) (lf 136903762043081) (lf 136905641238745)) (node (lf 10537361555) (lf 103916399648923) (lf 133606435250403) (lf 8658034801)) (node (lf 30239724199943) (lf 5973352521) (lf 1941613) (lf 3162443))) (node (node (node (lf 11476770955) (lf 3473791) (lf 11476770955) (lf 11476770955)) (lf 131403519221927) (lf 63227757748243) (lf 1108019665061036210)) (node (node (lf 12013723795) (lf 133053390143546) (lf 12013723795) (lf 12013723795)) (lf 34638441930803) (lf 16779018394) (lf 16980599027)) (node (lf 51131384569883) (lf 68723570810909) (lf 135805189808295) (lf 3162395)) (node (lf 1035927981128999046) (lf 1679437) (lf 139104396091565) (lf 3318163))) (node (node (node (lf 43433863536651) (lf 138548129792016) (lf 43433863536651) (lf 43433863536651)) (lf 62125695688721) (lf 48934106488855) (lf 136905641320629)) (node (node (lf 100615582834835) (lf 131955220676686) (lf 100615582834835) (lf 100615582834835)) (lf 1107986675685277862) (lf 15101304989) (lf 114852675792889672658419772)) (node (lf 87971266216078) (lf 696397) (lf 13282196226605859799080) (lf 3359023)) (node (lf 1400875) (lf 43435743043599) (lf 16175194347) (lf 3539303)))) (node (node (node (node (lf 9799024774) (lf 3391859) (lf 9799024774) (lf 9799024774)) (lf 1053944578930204810) (lf 62127843434513) (lf 132507057856721)) (node (node (lf 1187857) (lf 128653330300956) (lf 1187857) (lf 1187857)) (lf 11289668611578937106450) (lf 66526426882073) (lf 16577650871)) (node (node (lf 101715631349897) (lf 131957099724906) (lf 101715631349897) (lf 101715631349897)) (lf 136901614182553) (lf 106390194929469984315408416) (lf 1007679)) (node (lf 123705863905425) (lf 118211393151111) (lf 131407546245347) (lf 3473723))) (node (node (node (lf 92919001391241) (lf 3506553) (lf 92919001391241) (lf 92919001391241)) (lf 15906349229) (lf 123709085556881) (lf 63228563054643)) (node (node (lf 7674638256168252850316) (lf 123157516910646) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 93091568025198314593337364) (lf 123709622493337) (lf 1121531563521933528)) (node (lf 10537361547) (lf 138001260109995) (lf 1892455) (lf 3187075)) (node (lf 10846928735012546469894) (lf 14564270279) (lf 68726792478797) (lf 3440975))) (node (node (node (lf 765696608578928779) (lf 85771570872336) (lf 765696608578928779) (lf 765696608578928779)) (lf 131403384971407) (lf 7852433491) (lf 68727597867123)) (node (node (lf 29138736029715) (lf 1753174) (lf 29138736029715) (lf 29138736029715)) (lf 11437260579666835947542) (lf 1810525) (lf 16846315755)) (node (lf 88521223397517) (lf 139100906021037) (lf 9076870068535266164902) (lf 3244321)) (node (lf 7046766631) (lf 6241787981) (lf 1135039063399170220) (lf 3473761))) (node (node (node (lf 96216999387275) (lf 1245208) (lf 96216999387275) (lf 96216999387275)) (lf 97318524493969) (lf 12617996333166656897046) (lf 139104933028053)) (node (node (lf 14429659287) (lf 123159664394326) (lf 14429659287) (lf 14429659287)) (lf 1515577) (lf 14832738461) (lf 139105067180253)) (node (lf 10738647182) (lf 1745101) (lf 136904835915977) (lf 3506479)) (node (lf 32438747488267) (lf 100949364644899552838074382) (lf 16040943847) (lf 3391851)))) (node (node (node (node (lf 4764852231) (lf 3539315) (lf 4764852231) (lf 4764852231)) (lf 4094042157) (lf 62128917192777) (lf 1085498367919587536)) (node (node (lf 44533509398543) (lf 113261375242286) (lf 44533509398543) (lf 44533509398543)) (lf 133602945179827) (lf 53332287234073) (lf 66528306077753)) (node (node (lf 7969714099905612644488) (lf 133057014022256) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1531963) (lf 123709823844512) (lf 14093889000143992897598)) (node (lf 1417385) (lf 963883583378350214) (lf 131407411962027) (lf 3547567))) (node (node (node (lf 900812294652559497) (lf 3375485) (lf 900812294652559497) (lf 900812294652559497)) (lf 91277957943850287122169894) (lf 132505178546321) (lf 13651140116928103333938)) (node (node (lf 3422740499) (lf 136351656640566) (lf 3422740499) (lf 3422740499)) (lf 16443154611) (lf 136904298930329) (lf 1121530463204868280)) (node (lf 12550627467) (lf 1126003273486385306) (lf 13208364209916567371846) (lf 3350935)) (node (lf 127005875314855) (lf 15638077641) (lf 13429788191944845393964) (lf 3162451))) (node (node (node (lf 918828892453707914) (lf 1179664) (lf 918828892453707914) (lf 918828892453707914)) (lf 1071953480082866318) (lf 16443449557) (lf 68727329415221)) (node (node (lf 954862087250813074) (lf 1966192) (lf 954862087250813074) (lf 954862087250813074)) (lf 101717107957911) (lf 68725987057693) (lf 16846250171)) (node (lf 6936696433977169445004) (lf 851282596235411612) (lf 62129454243913) (lf 3227941)) (node (lf 11879653543) (lf 15906513101) (lf 7584211023) (lf 3162467))) (node (node (node (lf 113809185431687) (lf 126454038577176) (lf 113809185431687) (lf 113809185431687)) (lf 132503030800529) (lf 135254427492550) (lf 1117027414004367540)) (node (node (lf 12282159251) (lf 138552827412566) (lf 12282159251) (lf 12282159251)) (lf 66524279136297) (lf 139103322218701) (lf 139104127525053)) (node (lf 53328528777241) (lf 56630151028807) (lf 1080992019110232232) (lf 3424565)) (node (lf 10994736874783114616842) (lf 114363102445710) (lf 16040911023) (lf 3178861)))) (node (node (node (node (lf 10134610055) (lf 3309941) (lf 10134610055) (lf 10134610055)) (lf 11879686315) (lf 114912858316945) (lf 1085498367650955440)) (node (node (lf 97317584773263) (lf 128654538260526) (lf 97317584773263) (lf 97317584773263)) (lf 133603213598867) (lf 119311441764505) (lf 13872528070710125199416)) (node (node (lf 1269787) (lf 138554706460786) (lf 1269787) (lf 1269787)) (lf 94905178124558541550600218) (lf 63229100089443) (lf 16779231470)) (node (lf 1368103) (lf 1646665) (lf 1071986469458690218) (lf 3260741))) (node (node (node (lf 2885902347) (lf 3359103) (lf 2885902347) (lf 2885902347)) (lf 97318524510375) (lf 8855446076609772716176) (lf 138005018599603)) (node (node (lf 10134659219) (lf 123157785346106) (lf 10134659219) (lf 10134659219)) (lf 12685058197) (lf 9150593986187708924056) (lf 8389615675)) (node (lf 12550627467) (lf 68723570860085) (lf 135805324288167) (lf 3547567)) (node (lf 127005875298439) (lf 8560262142083443769480) (lf 132507057873069) (lf 3424599))) (node (node (node (lf 43431850270731) (lf 128652524994576) (lf 43431850270731) (lf 43431850270731)) (lf 26941189365777) (lf 1098999269854716052) (lf 13724936101522781667380)) (node (node (lf 47832447000599) (lf 117661569302606) (lf 47832447000599) (lf 47832447000599)) (lf 135802102669463) (lf 12839492372788570325020) (lf 68727329366077)) (node (lf 10805797015) (lf 1135011022027194524) (lf 66528037642313) (lf 3211559)) (node (lf 12416589993) (lf 1062970472298815628) (lf 7449960495) (lf 3408231))) (node (node (node (lf 11745222795) (lf 136349643374616) (lf 11745222795) (lf 11745222795)) (lf 32439284441139) (lf 135254360244374) (lf 16712130791)) (node (node (lf 14429642887) (lf 133055940280416) (lf 14429642887) (lf 14429642887)) (lf 11511025036863824265240) (lf 6510338127) (lf 1139548160517701820)) (node (lf 10805813401) (lf 56630687883271) (lf 59930565173323) (lf 3473719)) (node (lf 129205167038635) (lf 1712209) (lf 111225898279995991999184976) (lf 3375473))))) (node (node (node (node (node (lf 1138823) (lf 3506545) (lf 1138823) (lf 1138823)) (lf 837765199746654346) (lf 44535523123217) (lf 132507192107185)) (node (node (lf 113811198697607) (lf 113260167282716) (lf 113811198697607) (lf 113811198697607)) (lf 32439284424723) (lf 66526963769431) (lf 16577880247)) (node (node (lf 31337759301641) (lf 133056342933606) (lf 31337759301641) (lf 31337759301641)) (lf 136901614297257) (lf 106390194929471084095537184) (lf 1056831)) (node (lf 15100813457) (lf 127008023060679) (lf 109412288176133265261609002) (lf 3359035))) (node (node (node (lf 13356032135) (lf 3424633) (lf 13356032135) (lf 13356032135)) (lf 11879686285) (lf 123709085573265) (lf 64329148555315)) (node (node (lf 114910844690577) (lf 1490998) (lf 114910844690577) (lf 114910844690577)) (lf 7852171315) (lf 119311441666201) (lf 136905641238713)) (node (lf 10537361547) (lf 103916399583387) (lf 15705358563) (lf 8658034785)) (node (lf 56628540203047) (lf 7047094345) (lf 68727060930667) (lf 3342667))) (node (node (node (lf 10403045515) (lf 3506559) (lf 10403045515) (lf 10403045515)) (lf 131403519221903) (lf 1522279351851835410) (lf 1126034063570518194)) (node (node (lf 12013756563) (lf 136351925076026) (lf 12013756563) (lf 12013756563)) (lf 31339772796967) (lf 16779018394) (lf 16980599019)) (node (lf 51131384602653) (lf 68723570745373) (lf 9076870068535266394310) (lf 3490077)) (node (lf 1035927981531652230) (lf 5436448843) (lf 132507057627309) (lf 3375457))) (node (node (node (lf 43433863536647) (lf 85772107743256) (lf 43433863536647) (lf 43433863536647)) (lf 62125695639569) (lf 52232641470535) (lf 139104664576213)) (node (node (lf 118207768879251) (lf 133054732320846) (lf 118207768879251) (lf 118207768879251)) (lf 1107986675685277846) (lf 16980353237) (lf 114852675792889672658288700)) (node (lf 87971266216078) (lf 178126521466952) (lf 136905372803303) (lf 3408175)) (node (lf 32438747504683) (lf 100949364644900102929465414) (lf 16175194343) (lf 3211625)))) (node (node (node (node (lf 1105927) (lf 3424627) (lf 1105927) (lf 1105927)) (lf 1417261) (lf 62128917192781) (lf 132507057856689)) (node (node (lf 44531361898509) (lf 136349911810076) (lf 44531361898509) (lf 44531361898509)) (lf 11289920813158069854226) (lf 66526963769429) (lf 9150697582724241866934)) (node (node (lf 119307817394313) (lf 133056611369066) (lf 119307817394313) (lf 119307817394313)) (lf 833265998702641304) (lf 123709890961569) (lf 909407)) (node (lf 1008894837687255184) (lf 127007486173319) (lf 138004616012003) (lf 3506491))) (node (node (node (lf 756688309946753158) (lf 3539321) (lf 756688309946753158) (lf 756688309946753158)) (lf 1433647) (lf 132505178579089) (lf 13651140117479000129618)) (node (node (lf 7674638256168252850312) (lf 126456051843126) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12416622771) (lf 136903762026649) (lf 1121531563521933496)) (node (lf 12550643867) (lf 846779546229620890) (lf 57731273482311) (lf 3195139)) (node (lf 100617059377319) (lf 15638012103) (lf 68726792478765) (lf 3457359))) (node (node (node (lf 15944059559947) (lf 95667175669776) (lf 15944059559947) (lf 15944059559947)) (lf 131403384938639) (lf 6241853525) (lf 66528306159701)) (node (node (lf 29139004497941) (lf 1835104) (lf 29139004497941) (lf 29139004497941)) (lf 11437260579666835849238) (lf 68725987057749) (lf 2056435)) (node (lf 121506572230805) (lf 139100906021021) (lf 9076870067985174806694) (lf 3293473)) (node (lf 3825606697) (lf 7315529805) (lf 1957999) (lf 3490145))) (node (node (node (lf 113809185431691) (lf 113259898847256) (lf 113809185431691) (lf 113809185431691)) (lf 132503030849705) (lf 12617996333166656798742) (lf 139104933028021)) (node (node (lf 100615582834823) (lf 126458199326806) (lf 100615582834823) (lf 100615582834823)) (lf 31339772813337) (lf 16980353181) (lf 139104664527069)) (node (lf 10335993998) (lf 14228750536) (lf 136904835915945) (lf 3522863)) (node (lf 58827831894059) (lf 131405666967751) (lf 16040943823) (lf 3441003)))) (node (node (node (node (lf 9597689991) (lf 3178869) (lf 9597689991) (lf 9597689991)) (lf 7315267629) (lf 62128917192721) (lf 1085498367919587504)) (node (node (lf 44533509529617) (lf 117659421818926) (lf 44533509529617) (lf 44533509529617)) (lf 102816619585683) (lf 66526963769369) (lf 66528305946681)) (node (node (lf 7969822190145161576596) (lf 136355548954736) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 32439015923739) (lf 123709823778976) (lf 2056439)) (node (lf 1482921) (lf 1035941177416278150) (lf 138004481728683) (lf 3178821))) (node (node (node (lf 1812062219) (lf 3391869) (lf 1812062219) (lf 1812062219)) (lf 91277957943850287122169870) (lf 132506252353681) (lf 135806129692899)) (node (node (lf 5570224147) (lf 1523770) (lf 5570224147) (lf 5570224147)) (lf 12685090997) (lf 136903761928345) (lf 2056315)) (node (lf 1269899) (lf 1126002723126591642) (lf 13208364209916567371814) (lf 3416479)) (node (lf 100617059360903) (lf 15638143177) (lf 13429788193594314162220) (lf 3342675))) (node (node (node (lf 918828892453732493) (lf 113259361976336) (lf 918828892453732493) (lf 918828892453732493)) (lf 1071953480082833550) (lf 16443482325) (lf 68727597867093)) (node (node (lf 954862087519248530) (lf 1982578) (lf 954862087519248530) (lf 954862087519248530)) (lf 135802102669491) (lf 68725718556701) (lf 2056379)) (node (lf 8117288054694580748428) (lf 1135011022429913260) (lf 62129454243881) (lf 3260709)) (node (lf 12416524455) (lf 14027432077) (lf 7584210991) (lf 3309923))) (node (node (node (lf 11745239183) (lf 128653061865496) (lf 11745239183) (lf 11745239183)) (lf 797232803100295312) (lf 118761685827734) (lf 1135041812513849524)) (node (node (lf 14429642899) (lf 126458870415456) (lf 14429642899) (lf 14429642899)) (lf 66524279136281) (lf 123709890863261) (lf 1139548161054703836)) (node (lf 53328528777233) (lf 56630687948871) (lf 1117020816129196200) (lf 3359031)) (node (lf 102816082665643) (lf 130855844044942) (lf 16040714415) (lf 3244397)))) (node (node (node (node (lf 11208351879) (lf 3342709) (lf 11208351879) (lf 11208351879)) (lf 12684992683) (lf 123709085573321) (lf 1085497268139327664)) (node (node (lf 97317584773261) (lf 131953073193006) (lf 97317584773261) (lf 97317584773261)) (lf 837769598330101906) (lf 123709622509769) (lf 13872528070710125068344)) (node (node (lf 32437539397651) (lf 138555109113976) (lf 32437539397651) (lf 32437539397651)) (lf 94905178115550791936065562) (lf 194620672491619) (lf 8658067577)) (node (lf 30239724216359) (lf 5436416071) (lf 1126030764565946538) (lf 3293509))) (node (node (node (lf 5033385995) (lf 3383707) (lf 5033385995) (lf 5033385995)) (lf 97318524510351) (lf 63227757764691) (lf 1126035163149394146)) (node (node (lf 10403094675) (lf 126456320278586) (lf 10403094675) (lf 10403094675)) (lf 16443220149) (lf 16846135451) (lf 8255332459)) (node (lf 1286173) (lf 33539064438813) (lf 128108608413863) (lf 3383707)) (node (lf 819750800968704134) (lf 58829174317131) (lf 139104127639757) (lf 3473751))) (node (node (node (lf 25839664226311) (lf 131951059927056) (lf 25839664226311) (lf 25839664226311)) (lf 62125695688749) (lf 1761367) (lf 13724936103172250435636)) (node (node (lf 47832446984211) (lf 123159127523406) (lf 47832446984211) (lf 47832446984211)) (lf 100617327796375) (lf 15101305045) (lf 68727329235005)) (node (lf 10805797007) (lf 4228341815) (lf 66528037642281) (lf 3326247)) (node (lf 15637815465) (lf 1695823) (lf 7449927759) (lf 3424615))) (node (node (node (lf 13892706443) (lf 138548666662936) (lf 13892706443) (lf 13892706443)) (lf 63225610018867) (lf 1777753) (lf 16712130775)) (node (node (lf 14429905047) (lf 136354475212896) (lf 14429905047) (lf 14429905047)) (lf 11511308765289616048152) (lf 6376054863) (lf 1139544861982818492)) (node (lf 10805813393) (lf 12027664488512367419398) (lf 59930564976683) (lf 3506487)) (node (lf 102816082649227) (lf 53331750412365) (lf 111225898279995991999184944) (lf 3408241))))) (node (node (node (node (node (lf 1204359) (lf 3539313) (lf 1204359) (lf 1204359)) (lf 1053944579064430763) (lf 62128917192783) (lf 132507192074449)) (node (node (lf 13892968591) (lf 117658213859356) (lf 13892968591) (lf 13892968591)) (lf 63225878470707) (lf 53332287348761) (lf 16577781975)) (node (node (lf 101715631349911) (lf 136354877866086) (lf 101715631349911) (lf 101715631349911)) (lf 136901614297241) (lf 106390194929471084095471648) (lf 1007727)) (node (lf 123705863938201) (lf 118210990497927) (lf 109412288176133265261412394) (lf 3391803))) (node (node (node (lf 7305658333200028598407) (lf 3449251) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 15906250925) (lf 132505178595473) (lf 64329148424243)) (node (node (lf 6493974569610265067656) (lf 113261912113206) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 4094107701) (lf 136903762043033) (lf 136905641107641)) (node (lf 1286299) (lf 138001394393259) (lf 16242229475) (lf 8657969249)) (node (lf 56628003266567) (lf 7047159881) (lf 62129722712141) (lf 3359055))) (node (node (node (lf 11476787339) (lf 3539327) (lf 11476787339) (lf 11476787339)) (lf 96218744414351) (lf 1744981) (lf 1126035163082145970)) (node (node (lf 801725406134829203) (lf 138550948364346) (lf 801725406134829203) (lf 801725406134829203)) (lf 31339772796951) (lf 16779018394) (lf 2072827)) (node (lf 85837127663781805736280084) (lf 139100906021045) (lf 9076870068535266394278) (lf 3178785)) (node (lf 1384489) (lf 6241755211) (lf 1080994218401956012) (lf 3408225))) (node (node (node (lf 9961593089371192508422) (lf 100065759117336) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 97318524526737) (lf 47834326425623) (lf 139104664576181)) (node (node (lf 10268893319) (lf 136353267253326) (lf 10268893319) (lf 10268893319)) (lf 1107986675685179542) (lf 14832803997) (lf 114852675792889672121417788)) (node (lf 10738679958) (lf 1679561) (lf 132506789404873) (lf 3440943)) (node (lf 58827026571307) (lf 100949364644900102929465358) (lf 16175194319) (lf 3309929)))) (node (node (node (node (lf 1543626759) (lf 3473779) (lf 1543626759) (lf 1543626759)) (lf 4094009387) (lf 53331750395921) (lf 132507057660081)) (node (node (lf 26940249612303) (lf 138548935098396) (lf 26940249612303) (lf 26940249612303)) (lf 102816619602099) (lf 53332287332377) (lf 2039929)) (node (node (lf 119309428072601) (lf 136355146301546) (lf 119309428072601) (lf 119309428072601)) (lf 1116994424628740264) (lf 123709890896033) (lf 909375)) (node (lf 434217) (lf 127008023044231) (lf 130307900334251) (lf 3522875))) (node (node (node (lf 900812294115631238) (lf 3187075) (lf 900812294115631238) (lf 900812294115631238)) (lf 26941189316623) (lf 132506252353737) (lf 13651140117479000129586)) (node (node (lf 7674638256168252833928) (lf 128655075131446) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12685058227) (lf 136904298930377) (lf 1121531563521802424)) (node (lf 12550627475) (lf 1126003273486450858) (lf 57731273482279) (lf 3293443)) (node (lf 127005338443943) (lf 13490512009) (lf 68727060930637) (lf 3490127))) (node (node (node (lf 24740957921293) (lf 100065222246416) (lf 24740957921293) (lf 24740957921293)) (lf 792729753094504590) (lf 7852499029) (lf 66528306159669)) (node (node (lf 117108257235091) (lf 1884262) (lf 117108257235091) (lf 117108257235091)) (lf 11437260579116744491030) (lf 53332555767837) (lf 16846315707)) (node (lf 121506840682637) (lf 139100905971869) (lf 1908841) (lf 3178789)) (node (lf 7046832169) (lf 7315628109) (lf 7584211051) (lf 3514795))) (node (node (node (lf 9731956871) (lf 117657945423896) (lf 9731956871) (lf 9731956871)) (lf 132503030849681) (lf 12617996332616565440534) (lf 136905641074869)) (node (node (lf 118207768879239) (lf 133055269191766) (lf 118207768879239) (lf 118207768879239)) (lf 66524279136309) (lf 139103322218709) (lf 139104664527037)) (node (lf 1318945) (lf 1630279) (lf 136905372803273) (lf 3162419)) (node (lf 58827026554891) (lf 114912858267791) (lf 16040943791) (lf 3457387)))) (node (node (node (node (lf 11208302727) (lf 3195253) (lf 11208302727) (lf 11208302727)) (lf 7315365933) (lf 123709085573325) (lf 8892402629997261095088)) (node (node (lf 82209907356971112272592904) (lf 123156980039726) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 133603213631667) (lf 123709622509781) (lf 66527500640313)) (node (node (lf 7969822186296669536392) (lf 138554572243056) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 94905178124558541550665770) (lf 123709555343520) (lf 2056431)) (node (lf 1482925) (lf 1035945575462789254) (lf 1126030764565946594) (lf 3195205))) (node (node (node (lf 2885804043) (lf 3416479) (lf 2885804043) (lf 2885804043)) (lf 91277957943850287122137102) (lf 8265082710607389065360) (lf 138005152948451)) (node (node (lf 5570256915) (lf 113262180548666) (lf 5570256915) (lf 5570256915)) (lf 12416622741) (lf 9150593986187843240136) (lf 8389615731)) (node (lf 1532059) (lf 1548349) (lf 13208364209916567142438) (lf 3449251)) (node (lf 127005875364007) (lf 14564270217) (lf 139104396091627) (lf 3359063))) (node (node (node (lf 1171471) (lf 123154966773776) (lf 1171471) (lf 1171471)) (lf 1071952929991475342) (lf 14832803989) (lf 68727597867061)) (node (node (lf 1237015) (lf 2031736) (lf 1237015) (lf 1237015)) (lf 101717107859607) (lf 68725718491165) (lf 2072701)) (node (lf 8117414157133615939724) (lf 1135011022429913244) (lf 66527500755017) (lf 3309861)) (node (lf 11342766217) (lf 15906611405) (lf 7449960551) (lf 3342691))) (node (node (node (lf 13892722831) (lf 131951596797976) (lf 13892722831) (lf 13892722831)) (lf 1080961228892078224) (lf 135254427492502) (lf 1135043461982617780)) (node (node (lf 118209782145171) (lf 128657893703776) (lf 118209782145171) (lf 118209782145171)) (lf 66524279119897) (lf 139103322218653) (lf 1139548161054703804)) (node (lf 53328528744465) (lf 47834057990151) (lf 1117024664621220008) (lf 3408183)) (node (lf 96218878664843) (lf 1071971074416623758) (lf 1974385) (lf 3342701)))) (node (node (node (node (lf 13355835527) (lf 3252619) (lf 13355835527) (lf 13355835527)) (lf 11611234445) (lf 132505178595529) (lf 1990771)) (node (node (lf 114909770817677) (lf 133052584837166) (lf 114909770817677) (lf 114909770817677)) (lf 1089971177462849682) (lf 136904298930391) (lf 13872528070709319761976)) (node (lf 32437539397643) (lf 94905178124557991190806554) (lf 194621209362531) (lf 8658067569)) (node (lf 56628003282983) (lf 5973286983) (lf 1126029664987136170) (lf 3342661))) (node (node (node (lf 9597722763) (lf 3408255) (lf 9597722763) (lf 9597722763)) (lf 131403519221931) (lf 47834460741651) (lf 9224480056519836844210)) (node (node (lf 12013707411) (lf 128655343566906) (lf 12013707411) (lf 12013707411)) (lf 9002857885867424759956) (lf 2048220) (lf 8255332411)) (node (lf 33537319477275) (lf 68723570860077) (lf 131407143526567) (lf 3211535)) (node (lf 1035927981531660455) (lf 58829174300683) (lf 139104127639725) (lf 3490135))) (node (node (node (lf 43431850270727) (lf 133050571571216) (lf 43431850270727) (lf 43431850270727)) (lf 26941189333009) (lf 48934106587207) (lf 139104933028083)) (node (node (lf 47832446984199) (lf 126457662455886) (lf 47832446984199) (lf 47832446984199)) (lf 135801968320663) (lf 15101305037) (lf 68726792364093)) (node (lf 10805764239) (lf 4228341807) (lf 13282160193960348811304) (lf 3244331)) (node (lf 15637881001) (lf 44535523139655) (lf 7449927727) (lf 3457383))) (node (node (node (lf 113811198697611) (lf 95667980976156) (lf 113811198697611) (lf 113811198697611)) (lf 32439150206995) (lf 53332287348821) (lf 16712130743)) (node (node (lf 118209782145159) (lf 138553498501216) (lf 118209782145159) (lf 118209782145159)) (lf 101717107974297) (lf 1843297) (lf 1056891)) (node (lf 15100813469) (lf 118211393167559) (lf 67627146567723) (lf 3522871)) (node (lf 129205167055019) (lf 62127843434573) (lf 111225898279995991998988336) (lf 3441009))))) (node (node (node (node (node (lf 1204363) (lf 3359091) (lf 1204363) (lf 1204363)) (lf 1053937981860438154) (lf 53331750412305) (lf 132507192074417)) (node (node (lf 7600842263877932630150) (lf 126454307012636) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 63225878437907) (lf 48934106505241) (lf 16577781943)) (node (node (lf 101715631349909) (lf 138553901154406) (lf 101715631349909) (lf 101715631349909)) (lf 136901614280857) (lf 106390194929471083827036192) (lf 1007711)) (node (lf 123705863938193) (lf 127008023109831) (lf 109412288176132714901618730) (lf 3440955))) (node (node (node (lf 84122371432583) (lf 3473785) (lf 84122371432583) (lf 84122371432583)) (lf 12684992653) (lf 132506252353741) (lf 67627683438675)) (node (node (lf 7674638247921714299016) (lf 117659958689846) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 7852204085) (lf 136904298930389) (lf 136904835801273)) (node (lf 10537361555) (lf 102816351084699) (lf 16242262243) (lf 3162371)) (node (lf 56628540137479) (lf 14027399367) (lf 62129722712109) (lf 3408207))) (node (node (node (lf 11476885643) (lf 83572547584016) (lf 11476885643) (lf 11476885643)) (lf 131403384971431) (lf 6241820755) (lf 2007157)) (node (node (lf 15944596496403) (lf 1687630) (lf 15944596496403) (lf 15944596496403)) (lf 11437260579666835947558) (lf 2048154) (lf 16980598971)) (node (lf 85837127663781805736280076) (lf 103916399599773) (lf 9076843046387410583718) (lf 3211553)) (node (lf 3825541159) (lf 7315497035) (lf 1135037413930401964) (lf 3440993))) (node (node (node (lf 9731956875) (lf 102264782405656) (lf 9731956875) (lf 9731956875)) (lf 132503030849709) (lf 12617996333166656897094) (lf 134706483601589)) (node (node (lf 12282175639) (lf 138552290541646) (lf 12282175639) (lf 12282175639)) (lf 1107986125593821334) (lf 16980353229) (lf 114852565098911132447113276)) (node (lf 10738679950) (lf 1745097) (lf 132506789404841) (lf 3457327)) (node (lf 58827831877675) (lf 100949364644900102929432590) (lf 16175194287) (lf 3342697)))) (node (node (node (node (lf 2617368583) (lf 3506547) (lf 2617368583) (lf 2617368583)) (lf 7315234859) (lf 62127843418129) (lf 132506789224625)) (node (node (lf 44532435656719) (lf 1425454) (lf 44532435656719) (lf 44532435656719)) (lf 100617462112403) (lf 66526963769417) (lf 66528306077785)) (node (node (lf 6789122479188201341064) (lf 138554169589866) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1116994424494424216) (lf 123709823844560) (lf 778303)) (node (lf 160532187676712) (lf 1035945575865450695) (lf 138004616011947) (lf 3350935))) (node (node (node (lf 900812294652502150) (lf 3219847) (lf 900812294652502150) (lf 900812294652502150)) (lf 34637770711055) (lf 123709085524113) (lf 13651140117478999998514)) (node (node (lf 1204243) (lf 133053121708086) (lf 1204243) (lf 1204243)) (lf 12148170901) (lf 123709622395033) (lf 1121531562716496056)) (node (lf 1269907) (lf 1126003273486450842) (lf 57731273252903) (lf 3326211)) (node (lf 100616656707719) (lf 14564335817) (lf 68727060930605) (lf 3539279))) (node (node (node (lf 774704907479523466) (lf 102264245534736) (lf 774704907479523466) (lf 774704907479523466)) (lf 1071953480082866342) (lf 14832836821) (lf 68727329415253)) (node (node (lf 954848893111279762) (lf 1917034) (lf 954848893111279762) (lf 954848893111279762)) (lf 101717107957927) (lf 68725987057741) (lf 2056427)) (node (lf 121508719763613) (lf 139100905906333) (lf 66528037642343) (lf 3195173)) (node (lf 7046897705) (lf 14832771277) (lf 7584211047) (lf 3539297))) (node (node (node (lf 96216999387271) (lf 123155503644696) (lf 96216999387271) (lf 96216999387271)) (lf 132503030833297) (lf 119311441649815) (lf 1135043461982863540)) (node (node (lf 118209782161559) (lf 136353804124246) (lf 118209782161559) (lf 118209782161559)) (lf 31339772715033) (lf 123709890928797) (lf 139104664395965)) (node (lf 18143888220177) (lf 47834058006599) (lf 136905372803241) (lf 3326259)) (node (lf 58827831861259) (lf 130855844044998) (lf 16040911055) (lf 3539307)))) (node (node (node (node (lf 13355786375) (lf 3277173) (lf 13355786375) (lf 13355786375)) (lf 90673421238059478307651596) (lf 132505178595533) (lf 1085498367919390896)) (node (node (lf 88520417992841) (lf 126455514972206) (lf 88520417992841) (lf 88520417992841)) (lf 133602945163411) (lf 136903762043093) (lf 13872528070710125199448)) (node (node (lf 7969822190145161576584) (lf 136355683172466) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 94905178124558541550665754) (lf 1859683) (lf 2023663)) (node (lf 12081004712) (lf 1035945575865442438) (lf 9224444023324234498218) (lf 3227973))) (node (node (node (lf 5033287691) (lf 3441021) (lf 5033287691) (lf 5033287691)) (lf 91277957943849737030778894) (lf 8855378520966094717072) (lf 138005152948403)) (node (node (lf 5570453523) (lf 117660227125306) (lf 5570453523) (lf 5570453523)) (lf 16443187381) (lf 8265118743802991411352) (lf 8389615723)) (node (lf 12550627475) (lf 33539064504349) (lf 13208364209366475784230) (lf 3482023)) (node (lf 127005338427527) (lf 15638012041) (lf 132507057873101) (lf 3408215))) (node (node (node (lf 25839664226315) (lf 126453501706256) (lf 25839664226315) (lf 25839664226315)) (lf 1450033) (lf 16443416725) (lf 13724918087124272185396)) (node (node (lf 47830433718279) (lf 2064508) (lf 47830433718279) (lf 47830433718279)) (lf 135802102669479) (lf 12839366271999003951132) (lf 68727329366109)) (node (lf 8117414155484147122316) (lf 1135011022429847708) (lf 66527500754985) (lf 3326245)) (node (lf 15637749927) (lf 14832738445) (lf 7449960527) (lf 3359079))) (node (node (node (lf 113811198713999) (lf 133051108442136) (lf 113811198713999) (lf 113811198713999)) (lf 1466419) (lf 1108004270018969750) (lf 16712130803)) (node (node (lf 12282159239) (lf 131956428636256) (lf 12282159239) (lf 12282159239)) (lf 66524279021593) (lf 6510338135) (lf 1139548161054572732)) (node (lf 1297054836503805968) (lf 56630151012359) (lf 1925227) (lf 3424567)) (node (lf 129204361732267) (lf 130855776862350) (lf 62129722695729) (lf 3285391)))) (node (node (node (node (lf 11208417415) (lf 3375481) (lf 11208417415) (lf 11208417415)) (lf 15906218155) (lf 114912858284177) (lf 67627817787491)) (node (node (lf 97317584773257) (lf 138550143057966) (lf 97317584773257) (lf 97317584773257)) (lf 1089973376486105234) (lf 123709622509721) (lf 136905775554745)) (node (lf 1270030489893355530) (lf 103916399648939) (lf 194621209395299) (lf 8658067553)) (node (lf 56628540153895) (lf 7047028807) (lf 1126030764498763946) (lf 3162439))) (node (node (node (lf 10403029131) (lf 3441023) (lf 10403029131) (lf 10403029131)) (lf 97318524477583) (lf 63227623530515) (lf 1126035163149394098)) (node (node (lf 10403111059) (lf 131953878499386) (lf 10403111059) (lf 10403111059)) (lf 1499191) (lf 1802394) (lf 8255266875)) (node (lf 51129505521691) (lf 68723570860061) (lf 135805190037703) (lf 3522833)) (node (lf 1035923583082487942) (lf 1486246156249423882) (lf 139104396091597) (lf 3244381))) (node (node (node (lf 43433863553039) (lf 136349106503696) (lf 43433863553039) (lf 43433863553039)) (lf 62125695688745) (lf 48934106587159) (lf 136905641320661)) (node (node (lf 10268893331) (lf 128656685744206) (lf 10268893331) (lf 10268893331)) (lf 828762948696850582) (lf 16980386013) (lf 114852675792889672658419804)) (node (lf 10403111055) (lf 4228309039) (lf 13282196222757367775272) (lf 3457325)) (node (lf 15637749897) (lf 44535523106831) (lf 7449731119) (lf 3506535))) (node (node (node (lf 11745222791) (lf 102265050841116) (lf 11745222791) (lf 11745222791)) (lf 63225878454323) (lf 48934106603545) (lf 16577880295)) (node (node (lf 7896026202252887867526) (lf 128658296356966) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 136901614297269) (lf 53332555735073) (lf 1056879)) (node (lf 10805780625) (lf 127007486189767) (lf 58830516477995) (lf 3211577)) (node (lf 129204361715851) (lf 44535523155985) (lf 111225898279995991730552880) (lf 3457393))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x24764288261111d 0x10142e884f907c5 0x173c2e888dc923f 0x248e1d7836a9243) (w 0x24961fb83a707e5 0x225a493c91d0bfd 0x226a44bc9010ba6 0x225e44b85cf0bba)) (q (w 0x1d92494c83b0fad 0x24b63ed892b904a 0x24be479854f11f5 0x21d2438c49310e1) (w 0x21d648988f70926 0x1f7434c8737104d 0x241443888f2904f 0x24c6412882290e3))) (q (q (w 0x24ce41188250ff9 0x14842a149358bfe 0x128e251836a926f 0x1f1a3b0c83b0ec1) (w 0x141c49cc823104a 0x1a5a49ec69b1277 0x20e4388493f8a9e 0x20ec40f49418e76)) (q (w 0x1cd4411869a9287 0x251e41d87c2928b 0x1f0c4a4c83b1071 0x2536283894b8e22) (w 0x14c44a7c929103d 0x25462e7854f127e 0x1f0c4a9c83b0f05 0x2404209885692ab)))) (q (q (q (w 0x255e39b87dc90af 0x252440f49598a6e 0x1dca4adc7111293 0x209c29949439286) (w 0x257617482e2904f 0x1fe24afc1d70ae9 0x258e41c89619076 0x106620c841f06d5)) (q (w 0x16c43cb881d0fe5 0x7f412a441f86c6 0x25960d182308b63 0x1fe249ac935127d) (w 0x210c38849678ec2 0x5a405f81669087 0x25ae072816892d3 0x25b620981750a0d))) (q (q (w 0x11d24b7c35d111d 0x25ce434897181d2 0x25d62e685d51201 0x249a4bbc12f0981) (w 0x7ac11949278a9e 0x25ee0c1816892f3 0x5aa3b6c82d0ed9 0x114431d497d81f6)) (q (w 0xeac29d857292ff 0x195419c86e09303 0xf4430949838e36 0x17ea4c2c7150c32) (w 0xba4c3c25f0ab6 0xebc23b402f802a 0x25843eb4989874e 0x2636155829a9317))))) (q (q (q (q (w 0x263e10d821f0de9 0x264646584df11ad 0x1e5a4c9c5b50c21 0x135c1b187bf103a) (w 0x26560da854489af 0x233433e85e30ac6 0x2354468888f1146 0x266632e863e932f)) (q (w 0x14524cdc5b50b29 0xd2c459499d895e 0x20d43e2499f91ae 0x108428a49a19066) (w 0x269634287189347 0x5924d3c0e902d1 0x2140b349a981d2 0x26b603c80089357))) (q (q (w 0x1f2a4d7c73b1061 0x20043d549b18f9a 0x26ce21685148f57 0x1da43d6c7cd0f59) (w 0x26d639a87768ed3 0x26de09381290011 0x1e724dcc8350f09 0x26ee3ab83630e62)) (q (w 0x13b44dec41b06d5 0x26fe288851509e2 0x26f24e0c38707dd 0x20fc38849bd89ba) (w 0x13c420a8512907f 0x26fc25784a906d6 0x13c4276836a9387 0x271627384c289e3)))) (q (q (q (w 0x126425149c78d8a 0x272634084708947 0x272e36284df0985 0x236a4e6c7370ecd) (w 0x224e7c00900f6 0x13dc46c89d180f6 0x13ec47449cf939e 0x273e4e789d389f2)) (q (w 0x225646d80851129 0x275646584f71191 0x13dc46c80851125 0x17cc4474895912a) (w 0xdaa4ecc8c713af 0x277646389db882a 0x4bc4efc1330011 0x278e34482e293c3))) (q (q (w 0x1b144f2c4df0979 0x1ee641287b893cf 0x20124f4c83b0f69 0x2102402c5ff0e72) (w 0x1d9e38887671002 0x1ce43b549eb846a 0x27be3dc87a893db 0xdaa4f8c1b505cd)) (q (w 0x27a43e149f389ce 0x27de41a883293eb 0x63c3bf882f0e9d 0x27ee26d836a93f3) (w 0x1b8a4fec07b02cd 0x1e4c1b149ff8d6a 0x174c2ee855c9403 0x63c39887569407)))))) (q (q (q (q (q (w 0x1d5e34187188e63 0x59a3dac7b508d5 0x4c44478a0580f2 0x22cc451800906be) (w 0x282606f8164940f 0x22cc5038a0b825a 0x283632e86ac940f 0x283e4598a0b0011)) (q (w 0x22da508c13502d5 0x2242509c8b909ee 0x59a50ac07b00f2 0x5aa50bc16b020a) (w 0x286e0988a1980f2 0x223a4e8c9d1118d 0x228c0428a1d86be 0x4b40044a1f918e))) (q (q (w 0x166a511c1311443 0x5aa512c6d103fa 0x26e43ba4a27810a 0x165a514c2cd062e) (w 0x1b1438c4a2b8a42 0x28be0978164945b 0x1e92518c12f0011 0xf9c3e18a339076)) (q (w 0x28de38d88d4946b 0x1aa251cc7db0a69 0x235251dc6770cba 0x109c2894a3d8e42) (w 0x235c468836b09e2 0x28e639a8a38947f 0x2906465872311a9 0x11ac29a89570f75)))) (q (q (q (w 0x1dde49587769487 0x1522495c9ef07cd 0xfca4f7c1b50be2 0x291e03e8a458be6) (w 0x223c524c5df118d 0x29362a785349497 0x2ec22a814b01a5 0x11ac2ed892a8297)) (q (w 0x24ae46488c7119a 0x34a527c51911e9 0x126423a40d3855e 0x184c1d88572855f) (w 0x173c48444998c2e 0x18dc14f4a518baa 0xa4c1714a538562 0xecc30c4a5581c2))) (q (q (w 0x1cdc3ff4a57875e 0x24242ec889a8fff 0x174c2e6889894b3 0x8a42cd489994b2) (w 0xda421c4a598436 0x24cc34e4a5b86ce 0x29761c583f49267 0xfda52fc12502d5)) (q (w 0x7ac18c4a618046 0x1c4c2634a63867e 0x11ca533c12f14cb 0x20944054a6986da) (w 0x29b609a832e94d7 0x184a537c83b100d 0xf442e34a718b42 0x29d630c861314e7))))) (q (q (q (q (w 0xd941e885730c31 0x59253bc4990b8e 0x6541864a7982f2 0x7641394a7b8322) (w 0x29fe040800894fb 0x2a0646584f9118e 0x18b437189af100d 0x1c1c3808285067e)) (q (w 0x2a0e1c483f6935f 0x13444d74a858012 0x2a2609784c6950f 0x22545c81f0d39) (w 0x2a3e0408a8d94ce 0x1cd441b4a9180f6 0x131a411c8230dc6 0x3cc0044a93826a))) (q (q (w 0x1a044814a9581f2 0x19fc4764a978d0a 0x277a54bca9711d6 0x5a40b380bf01f2) (w 0xaac159832e9533 0x2a764fb88209537 0x14da54fc67b13a9 0x81a231c63108c6)) (q (w 0xcbc1998aa18436 0x2a9641687269547 0x2a9e0c780010e9a 0xcca0f6c1e503da) (w 0x2a4445a4aa9826a 0x2a444714aab89f2 0x2abe249869a955b 0x2022558ca9111bd)))) (q (q (q (w 0x2a240044ab3906a 0x2ade03c807f156b 0x2854448807f1519 0x2a4446e4891951e) (w 0x19e44774a158d0a 0x2a5c47888eb0c92 0x1a2454888a491d7 0x2a3e0f58236951b)) (q (w 0x28c255cc4c90985 0x2a1c4414abb8086 0x4d409280811556 0x29944658abb09f2) (w 0x2a444734a878a32 0x232c27c8a871557 0x2a1c50a88c8950f 0x285646584f709f2))) (q (q (w 0x2aaa543ca9111c9 0x285454f8a870c92 0x285646584f91562 0x2a1e33b867b11d9) (w 0x2a1c48b868111dd 0x23243408aac950f 0x232c27b84f9142a 0x229c34188ec942b)) (q (w 0x1a2434088ae91db 0x2a344ea48ed91da 0x285646584f9142a 0x1c9e39487270001) (w 0x1a1c546c3a70729 0x1c07f83f707e6 0x20da548c7170006 0x27dc3fd4945928a))))))) (q (q (q (q (q (q (w 0x2a46548816a953f 0x1302555c02107e9 0x4cc5484aad826a 0x18be324862e9523) (w 0x2a361fb8a8d07e5 0x822558ca6104a5 0x20d43b14abb8432 0x94a55fc785157b)) (q (w 0x1c5c560c2551576 0x4cc0978a849587 0x29944ea8a150e2e 0x2b1627c88c6942b) (w 0x2b1e47c84f911c5 0x2b2645484f91149 0x2b2e47d84f911c9 0x2b3647384f911f9))) (q (q (w 0x131a562cac51195 0x28545624acf824a 0x2b160d182ca942b 0xc72568c41d06d5) (w 0x2b4e3878707050a 0x1b9239cc7390f19 0x134419f85950b42 0xe2c47888850a4a)) (q (w 0x1c5c38983f70712 0x1e3627b87070e02 0xcfc56586490dc5 0x2b34441867b09a2) (w 0x494004878d11b2 0x28543838701025e 0x1e3630e84f709f2 0x1c04268833f0dc5)))) (q (q (q (w 0x11c3c64acd8e0e 0x1e363c1873b1062 0x299256ac5250b29 0x114448478d8f1a) (w 0x2b52448c4f90f1a 0x22441158203043e 0x285438b87130d0a 0x1e3402283110c3a)) (q (w 0x2b5628b85949123 0x80c475821f0c5a 0x225411582370346 0x1c2c38387170e26) (w 0x13dc27c8a150e1e 0x1d8c142831103c2 0x1cd440587850e66 0x1e3402280550f0e))) (q (q (w 0x22561798aae8f1b 0x131a3c6c8910f19 0x1e3456988918232 0x22da3c6c1e10e26) (w 0x22de27b87131526 0x22d400480811505 0x299409a8047025e 0x1e3445b84f90e2e)) (q (w 0x2abe06a816a8f1b 0x24541c0851505 0x4d4023812f0406 0x14942ca821f14ca) (w 0x1a2434288a515af 0x18744ea87170e26 0x1e3650a878d09f2 0x1a3c2d08ad50a61))))) (q (q (q (q (w 0x1f642848acd0dca 0x1ccc0b687c31062 0x1e0c3c281690e76 0xc641b6802107f2) (w 0x134419f83f707e6 0x284c00488850102 0x4d4023812f024a 0x23c446c8a650232)) (q (w 0x1c1c38087170e26 0x13e450a870f0e16 0x1e345438a9703c2 0x2b5c471450989ee) (w 0x1c5c38985090d02 0x2a5c29484f9142a 0x167a284c4f70f1a 0x1c5c389878d8a4a))) (q (q (w 0x2b360d18536950f 0x1cec12a87d71126 0xfdc418836d0046 0x2419f80810dca) (w 0x4cc2648a13110a 0x12f409a812f024a 0x166c28b85a1098e 0x1a0447888d90b3e)) (q (w 0x2a5c4768529150e 0x1c1c38087170e26 0x13dc27c8a150e16 0x132436f48938a12) (w 0x4bc39d84c31062 0x20431689cf100e 0x23ac45383f7050a 0x168429486870a7e)))) (q (q (q (w 0x167c2cd85170a4a 0x1c4c47888d9116e 0x285438387010e2e 0x187428484f709f2) (w 0x254c418453f9126 0x14fc342878c900f 0x142450a87170e26 0x5a2284c8930c3a)) (q (w 0x1cdc3bc453f8102 0x224e023859e8f1b 0x12f2453c7170e26 0x142446548b78992) (w 0x185c1d884348a13 0x167a475c7170c26 0x13dc46c48ed808a 0x16d42cb49cf91b6))) (q (q (w 0x1e964b087a49427 0x1bca499c9330bfd 0x56c54249618b6a 0x231c5328133025e) (w 0x1c5c46589d509f2 0x2a1603f8008942b 0x59409a812f0406 0x16f454c8045152a)) (q (w 0x1c4c292859f0b2a 0x232434086850e2e 0x285627b8509142a 0x2a1e34186870a49) (w 0x131a50aca151195 0x138c4f94a9782b6 0x1c4c56bc4bd15ab 0x2b6e4f084c695b3)))))) (q (q (q (q (q (w 0x273a56ec713070a 0x4dc26349cf93a6 0x2af655e880893a7 0x2b7e26486470ded) (w 0x1fb2570c1370981 0xaec3794ae39002 0x8841284ae58df2 0x7441284ae78436)) (q (w 0x2b0c023825495d3 0x1e343ee4ac38e2e 0x1c3c3858537058e 0x139c56e836a8f1b) (w 0x142438984bd09c6 0x1fa641a87e895d7 0x79c0c74aed8eea 0x2b4c3a6864d0aae))) (q (q (w 0x1e1439488950d3a 0x1cec399879f103e 0x1e343b9877506f6 0xbcc0128199058e) (w 0xdac4358399076a 0x113c273847b0946 0x1c0438984bd08e6 0x1464005845b0e1e)) (q (w 0xfdc34284f911ba 0x237c45a82850e2e 0x2b2450a850909f2 0x2b1c33d8acb0d12) (w 0x3e409a81190d02 0x2994099812f0012 0x232c38b8aeb07ee 0xe9c56c850886f7)))) (q (q (q (w 0xdec4e783f707e6 0x20943f5437b8e2e 0x1ce418a45099016 0x1dce2b286108e53) (w 0x130a3c6c9670465 0x1684308479f95aa 0x259e22986f89017 0x131a4e7ca8106f5)) (q (w 0xdec3898a158086 0x1ec21bdca67139e 0x118a3d8c793105a 0x1ccc39a88090fb6) (w 0x1c1c11b87630eca 0x1e82231c70f0e16 0x136c4de4735905a 0x2026210850e8f43))) (q (q (w 0x23424b5c08112d5 0x21444749bd8c32 0x2a062d186e4939f 0x2b1e367802315b5) (w 0x106c20a89fb0979 0x17ac3678ac707de 0x232427d88c713aa 0x2b2628684bc958f)) (q (w 0x20400f83f102d2 0x13ec46389d515b6 0x136c25f4acb9192 0x106c20a836b15a7) (w 0xfbc04089e115b3 0x2754565871507ee 0x2b2e46484fb118e 0x8c575c9e1097d))))) (q (q (q (q (w 0x9dc1714aef9596 0x6fc0f5846303a6 0x273c0ae85190386 0x14544668055010a) (w 0x106c1d4837f07e6 0x2bbc26d84dd06d6 0x1b4c36588b311a6 0x27540cc87130e2a)) (q (w 0x233c46484fb118e 0x131c5658023158e 0x118e565802313c2 0x5aa563c2f311a9) (w 0xdaa565c081003e 0x11e423a837d092a 0x7c011847895df 0x2bce231868915e3))) (q (q (w 0x17f257ac6cb098d 0x142c23a4af78b46 0x6441ac4af9897e 0x278457c816495f7) (w 0x1a2427c88cb01f6 0x1f6a57ccaf308c6 0x24b429b47db904a 0x23340f58519046e)) (q (w 0xdb41c388cf1166 0x131c23c86cf0da6 0x15404288d3111e 0x1c2c4f0816b15ea) (w 0x2bcc34481990e1e 0x118c07d8af9118e 0x17bc1c383f6925b 0x27062f789c095e7)))) (q (q (q (w 0x2776463841b13b9 0x220257cc4dd06d5 0x28a44db8afd867e 0x234c06a801f050a) (w 0x46457788d71166 0x1c4c36286d30d96 0x1c1c26d84bd097e 0x228c23181990e1e)) (q (w 0x11c0b34aff925a 0xf6c57f89dc9603 0x113c1b54aff882a 0xf3c4c484751607) (w 0x233428c85369313 0x1cdc1b683870fba 0xb344e8877907ee 0xa144c480d501e6))) (q (q (w 0x1b3c36988cf1166 0x131c25f88d30e2a 0xdec57889e115ea 0x664387870b15fe) (w 0xf6c49688a308c6 0x29160428a448fbb 0x1f744e0892d0386 0x8c1f841c388c6)) (q (w 0x1f740e18aff8036 0x2a6428584bc8387 0x8c57884730e26 0x25623eec01b003e) (w 0x23343bc8a998a32 0x3541b68383059a 0x1c2c24d847508e2 0x228c23181990e1e)))))))) (q (q (q (q (q (q (q (w 0x22cc14289fb125a 0x1b3c36984dd119e 0x131c25f88d30e26 0x232c3ee89e115ea) (w 0x118c0e188c709f2 0xfba0e1c92d1146 0x2044e8446386fa 0x1aa446a47dd918e)) (q (w 0x9d2496c6470c92 0x76c2b949d1832a 0xdaa582c6110c2e 0x228a583c4950936) (w 0x2c2617482f305ca 0x144a585c38908f1 0x12b41b54b0d82fa 0x2c465838472961f))) (q (q (w 0x228a589c191061d 0x2c5613b828505ce 0x22ca58bc59f119d 0x1c4c25e4b1983d6) (w 0xfda58ec4791637 0x12f44f087150102 0x13ec4638b1f897e 0x2c4258ecb1d1192)) (q (w 0xdec23c4b21879e 0x11e2590cb1d1642 0x231c59083ef0e2e 0x232c26e8b109643) (w 0x2c4658e8b2109f2 0xfbc3ee87151511 0x231c26d89dd07e2 0x2c4446489d509f6)))) (q (q (q (w 0xadc3394b11963a 0x231a58ec6a90d5e 0x2784464838109f6 0x2c441d484c708ea) (w 0x1c5426d84dd06d6 0x8c429685828703 0x1fe43b187ed0bf6 0x1e2439d87330e6e)) (q (w 0x168c18c87830f0a 0x1c2c3838701067e 0x12f2385c1eb0e1e 0x27821c0c7150702) (w 0xe0458883f3003a 0x1e0c58a83168e67 0xcfc34d881f0e76 0x2c2446988d70c92))) (q (q (w 0x1b2c362886911aa 0x12f423d849f093a 0x1c3c383870108ea 0x4d445981190386) (w 0x232439bc1251102 0x1cee39988c709f6 0x1cec3b1c4db15f1 0x13ec46489e1070a)) (q (w 0xe165888733118e 0x2c44399c3a908e9 0x1cee26d84dd06d6 0x25123c1c6d30e31) (w 0x23543718b090912 0x1b2c4698b1d125a 0x5940c0871910d2 0x13240e187070e02))))) (q (q (q (q (w 0x2c441d583a909be 0x22cc19f873b1192 0x136c26e836b0f06 0x13f44c884e11102) (w 0xe1425f83850702 0xe1648e870a8703 0x13ec4648add0ec5 0xcbc45947019622)) (q (w 0x1cee244869a8e17 0xfcc00e871315b5 0xe0438b8701118e 0xe0438984bd1622) (w 0xe161c2888e8703 0x231c20a8b1b15dd 0x2b041c247018702 0x70c46683950006))) (q (q (w 0x27821c2c8cf1166 0x1b3c46b83850716 0x49444084bd0d8a 0x1c040b58119026a) (w 0xfb4211842111a2 0xe041d388c707d6 0x2c6c39b43859622 0x12fc1c284fb1192)) (q (w 0xe141e789fa870b 0xe065888381074e 0x23544518649135d 0x62c08684a505ca) (w 0x113c1b584e91102 0x70c2648ad511ae 0x59423a807506fa 0x233c28c86d31166)))) (q (q (q (w 0xdec0b584c70d9e 0xe244f08af511a6 0x13e44638387119a 0xe044ea8b111196) (w 0x231c1c489e1097e 0xe044ea88cb09f2 0x4cc25f437b9622 0x6441024381952a)) (q (w 0x24b412980490ae2 0x26bc051809d084a 0x139428c88810316 0x11bc1c3836b119a) (w 0x233c45983a7079e 0xfcc1fb816711ae 0x1c5436286cf0da6 0x234c1c084c9098e))) (q (q (w 0x228c03d813315ea 0x231c07d8a9501d2 0xdec0e188cb09f2 0x70e1be8470813b) (w 0x8164668519119d 0x233c4598519135d 0x24b426386cf0da6 0x13f44c884c911a6)) (q (w 0x2bd409984e11102 0x11c41d58383119a 0x3ec54a88a30266 0x136c26e836b160e) (w 0x12f204ec09d06f6 0x2a541bd43818d96 0x4cc04e84be870b 0x191c354409d870a)))))) (q (q (q (q (q (w 0x7742b843858a9a 0x1aba1f5c6a90d5a 0x7d413a81d903b6 0x952380c25304aa) (w 0x3e456d473783fe 0x2761bd809d0e26 0xfc23c1c047098d 0x131c4f0815f0042)) (q (w 0xdec25e84db13ba 0x232427d88c713aa 0x844f0415f813a 0x14523c2c4bf163e) (w 0xfcc1f7815d0752 0x136c26e89dd06d6 0x231c0af87150f0a 0x27446489d509f6))) (q (q (w 0x106c4ed409d86f6 0x17cc04283f682bf 0x1e16368859486f7 0x6fa3b5c8050ed5) (w 0x1fb6171878983a6 0x594061880585ce 0x2a943c9492d81e2 0x148a3c9c3630002)) (q (w 0x2a9a4d7c5f10bda 0x19d24eac2790506 0xdaa4edc6ef0576 0x19c0b349dd885a) (w 0x2a9614a82e693f7 0x144256ec01d08f1 0xcca577c515079e 0x2c5638a8b11852a)))) (q (q (q (w 0x131a4ddc9bb031d 0xebc2884b1f8e2a 0x11443794b218a26 0x2c9638a84bc9647) (w 0x2c9e033818302cd 0xe42594c71f11ad 0x104c2834b2b8752 0x2cbe3e68802965b)) (q (w 0x18ea598c68108e9 0x131a599c4c108a6 0x19dc5064b358d66 0x2cde0c08a0a941b) (w 0x130259cc5eb07dd 0x12142814b3b89c2 0x1ab2383c7070dfa 0x11e259ec6a903ba))) (q (q (w 0x17a451547338e66 0x1b3414a86449457 0x2d0614782e2967f 0x252638889490d35) (w 0x252c2814b438c92 0x1a043428524968b 0x2d2624e8474968f 0x171a5a5c2290de5)) (q (w 0x168c2c04b4d87aa 0x18625a7c6b70b9a 0x27d42834b518ac6 0x154c0d44b5388d6) (w 0x2d5633c86aa8aa7 0x2d5e25784a906d5 0x2c3a5acc54d0c31 0x109c4ee4b0f894e))))) (q (q (q (q (w 0x18441128b4c93bb 0x24ec34e4b5b8c32 0x1c625aec54f0926 0x1b043794b5f8d9a) (w 0x2d8e1c3847896c3 0x17cc574cae904a9 0x2d9e2dd859496cb 0x5a25b4c07507e9)) (q (w 0x2cbc3e54b6b82fe 0x2cbe14a863c8f97 0x17e25b6c07507e5 0x59a5b7c5510822) (w 0x5fc0b04b71824a 0x10142fc416180ce 0x1b241008b1096e7 0x2dd620085069623))) (q (q (w 0x1c425bbc1d1037d 0x13445a24b79907a 0x1ed641d87b496f7 0x20ee0d7830105c9) (w 0x1c4441988351079 0x1e763ce83629067 0x1aa241ac8310dc1 0x251c280483d8c12)) (q (w 0x262c29848399072 0x1ef63e687bc9317 0x21125bec1810a21 0x1c4418e8b7f8e72) (w 0x2e0e0b681669703 0x21143bec7910ef9 0xbcc5c2c7110592 0x8423a4b8781b2)))) (q (q (q (w 0x741f74b8988e2 0x162438c4b8b87e6 0x17e43e585008b13 0x2e3e2108b8a971b) (w 0x2e465c4839308e1 0x2e4e1f78b8b0729 0x6fa5cac49d0a1d 0x2e5e17082e3003e)) (q (w 0x143a5ccc5eb1725 0x1c425cdc3d507a2 0x153c298496392c6 0x2e7e0ec82e4973b) (w 0x15ac2a281d30d5d 0x2e8e0d885449743 0xa4431e4ba58ad6 0x1e5c1b14ba78cc2))) (q (q (w 0x151401183908f2f 0x152a5d5c5431753 0x1aa24afc54312be 0x19745b04bad8ac6) (w 0x2ec62f58718975f 0x15c25d9c4dd0979 0x27d42804bb583ae 0x1e6c1b14bb788d6)) (q (w 0x191415886748f37 0x84c20f46758c76 0x2ee649c8696883f 0x14c429b81c90ac1) (w 0x2ef624e8b909777 0x1c6241cc8390e21 0xd8a5dfc5e10d92 0x28d428347b18f62))))))) (q (q (q (q (q (q (w 0x2f0622784bc946b 0x1c425e1c139098d 0x15342984b7f96fe 0x2f1e2f08b04978b) (w 0x2d825e4c4db0979 0x2dfc18b44e389c6 0x2f2e2768b6096ff 0x12f23ebc9470fad)) (q (w 0xdcc48f4947879e 0x2f3e1c38470979b 0x5a25e8c5630c21 0xf9a5e9c1650086) (w 0x7540174bd586da 0x34e05e80d2805f 0x2cfa4f7c68713dd 0x1b245154b3f8d06))) (q (q (w 0x276e22989da9457 0x2d8a5d6c6791759 0x1a0c5524b638d0a 0x24fe390893e954b) (w 0xaba4c1c6b91305 0x1c8c44a4bd781c6 0x271636189c4912b 0x20ea39bc0790e6d)) (q (w 0x19f45d240eb81d6 0x2d7e3418b5e9077 0x261a4b6c72512d9 0x1c844a849878e42) (w 0x2a4603d8a9092a3 0x2cca596c7251659 0x19e45d04b338d96 0x298e35c8a629743)))) (q (q (q (w 0x28a2493c5cf124d 0x13dc5a94a2986b6 0x2e963688a9296a7 0x2e325dbc4f7176d) (w 0x1c8c5ae4b8d8e4a 0x24ae04e892a96bb 0x2380c0790e01 0x1cbc000472d8e5a)) (q (w 0x639580008e5f 0x63a395c74d031d 0x1d440c7474d8e9e 0x1d463a9818e8e9f) (w 0x85a0c7c755031d 0x1dc415442178ebe 0x1d4e3ca83628553 0x1c421b1c79906c5))) (q (q (w 0x21043884755908a 0xaa641282a88e23 0x1d0a10bc801042d 0x1e4439f47438f9a) (w 0x1d7e41687d08e7f 0x20523a0c82d0e81 0x20bc0004771905e 0x1d36417874c8003)) (q (w 0x1d3a3a9c82f0ea5 0x20743cb474f903a 0x1d463fb87508f23 0x1d2a1b1c7f706c5) (w 0x1f04396474b8f82 0x1e563e0879a8e5b 0x1dba3adc78f0eb5 0x1e3c397476f8f1e))))) (q (q (q (q (w 0x1e3e0eb89808e5f 0x2e3a39bc5ed0e6d 0x1b3c25e47978bca 0x1e6e2e989868f33) (w 0x249a3e0c35d14c5 0xb444c647cd8e42 0x1fde40386e08fa3 0x20061b586cb1791)) (q (w 0x26ea1d0c3a11375 0x2dda403c5550aae 0x205617182e101ee 0xcba40ec78905cd) (w 0x258c2fe48259542 0x20be26e8380905b 0x178c38c48019002 0x186411285c69083))) (q (q (w 0x8a42e248458c22 0x26065e589278dee 0x3424c3c65f1759 0x54c0aa80b90572) (w 0x61c28940b982ca 0x81a0a9c4f30852 0x2a7c3704155808a 0x6642a442b98bfa)) (q (w 0xa5c07882e2931b 0x2a7e2b18b5a94c7 0x20b24aec27712b9 0x464260482d8b46) (w 0xa544128b149543 0x2dde1c68478904b 0xf9a5c7c4a7130d 0x2f262ed805d06ee)))) (q (q (q (w 0x185a5e5c9f70fb1 0x16842ca4bd98b72 0x2f7610f85c897b7 0x225efc5950b3e) (w 0x208c34d4be18036 0x2f8e3ca87e49047 0x1c625f2c72f0fcd 0x15725f3c5e30d0e)) (q (w 0x5a25f4c74d0fc6 0x6044d34beb80da 0x2fb607b8168934f 0x2fbe02a80d502d1) (w 0x2fc62d785ad1375 0x1bca5f9c9630bf1 0x2fd63348927924e 0x2eaa5fbc6690de5))) (q (q (w 0xaec37c4bf98ac6 0x1be415d867097f7 0x101441c4bfd8de6 0x73c2ae48398ba2) (w 0x1fd639887f497ff 0x1b7a591c44f1645 0x1a145824c018b46 0xe9c3084c038e2e)) (q (w 0xec43094c058756 0x3a423b4c078c2e 0x24de2f489369813 0x1b2433f85210ce9) (w 0x1a7415386588ceb 0xe0c2a44c0b8d2e 0x303e332863c981b 0xf8a608c6c50979)))))) (q (q (q (q (q (w 0x1cba609c3c9078a 0xf9c1f18037001a 0x11ac0598442982b 0x13246084c1788ce) (w 0x110c60a87b29833 0x110e233846b0166 0x1a6a3d9c1250985 0x22da5ffc69717fe)) (q (w 0x49c0044c1b8d9e 0x1e443df84d8824f 0x1efe2db859489b3 0xf9c1f18037077d) (w 0x30762648380877f 0x2dda4c9c5e11325 0xf3420f4c1f81fa 0x107e2a785f90bfe))) (q (q (w 0x11da610c5e11335 0xf142c04c2386da 0x1b3c38c43cd879a 0x2102613c685184b) (w 0x178438c4c298d96 0x30b64d085029857 0x19246004c2f8dc6 0x30c607784749803)) (q (w 0x130a619c13502c9 0x34c08a4c358272 0x30e63598a92986f 0x12f23c2c5b50f09) (w 0xeac2a24c3b8d66 0x2c545af4c3d8a96 0x1a141c68476962b 0x3106156829c987f)))) (q (q (q (w 0x11c2621c3330662 0xecc4c94c45980a 0x16d46228c47875e 0x38c0044c458bc2) (w 0x30c17140e381da 0x144a624c0bf01db 0x19fc38c4c4b93ba 0x313e2f48718989b)) (q (w 0x19fc4204c518cfe 0x315636984bc98a7 0x17e249bc67f126d 0x125428845ad8b5a) (w 0x1b3c5d944959896 0x178c2b2884498af 0x1af44a0484586ca 0x316e36784c098b3))) (q (q (w 0x1c62627c679189d 0x13941b54c5d8cf2 0x1b3c6274c5f89d2 0x167c1ea8bdc989f) (w 0x1d740f84bdd8b2a 0x3e461f41f18e9e 0x252e4a585048ebb 0x308261fc6cf1855)) (q (w 0x1cd45004c218d9e 0x2f8c2af4735877e 0x26864d086e48abf 0x3186268833f0a0a) (w 0x2102631c0230375 0x1b1426048418cf2 0x1514631854298cb 0xb94155829e98c7))))) (q (q (q (q (w 0x3dc0dc8c6785ce 0x2a7e2f18a9e98d3 0xe0e1c184a108ed 0x2f52635c47b0d59) (w 0x2f560b5847700aa 0xdaa636c6cf0f7d 0x125c1b54c6f8ada 0x15a42a144978942)) (q (w 0x132c23e850098e3 0x150c1d48baa98e7 0x12cc255836a98eb 0x31e62298b1c98ef) (w 0x31ee2b18679175a 0x248e22783cf1245 0x31f61b3856d1639 0x65a63fc5b70c21))) (q (q (w 0xacc0cb4c8183b2 0x19ac17f86aa9907 0xcc4061829c990b 0x17a42924c87865a) (w 0xd9c1d88b1c9913 0x323639787a29917 0x323e41f8a6b0c55 0x2c3a648c4df1875)) (q (w 0xa4c1734c939766 0x1b7c1c285f8992b 0x1f144fb87c90ffe 0x1f2617f86ac870b) (w 0x15bc30981d90d5d 0x9ca64bc5b50bc2 0xe142824c998432 0x326e3688718870b)))) (q (q (q (w 0x186264ec2ff032d 0x277463f4c9f87f2 0x32861fc861698ff 0x1f2633b86610f91) (w 0x186a651c6770e31 0xf5425e4ca584de 0x32a62738bae994f 0x32ae3658ca7092d)) (q (w 0x32a2656c295065d 0xcc2654c4971956 0x32be1a48cab826a 0x1bd2658c6770c75) (w 0x17ac5b64cb38b82 0x1d40bd8166996b 0x32e62f58c24996f 0xdaa5eecbdd0979))) (q (q (w 0xea45c94cbb8b6e 0x87c1014cbd87de 0xd9c33483ea997f 0x3306229879887d7) (w 0xdaa5facbf506d5 0x2fde3628ad517ee 0x330e20981730a09 0x1ac2662c0c1065d)) (q (w 0x13ac3d94cc78c8e 0xdac2dd8bfc8f67 0x1141f94cc98d86 0x333622787989997) (w 0x27fa3dfc5eb0f7d 0x24e42814ccf8c92 0x33463648bb09273 0x334e3ca88190cad))))))))) (q (q (q (q (q (q (q (q (w 0x1c6266ac5ef0e31 0x15342a44cd78d82 0x336e07a847499b3 0x1c6266ec65f0c75) (w 0x105c5684cdf8d96 0x2e661b28b9895a3 0xdaa670c3651725 0x338e2da8c471646)) (q (w 0x12d2672c1d90c31 0xcca25ac36506d2 0x179423142998532 0x10741f74463883a) (w 0xc842604ce78bca 0x33ae3ca881899d3 0x33b62fc87cb0a0d 0xfda677c4830a0d))) (q (q (w 0x2f9c6314cf18716 0x33ce5d086790ac6 0x2f3a0f7c1ef0b0d 0xecc4af4bcf8d0a) (w 0x2ee4283495f8a86 0xda42df8bfc9773 0x33d623d8bce97fb 0x31c62f7837f18e1)) (q (w 0xdaa67bc1d10375 0x1b0431d4cf987a2 0x2cb43e585fe99f7 0x10941f947cb8826) (w 0x30262518c0899fb 0x59267fc54f0bfd 0x1b3c5ee4d0181e2 0x33262788cc897bb)))) (q (q (q (w 0xdaa681c66b0d59 0x248c3544d0588a6 0x12b42784d078de6 0xc62684c5150a26) (w 0xf543084d0b8e72 0xa145144d0d86d6 0x34462b185429a1f 0x202220ac415161d)) (q (w 0x1a843084d1389be 0x59a68ac5bf0de6 0x34660338d178266 0x140a68dc41318c1) (w 0x19ca4d0c4d11342 0x3c414f4d1d88a2 0xae268fc2e105ca 0xae638687090e06))) (q (q (w 0x5a2616cc2d0dbd 0x153c49a4d2181ce 0x10fc1608288926b 0x1db428d862b0c5a) (w 0x2fc4398872b0faa 0xb060928cb68513 0x27fa3b6c6c918a1 0x25163818649128a)) (q (w 0x2fc632a865317e1 0xcfc2ad85590511 0x1a5c49f83430682 0x27fc60086df0d36) (w 0x29bc38487030c92 0x24c43e289f70f86 0xbdc34e42898f8e 0x1aba17bc7030ab6))))) (q (q (q (q (w 0x134466743418cfa 0x314609984c68687 0x28ba691c49f08ed 0x592692c0df0302) (w 0x11ec23a4d2782fa 0x2b7600c8adc9a53 0xf9a695c1fd0665 0x11c0044d2d9466)) (q (w 0x34c6290859e9a5f 0x2bda699c33f0dc9 0x1adc5404af78b9a 0x13cc277836a9503) (w 0x6c11f8cf69a6b 0x22962ed88a499ef 0xdaa29cc539049d 0x33341b54d379782))) (q (q (w 0x1be0378252999b 0x9424bfc52112fd 0x37c0b54d3984ce 0x1f41fb4d3b825e) (w 0x2d940e082549a7b 0x25fe33f897e9a7f 0x2b8257cc44f15f1 0x31fc5874ae18da6)) (q (w 0x9b41294d41894e 0x351636189609a87 0x1c626a3c1ad0a89 0x1c626a4c6170b1e) (w 0x2141fa4d4b8d86 0x148c321868a9a9b 0x33ac605468b8e26 0x1c5c1368a569817)))) (q (q (q (w 0x28cc27d844299d7 0x1c5c1f94d4f93d2 0x15062a081c09aa3 0x253e34e894f0a69) (w 0x1c4c11082250df1 0x35560eb81c09aa7 0x16126abc68f0dbd 0x1c244114d598776)) (q (w 0x356e0d6824e9047 0x357619880c30659 0x17e26afc2210c2d 0x1eb41fe83e3078e) (w 0xff649487f90fbe 0x1e7a6b0c6c515ad 0x1b2c322479f8d8a 0x31e663c86a89ac7))) (q (q (w 0x359606080190011 0x359e0c882670931 0x8d25e1c6d31785 0x7ac3c6476b8ed6) (w 0x4bc0b5478d95ee 0xd626b5c0f31ad3 0x3040044d6d855a 0x7040c882089adf)) (q (w 0xa6a6b8cac11a7e 0x35ce322863b0562 0x35c669f80471ae1 0x1b826bac0471581) (w 0x3cc5174d778b56 0x35e61d48392945f 0x2a9a6bdc47908ea 0x1b4c263420d841a)))))) (q (q (q (q (q (w 0x9426bfc1351afb 0x13ac2614d818bce 0x5360a680529b07 0xb926c2c1b31581) (w 0xf3c25f4d87836a 0x362e36284c69b13 0xdea6c6c21f0c25 0x75c0dd4d8f870e)) (q (w 0x278a0ddc5430a96 0x2045f6481d903a 0x29762f78a5c97db 0x32fe2cf8cbf0b29) (w 0x152a6c8c0f302c9 0xdb429b4387870e 0x36563658d729b27 0x74c6cbc29f05c5))) (q (q (w 0x366663381bf0326 0x326a6cdc261109d 0x11ec3544d9d8bd6 0x368626484be9b3f) (w 0x8c26d1c3cf0871 0xa141634da593da 0xecc1d584769b4f 0x36ae2f08cbe9b53)) (q (w 0x35e26d6c159098d 0x35e623c8475003a 0x1b3c26183d50b39 0x172611485c89b5f) (w 0x36c66cc801b18cd 0x152a611c47b1845 0x1a626d9c01b003a 0x1b4c1984db58c92)))) (q (q (q (w 0x2a5e3678a969b6f 0x1eca6dcc65d0c75 0x3c400447b38d8a 0x3fa6dec0f71b77) (w 0x131a07fc003000e 0x3dc6b74dbf8d9e 0x1b826e0c2e505c2 0x2f0c1034a9d953a)) (q (w 0x37161b3879e9b87 0xe526e3c5630a89 0x1d467e4dc9883a 0x2d661fc8b5899fb) (w 0xd6c13c83390629 0x29760408a5c9b97 0xe5265dca571975 0xea41ca4dcd8756))) (q (q (w 0x37460da82549b9f 0x12e025804d154d 0x2cba026c5190c59 0x18426e9c6c70cba) (w 0x375e2f28dd58ada 0x36e26ecc67d0e31 0x10242ff4db98cee 0x287650e88a29bb7)) (q (w 0x1744392840519d9 0x3776268850299db 0x165a6efc1d90d55 0x17e26f0c5e10b72) (w 0x10141f24de38e3a 0x379620288c687cb 0x1c945b94de78bf2 0x17262e4833096e7))))) (q (q (q (q (w 0x2f346f4ca390f51 0x1ca43aa4deb86e6 0x8bc31389408e53 0xf9c23385310a6a) (w 0xdcc51989e91252 0x189e03f8168845f 0x4bc5044ded81ca 0x9342f881c09bdf)) (q (w 0x10c5f04df184a2 0xa725f0c251049e 0xcae198832b0d9a 0x1c243818a9d0d31) (w 0x37ce0f98196953b 0x2a762d1854f1539 0x223c1268bd31509 0xd5414b835d02f2))) (q (q (w 0x1a0c55282e71166 0x179c1274df581ce 0x20c41a188ca9bef 0x18b40b28a6f0302) (w 0x1c5c17382770642 0x39c19a87090e06 0x220424c83218c92 0x223c1ae88b3068e)) (q (w 0x146454e88d11bee 0x1b546fa88d30c92 0x86c46a8335119a 0xd0e0cb82290442) (w 0x223c0b2812117c1 0x22cc1aa835d02f2 0x2a7424c88d09beb 0x235419a88cd0c92)))) (q (q (q (w 0x37e60cb82290442 0x6c6fdca111165 0x179c44781bf06ba 0x19246fc8a9d11a2) (w 0xb3c16b864511a6 0xba418080e70686 0xcd42bb8523119a 0x283a6fcc8d50566)) (q (w 0x179c0fd825300fe 0x37b45034a0f9bee 0x29ec1ad835902f2 0x1b546fc8a1d1146) (w 0xc941274a078566 0xc3453d81d906a6 0xc9638a82b3143a 0xba419283010685))) (q (q (w 0xc9650382b30daa 0x192446986cd1be9 0x39c24c88d1153a 0xc3410d82210452) (w 0x1c5419281d3032e 0x1b5417488d5140e 0xc961598335119a 0x1fc1a1c0e51421)) (q (w 0x434268838486a7 0x10242d188cb02da 0x1c5c4688b371416 0x93c6fb800910a2) (w 0x70403c8073143e 0xd1c44083531be2 0xd6c10d82211166 0xc2450e88a3032e))))))) (q (q (q (q (q (q (w 0x1c0c1598325060a 0xc96387870d0e12 0xd6c45987151955 0x1b4c6ae43859146) (w 0x95403c807f0012 0x22cc50e8df3070a 0x1e4a503c8a306b6 0xeec1de83710ca6)) (q (w 0xf941f38bc90d32 0x1fe43fe8a331262 0x1c0c2d1854f16e6 0xf96203870f0e1a) (w 0xdcc6f8c4731191 0x1f0c51983e706da 0x43444084d10a0a 0x2344507816d02f2))) (q (q (w 0x37c465840707ca 0x2442880af166e 0x15403f8073143e 0x1c0c127825303f6) (w 0x2874174870f0e1a 0x764451835b1166 0x5aa1f2c30911aa 0x22507c0df025a)) (q (w 0x7ec1248a0f0686 0xc9446683e5070a 0x228c1ad88b3143a 0xc9438a8a6c8687) (w 0xf9609a88b2870b 0x3940b588a306b6 0xe1412a81fb0012 0xc941a18a070556)))) (q (q (q (w 0x2874451835b1166 0x29b603c8a84870b 0x3121c2ca1d070a 0xad41c280df025a) (w 0x22cc1a18a070556 0xd0e19288a306b6 0xa4c1738713065d 0x179c10f8498870b)) (q (w 0x153c46882671bee 0x18b4537881f0d32 0xa5c46986490a32 0xba4384870304ee) (w 0xc0417e8197119a 0x281e1a1830511aa 0xcfc26884831289 0x6044a2c8811196))) (q (q (w 0x59446488d302f2 0x281c17386890d06 0xe14459835d111e 0x2354073832505d2) (w 0xe160978343060a 0xd744478a6d1585 0x22ca503c1351166 0xcbc0bc8181128a)) (q (w 0x23244698a0702ca 0xb9c38986890d06 0x2a124a2c0e70aee 0x37dc2f3825303ea) (w 0x29b40b54a0784ce 0x13442038504950b 0x60444088511196 0x5940b6817902fe))))) (q (q (q (q (w 0x203c4d8816b0fba 0x234c32485190c5a 0x223c1ae88b3154a 0x1c3c3848703150a) (w 0x25c4464480f81ce 0x2bf259bc47b0906 0x23440b48a9d02f2 0xd744478a0714da)) (q (w 0x2a9402688d2953b 0x207c5378a9d1166 0x1c243818b370d36 0x346c428404d81ce) (w 0x5b40bc817f1102 0x29b446881690b46 0x22cc1ae888f140e 0x13432488d3154a))) (q (q (w 0x39c38787090e06 0x223c1ae83e4809b 0x4340b443e594da 0x6044654a9d92e2) (w 0x203c1f2804d02d2 0xe144a2827705a6 0xc04073819711aa 0xba41a182fd060a)) (q (w 0x22ca026c325119a 0x228c0e0835b06a6 0xc9602681d3143a 0x223a1a1c9390d35) (w 0x241ae83538366 0x5ac09a81331166 0x23221c2c0e71a76 0x41c06243e58906)))) (q (q (q (w 0x6fc536812f1bde 0x39c16783850036 0x13602681d3064a 0xd6c15582b30e15) (w 0xcba083c8a3061a 0xd7445983330436 0xb3c0da8197111e 0xc960e9810705fa)) (q (w 0x74c15582cf0619 0x288c1ae88b28e17 0x203e0da81b9111e 0x6dc1ad8a231165) (w 0x203e4078a1d1146 0xd6c49ccd7d1165 0x2516026880f1146 0x223c1ae86d31165))) (q (q (w 0x251418281b5064a 0x22ca407c04d101e 0x223c173835d0526 0x287c04287dd0d0e) (w 0x25bc4594945918e 0x241c58024966f 0x25140b5812f0266 0x17c45604945918e)) (q (w 0x4cc459835d111e 0x346e0b58577026a 0x152c17382970a4d 0x223c34385f114da) (w 0x37d61ad835d1146 0x56c1f3836d1272 0x1f0c5198d1b00aa 0x13444a284070a0a)))))) (q (q (q (q (q (w 0x42444088511196 0x5e40bf8181020a 0x1c3c386870302da 0x24e6407804d0aee) (w 0x30ca4a2cc3d0721 0x340268dc8b31272 0x29b46fcc2e70186 0xd74451888f0d0e)) (q (w 0x203c49c8d1b06b6 0x29b450e4d1b809a 0x346e68d80e701be 0x9541ad81fb1165) (w 0x287445180090be2 0x5a407380e501be 0x13440789391a36 0x223c1ae8dfa809b))) (q (q (w 0x6c5118332901f 0x145c1904939859e 0x8a44408a590b3a 0x234c09a8331068e) (w 0x7e44078939154a 0x22cc0cb88d50da2 0xd7417e83050602 0x134467888f143a)) (q (w 0x134469288ca8643 0x2f541f2869a901f 0x1f0c3e38a331262 0x43446584070a0a) (w 0x1c0c0b2816d0302 0x203c174870f0e1a 0x214404288c714da 0x22023e3c32100e6)))) (q (q (q (w 0x152a3e3c7c714f2 0x233419289398a42 0xf9c464836d06e6 0x14143e18a3317aa) (w 0x2204465880f080e 0x5b40bc8181021a 0x192446986c902ca 0x1c3c38687030f8e)) (q (w 0x15402688cf0bda 0x21445368085118e 0xc96346832100e6 0x1f1e46683731191) (w 0x22ca68dc67f0d02 0x1b7c19f85a1144a 0x346c4698649199e 0x1f1451989f707ce))) (q (q (w 0x203c20385050f86 0x5e40c088811196 0x1c0c192816502da 0x17b4387870d0e12) (w 0x29b402a804d119e 0x1cc4288085118e 0x29646ae43258642 0xd6c0fb88b30da2)) (q (w 0xc1c18488a3032e 0x29b419288d5060a 0x13446783210bda 0x22cc6ae832a864b) (w 0x65c1ad81f715ce 0xc1418383091146 0x14842a2432b8bda 0xc96192816a8f8b))))) (q (q (q (q (w 0x65c1ad82fd1145 0x7dc0ec880f9166 0x17b412a825303fa 0x2966112859a944b) (w 0x349617e8ae7832e 0x74c02688cf0bda 0x22ca6fdc3210472 0xc341ad82b3065a)) (q (w 0xc8411c8dfb1146 0x203a6fdc70b03a6 0x2b9a407c1fd03ee 0x203c1288dfb060e) (w 0x233c2f68a2503a6 0x233c3678321009a 0x4bc5364ae7809a 0xc841928ae71bf7))) (q (q (w 0x41e19581068643 0x22cc0e986d11446 0x228c536835b144a 0x39c07280df143a) (w 0x13602688cf0642 0x13446b86c3020d 0xa72083ca2503a6 0x89419686f50cba)) (q (w 0xc8618381970692 0xc34192c2b30659 0x41c09683210e16 0x1b0c451835b1166) (w 0x203c128804d11ae 0x34942f68a2503a6 0x28940e9880f04a2 0x17b402688d70d86)))) (q (q (q (w 0x203c2de859a820f 0x1b0c17e8301032e 0xc362f6804d11ae 0xc860ec81d3049d) (w 0xacc1a4832b832e 0xd6c45981fd1aba 0x41c536830d1146 0x13446b86c30bda)) (q (w 0x65c0fc8cae820f 0xd7417e83011166 0x1b0c083888f143a 0x2faa083c04d11ae) (w 0x2d7c338430d82fe 0xc1437c86f508a6 0x65c02688d70692 0x32aa385c2fd0602))) (q (q (w 0x235c1a4870b043e 0xbf41808197009a 0x1c2e494853285fb 0x2a14407cd7504a9) (w 0x30c2634a2594da 0x23344a28df4950b 0xb4e169871895cf 0x232c20384831469)) (q (w 0xdcc6f7816d0302 0x1a2434388c9119a 0x231c42882d305ce 0x2b0402a808500e6) (w 0x1c343818a25000e 0x235407381070e1e 0x22cc1ae888f060a 0xb5c38c42d385fa)))))))) (q (q (q (q (q (q (q (w 0x13446b86c505a6 0xb5e1a48c8685a7 0xd6c45986c71525 0x13446b82d31146) (w 0x283c1248a1c85a7 0x259c33842fd8526 0x65c4c7821f0ce3 0xbf414e83050602)) (q (w 0x13446b8331065e 0x171214ec2d30e2a 0x1bd410383d50bce 0xbf638a898f0dee) (w 0xbf214ec1350539 0xadc197832d0262 0x13446b829d0556 0xa761698715020e))) (q (q (w 0x288c191807f0499 0xc8c58f82d28647 0x7640e98301143a 0x13446b8349032e) (w 0x22026c29d0566 0x283c0b5829d81ca 0x5aa124c24903f6 0x28740738825008a)) (q (w 0x285a124c7150492 0xa6458a8a1d14da 0xb4c38a81070492 0x24ea026c135009a) (w 0x191c46486990906 0xe14633863b12e2 0x21444658409025e 0x5fc0c0810d02b6)))) (q (q (q (w 0xba4387870302da 0x39c4ec87170e2a 0x179c468854f135e 0xd7444785f1119a) (w 0x228c18288d505a6 0x41e02688b306b6 0x92c086c0c305cd 0x2f4c6f681690012)) (q (w 0x223c1698717020e 0xd6c45180e706ba 0x1c54263804d1166 0x7dc560404d85a6) (w 0x179c6b3410784aa 0x16f42cb42498b82 0x1b0c2f681f70533 0xc8e03f816a85a7))) (q (q (w 0xc921c2c6d30985 0x74c12643258556 0x19c433745bd83b2 0x101c20988e08b8b) (w 0x19c60c081688cdf 0x2a72412cc1f1af1 0x1fc49dc0e70d12 0x1c544d7863c92cf)) (q (w 0x283e4ee8618931f 0x1c3438184071469 0x1a2423a4a178e1e 0x1cc4284a2581f6) (w 0x231a51ac9e112fa 0x1a2423c836d142e 0x59402a847b02da 0x232c4be808501f6))))) (q (q (q (q (w 0x28964f08a25146a 0x356c2a285930411 0xc3c0c881d903ba 0x17c417387190556) (w 0x12746bc8a35836a 0x21403c8689009a 0x289423a80fb12fa 0x289607d89e10d12)) (q (w 0x2cda54ec41316b9 0x1a2460f4a25944a 0x6cc15582e6983f 0x32ae0268b37061e) (w 0x93412985ed0411 0x7640e98b3700fe 0x32ac657c0030322 0x289407d86891a4b))) (q (q (w 0x2a760ba8a9c9acf 0x35d623a86a50c75 0x65c0838715135e 0x2cdc0d9807f18ce) (w 0x146578d6705fe 0x3ec3448a250006 0x32be1ad88a2944b 0x16d43094d679166)) (q (w 0x1cc43ea851c9bfb 0x38063408cde9bff 0x335a561cac302cd 0x4846c84cd78d02) (w 0x28965128d669b23 0xb9a701c0f90645 0x2892702c6890366 0x4d46db4a259afe)))) (q (q (q (w 0x381e2f485489b6f 0xcc2704c08702d5 0x382e0988167008a 0x38362f085e30a45) (w 0x35960b38d65065d 0x3592707c65d0de9 0x17c4264d659c16 0xa601480aa909b)) (q (w 0x16c2705c1d304a5 0x7f42cf45b18bda 0x1a2e33f868a9c23 0x94a709c40911a1) (w 0xdaa70acdb3036e 0x94a214c429085e 0x149270bc019003e 0x16662cd85990d92))) (q (q (w 0x1aac35683b31769 0xd9c5da86ae9c33 0x386e70c867308a2 0x72c15283c90741) (w 0x1b8436f85f90422 0x17fa152c71d0bf6 0xda421a43a18ba6 0x387e20285049c3b)) (q (w 0x388612980450411 0x7640e981910642 0x38962a785fa9c47 0x21161b389dd1089) (w 0x25862da8bfb12c1 0x184a3b9c5e30ee5 0x15ca5fdc5630bc6 0x389e30b861b0bc6)))))) (q (q (q (q (q (w 0x1b1c33583450de9 0x38ae4ee850e9c53 0xd02716c6bb1281 0x16d437a4e2f8606) (w 0x38ce30486f29c63 0xe1271ac43106d5 0x168c5f9412b8256 0xd3437b43858e3a)) (q (w 0x38de0f5858297e7 0x38e61d983a9126d 0x8d271dc56b0a89 0x1ae438847698ed2) (w 0x108c03b83f29c7b 0x39062f286189c7f 0xd5a028c04100a1 0x232a1aac355032a))) (q (q (w 0x256438843579652 0x44a4acc6bb0a32 0x1a244644b29809a 0x122446a4e439146) (w 0x390e434835b1c86 0xd6c721867d1145 0x39161d885749c87 0x1fc07b81b30049)) (q (w 0x39260978d009c8f 0x21be241848910dd 0x21bc43c848511f5 0x23a4249886c90df) (w 0x245368d1690db 0x23a60788df890f3 0x29b40b480f710f1 0x37ec0b2487991d2)))) (q (q (q (w 0x21e643c82d502d2 0x2bbc28883b11a09 0x3ec23a48e98a2a 0x1ab447486ae91f7) (w 0x121446a88cb11d3 0x21e447d88c90912 0x32bc721847b10d2 0x37e6099816a90f3)) (q (w 0x233a725ca6d0012 0x18b428c8e4d8d9e 0xdcc29a87d91566 0x21412588c70e32) (w 0x298c06188d302d6 0x6d40d988cd1c96 0xb8c17282770332 0x392e323870d0e12))) (q (q (w 0x10242d1833f0571 0x233c4ec825711ae 0x954126865d11a2 0xb6c14f8a070e6e) (w 0x7d4323835d0622 0x393e07b80f10012 0x143c71583b11769 0x231c4ec83f4976b)) (q (w 0x20c4494853506e6 0x2ed4264850d0dc6 0x197432f88d7067e 0xd7438687090e06) (w 0x1534323817d1102 0x19ca728c8cd0332 0x394e356845309be 0xec42b8860f1b01))))) (q (q (q (q (w 0x3604729850e9b03 0xb840da8dcd1ca2 0x21440cb81f51c9e 0x3c4004815d0306) (w 0x1abc2a68e4b01ee 0x23240be88810d5a 0x231c4ec83f29c9f 0x20c4494853506e6)) (q (w 0x2ed4264850d13fe 0xcfc0cc81b5119a 0x19b446988d705c2 0x393c3e4866b0562) (w 0x1c343818e4b02ba 0x5f444088c906ba 0x1abc2a686ad0c8e 0x56452984c68f93))) (q (q (w 0x6ac17282e101e2 0x1f2618886ad0f92 0x234c2ff85191315 0x263c12b83730812) (w 0x1c0412688cf13b2 0x281c0fa873711a2 0x3c407b82d10012 0xc0c17f819710a2)) (q (w 0x277a4c5c6a30a9a 0x15c41d583b71c8e 0xb9c0b580c3140e 0xbfc0cb88c91316) (w 0x1d8a4c5c8cd0606 0x143c46889df8ada 0x1eb41f383f90812 0x153428c85310fbe)))) (q (q (q (w 0x234c58f87191c9a 0x231c1738373052e 0x29b4042815d02b6 0x1c0c466898b00aa) (w 0x23241ae870f0e1a 0x262e3e4818310a2 0x5741c886cf1be9 0x1c04083807f010a)) (q (w 0x17c42b185690e32 0x65c0c183111316 0x262e3e4830305fe 0x1c6431a86cf0a4d) (w 0x30924ffc5f10a8a 0x168c15c4a538bda 0x392e12b826711a2 0x392c129815b097d))) (q (q (w 0x31e419f850f07f2 0x233c38c86c511ae 0x2204354864714a6 0xda421b4e4b82fa) (w 0x31e458e850f06ce 0x2b244c8850e9c9b 0x17cc2f38e4d0daa 0x232c0c18e4b0e2a)) (q (w 0x9f406482a89593 0x28043ce87270e62 0xf8c5e480590776 0x20c441b8a3307ce) (w 0x168c15c86e104c6 0x233c46883730812 0x1c0c2f685e713b2 0xd74387870d0e12))))))) (q (q (q (q (q (q (w 0x281c380800880b3 0x18dc17380f101ee 0x235c19f80590e32 0x27fc4668ac90cba) (w 0x23244c586a90c8e 0x60c428817d1102 0xbfc0cb820b05d2 0x16646587c90606)) (q (w 0x39341b3839506f5 0x32638c86cb163a 0xdcc41880551a59 0x87c46386e104a2) (w 0x184c1fc84210b42 0xcfc06482670c32 0x1c34384870311ae 0x191c46688c90e1e))) (q (q (w 0x1c6435186c50193 0xaa61bd88c684fb 0xfd41d884210ae1 0x2ec22c42b9810a) (w 0x36040b581f50012 0x14341f38bb500aa 0x1166387870d07f2 0x8fc1f386171c25)) (q (w 0x168425d816b00aa 0x116428784c90dca 0x1f7c3ec87ad13ee 0xae446383730a6a) (w 0x373436288d7067e 0x1c6413e86a90a9a 0x1c3c38687090e06 0x5f444088d51192)))) (q (q (q (w 0x23340cc818310a2 0xae64f0816a84fb 0xb540d9827d0496 0xbfc0cb8059036a) (w 0x235446587c90606 0x122423f8485090e 0x32bc721847b1192 0x11ec47d886910f2)) (q (w 0x23ba02cccaf1c86 0x236222cc86f10da 0xb8223fc86b090a 0x17c46e844878562) (w 0x15c63fc85f88977 0x2e4231bc4dd097d 0x14ca380c4710756 0x11412748379796))) (q (q (w 0x21e62f68d4a90db 0x1661888059166d 0x2ca40b480bd1359 0x120c60488c891b3) (w 0xedc1d6834111aa 0x6ac0d9802d06ca 0xeb6073847b05ca 0x1a241f2c3e511a9)) (q (w 0x1ab41f248ef8cfa 0x454069845712e2 0x11ec0bf8179075a 0x236407388ef05c6) (w 0x23bc17282e30366 0x11ec6b388cb01ce 0x1641888b37009a 0x59405d8a6c81a7))))) (q (q (q (q (w 0x359c07386711652 0x34c59b80bb8302 0x16602c831108f6 0x26ca069c86d04a5) (w 0x32ea1d6c36516ae 0x1abc53a86ab08a2 0x76c0eb825287cb 0x115e511897c83af)) (q (w 0x29d2338c6770c89 0x1a04322486d8ade 0x11c41d586ae91b3 0x1b04707498b8cf6) (w 0x5ac1228332935b 0x3c414982e30e26 0x2b261b98b5293ff 0xcbc19881fb1add))) (q (q (w 0x2d5e2f88c4c9653 0x256a1b7c36f0abd 0x166a2afc93f0b9e 0x2c1c28a495b83c2) (w 0x25e62ec8978976b 0xa7257cc49b15f1 0x60c2894bcb81be 0xd941b484b69977)) (q (w 0x31b62f08c6c9a5b 0x31c2642c67d1909 0x1b244bf4c718cf2 0x2f462f18bd092ff) (w 0x38fa2a0c0230a81 0x1b2c46c4d818be6 0x138e33184e291b3 0x336a66ec67719b9)))) (q (q (q (w 0x1b3c5b34cdb8d12 0x2bde38e8af696cf 0x2dca29cc7170a71 0x1a0c6e94b738ba2) (w 0x352e2f08d4a9ba3 0x36e26e5c6b91b95 0x10746eb4db98d82 0x333e38d8cce9ba7)) (q (w 0x356a540c71d1501 0x3941864d5b8be2 0x375e2f08dfc861b 0x263a4b0c6c312c1) (w 0x17bc1c3498f8e2e 0x37f607e8e04870f 0x31ca5b7c5cf16dd 0x1a040e14c7389ee))) (q (q (w 0x36563408d948387 0x387a676c4f919d9 0x17446ed4e058e4a 0x383e35f8e369bb7) (w 0x2ef24c5c4a11315 0x1b3c5ef4bbd8cf6 0x300e33d8c0297bf 0x338a600c6bb1801)) (q (w 0x146344ce38d86 0x35062f08d4098d3 0x34fa679c5e319e5 0x1a2440e4d3f8be6) (w 0x37ae2e78dea903b 0x2092411c7031045 0x64443648258032 0xdbe1b9836e90db)))))) (q (q (q (q (q (w 0x2d0a2afc7210abd 0x1c9441c4b438e36 0x318635c8c609073 0x352263fc5e118fd) (w 0x1c946f34d498bc2 0x35d63408d749bcf 0x25621c2c5cd0709 0x1c8c5dc49598baa)) (q (w 0x260636089809773 0x1e326b8c5f31ae1 0x177c117478d8bb2 0x107e2e7841e845f) (w 0x353a709c5e507e5 0x1a0c5314d4f8bae 0xe1e342838694c7 0x31ca5b7c72516dd))) (q (q (w 0x13e47024c738e3e 0x383e2ec8e0e9c0b 0x30025efc5eb17bd 0x1a1c6344c018e42) (w 0x2096344882498d3 0x20e25a1c6b51685 0x1c7c630483989f2 0x379e2e98de698c3)) (q (w 0x1e321c2c6b70709 0x13ec117478d8e3a 0x107e390841e845f 0xdcc203805f07cd) (w 0x6cc6334e1f89ee 0x38fe00f81689c6f 0xf9a721c36d06f5 0x1c3c386805d06ea)))) (q (q (q (w 0x2d4c02a8aae80bb 0x2ea21bac703142e 0x24de49b867f0a42 0x14ca50bc5f1184d) (w 0x14ec6aa4ba98a32 0x1c0c4d0453b8046 0x21824d0c70f0e12 0x220a613c8e7080e)) (q (w 0x2682725c849080e 0x87c10449a1867e 0x268602c89a09c9b 0x393612780d31c99) (w 0x9440ad899118c9 0x1b541888b370412 0xb74516415b89fa 0x1e4128804702d6))) (q (q (w 0x393e1888b37195e 0x342428a8a570ae5 0x393c0ad4e518c32 0x17040d581b51ca2) (w 0x179c1fc86171c9a 0x56e1888b37195e 0xedc017c17f005d 0x82402080a70152)) (q (w 0x101c428807304a2 0x1704463815b1196 0x185c30c8a451c9a 0xc4459b85e707f2) (w 0x2a41b2802e82b7 0x82402085c7014e 0x39340398251043e 0x1a841aa82bc805f))))) (q (q (q (q (w 0xb5416d8573019e 0xda45cd818102fa 0x65c0b3816b06ca 0x94410f80470b8e) (w 0x6ac0da800700f2 0xbfc17140a99c9a 0xd9414785730cfa 0x1f22067c5c7032e)) (q (w 0x2c3c238851504fa 0x15cc1c9868d0cfa 0x2407881ab036a 0x32bc1888b370366) (w 0x146441b8cce84fb 0x298c44088d3067e 0x2354187817d0992 0x15b405d85151c56))) (q (q (w 0x170c13e83670766 0x2407880cf032a 0x214420388cb0152 0x6ac0d988cd005e) (w 0x39344638199036a 0x186430b854d148a 0x179c1fc8caf0e1a 0x235c4678311166e)) (q (w 0x101c428402f82b6 0x5ec02840a9918e 0x2ac0538365043a 0x1cc1288573076e) (w 0x3534463840710a2 0xfe40da81ab0f1e 0x21403980a880a3 0x135a028c05104a6)))) (q (q (q (w 0x1b8436f843b067e 0x20844f489f708ce 0x19241b98697103e 0x100c46688d31192) (w 0x2f9c341868907fe 0x1cc2c78d4910a2 0x1c243818253049e 0x168465780590e1e)) (q (w 0x16d446b8a45118e 0x2cdc2f383f90c2e 0x14d2053c02f0622 0x232449480a986e6) (w 0x1c6437286891062 0x132444086cf067e 0x295c28a8e2b02fa 0x6ac466857306ce))) (q (q (w 0x235c0538199036a 0x168452285b5118e 0x1c0c02888cb0c2e 0xfe4657870d0e12) (w 0xbc1888b370bce 0x2d02028c8d50a9a 0x7fc00440a781e2 0x29b412982510366)) (q (w 0x6ac5ec81968177 0x1c2f380a71b82 0x2cdc2f38c9e814f 0x16e464e40cf8622) (w 0x19f42b78617014e 0xbc05d80cf00a2 0xc441fc8b370bce 0x179c612402f995e)))))))))) (q (q (w 0x1465338311166e 0x29e65780f11ad1 0x6642a68e4d0c25 0x179c28c85370a62) (w 0x1ea43ed8051119e 0xbc02a870d07ce 0x29c04288c706e6 0xbe3878311166e)) (w 0x234c067c2971ac5 0x32bc4668523005e 0x17ca6700a2 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,216055242899462),(20,62870636635070971071570062),(23,72846266926769668530626619),(37,15717511525130361974661126),(38,12416393279),(40,1085496712678072379),(44,5973205051),(46,100948516031621766676881415),(55,8781442908838572466311),(78,95),(83,80823634616379),(84,108202919607636519172038694),(92,66498742218954119836795020),(93,8781708625615305171090),(100,103679292606051835643690099317694003166166200316965890079246999581),(103,1108019114164019347),(105,1071953480082833547),(113,118207768879242),(117,1107986124989735047),(118,9076626847212252610707),(127,963870386017198219),(131,71937949244090909535092874),(134,9076622334266776404115),(147,86322065784966),(149,14765482141),(165,121508115734677),(166,8154379709472411091085),(169,123708816728209),(170,1053937981860438159),(175,123709286916303),(176,693638465322098827),(199,222104838832168),(221,609138438938087850119729102982),(225,1094493471136932041),(235,1071984816164249742),(246,32340684347767820887670790),(247,896305464738879200474060775435),(248,32038452888361113923944458),(258,128658296430691),(262,18438037404183536125165574),(267,128452353101016640017219596),(279,68623991715583194259846392105979732015),(292,9335169526511208620205),(324,7160000111673110308158931550593053),(332,76473782534648069174436010),(334,84122774159498),(338,4237642504136588193657205904521514337698480185),(340,13288988750),(343,1108003720128569494),(348,10067492998),(352,13892821137),(361,1139539913509036205),(363,626473226671194738295756398762),(379,113643491664796120766554137),(382,76473561178222231981219978),(390,10268844167),(400,1071958427885191337),(401,96217603424391),(402,1126002723596443818),(405,8781483443984602071210),(416,1121523865061097655),(417,2596448045819348736855267885908000),(425,100616522227758),(427,16913268865),(433,220457719136328),(439,297137346941367964621597106216),(442,25589606530494928768067830011792719889),(445,13893157039),(448,1990876),(449,9187586561223712907414),(450,37783101309060161110409278),(451,1040455773166624934),(464,111225898279992691584794671),(470,1085491218744606873),(479,6775141881294957445108094821040198),(486,109412288176132714901774413),(498,41875732796355505153162021675677909164),(501,76473745677191467822153941),(510,7281701994517219895782971269554246),(522,1121520016837714127),(524,116562259992721),(527,61147003124512628533347499552801423432),(532,123709286916241),(545,465561775529134908293527188662000997228614),(555,968376736503939206),(556,1117015867252736089),(561,132505581248713),(575,7896134288640320413774),(579,9076901567341157327014),(586,1085491220020125856),(587,136903762043084),(588,74962293218737005958398120),(593,119311441690777),(602,1117015867454570701),(605,1040432130981970062),(620,4575211411229903487004),(625,139104530301141),(632,139103322218696),(644,3039595),(668,9113741038131101425834),(669,128106460790951),(671,113810192121991),(672,1112498521582665895),(681,727942899128487870845396770822),(687,302093943871829718097587798078),(696,124524082295756912920952912),(708,1126035162679566563),(716,1071986469458722986),(726,911162559152462536124746301517),(728,1058448728514674830),(734,833262149740863630),(738,75567014414489848808702132),(740,623997346519062193527586111642),(787,96218006077575),(791,111830250549877308759097394),(795,15101173914),(823,1080977166776803345),(824,1126036812349587634),(826,9298276039463637147860),(837,614092919658015431038439178418),(896,9076847549436611190990),(899,106390010462029247152390169),(901,15237506058024618049574),(904,15643415502335595233342),(915,213856219643910),(916,2596450519885927753596649456681002),(917,213308745809960),(918,222652312666118),(919,224851335921670),(920,224853617901608),(921,135254360268950),(922,55497500151548340562155476817770250310),(923,129204361674891),(924,3547451),(925,113643749955257344492765209),(927,3547409),(928,3186971),(929,3514653),(933,3318049),(934,216057524879400),(935,218256548134952),(936,220455571390504),(937,216059672625224),(938,15938563407514948059198),(939,137455262875831),(941,3350823),(942,127008090284167),(943,3187043),(944,3383599),(945,15101305032),(947,11179303436497883742270),(948,101251595955670977813463054),(949,21269940117222110271070761202089246734),(950,16309379303),(951,3350835),(952,3219829),(953,1085497268072218825),(955,2548015),(958,3547447),(961,16778616971),(962,9335137999664885547195),(964,1035929630799093894),(966,2535581007247054731934273276076046),(968,218258695880776),(969,3099395317538511470598),(970,222656742391880),(971,132506252337287),(972,1925340),(973,13577348635934796931113),(974,224306009833544),(975,16980181146),(976,123709890896079),(978,3023183),(981,3481935),(982,3514703),(984,186372858675272),(985,2072733),(986,15237433991633413128214),(988,3449175),(990,3514711),(991,9224457533572756660429),(992,94905289007684416478355482),(994,74357904095905436588105894),(995,126458199138375),(997,21269940117222110898404196886589472785),(998,111227595520068409375907920),(1000,837771247530205330),(1003,2941281),(1005,3449191),(1006,9799065678),(1012,3416427),(1014,609136019315345003808002588806),(1018,200664362090536),(1019,95207631224151948569444412),(1023,3481969),(1024,16309297352),(1026,74357424232830200660017286),(1027,36573880323514957748928556),(1028,1085491220020134095),(1029,1085498367650955373),(1031,71939720181062681064857742),(1034,74357424237336549335113902),(1038,69521167552049472674644102),(1041,309521584107447415906389950520),(1042,968387181864411271),(1043,2596448045819828397243228592996390),(1046,21270183535850636224066439779113746480),(1047,16309297357),(1049,14056995511996573794366),(1050,124524082349806706056069180),(1052,36876406899306595483246654),(1053,9187550532427431993513),(1054,75264709168105747360973009),(1055,15495841549745918820414),(1056,137455665553639),(1057,15790989454925271646270),(1058,9298244509318174744777),(1062,6715263404610951700495),(1067,8855473062466563088465),(1078,76171514199768713148104873),(1079,1117015863091470423),(1080,9150621011629736509529),(1082,9150666047626010296409),(1084,139104731619503),(1096,2048027),(1097,9224444022773874122891),(1098,13872496542762679066649),(1099,131956831797359),(1100,131957100232815),(1106,927841586246377526),(1107,1112518315744649355),(1115,2048093),(1132,133605831139506),(1140,9187586557925244993696),(1141,611615225895481759578772078736),(1142,9224444022773874024587),(1143,135801967747161),(1149,135254427492535),(1166,95667176218673),(1167,12322934001327489499206),(1168,126457662546031),(1169,14832836817),(1170,130855776886926),(1171,76473782561672416254984396),(1172,3383655),(1173,569517103203079228235150704654),(1174,74357424232828000697213062),(1175,9150621011627119288416),(1176,3449209),(1177,2596448044913134032524009166798896),(1178,2596448045819939104729267943637040),(1179,601710798849976560801864597704),(1180,74357904095905436520726694),(1181,968375636992401550),(1182,2596448045819348736853068325781536),(1183,13872496542763753201752),(1184,15237587132713985097790),(1185,3088695),(1186,4990062091780815740251610667073670),(1187,16778928333),(1188,2596450523211285630467598665105464),(1189,2596450519886038578193873385275424),(1190,2596450519886038578191674362019872),(1191,2596448044006218302380552472690726),(1192,36574286196931022469922886),(1193,3383611),(1194,2892091),(1195,3481959),(1196,316947410622438425180156444710),(1197,1126030764565946411),(1198,1107986123713880115),(1199,614092617278964055144870387910),(1200,1139543212648267957),(1201,13614273654227544555582),(1202,747749032988717620942231429162),(1203,7932933218243229982855),(1204,10738622606),(1205,113810192146567),(1206,106389641527148872540037137),(1207,11677458491),(1208,135254427492505),(1209,135254427492376),(1210,131956831281259),(1211,16779018387),(1212,91277847263391892245962766),(1213,123705125642382),(1214,118209782169742),(1215,1094503917571219669),(1216,5132053817914142915542930924675276),(1217,14020088512500382261301),(1218,1130536013192077488),(1219,9187573055923462799573),(1220,1108007018798129302),(1221,136903627710648),(1222,9076870068535266164775),(1223,1099011915781652655),(1224,14832074848),(1225,1139543212648366288),(1226,74357719601440902302064815),(1227,8338468814851498491950),(1228,9335178538109584171186),(1229,9335178533711000723682),(1230,1013424278857842841),(1231,103914385932346),(1232,37782916796560885403615261),(1233,1085491219751624864),(1234,137454927274199),(1235,123709487784078),(1236,118208238665881),(1237,113811198836890),(1238,1139547611231781052),(1239,16040878255),(1240,3514721),(1241,1085491219751575712),(1242,3449143),(1243,10537361542),(1244,3416379),(1245,3099395317540793450536),(1246,1071984268623085680),(1247,1139534415280070816),(1248,127008023118031),(1249,1139534414675706009),(1250,139103993176218),(1251,16980222106),(1252,133605160050886),(1253,16980385946),(1254,3481903),(1255,13892706350),(1256,1080963428250878096),(1257,16778748051),(1258,17833685210871661313736710),(1259,16040714286),(1260,16039657518),(1261,136355885326525),(1262,132506252378321),(1263,1121528814004609245),(1264,1269894),(1265,968375087236792470),(1266,16980590817),(1267,2072801),(1268,3383639),(1269,2596450519885927753590051581509646),(1270,3547439),(1271,1044962120432017583),(1272,9076838516396282732694),(1273,139103053709512),(1274,2892119),(1275,3416445),(1276,172077059768360),(1277,87971266175115),(1278,113810192154763),(1279,56524071293057989317181587),(1280,213310893555784),(1281,13282155690358707970088),(1282,96218006110347),(1283,1085463729074913426),(1284,87971266240659),(1285,102815075868819),(1286,1139547611231617208),(1287,8892402627797768110256),(1288,12550586510),(1289,76473782548160517928403114),(1290,16778387595),(1291,129208120172719),(1292,96217603424395),(1293,102816082477195),(1294,12215238719),(1295,100065155334207),(1296,102814740201606),(1297,12550627462),(1298,14429921343),(1299,113811198787734),(1300,302075505649890532680580415510),(1301,1094504467595583658),(1302,16980558062),(1303,14429716627),(1304,10403004550),(1305,3383631),(1306,41211057914079410397519639374338375818),(1307,16644055165),(1308,15532653963203970646054),(1309,1139547611231748312),(1310,16644055153),(1311,8301989706252201984112),(1312,16644833409),(1313,2231322579063163345058535966031894),(1314,13960339631),(1315,114363102257291),(1316,13825335343),(1317,13825851503),(1318,108203325476542386792874022),(1319,8634085096041432768608),(1320,131957099716711),(1321,16510705839),(1322,9076640358562769608851),(1323,1085498366644265136),(1324,9224444022770585936042),(1325,1080987070167130256),(1326,127007553347719),(1327,10537320590),(1328,1071970521975996551),(1329,133603012305043),(1330,2023578),(1331,2023571),(1332,118761685434439),(1333,3449203),(1334,11745247375),(1335,3383667),(1336,1085498367650693229),(1337,1135037413930442924),(1338,76171219038350535755694252),(1339,5111781311226268831380319266767016),(1340,86321998798998),(1341,136351858475181),(1342,833263249520951440),(1343,113809252540554),(1344,14020088508102268911676),(1345,1071974922707132551),(1346,16778682515),(1347,16577749175),(1348,2048147),(1349,15200693644016407478328),(1350,8781686124661678653574),(1351,747749033136291575730863915022),(1352,1112506769597464715),(1353,2048187),(1354,14429642890),(1355,15771902095),(1356,128452611580646092805029926),(1357,1126002723596443802),(1358,299615645461932319828600889361),(1359,76171514199766513923891408),(1360,16779018267),(1361,75566497644411818020651146),(1362,1094477526070509718),(1363,1918659564040838266886),(1364,137451504287914),(1365,8781587041617827709063),(1366,16779018427),(1367,10335928343),(1368,8781582520977380720775),(1369,3416435),(1370,16778346630),(1371,16778649743),(1372,16778477661),(1373,1053944579265749130),(1374,3039535),(1375,2580783),(1376,71939720181062681064751242),(1377,74659803275195596707987598),(1378,93695551328666912121282582),(1379,136343267500057),(1380,2596403474235204747070761100115990),(1381,113810661916807),(1382,108202919603130169624551471),(1383,2048157),(1384,132505379938511),(1385,15101239450),(1386,16980353224),(1387,16980590792),(1388,123709085573274),(1389,2048134),(1390,135254359793799),(1391,1139548157295632477),(1392,14765482131),(1393,3481963),(1394,1139548160517701813),(1395,22473241781183107981360559382214690403431809015867),(1396,1071952929991499918),(1397,1802374),(1398,2974007),(1399,123709555318944),(1400,135254359990407),(1401,127008023109774),(1402,1990810),(1403,13577366650333239574576),(1404,123709890961623),(1405,1135011022027169948),(1406,85770296074299),(1407,114363102191751),(1408,94018982756491),(1409,121510599164104),(1410,74962293218737005958660296),(1411,123709622509772),(1412,9076545764274735620121),(1413,1108003719725891719),(1414,123709823778973),(1415,136904298930380),(1416,8966176068551893532811),(1417,1116994424494465176),(1418,1094477526070542490),(1419,1126030763894325354),(1420,102261762416683),(1421,2023644),(1422,76171514222288910174322900),(1423,1958042),(1424,123709823721632),(1425,1139548160517677269),(1426,1958108),(1427,123705394077835),(1428,75564800543955386132258950),(1429,977398780709625990),(1430,106389641527148872540094481),(1431,75566940623010503427842231),(1432,133605160050838),(1433,1108019114164265114),(1434,1261691),(1435,12483674175),(1436,129206576603334),(1437,137454054252698),(1438,1121531563521802409),(1439,133605830910135),(1441,309521584070634995852476137528),(1442,2596450519886038578193873922146336),(1443,16577749207),(1444,1121531562246725782),(1445,9335178535359059828909),(1446,1135037413930541228),(1447,13356005721448725102666),(1448,9187564047074940551344),(1449,316941969755201819257287737366),(1450,1121530463204991160),(1451,137455262818479),(1452,1085498363892015185),(1453,76171219038350535756062928),(1454,2454451367624149564049094705676313),(1455,133606636216503),(1456,1139544862452711644),(1457,127008023109782),(1458,932341341543014542),(1459,1139541563380875469),(1460,1071971074416623761),(1461,84122707042446),(1462,130855844044945),(1463,13577312604388663763017),(1464,10738704526),(1465,13577312604388730871887),(1466,871548476862227118711013711904),(1467,1108012516355784839),(1468,15348267597156242407486),(1469,21270183535849729050027832795885469725),(1470,123709823844505),(1471,2596450519885927753596649456680986),(1472,2596450519885927753596099096821786),(1473,10335928353),(1474,2596450519885927753594450164989974),(1475,21270122686145037905733796470563684377),(1476,135254427492487),(1477,130855844044935),(1478,2292184664666116030829683582632016),(1479,9187573055923462873301),(1480,9076834030941080502472),(1481,8781686124661746294984),(1482,1121520017039089872),(1483,74357424237336549335089320),(1484,8671005660219488985293),(1486,108203325476542386793103430),(1487,9076622340315030012054),(1488,9187550532427432263849),(1489,74357719601440902302064809),(1490,1925307),(1491,75567051312482144939860149),(1492,108203104102101054196080678),(1493,609138438975003871660595593416),(1494,1121530463808970968),(1495,1139547611231781084),(1496,137455464177871),(1497,16779059405),(1498,1013428127618662560),(1499,316941969902780279295553617942),(1500,299616552193190518950048956448),(1501,7302553858654636839461814853500998),(1502,9187514500331140137160),(1503,135256239644907),(1504,16778993877),(1505,1532043),(1506,13208918155969268826182),(1507,74962293209729256948105416),(1508,100949106390483070995275783),(1509,10268893322),(1510,100949475365906288218857546),(1511,127008090284239),(1512,1121528814205984976),(1513,10738647179),(1514,55500258831637818421019575991178756175),(1515,1108003720128569491),(1517,1126030764498763885),(1518,1135039063466533090),(1519,9298240006267967496396),(1520,8781442908838840983698),(1521,198467486580808),(1522,198463056855046),(1523,137455128600759),(1524,33853797224871843798024232),(1525,87970997739655),(1526,113811735707783),(1527,10737606671),(1528,37783396502006285545832488),(1529,9335178535359059763357),(1530,626473226929687874697927688392),(1531,1139547610761756872),(1532,5050929130655156665074382561460424),(1533,1121528814205984944),(1534,76473782579687914745856205),(1535,7627077366491404415415201427030088),(1536,114852565094406983399596124),(1537,9113777069679516975304),(1538,1085498367919333575),(1539,1085498367919333552),(1540,1108003719524958361),(1541,62476312257366017395436919340032163912),(1542,74357719601440901564014758),(1543,76473782570681264239976626),(1544,2072796),(1545,100949364644907249755070534),(1546,8296332505088704225037623687831570),(1547,846853145309238579751365017670),(1548,2072669),(1549,1925213),(1550,1990749),(1551,127008022913159),(1552,139104396075234),(1553,1108003715900186695),(1555,9298086833846011830353),(1556,135256239644903),(1557,137455464227051),(1558,21270183535851542844599138460688384032),(1559,21270183535851542438757256940415844384),(1560,1108004270018846873),(1561,12550668438),(1562,137453718954123),(1563,534854176828931903333271257224),(1564,1532027),(1565,1802363),(1566,9076870067985174831270),(1567,16510755051),(1568,1089975025887764626),(1569,75566792792319196128297106),(1570,9335160519312289751241),(1571,1139543212648243401),(1572,1107986675685089427),(1573,1085491220020101280),(1574,137455262875879),(1575,16712032487),(1576,2048139),(1577,137455262900455),(1578,1802427),(1579,15772426445),(1580,124826313759667768529502267),(1581,15772385434),(1582,137455665529063),(1583,14832697501),(1584,309517654397566396361548759069),(1585,609138438975003871658447847592),(1586,16980344986),(1587,74357866968201516813566098),(1588,1089998115900416135),(1589,1121531563521540185),(1590,132506923581645),(1591,1121528814004502732),(1592,1121523315976560841),(1593,12987070831177098764368),(1594,609138438975003871660796985550),(1595,136903761952921),(1596,76171514222288910174363864),(1597,76171514204273961841959128),(1598,76171514222288910778302665),(1599,8892389116998885998797),(1600,101716906614956),(1601,103916265373864),(1602,1139547610493149365),(1603,75566792796825545340256426),(1604,133056947904739),(1605,76171514222288909100523721),(1606,181970382438406),(1607,2596450521700091462463364203692094),(1608,16980385915),(1609,137455665422553),(1610,9076640358011872919699),(1611,76473745677192017913512105),(1612,797232803033186448),(1613,135255904051387),(1616,1085498367919128657),(1617,137455665570030),(1618,8892393620597372199057),(1619,16779157709),(1620,1139547611231625431),(1621,5030646704426819403872798698954815),(1622,9224466514930870706330),(1623,12214329403),(1624,1126036812416835810),(1625,9335178535360469106861),(1626,129206576603281),(1627,113809990828177),(1628,16510705871),(1629,123709823778961),(1630,8781686126311416398031),(1631,75566645434563578895384714),(1632,16443597013),(1633,871548477452536443168008413201),(1634,9224218816399394660499),(1635,1121523865061097589),(1636,76473708765686172778922184),(1637,1071971074416402571),(1638,129207180558536),(1639,14020088512500852293692),(1640,135256239595727),(1641,36272091640008665385730100),(1642,137455464145103),(1643,139104530317527),(1644,9076870067983295496297),(1645,118761685704851),(1646,1126036812349587669),(1647,16510771438),(1648,8781686124661746294989),(1649,1139543212648243404),(1650,8892402627796627038377),(1651,132505044328646),(1652,1126020865806786739),(1653,9113777059233216716945),(1654,34156139369260888915304480),(1655,871548477747684348347026112544),(1656,1071983718799884423),(1657,75567051289957549733511342),(1658,127008023109721),(1659,100067437764751),(1660,130306356682952),(1661,1139545962031505634),(1662,132507124752529),(1663,911162559004888583535002779696),(1664,100616052621459),(1665,9335174032858675609781),(1666,134705007132872),(1667,626473226929714901794324021457),(1668,1139547610023592096),(1669,130870721258093759498108954),(1670,72846562326917117336223944),(1671,302092128416821739126440280086),(1672,75264709154593298808848582),(1673,1139543211977146575),(1674,5132068675008039981027970424373453),(1675,10738581643),(1676,10738606219),(1677,135805994131527),(1678,1135041812513890484),(1679,74357866968202067710476454),(1680,100616052613262),(1681,9076811512392046551190),(1682,614092615286476978010608164927),(1683,123705595478166),(1684,135254359851097),(1685,9224430485583491883162),(1686,1008925627905581208),(1687,94018647244934),(1688,9224466542421883019434),(1689,940873120095352194018654511133),(1690,123709890822301),(1691,137453517766856),(1692,8892402596458196713614),(1693,10268860558),(1694,1071970524056641675),(1695,69520872399639044158505094),(1696,9187564045425740357849),(1697,8892402596457726746766),(1698,1139544862318485724),(1699,74357719601440902301999273),(1701,139104731668715),(1702,1071971074416623791),(1703,8376917448979109645300547524878406),(1704,135803646369934),(1705,1139546510176166061),(1706,1049465169229701254),(1707,7707632599821125231956412091564121),(1708,896305464738883709021826162730),(1709,1040428282691272873),(1710,1126003273486385299),(1711,8892402629995650326701),(1712,2072776),(1714,9224218816399797338263),(1715,12483739711),(1716,10067533966),(1717,14429610126),(1718,1135011021960085660),(1719,98416425255046),(1720,4746653362241336327733939994214534),(1721,75566940618497555267240082),(1722,75567051298961999470731414),(1723,940873120095352198417707663405),(1724,9076834030390720249999),(1725,9076834030390720249990),(1726,1532058),(1727,187),(1728,123708951093393),(1729,139104999415962),(1730,589330187723301517027263463559),(1731,9076838516946374090902),(1732,14027432090),(1733,2072730),(1734,8892402627794479456427),(1735,127008023109807),(1736,118208238690451),(1737,13208765033581938229286),(1738,8966135551548611543186),(1739,609139646203511338684222980242),(1740,4990071994997422689235071879233670),(1741,6862837375892594237487),(1742,135255702495419),(1743,1121531563521933401),(1744,1261661),(1745,8855446083207178027152),(1746,130870278536229392593797158),(1747,93695994050526330485137446),(1748,1108013615867830422),(1749,75566756115028021152694410),(1750,16778535063),(1751,1058470171004715162),(1752,4990071994997422689235071879233679),(1753,9076870067985174356103),(1754,113643749973274493660758072),(1755,12617998506),(1756,139104933011682),(1757,100615448510598),(1758,12282159242),(1759,1925274),(1760,1107986675685179530),(1761,1053945128820244651),(1762,16980287642),(1763,75264709154593298808848550),(1764,72846267097940547285344390),(1765,11585118260682304167978),(1766,1049465171377447046),(1767,1035947225669755014),(1768,9335174031210079281335),(1769,1121528814205788361),(1770,9187564047075276095689),(1771,1139543212648366256),(1772,137455665529015),(1773,111225898279992691517685777),(1774,871548477895258300936769241117),(1775,9187586568371679142057),(1776,9224457533572756381866),(1777,111225787599531549741875280),(1778,113257281757265),(1779,111228775972070390909116463),(1780,12359813982525927768102),(1781,279805884750272098667825020966),(1782,96218006102151),(1783,10738671763),(1784,118760544583766),(1785,842272098110234792),(1786,579425761157299046687724527675),(1787,1085464278964977830),(1788,10067493003),(1789,11745321103),(1790,968374537145409671),(1791,4206317070397085155368),(1792,16309403863),(1793,118209245298823),(1794,12987016787981905813536),(1795,9076856557736384053414),(1796,62266099870727869073277062),(1797,8781483441785578791054),(1798,16175194339),(1799,13355929156955920621615),(1800,9224444022773874385071),(1801,132505111486606),(1802,74357719596934550540116103),(1803,1071953480082710663),(1804,75264709168105197135134887),(1805,5111783788617652277633343510970535),(1806,8265100726655300206736),(1807,826977195503139602116999766033),(1808,589330187723269991831885406374),(1809,8781704123665549222057),(1810,911162559004888583535338512432),(1811,74962293209714411527602344),(1812,1139547610761617589),(1814,124826313759667769402179646),(1815,1121523865061089449),(1816,9335178535360469491900),(1817,76473782561672965943689425),(1818,1085484072456257681),(1819,609139646203506830684535799943),(1820,1094503917571219657),(1821,75264709141078651300028582),(1822,128150859808643995033649211),(1823,91819959500935),(1824,1085495067505451184),(1825,13892968519),(1826,1117024664621293736),(1827,891813343278465159),(1828,12282232979),(1829,7600761199081552486428),(1830,71939831077705953421156518)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2404526,get4 s2404526 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2404526 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe4414b85271879 0xbc0da8df505ce 0x179c22d80a7010a 0x3c40028311166e) (w 0xbe5338051195e 0x6d40b580851af5 0x28944f18dc10186 0x3c4533802f1192)) (q (w 0x2cdc6578005000e 0x28b453a402f8622 0x1eec4ab85350a9a 0xdcc0b580d508d6) (w 0x2ec02c870f0e1a 0x7d40da88cd0332 0x24023897d1192 0x179c12882530366))) (q (q (w 0x2cdc0178a6d195e 0x37241bd40518622 0xb740b540a7948a 0x29c463805102b7) (w 0x6cc004804712fa 0x29b41298251036a 0xc4459b85e7005e 0x153453a402f995e)) (q (w 0x8763448d7a80a3 0x6fa13ec0c3053d 0x126215ec29f000a 0xd562f381b50356) (w 0x38621ffc1211a01 0xb92201c67d036a 0x19f4201825302ba 0x19840fa819682bb)))) (q (q (q (w 0x6ac0d984030012 0x298c536825304a2 0x2204090816a8933 0x135e0b685a31342) (w 0x5f40c180c91101 0x32bc33e84d71196 0x5a446b8311166e 0x7dc0fa88cf0012)) (q (w 0x65c51288d104a2 0x1a8c32e830305fe 0xb540d981b50d4a 0xbc1888b370932) (w 0x48469344d7995e 0x25b446580c91102 0x10241f38a330f86 0x29b4463885106e6))) (q (q (w 0x135c02a808500e6 0x6d40d982d5119a 0x19f402c870f0e1a 0x2324026886911a2) (w 0xc0c17f8197144a 0x126435286a30cba 0x32bc0178311166e 0x3c414b82e68193)) (q (w 0x171e1298a6d09af 0x1f6c29b85170c81 0xdcc20483e70f52 0x21403988c710a2) (w 0x2cdc387870d00aa 0x148c320478f8622 0x3243c7825103ee 0xc0c4648197059e))))) (q (q (q (q (w 0x234424c8a2505fe 0x6d44668199005e 0xc4459b867d0b8e 0x7d400440c9995e) (w 0x12661488297032e 0x233c2e3c6cf1bb1 0x1ea43ed85370a32 0x2334464837307ce)) (q (w 0xb8c0cc81b5144a 0x19f4387870d05ce 0x32bc53680f100aa 0x231c03988510812) (w 0x1e3e1888b37010a 0x1fa446b85a30b05 0x14641f387a70d8a 0x1c3c386870906e6))) (q (q (w 0x1cc428840900aa 0xc4459b8085118e 0x233c2938ae70f93 0x65c12781f703c2) (w 0x289418182cf1192 0x21433e8dd902ba 0x3c40b2828f00fe 0x234c3c780c3195e)) (q (w 0x29b401788d10192 0x37620aec311166e 0xb3c70d88218d8a 0x32bc147867d036a) (w 0x29b446888d30f1e 0x131a41bc311166e 0x149c2a288cd0f92 0x23240cb81f7119e)))) (q (q (q (w 0x78451283030d46 0xa3c33e824f1a3e 0x234c3c780c3195e 0x29b401788d10192) (w 0x20dc0ae8311166e 0x9f20aec0c9005e 0x9f60b582e30562 0x2d4c004816d1601)) (q (w 0x16438180d501e2 0xae2351c8c9195e 0x2cdc657878f8366 0x2a6446747c98622) (w 0x3c423580bb0f76 0x1c341b987c901aa 0x32446980590e1e 0x94c0da88cd0332))) (q (q (w 0xc4459b8caf02ba 0x232407d821c8177 0x6cc0da83db0176 0x2cdc657815d04a6) (w 0x3ec54640bb8622 0x6d405d88c70f92 0x32bc0ae82530366 0x1e3a05dc311166e)) (q (w 0x2a1453640c98496 0x86c125c24d02bb 0xb941738303032e 0xaec38a867d0192) (w 0x2ec1888b37195e 0x19f420182e48f1f 0x2cdc0648cae8807 0x92c17347c98622)))))) (q (q (q (q (q (w 0xc0c0cb821b0f92 0xbc3c7840305fe 0x2cdc38a8caf0cfa 0xa7a125c0bb0622) (w 0x5740b580c30c76 0x100c17f87c905ce 0xbc38a8caf0cfa 0x2ec1888b37135e)) (q (w 0x1c0c3fb831a8807 0x494440431b8e12 0x168c18d878f867e 0x87c14f89ad11ae) (w 0x93408c80c303c2 0x9dc0cb815d02d6 0xb9417382ff0606 0x234438a8caf0cfa))) (q (q (w 0x2cdc2f688cf005e 0x191c12580bb0622 0x2cdc65780c90806 0x22064c0bb0622) (w 0x92e07b80f118a2 0x32bc05d87150192 0x3dc6928dc08177 0x4cc09780090366)) (q (w 0x1c5c6578b1f0193 0x32ba201c311166e 0x3261888b370192 0xc4459b81b313c1) (w 0x37ec12947c9995e 0x2cdc05d84030f92 0x5c444047c98622 0x20de0238be08fef)))) (q (q (q (w 0x25b6387870d1485 0x25b41b683730551 0x6640da88cd0a9e 0x3c44648a6d04a6) (w 0x32bc02c80d501f6 0x100c46a8311166e 0xaa605d802f11a2 0x28d24b6c7c902d6)) (q (w 0x32bc34382e5009a 0x2ec154896d00f2 0x2524d0c311166e 0x35c15381030096) (w 0x21a434b869d05ee 0x60439f89311102 0x232c3d787a902fa 0xdcc1ba83e71256))) (q (q (w 0x233410e854f1192 0x164387870d0e06 0x289c4638409195e 0x5940b68311166e) (w 0x2540da89a0812b 0x1cc03f80af10a2 0xaa44b6805514da 0x234459b88d50f92)) (q (w 0x2ec0178caf0622 0x151461e8574805f 0x2be3818ac8812b 0x1dfc17c40bb880a) (w 0x153c48d41038e9a 0x3b468042a9920e 0x48c0b340ed81e2 0xe521bac07905ef))))) (q (q (q (q (w 0x1cfe1fb892512fa 0x3c410e477f808e 0x1f2607d8d7a843b 0x4944b6c0e702c9) (w 0x28d62f48a2c9343 0x18f2521c5ef19bd 0xa3c16f4a678a7a 0x1407b8d96950b)) (q (w 0x2a6668f81d1037e 0x22564c68319a1 0x32aa580cdc10366 0x2d06657831101ee) (w 0x225cdca45118d 0x10145cd4bd981ee 0x2e6a5f0c3f912de 0x25bc5cdc8510812))) (q (q (w 0x36f40b44c2587f2 0x309403988cb0306 0x30965f0896f195e 0x2e6a64ec0791a2d) (w 0xfe44658c9d0306 0x1aaa5cdc96f17c2 0x2e6c6124be18576 0x215420488da9737)) (q (w 0x25ee039897a984b 0x2aae2f980831555 0x19f435582b105c5 0x327e3438d868563) (w 0xb760b482dd1585 0x240e481854f122d 0x3c407b88a70011 0x2a1c0b4816705ba)))) (q (q (q (w 0x60c28388ca85bb 0x200c4d882dd02da 0x9d42a780730bfe 0x64c0ca88cd11aa) (w 0xc44387870d0e06 0x25bc017825700b2 0x19f43438b9b0bea 0xd4437b48a7995e)) (q (w 0x5f446b89911aa6 0x141c49f88cb0c92 0x200c3fe89b11262 0x234c46a854f0bfe) (w 0x1c3c3868703119a 0xbc12b80590622 0x1a0c34387131736 0x229c0b68caf0cfa))) (q (q (w 0x340406182de9007 0xb74536823f01e2 0xbc65783111006 0x24d446a42dd92de) (w 0x1643868703119a 0x1a1c5cd802f04ae 0x24d2401ccaf0cfa 0x95c02c870d0e06)) (q (w 0x200a453cb9b005e 0x24ca16ec2dd0c8e 0x95c02c870d0e06 0x153c401cb9b005e) (w 0x1a1c16e88cd05d2 0x32bc33e88d5195e 0x112422386de85bb 0x27a46a789f708ce))))))) (q (q (q (q (q (q (w 0x2bdc2d187f90ff6 0x26b41b988cf11ae 0x319c4ec85ed0c3a 0x240d980f7020e) (w 0xc4438787090e06 0x95c657805906ba 0x89411082dd1736 0x1b7e4b78a6d005e)) (q (w 0x1b7c11181330091 0x86453684bb119a 0x32bc17f819712de 0x2894464802f03b2) (w 0x904086816a8dbf 0x235a086c0f10486 0x28cc36287f915ee 0x1c341b9815d07ce))) (q (q (w 0x2e6c01782570e1e 0x25bc04288c700aa 0x23242938ae7119e 0x21465782dd05ce) (w 0x25142a5415d92de 0xa5c2e3815c8483 0x1c08380f105ce 0x76417f81970622)) (q (w 0x32bc017896f021a 0xb7451286df000a 0x43411f8d68821b 0x32bc46a86df01e2) (w 0x2a32086c96f005e 0x3124513415d8006 0x3702121cb011b7a 0x9d22e3c23903fe)))) (q (q (q (w 0x28c29381f51076 0x291436586cf0976 0x25f42638167151a 0x21412180030266) (w 0x131a121c9d9118e 0x347a36fc5270c72 0x2c9c66f82750326 0x90446680af1196)) (q (w 0x354464816d0dbe 0xb84001897d02ce 0x86455d804705ca 0x164188823b0472) (w 0xb7412183db1736 0x32bc017896f0bea 0x15e429b46df86ba 0x1eac4ab85fd07c6))) (q (q (w 0x35423587bb0ffe 0x4cc12a816b0332 0x1c3c386870300f2 0x25bc017825700b2) (w 0x5aa3fdc3731736 0x8fc4f0883b81e2 0x2c0248bcdc10012 0x233248bc917000a)) (q (w 0x90c36f84bb0ff6 0x25f4464835d0bea 0xb7448b80790266 0x233c4b78caf005e) (w 0x26c1eb814c8487 0x53602484c30446 0x59c0178715047a 0x8f64b780790266))))) (q (q (q (q (w 0x90c2e386cf0299 0x1e40998167047a 0xbc65788d5122e 0x43608682dd12de) (w 0x5aa0a6c0791bf1 0x32bc172823f0192 0x1a3416e896f005e 0x6d446640c9821a)) (q (w 0x200c155854f05ce 0xba402681d9061e 0x25bc0178caf0192 0x326086868d05ba) (w 0x5b40b881511101 0x27bc465836d16a6 0x11c02088cd164e 0x9542a6854f04ea))) (q (q (w 0x200c0ca82b3056a 0xba40ec830f05aa 0x17d401780590e06 0x1a3420180d51736) (w 0x29b40738869021a 0x3c407b800912de 0x32bc06480fb1192 0x1264293809482a3)) (q (w 0x151431c8718847b 0x8f40c981db053e 0xb842fa802f0622 0x100c12a82dd02a2) (w 0x1cdc536810d0d1a 0x32407880f70012 0x1fe20a8c96f195e 0x231c2ff83730f6a)))) (q (q (q (w 0x544466877f0a9e 0x1c3c386870304aa 0x2e6c017825700b2 0x434346840301aa) (w 0x3dc004896f14da 0x32407d88c901e2 0x19044694151995e 0x14cc3108517047b)) (q (w 0x1fe44f4892908d2 0x229c2a786470bfe 0x6640da82db119a 0x1c3438188c902a2) (w 0xbc12b80590e1e 0x43416e8b9b12de 0x32bc06480fb01aa 0xb9c5a08dba8193))) (q (q (w 0x32bc6e082ab05fe 0x23441358267032e 0x436017896f0192 0x1514120860f1489) (w 0x9540238af482a3 0x1a1c0da810d00f2 0x5442938caf12de 0x1cdc12a804712fa)) (q (w 0x2344086800300f2 0xbc6578687036a 0x303a0a8c0c912de 0x101c05742438d82) (w 0xb763418cde815f 0x2bc46543d7995e 0x14c0b3816d02fa 0x233402c85990b6e)))))) (q (q (q (q (q (w 0x9b4428826702a2 0xbc4b780c911a2 0x2be657897d1192 0x7fc0048dbd1509) (w 0x2bc02444038472 0x100c0b580d51b7a 0xbc1358267032e 0x32bc4be80a7118e)) (q (w 0x54406488d112de 0x16ac63288d6815f 0x1d64465874d0a1a 0x5ac0b381a90d46) (w 0x168430883f900ba 0x153412a81e10b06 0x14dc29881990392 0x1eec3d5895715c6))) (q (q (w 0x1c3c386870908d6 0x21441ad805906ba 0x99c0cb82a104da 0x25bc06488d104d6) (w 0x25f44648373005e 0x5444668519195e 0x2bc4678aaf00bb 0x29c46383d711a6)) (q (w 0x54406488d112de 0x8f2057ccaf12fa 0x5ac06a82d900ba 0x29c46388cf0a46) (w 0xadc155897d02a2 0x99c0cb8caf015e 0x25bc06488d104d6 0xb5439b405d805e)))) (q (q (q (w 0x2bc02e816b1b7a 0x278a02eccaf12de 0x28c402e40af944a 0x31202ec05d0266) (w 0xa3c16f82b5025e 0x174536823f01e2 0x9ac1338197195e 0xbc4b780c911a2)) (q (w 0xb7c13b831a805f 0x208c2ca82e90b42 0xcfc32484bd0992 0x234c12a81e100b2) (w 0x19f446a88810232 0x2a1c34180f702d6 0x6cc560810d0e26 0x1fc1888003195e))) (q (q (w 0x235a02cc02f12de 0x32446880591336 0x2a1c38983111582 0x1fc00181b3021a) (w 0x494657802f12de 0xbc03f80f702d6 0x2342017c96f195e 0x3244b7802f0bce)) (q (w 0x16607789e2805f 0x32ca02ec6cd0659 0x2c1a062c5c10b8a 0x17ac2cb40c989e6) (w 0x5461468196821b 0x6a638b80831561 0x33c2146c54f0d31 0x32c02542d98106))))) (q (q (q (q (w 0x12e0a38145018e 0x2e22063c6810c75 0x17c44d240cb8d02 0x1c3c3818cc2828b) (w 0xc6e1368250828f 0xd6e2cd8c890b39 0x1721aec2890a05 0x1b1c37a405d852a)) (q (w 0x2c0a201c64707af 0x143623a84790752 0xb922cec40915ed 0x9522e2c01b0032) (w 0x17b42cf45c78366 0x16c42f688ec8c83 0x1b7e0da82e08d47 0x1c6c35a8833199d))) (q (q (w 0x110e1b984428e13 0x3442387cd1d0d5d 0xb223acc7150e26 0xc9419542c9850a) (w 0x1dfe18181968657 0xd1419747b585fe 0x1b243ab47fb8d8e 0x200e36286f68eaf)) (q (w 0x20ce36288239696 0x23fa453c28f05c1 0x18b2476c5dd0bb2 0x1af428c8e0f0a12) (w 0x245e3618a128a13 0x318a499c2850a11 0x2af411849358ac6 0x197435549458c5a)))) (q (q (q (w 0x1afc18c496f8cee 0xbc1af88a09337 0x278e2788510934b 0x68c7078aed058d) (w 0x284e142835f0a32 0x15841e3844917c5 0x18c4316839f039a 0x8c429985370b0e)) (q (w 0x1aec28c81eb1426 0x2b8c4ab89cd0bba 0xb1c3ba8ab30ef2 0x1dd61af81a3050a) (w 0x22f23bcc5e1122d 0x252a48bc6bd0d76 0x5c44234a138e46 0x1c8c4a64a8582e6))) (q (q (w 0x2ac60178da6955f 0x7ac0d182310eee 0x22a445c88f511e6 0x1dde47689a511f2) (w 0x151247ccda50ea9 0x109472049a58bc6 0xeac1d989c89577 0xe9c1d789c8957b)) (q (w 0xbc38e8e3c9587 0x8c401a820c95cf 0xbc5bf4035846a 0x2bb609984c2841b) (w 0xa62593c61f0a65 0x784118429983f2 0x59c00c81649683 0x2dfe14182cc9697)))))))) (q (q (q (q (q (q (q (w 0x2e261ab866b1481 0xa2c32b876f1035 0x12c4474428b8546 0x1dbe38981810caf) (w 0x2342474c64718d5 0x68c47f4b9b923a 0x22b611a8979115a 0x2f8e2ef85d911bd)) (q (w 0x81a607c5a31c1d 0xc6a2c8c9af0b22 0x176c1f3431b80e6 0x6044ce4c4986e6) (w 0x2c4e0ca8b12933b 0x31ae38e84091059 0xfca644c5eb07e5 0x132c3ca4cab80d6))) (q (q (w 0x32ce6b28164995f 0x65a2d6c40b0b59 0x1e72661c26504d2 0x2dd2678c4cf0996) (w 0x133c6574b75891e 0x344630e8d1e995f 0x25268bc1e30e61 0x14020ebc54503ae)) (q (w 0xbb43984d1d9aae 0x349e2d78d2585e2 0x28226a4cc3d06d5 0x39c64f4a098242) (w 0x354e03981669a9f 0x160a6abc1ff04a1 0x2144b44d6395c6 0x20b62e6882c92d3)))) (q (q (q (w 0x20b26b2c07d04a1 0x36cc120482d8d6e 0x365e1fc8b8a9b0f 0x369604181b304a5) (w 0x2d526d3c12313f5 0x6b471d4b558ac6 0x342e68587549b93 0x166a538c54d14e1)) (q (w 0x108c28a4df58b6e 0x38665c789dc9bf7 0x375a70dc07316e1 0x6c6aa4dd78ace) (w 0x196e224865a9aab 0x1442507c56d141d 0x10a2715cc4b094e 0x38ee28885130952))) (q (q (w 0x38f6360865d0ded 0x1caa727c6eb0d51 0x368c1f94e518676 0x10145ae4da3924a) (w 0xa36390828c9ca7 0x337a72acc51197d 0xe7c2b04e578cee 0x27722b0c5330a6e)) (q (w 0x1b246984e5989b6 0xbc40cd82c69a63 0x17640f587289cb7 0x2c3c4d94729805e) (w 0x14542798b0e9cbb 0x1d7c28d44f38a26 0x19a45684e5f8e56 0x18b432d86309cc3))))) (q (q (q (q (w 0x398e2908db88cb7 0x18b2732c5a71c1d 0x1f4c0c7851b0c9a 0x39562f58e548c9b) (w 0x399e2da85e10c2d 0x39a60c184330a25 0x19fc29086631a91 0x17a46984d498bd2)) (q (w 0x39ae21086189a63 0x39b670385270a8d 0x367a3c1c7830b3d 0x19f45d34d9f8a9a) (w 0x296610c8a58974f 0x185c30c85c318dd 0x10ae2158e3498df 0x7ac18a4c6f98de))) (q (q (w 0x34c70b8d6e9c6b 0x39be0da8c9f05c2 0x39c615b82b30de9 0x2e8e34381dd1745) (w 0x3522121c2910485 0x1a0c1214d498b76 0x1fd63fa85b28487 0x15962b284310c31)) (q (w 0xab615682b305c1 0x2f9a1b8c3710a61 0x6ac68f4e738d9e 0x39de58785109ceb) (w 0x266a0c4c1891c75 0x2afe0f58979157e 0x184a71dc42f1339 0x294447f43e587ca)))) (q (q (q (w 0x101c472497592ea 0x294628185050906 0xcbc199821b06b1 0x39ee129888e9cf3) (w 0x95c02a8199045a 0x2d9603e8b64845b 0x39f635b86b51215 0x2fea73fc3731599)) (q (w 0x217a740c2290442 0x294652885030906 0x3a0e4458e4b19dd 0x134448d8c2719dd) (w 0x216a528ca511d06 0x19be3378853080a 0x214e2ef85dd11b9 0x51e2688289028d))) (q (q (w 0x12da144c48510d1 0x1ab4355844f0766 0x15bc138861890b7 0x2b1c4344cef884a) (w 0x9a40d58252958f 0x17740d189ea84d3 0x3a0e0e88c6293d7 0x65a385c70b0f85)) (q (w 0x2382742c26f04e2 0x2142743c5df0ba6 0x10d2744c8c700be 0x1da46244e8b879e) (w 0x6c468f47698346 0x3a3e2b186ae9d1b 0x3a460cb81510ff5 0xb92471c6bd11c5)))))) (q (q (q (q (q (w 0xa141064e9383aa 0x28cc4f484429d2b 0x2a60d180a89d2f 0x45a1a0cbc50681) (w 0x267c4404bc59d26 0xbee4fc82fa933f 0x22ca4fcc43b0f25 0x8640cb4e938d7a)) (q (w 0x3a6e0d18ba89d33 0x245c46086bf1215 0x3a7635d890e9217 0x230e46186bf1219) (w 0x231245ec6b91179 0x2422486c6bf0d6e 0x162484c8bf03d6 0x22fa61bc0ef186e))) (q (q (w 0x1af474a48bf9b36 0x1af435c89189b37 0x231435a88c09d2b 0xd9c61b48c19d2a) (w 0x3a5628c8e0e986f 0x21ae435849311c9 0x2122681c2ff1a05 0x2126542886302ea)) (q (w 0x246e43d84931235 0x21ee43d848511e1 0x1414435840510e9 0x22f2435c4fd0a06) (w 0x113460548bd921a 0x39f474e891891e3 0x2a163438cd49233 0x22f648688bd121d)))) (q (q (q (w 0x35ea486c4eb0255 0x243e17284790046 0x12fa66ac4051299 0x114c3394e7d8252) (w 0x24545a189108ce7 0x64c3438e8c9223 0x24464888912922b 0x12e2489c9411515)) (q (w 0x12e623a84790752 0x15c2545c54f1225 0x157c41c89410dae 0x23c22b8c4050a9e) (w 0x157c40f840b0822 0x153c4a08aaf168a 0x141c11787c28817 0x11bc595422f880a))) (q (q (w 0x258c6ed48f18042 0xe824b1c2610bba 0x2cae2a7841304c2 0x1d441b185af16dd) (w 0x194c32a82f90f02 0x16b440f893f1226 0xbe64a087f90a9e 0xaf65cb82bd1a3d)) (q (w 0x15122d7c2610f95 0x1e0634381b103b6 0x392a1c9cc370725 0x27f25b7cc2709a2) (w 0x121444249fd8246 0x1714004486390c6 0x5940b481230b8b 0x2216531868317b2))))) (q (q (q (q (w 0x3702531c6cb14cd 0x2faa533c0090372 0x19242af4b9781ee 0x309e3658c5097b3) (w 0x1b240658bc10971 0x30de03d816a9783 0x2ba063c6cb018d 0x8ac5cd40af81f6)) (q (w 0x392e0bc8a089737 0xc6218bc02f062d 0xbc18e4319805e 0xc560178314863b) (w 0x2cba4bcc02f12f1 0x17c44ca4b2f8d9a 0x266e017899a932b 0xc6a351c6d10d45))) (q (q (w 0x13ec624431b8bce 0x15962f185649893 0x33ba6fac5eb1be9 0x5ec6d34cef8bca) (w 0x31660178c589b4f 0x24da158c2ff0561 0x177c70f49378bd2 0x3a362f5815c9c3f)) (q (w 0xcaa2d6c71d0b59 0x13e45ba432b935e 0x2dd62f88e6e89f3 0x2afa712c7211c49) (w 0x176c73f4abf805e 0x38d635f8e349cdf 0x34ca595c7211655 0x13b44c04d338d72)))) (q (q (q (w 0xff62e883fc89db 0x27fa062c1950189 0xbc3c64981825a 0x24d633c89348f1b) (w 0x283a394c6bf0e51 0xd7c4f549ff86ce 0x2a62ed80a893d7 0x24f2507c02f1701)) (q (w 0xbc456493d8e46 0x1f2e39287ca915b 0x243a5c0c02f1a15 0x1a24618490f8d12) (w 0x31ae2eb8c6a9a17 0x29423b4c5db0ed1 0x1c8c68e44f789ee 0x12e0b7804a94a3))) (q (q (w 0x110a68ec4fb1d2d 0x1b2431d44438bb6 0xfda31dc5210cfe 0x1a0c5974e7f8bd6) (w 0x35362f98d4c965f 0x2e724cac6871329 0xbc1644b9d8b9e 0x13e639184f88593)) (q (w 0x396a5bac68716e9 0x173c7124e5b86be 0x38d60178e349c4b 0x322a276c66309d9) (w 0x178c49a4c8b875e 0x22b647688ac926b 0x31ba416c71d1059 0x1adc6354c6f84de))))))) (q (q (q (q (q (q (w 0x1da61af876898d7 0x3872221c4fb0885 0x87c0cb44fb86ce 0x3a5e55c8b449c3b) (w 0x31965a284c918c9 0x16ba74ec6871469 0x2f046bd4e9f8a9e 0x3a8639c83169783)) (q (w 0x10c34480ed0b89 0x171607d816502d2 0xfe4751c54d0c35 0x17945164ea584ae) (w 0x3aa61b68e7e9d4f 0x217642e86bd109d 0x7ac484826110b1 0x1a1c0768a6690b3))) (q (q (w 0x299e6d380089213 0xaa2755c7ff1c49 0x312a154c9131686 0x37fa625c5110952) (w 0x168c607879b1306 0x3ab62048c489bff 0x2523c6c4090f19 0x3abe34381b50be2)) (q (w 0x248448085db11c1 0x244c154890291c3 0x17b43688e108553 0x23cc2ed88da9203) (w 0x239e2ed88e69207 0x24862f686cf0b2d 0x2442708c07d1d19 0x26bc32242a98552)))) (q (q (q (w 0x3ac62f687189223 0x2a2a759c6b3117a 0x1d5c4ba4a8b8b9e 0x17b43ab4eb58b96) (w 0x3ae63658b569d6f 0x115a75dcd7902d1 0xb9458081b300f2 0x3ec0578a250526)) (q (w 0x17b464d4ebd8d12 0x166411d83f29937 0x2c1c5c84ebf8bda 0x64c73a4ec198ae) (w 0x1e36130878c9ceb 0x241a761c5d711b9 0x388412748e791ce 0x22e435f88f4920f))) (q (q (w 0x38860cc8ba891eb 0xd72762c05f12f1 0x28942e2435d89a2 0x3b260ff8dbc9d8f) (w 0x2382765c9e102cd 0x1a46ab4ecd951a 0x3b3e03e8a8c9aaf 0x207c43b854f1b69)) (q (w 0x124c438891b10ea 0x3122154c2a91282 0x3a7c4284877880a 0x223c6dac8cd11a2) (w 0xd744404e9f912e 0x369c46888d711a6 0x19c428435d9d3e 0xd740b6817502ce))))) (q (q (q (q (w 0xd7600488690262 0x234a768c1d5037d 0x225ecc8d717b2 0x5d44284ed39786) (w 0xcbc0c98afa9dab 0xb7c0bd8713037e 0x3c40968d0105c6 0x4b46804afb8526)) (q (w 0x23345ec88d09daf 0x3b6659b88c117b3 0xa4c078898105bd 0x29b451181669303) (w 0x3b5e0b68ed702da 0x22ca76dc14f0981 0x3b7e6bf8edd805e 0x230427e845917b2))) (q (q (w 0xa544884ee19afe 0x2a92488c6830d9a 0x2a9614a86830fda 0x3b8e0998af51dc1) (w 0x3b8c004812f15e9 0x8ac4ec4ee19dc2 0x3b960bd8d009dc7 0x3b8e66a8ee305b9)) (q (w 0x124c057829306b9 0x3b8475e8ee110d2 0xd6c6d785c8815f 0xd7629281390402) (w 0x172614980f51039 0x24359835d1231 0x124c434435d97b2 0x3b842e4835d1b5f)))) (q (q (q (w 0x168c152435d815e 0x122c48d887510e6 0x20c434a86930926 0x25041548bd90ff2) (w 0xa9627e89751232 0x3ec154cbd30011 0xa9464d835c8d2b 0x2be7708689015e)) (q (w 0xa5448880fb1039 0x2be77080af16be 0xa945298daf1db1 0x2d12152c6891dba) (w 0x3b841528edd183a 0x2f021aec0af112e 0xd7445e8cd101f6 0x3b84152868909fa))) (q (q (w 0x24b434a435d815e 0x3b84344835d02da 0x3ad477188d086bb 0x5a40428d788d2b) (w 0x3acc34a816d01f6 0xa9476e868906ba 0x2be6d780af1dc2 0x227c44d81471139)) (q (w 0x5e46da884b10fa 0x4c40b28161028f 0x2bec0a341618e1a 0x1c340b080091416) (w 0x220a3c0e7009a 0x282c15441618086 0x51e073814702da 0x22152c0e71435)))))) (q (q (q (q (q (w 0xaa607389811436 0x51e0578147009a 0x5b40738a6d02d1 0x1146b68db686bb) (w 0x6445e2816b02f2 0xb9400481bf0262 0x11ec0268a5505c6 0x2234ac8ef01ce)) (q (w 0xa960268a55054a 0x1340a382a90d29 0x1ad45ec4147815e 0x3252154c8d711a6) (w 0x1a560708a550f12 0xd720a3c1470551 0x23221aec16d1416 0x11ec47787899862))) (q (q (w 0x51c057881d8906 0x24440738aa4828f 0x51e057814716be 0x2daa425cd0b1191) (w 0x3b74154487380e6 0xaa6057881d028e 0x78428b86c90219 0x168c1188533119e)) (q (w 0x1e6c0ce825f0b42 0x231c3ff89cd12ae 0x1ae42b88ae705f2 0x233446b88b30a9e) (w 0x40415f8897111e 0x2bc0a382a91dba 0x168c0e58eaa821b 0x233c17c8a8b15ce)))) (q (q (q (w 0x3ad446688d71166 0xafc0868eb71d66 0xaa476e86830202 0x43646880af028e) (w 0x43423d84830f11 0x2be05782a90d06 0x2414987ed1929 0x3b4a086c16b00ce)) (q (w 0x3a7c086814781e2 0x19c004410d9446 0x24b40b3819d90a2 0x288c086816d02ea) (w 0x2a44463410d90d2 0x35407880bb0012 0xaa634488c9119a 0x5ac03a822f118d))) (q (q (w 0x153c4478e9f0552 0xaa634488c9119a 0x5d40b38d010339 0x21a408682a902da) (w 0x36d2086ca2311a6 0x4344b6816d02fe 0x436511888f0e1a 0x5e403d8ed10725)) (q (w 0x2894763800905ca 0x1a54077845708ee 0x124c47788c910d2 0x436086847b0906) (w 0x148c59786ef0985 0x4c40bacb11065e 0xa5455280f10012 0x43605786c7021a))))) (q (q (q (q (w 0x7ec4638b65032d 0x2405d83450692 0x288c07888c91652 0x67606a86c71d7a) (w 0x1cc449483710f39 0x169c3e182a70c96 0x141c5ae8bb90b4a 0x231c28c840519da)) (q (w 0x1a8c0e28b65119e 0xccc1a482db02a2 0x153c363870d1652 0x2142154c13903f6) (w 0x76454e825300ee 0x231c0d582e105d2 0xccc05d8df313b2 0x3d405f87fb1192))) (q (q (w 0x35415480091ade 0x231a154c22b0d8e 0x6ac5b28b091ca6 0xcc41a48e9085c3) (w 0xb8409cc1390d8e 0xfd446342e183f6 0xfe42028247048a 0x253c5ae832506da)) (q (w 0x6640d582e9061e 0x241498c9505c6 0x1b1c38682a905c2 0x91e76b88690a9e) (w 0x231a0ceced70339 0x1dc46342a99d9e 0x2d741298851080a 0xb7c17481d9153a)))) (q (q (q (w 0x1fec6f942e18356 0x4dc17cc6c70666 0x2414982e10663 0x91c38b819d1436) (w 0x67646688691dae 0x2405d89d90551 0x35407780e11192 0x4e205dc8cd0456)) (q (w 0x214209cc1fb0356 0x95412b80690f96 0x4e4172871701a6 0xcc209cc70d03f6) (w 0x2414982df0356 0x67402680bb0272 0x21a209cc8cd0a9e 0x91e24988ef054a))) (q (q (w 0x91c0ce835d0271 0x93209cc52511a6 0xd1416d818b1986 0x2ca419981670696) (w 0x7ec50d813100f2 0x62a098c6c709fa 0x5ac0b2834b00e6 0xa4c078812d065e)) (q (w 0x1b1c27e81310012 0x13405d82e2825b 0x2ee14a8683025a 0x2324434804d00b1) (w 0x2ea026c4830926 0x4e414a804d1dae 0xbc45980af021a 0xa540ba404d91a2))))))))) (q (q (q (q (q (q (q (q (w 0x2ee033816a80b3 0x16bc42880091446 0x21a424988cd0a9e 0x4360a3888f112e) (w 0x231c511807502d5 0x4342e488c9045e 0x21440a38aa511a6 0x153c44788970b5e)) (q (w 0x4364348493119a 0x2204511834b1965 0x21a4086816d02e2 0x2f543ee410d8d8e) (w 0x23bc51988c90d2a 0x16bc3fc847b0906 0x5fc42884131656 0x288c073896d02d6))) (q (q (w 0x4b644788cd0a9e 0x4b40b68a2312d9 0x43644b80af021a 0x234202cc6c700b1) (w 0x238c45a410d821a 0x4c676a8868825b 0x4e60b6896d13f6 0x23bc4648c3110d1)) (q (w 0x51e23d84830926 0x32fa0bacd8b015d 0x336c464419d8bd6 0x2d12117c47b0906) (w 0x11d446442479832 0x93623d848311de 0x10141b68b39118d 0x191c5dc895107f2)))) (q (q (q (w 0x1a0c322863f0a2e 0x1afc35e88cf11a6 0x2fc12682470d66 0x22cc09980090186) (w 0x21a2123c8cd0a9e 0x5a444080e702e2 0xa96021816d0246 0x91e5188897048e)) (q (w 0x11ec241884b10e1 0xb6e38b82e48553 0x134057824702e9 0x3b32086c8d1021a) (w 0x2cd463241758b96 0x25f4073845902ea 0x2bc27e807902d6 0x5d6099810d009a))) (q (q (w 0x23bc46480f51929 0x1dc13442478906 0x2cb44ec88c710a2 0xbe40d5824719aa) (w 0x1f0c11580090526 0x1a2445341ab9282 0x41c23381971192 0x29345ce81990c42)) (q (w 0x1dc13483f506da 0xfe44ec88c710a2 0x2abc66a8b2d05d2 0x8ac545855f0816) (w 0x210c3de89410f86 0x24117883f0fb6 0x11ac06a8a26845f 0x1dc2f983f506da))))) (q (q (q (q (w 0x1ef41fc885711ba 0x23244218aaf19aa 0x335451388dc848f 0x24154824701ea) (w 0x1b5427e81ab045e 0x5d4086804d015e 0x91e0788a268357 0x4340d5800911c2)) (q (w 0x1aec46941ab82ea 0x104c5c642a9919e 0x132403b85a110ba 0x1acc25e8a8d0b2a) (w 0x1de29285ed0e0a 0x4b43598bdb19d9 0x1de2f6852500ee 0x2882096cb350355))) (q (q (w 0x8ba0d5c12d02ea 0x1b540d588cd0b9e 0x5d4086804d015e 0xba428b8826809b) (w 0xb8c32286470332 0x2be341863f05ce 0x35ea03bc0771215 0x242c03b86891972)) (q (w 0x1c14359854f015e 0x2fc09b88cd049a 0x4b402680090186 0x2812026c10d02ea) (w 0x434680800902da 0x28c203bc04d02da 0x23440268077054a 0x1de3628d82809b)))) (q (q (q (w 0x355a057c683019d 0x13446a40cf8bda 0x4360bc896c809b 0x233a029c41700a5) (w 0x233a096c8cd0baa 0x4de46688d312b2 0x3a5a0bac649185d 0x223c46685dd028e)) (q (w 0x202c2c141ab966e 0x14640f583f90a9a 0x51c467894d0d2e 0x1fa40d587150d9e) (w 0x31643248b79103e 0x22cc46988d70bba 0x6ae59b888f119a 0x132117cda11689))) (q (q (w 0x30b20d5cd7d0356 0x165426185a10992 0x22cc0178e97025a 0x4b4117424d8c92) (w 0x22cc017824d0d9e 0x1494469814711ae 0x176c45a41478bce 0x51c0d5422f9176)) (q (w 0x51e6c5804d1afa 0x51a0d5c7c7118d 0x3b0c47f414795ea 0xb862f38a2c849b) (w 0xfba0a3cb35028d 0x134444042f995a2 0x27840a3432f91ae 0xcc64aa8318828f)))))) (q (q (q (q (q (w 0x9342ea85db11bd 0xd2e0218a8c849b 0x23344598e9511a5 0x30c322435d919e) (w 0x340409c800886e3 0xa94004413982da 0x4e60b68e490272 0x51a152c07711ad)) (q (w 0x5cc42841398272 0x11044fc41479102 0x17942128caa8727 0x11de0028c6688af) (w 0x6cc04185f31581 0x3f43448b0a8ae3 0x16be3628bfc8b4f 0x18fa2e4c133186d))) (q (q (w 0x3440ab46218cc6 0x55e01583b881a3 0x2a32325c6c51559 0x1c54546466380f6) (w 0x322c21b4695898e 0x1aee03d83f28d47 0x12fa386cba31229 0x315c5834789817e)) (q (w 0x1f1e4a182c88f37 0x1e320acc159097d 0xfc027478d80be 0x13e09a8cb2807f) (w 0x143a3e5c0f917d5 0x3cc23a47ed8ec6 0x1fee3678dac81e7 0x21b2405c56318e9)))) (q (q (q (w 0x24d42b189a503a2 0x209e0cc8ab0903b 0x158c336830b0d5d 0x212e2f18bad1742) (w 0x13a42bc1fb1a7d 0x1a2c31f404f8da6 0x21760928b3a8d17 0x2792436c6cf18a1)) (q (w 0x315c58748718d86 0x21f656388a290eb 0x1c6244dc26d10a1 0x19845d6489d8bce) (w 0x231c2eb88ce913f 0x68c3b382368baf 0x176c4664767813a 0xf545e348dd918e))) (q (q (w 0x3043e843d5879e 0x237e38e88d08fa3 0x228a471ca3d11a1 0x23fe04e887d170a) (w 0x301a2b2c26d0ac9 0x1f3a488c5b50bc2 0x234248ac2771d42 0x4c446549198e4a)) (q (w 0x231c41c88d08263 0x24b651b88d69237 0x152a037c1b700dd 0x250e2f8838d036e) (w 0x235a4a7c5f11b91 0x113c5c848df91be 0x255612b8b4092a3 0x260621781830a29))))) (q (q (q (q (w 0x1daa4fcc0e91d75 0x21445cd840900be 0x3a45b5476b91a2 0x1c2e28b870a93f7) (w 0x282e2f0856f0c21 0x176656804700b9 0x119a1a1c09d0685 0x2742834467813a)) (q (w 0x140e04e85028a0f 0x1402282c09d0a09 0x2742354501813a 0x11b604e846c88d7) (w 0xf9a234c09d08d1 0x2741f143e7813a 0xfa604e83e887c7 0x2cb250dc09d1689))) (q (q (w 0x2745a14a21813a 0x28de04e8b5c944b 0x2e1a51ec09d1709 0x2744a04a55813a) (w 0x252604e89489283 0x20fa3aac09d0ea9 0x2745bc483f813a 0x210e04e88429523)) (q (w 0xefa388c09d0e21 0x27460a43bf813a 0x283e04e8a0e953b 0x2f22556c09d182d) (w 0x2746094ac7813a 0x2c4604e8c6095f7 0x316239ac09d0e69 0x2744a64b2d813a)))) (q (q (q (w 0xff604e83fc929b 0x25621c2c09d0709 0x2746474959813a 0x2cde04e8bb8965f) (w 0x38b249ec09d1279 0x2744a54b41813a 0x157e04e855e9297 0x832384c09d0e11)) (q (w 0x274635420d813a 0x2abe04e8aae9687 0x2b9a509c09d1425 0x2743944ae7813a) (w 0x20b604e882c8e53 0x23e2528c09d14a1 0x2744f548f9813a 0x1da604e876893d7))) (q (q (w 0x21aa5a2c09d1701 0x2746cd486b813a 0x102e04e840a96bb 0x258a545c09d1515) (w 0x2746ee4963813a 0x244e04e891296cb 0x5d25bcc09d16f5 0x27409c4175813a)) (q (w 0x4de04e81368273 0x3352026c09d0099 0x1704387409d813a 0x1c3e5fd8b550ac6) (w 0x223a2e3c0190b8d 0x2dee02a805f04a2 0x1f7c5c0c7bd08d5 0x228c466853101b2))))))) (q (q (q (q (q (q (w 0x2e1637f81ab10d2 0x12742f284211979 0x88c0a4803e970f 0xfe30b83d90136) (w 0x9ca04dc33f1451 0xfcc04c8149948a 0xf665928e568447 0x28a62dc8a590c2d)) (q (w 0x38d21ecc3d911a5 0x233c44088b3067e 0x8940cb4a5991ae 0x10b44ff8dd503b2) (w 0x7645a6861a964b 0xe5c0ab4b8d8322 0xe5e07d80f702af 0x1e2c12e87430095))) (q (q (w 0x12e19f87c1157e 0x1d0e00e80130771 0x233c428804b1165 0x46409a89911102) (w 0x1324005874302d6 0x12c61380088097 0xc2c05783971d12 0x2e340c1899d10d2)) (q (w 0x38342f185e7111e 0x198459285e50bc2 0x15b44d986a90d5e 0x13843b184ad085a) (w 0xf64469867709fa 0x94400d81c08097 0xf666a086b0872f 0x9466fb8d5504a1)))) (q (q (q (w 0x1e7216bc6c705ad 0xc2a246c48d0922 0x162c5fd4491856e 0xc2c42581d90a4e) (w 0x121c356478b8e32 0x28c0b3484b85fe 0x2afe2f38d38933b 0x2d52592c1d91ce9)) (q (w 0x2d42243c2ff090e 0x17046af4b518bc6 0x2ee63348bac971b 0x2f065e8822516a1) (w 0x9f25e2c0051af5 0x129423a427d8d4a 0x49e0938164894b 0x120c42189b10a01))) (q (q (w 0x37c0044bc98e46 0x2f5603c8abe97a7 0x52e288814b0221 0x20da5ecc3d106b5) (w 0x7ac5074837800e 0x2fae1b28d6097b7 0x2ff61d783a91671 0x2fc1994c13999a)) (q (w 0x1a1c2a543338526 0x305e07e8008982b 0x12260cc13911a9 0x235a024c3f300a6) (w 0x1b4469540538c92 0x16476d8358983b 0x305202cc6cd195a 0x10845e04359836a))))) (q (q (q (q (w 0x1cee324873a985b 0x2b244dc89b111d 0x2eb2056c221044e 0x12fa113c5631a82) (w 0x2c3c2138513007e 0xfe1ab88df125a 0x21d61ab88751259 0x6cc45180d91a1d)) (q (w 0x4bc56080090332 0xcfc25f81190266 0x179c37e8c551166 0x232402a8e89111e) (w 0x39a42588869093a 0x1d8c289817d1102 0x21d45878427095a 0x24b446f804b11ae))) (q (q (w 0x95c0284c2f86ae 0x27b43ed89790a62 0x1bfc1ae87ef0fd6 0x233c46685190c3a) (w 0x24b446f804b10ea 0x228a028c8b306ae 0x30c606a80d90562 0x2eec3f181c90e99)) (q (w 0x14c437f85370746 0x255c571858303ce 0x30c4235892b0f76 0x261413581970542) (w 0x1a342fa86ff0dfa 0x170c028888f1166 0x324c38a803f0b42 0x12c467851918aa)))) (q (q (q (w 0x12c44348875119a 0x237c23d8b0f1192 0x6ac61784ad0ec6 0x24ae1ab892d093a) (w 0x2e140188e4715d5 0x223c495854d0ade 0xfc2d085c300a2 0x30bc62a8c930e2a)) (q (w 0x23340d5838f0a32 0x1274464847b0096 0x39a443a88cf0962 0x24b458784ad0ec6) (w 0x31d201fc35711be 0x1462b185e30cf2 0x21d4293849d007e 0x24b446f804b0c3a))) (q (q (w 0x744111403f86ae 0x158c6168b51134a 0x17945d98b870e26 0x149c3b18513007e) (w 0x2c3c256842710ea 0x24b446f804b0c3a 0x19cc1ec403f86ae 0x3262111c19303b2)) (q (w 0x32242cf80990476 0x31e45ad87130446 0x179421089a31cd6 0xfc4048c7b0a4a) (w 0x24b446f804b0c3a 0x237c40489df06ae 0xe3e01f8357125a 0xd5c06c818110d1)))))) (q (q (q (q (q (w 0x220419f86e6884f 0xba41ec864711ae 0x254c4da88310592 0x131c08c831d0f0e) (w 0x132437e859f03c2 0x16843678c7b0a4a 0x1454213856d1baa 0x228c45982851192)) (q (w 0x143c3b18c7d0cfa 0xfc1ab804b0c3a 0xee21ecc92d11be 0x109e0e080150a82) (w 0xd5c28a818304e5 0x16c41ec45c3807e 0x16e411184270b86 0x15b46ea89ff0cfa))) (q (q (w 0x143c63d876318fa 0xfc1ab804b0c3a 0x14540be892d11be 0x2d6a1ecc03f06ae) (w 0xfc1ab850f13be 0x55a2dcc92d11be 0x1d0c11180990302 0xf643b1856d13fe)) (q (w 0x14542878c7b0b72 0x24b446f804b0c3a 0x2661c7803f06ae 0x55e46f8e5906ad) (w 0x1e62111c235111d 0x2621ecc09902ae 0x12f41ab88df1cb2 0xdcc3ac88cc8b73)))) (q (q (q (w 0x232449688df06da 0xb9a2e1c38f118e 0x191c316827702b2 0x6640ab86a90a22) (w 0x39bc29b854d1146 0xfc37e85190a62 0x2acc38988cf1192 0xf9c3d487db0f4e)) (q (w 0x18741ec85270b86 0x231c37f892d0096 0xd5c46f84331d12 0x55e04c83f9071e) (w 0xb9c3c48a07032d 0x9dc14281991146 0x2acc3ed862d0a6e 0x1bfc37e87a70f52))) (q (q (w 0x31e446785190b86 0xfc354866d0c8e 0x1b4c71188b313ba 0x2fe44668157111e) (w 0x18741ec85270e26 0xd5c04c842d0096 0x56646f892d071e 0x65c1338d8d157d)) (q (w 0x388c0ac83e700aa 0xfe446386ff0da6 0x23340ab888f0b86 0x18741ec852717f2) (w 0x19b41c7842d0096 0x24b401f87130d52 0xd5c46f809913ba 0x6cc16a82b882b3))))) (q (q (q (q (w 0x22cc0cc8ab11146 0xf9c02a86d304a6 0x1f843ef877d0f5a 0x5642a6860f0a62) (w 0x1bfc1748157111e 0x14642e183f9118e 0x149c3898bf9119a 0xe3c04c842d0c3a)) (q (w 0x237c02583d9119e 0x228a0abc357125a 0xa140fa812f1602 0x22cc4478197097e) (w 0x18b43698e8916f6 0x1f643d68ab307ce 0x114c33685310fbe 0x15342b7860f0c8e))) (q (q (w 0x14640ab86af0d5a 0x1c4c2e18bf9119a 0x231c01f86ff0dfa 0x277421683f9071e) (w 0x149c04c843310a2 0x24b446f804b0c3a 0x16e41ec88cf06ae 0x187463c84bc8133)) (q (w 0x26438b8715007e 0xd5c49688df0096 0x55c30287ec82af 0x187404c871718fa) (w 0xd5c49688df0096 0x178c5c84099807e 0x2ef20abc67b0bca 0x12c30e867b18fa)))) (q (q (q (w 0x1084496803f0132 0x1e2a0acc35711be 0x19b423a810501f6 0x55c0ac8bad1d1e) (w 0x12c30e867b18fa 0x2774496803f0132 0x25420abc35711be 0x27740ab849518f6)) (q (w 0x26433d8c7d0842 0xfc1ab804b0c3a 0x31f43f688df125a 0x187401f80990cf6) (w 0xd5c46f892d0096 0x12e48c88ca807f 0x233c46987751145 0x55e4478099919a))) (q (q (w 0x38a41eb8349032d 0x344c4714159807e 0x56216ac03f1482 0x5540ae43578ade) (w 0x19dc354415d840e 0x22cc1928c86871f 0x1c4c33e86770132 0x37da1ebc2e90d1a)) (q (w 0xf5c4478321072e 0x39021cbc5f50cfa 0x320a1ebc56f03b2 0x65a1ecc03f171a) (w 0xfc37c8ae5171a 0x374c2b68e4e885b 0x2794025445395aa 0x170e0c982748b73)))))))) (q (q (q (q (q (q (q (w 0x16e601f86c50b71 0xba44598e2302ad 0x15bc1eb86b082af 0x19ce608803e8c0b) (w 0x1bac30281491c81 0xb542b68dd30b82 0xfc3398ad5083a 0x12b402541498b72)) (q (w 0xf5c1ec42d591c6 0xbe21ecca410bca 0xd9c1d482d50bca 0x52601f8d610292) (w 0x26216ac2770639 0x19dc67d42f98f6a 0x1b9e65d8148863b 0x2d542df84971979))) (q (q (w 0x65c5c486f707b2 0xfc2f2842d0b82 0x29040a4804b19de 0x19ec5c947438dce) (w 0x1d0c35886ad0ada 0x2e2437b83d916aa 0x33bc21685c1032e 0x1b9c520804b0bca)) (q (w 0x12a1ecc03f0292 0x10b60a484250846 0x52402585e516d9 0xfc1ec84df085a) (w 0x52601f86c5085a 0x227444743d9918e 0x65c6428099085b 0x1aac2e082e903b2)))) (q (q (q (w 0x17d434686110c32 0x12c2918db90d8a 0x2132373c03f1482 0x27b43ed89791cde) (w 0x223c1ae87ef0fd6 0xf64025827104d6 0x233446985190622 0x2f923a1c257119e)) (q (w 0x2eec030800f0882 0x1f6c4bc823108ce 0x1fbc3f589ed0f72 0x1c0c37f81eb06ba) (w 0x12c2fa8a410d1a 0x233c46985190622 0xc461ec88cd06e6 0x1d6606a8ab702d1))) (q (q (w 0x7243f181e70e99 0x14c429b8bbb0b06 0x11ac3dd895715c6 0xa84675818b0eb2) (w 0x1bf433e8743032e 0x12c2fa868d0dfe 0x12cc46788d30a32 0x13ac1ec88cd06e6)) (q (w 0x223c01f86c5097a 0x290425088c90622 0x1d0e23d839904ae 0x12f43a186eb0dcd) (w 0xecc6ea85a10b82 0x1b146dc8d6114ae 0x12c520803f0a46 0x338c56a8d148dcf))))) (q (q (q (q (w 0xfc37386c3188e 0x562373c04b1482 0x16d44c98a0b0d42 0x1d0e0258a41007e) (w 0x290430886a106ad 0x28b401f47758096 0x1f8c0f2874c8f0f 0x14dc5dd85830392)) (q (w 0x1bf44ab8ae30a62 0x55450847898dfe 0x1eec23580d51b6e 0x196a0aac88f0f12) (w 0x7843b8832d04ee 0x2acc5dd85830fc6 0x1eec3db895715c6 0x33ac0c5875908d6))) (q (q (w 0x1bfc37e82a102aa 0x17d4346847b0daa 0x23241b986c70096 0xfc486839907b2) (w 0x290433b88d30a32 0x9ac6e14155919e 0x1bc40aa8197190e 0x1b1c33e8677097a)) (q (w 0x125c63b85c10b42 0x290401f804b0b7e 0x1b1e37584bc82ab 0x358452b81550f0d) (w 0x1b9c45987430eea 0x556025803f119a 0x7640cb82ab0c7d 0x149c32e86c112de)))) (q (q (q (w 0x264c2df849718ea 0x158c5a88bd11782 0x52401f81550cf2 0xfa0aac04b1482) (w 0xba417c8a41063a 0x17d4520868d0d56 0x38342f085e30e2e 0x22cc02585e7111e)) (q (w 0xbf65e182fc85f3 0xbf4192877f190d 0x1b1c2e084bd0de2 0x290438a804b0bc2) (w 0x1aac17c831d007e 0x290401f85c10d8e 0x12c70687170e2a 0x29046ef815885fb))) (q (q (w 0x6446e18db682b3 0xc7602585e70bc2 0xc960cb82191b6d 0x56425e86ef063a) (w 0x1c54520803f1c52 0xbe218ec2fd0e2e 0x19744d686ab8442 0x95c18e88b30622)) (q (w 0x128446482fd0c36 0x11ec01f83990766 0x223c2f085e31482 0xbf602581550bce) (w 0x1bcc419860105f1 0x1c54025803f15aa 0x9dc40a88a285f3 0x16fc49985090c36)))))) (q (q (q (q (q (w 0x1a84352836b11a6 0xbe432386690cba 0x1c5c520803f1166 0x178446785e3119a) (w 0x12c0aa85e7111e 0x4d455142f985fa 0x178438a8ad5186a 0xc4601f804b0bce)) (q (w 0xc4456a8ce90df1 0xfc334836b0b7e 0x12c0aa87151482 0x562188c2f905fa) (w 0x1c5c02586070c06 0x29041ab861a82b3 0x16fc69b431d8096 0xbe41888159063a))) (q (q (w 0x55438a803f05fa 0x27cc37942f98096 0x290430d86a10766 0xbe42d08b230096) (w 0xbf601f81550e2a 0xfc0ac86ab0de9 0x56602586070e2a 0x1bf40d182851289)) (q (w 0x228a188c7030dfe 0x22cc0f583111532 0x234c28c8257111e 0x3a24119431d919a) (w 0x3a14316881113da 0x1c0c37f86fd04ee 0xd5e12b804b0292 0x39bc46484a11ac1)))) (q (q (q (w 0x68c11887650fb6 0x1bfc1ab88151146 0x179c447871707b2 0x19ac32382570e06) (w 0x197446985190d4a 0xbe42d082fd02b2 0x178c4668a41007e 0x12c0aa85e1119e)) (q (w 0x125c3b488c886af 0x7b41e083cb00c6 0x18b405b827b0fea 0x17d436a86fd0c56) (w 0x234c28c825707b2 0x228c44781e5119a 0x78416b8197038a 0x1974352831d06ae))) (q (q (w 0x179c2f088cf0c8e 0x19ac38b804b0bc6 0xbe42d082fd02b2 0x71601f8a4102aa) (w 0x20444f68e890469 0x68c0cb8271038a 0x52437f88a305ae 0x95c381888f119a)) (q (w 0x19ac32e86a5063a 0x564323803f1482 0x233c17e82f90b42 0x12c2f185e70bc2) (w 0xd5c0f081550e2e 0x5260a48e88838b 0xdcc16d80fb1191 0x52411a83e90332))))) (q (q (q (q (w 0x204440689ed0f56 0x205413b8e850c5a 0x14641ab857b038a 0x19ac32e86a511a6) (w 0xbf412b81590c8e 0x233c44782f90b42 0x178c2f085e7119a 0x1bfc37e81550e2e)) (q (w 0x12c520803f0e06 0x248c339404b87b2 0x1b1401f404b8096 0x56633c880a82ab) (w 0x190c31f8a870d15 0x21a406c88a2838b 0x854107831883cb 0x12c4f2803e83db))) (q (q (w 0x10a4289404b82aa 0xa1416641558306 0x9ee4f3803e842b 0x278a16bc7010d51) (w 0x279c52042f99366 0x10c40c542fd807e 0x8c00a81690772 0x2407b84771b62)) (q (w 0xc14263812f0266 0x1abc44782e90132 0x1c5c2f185e10bce 0x13ac362868d0bea) (w 0x19cc56a856d1476 0xc66459803f0096 0x1ac20a4c1490ed1 0x12c01f8b891ce2)))) (q (q (q (w 0x23240a488cc863b 0x223c357898b0cf2 0x15b4025826b03b2 0xc420a4c2570b72) (w 0x33cc0f588cd0a32 0x234c0258527119e 0x1bd4323835b111e 0x65c13382210432)) (q (w 0xfe421882570292 0x37646ea8c071146 0x12c51d88b30632 0x19cc56a856d063a) (w 0xbf413d803f0d8a 0xfc3628a930b72 0x183421382548293 0x2641cb888f14da))) (q (q (w 0x4cc45981570412 0xba4263812f026a 0x1aa435887170cfa 0x16d437886eb175a) (w 0x15b451d81490b82 0x1a34362867315aa 0x17d4025803f05fa 0x19e45fc403f8b72)) (q (w 0x26670581968097 0x186430d87171c9d 0x2e8464b85268293 0x15bc51d86790bc6) (w 0x1bdc389883c82af 0x1c4c71942198df6 0x30c0b5427b8d62 0x1c0028087100a))))))) (q (q (q (q (w 0xfc1ec42fd81e2 0x2b445e08196807f 0x2ee40ab866b118e 0x19ac0cb4311975a) (w 0x1abc35485c107ae 0x65a18cc5e50c22 0xc7618c856f0b82 0xd5e18c856f032d)) (q (w 0x22b445d89eb1141 0x1b1422986f886b7 0xc742f28357171a 0xd5e56a8802863b) (w 0xc7433586ad0566 0xd6a18cc3190ada 0x1c443768d5d139a 0x29f447686b10012))) (q (q (w 0x1ec0408075111e 0xfc02a8a1f010a 0x321c485431d84ae 0x1814720831d0dda) (w 0x2140ae81970ade 0x19dc38985e51c26 0xc4418c867b0cfa 0x2b544bb43978b6a)) (q (w 0x1ddc1448a1a8783 0x59c447816d11da 0x242c264831d1a7e 0x1bdc6b388c90412) (w 0xba415983071536 0x15b472086b104ae 0xfc004812f0782 0x344c33e86770e26)))) (w 0x16d418883190cf6 0x1aec5c583970cd6 0x2898bca 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,216055242899462),(20,62870636635070971071570062),(23,516155),(26,411079377383096146286012089915352784453638),(31,129),(36,40047821099065426115774581274678771851),(37,616566986126441793166385987784),(38,74962256289190918019350625),(39,12617998496),(40,75264524642109967430238414),(41,138546586230899),(44,4929195042629461574003029005516939),(46,9224466514930870706315),(55,8781690607368437637255),(59,16979828890),(74,614092617278964055144869986470),(76,71937912373122410124509326),(77,2535603275659729642145244210479126),(78,2596450520793212571759361506394144),(83,8892366589103936233606),(84,108202698242195238399959087),(86,7674696810111240904840),(87,133605830877331),(92,66498742218954119836795020),(93,84672462856331),(98,76473782579687914745594029),(99,134156727894231),(100,1013431426757615773),(101,133605160050823),(103,1058442681200550027),(104,4462655056206179551408873255616652),(105,1071953480082833547),(113,118207768879242),(117,1107986124989735047),(118,1107986675685130387),(121,135254427492499),(127,963870386017198219),(129,2103172047373022330904),(131,71937949244090909535092874),(134,100615851294873),(147,720662262109520006),(149,14765482141),(150,15705358447),(152,123155504037921),(155,73148646198809848877400102),(156,74961887142613322904313953),(162,137454457381039),(163,85771571437601),(164,626472924403049029917168238768),(165,557138306314228841378277933192),(166,11745280139),(168,842273747646120104),(169,123708816728209),(170,123709823811729),(171,9335174030110903435433),(172,616566986126441793166587379918),(173,1112489724482896014),(174,589330189346754624696486297771),(175,123709286916303),(176,85221950218374),(186,21270183535853054260128072679310196768),(196,123709823328401),(199,222104838832168),(206,75566534713556294631276682),(212,1112502919226581127),(213,126458200178759),(221,609138438938087850119729102982),(225,1094493471136932041),(226,75567014409986798803140786),(235,5030646720749273539746775398924430),(242,100065759387671),(246,11585104777371481120794),(247,896305464738879200474060775435),(248,32038452888361113923944458),(258,128658296430691),(262,38690127728651067040612378),(266,93695994050526330417889302),(267,128452353101016640017219596),(268,626472924513770026206316077244),(270,8486470661088258187398),(273,91280319343272200707031054),(275,9187577559523358728417),(278,130845172359183),(279,1035941176476033082),(286,1108019663919792242),(288,609138438938087858917432672390),(289,1139544311555612853),(291,932345739924947091),(292,9335169526511208620205),(293,16778715287),(294,128658297176175),(296,596759038619039029267589882026),(308,8781474434036165386382),(317,5132066198523609194435347111092408),(318,5050929131864229995569214316003470),(324,5132066196709962097999783056998478),(325,36272091640008663909163026),(326,13872496542763753201720),(332,76473782534648069174550701),(334,84122774159498),(338,10537353340),(340,16242262139),(342,1107989424464371878),(343,1108003720128569494),(344,1121523862846480534),(348,10067492998),(350,4990071994997422693743621322424488),(352,13892821137),(356,11437499272096421175318),(361,1139539913509036205),(362,11585361489697066795034),(363,75264709168099698637725902),(364,1071983718800154759),(365,1076461478293586070),(366,16309403831),(368,139104731668655),(379,87971467477131),(380,1139543211977146528),(381,4427475311459307946008),(382,74357424336415740868583568),(390,10268844167),(392,9335174030110903435342),(394,11585104750433446281258),(395,11585104750433446281242),(396,76473745677192016638378191),(397,132502896590993),(400,1071958427885191337),(401,96217603424391),(402,846779546363895976),(405,75566239389998634444882090),(407,138548934877277),(408,13023950788182791241754),(409,9224214310601817776275),(416,7261719197535645616378328134729798),(417,316949224343182217754622492704),(421,71939572733228472402534534),(425,100616522227758),(426,74962293209700666021634215),(427,139104597115068),(428,8781690634857772146863),(429,50183103494236468530076297548616032270),(430,109416715953224384858914863),(433,220457719136328),(439,297137346941367964621597106216),(440,9224480055968939597971),(442,96218006134923),(445,13893157039),(448,1990876),(449,9187586561223712907414),(450,4612194984016132833342),(451,1040455773166624934),(455,1121530463943196888),(457,34759827421229969580310534),(464,111225898279992691584794671),(470,1085491218744606873),(479,827043686681513352301898203206),(480,139104999768211),(486,109412288176132714901774413),(490,74962293205222907937661128),(497,12322920481182758551622),(498,5111783788617615375139096348721324),(499,12322920481182758518798),(500,12322920480632667160590),(501,76473745677191467822153941),(510,108505815185859775874834502),(511,100616052646035),(513,1139540460714811509),(517,1427416493033134056102657887377572841222815776),(522,1121520016837714127),(524,116562259992721),(527,61147003124512628533347499552801423432),(532,123709286916241),(533,132505379938449),(534,137455464226862),(545,6937411062853300203674309803769935),(555,132505043869835),(556,1117015867252736089),(561,132505581248713),(563,1540279456911474758),(564,1540279456911474710),(565,1540279456911376406),(566,1540278906820018198),(575,7896134288640320413774),(579,75264709154589447296557222),(582,1837521980254421017),(584,1103483625746530456),(586,1085491220020125856),(587,136903762043084),(588,73448995856160252103032966),(593,119311441690777),(594,1121531561575129238),(602,1117015867454570701),(604,74962477623115802190479510),(605,1040432130981970062),(619,1108019111278198931),(620,4575211411229903487004),(625,139104530301141),(630,76473524289237686672859340),(632,139103322218696),(633,1121520016233332893),(635,58491143595836943550005854831098126368),(636,12987052816778052313120),(637,1008923428546789520),(640,12987084341976316444752),(641,12987084341976316444704),(642,12987084341976316379168),(643,12987084341976047943712),(646,1108007018798088342),(668,9113741038131101425834),(669,128106460790951),(671,113810192121991),(672,1112498521582665895),(681,727942899128487870845396770822),(687,36876702132791713634910270),(688,7302553858654636839461814853238822),(690,1085494517279613073),(696,70729798237272470224715911),(708,1126035162679566563),(712,1076485117055426698),(716,1071986469458722986),(718,111225787599529898527817745),(723,118211393020039),(726,111225787599531549473382477),(727,9335169527061703000269),(728,1058448728514674830),(734,833262149740863630),(737,1080963428250910864),(738,118209849516192),(739,8781474434036232544391),(740,13892763787),(747,15705161839),(784,9335178536460115157170),(787,96218006077575),(791,111830250549877308759097394),(795,15101173914),(797,134156727967975),(800,1126029114626924714),(805,16980345019),(806,67133518580785546534603821227201364008),(811,9187586557923097313433),(813,7545972485668694533214476156960818),(817,8781686124661678628998),(823,1080977169931051089),(824,1126036812349587634),(826,9298276039463637147860),(842,8486466158036440432774),(849,5111783788617652277621800115470480),(861,130855844044939),(879,9076838516946374115503),(896,9076847549436611190990),(899,106390010462029247152390169),(900,37783396492997435882717244),(901,13024423693634476236838),(902,73148793777319922036564137),(903,5050929130957498800419390086316205),(904,1909596618937450558),(915,213856219643910),(916,4722848401019082522671),(917,213308745809960),(918,222652312666118),(919,224851335921670),(920,224853617901608),(921,135254360268950),(922,6774597186467934338382322071044166),(923,129204361674891),(924,3547451),(925,930969599781064652067789275161),(927,71939572701690080804323462),(928,3186971),(933,3318049),(934,216057524879400),(935,218256548134952),(936,220455571390504),(937,216059672625224),(938,1945625415956414526),(939,133606636609719),(941,3350823),(942,127008090284167),(943,3187043),(944,3383599),(945,15101305032),(947,2596450519886259794987226644168718),(948,255041945181199821217651351566),(949,4868134870297400071048657065336870),(950,16309379303),(951,1130540410768654489),(953,1085497268072218825),(956,1139543212648317098),(958,3547447),(960,8781690634856765464745),(961,1126030764498763915),(962,9335137999664885547195),(966,37783101309046414865981457),(967,85220540260411),(968,218258695880776),(969,3099395317538511470598),(970,222656742391880),(971,132506252337287),(972,1925340),(973,129207717535959),(974,224306009833544),(975,16980181146),(976,123709890896079),(978,3023183),(981,3481935),(982,3514703),(984,186372858675272),(985,2072733),(988,3449175),(990,3514711),(991,9224457533572756660429),(992,94905289007684416478355482),(994,74357904095905436588105894),(995,13909362977973501091862),(996,9076834030390720520326),(997,118208238592135),(998,111227595520068409375907920),(1000,102266997989527),(1003,2941281),(1005,3449191),(1006,9799065678),(1012,3416427),(1014,123709555343560),(1018,37480832969660159670714408),(1019,85768416796697),(1021,15771902103),(1023,3481969),(1024,16309297352),(1026,74357424232830200660017286),(1027,36573880323514957748928556),(1028,1085491220020134095),(1031,71939720181062681064857742),(1038,41875732796355505153148510329858605230),(1040,139104932970679),(1041,1139548161054572717),(1042,968387181864411271),(1043,11437733490063571353655),(1046,4612194984014522073136),(1047,16309297357),(1049,139104597278893),(1050,124524082349806706056069180),(1051,1071953480082743435),(1052,36876406899306595483246654),(1053,100615649910926),(1054,75264709168105747360973009),(1055,1891582220427968574),(1056,137455665553639),(1057,1927611017446932542),(1058,9298244509318174744777),(1060,702645114417979425),(1061,9187586552975228051622),(1065,126457662529583),(1067,569514986882342018429739950214),(1068,594281947880267333963476230187),(1069,616568497505045712391198146712),(1070,16779059357),(1073,7895909108658951888924),(1077,7140022271288023457899419850735648),(1078,1925259),(1079,1117015863091470423),(1080,16980467937),(1081,96217536315537),(1083,100949475365906288218857486),(1084,139104731619503),(1085,9298122867041077305433),(1086,136351656902713),(1090,8965946382770330902666),(1096,2048027),(1097,9224444022773874122891),(1098,13872496542762679066649),(1099,131956831797359),(1100,131957100232815),(1101,132503029792784),(1102,137455464226991),(1103,9187573055923462799541),(1106,927841586246377526),(1107,9076626847213997572243),(1115,2048093),(1118,138554170097787),(1119,8855274904080005603375),(1120,138554706968699),(1121,1117021362931589240),(1132,133605831139506),(1134,15436726383),(1136,131956832059503),(1139,1135033563760001135),(1140,1121531559494459481),(1141,611615225895481759578772078736),(1142,128658296397871),(1143,135801967747161),(1144,119310837670039),(1146,1053965470590263392),(1148,316949526353118542348436193318),(1149,135254427492535),(1151,5030488237823818204897391724085270),(1152,129207784399023),(1153,1035951073422860384),(1155,71939720181063231424790694),(1156,1040432681274572938),(1157,133056611958907),(1159,8486470661088325591190),(1160,1139543212648112304),(1161,316949526759163115541237317688),(1162,13024207527446479069210),(1163,128655343706227),(1165,72543149784928605845520446),(1166,95667176218673),(1167,12322934001327489499206),(1168,1062978719843737770),(1169,14832836817),(1170,130855776886926),(1171,76473782561672416254984396),(1172,3383655),(1175,9150621011627119288416),(1176,3449209),(1178,75264524642109965081100456),(1179,73450914556265487358607560),(1180,74357904095905436520726694),(1181,968375636992401550),(1182,36574286124865180886564896),(1183,13872496542763753201752),(1184,1860057023036375102),(1185,9076838540038265757831),(1187,16778928333),(1188,316949526759190140437536423992),(1189,316949526353276192526864728096),(1190,316949526353276190327841472544),(1191,9187586561224450891945),(1193,3383611),(1194,91280430298482609452605478),(1195,3481959),(1196,38689869460746876463071270),(1197,1126030764565946411),(1198,1107986123713880115),(1199,614092617278964055144870387910),(1200,1139543212648267957),(1201,2596450520792991237847125812699153),(1202,747749032988717620942231429162),(1203,7932933218243229982855),(1204,113811198836883),(1205,113810192146567),(1206,100616052621465),(1207,1139547611231748280),(1208,135254427492505),(1209,135254427492376),(1210,131957100691567),(1212,11142315338119512449038),(1213,123706803404945),(1214,118209782169742),(1215,1094503917571219669),(1216,123709555286161),(1217,14020088512500382261301),(1219,9187573055923462799573),(1220,1108007018798129302),(1222,9076870068535266164775),(1223,1099011915781652655),(1224,14832074848),(1225,1139543212648366288),(1226,1044962122311065775),(1227,8338468814851498491950),(1228,9335178538109584171186),(1229,11585037196439035658266),(1230,941349639235444878),(1231,103912170799132),(1232,100616052646041),(1233,1085491219751624864),(1235,123709487784078),(1236,118208238665881),(1237,113811198836890),(1238,1139547611231781052),(1239,16040878255),(1240,3514721),(1241,1085491219751575712),(1242,3449143),(1243,10537361542),(1244,3416379),(1245,3099395317540793450536),(1246,1071984268623085680),(1247,1139534415280070816),(1248,127008023118031),(1249,1139534414675706009),(1250,139103993176218),(1251,16980222106),(1252,133605160050886),(1253,16980385946),(1254,3481903),(1255,13892706350),(1256,1080963428250878096),(1257,16778748051),(1258,17833685210871661313736710),(1259,16040714286),(1260,16039657518),(1261,136355885326525),(1262,132506252378321),(1264,1269894),(1266,16980590817),(1267,2072801),(1268,3383639),(1269,38690127697123120131727374),(1270,3547439),(1271,1044962120432017583),(1272,9076838516396282732694),(1274,2892119),(1275,3416445),(1276,9076834030390720331929),(1277,118207768830094),(1278,113810192179339),(1280,213310893555784),(1281,13282155690358707970088),(1282,96218006110347),(1284,87971467567251),(1286,1139547611231617208),(1287,38690127728650516680753178),(1288,12550586510),(1289,302093943650396725570781560864),(1290,16778387595),(1291,129208120172719),(1292,96217603424395),(1293,316949526353276192527401599008),(1294,12215238719),(1296,12987016787981636993041),(1297,12550627462),(1298,37783396492997435614281784),(1299,113811198787734),(1300,9224457535222628090029),(1301,1094504467595583658),(1302,16980558062),(1303,14429716627),(1304,10403004550),(1305,3383631),(1306,139104731619559),(1307,299615645461932312132019552281),(1308,15532653963203970646054),(1309,1139547611231748312),(1310,316949526353118546747019640854),(1311,8301989706252201984112),(1313,135256239562959),(1314,13960339631),(1315,114363102257291),(1316,13825335343),(1317,13825851503),(1318,108203325476542386792874022),(1319,8634085096041432768608),(1320,63145469517485875874361892038716915792),(1321,16510705839),(1322,2596450523211064165938328320229401),(1323,1085498366644265136),(1324,94909975052706117683920943),(1325,1080987070167130256),(1326,127007553347719),(1327,10537320590),(1328,1071970521975996551),(1329,74357941011913781099774119),(1330,2023578),(1331,86321461862534),(1332,118761685434439),(1333,3449203),(1334,11745247375),(1335,3383667),(1336,1085498363892047977),(1337,1135037413930442924),(1338,76171219038350535755694252),(1339,5111781311226268831380319266767016),(1340,86321998798998),(1341,136351858475181),(1342,833263249520951440),(1343,113809252540554),(1344,14020088508102268911676),(1345,1071974922707132551),(1346,137454457315511),(1347,16577749175),(1348,2048147),(1349,316949526759176625790363615288),(1350,8781686124661678653574),(1351,747749033136291575730863915022),(1352,1873567821918486590),(1354,14429642890),(1355,15771902095),(1357,1126002723596443802),(1358,1012735901500022914025269682194),(1359,76171514199766513923891408),(1360,16779018267),(1362,73450729886136376067539078),(1363,1918659564040838266886),(1364,137451504287914),(1365,936862533691826311),(1366,103375628089503363965288518),(1367,302093943650396723371758305312),(1368,11437499272096421175334),(1369,3416435),(1370,16778346630),(1372,16778477661),(1373,1085495067438088337),(1374,133606300901577),(1376,71939720181062681064751242),(1377,133605092892873),(1378,93695551328666912121282582),(1379,12322888955985366491143),(1380,133606435053751),(1381,113810661916807),(1382,108202919603130169624551471),(1383,2048157),(1384,132505379938511),(1385,15101239450),(1386,16980353224),(1387,16980590792),(1388,123709085573274),(1389,2048134),(1390,135254359793799),(1391,1139548157295632477),(1392,14765482131),(1393,3481963),(1395,1909594969066029115),(1396,1071952929991499918),(1398,16779018379),(1399,123709555318944),(1400,135254359990407),(1401,127008023109774),(1402,1990810),(1403,13577366650333239574576),(1404,123709890961623),(1405,12322920488329584156742),(1406,85770296074299),(1407,114363102191751),(1408,9076626847213594755210),(1409,121510599164104),(1410,74962293218737005958660296),(1411,123709622509772),(1412,9076545764274735620121),(1413,1108003719725891719),(1414,123709823778973),(1415,136904298930380),(1416,37782916796570231252451357),(1417,136351858401432),(1418,1094477526070542490),(1419,1126030763894325354),(1420,102261762416683),(1421,2023644),(1422,76171514222288910174322900),(1423,1958042),(1424,123709823721632),(1426,74357866968201517551968425),(1427,886402246914341514360197537830),(1428,75564800543955386132258950),(1429,111225640025575111036100625),(1430,1860057022566613051),(1431,316949526574718196101484789822),(1432,133605160050838),(1433,1108019114164265114),(1434,1261691),(1435,36574286156395326617550880),(1436,129206576603334),(1437,137454054252698),(1438,1121531563521802409),(1439,133605830910135),(1440,15237587128865694507070),(1441,37783101309046415067316241),(1442,38690127728651067040546842),(1443,16577749207),(1444,1121531562246725782),(1445,10738679943),(1446,1135037413930541228),(1447,13356005721448725102666),(1448,1121528813870252208),(1449,316941969755201819257287737366),(1450,1121530463808970936),(1451,137455262818479),(1452,1085498363892015185),(1453,76171219038350535756062928),(1454,38689869474234035106930714),(1455,133606636216503),(1456,1139544862452711644),(1457,127008023109782),(1458,106390195055573522660458525),(1459,1139541563380875469),(1460,1071971074416623761),(1461,84122707042446),(1462,130855844044945),(1463,76169927396920719559073873),(1464,10738704526),(1465,13577312604388730871887),(1466,1040432681274704047),(1467,1108012516355784839),(1468,2596457951153531378173925403131933),(1470,123709823844505),(1471,93694038682141518159069203),(1472,1932092624492609558),(1473,10335928353),(1475,9187564042676491460815),(1477,130855844044935),(1479,9187573055923462873301),(1480,9076834030941080502472),(1481,8781686124661746294984),(1482,1121520017039089872),(1483,100616052547719),(1484,8671005660219488985293),(1485,131951059410991),(1486,13208413754460270772294),(1487,9076622340315030012054),(1489,8781690634856899731625),(1490,1925307),(1491,9224493566767821938869),(1492,108203104102101054196080678),(1493,609138438975003871660595593416),(1494,1121530463808970968),(1495,1139547611231781084),(1496,137455464177871),(1498,1013428127618662560),(1499,316941969902780279295553617942),(1503,135256239644907),(1504,1121528813870252205),(1505,1532043),(1506,9076834030390720250003),(1507,74962293209729256948105416),(1508,302093943650396725571251470398),(1509,10268893322),(1510,100949475365906288218857546),(1511,127008090284239),(1512,1121528814205984976),(1513,84122774093958),(1514,1085463729074946187),(1515,1108003720128569491),(1516,9224462037171243163818),(1517,316949526353321210379183185946),(1518,1135039063466533090),(1519,9298240006267967496396),(1520,9187586561771723751605),(1521,128656685785135),(1523,137455128600759),(1524,33853797224871843798024232),(1525,2072781),(1526,113811735707783),(1527,10737606671),(1528,37783396502006285545832488),(1529,9335178535359059763357),(1530,626473226929687874697927688392),(1531,1139547610761756872),(1533,1121528814205984944),(1534,129207180583113),(1535,7627077366491404415415201427030088),(1536,114852565094406983399596124),(1537,9113777069679516975304),(1538,1085498367919333575),(1539,1085498367919333552),(1540,1108003719524958361),(1541,62476312257366017395436919340032163912),(1542,74357719601440901564014758),(1543,109412398870107956040917039),(1544,2072796),(1545,129207180583116),(1546,8781690634857772146854),(1547,968374535333232778),(1548,9150620989088540393569),(1549,1925213),(1550,1058448728716075162),(1551,127008022913159),(1552,139104396075234),(1553,1108003715900186695),(1554,8265069165717538734161),(1555,1990795),(1556,135256239644903),(1557,137455464227051),(1558,9187564043226247192749),(1561,12550668438),(1563,113809789468811),(1564,1532027),(1565,1802363),(1566,9076870067985174831270),(1567,16510755051),(1568,1089975025887764626),(1569,75566792792319196128297106),(1570,9335160519312289751241),(1572,12322888959833724805134),(1573,1085491220019675289),(1574,137455262875879),(1575,16712032487),(1576,2048139),(1577,137455262900455),(1578,1802427),(1579,15772426445),(1581,15772385434),(1582,137455665529063),(1583,14832697501),(1585,609138438975003871658447847592),(1587,74357866968201516813566098),(1588,1089998115900416135),(1590,132506923581645),(1591,9187564047073665196177),(1592,1121523315976560841),(1593,12987070831177098764368),(1594,609138438975003871660796985550),(1595,136903761952921),(1596,76171514222288910174363864),(1597,76171514204273961841959128),(1598,76171514222288910778302665),(1599,8892389116998885998797),(1600,101716906614956),(1601,103916265373864),(1604,129206576603278),(1605,9298280544713001541833),(1606,181970382438406),(1608,16980385915),(1614,11745362059),(1615,1040432681274695830),(1616,1085498367919128657),(1617,137455665570030),(1618,8892393620597372199057),(1619,16779157709),(1620,1139547611231625431),(1622,9224466514930870706330),(1623,1824026575072108616),(1624,1126036812416835810),(1626,129206576603281),(1627,113809990828177),(1628,16510705871),(1631,75566645434563578895384714),(1632,16443597013),(1633,98967926202513),(1634,9224218816399394660499),(1635,1121523865061097589),(1636,76473708765686172778922184),(1637,1071971074416402571),(1639,14020088512500852293692),(1640,135256239595727),(1641,36272091640008665385730100),(1643,139104530317527),(1644,9076870067983295496297),(1645,118761685704851),(1646,1126036812349587669),(1647,16510771438),(1648,8781686124661746294989),(1649,1139543212648243404),(1650,8892402627796627038377),(1651,132505044328646),(1656,1837537373954220104),(1658,127008023109721),(1659,100067437764751),(1660,130306356682952),(1662,132507124752529),(1663,911162559004888583535002779696),(1664,100616052621459),(1665,9335174032858675601589),(1666,134705007132872),(1667,626473226929714901794324021457),(1668,1139547610023592096),(1670,72846562326917117336223944),(1672,74355800923858063028699251),(1675,15089702393262884872232),(1676,10738606219),(1677,135805994131527),(1678,8376917449886357416838979855712335),(1679,74357866968202067710476454),(1680,100616052613262),(1681,9076811512392046551190),(1682,1842038771873669164),(1683,123617277286611945135743031),(1684,135254359851097),(1686,1008925627905581208),(1687,94018647244934),(1688,133606435250346),(1689,114852675792881974466011165),(1690,123709890822301),(1693,10268860558),(1694,1071970524056641675),(1695,69520872399639044158505094),(1696,9187564045425740357849),(1697,8892402596457726746766),(1698,1139544862318485724),(1699,74357719601440902301999273),(1700,76473598089726430331855014),(1701,139104731668715),(1702,114363102445743),(1703,1040432681274695833),(1704,135803646369934),(1705,96218006110353),(1708,896305464738883709021826162730),(1709,1040428282691272873),(1712,2072776),(1713,128452869835063674763231274),(1714,8781582520977380950155),(1715,12483739711),(1716,10067533966),(1717,14429610126),(1719,98416425255046),(1720,4746653362241336327733939994214534),(1721,75566940618497555267240082),(1722,75567051298961999470731414),(1723,940873120095352198417707663405),(1724,9076834030390720249999),(1725,9076834030390720249990),(1727,187),(1728,123708951093393),(1730,589330187723301517027263463559),(1731,609138438938087858917432672399),(1732,14027432090),(1735,127008023109807),(1736,118208238690451),(1737,13208765033581938229286),(1738,8966135551548611543186),(1739,130855776346193),(1740,4990071994997422689235071879233670),(1742,135255702495419),(1743,1121531563520893017),(1744,1261661),(1745,72544330835984662687514766),(1746,8781582524825738797191),(1747,10537279627),(1748,1108013615867830422),(1749,75566756115028021152694410),(1751,83571004678233),(1752,4990071994997422689235071879233679),(1753,9076870067985174356103),(1755,12617998506),(1756,139104933011682),(1757,100615448510598),(1758,12282159242),(1759,1925274),(1760,1107986675685179530),(1762,16980287642),(1763,75264709154593298808848550),(1765,11585118260682304167978),(1766,1049465171377447046),(1767,1035947225669755014),(1768,9335174031210079281335),(1769,1121528814205788361),(1771,9335137998015349260457),(1772,137455665529015),(1773,111225898279992691517685777),(1776,9224457533572756381866),(1777,111225787599531549741875280),(1778,113257281757265),(1779,111228775972070390909116463),(1780,12359813982525927768102),(1781,279805884750272098667825020966),(1782,96218006102151),(1783,10738671763),(1784,118760544583766),(1785,842272098110234792),(1786,9224457533571481575594),(1788,10067493003),(1789,1013428677307007121),(1790,968374537145409671),(1791,4237642543515028428393852329292736487647207468),(1792,16309403863),(1793,118209245298823),(1794,12987016787981905813536),(1795,9076856557736384053414),(1796,62266099870727869073277062),(1798,16175194339),(1799,13355929156955920621615),(1800,8671005660219421614219),(1801,132505111486606),(1802,74357719596934550540116103),(1803,1071953480082710663),(1804,9187573055923462873297),(1805,96218006134929),(1806,130304208887976),(1807,100949106403997718168330257),(1808,108205022586004367595077735),(1810,13577348635934797389872),(1811,74962293209714411527602344),(1813,1121528813467697312),(1815,1121523865061089449),(1816,9335178535360469491900),(1818,11585037196439035723823),(1819,609139646203506830684535799943),(1820,1094503917571219657),(1821,123708548259985),(1822,1139547611231649980),(1823,91819959500935),(1824,1085495067505451184),(1825,13892968519),(1826,1117024664621293736),(1827,891813343278465159),(1828,12282232979),(1829,10537345171),(1830,71939831077705953421156518),(1832,14314948153214964662301),(1834,9224430507025914871982),(1836,132506252452049),(1837,11437526291494759424041),(1838,9187564039926302974112),(1839,3911169165217732329512),(1840,9335174032310597722319),(1841,1139547611231772903),(1842,109411956121223638827786285),(1843,1139543212648169648),(1844,132506252443793),(1846,9076888082933775646886),(1847,108202661326189092844003375),(1848,1139548160517415093),(1849,132506923622583),(1850,74357866968202067710435497),(1851,1121520017038999712),(1852,76171550850030591093735578),(1853,1071953479478657070),(1854,14765236363),(1855,129206509420686),(1856,1121528813870096557),(1857,4990062092083231716626004968849575),(1858,132503232192657),(1859,131955220668463),(1860,113259361722383),(1861,8265136755452319170704),(1862,8671005660219421343883),(1863,9187586566722344911032),(1865,12483256435),(1868,98967926169768),(1869,886399828804411835974293053487),(1870,139103993389239),(1873,1085497266528452713),(1874,1085497259615461425),(1875,139104731668687),(1876,129206508961863),(1878,100949475365900790123339790),(1879,74962256293718160435437736),(1880,137455464177839),(1883,133606434857135),(1884,16309346479),(1887,71335294362920042194411695),(1888,74357608911965961517121736),(1890,91277847339953085911261201),(1892,1058446529491460247),(1893,10738581638),(1898,79171347030041),(1903,63),(1906,824245053807550609)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2404526 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa22183cdd317ed 0x19ec67083070b82 0xa262f283110632 0xc1e01f894b1195) (w 0x2b5213dc27b0d59 0x41407f4319883a 0xc1a58c3702ce 0x8667308218863b)) (q (w 0x2dc41a5c8491195 0x2aa4485439782da 0xc241cb830707af 0xf046208a7f032e) (w 0x287447683f90842 0x28ec10c827b0566 0x20f433d815d0c12 0x398437985c10456))) (q (q (w 0x109420e85e51bb2 0x1ec18e415d8632 0x1bcc41e867b02ba 0x17946ec8e6104f6) (w 0x19ec18e415d8632 0x398413d86f3107a 0xc1e2f28dd900f6 0x1bcc2e0860d0131)) (q (w 0x9ec15987190d3e 0x2662f280851cc2 0x223c0ae8e611a89 0x57618c82190132) (w 0x2a443f4864b06b9 0x31041eb88ed007e 0x16846ec8a8d000a 0xf0453f427b8de6)))) (q (q (q (w 0x81c51d867b04f6 0x1bcc2e08609107a 0x28744478e611a8a 0x132410c83070132) (w 0x10742f28dd902ba 0x3dc63340998d8a 0x264144415d800a 0x19f468140998622)) (q (w 0x18b4535883e840f 0x26604c88c68433 0x9ee2da86c50b29 0xa265d583a70a85) (w 0x65a183c7ff0e21 0x1ef4236430983ee 0xc661b68e6c8623 0x312a18ec6cd1959))) (q (q (w 0x18621aec3ad1a6a 0x2f821cbc5670bc6 0x124435742b38566 0x2b8c38843c18d52) (w 0x1c744a0883487af 0x28321ecc6b70b46 0x6044e1442798ee 0x106620c83f288a7)) (q (w 0x11b60c48e3b09e1 0x144223bc4050a0d 0x7345f4449189ea 0xd760c2835c89e3) (w 0x351227ac7ad1085 0x25543bc45099982 0x17644a045679cce 0x17744b245b98d6e))))) (q (q (q (q (w 0x8dc42c88be8c03 0x2e744664603846a 0x11f4240879c8c0b 0x18265118a648c0f) (w 0x252a30cc4850a0d 0x2b02321c71f09a2 0x2146a8464b94c2 0x95457481c08ce7)) (q (w 0x1a7e5c088428d17 0x272352c5db06e6 0x2a743d1409d8ba2 0x119c1b0843d077e) (w 0x1afc51989e91a3a 0x176c283894d0f86 0x3132017c02f06e6 0x42401543618d82))) (q (q (w 0xfd40e980970026 0x145435783b90a92 0x19e4256856906fe 0x1a1c4f8402b8bde) (w 0x17c46d984ba812f 0x95403482748213 0xf5c2c3406981a6 0x10f633c8e8e87af)) (q (w 0x152611486f11699 0x210a2c3c285141d 0x1f12355c71d0b9e 0x183c1f946b18cfe) (w 0x1b9e1d784388d8f 0x10745688ad50a11 0x142605f8cc4883b 0x264a375c6851469)))) (q (q (q (w 0x2492376ce6703b6 0x5f459046ef8bd6 0x44c1da8b028df7 0x12bc664410f821e) (w 0x101451b44af8952 0x1c0e13381968dff 0x20b210cc5190431 0x293c4794743880a)) (q (w 0x1dc624288468eb3 0x39da3bacab91435 0x54e69a8153030e 0x61e4df84151a11) (w 0xfae0af841507d5 0x37823bbc5e31b8d 0x3b7c421477f8da2 0x1e265c08787807e))) (q (q (w 0x19be3378c2511ed 0x261c5aa84ab0615 0x6542f18c6f0cbe 0x38645e0430b8322) (w 0x197e20483e68957 0x1e2e0e98a9b032d 0x114452b89dd096d 0x178c5aa843d16a2)) (q (w 0x1e9e06c846a8f47 0x1640b347b5890a 0x38440ff84ba80b3 0x1ede04280fb1b7a) (w 0x384a237c46f1b9d 0x5b45f647bb8842 0xccc10d85088f8b 0x2c5410d878a8fb3)))))) (q (q (q (q (q (w 0x1424004478b8d9a 0x164459f47eb8d9a 0x1c36683330fb2 0xb9c3c5831c8667) (w 0xc7614a868305c6 0xdc44d7853d1549 0x1419982e7063a 0xcce14a86cd0d06)) (q (w 0x39e218ec1350639 0x6541a48347026a 0x6fa1a3c2950d9a 0xaec156898f14c6) (w 0x1620dfc6830326 0x231a02ccb15008a 0x2215dcb5f0bde 0x6fc15d813500b2))) (q (q (w 0xd1c199829501ee 0x1faa02ccb5f063a 0xc7402c805d01ee 0x20450840598d9a) (w 0x234c154821880bb 0x6fe01f88cf119a 0x2c2a10cc483127d 0x120c281429581fa)) (q (w 0xc76040816a8577 0x310a199c679129d 0x5921a3c9d3026a 0x14f609a80e902fe) (w 0x233a284c50902d5 0x232a2c8c8b30d7e 0x346400446cd8e0e 0x1e2e1b48c7e8e0f)))) (q (q (q (w 0xaa3ecc6851285 0x17a4358402b8836 0x1ac634088c88837 0x1dfa3f5c6c31c61) (w 0x1a1c36f41f983f2 0x13b61b484ec8dbf 0x18823bfc71f16c9 0x17cc69e46218d82)) (q (w 0x16be27385ae8fdf 0x872401c1211dc9 0x17c4037421d800a 0x202e0fa8bd480df) (w 0x422300c35f0c01 0x1b4414c41098d0e 0x197e2e8865e8533 0x351a23bc72508ed))) (q (q (w 0x173c526480d8be2 0x4e639181389023 0x212a40ac5e11451 0x1c6c39d48358cfa) (w 0x121e33e84868e77 0x1d9a09bcedf026d 0x1c8c1a147678bba 0xf561b283d48687)) (q (w 0x1c3a128c5e704a1 0xfc60c470f8cf2 0x211e2ea8e9a907b 0x12ba3c1c5eb0f05) (w 0x1c7c5bc44af8962 0x5d638d81748e3f 0x6fa38dc6791039 0xfc47f41bf9dbe))))) (q (q (q (q (w 0x1dae76f876a903b 0x122252c6890949 0x19dc4cc40498bca 0x842378dfa9093) (w 0x60c1f981690bde 0x11be211807507e2 0xb6c2a388f11c5d 0x6c42a285ef0606)) (q (w 0x4e216dc56b0cfa 0x1ad431741398d1a 0x15ae3908a8a8a8f 0x67209bc03f026d) (w 0xd7c3b3419d8d9e 0x18be0ca870e86bf 0x5d21ecc5cd07b1 0x1c9404e41758d6a))) (q (q (w 0x1c3e2f1871a813b 0x20720dfc12d037d 0x177c3b5471b9dbe 0x3be07784a48e43) (w 0x29ca252c6811d81 0xc2e5fd8b510616 0x29e2191c0e50645 0x30e42c84725824a)) (q (w 0xd0e24183428ecf 0x11e4097838d0011 0x1dae3408c2715ea 0x20763ae838d12bd) (w 0x212e4928cf907e5 0x2c42426c33d1aed 0x190c43148598b46 0x3ab2431c94d10f6)))) (q (q (q (w 0x37a4624487589ea 0x2dbc50d487b86e6 0x186443448ad929a 0x22fe2f98d648c33) (w 0x356a46fc2f31291 0x2e7a471c80d03b6 0x1bfc46848ff83a2 0x231c46688d510d2)) (q (w 0x8a45d7490b9196 0xbcc37f42299c7a 0x24663328bf2921b 0x1c0a495c1b71581) (w 0x176c482470384d6 0xdcc23348e591ca 0x24160bd8b9688cf 0x24b62ca8e1d0b3d))) (q (q (w 0xffc3ee82f70011 0x35456242f787b6 0x25f40b588a310fa 0x26440aa49339dbe) (w 0x252a4a1c8cb127f 0x251676f803f1b42 0x363c447494f82da 0x2354082843c92a3)) (q (w 0x11ec242848310d2 0xc8c69d800892ab 0x25547218b528647 0x173446889511192) (w 0x289c06a894f025a 0x15dc44783f9007e 0x234a35bc6b702da 0x2b043658199042a))))))) (q (q (q (q (q (q (w 0x139409584c11166 0x1dfa095cedf024a 0x232424287b513ea 0x2aac1b680091ad6) (w 0x1e7c46b86b71a9a 0x214115816d144e 0x4d432589e0842b 0x2322272c0850be6)) (q (w 0x243de87b51ad6 0x3534555877b06da 0x235c44086b70256 0x289c3cf821501aa) (w 0x2142f9822b09ca 0xd9c4658869119e 0x62c35b82a48257 0x28c62a87a11196))) (q (q (w 0x2aac70b88cf1582 0x26ac1918dbf1596 0x2142f9822b144e 0x2142f9864a842b) (w 0x1412152c215026a 0x1ae419f81e10662 0x1e8446b82551196 0x35841fc80230992)) (q (w 0x322473f8799124a 0x17cc01f816d054a 0x4d44598119010a 0xa9610a81251102) (w 0x7c0108e7f1581 0x4d4152853f0663 0x85604285f3042a 0xa9605187a10315)))) (q (q (q (w 0x17cc0c5812b0831 0x36fc12388a30646 0x1b4c0428509029e 0x27844d5800915c2) (w 0x30142e1412b842a 0x137c0c187631cf2 0x15241528d4d0256 0x142457081f3029e)) (q (w 0x95456082530da6 0x21419189ab0be6 0x289c00480c11b7e 0x1502152c21513c2) (w 0x39e438c8d4d0326 0x4ac0a784df0f42 0x17cc369850915c2 0x30412389ab010a))) (q (q (w 0x8544f08a270012 0x19cc38c412b854a 0x53e2f984c10f42 0x1734468842107e5) (w 0xa14166877d0eaa 0xfc0a786cb11a6 0x35404285f31dbe 0x27846df88cf144e)) (q (w 0x2e020a7c8b31146 0xb346a6877b06da 0x234c46b82850d6e 0x8ac76f86cb0d8a) (w 0x131c51380d51356 0x22cc0a788cb090a 0x1d9c15281990256 0x21a446788a31192))))) (q (q (q (q (w 0xc8c6df82471ad6 0x21410a89e10012 0x232a0a7c1330257 0x233c46b86b715b2) (w 0x1aec26386cf0d8a 0x17cc115814f0256 0x278409983308257 0x4ac0b38169026a)) (q (w 0x2f6a095c0850be6 0x3414287414f8bb2 0x1e2c1138d410056 0xbda10ac5630842) (w 0x5cc440816d0f8a 0x23320b9c8cb10a2 0x22ba113c8d10b9e 0x234a123c8a10d7a))) (q (q (w 0x223a152c8b30d7a 0x338c2c842f79d62 0x15b41b282a51476 0xcc635c88d68647) (w 0x19dc1918bbf1179 0x248c6864323854a 0x30ac45e4367889e 0x2b5415286770d66)) (q (w 0x16246dc43238646 0x164415286770d66 0xd42272c2a5135a 0x1acc3788e7109d6) (w 0x1014017846a8a13 0x27a446688c70356 0x22cc3e18e6317fa 0x232c36688d10b22)))) (q (q (q (w 0x11ec152861d0dfa 0x14fe25088c9095a 0xd2e0b680ad0695 0xd3c1a5853f10d1) (w 0xebc25683b50a12 0x2b5419184c90966 0x1f5c298434b89ca 0x145c46381ab1c0a)) (q (w 0x16444668db91672 0x132438288d11322 0xa9451d854d0daa 0x51e0a388ca875f) (w 0x2af41d7816d015a 0xec42b4832309be 0xd3c51d83b70756 0x19741a58b3d032e))) (q (q (w 0x1acc3788e710cee 0x2b627282a515aa 0x2b44b783b31419 0x2682056c2a515aa) (w 0x3794468432382f2 0xd3e58786ae8697 0xcc21d7c1251b7d 0x2cd2056c8b3015a)) (q (w 0x2b461d44b39462 0x13961db8114815b 0xf161f183c50e69 0x2dc2034c1ff00d1) (w 0x1004678450982f2 0x2a9a29fc5030a0e 0x150617880dd01b6 0x11ec24180cb1191)))))) (q (q (q (q (q (w 0x13cc21781528197 0x10be5c387ec82a7 0x1c5430886e916b5 0x178c1b38c7a8a93) (w 0x1e941d045898ac6 0x1da21d0c54f1892 0x23522e1c05f04c2 0xfc46888cd19fe)) (q (w 0xdcc28c8b9c8c97 0x1ade2d18de28ce7 0x44608b82b50221 0x10f215ac65d1679) (w 0x7ac5a246bb8962 0x1ba61358dd68d9b 0x23444288b9b0b39 0x1bc630e8c7c8b3b))) (q (q (w 0x1bf60f4806106bd 0x160239ac0db16fd 0x14ca1e1c3c30796 0x2d420e7c1cf038e) (w 0x320a1e5cbfb07a2 0xad671e8a0d056a 0xdc629086c906e1 0xd423b4cba30129)) (q (w 0x90c1148e3d1ba2 0xd46241894c8487 0x143a300c1eb0c01 0x1dee46589910f36) (w 0x5b417485c510f9 0x171601f894d0ad6 0x20f407e81991611 0x21f449485330d12)))) (q (q (q (w 0x2cdc37f87c30c3e 0x17142a7886908ee 0x3b7c46a88cd080a 0x5c44cf804e8c3f) (w 0xa9435e861f02da 0x234c76f84050b8a 0x13e466886911aa 0x39fa2e2c99311a1)) (q (w 0x11d21c4c0810712 0x27042cc8ccb01c6 0xd942db84171806 0x77408a45998bc2) (w 0x8ec720857303be 0x235c35a835f111e 0x234c1f685950b6a 0x19ec5a3868108e6))) (q (q (w 0x2f5c06688a30e26 0x38c1c4800919b6 0x178401f81e1008a 0x16641b588cd00aa) (w 0x1c4c5a3859e819b 0x231c06685e108ea 0x34d458640cd81d2 0x37b406f8d2e81c7)) (q (w 0x15ce4398d530636 0x1c4411b857d1cdd 0x1ea43d589ed0fb6 0x15f60d185d90f5e) (w 0x20fc2bf87db1cdd 0x17642be83e906be 0x4bc6df43e986e6 0x27822bfc7dd0afb))))) (q (q (q (q (w 0x21a2cccaf515ba 0x1142a58db3048a 0x6ac2f48d310a42 0xf6c1b68d1b0b32) (w 0x14145678146848b 0x9141f38a330f86 0x1b242648055007e 0x232c42884070e0a)) (q (w 0x187e0368ada848b 0x187a122c6c9048a 0x137c122461f8d92 0x39bc3ab88a2848b) (w 0x1f6c2f08dab0a2e 0x1b2443a883f11a2 0x3b7c44788c9007e 0x24e237fc3db1496))) (q (q (w 0x2334382c5e90cfe 0x6c00e807f0dfe 0x1544f081350086 0x131c2bf861f10a2) (w 0x1a042cc401b8d92 0xcc619888b28b33 0x1b242608ba5048a 0x187e2cc801b0afe)) (q (w 0x1ae446b82450979 0x6c30f81351166 0x6e364857f0b32 0x1712122ce3b0ec5) (w 0xad225ec54d0a9e 0x74449a42b58452 0x2c5a2bfc77717f6 0x232429b83e90a2e)))) (q (q (q (w 0x1c5c38986811a36 0x292c3888957118e 0x7840d18edf0456 0x22ca1f4c03f06be) (w 0x167c46781eb068e 0x149415f87170e26 0xd7c0f083e90a52 0x153c4de4347807e)) (q (w 0xd1a1f4c7170a9a 0xb2a1efc8c707be 0x1f54692891308c2 0x1c444ab85330a3e) (w 0x51a29bc7550efa 0x21f22ccc16d16e2 0xfa4489859f93f6 0x235476f803f04ae))) (q (q (w 0x1a1446685dd0cf6 0x235a2e2c0550d12 0x1924467864b0ace 0x14d434b884707be) (w 0x234c33d88d5168e 0x27343ff81a30d02 0x250440f871112ae 0x171401f8edf0bba)) (q (w 0x1a1446683471d12 0xd21efc6891146 0x18ac31686e1016e 0x233c2b388d70c92) (w 0x27341f0852b0b02 0x2504418871115c6 0x177476f8a911566 0x23442ab8063007e)))))))) (q (q (q (q (q (q (q (w 0x167c51240358a9e 0xd409b856711ae 0x18440cb85a10542 0xfa4468826f04e2) (w 0x17141ef854d0a9e 0xd1c4e680551d12 0x1c5c76f803f0e22 0x234c33d88d5168e)) (q (w 0x23340d185dd0d02 0x231c34488a30d0a 0xd142018696806b 0x1bb43b281971262) (w 0x1c5c14c85670b6a 0x1f6c5938696816f 0x14f402742999262 0x12f405b88d10e42))) (q (q (w 0x1ad4152877b11ae 0x3b7c01f80350552 0x234c33d88d5168e 0x23340d185dd0d02) (w 0x231c34488a30d0a 0x15454a8a10806b 0x13e0f08201046e 0xfc2fc85a10b2e)) (q (w 0x2d1c38b87131dbe 0x1a1446681a30bba 0xa9415486891146 0x13c3bc40b78d02) (w 0x1d943fe80b711a2 0x2d1c76f803f0532 0x68c2ee867b11aa 0x1a244518685119a)))) (q (q (q (w 0xa94154803507f2 0x1a0446986b511ae 0x153c3c288d0806b 0x1ad415288d7006a) (w 0x23545a387170552 0x234c34288cd0cf6 0x4d449940358d02 0x1a14466867b13f6)) (q (w 0x21f406a8b6a809f 0x2de1428ab1059a 0x3a2405b804f1165 0x234c33d834700aa) (w 0x1a2445181a30d02 0x23342ee87550efa 0x13e76f803f0d0a 0xfc3aa8ba50551))) (q (q (w 0x3a449942019dbe 0x1a14466867b02d6 0x8043be81350533 0x1a1446685dd0d02) (w 0x80404086088403 0x21a424989428403 0x235c09a853d1b8a 0x13c35a82a5006a)) (q (w 0xfc468854f0e42 0x1a04469867b11aa 0x228c34288cd0346 0x308201ac8c70d12) (w 0x1ad446b8035168e 0x1a04469804f0552 0x13e03a80b6806b 0x233c0df8691108d))))) (q (q (q (q (w 0xa6205bc8d3119a 0xe241be80cd13c2 0x1c4c3df84a308e6 0x35443e83db168e) (w 0x1df455880b7059a 0x1c444ab81a30eaa 0x177476f803f054a 0x8044598285119a)) (q (w 0x1a2445188d3006a 0x1a14340867b11aa 0x232c02a89a6816f 0x23445cd8b2b13d6) (w 0x21f40278851016e 0x1d543fc877d1562 0x80445982a5165a 0xfc2ee81a3006a))) (q (q (w 0x233433d88d51dbe 0x234c34488a30d0a 0x2c3c42d40358d02 0x197433b8427141a) (w 0x25fc71c836a809f 0x2b0c4a38434816f 0x8060928b4a819b 0xa662f3835504a5)) (q (w 0x305417386391509 0xd162f7838b0372 0x89c2ee8d43111d 0x365c4a64347919a) (w 0xfc76f8135054a 0xe2c011834706ab 0xc34434848500e2 0x174c1aa43479192)))) (q (q (q (w 0x2844688e47111e 0x12141a383f5084a 0x5b40c188691196 0x3dc5f6830d063a) (w 0x286464800900e2 0x20cc09a827d0771 0xfe42648beb17ea 0x1dfc2838a1b11ae)) (q (w 0x5b40c188811196 0x1c45f689051596 0x233c5a087c30552 0x7c01f88d31dbe) (w 0xac40cb80150046 0x153400f854f11aa 0x255c0cc8ba9035e 0x234c01f8edf0e22))) (q (q (w 0x5646782a911a2 0x11743548647165d 0x153c46a801508f6 0x6645d489590a9a) (w 0x233c28c88d11192 0xaa4388895711a6 0x57200ac03f1dbe 0x233400a80f700ba)) (q (w 0x172c2f585ef0bca 0x2405087150e2e 0x53c08c831c802b 0x17607b82e704ee) (w 0x17ac4ec88cf0b22 0x22cc341803f07b6 0x108c1ed80591716 0x232c2118aff1196)))))) (q (q (q (q (q (w 0x9dc448814e80e3 0x233c2c885230c8a 0x1c542f585ef13b2 0x1644598683007e) (w 0x5b430c40a187b6 0x1f0c01f8bed061a 0x3b7c35f85cd1282 0xf6c02c88b3007e)) (q (w 0x16621288d107f2 0x2402c8ac9119d 0x5403880a11716 0xd1200ac0091192) (w 0x152c29383f70032 0x17bc34381b90716 0x23445cd8af68033 0x1ab433682bc80b3))) (q (q (w 0x21a446a80eb060a 0x11ec47784850906 0x2b444658173129a 0xfe401f8edf0842) (w 0x19f40cc815c80e3 0x1c45cd864b11f2 0x7ac5c583f905ba 0x1fe446788b30456)) (q (w 0xfc76f812d1282 0x20c6c240718b22 0x1c600c8071111e 0x7ac47c819900b9) (w 0x1c5c2f289d91736 0x3b7c00c812d00e2 0x233c459803f07b6 0xc7200cc0090b22)))) (q (q (q (w 0x2a1c65c405d81ee 0x35fc00c812b033a 0x17200ac8c9002a 0x7740a84019826a) (w 0x5202ec2e505ce 0x11a2038c003000a 0x1471b40838f7a 0x3ae6ce82a88143)) (q (w 0x1c6038867d0529 0x3b7c3aa80eb0159 0xa7a075c67d007e 0x288446841358d06) (w 0x36920cec8cb10a2 0x4d416f427d8be6 0x169c00a413585ca 0xaf60018570852b))) (q (q (w 0x1d9c6b080810ddd 0x17ac3ab88c085bb 0x663b382dd0032 0x285437742dd8966) (w 0xaa416fc8c11ac2 0xc7616e8c390d66 0x24921a2c6b315d9 0x23d409c85ef00f6)) (q (w 0x22f44618ad509be 0xd1461c80ad0032 0x2624746434785ba 0x1e0c290807b07e6) (w 0x1acc1a283470bd6 0xb7618e868305ba 0xc762f58ccb0b35 0x221a2c0bf1b7d))))) (q (q (q (q (w 0x6616e83450032 0x1e0c290807b1d19 0x6416e80fb0d66 0x30e4359801905be) (w 0x1f442b40198ece 0x64c4e842dd8006 0xd1603c84ba85bf 0xd1e6d981b703ad)) (q (w 0xd560dc876905c9 0xe262a281dd0129 0x77e1db81df0ae9 0xe2e091806702c5) (w 0x80a1dcc6c91be9 0x16dc40a86171d7e 0x105c2f286c90772 0x15bc67286ae8407))) (q (q (w 0xe2e0bd838a8773 0xf7e3658a891b29 0xf021acc5f106b1 0x354a1e0c54311e2) (w 0x6044b643e18306 0x8fc18c83e687d3 0x1a045e2423f80aa 0x100e3d28dda8633)) (q (w 0x109e24a8e591769 0x312a21ac4830efd 0x1d8a22ec3ad0ec6 0x12ce71584dd1cba) (w 0x1be225ec6cf1ca9 0x11aa26ec3490b82 0x3222295c3730906 0x8e453a453d952e)))) (q (q (q (w 0x152e17982ca8473 0xb8a2b3c4890f4d 0xa22171c3050cfa 0x25a2b7cbc10ac6) (w 0x6d409c45718556 0x17b454145758366 0x165e4b081968b03 0x2d442b183ed0a85)) (q (w 0xdfc673459f8cf2 0x76c0e88e068b8b 0xcae110832a8c13 0x94230cc4df12c1) (w 0xcac19642518c16 0x17c40da824f0dbe 0x16c41498a6c8657 0x224c0044293836a))) (q (q (w 0x307419580bf0b8e 0x7f43688293012e 0x153411f41fd8be2 0x3c453684ba847f) (w 0xa4e04b8ec9012e 0x23442e884f50cbd 0xe4442883a70c2a 0x27bc02a807306da)) (q (w 0xc84463858d04a6 0x289c5d188ff03ba 0x2415580c3061e 0x31a439b8d6f1b82) (w 0x1a1c76f803f0d1a 0xa9414985f1036a 0x17fa080c10103fa 0x1c443fc87ab047e))))))) (q (q (q (q (q (q (w 0x234c2e88409165a 0x214463423f84ae 0xcae428823f0643 0x93c381826511a2) (w 0xc0c0cb81f7020e 0xfc003828f1a3e 0x17c40da86871dbe 0x7f415282931166)) (q (w 0x2c02196c10111aa 0x65417f848700d2 0x2354196829f0326 0x17c40da86870202) (w 0xcaa034c1fd0526 0x65c46884bb04ca 0xfc14787031d32 0xa9414988b31dbe))) (q (q (w 0x223c34381fd164a 0x4040738c668203 0x7f40348869036a 0xc22080c687111e) (w 0x2dd412782ab0602 0x6d403488690202 0x1a644782930be2 0x93c70a81dd0931)) (q (w 0x17c40da868716ea 0x65c1128a2a8203 0xa4408081db1d32 0xa4c0da841b0a42) (w 0x65c1478a6c8203 0x8fc46341db8526 0x234442887d116c6 0x65413382651a3e)))) (q (q (q (w 0x3b7c01f84bb03b6 0xa9414988b3036a 0x1a1c0fe8101164a 0xa3c60b8c6683b7) (w 0x2c940ed81ff1d32 0xa4c0fe81b50d0e 0x164c26341db8202 0x319c0cb80c31746)) (q (w 0x93c3e882ab03ee 0x40403481db16ea 0x6d434381fd0526 0x389a034c88f0be2) (w 0xe241ac8c3d07da 0x1a1c5ba85f1036a 0x1eac65083e68203 0x4042eb88c70e22))) (q (q (w 0x6d476f803f0712 0x1541ac836d0552 0x1a429385f10d0e 0x902080c88f16ea) (w 0x17c40da868719b6 0x4043538085111e 0x17c43438db3132a 0x223c5ba80690a4e)) (q (w 0x1146d98e4d0012 0x1c340da86870476 0x223c2f880690a4e 0x76e4be82408203) (w 0x7762f881b50d0e 0x232434f847b1069 0x265c2e681dd070e 0x3b7c01f82bf0d1a))))) (q (q (q (q (w 0xdb415488cf0a52 0x6d4034852706b2 0x77606a8003111e 0x76e0ed85f107e5) (w 0x319c0ee80950c1e 0x3a640018007008e 0x1c3408082531582 0x26542f881b50d0e)) (q (w 0x40644780690a4e 0x17459487811c2d 0xca418f832702a2 0x6d4343810103e6) (w 0x1a429389950be2 0x1b4c594405d911e 0x37cc00482ad017e 0x38458940bf83f6))) (q (q (w 0x76a070c2090012 0x384069860f008a 0x2e8c05f89950712 0x25c36f80210be2) (w 0x1a4293835900ba 0x116343888f036a 0xbfc74c80d31b79 0x1b7c5d18097036a)) (q (w 0x17c4034852700ba 0x11c0224101911e 0x2e8c05f810101c2 0x17404b86df0042) (w 0xd642f881b50d0e 0x8644780690a4e 0x4246dd888f068a 0x223c01080690a4e)))) (q (q (q (w 0xc84201865e808b 0x1c0c13288d110a2 0x327c04b82ab032e 0x238c02a8257008a) (w 0xdb401084bb049e 0x149c4ca83590a9a 0x17c40da8687007e 0x337a010c069111e)) (q (w 0x223c01085f10d0e 0x1762448788808b 0x18c2034cb9b12f1 0x1c9c3c88281087e) (w 0x16cc3fa87f10fe6 0x4410981cd0bee 0x8dc47c839f006e 0x255c3aa89ed1752))) (q (q (w 0xf1c5488ab30e22 0x25e2ec851907ae 0x17d42e98045044d 0x3861548754817f) (w 0x1c22080c38111a5 0x19241ec4109867e 0x31e06388d282a3 0x1d8a0edcaf511a5)) (q (w 0x137c35141dd9586 0x8320f9c3cf0cf6 0x2aea0fbc71d067e 0x1c1446941fb84da) (w 0x3fe07f838a83fb 0x234a112cdb911a5 0x2a842c3423b91b2 0x93e33c8544847f)))))) (q (q (q (q (q (w 0x13ca132c7230a0d 0x2d22140c4ef13ba 0x1b2c469428f8cf6 0xa9632288d28527) (w 0x234a156c36111a5 0x212446943019002 0xc7e4ea83148613 0x145c314867111a5)) (q (w 0x19e4741824e8643 0x234c3608848864f 0xcae3b688d28653 0x234a196cbbf11a5) (w 0x337c46943458c66 0xd8620485c286b3 0x5aa1c0cca311a5 0xc64469438b80e6))) (q (q (w 0x233c0a888d08633 0x227c0cb415191ae 0xc1c2ff43919782 0x2342183c03f0ba2) (w 0x199c31d439f8c0a 0x317c73e43a78cea 0x10fe51588d28807 0x124c46f8adf1435)) (q (w 0x187414f4487807e 0x126634188d2853f 0x234a27ac68111a5 0xa44469458d8cee) (w 0x164e33088d28523 0x234a2d9c66511a5 0x18fc46945c38c7a 0x181636488d28b8f)))) (q (q (q (w 0x149a290c52111a5 0x18d446945278c3a 0x141e01f85068c17 0x234a281c03f0a05) (w 0x197446946158d82 0x18a601f869a8c3f 0x1a5a315c03f0d39 0xfc34c4633807e)) (q (w 0x17f601f85fc8c6b 0x1b922fcc03f0bf1 0xfc2fd4639807e 0x18f601f86e08bf7) (w 0x1402282c03f0a09 0xfc3714501807e 0x191633f88d28c7f 0x17fa14bc29711a5))) (q (q (w 0x187429245ff807e 0x192e01f8b528a4b 0x286a32ec61d1639 0x2ccc4694661807e) (w 0x199e01f8a3c8ccb 0x234a336cbaf11a5 0xfc52a467196c2 0x19fe01f8bb68cef)) (q (w 0x234a276c4ed11a5 0x19d44694681905e 0x1a0e5c788d28ceb 0x2522348c03f1281) (w 0xfc5ff4697807e 0x1a6e01f87548d33 0x2a4234ec03f107d 0xfc421469f807e))))) (q (q (q (q (w 0x1a9e01f87108d47 0x234a354c03f141d 0x337446944e389c6 0x1b064e488d28d6b) (w 0x234a364c61d18d1 0x314c46946cb9952 0x1b7e30e8c8a8da3 0x234a370c03f1659)) (q (w 0x334446941c38386 0x1b9630e8d988dc7 0x253237fc61d18cd 0xfc6054703807e) (w 0x1c4630e8db08e0b 0xff238bc61d18f1 0x35d446943fd807e 0x1c8e01f89588e3b))) (q (q (w 0x234a3aac03f1bb5 0x24dc46947659a36 0x1db65ab88d28ed3 0x3123bdc03f1295) (w 0x26b446940c58c3a 0x1d5e3ab88d28eff 0x234a3c0c96f11a5 0xfc10647859ae6)) (q (w 0x1e2670088d2841b 0x234a3c5cac311a5 0xfc3944791957a 0x1e7e5d388d28e53) (w 0x23e23d2cd4911a5 0xfc5a247a7807e 0x13de01f84f68f53 0x2d723d7c03f10d5)))) (q (q (q (w 0xfc20547bf807e 0x1f1601f89628817 0x234a31dc63b11a5 0x221446947d19d6e) (w 0x1fb630e88c08faf 0x244a252c4a511a5 0xfc69947f1807e 0x1fd661388d28fe7)) (q (w 0x4da3fec61d1ce9 0xfc02641378c3a 0x2be05788d2809b 0x1c322d7c61d0b5d) (w 0xfc1af470d8c3a 0x1c8601f872086bf 0x18ba0aec61d02b9 0x1874736462f8c3a))) (q (q (w 0xd6e01f835a9003 0x234a0e2c1c511a5 0xfc2c348159476 0x106e20d88d28b0f) (w 0x1a92358c6b111a5 0xfc1eb46a5807e 0x16e601f85b887af 0xaea017c03f005d)) (q (w 0xfc3ba42bb807e 0xc2e18588d28eeb 0x6fa417ceb911a5 0x12ac46941bf8c3a) (w 0x20ce01f88628957 0xaa241ac61d17b1 0x187425742a98c3a 0x1dae3b588d2895f))))))))) (q (q (q (q (q (q (q (q (w 0x234a41fc03f1159 0xfc43a46218c42 0x212601f884c9087 0x234a114c22911a5) (w 0x1874123484d9232 0xe8601f83a0848f 0x237a0a7c03f029d 0xfc29f4857807e)) (q (w 0x32e06588d28a7f 0x234a37ec03f0df9 0x13c469485b99ae 0x162630e8588809f) (w 0x234a366c03f0d99 0xdc446943df87be 0x2de05b88d286e3 0x234a431cc2911a5))) (q (q (w 0x1874050401b8036 0x21ae70c88d28143 0x234a15ac2b511a5 0x33446948759662) (w 0x221665888d2819b 0x234a121c24311a5 0x187407542038406 0x135e26b88d281d7)) (q (w 0x234a29bc03f0a6d 0x1874010438f871e 0xd4601f83508043 0x25a449ca4311a5) (w 0xfc0704097807e 0x77446940e18c3a 0x7ce30e81f283bb 0x234a01fc03f047d)))) (q (q (q (w 0xe9c469423f8722 0x88e48e82228723 0xb20c4c2450311 0x44c08a81d502fe) (w 0xb3c06080bd000a 0xb405e84e4805b 0x19f410386af053e 0x1dec47e402d860a)) (q (w 0x1c6c2b183c0817b 0x175c06a82850a4e 0x17c434288b310c6 0x44e6bf812b01d2) (w 0x9d43a183e11195 0x4ac463811311a2 0x359c0c9819513c2 0x35fc45988d70d72))) (q (q (w 0x45612b8003119e 0x2d0c468826b0225 0x1ae46b3812b118e 0x95c4678d7f1166) (w 0x235c08a8cc310a2 0xb3414281da8227 0x2bcc2eb869d136a 0x44c41b82530332)) (q (w 0x235c35c8d6701aa 0x1e42f88d7f1166 0x29b44954113829a 0x1dea08ac5f10012) (w 0x142c4654207880e 0xdb41f38407097e 0x15423c847510a2 0x4bc5178d6b0716))))) (q (q (q (q (w 0x231c35187ad022a 0x44c54a8d8f0bae 0x22cc46b86b91ace 0xc2089c6851afe) (w 0xecc304810b013e 0x94c29080251002 0x1f641c6875d02d2 0x15f40048a6d036e)) (q (w 0xc62f88685152a 0xdd408c809b1101 0x53406a87fb140a 0x22cc46b86b9050a) (w 0xc439b81991afe 0x1a2a018c1130656 0x17b4001807903fe 0x231c46e820680f3))) (q (q (w 0x27e0918a188137 0x42e7018a190011 0x358a089c5f103ad 0x12fa08ac6a70a32) (w 0x1b141048b4d008e 0x11e10f858f0da6 0x1c5438982390a89 0x75e2ec888e829b)) (q (w 0x6fa0ffc54f1751 0x299a103c8a3050a 0x211c451421f8f96 0x53a11cc8cd119e) (w 0x191c34b4245850a 0x1344084429f838a 0xdac1e980b8859f 0xda422a810e8173)))) (q (q (q (w 0xe3613b85c6821f 0xe9e09282931675 0x1c621d9c5211201 0x301c11086f5068a) (w 0x2b542e086c51c1a 0x19846db8590868b 0x232c24188cf03ae 0x51c3bc88d51dbe)) (q (w 0x9bc1338e990442 0x13ac2648191032a 0x24443b343c189be 0x3a8c29a43d395aa) (w 0x1a745e487db07f2 0x172c264837307a6 0x179c44781a31dbe 0x233456a85c1180e))) (q (q (w 0x178c46a88cb118e 0x23241e08c070bca 0xd1456a84df0b82 0x276c19287848783) (w 0x31c11d80c10c36 0x13d428687910f16 0xafc56a83450782 0x1b142e08191032a)) (q (w 0x186a060c10109ce 0x8845fb856d1a0e 0x8a430f877f09ce 0x1b142e080c10b1a) (w 0x186c13788508183 0x15b43bd83f9080e 0x137c56a80991196 0x31e76f85c10992)))))) (q (q (q (q (q (w 0x31c23d85031195 0x1a443e184c909be 0x10c465240c79dbe 0xaa40fc80ac8323) (w 0x6440a38525018e 0x137c2e08ad50ada 0x1b1442080c109d6 0x223c2ef8098818f)) (q (w 0x301c30882671246 0x2b542b680c70b96 0x1a8404c40c78b82 0x172c126861307b6) (w 0x131408c87be8323 0x14943bc81911166 0xcd474082210436 0x30426e85c10df2))) (q (q (w 0x31e36280c71046 0x22cc1428729119d 0x14941248c21111e 0x31c0628349066a) (w 0x22720c8c0c10d8a 0x233c394888f0a72 0x184c10d8335050a 0x8842e081910bc6)) (q (w 0x30436280c7018a 0x31c06283491166 0x178c2cd80c10d8a 0x31c062821b0322) (w 0x3062e086c50182 0x15aa062c1f5117d 0x23c4bc40c78906 0x6566c8821e8323)))) (q (q (q (w 0x7e643487f71195 0x51a10dc4eb09be 0xc34004421f89be 0x8a6115891d0443) (w 0x236a137c6470719 0x1dc442a432588fe 0x2eb415b8196868b 0xd261358267087a)) (q (w 0x17c408980850481 0x5460a888d4871b 0x19e402581590de1 0x56657e88d68097) (w 0x173454089f70d3d 0xf4e2d181148783 0x282218c49f12e1 0xc44351445581fa))) (q (q (w 0x232c1a888d48623 0x22ca23fc1d708f3 0x163415a415982b2 0x21a402e88d4856b) (w 0x22cc42c88d680bb 0x220446588cf11a2 0x137613b85c2898b 0x8f2272c17906e9)) (q (w 0x1b4211ec6050a46 0xcdc72844e78526 0x47408d87290e4e 0x66c0d08245050a) (w 0x142e06c854a89d7 0xc22286c58d06b1 0x185406c866704ee 0x11ec26482b48613))))) (q (q (q (q (w 0x8f611e85c68a33 0x117229cc52107bd 0x1f6c34e445d8302 0x163e29084bc8a97) (w 0x35822e0c4df0201 0x2ff40e146098dde 0x18543b641c39ac2 0x14841d983de8c27)) (q (w 0x187657c81008767 0x148416d879f1259 0x1d5a345c2930bd2 0x5ec6a946a18bc2) (w 0x1bd63b188088d47 0x15dc76f820507ad 0x200c4828a668df3 0x1dc621586168e33))) (q (q (w 0x14c23c8c1cd154d 0x30e43f647d994d2 0x1fee036816a8fef 0x12e2404c4930cc1) (w 0x3822227c475089e 0x48400380051006 0x184393400781e2 0x1b3c42e406180c6)) (q (w 0x208e38086ae8973 0x12fa420c5f118b9 0x16cc31d48558ec6 0x191c2e143918722) (w 0x152c299463b84ee 0x101c1a2454b9dbe 0xd1676f8833107e 0x1a6a132c48304c9)))) (q (q (q (w 0x1214283469b9dbe 0x5d242ec40710b3 0x34420bac4d1067e 0x36a46064863914e) (w 0x2c1c373489f8d0a 0xfdc1f7847100d6 0xdc6322837080d7 0x142a1fbc6470c7d)) (q (w 0x57a238cedf0346 0x13be28a851109de 0x8ca11acedf0469 0x3b7c11842339dbe) (w 0x8de76f82368463 0xb1a165cedf0595 0x3b7c16642c79dbe 0x198676f8660859b))) (q (q (w 0x199a373cedf1449 0x3b7c33b46679dbe 0x1a4676f86908cef 0x20e234bcedf0d2d) (w 0x3b7c34e48399dbe 0x1a7e76f869e8d3b 0x1c0a353cedf0d4d 0x3b7c1c247039dbe)) (q (w 0x1c8e76f8722870b 0x157a3bdcedf0ef5 0x3b7c384455f9dbe 0x228676f8b428e13) (w 0x284a453cedf155d 0x3b7c41648ad9dbe 0x1e9e76f87a6905b 0x15aa205cedf0815))))))) (q (q (q (q (q (q (w 0x3b7c3e2456b9dbe 0x1fc676f87f08f8b 0x27238fcedf0e3d 0x3b7c48d409d9dbe) (w 0x22fe76f8bc8915f 0x1a92301cedf0c05 0x3b7c1ec46a59dbe 0xf5e76f83d687b3)) (q (w 0x1aaa2dccedf0b71 0x3b7c32146ab9dbe 0x1dd676f87748c87 0x20fa419cedf1065) (w 0x3b7c421483f9dbe 0x215e76f88569087 0x14da39acedf0e69 0x3b7c3a145379dbe))) (q (q (w 0x25e76f80968e87 0x88a183cedf060d 0x3b7c1a842239dbe 0x38676f80e086a3) (w 0x11e2243cedf090d 0x3b7c16744799dbe 0x31e76f80c6859f 0xf4a04dcedf0135)) (q (w 0x3b7c08443d39dbe 0xc4676f83108213 0xf0223fcedf08fd 0x3b7c08a43c19dbe) (w 0xa7e76f829e822b 0x542460cedf151d 0x3b7c05e41519dbe 0x142e76f850a817b)))) (q (q (q (w 0x2022184cedf0611 0x9bc33348099dbe 0x1b3c3c1426f8d2e 0x1dde33c87768f07) (w 0x2bb2157c4f5055d 0x169c41248c38d9e 0x213630a884c904b 0x135a35bc5cd0d6d)) (q (w 0x19ec61f44d78932 0x4562ea811491a7 0x21ea1c1c6850705 0x176c421487b8bb6) (w 0x15fe33c857e9087 0x167a140c2811c55 0x173c1e9459f8bde 0x7fe2e681fe87a7))) (q (q (w 0x20721f5c42107d5 0x17c41a3481d8d0a 0x15be2f1856e868f 0xc21aac68706a9) (w 0x6e437f4031857e 0x1b1c06948d98d0e 0x17940da807d132a 0x162473e832e8d8f)) (q (w 0x166446584790ef6 0xfcc57983f91192 0x1fd400c87bb124a 0x40a46fc5e508ae) (w 0x18d42d084891306 0x153432486170c66 0x151446a88c907da 0x6642cf8387182a))))) (q (q (q (q (w 0x230412b825904ba 0xafc46f80550466 0x7ac34385e50fea 0x207c34d89ed111e) (w 0x1b1c0eb86911062 0x149c46788d70032 0x115c42888b30fea 0x116c33141039786)) (q (w 0x232a0ebc5e50006 0x26c447d847b0a0e 0x51c09686890f0e 0x1eec1f983f90806) (w 0x118c2f284570032 0x1ec08181d71192 0x1ec5c1410390da 0xfcc1fc882c83af))) (q (q (w 0x7ac1e988cd0bde 0x2e6c45988d7119e 0x9d406942598032 0x6d408982db03ea) (w 0x131c389873f0976 0x36fc29380030be6 0x96446841138fea 0x40c3fa8113111e)) (q (w 0x44e099807b1b7e 0x108c465832f0ef5 0x642f783f307f2 0x40c44c811303ae) (w 0x44e099807b1b7e 0x25f40ebc0030d29 0x4cc03d811304b3 0x8ac01082588227)))) (q (q (q (w 0x1fd4099807b0226 0xd941be806a8043 0x4a43448b1f0806 0x1ac03d81d680d7) (w 0x39142a1406b8252 0x17bc1bf8c7107de 0x1b3c293870d0806 0x17bc09487f5098e)) (q (w 0x40c010806b0d0e 0x1b1462840219786 0x1efc45140218042 0x1c2405e406b9166) (w 0x248c38b88d5025a 0x100c25f81590992 0x249422b860f0b32 0x36fc48b83f307f2))) (q (q (w 0x131c36282dd03b6 0x2bcc01085f30266 0x26746d140bd80fa 0x12fc03e85f307e6) (w 0x215205ec133017a 0x1f42f98103924a 0x5b43bd88ca8227 0x296c25f80a50992)) (q (w 0x75402083f307f2 0x14ec53a89750382 0x7d436287ef01a6 0x17cc26380031a7e) (w 0x36fc48b8113017a 0x2bcc16e813303b6 0xdaa020c02100fa 0x249409980411b12)))))) (q (q (q (q (q (w 0x10603e85f307e6 0x2d1c26387831ae1 0x2bcc16e80410e26 0x10603e80210006) (w 0x17cc03e81330205 0x17cc6d184be814b 0x29d205ec13300fa 0x122081c0d30a76)) (q (w 0x40c307814d0806 0x149c36280210fde 0x2a341f98dbf0526 0x115c00189250082) (w 0x17cc03e8133098e 0x8413380c48043 0x10649184be8043 0x36045c18da70989))) (q (q (w 0x1b146df83f307f2 0x4cc26380210da6 0x2f2024c5f300fa 0x860108049014a) (w 0x2b4c0af8b1f07e5 0x12fc38a8da28093 0x233a03ec049098e 0x23240eb843d08fe)) (q (w 0x59c0c580e9020a 0x16646df80210b92 0x10435983f90092 0x131c4928c5f07e6) (w 0x12625f807d0bca 0x232c03ec3f90ef5 0x12fc38a84c907e6 0x3464237816d098e)))) (q (q (q (w 0x8402484571132 0x1ec0ed8dbf0552 0x153471040218266 0x12633e86af10c6) (w 0x148a03dc2930981 0xc7410140a5983e 0x105c4e084170b6e 0x2bec30340bd8c0a)) (q (w 0x31606d8461153a 0x199c3c386250105 0x20e17980d910ae 0x8d2081cce71725) (w 0x320409a410584ae 0x25ec16f411384a6 0xc083811304a6 0x17b40d9807f0b62))) (q (q (w 0x2c6c37f4129800a 0x6cc03f85b1000a 0x1ea445941338fa2 0x5640b5811911ba) (w 0x18643f6813309c2 0x4a43e888d90f2e 0x16c408380050226 0x1fc12a81e10006)) (q (w 0x41e07b81b30bda 0x44e30284991761 0xc5a094c3bd03dd 0x233a099c3150072) (w 0xcac5f141359632 0x38fc004414d90a6 0x1bc4db816682bf 0x5b403983db11ba))))) (q (q (q (q (w 0x9b4468406f9daa 0x70403788808383 0x1be76a81710ba2 0x1bc0b8c12b118d) (w 0x292c67e88d080df 0x1bc44785d30b96 0x5c4447406f9daa 0x23442e985d102e3)) (q (w 0x75e6f780088383 0x37b409341ef9bda 0x7d63928146824f 0x2401084e51495) (w 0x51c0fa80e501be 0x80e03784fd10d2 0x9660e085731495 0x1e1212ece1b111d))) (q (q (w 0x5b412c42678a42 0x1be03788690406 0x1d40e084251911 0x452037c20300de) (w 0x14b431642038b42 0x158c31783e484b3 0xb762b88c9e84eb 0xe5a16fc199058d)) (q (w 0xa4c567431d84e2 0xadc15585c686cb 0x78c0f489d48557 0x1a6c39c83170f52) (w 0x21840b7888c856f 0x222c0b7885e870f 0xef606a82ca872f 0x18b21f2c1990599)))) (q (q (q (w 0x52a1f6ce5b1cbe 0x3e4392414b893e 0x7d21f7c06d028e 0x594009806d0296) (w 0xfba0a5c16d01f2 0x5b40a58111093e 0x51a009c01301f2 0x4c0b4414b824a)) (q (w 0x2dda009c0f902da 0x14420fac0f90d0a 0x5b43fb821b0f36 0xfbe07c84728437) (w 0x78436788350a25 0x2be424a8b9b0466 0x5b410d869b13da 0x86e0988b0700aa))) (q (q (w 0x223c02a882506b5 0x2e6c61982a900fe 0x126c07c8763092a 0x86c154869b13da) (w 0x1fc447808110a6 0x4c40b6801d07de 0x1b60fa801300da 0x206428816f1101)) (q (w 0x3e40b6806d02d1 0x5be0b687ca80db 0x5bc098861d10e9 0x4e07c801300da) (w 0x3a62036cac1111d 0x3e6129825503b2 0x1c220b7c4e1097d 0x7cc1c383970382)))))))) (q (q (q (q (q (q (q (w 0x109c3d081dd0852 0x2bbc28a84c909b6 0x766434816d0a22 0x272c0ec8637160d) (w 0x5b40b280e902de 0x27844e5816f02b2 0x4c004416f8026 0x26a20ecc16d145e)) (q (w 0x346409841dd82da 0x5bc0ec81dd02da 0x1efa009c01313c2 0x185c5cd416f82b2) (w 0xc6c44741d984ae 0x235c525810883bb 0x7ce459888111aa 0x161a0fac60504cd))) (q (q (w 0x9b4447421b8232 0x43e087842884a7 0x652009cd7f0025 0x184395419582f6) (w 0x99e2dd866c84ab 0xd2c04e8c2307cd 0x1eb400988cb118e 0x28e434e431b8f0e)) (q (w 0x84431c435b8a6e 0x17e42fd818f09fe 0x194c2d68bf10f2a 0x22fc36b85f88423) (w 0xbb431982110822 0x27dc3fc881f05e2 0x120c34f86910fe2 0x1c0c5ac87f08423)))) (q (q (q (w 0xe5e3228892870f 0x280c32c82a30ccd 0xf9e3ca87e51032 0x4600780110e45) (w 0xe601c803b07ad 0x71e0e581c70461 0xad440a856915a9 0xb3413b83208397)) (q (w 0x192a15ac1a31cde 0xd1c447402f805e 0xd1e0cc82ca8643 0x2ab21f7c4c90cc1) (w 0x2bec26584010f62 0x198438187b90f56 0x3aba201c69d0d4e 0x158c0fd44178e1a))) (q (q (w 0x108e45288aa83f7 0x327a208c4110e05 0x120c205442781f2 0x8462a782108817) (w 0x1dc2214c3051a9d 0x1d0c463445784da 0x147c39787d488b7 0x6d416e842688c7)) (q (w 0x109e67a88c885bb 0xfd40cc80551181 0x2f3c46443f5982a 0xb72239c47b0906) (w 0x1f4444742dd8be2 0x7842d0843e88ff 0x126e3988606887f 0x141224fc56710d1))))) (q (q (q (q (w 0x1e6225dc3fb099e 0xdc40fa44cb95aa 0xdc629086450cca 0xdac28783b10511) (w 0x17a426f8b67016e 0x1bd21d8c5210c8a 0x56466744db8b8a 0x132427084df1322)) (q (w 0x17c420b44ff89fa 0x1e74245853e882f 0x223a283c4bb09f2 0x145c2e1451f8be2) (w 0x16ac32385830a5b 0x14de35f81e71092 0x223a14cc299111d 0x1a3c3ec40a18142))) (q (q (w 0x115634484548a77 0x1fe4245848f083d 0x79c2d58582883f 0x12bc0c284908917) (w 0x1246143872e830b 0xb9229fc5e7111d 0x4e22a2c4990aea 0xa4407c457181fa)) (q (w 0x17b40d98dfd05ca 0x2c1207ec0fd0932 0x6ce2da89930756 0x3e62a2857501f1) (w 0x15d407c829105cd 0x31145e340f98932 0x169c00442918b6a 0x223a057c0af0042)))) (q (q (q (w 0x244456b42bd857a 0x22dc15d43ab8526 0x115c44745758526 0x336066829088af) (w 0x38142cfc4c90201 0x16b660d82ba8b4f 0x18fa13ec27d111d 0x8f432381010992)) (q (w 0x26e44fb831704ee 0x15c42a2423d8d72 0xa4c27a80cc862f 0x10746028102819b) (w 0x40e0e185b50996 0xfda0e1c5db1105 0x46411e43f78992 0x22b211ec4f503b6))) (q (q (w 0x107e348809d083e 0x129627a87330949 0x2d4421e834914f9 0x19e4144856f00a2) (w 0x8fa028c5630bc6 0x8fe2f186790772 0xd021dcc66906d5 0x3d418c434188f6)) (q (w 0xf2c24b847481eb 0x5262b681488633 0x1ff21e5c4a10de1 0x2272181c67d0606) (w 0x1c041c744a18cfa 0x1bca1c7c61f0d96 0x18b43238927194e 0x15943b4830a8a8b)))))) (q (q (q (q (q (w 0xec2136c56304da 0x1a1423a430b86e2 0x1596417858e8763 0x15b60cc8cd90fe1) (w 0xec22b7c76d111d 0x294c44743b18946 0x2de25a80b68947 0x200225ac979119d)) (q (w 0x197c0cc854d06da 0x10da2b8c2350eaa 0x198221bc5131642 0x167e43a847b0b3e) (w 0x10422d8c1a31b25 0x8444644411891e 0xce439442118026 0x1474245427f84fe))) (q (q (w 0x123e29284bc8673 0xdf61b5837d1811 0x603280010e79 0x109a032c0751cfd) (w 0x1e1c4d886610576 0x16de0428608884f 0x2144b4815f101d 0x2b320afc5f31356)) (q (w 0x2441af4097812e 0xab2048c1eb0c02 0x22c10b45c58bde 0x22e6ff8979067a) (w 0x132c2da8c051671 0xdcc1e24217883a 0x120423e84051c0a 0x1016241809c878b)))) (q (q (q (w 0x223a10dc1e10435 0x120c0ba441d942e 0xb5e33d82d68b93 0x230204bc0971c1d) (w 0xcdc19d811b04aa 0xa14394824509d6 0xf7a12ac69b13da 0x27e219bc5a70e16)) (q (w 0x4943ba45d189ea 0x179e1e2809c8bb7 0x118c06e82b50621 0xdcc73786fd0e6a) (w 0x1df430285770346 0xad634e87db0d36 0x3a460884c90f5d 0x118e1ef85230ed6))) (q (q (w 0x146604e85190ef5 0x16846b0878b0ee5 0xf7c28b85231c1e 0xf5a2f8c69f0fd2) (w 0xf741b987d30a3a 0x120c15d8403195e 0x1e1c4d884f906a2 0x2914377843887bb)) (q (w 0xf445224085810a 0x17ac25e859517be 0x13443f943d18d9e 0x15122f9c5a30873) (w 0x306c33042a98552 0x18261b9802e8a8b 0xcfc38f88e90c7d 0x1866348883109a2))))) (q (q (q (q (w 0x232230ec3710ce9 0x1604518462587be 0x8465c8a65097a 0x70e0e188868b03) (w 0xc9641f83450649 0x29c2196c58d0659 0x1804423811504ae 0x101c321462f83d6)) (q (w 0x2314427887f116a 0xf2e1e58b908c6f 0x18d2321c6050701 0xa143248ab104b2) (w 0xa6e14d85c284b3 0x7ba31ac641111d 0x26cc69a41ef993a 0x6f2064c4950192))) (q (q (w 0x17b444741bd8456 0x6de0db888e892b 0x21a03fc07f111d 0x9ac44740878456) (w 0x9ce115827284d7 0x225a0dac1b5111d 0x1cc44745ed8456 0x6b60d6888e80e7)) (q (w 0x2262320c22b0f99 0x291c447464b8456 0x19961158a7c8cc7 0x223a1bdc37b111d) (w 0x1cdc4474669935e 0x19d61158c628cdb 0x32fa347c22b1b55 0x8ac37246958456)))) (q (q (q (w 0x6ee11581ba8d7f 0x223a363c22b0e21 0x92444746cb9bda 0x1b4e536888e8493) (w 0x223a36bc967111d 0x34c44745bd8b7a 0x1b96513888e81a7 0x223a377cb01111d)) (q (w 0x6a44474145828a 0x29e053888e8353 0x223a379c97b111d 0x8ac49a46f5932a) (w 0x9a6134888e8e13 0x2012385c921111d 0x8ac25e47118456 0x1c4e50c888e897b))) (q (q (w 0x223a395c879111d 0x33c44742e185c2 0x1c3e115870e819f 0x223a199c333111d) (w 0x20dc44747339aa6 0xbf611582fc8e6f 0x223a39ec80b111d 0x203444742d385a6)) (q (w 0x1d56417888e8e7f 0x223a3b4c873111d 0x4ac447476d8f6e 0x15fe115857e8257) (w 0x223a2b9c573111d 0xf84447437586ea 0x946128888e87c3 0xc9a3b8ce03111d))))))) (q (q (q (q (q (q (w 0xe2c44743278456 0x88e11582228717 0x223a1c6c38d111d 0x42c44744e589ca) (w 0xd261a4888e8217 0x223a018c031111d 0x27c447407980f2 0x1dce407888e813f)) (q (w 0x223a3bac907111d 0xecc44746138c26 0x1e11580068767 0x223a3c1c841111d) (w 0x10a444746a38d46 0x7ee0fd888e8853 0x223a093c127111d 0x41c44746278c4e))) (q (q (w 0x7ce11581f2820f 0x223a18bc317111d 0x1ba444745b78b6e 0x163e115858e8dd3) (w 0x223a115c22b091d 0xc0c447448f8942 0x3e607c888e8607 0x223a16ec2dd111d)) (q (w 0xb64447415f82be 0x9b6136888e85b3 0x223a20bc417111d 0x3274447445588aa) (w 0x216042888e8943 0x223a07ec0fd111d 0x4c46441ef83de 0x24c04782348f0b)))) (q (q (q (w 0x2ac00b8dcc811f 0x1a94072886e802f 0x5a409780d50012 0x5b4624805502ce) (w 0x132433f478b8f0a 0x4bc0b284c101aa 0x19fe43686948983 0x8320afc02102bd)) (q (w 0xc520a1c143027e 0xbb41f681e3067a 0x1b9c3be873914d6 0x836142869b0d3a) (w 0xee62b483b90d59 0x4f60a7813d0e51 0xcf429b82770e51 0x646049819087db))) (q (q (w 0x15b229bc3ed1bfd 0x1e1420f456986da 0x119a063c5cf018e 0x14043c28443088e) (w 0x28cc4f489b108ee 0x153c315881f1052 0x149425e85b68adb 0x21dc01b85408b9f)) (q (w 0xbb41098bcd0a56 0x1eb43de8b730f0a 0x107c18380c70ff2 0x231c37087870a9e) (w 0x232c74988d10696 0x15dc47088b3119a 0x31e46a85cf0daa 0x31e06385251841))))) (q (q (q (q (w 0x27b40f1825b0461 0x68c2a7869b06b6 0x6c4928d608427 0x2322183c5eb018e) (w 0x1e24464435b8b5a 0x34ec00480cb0c12 0x231c48688690036 0x233446588d10696)) (q (w 0x1e418380c71166 0x1e2a20fc495057e 0x7e22a0c7870f5a 0x2dc42608169053a) (w 0xd2c0d584830036 0x1e14009816d1196 0x1e418380c7083e 0xa7646a86c3057e))) (q (q (w 0x232420fc4830c11 0x231c2a781a3066e 0x233446588d10696 0x31c47082bf1166) (w 0x323219bc29d060e 0x1df43d683bf0e6a 0x18c3f087df07fa 0x37ac43d8811006e)) (q (w 0x231c0d5854f0346 0x233446588d10696 0x4c3c288e11166 0xa741838577066e) (w 0x1784081429d91aa 0x101c44d8e668207 0x6ac241802f07f2 0x22cc46688cb118e)))) (q (q (q (w 0x10b427a88c9060e 0xc1e06386c3053a 0x6c27184570b31 0x16d418380c70bc2) (w 0xa42183c8d5053a 0x138c01a80cd0856 0x111c50040cd8b6a 0x1cd423382bb00c2)) (q (w 0x26c41fd8401046a 0x18244f6877d0f7a 0x39bc24187e10fbe 0xeac12b80cd1192) (w 0x17740d18103118e 0x22cc46688d51196 0xc1c6108517018e 0xedc01240cd853a))) (q (q (w 0x6cc5e381bd13c2 0x10ac13881631326 0x35400d84e30756 0x1ef470f852b10a2) (w 0x231c73787df0f5a 0x233446a88cb0206 0x17842da80c7057e 0xa741838c210a2e)) (q (w 0x96066878502da 0x14d4428836d00c9 0x255c09581a31656 0x235c573854f0ffe) (w 0x233446588d1044e 0x962032c0251166 0x33c42fc85a71a4e 0x1f0c40f877d14d6)))))) (q (q (q (q (w 0x1a7420888ad0ffe 0x1ae457386910d36 0xd2c46b88c70a9e 0x22cc46688cb11a2) (w 0x19603288e1004a 0x89c46b86b90421 0x22cc46688cb11a2 0x19646a802500ca)) (q (w 0x1512063c2af06f9 0x35406388690926 0x232c12c82cb017a 0x1a6c3be8691103e) (w 0x235c35c869d14d6 0x33601a81a31166 0x21f407480bd018d 0xd6c15f8035019a))) (q (q (w 0x1a443e1812b0456 0x1ae446588cd00ca 0x2f6459802511ae 0x233405e85dd0255) (w 0x21f45e58724817b 0x233416782591102 0x1df4348881f1196 0x237434e8a6b0d36)) (q (w 0x9446b86b9017a 0x31e15f80791166 0x235c35c8a950b3d 0x33603c88dd1166) (w 0x23240d584830805 0xafc06380cd0207 0x9446b86b91196 0x2f446388dd1166)))) (q (q (q (w 0xd7c2ab8d16818f 0x1cbc1bb800d0a6a 0xb1c16580b104f2 0x1a743ed869b0efa) (w 0x1cba006c6fd0346 0xd7c18a80630506 0x3469281e3067a 0x1ce428380c70dfa)) (q (w 0x231c348869b0f86 0x235c35c80bd11ba 0x9445988cd1196 0x8e011837a801b) (w 0x794203876910a1 0x231c352854101aa 0xafc03c812b11ba 0xd7a058c8cd0f0a))) (q (q (w 0x464189816300aa 0x1d1c2068176817b 0x1b6c403874d14a2 0xadc19e833f0db2) (w 0x195406a80dd017a 0xb2c16385570ca6 0x120c0b687f10d2e 0x1a4441887c30346)) (w 0x177434d877d08e2 0x5ec7850d72 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2877773149089082458118),(3,927842139089559599),(6,614089292363962158299606343712),(8,517972787932028935),(9,1761313),(10,963884131992879242),(11,4726370954754116574936580775616654),(12,13893034107),(13,15771754610),(16,1695883),(17,113810661761070),(18,76473708734158226540937271),(20,62870636635070971071570062),(21,1121523315909451977),(22,42041886221535592520729387290466631795),(23,18943588268311194510422012579210027040),(24,1135034114119229486),(26,16577650735),(28,4501501008774590324747),(31,619036515064292470473548554282),(32,14564335770),(34,15503646766),(35,16846266539),(36,487325726033613728886811414568206313807975),(37,5111783787106347388627873710063731),(38,9150666050926625734753),(39,76473745564587181741637746),(40,75264524642109967228846224),(41,138546586230899),(44,111230030490288337657135151),(46,74959009175805050053246998),(48,1751943688910684175),(50,74962256311734760719728695),(52,91282754466637057448337422),(53,6863008513781435695130),(54,71939720181057731651780654),(55,129200066142241),(56,136903090692231),(57,9731956782),(59,16979828890),(60,1058472368484212782),(61,14765211762),(62,7711288522444781617184),(63,9597673518),(64,85771570913305),(65,302093943834922710904479342617),(66,72544220155512523647483950),(67,7600707155339020124207),(69,1432403508107330042181900375915180327583513747116402656373032150712337),(71,91277958029418129682341905),(72,6125589790014956169613668967112721),(74,614092617278964055144869986470),(75,270913261951406428638178391243352666033196362637852710),(76,1139547611097399374),(77,69520835235892032908296209),(78,4501514514075243634720),(79,86321730248750),(80,74355800919336318439153710),(82,1053967121804353671),(83,8892366589103935897646),(84,108202698242195238399959087),(86,16711630971),(87,1017931727178752114),(88,41210834805109372621183443691312103457),(91,74962071826276326110314610),(92,544757698065646727009408336024),(93,84672462856331),(94,2535600813079384654190100932321313),(95,12281847919),(96,139104395567159),(98,55497500129265117808062694696736448535),(100,1085491219684130973),(101,608052477799702617),(103,1058442679187234862),(104,4462655056206179551408873255616652),(105,1071953479478632494),(112,237510216015982),(113,123709018407069),(117,15939108389804003188846),(118,1107986675685130387),(119,136903627563161),(121,135254427492499),(122,8486470661088258187378),(124,589314772590751179924782719022),(126,71032324826547965316186158),(127,7896026205001734037643),(128,1802354),(129,313095338594636533124672391860812509732896),(130,11142630618130907709454),(131,1058469619772219438),(132,37783396492997435882692637),(133,968358592347521070),(134,100615851294873),(135,557139818541522605079736270993),(136,7969808679346279465096),(137,129206509297778),(138,4501523527323087593514),(147,5903665252851260669998),(148,896305464738879200474396319755),(149,1695790),(150,15705358447),(152,123155504037921),(153,11585104750433446281227),(154,128655343083563),(155,1053968764359983142),(156,1035928528602734689),(158,36876185367217832632524829),(161,36876296200809610224082973),(162,137454457380910),(163,123155772473377),(164,626472924402999487571951165616),(165,123155705364513),(166,113257348980783),(167,4501487471584208085018),(168,9298276037814301646908),(169,1121520013012082833),(170,123709823811729),(171,9335174030110903435433),(172,138550948626493),(173,1112489724482896014),(174,9076635854412245426291),(175,1053956124741730350),(176,85221950218374),(183,623978000606345864237409558554),(184,639022),(185,1008920128266567713),(186,309521584070576445756839034909),(194,9335110970915060654195),(195,1139547610023583904),(196,15100747921),(199,222104838832168),(200,91277847348960285098778641),(202,14429692049),(206,12987588814957059964960),(212,1112502919226253358),(213,126458200178759),(214,127004935774254),(218,127005875298350),(219,127004801294382),(221,609138438938087850119728775215),(223,1053968764427460658),(224,1966191),(225,1035941174462767132),(226,75567014409981849658343538),(227,11142328847818815782953),(229,1139547610426310770),(231,13208364209366475677737),(235,87971199008902),(236,8781713142956679372847),(237,1261682),(238,132502560841774),(239,136355549880457),(242,100065759387671),(246,11585104777371481120794),(247,10738671662),(248,32038452888361113923944458),(249,623996740801544079226641809455),(250,74357608916448118452666482),(251,309521886228302903970927714330),(252,123155772538913),(253,9187564043225038725166),(254,1058472919313989746),(255,108203325485551235583762470),(256,10738704519),(257,8744306193321966755882),(258,128658296430691),(259,8634112154473709068347),(262,1393962652810147844836487097134233664891576367),(265,166077901943328719537244615845126540288047),(266,9187564045425673248975),(267,1139543212849717455),(268,113643491678320666228826199),(269,51687297828690631019946039),(270,1035946125621125267),(271,1139532212229767201),(272,84122438606986),(273,91279212552164965228003342),(274,139104932872306),(275,16108011631),(276,5645361287974604906543),(277,8671005656369721139247),(278,130845172359183),(279,1035941176476033082),(280,11142328842871013457958),(281,11142328842871013457934),(283,11142328842320922066958),(284,108207494967663784778072111),(285,124259243802738),(286,126039003165441644869156923),(287,9187564043225643221106),(288,609138438938087858917432672390),(289,76473745587108477003858034),(290,36876480731300742438445082),(291,837769594504372278),(292,9335169526511208603694),(293,16778715287),(294,128658297176175),(295,9187550532977523703974),(296,72846525437937515333238830),(297,132503030603822),(298,20273059685203537327191469675252088861),(300,511846162931753000426578515428903532036151),(302,87971467501614),(306,12987052816778589241376),(307,9335174026811630264434),(308,8781474430736019865646),(309,132503030800430),(310,41875732783973081560175827736834490414),(311,41543364643135063137197484412556992534),(313,797231703320035375),(314,5111783788617615375138546592907379),(317,1139543212849717474),(318,932345739991900206),(319,4612203991212367454255),(320,1121528813467205789),(324,609138438975003871660595617998),(325,36272091640008663909163026),(326,13872496542763753201720),(327,136904298913942),(329,2056306),(330,932345737978658951),(331,100617327632498),(332,74962293209700666021363758),(333,5071211541165059775665357894860914),(335,340323577735421535248440170815168390561848),(338,1126035161940902002),(340,7505118026577715676312552738668594),(341,1126035159189463154),(342,139104194715762),(344,1121523862846480534),(345,1121531562716274869),(346,338960286000367146737008977296767253405743),(348,10067492998),(349,12987052816778924843040),(350,8634008573885799260206),(352,13892821137),(355,1396146674501828646),(356,11437499272096421175318),(357,1396146674501730326),(358,1396146124410372118),(359,37783396492997436218236957),(361,1139539913509019694),(362,11585361489697066795034),(363,9187577553474769576142),(364,1071983718799826990),(365,1121523315976364201),(366,1040432129304018990),(367,1396207697464320050),(368,139104731668526),(369,1121496924475826326),(379,137455464177710),(380,1139543211977146528),(381,4427475311459307946008),(382,74357424336415739056619567),(384,15101132914),(385,9187316318854703898670),(388,5132066160739880587974341470642201),(389,5132031531366104827449443739943026),(390,10268844167),(392,4501500997778400657430),(394,11585104750433446281258),(395,569517404623305257156766081070),(396,75264709154589449443999894),(397,40878629203353164456082629307111686158),(398,1085494517749325969),(399,52174673437100231914691127032965840902),(400,74962477695182193260814382),(401,12282208409),(402,2810198823576647126604852281681918950040592416),(403,616566079210716153307842617391),(404,139104932479090),(405,15772475506),(406,136905372819570),(407,138548934877277),(408,16912957563),(409,1121523315976249390),(412,60154747091789022205423765314756632621),(416,7261719187864201837206525893615686),(417,36574286124867380379582496),(418,23021148762739893261146949891538280038732533456928),(419,1396207697464320022),(420,9187564043225642967086),(421,131955220553809),(423,9187586561774139834552),(424,36876702105761318703857696),(425,100616522227758),(426,614090803816416128957213229191),(427,139104597115068),(428,16510730354),(430,132506251927705),(431,4501469454986473979918),(432,34155954825249060334985233),(433,220457719136328),(434,1286258),(435,8892402627797499715784),(439,297137346941367964621597106216),(440,8671010163267883942002),(442,87971467452462),(445,13893156910),(448,137455665528946),(449,1121523315238314134),(450,563012083009781840),(451,40047821022298030299347705220013948960),(452,614092617278964055144870125734),(453,84672462856238),(454,5030646720749015262805147654340654),(455,76473745677185969257300082),(456,1117021915707777138),(457,34759827421229969580310534),(459,15503843442),(463,13208949747138566045766),(464,2454451367623780566116675438895118),(467,15100780658),(470,1085491218744606873),(471,1925277),(472,1040449725114032278),(473,8671010164367126577198),(476,626472924587520979751449231544),(478,1396198901371297830),(480,4612235519711515476028),(481,109412288176132714901676109),(482,479173070185690040855741408740168807604256),(485,5111783788617615339101505317355635),(486,109412288176132714901774413),(488,9298240006267967496378),(489,37783433386487233576230954),(490,9150670557278187004109),(491,4501501008774590709802),(492,563013732679901244),(494,170161456641858797318966354304921848070176),(495,1017931725769457778),(496,123705394077742),(497,12322920481182758551622),(498,1396207697397170198),(499,11327998194042699331890332366686514938093649592342),(500,123707340308633),(501,76473745677185969928413391),(502,517289350357847237102962529708582887612461),(503,8154010380213810823200),(506,3367736512177475545694607259027542394064560175),(507,14020628999432389476412),(511,100616052646035),(514,36876702119272117585960992),(517,20605508688253789596181387704797945888),(520,36876702119279265082581024),(522,1121520016837714127),(523,614090803558139171936909811758),(524,1071973273439445134),(525,1058473471284396146),(526,129208120172590),(527,2454453843504228103284448656056352),(529,1035941176207597622),(531,571990864562561294082878701600),(532,1121523313090437166),(533,132505379938449),(534,137455464226862),(535,75264524637605817443016904),(536,135255031472281),(538,106390084357094681826557981),(539,72543851202616101191286928),(540,14020088505352818483229),(542,1121528813870317752),(543,1058472913676378155),(545,6937411062853300203674309803769935),(551,74962477623119100926689430),(553,139103322103961),(554,7932937721840172687406),(556,1117015867252736089),(557,7600621570451344990256),(558,16175079577),(561,3925275561907649889693505561267181716647976992),(563,12618036865563303231567),(564,1540279456911474710),(565,1540279456911376406),(566,139103321661585),(567,15101190289),(568,93696215596118192817561625),(569,1040445321497026649),(571,12987016787981637378080),(572,74961665506951664228761632),(575,129204898119726),(579,42041906434601208871597629772814090265),(581,896306371875979284963266093101),(582,1837521980254421017),(583,1126036812215017518),(584,15089954598690576482310),(586,16040943662),(587,136903762043084),(588,16577388658),(589,29319735037954830299922472),(591,12618257560086986145847),(592,10738556974),(593,16510705710),(594,71032878418061497891733618),(597,9187564043226246914162),(599,9335110970919087186035),(601,136905372737696),(602,11142887295272188502030),(604,15772426397),(605,12987070831176561827872),(606,1058470171139063855),(610,623994323983093671377293148192),(613,16980467912),(619,100616455217266),(620,4575211411229903487004),(621,1085494518890561743),(622,9224480056518695075891),(626,86321931575342),(627,16175128690),(629,302092130150815682055742218269),(630,9335133493865563725938),(631,1013428677307007133),(632,33853797224871843798065196),(633,1121520016233332893),(634,16577650802),(635,7140032177226189398194071995605024),(636,12987052816778052313120),(637,1008923428546789520),(639,14020538927443935699059),(640,1585320401323098192),(641,1585320401323098144),(642,1585320401323032608),(643,123323420671536547729367072),(644,10537345166),(645,11437526309087280939033),(646,16712056946),(652,42041885988781101887469875102854275104),(655,16040910894),(656,129208120270962),(658,15436898419),(659,15705333875),(661,103367622153040725921095702),(662,9224480056515473850467),(667,284383377133534286710087804088428493746214937989439535),(668,8671010164367395569778),(669,59487334344208930148845052828664479833),(670,129206576603297),(671,16175194158),(675,13651153631026661179442),(676,9261351021170822717648),(677,4501501007125659009062),(681,727942899128487870845396770822),(687,4501550553319300980824),(688,7302553858654636839461814853238822),(690,1058472919918133362),(691,12618117929805699014681),(692,40878588655837007041304409922649653287),(693,4501550551669362327608),(694,2454453846526764058290300494929976),(695,137454456553518),(696,33618262294160899419634816453058908588431695290382),(697,1085455481395355694),(698,12987052826125109223456),(702,1925267),(703,75264524664630714949877807),(704,1058470171676106938),(707,36876480744811541320515610),(708,76171514199764863985188979),(710,16712130674),(711,8671010159969348501551),(712,15704998011),(713,136905640812658),(715,9335137998014611030184),(716,123154967150625),(718,111230030490288337657126959),(723,12987021300377961750560),(726,12987566240330920157216),(727,1139547061341495411),(728,108206203155103237974450223),(729,139104664068210),(731,139103993192494),(732,227057540620335),(734,833259400894464046),(736,16980385906),(737,9224480056518695600242),(738,139103724757106),(739,1126035163148861554),(740,309521584070576445207083221021),(744,8486470661086714732658),(747,15705161839),(749,75563656553053102407352352),(755,479173070368239156137878681942410706673696),(758,131956831281199),(760,2821372338700115667425326686662039840183771183),(761,114852565058373787259985949),(764,13577312605488510992464),(765,13577312605488510992432),(766,13577312605488510795824),(767,13577312605488242360368),(768,91277847448039477437923375),(769,6125881982250684735394070776823822),(770,16846250098),(771,1837521980254511180),(773,138005152817266),(777,139103723995182),(778,16980598898),(780,41377211297167722745439187374044348445),(782,76171477279255116452905074),(783,139104933027954),(784,1139545959950598258),(786,1017915782581862486),(787,87970997657646),(788,1693419988130136120),(791,487334532676274771068987701065889167630383),(793,1693419988130267224),(794,1126029114626883630),(795,41874860504164050274915481195423154208),(796,14020088513050138345532),(797,9224480046615775559731),(798,14020088513050675347516),(799,14020088513050675216444),(800,111226488611836796655501359),(801,136905171492978),(802,16577781874),(805,131957099716655),(806,67133518580785546534603821227201364008),(811,9187586557923097313433),(813,7545972485668694533214476156960818),(814,76171514222283411542409331),(815,12322933991431280402446),(816,4501501003276630032416),(817,114363101962286),(818,833263249386504239),(819,4501500980734158323734),(820,16040878126),(822,129203757473838),(823,1080987069696835665),(824,1139544861982818418),(825,886401642377635721902182555727),(826,609138438975003871658447798319),(827,36876702105755818997989401),(831,9224444022773874376751),(832,15101173874),(833,9187564043226247241842),(837,1121525515335164018),(839,75566756115028021152399407),(840,27716960366),(842,75566645434563578895089711),(843,4501550553319099531320),(844,931039717331005828323848421448),(845,28992028782),(846,28186722414),(847,27918286958),(848,132506923229298),(849,86321998733358),(850,4501469473131100495894),(851,28455157870),(852,4501500982383090155546),(853,1927609368179515495),(856,16576823382),(858,1126036811208630386),(859,13577366650333239771216),(861,9187564043226247004313),(863,4990042271138184995248929181163567),(864,118761685827698),(867,4990042271138184995248929785143343),(868,1040433780785995891),(869,87971198984238),(870,36876296263860555367178266),(872,137455128600690),(873,9799065646),(875,7932933218241753440302),(879,9298280544710786883699),(880,227056869556283),(881,135255702495346),(882,113809789468718),(883,4612231017211601027128),(884,9335137998015349202990),(885,139103993389271),(886,1139543212648169641),(887,9076626847211648532526),(888,76171514222288359344644211),(889,123705125642286),(890,1044962122311065646),(892,69517736151369600144588842),(893,123709823721629),(894,36876037883342183842832395),(895,74355800919345115539062899),(896,9076847549436611190990),(897,4501501003276361531424),(898,7626493056676983223126425174900808),(899,87970729304198),(900,75264524642109965081051183),(901,1062978719843696686),(902,71939609680748272357286003),(903,623997044324487282064853745711),(904,74357424232830199049273391),(905,84672462807086),(907,76171514222283411877986419),(908,12282208401),(909,74960116115564060060565526),(910,75567051222394756477927538),(911,37783433363960438070706205),(912,8855085730906832756774),(913,517972787932479526),(914,10537345174),(915,213856219643910),(916,481918149437308975),(917,139104731619374),(918,222652312666118),(919,224851335921670),(920,224853617901608),(921,87971266175022),(922,11437373171306787553299),(923,1071953478740434990),(924,3547451),(925,113643639274792352479641625),(926,132502762119214),(927,9076843046387410346030),(928,3186971),(929,4612194984015663063088),(933,3318049),(934,216057524879400),(935,218256548134952),(936,220455571390504),(937,216059672625224),(938,15503081518),(939,130857655787634),(940,8634112177563386011744),(941,3350823),(942,127008090284167),(943,3187043),(944,3383599),(945,15101305032),(946,135797337088071),(947,1917051),(948,84122707042350),(949,127008022642802),(950,1058459724167700526),(951,1130540410768654489),(952,118207835856942),(953,71939720181057732524228654),(954,71939720181063231223414830),(955,1121528813870399654),(956,1139543212648317098),(957,4501501003276629966880),(958,3547447),(959,1139547610761625714),(960,1139547610493157490),(961,137455665471534),(962,704545),(963,28723593326),(964,15973671026),(966,37783101309046414865981457),(967,85220540260411),(968,31736221446968253834412038),(969,3099395317538511470598),(970,222656742391880),(974,224306009833544),(975,9224493557419087405170),(977,75264524642103368145567896),(978,76473598062703732787036274),(979,4501500976335574876198),(980,4501500982933449949210),(981,3481935),(982,3514703),(985,2072733),(986,12618009843414642122777),(989,132506252337294),(990,3514711),(992,94905289007684416478355482),(994,36876406930837839584550929),(995,13909362977973501091862),(996,9076834030390720520326),(1003,6789226065828391239794),(1005,3449191),(1006,9799065678),(1012,3416427),(1013,1139544862318485692),(1014,138550948356211),(1016,4501550550020161994808),(1018,1138802),(1021,84672462856327),(1023,3481969),(1025,100615851237521),(1027,36573880323514957748928556),(1028,36876702105761319039008793),(1032,13208413754460270542886),(1034,1139547610493419634),(1038,74962256325246109492109447),(1040,139104932970679),(1041,75264709105041607205961912),(1043,11437733490063571353655),(1049,5111697105610750414260943855419424),(1052,4501514514075512143951),(1053,100615649910926),(1054,1117019163707097185),(1055,5111677298569826700271366116671520),(1057,36876406926325443863912462),(1058,9298244509318174744777),(1060,114852565098911132379734061),(1061,1071987017670844558),(1062,1139531664151781490),(1065,126457662529583),(1068,12986944724889504055321),(1069,139104194584690),(1070,106389051186294267465375761),(1077,9187564043226247209074),(1078,1925259),(1080,16980467937),(1082,118761685434482),(1083,100949475365906288218857486),(1086,136351656902713),(1090,1126036812416696434),(1096,2048027),(1097,135255434059890),(1098,13872496542762679066649),(1103,8781690628810659381398),(1104,4612194984014454849553),(1107,36876702105761318770966560),(1111,8855364963980542705752),(1118,138554170097787),(1119,36876702105761319039459408),(1120,91277958146518317667762190),(1121,15772385419),(1129,136905372819671),(1134,15436726383),(1136,131956832059503),(1138,1117019165250486383),(1139,1135033563760001135),(1141,611615225895481759578772078736),(1142,128658296397871),(1143,135801967747161),(1153,1035951073422860384),(1154,100615851221127),(1156,1040432681274572938),(1157,614090803521236687583271387168),(1159,8486470661088325591190),(1160,1139543212648112304),(1162,13024207527446479069210),(1163,128655343706227),(1167,12322934001327489499206),(1171,76473782561672416254984396),(1175,9150621011627119288416),(1181,968375636992401550),(1182,36574286124865180886564896),(1183,1013426474122707040),(1186,5682146674336730841120),(1193,3383611),(1195,3481959),(1197,1126030764565946411),(1198,1107986123713880115),(1200,1139543212648267957),(1205,113810192146567),(1206,100616052621465),(1209,135254427492376),(1210,131957100691567),(1212,11142315338119512449038),(1214,118209782169742),(1216,123709555286161),(1222,9076870068535266164775),(1224,14832074848),(1227,8338468814851498491950),(1229,11585037196439035658266),(1233,1085491219751624864),(1240,3514721),(1245,3099395317540793450536),(1248,127008023118031),(1250,139103993176218),(1251,16980222106),(1254,3481903),(1255,13892706350),(1259,16040714286),(1262,132506252378321),(1264,1269894),(1266,16980590817),(1267,2072801),(1268,3383639),(1270,3547439),(1278,113810192179339),(1280,213310893555784),(1284,87971467567251),(1302,16980558062),(1311,8301989706252201984112),(1316,13825335343),(1324,94909975052706117683920943),(1326,127007553347719),(1327,10537320590),(1331,86321461862534),(1333,3449203),(1335,3383667),(1338,76171219038350535755694252),(1339,5111781311226268831380319266767016),(1341,136351858475181),(1348,2048147),(1350,8781686124661678653574),(1354,14429642890),(1359,76171514199766513923891408),(1363,1918659564040838266886),(1368,11437499272096421175334),(1370,16778346630),(1373,1085495067438088337),(1379,12322888955985366491143),(1382,108202919603130169624551471),(1384,132505379938511),(1386,16980353224),(1393,3481963),(1400,135254359990407),(1412,9076545764274735620121),(1415,136904298930380),(1417,136351858401432),(1421,2023644),(1437,137454054252698),(1447,13356005721448725102666),(1448,1121528813870252208),(1450,1121530463808970936),(1459,1139541563380875469),(1460,1071971074416623761),(1462,130855844044945),(1464,10738704526),(1465,13577312604388730871887),(1470,123709823844505),(1475,9187564042676491460815),(1481,8781686124661746294984),(1482,1121520017039089872),(1483,100616052547719),(1484,8671005660219488985293),(1485,131951059410991),(1486,13208413754460270772294),(1494,1121530463808970968),(1504,1121528813870252205),(1509,10268893322),(1512,1121528814205984976),(1513,84122774093958),(1518,1135039063466533090),(1521,128656685785135),(1523,137455128600759),(1526,113811735707783),(1527,10737606671),(1530,626473226929687874697927688392),(1531,1139547610761756872),(1533,1121528814205984944),(1536,114852565094406983399596124),(1543,109412398870107956040917039),(1544,2072796),(1545,129207180583116),(1551,127008022913159),(1552,139104396075234),(1558,9187564043226247192749),(1566,9076870067985174831270),(1567,16510755051),(1570,9335160519312289751241),(1572,12322888959833724805134),(1575,16712032487),(1579,15772426445),(1581,15772385434),(1590,132506923581645),(1592,1121523315976560841),(1593,12987070831177098764368),(1594,609138438975003871660796985550),(1595,136903761952921),(1604,129206576603278),(1608,16980385915),(1626,129206576603281),(1627,113809990828177),(1628,16510705871),(1635,1121523865061097589),(1641,36272091640008665385730100),(1645,118761685704851),(1659,100067437764751),(1664,100616052621459),(1676,10738606219),(1680,100616052613262),(1681,9076811512392046551190),(1682,1842038771873669164),(1684,135254359851097),(1686,1008925627905581208),(1698,1139544862318485724),(1701,139104731668715),(1708,896305464738883709021826162730),(1716,10067533966),(1724,9076834030390720249999),(1725,9076834030390720249990),(1727,187),(1731,609138438938087858917432672399),(1743,1121531563520893017),(1744,1261661),(1747,10537279627),(1751,83571004678233),(1758,12282159242),(1759,1925274),(1765,11585118260682304167978),(1769,1121528814205788361),(1772,137455665529015),(1779,111228775972070390909116463),(1784,118760544583766),(1788,10067493003),(1794,12987016787981905813536),(1798,16175194339),(1799,13355929156955920621615),(1807,100949106403997718168330257),(1810,13577348635934797389872),(1818,11585037196439035723823),(1828,12282232979),(1829,10537345171),(1837,11437526291494759424041),(1842,109411956121223638827786285),(1844,132506252443793),(1849,132506923622583),(1853,1071953479478657070),(1856,1121528813870096557),(1858,132503232192657),(1859,131955220668463),(1860,113259361722383),(1861,8265136755452319170704),(1865,12483256435),(1868,98967926169768),(1870,139103993389239),(1874,1085497259615461425),(1875,139104731668687),(1876,129206508961863),(1890,91277847339953085911261201),(1893,10738581638)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2404526 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x32246df84250295 0x18ca063c22b0036 0x31cc26786db100e 0x1d1c0bb808f117e) (w 0x120c19e833f0e9a 0x1a4440f87c30f0a 0x1ae42ee869b13da 0x2a9c0f18314811f)) (q (w 0x1a9437e80dd058a 0xbb404780c7118e 0x11c439a80bd05e2 0x177434d877d0e72) (w 0x235c35c80b10346 0x19401288b3119a 0x3600687850906 0x232a012ca09028d))) (q (q (w 0x279c006c8d5001a 0x232401a85c280cb 0xb1c323846104ee 0x1fc414682cb1562) (w 0x1a6c3be8691103e 0x68c29985171022 0x2c634e87db0a9e 0x114c2368721118d)) (q (w 0x68c2a780b110fa 0x31e15f88cd11a2 0x3363658bd3024d 0x21d2093c18103dd) (w 0x21a424488c9152a 0x15ac12c847b024e 0x1a6c3be8691103e 0x235c459869d14d6)))) (q (q (q (w 0x52c093887c8297 0xafc03c800d119a 0x127a093c06511a2 0xd7409588c90356) (w 0x21a20a5c17d0192 0x23242b3816388ba 0x181421687890eca 0x6ce24a87870f7a)) (q (w 0xbc4176820f03e1 0x96409983150c7a 0x231c0d982850c92 0x235c0a581590256) (w 0x207c2bb88b3119a 0x1ce43be86911062 0x29ac3c387bd0d36 0x19400681270d3a))) (q (q (w 0x2c412c8604824f 0x1a6c3be8691103e 0x37c20a5c69d14d6 0x157c06a846508f6) (w 0xa143248547059a 0xdb4535869b0efa 0x6ce34e87db1022 0x232435880e91a45)) (q (w 0x52c43e81b30426 0x235c0d1881106da 0x15dc15f88b3119a 0x1a743ed8065001a) (w 0x794464414b824e 0x3260be80c906ba 0x11740f2823d1191 0x96416580c902b2))))) (q (q (q (q (w 0x1a4440f869f057e 0x1a74535869b0efa 0x6ce46b88cd1166 0x68c0d9845d10f9) (w 0x234400682bf119a 0x19603281270296 0xfca093c12b11b9 0x1920a5c421139e)) (q (w 0xf546094127824e 0x14f421089a30a26 0x89c09388530842 0x32032c00d00ca) (w 0x159a006c0651922 0x3419841278a5e 0x31c459400d80ca 0x3446a40658bda))) (q (q (w 0x31e33d8822801b 0xe3a0d9c67b0e55 0xf3c13341bd8b1a 0x179c46342119732) (w 0x233446588d10256 0x1e1c3d686910f86 0x8d60bc80cc8427 0x232405685770425)) (q (w 0x3436182f70cf6 0x84c2db88e08427 0x8d43b481468427 0x5b4365800901be) (w 0x4c412e81f8847b 0x5b415f8079047a 0xfe45b442138426 0x205423d819d0e06)))) (q (q (q (w 0x2b34299836d0a9a 0x1f0c46688cb0346 0x17b434e87db0d22 0x17ac11582250a2e) (w 0x8f600680ad0426 0x31417480c71191 0x381416382cd08f6 0xd2c14281a3013a)) (q (w 0x233446588d1118e 0x1df434887c31166 0x17b43c387ad0d36 0xad446340c5815a) (w 0x3405688b3119a 0x3140de88c904b3 0x3410985ed047a 0x6f61158212818b))) (q (q (w 0x31dc174830910d1 0x8f63c288150f02 0x153446681a30a95 0x8941088517047a) (w 0x17b400680ad037a 0x6f606280130426 0x68c43b8bef0599 0x232c46888c7050a)) (q (w 0x1a6c3be88b3119a 0x2b42f687870f5a 0x5b41098211801a 0x8f60de80c50f0a) (w 0x6f411e82590f09 0x279410985ed018a 0x163417b40c58d86 0x31e24e80c6837b)))))) (q (q (q (q (q (w 0x1df416680d508e9 0xf42109c67b0d36 0x2211ec525018a 0x23243b8867b01e6) (w 0x11ec19783c5024a 0x2344463809d1c0a 0x1a443e188cd1196 0x15dc11e87870f5a)) (q (w 0x1e4062800d015a 0xf44470423d857e 0x8f629280c5047a 0x11ec1e282131191) (w 0x234446381a3013a 0x1a443e18285119a 0x8ac2f687870f5a 0x15dc11e88cb1166))) (q (q (w 0x21a2109c00d015a 0x1aac3de87b503de 0x234446b812b0356 0x3405688cd1196) (w 0x37c36941ef818a 0x4c0b681ee847b 0x8420f7c2130f0a 0x84c3c2816d0456)) (q (w 0x2cec0ac41ef83de 0x7842c383150232 0x22cc14286cf0c6a 0x2b4113869b0e72) (w 0x3406281ef0a4a 0x13bc20a84f2818b 0x43c28a421182fa 0x12c45be818110a2)))) (q (q (q (w 0x31c46481e506c2 0xba406a84bd118e 0x23440d18ab1059a 0xafc4598285119a) (w 0x1a6c3be81ef0a4a 0x3405680c50bda 0x31e2a889ba818b 0x31430281bd0019)) (q (w 0x6c7548acc821f 0x31425e8517119a 0x43c2f6869d0fb6 0x231a0dec00d015a) (w 0x232c06288d10b4e 0x43c2f686910f86 0x43e0de800d015a 0xf7c36085170b61))) (q (q (w 0x233412c88c9093a 0x2b434e87db057e 0xbdc2f681bd001a 0x1814006858d021e) (w 0x96417b410f818a 0x1e1406286050b1a 0x43e0de800d021e 0x181408785ed05ed)) (q (w 0x31600680c50b1a 0x43e29284bd0255 0x340dec58d0dc5 0x94466341ef821e) (w 0x18340d442138c7a 0x160464480a70b2a 0x273c2f086cf0946 0x1634302842c814f))))) (q (q (q (q (w 0xcd433587ea8353 0x244418a826b1d32 0x16d43bc8bf703c2 0x83c109422798da) (w 0xc540f081f10e16 0x18da0f0c5770266 0x2f2c0f8c7250ed2 0x1ef43da88671842)) (q (w 0x22d411783730f0e 0x7bc05688b91176 0x234c46480790a4a 0x83e15f80c5001a) (w 0x1da4197809b10a1 0x21a45e5809b8e4a 0x232446581ab0f6a 0x8ae0bf85728427))) (q (q (w 0x1ce43de82270425 0x1e4292869b0f0e 0x237414282bf11a6 0x31400680ad041e) (w 0x3340a3420f83de 0x6ac3da88690456 0x1e14009816d1196 0x83c46e87870f7a)) (q (w 0x3405682bf00f2 0x3140d481ef018a 0x1b3c33f4079801a 0x33606285250bc2) (w 0x34062832d00f2 0x12740d983ca80f3 0x7bc03c80c50cf6 0xbac0f041a9801a)))) (q (q (q (w 0x56416482e905de 0x6040be886903ca 0x1e42598c57161e 0x23243be86911062) (w 0x89c46b81a9057e 0xa1446e869b0e72 0x3140f785251166 0x190c066800d015a)) (q (w 0x3606285e1001a 0xb6403cc57d0011 0x31600685e90042 0x21a4066c4e50469) (w 0x6ce20e800c8353 0x232c4688405118d 0x1af446481e191aa 0x3160d980c51166))) (q (q (w 0x1b2c06a89e102c9 0x19b40eb41ef8302 0x1b2c0f782cd0332 0x19dc3be88690302) (w 0x1af414288c90d36 0x22cc0e081ef91aa 0x8d2062c1b3018a 0x21a40a1888106ea)) (q (w 0x7041a58677117e 0x5b446a88cb0256 0x22cc14286bd0f0a 0x4c0f741b3818a) (w 0x31645981b3018a 0x12bc236821f16f9 0x3160e080c48367 0x13243f586470685))))))) (q (q (q (q (q (q (w 0x65c4648961069a 0x7be06086e90dd6 0x21b4164823503c9 0x120c314882b0efa) (w 0xc446b88c90c92 0x21f20f7c2bf03de 0x235415f81ef019a 0xcd44ad831483df)) (q (w 0x145c13d420f8d7a 0x83c3f586470c5a 0x1f3c3e1873914de 0x258424184c90a06) (w 0x1ba437581971192 0x17a436180c10b6a 0x83e35e8285001a 0xc446b85c91191))) (q (q (w 0x232c0f78881041e 0x22cc062800d11aa 0x1bc0f2871a83df 0x1e1415f88cb019a) (w 0x51c11581f8841f 0x22cc14286bd041e 0x25820f7c0c503de 0x30436a81971322)) (q (w 0x1cea107c4fd0dd2 0x21f443481e50f8e 0x235c01888c908ba 0x341078213857e) (w 0x235406281ef1166 0x21a4074831a818b 0x67423984931d12 0x174c4658685032a)))) (q (q (q (w 0x16b446a41ef91a2 0x227c265420f9196 0x199c55880d50332 0x1a6c3be82850bd2) (w 0x7bc44082cf11ae 0x23442e986e10f86 0x87e00686bd1196 0x16ec4e2821b0b35)) (q (w 0x87c43e80e90762 0x220416788d70d86 0x1f0c10788c903de 0x232c46885d30dc2) (w 0x3142f482bf11aa 0x83e45986bd001a 0x46462d421b8972 0x235c08481f70992))) (q (q (w 0x174c10d888113ce 0xa1406288d511a2 0x7de10788b30d7a 0x22fc45783f91969) (w 0x70444081470286 0x50e3c288cb0906 0x235c107c6490419 0x120c0a187b30437)) (q (w 0xa143c285771196 0x6140d941438382 0x7a40d0872c830b 0x13fc01f82cd0fa6) (w 0x1104367845f0a36 0x19242a3820d0c5a 0x21a40a1818511ae 0x19dc418877d14d6))))) (q (q (q (q (w 0xa14370869b0d3a 0x22cc46a8e930382 0x3406285290aee 0x35120a1c1f70f0a) (w 0x18b43238c4515aa 0x1a745358c210a2e 0x11ec4b941859d26 0x235c324820d112a)) (q (w 0x14a42bb8685030a 0x1b8440f8285001a 0x165a0d9ce931166 0x132410d80c10dda) (w 0x11e424182bb07f2 0x1b843e181b31192 0x50c06285290aee 0x3474988d51166))) (q (q (w 0x17a410b41b39196 0xebc44041c1801a 0x11cc0e088d702ea 0x31446581b31492) (w 0x3446a88b30286 0x230c3ae800882eb 0x83423d84ff0afa 0x1a140c288d70c92)) (q (w 0x3a4c00685290aee 0x22cc3708831050a 0x58e33b8162830b 0x50c06281851192) (w 0x22cc1428e9311aa 0x315c60984da830b 0x5d40c2c1851492 0x5d60a180c5001a)))) (q (q (q (w 0x6ce06e81a10599 0x1cb446a8e5b0c99 0xc5409981e30366 0x110432387eb066a) (w 0x1ce453586310c5a 0x15dc34d869d0efa 0x1af414287850a52 0x1bc46541c18a2e)) (q (w 0x1bc10b88da83c7 0x17a461081c10bbe 0x50c0ba88b3018a 0x120c107406f801a) (w 0x15dc35e88cb11ae 0x1bc0f188d50f0a 0x5d429480c51166 0x340a18185001a))) (q (q (w 0xe440cb406f818a 0xc84169838d035a 0xecc32285211a96 0x31603782bf001a) (w 0x170c61e827705bd 0x2d9c323877d06d6 0x11dc49e87cf06e2 0x17a42c788c70696)) (q (w 0x308446886050c8a 0x232446584830a42 0x3403780c50a72 0x163c0624143857e) (w 0x6ea0bac00d00de 0x354072846b06da 0x5fc744822281cb 0x30f40cc80e502d2)))))) (q (q (q (q (q (w 0x6c4f689e906d6 0x1f3c3e1837116ce 0x21f40ba88c708ee 0x234446584830286) (w 0x23242908c210bd2 0x3432280c50a72 0x3a1a072c06f057e 0x23520a1c521097a)) (q (w 0x1484610814301ca 0x396006806f018a 0x14e4072858f0615 0x1bc15f800d018a) (w 0xafc006806f0c3a 0x191c26e82c681cb 0x50e34d86970efa 0x77c20d81d50ce9))) (q (q (w 0x5d629086450bd2 0x44453d81d3032d 0x37c0fa4111822e 0x3940b686450222) (w 0x3142908c2102ea 0x44615f800d00de 0x165406f87a50535 0x2541c48193022e)) (q (w 0x181432285e90222 0x30840ba80e502da 0x3403780c50a42 0x3fc34a40df857e) (w 0x17a406f813103f2 0x4c05b80c50a42 0x181415f800d01ca 0x3430e887100de)))) (q (q (q (w 0x1aba037c06f057e 0x2de33c8c770772 0x360068c4f00dd 0x1b92037c8910b0d) (w 0x127446440c5825e 0x314011800881bf 0x1b40cc82cd01aa 0x25d434d877d0042)) (q (w 0x275c142800d122e 0x13241544023939e 0x232c1a582050ef6 0x1b144ba869d14d6) (w 0x8c0068917050a 0x4940b740239166 0x3541f240e58232 0x84372806d01ff))) (q (q (w 0x44600689d7139e 0x23444638da11c09 0x25d434887c31196 0x1a6c3be80e50222) (w 0xa14006891712ea 0x7e2011c0231166 0x1b4c2cc8b710442 0x5b436284a11512)) (q (w 0x59411e8130822f 0x4be072873302ce 0x5be0b688b3022e 0x8e00689750046) (w 0x394088417593ce 0x245c4ba869b0efa 0x5d44598285001a 0xe1413180c68223))))) (q (q (q (q (w 0x193c20488a10776 0x21442458b4f0ca2 0x231c4678205040e 0x1fa446688d711a2) (w 0x3941f089750d3e 0xafc45981750222 0x8c006891712ea 0x31e24e82d68047)) (q (w 0x11040e481a7154d 0x18c432887230a62 0x81c0d5848b0252 0x235c46388cf040a) (w 0x1fa43ed82bf119a 0x1a7453582850d3e 0x18042fb8e0e8223 0x234446782050472))) (q (q (w 0x27b445982bf119a 0x1fa434e87db0d36 0x3448b89750d3e 0x1c4c00440238046) (w 0x21a407989e101d2 0x11ec2498685103a 0x231c0f084771192 0x234428f88cb0256)) (q (w 0x279c46a86910f86 0x233c2e680230a4e 0x3a6006891711a2 0x247c2bd86c500dd) (w 0x1fe41d2839d16e6 0x17343c387ad0d22 0x1b143c1406f91a2 0x45a074c02301d2)))) (q (q (q (w 0x4c2074c0e913ce 0x1cc0b686d3004a 0x33442c8868804b 0x17cc09588810696) (w 0xc446788cb1192 0x3a401188d711a2 0x245c34888310f86 0x562079c8b3001a)) (q (w 0x23540a886770352 0x45e074800d122e 0xa2463a87170a1d 0x214420483850a9a) (w 0x39409583e1118e 0x233c46481170cf2 0x149c46b88d10062 0x3a4011851f001a))) (q (q (w 0x3ce07988b3050a 0x54646885cd119d 0x22ca079c00d01e6 0x361a097c16d025e) (w 0x4ac0b3816501fe 0xa1408b867901ca 0x8c28f85271166 0x1df43c2801302da)) (q (w 0x3cc00689170d36 0x396006815101d2 0x1d426c84450831 0x229c0ce83c90282) (w 0x1f0c2f78473084e 0x232c46a84110d22 0x7bc44040e991a2 0x231c0f082551192)))))))) (q (q (q (q (q (q (q (w 0x8c46a8e5b01d2 0x1a6c3be86910f86 0x1ca448b82450c96 0x22cc142800d119e) (w 0x271c5fa40e981ca 0x149c63886c515aa 0x16946ac40f38232 0x1bc225814109b2)) (q (w 0x3cc46384771c0a 0x1f0c01188cb01d2 0x192c34f87e90d22 0x9140f588d10daa) (w 0x344678729122e 0x8e07288b3050a 0x8c36284df007d 0x39432588cf03d6))) (q (q (w 0x8e459800d122e 0x2344428841300b1 0x11dc12f849a807f 0x32dc463845b0976) (w 0x232c01f81951192 0x296434887f90f86 0x46413f869b0e72 0x235c1428729067a)) (q (w 0x91432588d10046 0x3448b88b3119e 0x3684600406f81ca 0x167446340e98232) (w 0x2354079c21102a6 0x914037817d01d2 0x234446788d714b2 0x1ce434888310ff2)))) (q (q (q (w 0x245c072864b0d36 0x8c4598285001a 0x220408c80768047 0xa14122813d00df) (w 0x245c07288b3119e 0x5da07fc023001a 0xdbc0c787b50e96 0x1d0c1dd8c73039a)) (q (w 0x1e14463834b1bce 0xfc04488d10b46 0x1fe43e1803f196e 0x2263c387bd0d22) (w 0x235404480f31195 0x46419e858501d2 0x4f413f85a314b2 0xa140f582450e52))) (q (q (w 0x22cc46888cf11ae 0x1ce434888310ff2 0x192c34f87e90d36 0x5b4006891701ca) (w 0x894011c0ff0046 0x2242b785228113 0x1324092807a81cb 0x3541a3877280f7)) (q (w 0x2354205862481d3 0xafc36a88cd1196 0x344ba85230046 0x35429540f391a2) (w 0x940af8169118e 0x3446688cb11aa 0x1ef407fc78502da 0x3cc00689750f0e))))) (q (q (q (q (w 0xb142248468822f 0xcc40d814f0cb2 0x96c1bc8aa71a4a 0x204439a82f105da) (w 0x864300835f0906 0x232c46a81a30162 0x207c30a86d5119a 0x1a6c3be89ed0d22)) (q (w 0x1a743ed87870f7a 0x1e144ba802303d6 0x3cc46788b3022e 0x342c888d1001a) (w 0x8c30a856f01e7 0x1dac0108a94822f 0x3cc01182bf08c6 0x45c32587871362))) (q (q (w 0x2db20afc8cb001a 0x7840ce83f90bde 0x57c464848306a2 0x26c407988cb11aa) (w 0x3408b864b0f0e 0x1dcc0db8eca822f 0x3cc28f802502ce 0x57e006811702da)) (q (w 0x4c4725896b0011 0x5960b689fd0582 0x1d7c3a7851d1cc9 0x3b120bac7450e92) (w 0xeec26c418584c2 0x1820c9c1eb0b0a 0xf9c500897901b6 0x11340c985a50bee)))) (q (q (q (w 0x1fc434b85590ab6 0x1a7c3f4869b13da 0x5d40bb40618b9a 0x1840e382f305da) (w 0x5944638839030a 0x1fa434d89ed0276 0x233c0f585cd0d3e 0x232c24186d50a52)) (q (w 0x17dc31940618f0a 0x145c32387a71c1e 0xa7c15285c70586 0x1a7c3f48691103e) (w 0x4f413b81eb0b9a 0x232c24180611102 0x1e1400986450c2a 0x22cc0af88d5119e))) (q (q (w 0x3408b802301e6 0x186006859111a2 0x22429180230c25 0x171206dc00d00c2) (w 0x9dc19440f38046 0x16843bf83351c6a 0x145c34f87e91c1e 0x1a6c39c88cf0112)) (q (w 0x3406d864b015a 0x18601180611166 0x59a044c29307d9 0x34012816901d2) (w 0xd9444040db82da 0x8c34888310be6 0x233c46888bd1166 0x18446b800d02a2)))))) (q (q (q (q (q (w 0x6042e840619196 0xe7c2bc83e281d3 0x10242fc80e90356 0x114c23688c710a2) (w 0x18542b788cd0a9e 0x1892074c8d511a2 0x21a443e856b0912 0x148c46680e9022f)) (q (w 0x234415f88d50ade 0x1840118615119e 0x1e1c3d686910ff2 0x16440a8869d0fb6) (w 0x185400680e5001a 0x128455a40e58046 0x3a60c086cb0526 0x233408b80610046))) (q (q (w 0x235446880230a46 0x45e0068591057e 0x12240afc5690acd 0x3a4434887d0a16) (w 0x147c01888c902cb 0x1df43de81170c8a 0xafc46a869b0f0e 0x5442c880610046)) (q (w 0x221208bc0e5001a 0xe9c0ac83d90c8e 0x234429188d70526 0x45c01180e5119e) (w 0xd62072c00d00c2 0x8c2c680e50a3e 0x170403040e5822e 0x24fc42841178046)))) (q (q (q (w 0x19407988c7030a 0x22cc46888cf11aa 0x185436a80e509fa 0x343b3802309da) (w 0x1d9c34d89ed00c2 0x19600680e50c96 0x214402c8e250115 0x22e2d181eb1736)) (q (w 0x17405887650a6d 0x23240c481e510fa 0x11bc463829307be 0x235c60785170116) (w 0x1a9c030802311aa 0x1a6c4f688310ff2 0x233c468869f0fd2 0x19432588bd0d22))) (q (q (w 0x39445982bf001a 0x16c08e879280cb 0x25e42fd83a3081e 0x1b3431c828309a6) (w 0x22045cd805910a2 0x844237815914b2 0x1a4441887f900c2 0x22cc34d873913da)) (q (w 0x233c08b88d70b46 0x192c03280ad11a2 0xf6202cc00d01ca 0x56452c82930c76) (w 0x231c2ce818302a6 0x235c607851700b2 0x18445988d1119e 0x1a443fc80230b1a))))) (q (q (q (q (w 0x1a7c3f4869b0e72 0x3943258065015a 0xf02011c117001a 0x56444086cd027e) (w 0x21f4413405991ae 0xafc129822b0eea 0x8c29f88b3001a 0x79c19d831480b7)) (q (w 0x273c3b986e480c3 0x2334102853a80cb 0x11ec3628145037e 0x101c13287031192) (w 0x66406a8065118e 0x8c29f8ab10592 0x22cc37087c3050a 0x1a743ed869b0efa))) (q (q (w 0x81a045c00d0b22 0x232434986c5028a 0x231c20382650e06 0x235415f808b0256) (w 0x214445986e10f86 0x164434d877d00b6 0x16e01180c1001a 0x3402d812b0bad)) (q (w 0x1dcc00f8eca80b7 0x5b4012816902ce 0x8c29f800d00b6 0x101c0b8401f9196) (w 0xb2a02dc22b10a2 0x21a40f287f1024e 0x3fc23c805b10fa 0x1a6c3c3877d0f7a)))) (q (q (q (w 0x2324466812d0906 0x7c42d86150ade 0x342c882bf1196 0x279c011853f11aa) (w 0xeb42548a3e803f 0x1b542fa818105f2 0x1de03b88808117 0x18bc46684270282)) (q (w 0x1a6c4f688d50bca 0x4642ec869d0fb6 0xa143948591048a 0x233c00f88b30046) (w 0x95403740b1801a 0x1df472d80b1118e 0x91446a85d90d36 0x7c45982850b22))) (q (q (w 0x1da037c00d119e 0x91408c806f027a 0x7c45982850b22 0x17c2037c00d119e) (w 0x17644598077857e 0x7c0068591119e 0x2c6465806f0046 0x95c42880550051)) (q (w 0x7ac300809106be 0x1b44466402987f2 0x132442681970052 0x2c446483510576) (w 0x235445980c102f2 0x1a6c4f687871362 0x8c467801f0bb2 0x1bc30a800d0b22))))))) (q (q (q (q (q (q (w 0x278426140299196 0x5fc055802701cb 0xd7c12b885100aa 0xfe40f586010122) (w 0x24652e80e4804f 0x157434c818d0cb1 0x1d4c38288170fc6 0x24446384f906c6)) (q (w 0x13242668027119a 0xd4415d83f90792 0x220405888c90906 0x22cc36a85f50052) (w 0x207c3c389b111aa 0x176434d89ed0d22 0x164401188cf003e 0x232c0378615001a))) (q (q (w 0x109400b8b68804f 0xa7a00bc5e51576 0x5c46386a5058a 0x18041af825700aa) (w 0x7ac2ec88d5119a 0x712014c277119e 0x10ac18e81970b66 0x9dc01486450c42)) (q (w 0x1ecc0a38881027a 0x5b400987850906 0x22cc46a80c1004e 0x7c2ec869b13da) (w 0x342c88023119e 0x9e465806f0c2a 0x11c40a180351191 0x1df429188cd0346)))) (q (q (q (w 0xa646785d90d36 0xafc3c281e504dd 0x3c39740358926 0x8c43ce82830066) (w 0x113439486cd12f2 0xcd412b83c90746 0x121c1c388a70cc2 0xa432285e3006a)) (q (w 0x21a424988950fe2 0x1bc30a802710fa 0x7ac46a82bf1196 0x27b4348881f1166) (w 0x233c00f85d90d36 0x3e00685910046 0x2ac406484eb1101 0x1a6c3be82bf0592))) (q (q (w 0x17c446440278bb2 0x1df446a88cd08e2 0x9c43485d90d36 0x3c15f808b10fa) (w 0x344678591003e 0x1da014c0231166 0xd62ec8023001a 0x23240f2848904dd)) (q (w 0x18540148645006a 0x22c43e8869004e 0x235400f85d9001e 0xafc45988cf0b22) (w 0x51a007c023001a 0x1d400b401f8456 0x383c13b852c802f 0x19c419a85a10e52))))) (q (q (q (q (w 0x1e8a014c6150dee 0x55c0e980b7092e 0x15fc38483270b7e 0xd62b185e3049e) (w 0x2324036867b1af1 0x3540f28065013e 0xafc55882c90332 0x334011853f001a)) (q (w 0xe405a811e80df 0x1d043a881e70b0e 0xbbc32d8813102e 0x334434806f05d6) (w 0x1df434686d50276 0x81431888cf0d36 0x1a745358285001a 0x196a01cc00f015a))) (q (q (w 0x4a415087271026 0x19413588c7032e 0x69c06a80b30eea 0x1b5455882c90332) (w 0x1a6c3be868d0182 0x233c29f869f0fd2 0x29ac1428631001a 0x3c05680230d3a)) (q (w 0x205c030875080df 0x1bc15381cf0cb6 0x233410280391102 0x1b5400688cf037e) (w 0x1f6c34d87390d1a 0x2b434e8a6b050a 0x148c11288b3001e 0x2d5201cc00f001a)))) (q (q (q (w 0x6643358ab105d2 0x149c199824f032e 0x184c2b1853f0182 0x1a6c3be800d0072) (w 0x3c05680231166 0x7ac0d180968073 0x1f6c46788cd040a 0x18634e869f0fd2)) (q (w 0x2b445986d5001a 0xa201cc039001e 0x1fa446788cb07de 0x35403240298d3e) (w 0x3455882c90332 0x2eb41d4835680cb 0x1cfc0cb866b0566 0xafc29380350a86))) (q (q (w 0x158c33c80c1001a 0x233201ac023001e 0x3446780390baa 0x3c0068523044a) (w 0x3c2f18034801f 0x3c2f182ad0046 0x14c0df400f8046 0x22cc142803591aa)) (q (w 0x2a9a01cc00d001e 0x69c0cf80b30252 0x19455882c9118e 0x235c24580230a7e) (w 0x3400788bd119e 0x4cc05a872c80a7 0x3c45e82bf00d6 0x1232032c285001a)))))) (q (q (q (q (q (w 0x1b6c33085050786 0x1f8c2b081a700ca 0xbec0c7874d0e62 0x122c3188053039e) (w 0x233410288d70ca2 0x17d446788cb037e 0x1ce43be86910f86 0x1a7c3f487db0d36)) (q (w 0x1a7453582850d1a 0x3c45e80391166 0x383a01cc00d0046 0x81403087290db2) (w 0x1a7c3f488cf037e 0x1864598053850a 0x3400788bd0072 0x3c097800d025a))) (q (q (w 0x3c45e88b300a6 0xe6006812d001a 0x191c06381111191 0xd409582bf040e) (w 0x22f401c88b3050a 0xa02029c00d001e 0x22f4030406582fa 0x14e029800d001e)) (q (w 0x172c476814b0499 0x8c006803900a6 0x179456883f28073 0xf7c08188c680a7) (w 0xe429182bf0256 0x3c46b800d117a 0x1ae28688d480c3 0x14fc01c88cb00c2)))) (q (q (q (w 0x122435240618046 0xf7c46388c901b2 0x3c45e82bf0256 0x233401c800d0a46) (w 0x1ac01c80e910d2 0x1ae011853f0072 0x1424440406180c2 0x2324238843510d2)) (q (w 0xe429182bf07be 0x235c3be86910f86 0x7ac1af80550d36 0x22f446688b3119e) (w 0x232c030800d001e 0xa4c35a406f91aa 0x2a4031879080ef 0x1dc02988c70dfa))) (q (q (w 0xf7c1f688c90e6a 0x20c429182bf0526 0x1a743ed877d0d22 0x27b4300869f0fd2) (w 0x1a6c39c8dcb0346 0x7ac1af805511ae 0x22f446688b3119e 0x8c030800d001e)) (q (w 0x14e03780390b1a 0x1d8c05583b50a29 0x3a242198e690306 0x14c037c7bb00aa) (w 0x18041af825700aa 0x8c46788cd03d6 0x3c45e869b13da 0x14e03088b3001a))))) (q (q (q (q (w 0x14ac23583790001 0x1b343948033058a 0x1cd4178808f011a 0x11c42418dcb06be) (w 0x7ac30081a3017a 0x1df44f680ff11aa 0x1e1c3de869b0e72 0x344678785117a)) (q (w 0x235c46688b300a6 0xd62000c8cb001e 0x42c680230a7e 0x22455340618072) (w 0x1bf40548063039a 0x2344288017118e 0x372c1af82570e6a 0x1840f586010346))) (q (q (w 0x233446b80010b1a 0x20c401c80231166 0x1ce43be89ed0d22 0x1fa434e87db0d36) (w 0x5b400788bd0d3e 0x3446787850026 0x5e035800180a6 0xd7c12b805500dd)) (q (w 0x233c46681eb0c02 0x1a6c4f680231166 0x4006800f117a 0x6006812d002e) (w 0x49420386a310a1 0xaec095832f118e 0x1a443e188cb08f2 0x84c46a401791aa)))) (q (q (q (w 0x14e32281648073 0xc446480170072 0x42f188b311aa 0x1e1c3de869b0efa) (w 0x3400788bd0046 0xe8c34c4031857e 0x231c23988a70c66 0x212439887e70a0e)) (q (w 0x17d414286491cb6 0x1f0c00085290046 0x1df43488831103e 0x1a6c39c81eb1b96) (w 0x235c459800d117a 0xfe40484039801e 0x109c45384c90526 0x3400788bd08e6))) (q (q (w 0x66c1de40618002 0x23243988d250ed6 0x20c414983dd07da 0x372c34f87e90efa) (w 0x191434d873903d6 0x231c34887c30a0e 0x22f4000803900c2 0x3c46b88b3001a)) (q (w 0x21f41ae8a588073 0x22f415f8027050a 0x22cc011800d001e 0x232c013c8450602) (w 0x1ce400088d50072 0x22f401188cf0d36 0xc6018800d001e 0x36c43e80cd003d))))))))) (q (q (q (q (q (q (q (w 0x8c00085e3057e 0x14c1428162803f 0xafc45988d5003e 0x1a6c3be80010bc6) (w 0x22f401187870f7a 0xc43c2800d001e 0x1b7404988be803f 0x1d2c2c284b502ee)) (q (w 0x2a9c0c7803b0066 0x1ca472d81b31092 0x151c1678083016a 0x20c412282850c92) (w 0x29ac3be89ed0d22 0x372c34f87e90d3a 0x1ce400f88cf03d6 0x22cc00688bd0d36))) (q (q (w 0x232c241800f11ae 0xce018878511aa 0x66c3f881cd0f4d 0xce43a7403985e2) (w 0xee3a287490ebe 0x1e5406e839b08d5 0x16a418f8653031e 0x47445f863f0b56)) (q (w 0xcfc26887c10872 0x1e1c3de86911062 0xe434d87391b96 0x142a029c1eb0906) (w 0x1a6c3be82f302be 0x22fa030c7870f7a 0x1840bb819100f6 0xe401d80531102)))) (q (q (q (w 0x232c24180330c8a 0x27b400085e30a52 0xc43c2869f0fd2 0x233c0f58dcb11aa) (w 0x8c34d8739003e 0x235c459800d117a 0x44678027001e 0x22f4011869b0e72)) (q (w 0x7e00f800d001e 0x101c5e8884b118d 0x33dc381885107f2 0x9d423d845104a6) (w 0x2ac4174843d16aa 0xafc29387770332 0x1a6c3be86790bc6 0x7c33c85e306b2))) (q (q (w 0x22f401188b30002 0x9e465800d001e 0x7ec136403182de 0x51c06681308067) (w 0x9c00980310066 0x40078023057e 0x79406f4013803e 0xb3417486bb087a)) (q (w 0xa143bb81991562 0xb2a013c2bf0a4e 0x11ac174836d131a 0x23242c981e516aa) (w 0x2e540cb847b0962 0x27741358349153e 0x9c255868314ea 0x19e42f182bf0026))))) (q (q (q (q (w 0x1df4000801f0ac6 0x22cc3c387bd0d36 0x3400788bd0046 0x140430387848027) (w 0x1cc418f86dd0ef6 0x8c401b819b0342 0x21ac12b88cb12f2 0x16a45e88bfb07f2)) (q (w 0x122c70783d70b42 0x7ac28b85271b96 0x1ce43f480130e1e 0x1a6c34f87c313da) (w 0x22cc46788d70d22 0x3c45e8023057e 0x600f8001001a 0x233c2eb85d90255))) (q (q (w 0x9f2000c001001a 0x2146448a8d0146 0x273c3b6816913ae 0x275c5b3872b0d12) (w 0x2f7400088a30a4a 0x228a006c52513ae 0xdb41bd400f8002 0x23cc3ac892f0a62)) (q (w 0x3c15e804d11ee 0x25d448b869d0fb6 0x12641ac400d801a 0x364eb800d001e) (w 0x273c007876d05b9 0x228a00fc00d0027 0x400f8527082e 0x360068755001a)))) (q (q (q (w 0x846de80c50011 0x340078071003f 0x34083801e801b 0xaf400f400d801e) (w 0x36006800f003f 0x32011c49719b5 0x3c00f8525014e 0x9c089801e804f)) (q (w 0x4e009801f801e 0x275c069860f0cc5 0x9c4e7806c804f 0x275c00985270dea) (w 0x3c00f81b5001a 0x1afa006c01f072e 0x3ec4be87110186 0x8403c40138d12))) (q (q (w 0x3c414b8710803f 0x3c0878112804f 0xfc41fc86408063 0x8141cf836d08de) (w 0xc446888cd11aa 0x1a743ed86910ff2 0x342f6800f0032 0xce007804d1196)) (q (w 0x1d45cd81350465 0x27b4018803300aa 0x6400685ed0d36 0x6640ae4033801e) (w 0x235400a81ff0d12 0xc446888cf119a 0x17b400c869d0fb6 0x3c0028003001a)))))) (q (q (q (q (q (w 0x9dc0a740338066 0xde0b587110232 0x3c401cc0210011 0xcc24c803b806e) (w 0x3401888cf1166 0x1a2029c00f0032 0x52030c05500ea 0x14c0018005015e)) (q (w 0x233c34d89ed00c2 0x148c00685ed1166 0xcc00780190062 0x17940878756802b) (w 0x135a018c00f002a 0x25e40cc81d90406 0x15403a87dd1182 0xc446781350f76))) (q (q (w 0x232c34d842113da 0x22cc466883d0bba 0x542f2800d07b6 0x3a00ac00f0032) (w 0x540028003052a 0x7a00ac565000b 0x5400780050d92 0x15403a8602802b)) (q (w 0x6644f0883b13da 0x192c04a800901c2 0x1c343648687001a 0x8400285ef0a4e) (w 0xe8c2788978803f 0x2124319805513da 0x384381881f1062 0x16e4324827f1076)))) (q (q (q (w 0x235c4f080090bb2 0x14a400688b3119e 0x11cc01086c90032 0x5400f8a2d0bea) (w 0x142f7800f0d0e 0x1a1c44988cb11aa 0x224a018c005001e 0x257437340338d0e)) (q (w 0x3c00a801e80a7 0x3c42448052803f 0x2443488d714b2 0x17bc010845d145a) (w 0x176400286c90d0e 0x2324071800d119e 0x1ce41fa89c106fe 0x233c2ec869b13da))) (q (q (w 0x10842938019001a 0x7c45980050bde 0xcc018800f002a 0x1646a8005001e) (w 0x1d438c8d2103f1 0x2200ac16d02e6 0x2fb401080199c92 0x400288a302da)) (q (w 0x7e14b8328800b 0xc603880210012 0x2e1c21780990de1 0xce210867d07b6) (w 0x4542d08dd31725 0x18401d40538bca 0x27b433e8071119e 0x2b400685ed0d36))))) (q (q (q (q (w 0x22cc087800f000a 0xfc38c88808077 0x234446788d70be6 0xe201fc00d1166) (w 0xe6007800500e2 0x16340078071004e 0x9e002800d0076 0xee0138c4f0009)) (q (w 0x9c2f788210009 0x20c401f4027801e 0x5644cd403f8ff2 0x18441d81190242) (w 0x4d401f876112a6 0x9c00688b3119e 0x232c01d800f0072 0x3c33e8c3f004f))) (q (q (w 0x3a9c0134039800a 0xee002800f0cfa 0x8c25f84e90315 0x278400480751a02) (w 0x1c400680ef0026 0x2512010c021000a 0x23344f0805307f2 0x1c405688cf026a)) (q (w 0x14010800d11da 0x86013800f0072 0x31c44f08589097d 0x3c03885270042) (w 0xec01c8005004e 0x19f401385e506b2 0x864658005001e 0x15c18883990725)))) (q (q (q (w 0xe5446480d5034a 0xdc3d3897906da 0x2e6c42883f10026 0x27b423783eb00c2) (w 0x45407583c711ae 0x1c433e86f907a6 0x228c4678135119a 0x2b400088b311a2)) (q (w 0x43c00685ed000a 0x140de80138042 0x113408d828a8047 0xf641e086cd0e52) (w 0xde07d828e804f 0x8444408159004d 0x22cc46888cf11ae 0x2b4346800d0002))) (q (q (w 0x140108031000a 0x17b40098023001e 0xcc0074013801a 0x14340108013000a) (w 0x4e00280130bca 0x4c00785ef1041 0x188c6074023800a 0x56446b8a5907b2)) (q (w 0x1fa462788cf0046 0x84434d869f0e72 0x3445988d1017e 0x84009800f015a) (w 0x19e42f78359000a 0x39a2011c0050026 0xb6c6ec82730a92 0x3400085271146))))))) (q (q (q (q (q (q (w 0x85461685630bde 0x4c010842116a2 0x1dda013c023000a 0x2d540e886d10c16) (w 0xd9c734866504e6 0x30b45a88027047e 0xac01184210ac6 0x3401080130bde)) (q (w 0xc1432b4013800a 0x8e33e8cb88043 0x233c108818700b1 0x8c325816d11a2) (w 0x445180151166 0x3400280ad0026 0x5b445180150966 0x1600080050026))) (q (q (w 0x445188ef0945 0x1422a87c8801b 0x445180450027 0x1d6c0088552802b) (w 0x181c43b81370a62 0xf3400a88c90356 0x23bc00688cf040a 0x1dec3d687db0fd2)) (q (w 0x1e1c34e869f013a 0x2fc1a58045119a 0x234446388a31d26 0x42a006c0050002) (w 0x6d407d821d13c2 0x1422a80fb0dfe 0x3600688ca8023 0x124c0b4817f10d1)))) (q (q (q (w 0x235404e80551d12 0x3a1c4638e930636 0x3ec3448005001a 0xba44874015801e) (w 0x231c694809c8047 0x2b400780fb0d12 0x214200ac005002a 0x9e262878d0e32)) (q (w 0xb940168725065d 0x21a418280e705c6 0x1dec23d88ef090a 0x3a4c1a5809d03c2) (w 0x140068e87118e 0x234400a88c9001e 0x1b5c485400d9196 0x2354026831705d2))) (q (q (w 0x228c0028045001a 0x49419740158002 0x231c00685190ef6 0xd2c00088a3017e) (w 0x25f2015c0ad000a 0x11407a86d3024a 0xb600088a3000a 0xe3c4f080fd0989)) (q (w 0x3d4369897d0932 0x228c0028045001a 0xd2c00a802d0002 0x26a00ac00d000a) (w 0x21a4056851901ce 0xbc241848511aa 0x233400a88c90356 0x228c05f834b008a))))) (q (q (q (q (w 0x1400088b3118e 0x8242de4015801a 0x292016cb13061e 0x35ec6bc871d01fa) (w 0xc627a8293121e 0x231c06580230ad9 0xd2c46a88cd000a 0x3c02680fb000a)) (q (w 0x245423b4023801a 0x11ec08c878f05ce 0x76c46b8d7b15e2 0x13d407d838f10ea) (w 0x1446388b3015a 0x8e011800d001e 0xd2c466841f11a9 0x3400288b3118e))) (q (q (w 0x21a2019c0231192 0xac242832f021a 0x6ac01785190ef6 0x22cc463834b119a) (w 0x1400a8e87001a 0x2b400780231192 0x307c4f040238066 0x8c00088a303b6)) (q (w 0xd5415c402b801a 0x14842f4801b0496 0x3a1c23c86b30b22 0x23240068023002a) (w 0x228c002834b0056 0x278405d401b8002 0x46416a402f8012 0xbc0dc87fb05ce)))) (q (q (q (w 0x27b439c818510a2 0x72c23d84770f9e 0x1a2c4678645003e 0x7c01388d6803f) (w 0x3434588cf026a 0x231c4598023002a 0x141a580011146 0xca200fc01b015a)) (q (w 0x34b4493804f05a2 0x1c64262861f0396 0x1f3c4f6818510a2 0x233c073886910b2) (w 0x6c3458293003e 0x22cc46388a30696 0x5400680050002 0x3601588c90046))) (q (q (w 0x5607b807f01f1 0x234200dc0671bf1 0x42006c8cb001a 0x1410e80118d12) (w 0x233c24a822c803f 0x255c2ff86730a6a 0x153c20488430ff2 0x21440d586e10d4e)) (q (w 0x231c74988cd11aa 0x238446480051166 0x8e007801f000a 0x1bcc1f080f713c1) (w 0x3c0068023004f 0x7c451402b91a2 0x354188402f8002 0x1541dd816b0726)))))) (q (q (q (q (q (w 0x10244218ac707c6 0x15444f083e110a2 0x664094853102ba 0x6ac4678137040a) (w 0x1eac4648005118e 0xce3538ae312ae 0x144c1f483690171 0x138409284370df6)) (q (w 0x128c019403982fa 0x34459800f0cfa 0x238401580ad005e 0x282015c8cd000a) (w 0xac468402f81ee 0x1c04168834e8057 0x127401886810476 0xa4c1c086690932))) (q (q (w 0xce26f82428063 0x12943fa82ab0059 0x3ec218890f1af2 0x1400084f51146) (w 0x15e45ce402d8526 0x1eac4ab85f907c6 0x233c2c886a70ffe 0x9c428840908fe)) (q (w 0x233446a81ab0a9e 0xb400288e1118e 0xac006802d801e 0x367c221403b91a2) (w 0x1024323844d0d6e 0x235c42883d90782 0x231c4668027119e 0x23242c684a3015a)))) (q (q (q (w 0xcc0ac80050062 0xe9c14983810cd2 0x1ef435387ab0ffe 0x3c46880ad0f0e) (w 0x14470800d0076 0x3dc31340278056 0x88c297865e8057 0x34645cb80088063)) (q (w 0x40201dc1831c92 0x1f1435e86b91322 0x23542a7803b10a2 0x22cc46888c7119a) (w 0x3401fc4fd000a 0x1f12027c00f004e 0xec4288e890062 0x238446888c7119a))) (q (q (w 0x1a9c4e687ab000a 0x2384006804f015a 0x9e0078027000a 0x15c2018c00f008a) (w 0xec5cd88511d12 0x9c0078687001a 0x1ffc3c387ad118e 0xc474386a7139a)) (q (w 0x10fc467404f800a 0x10240c282330bfa 0xec5cd88511d12 0x1a9c3ff89cd009e) (w 0xc4743800f001a 0x1446388b3004e 0x1af41958590801b 0x234401388b3001a))))) (q (q (q (q (w 0x26043b18510801b 0x1d8c0aa40278306 0x9e01384a7095a 0x15401282290741) (w 0xffc0868d210246 0x4c446a88cd0cde 0x5b400288c7028e 0x400688a30f0a)) (q (w 0x2e5c02688ca804b 0x4451816d004a 0x228c01d8025801a 0xfc45140318002) (w 0xec451403f8002 0x8c016404d8002 0x9401f8031004a 0x964018a668047))) (q (q (w 0x25b469080430031 0x5b45cb802503f2 0xec000800d1146 0x4c2016c0011146) (w 0x3445181470646 0x1aa2018c02d0002 0x9dc45981350b22 0x6e400e82e703fa)) (q (w 0x46402180870d92 0x5b407383e91a42 0x1140028e870d0e 0x445180230062) (w 0x20200ec02d001a 0x228c00288690072 0xc400e8001001a 0x58200ec8d1005a)))) (w 0xc144b68d2101da 0x1c640fc40238cfa 0xc60b68b970046 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1523767),(2,1695930),(3,927842139089559599),(6,16107651104),(7,1523894),(8,7932937721840910884910),(9,74357424376949787386077230),(10,71937838383453891390611502),(11,623996741465338610213387092000),(12,100616052490374),(13,10067517579),(14,16644964538),(15,8486470650093141647406),(16,9187586557923030204569),(17,1121496923267866758),(18,100615851221126),(19,16711950481),(20,2821379146009374540773518980250752077674176544),(21,100616052465710),(22,16107651217),(23,9076635854410164887598),(24,1121519464799674401),(25,76473745587111225782927474),(26,9298276034515498328114),(27,136904298913975),(28,8855450578558723006608),(29,15100993681),(32,14564335770),(34,15503646766),(35,16846266539),(36,487325726033613728886811414568206313807975),(37,5111783787106347388627873710063731),(38,15101018257),(40,75264524642109967228846224),(45,1085451629346037806),(46,74959009175805050053246998),(50,136905372737693),(57,9731956782),(59,136904366006386),(62,7711288522444781617184),(64,85771570913305),(86,16711630971),(103,1058442679187234862),(104,4462655056206179551408873255616652),(128,1802354),(130,11142630618130907709454),(132,37783396492997435882692637),(134,100615851294873),(138,4501523527323087593514),(148,896305464738879200474396319755),(152,123155504037921),(154,128655343083563),(155,1053968764359983142),(156,1035928528602734689),(163,123155772473377),(164,626472924402999487571951165616),(166,113257348980783),(167,4501487471584208085018),(172,138550948626493),(173,1112489724482896014),(174,9076635854412245426291),(202,14429692049),(213,126458200178759),(225,1035941174462767132),(235,87971199008902),(237,1261682),(238,132502560841774),(246,11585104777371481120794),(248,343038857250104474025260639093200846700576),(249,623996740801544079226641809455),(252,123155772538913),(256,10738704519),(258,128658296430691),(270,1035946125621125267),(277,132501419991086),(279,1035941176476033082),(281,11142328842871013457934),(283,11142328842320922066958),(288,609138438938087858917432672390),(289,76473745587108477003858034),(291,837769594504372278),(292,9335169526511208603694),(294,128658297176175),(297,132503030603822),(308,8781474430736019865646),(313,797231703320035375),(317,1139543212849717474),(329,2056306),(332,74962293209700666021363758),(338,1126035161940902002),(344,1121523862846480534),(368,139104731668526),(382,74357424336415739056619567),(385,9187316318854703898670),(390,10268844167),(396,75264709154589449443999894),(402,2810198823576647126604852281681918950040592416),(407,138548934877277),(408,16912957563),(416,7261719187864201837206525893615686),(418,23021148762739893261146949891538280038732533456928),(425,100616522227758),(428,16510730354),(442,87971467452462),(449,1121523315238314134),(451,40047821022298030299347705220013948960),(453,84672462856238),(457,34759827421229969580310534),(467,15100780658),(486,109412288176132714901774413),(507,14020628999432389476412),(511,100616052646035),(529,1035941176207597622),(532,1121523313090437166),(533,132505379938449),(534,137455464226862),(551,74962477623119100926689430),(556,1117015867252736089),(558,16175079577),(563,12618036865563303231567),(572,74961665506951664228761632),(583,1126036812215017518),(584,15089954598690576482310),(588,16577388658),(592,10738556974),(593,16510705710),(601,136905372737696),(605,12987070831176561827872),(627,16175128690),(635,7140032177226189398194071995605024),(636,12987052816778052313120),(637,1008923428546789520),(639,14020538927443935699059),(643,123323420671536547729367072),(658,15436898419),(659,15705333875),(671,16175194158),(676,9261351021170822717648),(698,12987052826125109223456),(710,16712130674),(712,15704998011),(727,1139547061341495411),(736,16980385906),(737,9224480056518695600242),(740,309521584070576445207083221021),(747,15705161839),(749,75563656553053102407352352),(780,41377211297167722745439187374044348445),(783,139104933027954),(793,1693419988130267224),(798,14020088513050675347516),(799,14020088513050675216444),(814,76171514222283411542409331),(839,75566756115028021152399407),(840,27716960366),(845,28992028782),(848,132506923229298),(850,4501469473131100495894),(851,28455157870),(863,4990042271138184995248929181163567),(867,4990042271138184995248929785143343),(868,1040433780785995891),(879,9298280544710786883699),(880,227056869556283),(883,4612231017211601027128),(887,9076626847211648532526),(895,74355800919345115539062899),(899,87970729304198),(905,84672462807086),(908,12282208401),(910,75567051222394756477927538),(911,37783433363960438070706205),(914,10537345174),(916,481918149437308975),(923,1071953478740434990),(924,3547451),(925,113643639274792352479641625),(926,132502762119214),(951,1130540410768654489),(955,1121528813870399654),(963,28723593326),(969,3099395317538511470598),(975,9224493557419087405170),(980,4501500982933449949210),(981,3481935),(990,3514711),(1003,6789226065828391239794),(1014,138550948356211),(1021,84672462856327),(1027,36573880323514957748928556),(1028,36876702105761319039008793),(1049,5111697105610750414260943855419424),(1055,5111677298569826700271366116671520),(1065,126457662529583),(1070,106389051186294267465375761),(1086,136351656902713),(1107,36876702105761318770966560),(1118,138554170097787),(1120,91277958146518317667762190),(1134,15436726383),(1138,1117019165250486383),(1139,1135033563760001135),(1141,611615225895481759578772078736),(1153,1035951073422860384),(1154,100615851221127),(1156,1040432681274572938),(1159,8486470661088325591190),(1163,128655343706227),(1181,968375636992401550),(1195,3481959),(1206,100616052621465),(1212,11142315338119512449038),(1214,118209782169742),(1227,8338468814851498491950),(1240,3514721),(1264,1269894),(1270,3547439),(1302,16980558062),(1316,13825335343),(1324,94909975052706117683920943),(1327,10537320590),(1339,5111781311226268831380319266767016),(1386,16980353224),(1393,3481963),(1400,135254359990407),(1412,9076545764274735620121),(1421,2023644),(1483,100616052547719),(1504,1121528813870252205),(1512,1121528814205984976),(1521,128656685785135),(1523,137455128600759),(1544,2072796),(1567,16510755051),(1572,12322888959833724805134),(1641,36272091640008665385730100),(1645,118761685704851),(1680,100616052613262),(1701,139104731668715),(1716,10067533966),(1724,9076834030390720249999),(1727,187),(1747,10537279627),(1751,83571004678233),(1758,12282159242),(1798,16175194339),(1807,100949106403997718168330257),(1828,12282232979),(1849,132506923622583),(1853,1071953479478657070),(1856,1121528813870096557),(1858,132503232192657),(1860,113259361722383),(1861,8265136755452319170704),(1865,12483256435),(1870,139103993389239),(1874,1085497259615461425)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2404526 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x1bbc3eb89090d8d 0x48c18280e71a42 0x51c09883ff021a 0x228c33e816d0062) (w 0x19f401040318002 0xc400280388043 0xb400088a3003a 0x2044344039801a)) (q (w 0xb40108039007f 0x228c0b6801d0062 0x108a006c001001a 0x228a00ec0050002) (w 0xe1a010c001008a 0x21f443282470926 0x445488b1003a 0x35a4004402d801a))) (q (q (w 0xb41a980cf1b7a 0x94c0398e7b0456 0x10b201cc00d0a7e 0x824023873702b6) (w 0x14fc73d82490532 0x1cf453b4043801a 0x9a44f0838b1b7a 0x10c29f8e7b06a6)) (q (w 0x340ee807304a6 0x8ac129802d0072 0x9ea016c00d0a7e 0x232a01cc00d0a7e) (w 0x1434887c309ee 0x17240e140438fda 0x8bc472890311ce 0x7c39288c90086)))) (q (q (q (w 0x10e00780e7000a 0xc92022c00511b9 0x116446580450bb6 0x14367801f1192) (w 0xe402187ed001e 0x11e201cc02d0a4a 0x14126800d00b6 0x7c46488cb122e)) (q (w 0x128400c4043801e 0x232c2ed818b0056 0x3c362801f08b2 0x10c48b8005049a) (w 0x5a00cc02d0072 0x232448b8005049a 0xe400c800f003e 0xc3400d81d6802f))) (q (q (w 0x1a3a00cc0e702fe 0x3436781390006 0x3c46588d50a4a 0xa1c3c94003802e) (w 0x202409483cd099a 0x2204467814f09f2 0x22cc4638869040a 0x1a9c57187871362)) (q (w 0x4640028853122e 0x2c07b89050ff6 0x6600c88d50272 0x95c2d088eb02b9) (w 0x23044bc81150332 0x23347448135119e 0x14429800d1166 0x1a6c4f68139122e))))) (q (q (q (q (w 0x640028853122e 0x342d7800f1196 0x141c09484908033 0x235c1028035119e) (w 0x2b8c00288b3118e 0x6400589170d4e 0x26c446588d50272 0x214c00189170f0e)) (q (w 0xe00b800f000a 0xcbc0f9400b8042 0x9400bc0051196 0x3c34386c9145a) (w 0x2c00680030bc6 0x4346d788a68033 0x21444f08017080e 0x1446388d51492))) (q (q (w 0x28b436487ed001e 0x2c00c800f0d0e 0x232c00680030bc6 0x1442005c04d0007) (w 0x5e09285130082 0x4740f6401982fa 0xbd42aa88070726 0x1b9c319863d09aa)) (q (w 0x235c0ac86490212 0x119c06b843b1822 0x233446484890d4a 0x144638021003e) (w 0x207c006845d10d2 0x1e1c3de869b0e72 0x13fc00c88811d26 0x235445986e11062)))) (q (q (q (w 0x1afc57886fe8037 0x82c139402581f6 0x1534403861b035e 0xfe417a8b090d7e) (w 0x312439d80d50c66 0x23240d5805d0912 0x3446682fd004a 0x22cc370881f10d2)) (q (w 0x17c74986a70f56 0x19244288005118e 0x3ec173402b91aa 0x8dc13b81990482) (w 0x1b3c293813514b2 0xac2f186c917ce 0x134c31e85a11636 0x7cc0ac864909aa))) (q (q (w 0x6c02f8c1111ae 0x1ce427f80191102 0x1b8434d883113da 0x231c46a8e9310a2) (w 0x3c00580051166 0xe001800d08ba 0x2e0be84e1002d 0xc002802111b9)) (q (w 0x214c7398be2802f 0x14001800f002e 0xdd40044003801a 0x434098401787fe) (w 0x5b410089e10016 0x2e00088a30e32 0x2e5c4f040198006 0x5b40fc896d028e)))))) (q (q (q (q (q (w 0xc00088a30037 0x1174006402b8032 0x3924383402d8056 0xfc00088a302da) (w 0xb600c8003005a 0x2e5c01ac45d007d 0x4451816d001a 0xc00c802b005a)) (q (w 0x660bc80228007 0x3c33e802f002d 0x217442840178006 0x1446388cb10d2) (w 0x2324011c6910f86 0x6401080ad003e 0xc4007867d005e 0x5ec001800d00ca))) (q (q (w 0x19f42514017802e 0x8400b801d049a 0x34200bc003000a 0x2f0474084fb1d16) (w 0x5ac158803d032e 0x48c2b183830362 0x3ec00486bf0dfe 0x1c33e800d032a)) (q (w 0x214c011401d800a 0x246d388c9000a 0x740028007015a 0x13ec25b865c803f) (w 0x162c74e8bd10dbe 0x246d380510a4e 0x7400f856317ce 0x3403280310032)))) (q (q (q (w 0x3c00380030cfa 0x297a00cc017000a 0x6436480f70d8e 0x5c007867d000e) (w 0x932003c003000a 0x12444440178946 0x186423d8009110e 0x7c446b883f0e26)) (q (w 0x1417084a313c2 0x39c33e822b005e 0x255c182876f0062 0x3424780ad0d4e) (w 0xc003800f0852 0x10a433e8005002e 0x1dbc4658003001e 0x3c006848f060a))) (q (q (w 0x1446340098006 0x19f401789e08033 0x185a00ec003001e 0xfe40ee8253008e) (w 0x141708833068a 0x123c33e853f015a 0x232427e800d001e 0xc40098019002e)) (q (w 0x3c33e800509fa 0x232c0048003000e 0x4424e8cda8013 0x12fa008c003001e) (w 0x14c41fc854d0a92 0x265c0d582051892 0x342fa80050002 0x255c3d588c90a4a))))) (q (q (q (q (w 0x740b580550d4e 0x4424780ad0d1a 0x19f425180190012 0x4e001800f001a) (w 0x6ac10283410d49 0x17d40028001132e 0x2324292800d0d1a 0xbfc05686a712ae)) (q (w 0x3546de873d032e 0x3433e84a30026 0x44001800f0606 0x1400b80190012) (w 0x84001800f0cfa 0x19f461f800c8013 0x1410e80248023 0x1844197807c8027))) (q (q (w 0x278426387150d8a 0x14c40cc854d02ba 0x168400981ab026e 0x4d410288cf0b06) (w 0x255c00688cb119a 0x1442986a715c6 0x24007867d0022 0x1e00180ad000e)) (q (w 0x4600780370005 0x312411985a11d49 0x3a240d581150a62 0x233409a8205119e) (w 0x1a6c4f6800d118e 0x214c35389570f56 0x30fc00888c9000a 0x3c33e800d004e)))) (q (q (q (w 0x2400180ad000e 0x5b42598030800f 0x1e0068003000e 0x25f418c80550209) (w 0x6644f080fb13da 0x2f8c3bb804b0d36 0x1461f8a2d0a4e 0x178c33c8009015a)) (q (w 0x3400380030d92 0x4940ed8003801e 0x240c00a8138800f 0x262e5885311ca) (w 0x35e449d844f0201 0x3c24c80fb121e 0x232a008c003000a 0x1f0c46488d50aea))) (q (q (w 0x3c00480110d22 0x32004c0050006 0x3c1498499085a 0x352c2c840118006) (w 0xc0078499001a 0x2600483310012 0xa92009c0030b81 0xe9c0098a5904ee)) (q (w 0x172c34d87391c1a 0xa4c21683590bc2 0x3c0018499001a 0x170445e40138012) (w 0x12641ac85e10026 0x34004800f0006 0xc273800c8013 0x6c00580098012))))))) (q (q (q (q (w 0x2e00080091146 0x2c1d3803b0069 0x400488a3001a 0x1c7448740018006) (w 0x522004c29301f6 0xa456a8e8508f6 0x1e7c459861f0486 0x387c428842b000e)) (q (w 0x232c00880091192 0x1a9c3d588c70062 0x1a8400285d7015a 0x1dc1498be7119a) (w 0x3c2c683591c1a 0x2e00680010006 0x120423e82a319a5 0x296438f84bb0c7e))) (q (q (w 0x2c46b832f02b2 0x20c439c80071102 0x1a34348869b0f86 0x1a842eb88c7015a) (w 0x232401888cb0022 0x16341ac8e0d0012 0x3c006829317ce 0x1e00280030002)) (q (w 0x20c426183f70b85 0x1ca4348811904ee 0x233c46b81350f52 0x440a686a1015a) (w 0x1c032803302b2 0xa4c2c683591c1a 0xc000800f001a 0x6bf88b3000a)))) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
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
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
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
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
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
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  intro h32 h59 h79 h95 h96 h101 h105 h109 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u97 := (R (R Z4066 u32 32) u96 96)
  have u50 := (R (R Z4071 u32 32) u96 96)
  have u114 := (R (R Z4072 u32 32) u96 96)
  have u111 := (R u127 (R u109 (R u79 Z2424 79) 109) 127)
  have good : Claims4 f s2404526 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z3830,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z1069,Z2016,Z2886⟩,⟨⟨(R u79 Z344 79),(R (R Z3946 u32 32) u96 96),(R u79 Z344 79),(R u79 Z344 79)⟩,Z1245,Z2228,(R u127 Z3056 127)⟩,⟨⟨Z565,Z4154,Z565,Z565⟩,Z1428,Z2456,(R u63 Z3235 63)⟩,⟨(R u79 Z810 79),Z1779,Z2721,Z3585⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3859,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1113 82),Z2045,Z2920⟩,⟨⟨Z397,Z4034,Z397,Z397⟩,Z1288,Z2257,Z3111⟩,⟨(R u79 Z645 79),Z1479,Z2525,(R u63 Z3269 63)⟩,⟨Z934,(R u34 Z1810 34),Z2753,Z3661⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3884,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1162,Z2080,(R Z2962 u105 105)⟩,⟨⟨(R u65 Z446 65),Z4062,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1342,(R (R u109 (R Z2325 u105 105) 109) u111 111),(R u127 Z3151 127)⟩,⟨Z681,Z1519,Z2640,Z3441⟩,⟨(R Z967 u81 81),Z1905,Z2794,Z3756⟩⟩,⟨⟨⟨Z316,Z3917,Z316,Z316⟩,Z1192,Z2179,Z2995⟩,⟨⟨Z541,Z4110,Z541,Z541⟩,(R Z1389 u95 95),(R u109 Z2359 109),Z3199⟩,⟨(R (R u79 Z771 79) u95 95),(R u34 Z1723 34),(R Z2673 u50 50),Z3536⟩,⟨Z1023,Z1971,(R u127 Z2834 127),Z3792⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3835,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R Z1074 u81 81),Z2021,Z2897⟩,⟨⟨Z353,Z3956,Z353,Z353⟩,(R Z1256 u17 17),Z2233,(R u127 Z3063 127)⟩,⟨⟨Z608,Z4158,Z608,Z608⟩,Z1440,Z2461,(R u63 Z3240 63)⟩,⟨Z821,Z1790,Z2727,Z3594⟩⟩,⟨⟨⟨Z184,Z3863,Z184,Z184⟩,(R u82 Z1120 82),Z2052,Z2932⟩,⟨⟨Z403,Z4041,Z403,Z403⟩,Z1311,Z2262,(R Z3118 u128 128)⟩,⟨(R u109 Z653 109),Z1491,Z2594,Z3318⟩,⟨(R Z938 u17 17),(R u98 Z1827 98),Z2761,Z3683⟩⟩,⟨⟨⟨(R Z244 u101 101),Z3896,(R Z244 u101 101),(R Z244 u101 101)⟩,Z1171,(R u34 Z2125 34),Z2966⟩,⟨⟨Z462,(R (R Z4068 u32 32) u96 96),Z462,Z462⟩,(R Z1364 u59 59),Z2329,(R u127 Z3161 127)⟩,⟨Z699,Z1535,Z2645,Z3471⟩,⟨(R u18 Z974 18),(R u34 Z1916 34),(R Z2805 u114 114),Z3761⟩⟩,⟨⟨⟨Z329,(R (R Z3925 u32 32) u96 96),Z329,Z329⟩,Z1214,(R Z2193 u59 59),Z3003⟩,⟨⟨(R u79 Z545 79),Z4115,(R u79 Z545 79),(R u79 Z545 79)⟩,Z1394,(R u109 Z2364 109),Z3211⟩,⟨(R (R (R u79 Z775 79) u95 95) u111 111),(R u98 Z1739 98),Z2681,Z3542⟩,⟨Z1037,Z1984,(R u127 Z2843 127),Z3803⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3841,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z1087 18),Z2028,(R Z2906 u128 128)⟩,⟨⟨Z363,Z4022,Z363,Z363⟩,Z1265,Z2241,Z3086⟩,⟨⟨Z613,Z4162,Z613,Z613⟩,Z1447,(R (R Z2484 u111 111) u128 128),(R u63 (R Z3247 u59 59) 63)⟩,⟨(R u82 Z906 82),(R Z1794 u97 97),Z2739,Z3620⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3873,(R Z193 u66 66),(R Z193 u66 66)⟩,Z1151,Z2056,(R Z2938 u59 59)⟩,⟨⟨(R u1 Z420 1),Z4048,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u82 Z1323 82),Z2268,(R Z3123 u128 128)⟩,⟨(R u79 Z658 79),(R Z1497 u95 95),(R Z2615 u59 59),Z3328⟩,⟨Z952,(R u98 Z1837 98),(R Z2778 u50 50),Z3697⟩⟩,⟨⟨⟨(R Z298 u66 66),(R (R Z3903 u32 32) u96 96),(R Z298 u66 66),(R Z298 u66 66)⟩,(R Z1179 u95 95),(R u98 Z2157 98),Z2972⟩,⟨⟨(R Z509 u66 66),(R (R Z4075 u32 32) u96 96),(R Z509 u66 66),(R Z509 u66 66)⟩,Z1370,Z2345,(R u127 Z3165 127)⟩,⟨Z718,(R Z1547 u96 96),Z2653,Z3491⟩,⟨(R u82 Z997 82),(R u98 Z1943 98),(R u63 Z2814 63),Z3765⟩⟩,⟨⟨⟨Z333,Z3934,Z333,Z333⟩,Z1227,(R (R Z2217 u105 105) u111 111),(R Z3015 u114 114)⟩,⟨⟨(R u79 Z550 79),Z4123,(R u79 Z550 79),(R u79 Z550 79)⟩,Z1403,Z2369,Z3223⟩,⟨Z790,Z1752,(R Z2696 u114 114),Z3566⟩,⟨(R Z1046 u17 17),(R (R Z2006 u101 101) u111 111),(R u127 Z2850 127),Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z3848,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1103 82),Z2041,(R Z2910 u128 128)⟩,⟨⟨Z387,Z4029,Z387,Z387⟩,Z1280,Z2253,(R Z3093 u59 59)⟩,⟨⟨Z618,Z4166,Z618,Z618⟩,Z1471,Z2499,(R (R u127 (R (R Z3263 u95 95) u111 111) 127) u128 128)⟩,⟨Z917,Z1799,(R Z2749 u101 101),Z3637⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3880,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1156,Z2063,Z2956⟩,⟨⟨(R u65 Z434 65),Z4056,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u82 Z1331 82),Z2275,(R u63 Z3128 63)⟩,⟨(R u109 Z664 109),Z1507,Z2629,Z3339⟩,⟨Z963,Z1850,Z2783,Z3719⟩⟩,⟨⟨⟨Z304,Z3913,Z304,Z304⟩,Z1185,(R Z2166 u105 105),(R Z2990 u50 50)⟩,⟨⟨Z522,Z4103,Z522,Z522⟩,Z1377,(R Z2354 u45 45),Z3195⟩,⟨(R u79 Z751 79),(R Z1552 u96 96),Z2664,Z3500⟩,⟨(R u82 Z1007 82),(R Z1955 u101 101),(R u63 Z2821 63),Z3786⟩⟩,⟨⟨⟨(R u79 Z340 79),Z3938,(R u79 Z340 79),(R u79 Z340 79)⟩,Z1236,(R (R Z2222 u105 105) u111 111),(R u127 Z3049 127)⟩,⟨⟨(R u79 Z556 79),Z4138,(R u79 Z556 79),(R u79 Z556 79)⟩,(R Z1415 u32 32),(R u63 Z2390 63),(R Z3227 u128 128)⟩,⟨(R u79 Z804 79),Z1766,Z2706,Z3577⟩,⟨Z1058,Z2011,Z2880,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3831,(R u65 Z24 65),(R u65 Z24 65)⟩,(R Z1070 u81 81),Z2018,Z2889⟩,⟨⟨Z345,Z3949,Z345,Z345⟩,Z1247,Z2229,(R u127 Z3057 127)⟩,⟨⟨Z573,Z4155,Z573,Z573⟩,Z1429,Z2458,(R u63 Z3236 63)⟩,⟨(R u79 Z812 79),Z1780,Z2722,Z3589⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3860,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1114 82),Z2046,Z2921⟩,⟨⟨Z399,(R (R Z4035 u32 32) u96 96),Z399,Z399⟩,(R u18 Z1297 18),Z2258,Z3112⟩,⟨(R u79 Z646 79),Z1481,(R (R (R Z2537 u81 81) u97 97) u114 114),(R u63 Z3270 63)⟩,⟨Z935,(R u34 Z1811 34),Z2755,Z3670⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3885,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1165,(R (R Z2089 u33 33) u45 45),(R Z2963 u105 105)⟩,⟨⟨(R u65 Z449 65),Z4063,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1343,(R (R u109 (R Z2326 u101 101) 109) u111 111),(R u127 Z3152 127)⟩,⟨Z687,Z1520,Z2641,Z3456⟩,⟨(R Z969 u81 81),(R u34 Z1906 34),Z2795,Z3758⟩⟩,⟨⟨⟨Z319,Z3918,Z319,Z319⟩,Z1201,Z2181,Z2997⟩,⟨⟨Z542,Z4111,Z542,Z542⟩,(R Z1390 u95 95),(R u109 Z2361 109),Z3200⟩,⟨(R (R u79 Z772 79) u111 111),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2678,Z3538⟩,⟨Z1025,Z1979,(R u127 Z2837 127),Z3794⟩⟩⟩,⟨⟨⟨⟨Z88,Z3837,Z88,Z88⟩,Z1076,Z2025,Z2898⟩,⟨⟨Z357,Z3959,Z357,Z357⟩,(R Z1259 u17 17),Z2235,Z3068⟩,⟨⟨Z609,Z4159,Z609,Z609⟩,(R Z1441 u96 96),Z2474,(R u63 Z3244 63)⟩,⟨(R Z829 u96 96),Z1791,Z2731,Z3595⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3864,(R Z188 u66 66),(R Z188 u66 66)⟩,Z1129,Z2053,(R Z2933 u59 59)⟩,⟨⟨Z404,Z4044,Z404,Z404⟩,(R u82 Z1316 82),Z2265,(R Z3119 u128 128)⟩,⟨(R u109 Z654 109),(R Z1494 u95 95),Z2597,Z3319⟩,⟨Z948,(R u98 Z1828 98),Z2762,Z3684⟩⟩,⟨⟨⟨Z249,Z3900,Z249,Z249⟩,Z1174,(R u34 Z2128 34),Z2968⟩,⟨⟨Z471,(R (R Z4070 u32 32) u96 96),Z471,Z471⟩,(R Z1366 u59 59),Z2341,(R u127 (R u109 Z3162 109) 127)⟩,⟨Z704,Z1536,Z2646,Z3473⟩,⟨(R u18 Z981 18),(R u34 Z1917 34),Z2806,Z3762⟩⟩,⟨⟨⟨Z330,Z3928,Z330,Z330⟩,Z1215,(R Z2195 u59 59),Z3004⟩,⟨⟨Z546,Z4118,Z546,Z546⟩,Z1397,(R u109 Z2365 109),Z3220⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2682,Z3543⟩,⟨Z1038,Z1990,(R u127 Z2846 127),Z3805⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3842,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u18 Z1089 18),Z2031,(R Z2907 u128 128)⟩,⟨⟨Z373,Z4023,Z373,Z373⟩,Z1273,Z2242,Z3087⟩,⟨⟨Z614,Z4163,Z614,Z614⟩,Z1464,(R (R Z2485 u111 111) u128 128),(R u127 Z3253 127)⟩,⟨(R u82 Z907 82),(R Z1795 u97 97),Z2744,Z3632⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3874,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1153,Z2057,Z2940⟩,⟨⟨(R u1 Z421 1),(R (R Z4050 u32 32) u96 96),(R u1 Z421 1),(R u1 Z421 1)⟩,(R u82 Z1325 82),Z2269,Z3124⟩,⟨(R u109 (R u79 Z659 79) 109),(R Z1499 u95 95),(R Z2616 u59 59),Z3331⟩,⟨Z960,(R u98 Z1839 98),(R Z2779 u50 50),Z3706⟩⟩,⟨⟨⟨(R Z299 u66 66),Z3906,(R Z299 u66 66),(R Z299 u66 66)⟩,(R Z1180 u95 95),(R u98 Z2160 98),Z2977⟩,⟨⟨(R Z510 u66 66),(R (R Z4076 u32 32) u96 96),(R Z510 u66 66),(R Z510 u66 66)⟩,Z1371,Z2348,(R u127 (R u109 Z3166 109) 127)⟩,⟨Z719,(R Z1548 u96 96),Z2654,Z3493⟩,⟨(R u82 Z998 82),(R u98 Z1944 98),(R u63 Z2815 63),Z3773⟩⟩,⟨⟨⟨(R u79 Z334 79),Z3935,(R u79 Z334 79),(R u79 Z334 79)⟩,(R Z1229 u96 96),(R (R Z2218 u105 105) u111 111),(R Z3016 u114 114)⟩,⟨⟨(R u79 Z551 79),Z4135,(R u79 Z551 79),(R u79 Z551 79)⟩,Z1404,Z2370,(R Z3224 u128 128)⟩,⟨Z792,Z1763,(R Z2697 u114 114),Z3572⟩,⟨Z1051,(R (R Z2008 u101 101) u111 111),(R u127 Z2852 127),Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z3849,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1107 82),Z2042,(R Z2911 u128 128)⟩,⟨⟨Z393,Z4030,Z393,Z393⟩,(R Z1282 u81 81),Z2254,(R Z3094 u59 59)⟩,⟨⟨Z624,Z4167,Z624,Z624⟩,Z1472,(R (R (R Z2511 u17 17) u33 33) u50 50),(R u63 Z3265 63)⟩,⟨Z922,(R u34 Z1800 34),(R Z2750 u101 101),Z3639⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3881,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1158,Z2067,(R Z2959 u105 105)⟩,⟨⟨(R u65 Z437 65),Z4059,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u82 Z1332 82),(R u109 Z2312 109),(R u63 Z3135 63)⟩,⟨Z671,Z1508,Z2630,Z3341⟩,⟨(R Z964 u81 81),Z1855,Z2787,Z3721⟩⟩,⟨⟨⟨Z306,Z3914,Z306,Z306⟩,Z1186,Z2170,(R Z2991 u50 50)⟩,⟨⟨Z528,Z4105,Z528,Z528⟩,Z1381,(R u109 Z2356 109),Z3196⟩,⟨(R u79 Z752 79),(R u63 Z1566 63),Z2665,Z3506⟩,⟨(R u82 Z1009 82),Z1958,(R u63 Z2823 63),Z3787⟩⟩,⟨⟨⟨(R u79 Z341 79),Z3939,(R u79 Z341 79),(R u79 Z341 79)⟩,Z1239,Z2223,(R u127 Z3050 127)⟩,⟨⟨(R u79 Z557 79),Z4139,(R u79 Z557 79),(R u79 Z557 79)⟩,(R Z1420 u32 32),(R u63 Z2399 63),(R Z3229 u128 128)⟩,⟨(R u79 Z805 79),(R Z1768 u33 33),Z2710,Z3578⟩,⟨Z1063,Z2013,Z2881,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3832,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1071 u81 81),Z2019,Z2891⟩,⟨⟨(R u79 Z346 79),Z3950,(R u79 Z346 79),(R u79 Z346 79)⟩,Z1248,Z2230,(R u127 Z3061 127)⟩,⟨⟨Z597,Z4156,Z597,Z597⟩,Z1430,Z2459,(R u63 Z3238 63)⟩,⟨Z816,Z1781,Z2724,Z3591⟩⟩,⟨⟨⟨Z139,Z3861,Z139,Z139⟩,(R u82 Z1115 82),Z2047,Z2922⟩,⟨⟨Z400,Z4038,Z400,Z400⟩,(R u18 Z1299 18),Z2259,Z3113⟩,⟨(R u109 (R u79 Z648 79) 109),Z1482,(R (R (R Z2538 u81 81) u97 97) u114 114),(R u63 Z3272 63)⟩,⟨Z936,(R u34 Z1813 34),Z2756,Z3680⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3886,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1167,Z2117,(R Z2964 u105 105)⟩,⟨⟨(R Z455 u105 105),Z4064,(R Z455 u105 105),(R Z455 u105 105)⟩,Z1344,(R u109 (R (R Z2327 u101 101) u105 105) 109),(R u127 (R u109 Z3153 109) 127)⟩,⟨Z694,Z1533,Z2642,Z3469⟩,⟨Z970,(R u34 Z1910 34),(R Z2802 u114 114),Z3759⟩⟩,⟨⟨⟨(R Z322 u15 15),Z3923,(R Z322 u15 15),(R Z322 u15 15)⟩,Z1211,Z2185,Z2998⟩,⟨⟨(R u79 Z543 79),Z4112,(R u79 Z543 79),(R u79 Z543 79)⟩,(R Z1392 u95 95),(R u109 Z2362 109),Z3201⟩,⟨(R (R (R u79 Z773 79) u95 95) u111 111),(R u98 Z1735 98),Z2679,Z3539⟩,⟨Z1027,Z1982,(R u127 Z2840 127),Z3799⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3839,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z1081 18),Z2026,Z2901⟩,⟨⟨Z361,Z3960,Z361,Z361⟩,Z1262,Z2236,Z3071⟩,⟨⟨Z610,Z4160,Z610,Z610⟩,(R Z1442 u96 96),Z2476,(R u63 Z3245 63)⟩,⟨(R u18 Z891 18),Z1792,Z2733,Z3596⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3866,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1135,Z2054,(R Z2934 u59 59)⟩,⟨⟨Z405,Z4045,Z405,Z405⟩,(R u82 Z1319 82),Z2266,(R Z3120 u128 128)⟩,⟨(R u79 Z656 79),(R Z1495 u95 95),Z2598,Z3325⟩,⟨Z950,(R u98 Z1829 98),Z2767,Z3686⟩⟩,⟨⟨⟨Z261,Z3901,Z261,Z261⟩,(R Z1176 u95 95),(R u34 Z2134 34),Z2969⟩,⟨⟨Z489,(R (R Z4073 u32 32) u96 96),Z489,Z489⟩,(R Z1367 u59 59),Z2342,(R u127 Z3163 127)⟩,⟨Z712,Z1545,Z2647,Z3488⟩,⟨(R u18 Z983 18),(R u34 Z1922 34),(R u63 Z2808 63),Z3763⟩⟩,⟨⟨⟨(R u79 Z331 79),Z3929,(R u79 Z331 79),(R u79 Z331 79)⟩,Z1218,(R Z2196 u59 59),Z3007⟩,⟨⟨Z547,Z4121,Z547,Z547⟩,Z1398,Z2367,Z3221⟩,⟨Z777,Z1746,Z2690,Z3553⟩,⟨Z1039,Z1991,(R u127 Z2847 127),Z3806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3843,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z1094 18),Z2039,Z2908⟩,⟨⟨Z375,Z4025,Z375,Z375⟩,Z1274,Z2250,Z3091⟩,⟨⟨Z615,Z4164,Z615,Z615⟩,Z1469,(R (R Z2486 u111 111) u128 128),(R u127 Z3254 127)⟩,⟨(R u82 Z910 82),(R Z1796 u97 97),(R Z2747 u101 101),Z3633⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3875,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1154,Z2059,Z2943⟩,⟨⟨(R u1 Z424 1),Z4053,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u82 Z1328 82),Z2270,(R u63 Z3125 63)⟩,⟨(R u109 (R u79 Z660 79) 109),Z1500,(R Z2619 u59 59),Z3333⟩,⟨Z961,(R u98 Z1840 98),Z2781,Z3716⟩⟩,⟨⟨⟨Z300,Z3909,Z300,Z300⟩,(R Z1181 u95 95),(R u98 Z2161 98),Z2978⟩,⟨⟨Z512,(R (R Z4077 u32 32) u96 96),Z512,Z512⟩,Z1375,Z2349,Z3177⟩,⟨Z721,(R Z1549 u96 96),Z2655,Z3495⟩,⟨(R u82 Z999 82),(R u98 Z1948 98),(R u63 Z2817 63),Z3774⟩⟩,⟨⟨⟨(R u79 Z335 79),Z3936,(R u79 Z335 79),(R u79 Z335 79)⟩,(R Z1234 u96 96),(R (R Z2219 u105 105) u111 111),(R Z3017 u114 114)⟩,⟨⟨Z554,Z4136,Z554,Z554⟩,Z1410,Z2371,(R Z3225 u128 128)⟩,⟨Z795,Z1764,(R Z2699 u114 114),Z3574⟩,⟨Z1052,(R Z2009 u111 111),Z2859,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),Z3854,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1108 82),Z2043,Z2912⟩,⟨⟨Z394,Z4031,Z394,Z394⟩,(R Z1285 u81 81),Z2255,(R Z3096 u59 59)⟩,⟨Z626,Z1473,(R (R (R Z2512 u17 17) u33 33) u50 50),(R u63 Z3266 63)⟩,⟨Z924,(R u34 Z1801 34),(R Z2751 u101 101),Z3641⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3882,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1159,Z2068,Z2960⟩,⟨⟨(R u65 Z440 65),Z4060,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1337,(R (R u109 (R (R Z2323 u101 101) u105 105) 109) u111 111),(R u63 Z3137 63)⟩,⟨Z674,Z1509,Z2633,Z3384⟩,⟨(R Z965 u81 81),Z1868,Z2788,Z3722⟩⟩,⟨⟨⟨Z307,Z3915,Z307,Z307⟩,Z1188,Z2172,Z2992⟩,⟨⟨Z532,Z4108,Z532,Z532⟩,Z1387,(R u109 Z2357 109),Z3197⟩,⟨(R u79 Z755 79),(R u63 Z1568 63),(R Z2670 u50 50),Z3521⟩,⟨(R u82 Z1011 82),Z1959,(R u63 Z2824 63),Z3789⟩⟩,⟨⟨⟨Z342,Z3943,Z342,Z342⟩,Z1241,Z2224,(R u127 Z3051 127)⟩,⟨⟨Z558,Z4140,Z558,Z558⟩,Z1423,Z2435,(R u63 Z3232 63)⟩,⟨(R u79 Z807 79),Z1777,Z2718,Z3579⟩,⟨Z1064,Z2014,Z2883,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z3833,(R u65 Z28 65),(R u65 Z28 65)⟩,(R Z1072 u81 81),Z2020,Z2892⟩,⟨⟨Z349,Z3955,Z349,Z349⟩,Z1254,Z2232,(R u127 Z3062 127)⟩,⟨⟨Z603,Z4157,Z603,Z603⟩,Z1436,Z2460,(R u63 Z3239 63)⟩,⟨Z818,Z1789,Z2726,Z3593⟩⟩,⟨⟨⟨Z172,Z3862,Z172,Z172⟩,(R u82 Z1119 82),Z2051,Z2929⟩,⟨⟨Z402,Z4039,Z402,Z402⟩,(R u18 Z1303 18),Z2261,Z3117⟩,⟨(R u109 Z651 109),Z1490,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3317⟩,⟨Z937,(R u98 Z1826 98),Z2757,Z3682⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3895,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1168,(R u34 Z2122 34),Z2965⟩,⟨⟨Z460,(R (R Z4067 u32 32) u96 96),Z460,Z460⟩,(R Z1363 u59 59),(R (R u109 (R (R Z2328 u101 101) u105 105) 109) u111 111),(R u127 Z3154 127)⟩,⟨Z695,Z1534,Z2644,Z3470⟩,⟨(R u18 Z972 18),(R u34 Z1911 34),(R Z2804 u114 114),Z3760⟩⟩,⟨⟨⟨(R u79 Z328 79),Z3924,(R u79 Z328 79),(R u79 Z328 79)⟩,Z1212,(R Z2191 u59 59),Z3001⟩,⟨⟨(R u79 Z544 79),Z4113,(R u79 Z544 79),(R u79 Z544 79)⟩,(R Z1393 u95 95),(R u109 Z2363 109),Z3202⟩,⟨(R (R (R u79 Z774 79) u95 95) u111 111),(R u98 Z1736 98),Z2680,Z3540⟩,⟨Z1032,Z1983,(R u127 Z2841 127),Z3800⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3840,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z1083 18),Z2027,Z2904⟩,⟨⟨Z362,(R (R Z4019 u32 32) u96 96),Z362,Z362⟩,Z1264,Z2240,Z3085⟩,⟨⟨Z612,Z4161,Z612,Z612⟩,(R Z1446 u96 96),(R (R Z2482 u111 111) u128 128),(R u63 Z3246 63)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R Z1793 u97 97),Z2735,Z3613⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3868,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1146,Z2055,(R Z2935 u59 59)⟩,⟨⟨Z406,Z4047,Z406,Z406⟩,(R u82 Z1322 82),Z2267,(R Z3122 u128 128)⟩,⟨(R u109 (R u79 Z657 79) 109),(R Z1496 u95 95),Z2604,Z3327⟩,⟨Z951,(R u98 Z1836 98),Z2768,Z3688⟩⟩,⟨⟨⟨(R Z294 u66 66),Z3902,(R Z294 u66 66),(R Z294 u66 66)⟩,(R Z1177 u95 95),(R u98 Z2154 98),Z2971⟩,⟨⟨(R Z507 u66 66),(R (R Z4074 u32 32) u96 96),(R Z507 u66 66),(R Z507 u66 66)⟩,Z1369,Z2343,(R u127 (R u109 Z3164 109) 127)⟩,⟨Z713,Z1546,Z2652,Z3489⟩,⟨(R u18 Z985 18),(R u98 Z1942 98),(R u63 Z2811 63),Z3764⟩⟩,⟨⟨⟨Z332,Z3931,Z332,Z332⟩,Z1224,Z2205,(R Z3013 u114 114)⟩,⟨⟨Z548,Z4122,Z548,Z548⟩,Z1402,Z2368,Z3222⟩,⟨Z788,Z1751,Z2691,Z3561⟩,⟨Z1043,(R (R Z2005 u101 101) u111 111),(R u127 Z2849 127),Z3809⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3847,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1100,Z2040,(R Z2909 u128 128)⟩,⟨⟨Z384,Z4028,Z384,Z384⟩,Z1277,Z2252,(R Z3092 u59 59)⟩,⟨⟨Z616,Z4165,Z616,Z616⟩,Z1470,Z2488,(R u127 Z3257 127)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R Z1798 u97 97),Z2748,Z3635⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3876,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1155,Z2060,Z2945⟩,⟨⟨(R u1 Z426 1),Z4054,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u82 Z1329 82),Z2271,(R u63 Z3126 63)⟩,⟨(R u109 Z663 109),Z1506,(R Z2620 u59 59),Z3335⟩,⟨Z962,(R u98 Z1841 98),Z2782,Z3718⟩⟩,⟨⟨⟨Z303,Z3912,Z303,Z303⟩,Z1182,(R u98 Z2163 98),(R Z2989 u50 50)⟩,⟨⟨Z521,(R (R Z4078 u32 32) u96 96),Z521,Z521⟩,Z1376,(R Z2351 u45 45),Z3194⟩,⟨Z722,(R Z1550 u96 96),Z2656,Z3496⟩,⟨(R u82 Z1000 82),(R u98 Z1949 98),(R u63 Z2820 63),Z3784⟩⟩,⟨⟨⟨Z336,Z3937,Z336,Z336⟩,Z1235,(R Z2221 u111 111),(R u127 Z3045 127)⟩,⟨⟨(R u79 Z555 79),Z4137,(R u79 Z555 79),(R u79 Z555 79)⟩,Z1414,(R u63 Z2388 63),(R Z3226 u128 128)⟩,⟨(R (R Z798 u15 15) u32 32),Z1765,Z2700,Z3575⟩,⟨Z1053,(R (R Z2010 u101 101) u111 111),Z2872,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z128 65),Z3858,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1109 82),Z2044,Z2917⟩,⟨⟨Z396,Z4033,Z396,Z396⟩,(R Z1286 u81 81),Z2256,Z3101⟩,⟨(R (R Z640 u15 15) u45 45),Z1478,(R (R (R Z2513 u17 17) u33 33) u50 50),(R u63 Z3267 63)⟩,⟨Z926,(R u34 Z1802 34),(R Z2752 u101 101),Z3642⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3883,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1161,Z2074,(R Z2961 u105 105)⟩,⟨⟨(R u65 Z443 65),Z4061,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1341,(R (R u109 (R (R Z2324 u101 101) u105 105) 109) u111 111),(R u63 Z3139 63)⟩,⟨Z675,Z1510,Z2634,Z3399⟩,⟨(R Z966 u81 81),(R (R Z1877 u33 33) u45 45),Z2793,Z3745⟩⟩,⟨⟨⟨Z310,Z3916,Z310,Z310⟩,Z1189,Z2174,Z2994⟩,⟨⟨(R u79 Z539 79),Z4109,(R u79 Z539 79),(R u79 Z539 79)⟩,(R Z1388 u95 95),(R u109 Z2358 109),Z3198⟩,⟨(R u79 Z761 79),(R u63 Z1571 63),(R Z2671 u50 50),Z3531⟩,⟨(R u82 Z1012 82),Z1965,(R u63 Z2826 63),Z3791⟩⟩,⟨⟨⟨(R u79 Z343 79),Z3945,(R u79 Z343 79),(R u79 Z343 79)⟩,Z1242,Z2227,(R u127 Z3055 127)⟩,⟨⟨Z562,Z4153,Z562,Z562⟩,Z1424,Z2450,(R u63 Z3234 63)⟩,⟨(R u79 Z808 79),Z1778,Z2719,Z3582⟩,⟨Z1065,Z2015,Z2884,Z3829⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
