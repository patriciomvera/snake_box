import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1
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
private def s2242575 : Store4 := (node (node (node (node (node (lf 155659) (lf 16443220149) (lf 1576312102422429726) (lf 3441009)) (node (lf 118208171548823) (lf 4228309023) (lf 130307900154029) (lf 10201464856)) (node (lf 4362280977) (lf 128656686547147) (lf 8255332411) (lf 11677925422)) (node (lf 11879686315) (lf 6241820755) (lf 3440955) (lf 15705227370))) (node (node (lf 13490135177) (lf 1515577) (lf 860261) (lf 3539321)) (node (lf 7969822186296669536392) (lf 1745097) (lf 62129722695729) (lf 126454307012636)) (node (lf 56628003282983) (lf 14027432077) (lf 1007679) (lf 12482773050)) (node (lf 97318524510375) (lf 118761685926086) (lf 3211591) (lf 15705350250))) (node (node (lf 10671497359) (lf 94905178124558541550665770) (lf 127558852591782) (lf 83572547584016)) (node (lf 119857371906203) (lf 127008023109831) (lf 134156727894226) (lf 15369224222)) (node (lf 3825606697) (lf 114912858267791) (lf 3547567) (lf 14630469696)) (node (lf 97318524493969) (lf 52233044189259) (lf 3342681) (lf 983152))) (node (node (lf 7674638247921714299016) (lf 68723570860061) (lf 109412288176132714901618730) (lf 9664692240)) (node (lf 86441664369572064459407374) (lf 14564270217) (lf 7986896951) (lf 15704342563)) (node (lf 90067113590792198824411146) (lf 14027432081) (lf 3326251) (lf 16241279043)) (node (lf 102266796671155) (lf 120410617757850) (lf 3408231) (lf 102266796671155)))) (node (node (node (lf 1368201) (lf 93696104730989123407855654) (lf 14765719760) (lf 3359091)) (node (lf 12282224791) (lf 35738222010417) (lf 7584211051) (lf 86871887822876)) (node (lf 811043) (lf 5436448843) (lf 68727732084845) (lf 12214362166)) (node (lf 12685025453) (lf 14564368595) (lf 3375425) (lf 1753212))) (node (node (lf 5033287691) (lf 66524279136297) (lf 1908965) (lf 3391869)) (node (lf 50029859676187) (lf 1876181) (lf 13577312605488510992432) (lf 10469965852)) (node (lf 10847144907794660253730) (lf 8707854109071898132620) (lf 909407) (lf 119859250413626)) (node (lf 96768768655502) (lf 118211594469526) (lf 3293515) (lf 1876088))) (node (node (lf 113810124972175) (lf 103916399648923) (lf 62129454243913) (lf 100065222246416)) (node (lf 121508719730843) (lf 1646665) (lf 133605831098546) (lf 133051511095326)) (node (lf 12416589993) (lf 114363102478478) (lf 3195173) (lf 15704342592)) (node (lf 63225610018867) (lf 50033349713947) (lf 3473755) (lf 1015928))) (node (node (lf 3422740499) (lf 103916399665309) (lf 129758144512202) (lf 95667712540696)) (node (lf 10671571086) (lf 50033081294923) (lf 66528440295481) (lf 102266258800686)) (node (lf 129204361732267) (lf 63228026200147) (lf 3457327) (lf 13825253454)) (node (lf 3825639475) (lf 12839352759550854397980) (lf 3539303) (lf 3825639475)))) (node (node (node (lf 1630351) (lf 101717107957927) (lf 106994141352965631956762658) (lf 3506547)) (node (lf 3825410071) (lf 11806208975238779568176) (lf 7449960551) (lf 102265050841116)) (node (lf 1482921) (lf 7315529805) (lf 68727329366077) (lf 12214640694)) (node (lf 15906349229) (lf 14832836821) (lf 3522881) (lf 128657491050586))) (node (node (lf 112710479126669) (lf 66524816023577) (lf 65427989127207) (lf 3539325)) (node (lf 50029859659787) (lf 1468216364308684866) (lf 67627817787443) (lf 100066161770526)) (node (lf 127005338443943) (lf 52232238784583) (lf 3162371) (lf 128655343566906)) (node (lf 62125695688745) (lf 119311441764505) (lf 3490127) (lf 133056342933606))) (node (node (lf 13892968591) (lf 103366643826842) (lf 66528037642281) (lf 14362476560)) (node (lf 990895282651873420) (lf 7047094345) (lf 66528306159669) (lf 12214255651)) (node (lf 15637881001) (lf 62127843434573) (lf 3326245) (lf 1015872)) (node (lf 63225878437907) (lf 104576584825607806998102042) (lf 3211615) (lf 63225878437907))) (node (node (lf 116560313385109) (lf 4362592315) (lf 129207784521898) (lf 10201096216)) (node (lf 2080612369) (lf 99739700883462732043010058) (lf 13872496543863466033208) (lf 14362722350)) (node (lf 128654538801323) (lf 133605092925651) (lf 3277107) (lf 13825343566)) (node (lf 12416622771) (lf 121510733455517) (lf 3457387) (lf 12416622771)))) (node (node (node (lf 891803995751956616) (lf 101167352135830) (lf 133056343867619) (lf 3408249)) (node (lf 119309428007061) (lf 811075) (lf 7449927727) (lf 14362574876)) (node (lf 1876149) (lf 15906480331) (lf 14020088513050138345532) (lf 12214730806)) (node (lf 91277957943850287122169894) (lf 119311441748167) (lf 3227973) (lf 14630748250))) (node (node (lf 25840603766799) (lf 101717040857256) (lf 127008828350631) (lf 3441023)) (node (lf 102815008792731) (lf 13893181639) (lf 111830139851395719213236274) (lf 113260301500446)) (node (lf 127005875364007) (lf 100949364644900102929465358) (lf 3350935) (lf 12483264570)) (node (lf 62126769446957) (lf 14564368537) (lf 3162451) (lf 133056611369066))) (node (node (lf 114908697059469) (lf 35738222026781) (lf 58830516477995) (lf 128652524994576)) (node (lf 6375596059) (lf 13490512009) (lf 8121147507) (lf 1753123)) (node (lf 58827026571307) (lf 14027448525) (lf 3326247) (lf 1876035)) (node (lf 102816619602099) (lf 120410684874907) (lf 3260771) (lf 102816619602099))) (node (node (lf 30238650343447) (lf 4228341815) (lf 68727060930637) (lf 10201374744)) (node (lf 4362330129) (lf 129206509478091) (lf 8389615707) (lf 126455514972206)) (node (lf 4094009387) (lf 133055269994707) (lf 3424567) (lf 14631485530)) (node (lf 12685090997) (lf 995415378645057692) (lf 3309933) (lf 12685090997))))) (node (node (node (node (lf 1161964990027153418) (lf 16443154581) (lf 1810649) (lf 3457393)) (node (lf 12282175639) (lf 4228243487) (lf 130307833233612) (lf 133051108442136)) (node (lf 319523) (lf 128657491853515) (lf 8255266907) (lf 11677958190)) (node (lf 12684992683) (lf 6241853525) (lf 3473723) (lf 1753200))) (node (node (lf 110511187435657) (lf 66524279136309) (lf 893029) (lf 3187075)) (node (lf 972878684850667656) (lf 1876169) (lf 62129722499121) (lf 128653330300956)) (node (lf 56628540153895) (lf 15906611405) (lf 974959) (lf 12482797626)) (node (lf 792729753094504590) (lf 972895731106496662) (lf 3293511) (lf 1876080))) (node (node (lf 11745239183) (lf 94905178124558541550665754) (lf 127008761233574) (lf 85771570872336)) (node (lf 119859250954395) (lf 14430101703) (lf 134156727894194) (lf 126454441230366)) (node (lf 7046897705) (lf 113813078204559) (lf 3383707) (lf 827456)) (node (lf 97318457409704) (lf 51133398278219) (lf 3359067) (lf 1015920))) (node (node (lf 936845489248256140) (lf 68723839311925) (lf 130307900334251) (lf 85772107743256)) (node (lf 87421577519247) (lf 15638012041) (lf 7986798647) (lf 16241279011)) (node (lf 90068884478223274941366282) (lf 14027399313) (lf 3359023) (lf 983107)) (node (lf 133053122248883) (lf 1810525) (lf 3424615) (lf 133053122248883)))) (node (node (node (lf 1630345) (lf 93696104730989123407855638) (lf 1859683) (lf 3391859)) (node (lf 14429708439) (lf 4362575929) (lf 7584211047) (lf 10469269532)) (node (lf 434217) (lf 6241755211) (lf 68727732084797) (lf 113261912113206)) (node (lf 11879686285) (lf 14832804051) (lf 3408193) (lf 14630559834))) (node (node (lf 2885902347) (lf 66524279136281) (lf 1941733) (lf 3416479)) (node (lf 50029725442067) (lf 125358554317000) (lf 13577312605488510795824) (lf 10469998620)) (node (lf 10847144912192706764834) (lf 1695823) (lf 909375) (lf 12483076154)) (node (lf 96218677297294) (lf 1777753) (lf 3342667) (lf 1876092))) (node (node (lf 113811198713999) (lf 103916399583387) (lf 62129454243881) (lf 102264245534736)) (node (lf 121506572181645) (lf 5436416071) (lf 2007157) (lf 10604183582)) (node (lf 11879653513) (lf 114363102445710) (lf 3227941) (lf 917568)) (node (lf 63225878454323) (lf 104576584825608357357961290) (lf 3490139) (lf 63225878454323))) (node (node (lf 3422773267) (lf 103916399599773) (lf 129758144512170) (lf 100065759117336)) (node (lf 10671538318) (lf 58829979639883) (lf 66528306077753) (lf 11677466670)) (node (lf 129205167038635) (lf 63228026183699) (lf 3506479) (lf 15369617486)) (node (lf 4094107701) (lf 14832853205) (lf 3359083) (lf 4094107701)))) (node (node (node (lf 1368215) (lf 101717107957911) (lf 106994141370980030466244642) (lf 3539315)) (node (lf 5972893719) (lf 581699) (lf 7449960527) (lf 10469507100)) (node (lf 1876137) (lf 7315628109) (lf 14020088513050675347548) (lf 15369420854)) (node (lf 15906218125) (lf 16443449557) (lf 3547567) (lf 14630649946))) (node (node (lf 112161729937549) (lf 66524279021593) (lf 108203214782563847118798918) (lf 3359103)) (node (lf 50031738740763) (lf 1468229558448218178) (lf 65428660183123) (lf 102265185058846)) (node (lf 12282306727) (lf 52232104534031) (lf 3187075) (lf 12483166266)) (node (lf 35737416622097) (lf 14564384969) (lf 3539279) (lf 15436021862))) (node (node (lf 113811198828687) (lf 103366643761306) (lf 128108407095464) (lf 119856431841296)) (node (lf 990895282651824268) (lf 14027399367) (lf 68727597867093) (lf 12482723875)) (node (lf 15637749897) (lf 62127843434569) (lf 3162407) (lf 13825065027)) (node (lf 92484965266054652776169490) (lf 121510733439179) (lf 3318163) (lf 92484965266054652776169490))) (node (node (lf 116560313417877) (lf 4362592311) (lf 1941613) (lf 113259898847256)) (node (lf 4362330141) (lf 99740291179273090748661770) (lf 13872496543862660726840) (lf 119858445107246)) (node (lf 128655344107691) (lf 133605361361107) (lf 3309875) (lf 133054732320846)) (node (lf 12685058227) (lf 121510733389981) (lf 3506539) (lf 12685058227)))) (node (node (node (lf 10268844169) (lf 828762948696850582) (lf 133056612303075) (lf 3424633)) (node (lf 828746454143238280) (lf 630857) (lf 7449731119) (lf 119857237147676)) (node (lf 125356406571176) (lf 13758980237) (lf 1007735) (lf 133053121708086)) (node (lf 91277957943850287122169870) (lf 119311441748119) (lf 3260741) (lf 15435874405))) (node (node (lf 43432789811215) (lf 101716906541208) (lf 127558852821190) (lf 3473791)) (node (lf 120407194837147) (lf 127008023060679) (lf 111830139851395168316571698) (lf 14362591262)) (node (lf 15503581351) (lf 100949364644900102929432590) (lf 3416479) (lf 548928)) (node (lf 62126769446953) (lf 14564270233) (lf 3195219) (lf 15704457322))) (node (node (lf 114908697043081) (lf 68723839311931) (lf 109412288176133265261609034) (lf 9664593936)) (node (lf 2080563215) (lf 14564335817) (lf 8121147495) (lf 14630469667)) (node (lf 58827831877675) (lf 114912858316945) (lf 3162411) (lf 15435874371)) (node (lf 133602945179827) (lf 120960977617098) (lf 3309923) (lf 133602945179827))) (node (node (lf 30238650327059) (lf 4228341807) (lf 68727060930605) (lf 15369175064)) (node (lf 1946361873) (lf 129207314784459) (lf 8389615675) (lf 128654538260526)) (node (lf 7315234859) (lf 133055538430163) (lf 3522871) (lf 1753189)) (node (lf 12416622741) (lf 6376087631) (lf 3285391) (lf 12416622741))))) (node (node (node (node (lf 1171593) (lf 1499191) (lf 1810641) (lf 3482023)) (node (lf 14429659287) (lf 35738356260913) (lf 130307833233580) (lf 10201530392)) (node (lf 352291) (lf 128657491869899) (lf 8255266875) (lf 102266795671606)) (node (lf 11611234445) (lf 7852466261) (lf 3522875) (lf 16242098290))) (node (node (lf 1812062219) (lf 35737953558553) (lf 958565) (lf 3219847)) (node (lf 972878684850651272) (lf 1745101) (lf 62129454063665) (lf 10469900316)) (node (lf 56628540203047) (lf 14832738445) (lf 974943) (lf 113262180548666)) (node (lf 96768768688294) (lf 118761685926038) (lf 3342663) (lf 16241279077))) (node (node (lf 13892722831) (lf 94905178124558541550600218) (lf 1908841) (lf 86871082516496)) (node (lf 119859250970779) (lf 15503843527) (lf 134156727763122) (lf 128653464518686)) (node (lf 12416524455) (lf 114363102478534) (lf 3522847) (lf 1876032)) (node (lf 1466419) (lf 51133398278171) (lf 3391835) (lf 16241328242))) (node (node (lf 936845489248256136) (lf 68723839311917) (lf 130307900137643) (lf 86871619387416)) (node (lf 87421510402190) (lf 8560262142083443769480) (lf 66528440393833) (lf 983075)) (node (lf 90068884532266470469812234) (lf 941365585509941392) (lf 3408175) (lf 14362984526)) (node (lf 133053390684339) (lf 68725718605909) (lf 3457383) (lf 133053390684339)))) (node (node (node (lf 1237135) (lf 93696104730989123407757334) (lf 63229100089443) (lf 3424627)) (node (lf 118209782210711) (lf 4362575921) (lf 7584211023) (lf 95667980976156)) (node (lf 10773348927599370633250) (lf 7315497035) (lf 68727732019261) (lf 14362787894)) (node (lf 15906250925) (lf 16443416787) (lf 3440961) (lf 15369715802))) (node (node (lf 5033517067) (lf 66524816023605) (lf 2007269) (lf 3441021)) (node (lf 50031738724379) (lf 1630279) (lf 13577312605488242360368) (lf 10603487262)) (node (lf 100617059377319) (lf 44535523139655) (lf 778303) (lf 15369453626)) (node (lf 1450033) (lf 1549287205720621080) (lf 3359055) (lf 128658296356966))) (node (node (lf 11745353871) (lf 102816351084699) (lf 66527500754985) (lf 9664200720)) (node (lf 990878240020267148) (lf 5973286983) (lf 68727597867123) (lf 10604216350)) (node (lf 15637815465) (lf 113813011087502) (lf 3260709) (lf 16241279040)) (node (lf 32439284424723) (lf 104576584825608357357961242) (lf 3539291) (lf 32439284424723))) (node (node (lf 5570453523) (lf 103916332548268) (lf 129758144315562) (lf 102264782405656)) (node (lf 87421510402190) (lf 50033081278475) (lf 13872496543863466164312) (lf 11677491246)) (node (lf 129205167055019) (lf 12470404363979179180050) (lf 3522863) (lf 126457662455886)) (node (lf 7852204085) (lf 14832853197) (lf 3391851) (lf 7852204085)))) (node (node (node (lf 1630359) (lf 100617327796375) (lf 133606435250403) (lf 3252619)) (node (lf 101715094462613) (lf 614467) (lf 7449960495) (lf 10469531676)) (node (lf 1482925) (lf 14027432139) (lf 14020088513050675347516) (lf 126456051843126)) (node (lf 1433647) (lf 16443482325) (lf 3178821) (lf 133055537627226))) (node (node (lf 112161730035853) (lf 101717107974297) (lf 108203214782563847118798886) (lf 3383707)) (node (lf 50031738707987) (lf 118211393167559) (lf 111830139851395719213367378) (lf 10603724830)) (node (lf 127005875314855) (lf 100949364644900102929465414) (lf 3285391) (lf 133053390143546)) (node (lf 62126769446959) (lf 14564384921) (lf 3244369) (lf 15436054630))) (node (node (lf 1187857) (lf 102816283967642) (lf 1925227) (lf 15369109520)) (node (lf 1302559) (lf 14564270279) (lf 68727597867061) (lf 524323)) (node (lf 1400875) (lf 62127843434513) (lf 3211559) (lf 1753155)) (node (lf 92487031301390908245950482) (lf 121510733439131) (lf 3514795) (lf 92487031301390908245950482))) (node (node (lf 1237015) (lf 4362592303) (lf 68727060930667) (lf 14362542104)) (node (lf 2080579601) (lf 99740291233316286277107722) (lf 8389615731) (lf 11677769774)) (node (lf 1417261) (lf 133605361377491) (lf 3359031) (lf 13825409102)) (node (lf 12148170901) (lf 14832803997) (lf 3539307) (lf 12148170901)))) (node (node (node (lf 11342585993) (lf 101167352037526) (lf 1876069) (lf 3449251)) (node (lf 972861642219094152) (lf 11953940565911115726914) (lf 62129856946281) (lf 10469810204)) (node (lf 1368103) (lf 14832771277) (lf 1007727) (lf 12214796342)) (node (lf 91277957943850287122137102) (lf 119311441649815) (lf 3293509) (lf 15436914790))) (node (node (lf 43433863553039) (lf 1531963) (lf 127558852821158) (lf 3506559)) (node (lf 120409073885339) (lf 14430052551) (lf 134706483585203) (lf 119857371365406)) (node (lf 15503646887) (lf 100949364644899552838074382) (lf 3449251) (lf 13825065024)) (node (lf 62126769446929) (lf 1794139) (lf 3277139) (lf 15704490090))) (node (node (lf 792713258540826760) (lf 68723570860085) (lf 109412288176133265261609002) (lf 133050571571216)) (node (lf 6375596055) (lf 15638077641) (lf 8121147447) (lf 1876003)) (node (lf 32438747488267) (lf 14027448521) (lf 3244331) (lf 15704342595)) (node (lf 133603213615283) (lf 120960977617050) (lf 3342691) (lf 133603213615283))) (node (node (lf 10671562903) (lf 4228341791) (lf 110016382146554406048989228) (lf 126454038577176)) (node (lf 4362313753) (lf 129207314800843) (lf 8255332459) (lf 11677859886)) (node (lf 7315267629) (lf 1744981) (lf 3359035) (lf 1876182)) (node (lf 16443187381) (lf 6376087583) (lf 3375473) (lf 16443187381))))) (node (node (node (node (lf 1237129) (lf 31339772796967) (lf 1777873) (lf 3539313)) (node (lf 118209782161559) (lf 4362592305) (lf 130307430383788) (lf 10201563160)) (node (lf 417827) (lf 1679437) (lf 8255135803) (lf 12214337590)) (node (lf 15906218155) (lf 7852499029) (lf 3350935) (lf 1753208))) (node (node (lf 2885804043) (lf 66524816023607) (lf 1876195) (lf 3375485)) (node (lf 1269787) (lf 1876173) (lf 13577312605488510992464) (lf 133051376877596)) (node (lf 10846928735012546469922) (lf 15906480269) (lf 974911) (lf 14362820666)) (node (lf 96768768688270) (lf 118761685827734) (lf 3162443) (lf 16242221170))) (node (node (lf 96217938927759) (lf 94905178124557991190806554) (lf 66528037642343) (lf 95667175669776)) (node (lf 103914386186381) (lf 15503909063) (lf 1099011914909499570) (lf 10604118046)) (node (lf 15637749927) (lf 936862535504150670) (lf 3178789) (lf 15435874368)) (node (lf 32439284441139) (lf 52232909905995) (lf 3440987) (lf 16241361010))) (node (node (lf 936845489248239752) (lf 68723839311901) (lf 129207851638955) (lf 10200834072)) (node (lf 10671571094) (lf 1663051) (lf 66528440393785) (lf 100067235512366)) (node (lf 102816082665643) (lf 1728595) (lf 3440943) (lf 119860592590926)) (node (lf 1482805) (lf 68725718605853) (lf 3506535) (lf 1482805)))) (node (node (node (lf 1368207) (lf 93696104730988573316399126) (lf 106993846205060452603936802) (lf 3473779)) (node (lf 14429905047) (lf 4362543153) (lf 7584210991) (lf 100066027552796)) (node (lf 1417385) (lf 6241787981) (lf 68727329366109) (lf 119858981978166)) (node (lf 12684992653) (lf 14295916693) (lf 3473729) (lf 126458467762266))) (node (node (lf 95118293082253) (lf 66524816023593) (lf 1892455) (lf 3473789)) (node (lf 50029859659795) (lf 56630151028807) (lf 1990771) (lf 95668115193886)) (node (lf 11745435815) (lf 52232238784587) (lf 14093861976347205419070) (lf 126456320278586)) (node (lf 62125695688749) (lf 14564384981) (lf 3457359) (lf 15435956326))) (node (node (lf 13892837519) (lf 103366643826858) (lf 66528037642313) (lf 113259361976336)) (node (lf 990895282651873428) (lf 5973352521) (lf 66528306159701) (lf 11677319203)) (node (lf 12416524425) (lf 1712209) (lf 3309861) (lf 983104)) (node (lf 63225878470707) (lf 104576584825608357357895706) (lf 3244381) (lf 63225878470707))) (node (node (lf 117108525703317) (lf 103915929829532) (lf 1062978719843958954) (lf 10201071640)) (node (lf 2080612377) (lf 58829979607051) (lf 13872496543863466164280) (lf 113261375242286)) (node (lf 102266259734699) (lf 120410953392339) (lf 3162419) (lf 128656685744206)) (node (lf 7852236853) (lf 14832853149) (lf 3441003) (lf 7852236853)))) (node (node (node (lf 1630375) (lf 101167352135846) (lf 128658297356515) (lf 3375481)) (node (lf 119307280490633) (lf 680003) (lf 7449927759) (lf 113260167282716)) (node (lf 1876141) (lf 14832738507) (lf 14020088513050675216444) (lf 128655075131446)) (node (lf 26941189349415) (lf 14832803989) (lf 3195205) (lf 14630715482))) (node (node (lf 1171471) (lf 101717107875993) (lf 108203214782563847118569510) (lf 3408255)) (node (lf 50031738707979) (lf 127007486189767) (lf 111830139851395719213367346) (lf 10603749406)) (node (lf 12282355879) (lf 100949364581849158054887438) (lf 3293443) (lf 12483231802)) (node (lf 62125695688721) (lf 119311441666201) (lf 3293521) (lf 15704391786))) (node (node (lf 5435957263) (lf 1548349) (lf 61030076801099) (lf 126453501706256)) (node (lf 2080595983) (lf 15638012103) (lf 134705476960436) (lf 13825064995)) (node (lf 32438747504683) (lf 12396576851988690042896) (lf 3309863) (lf 14630469699)) (node (lf 92487031319405306755432466) (lf 121510733373595) (lf 3162467) (lf 92487031319405306755432466))) (node (node (lf 30238247673875) (lf 4362592287) (lf 62129722712141) (lf 119856968712216)) (node (lf 4362330137) (lf 120410416455883) (lf 8389615723) (lf 15369355310)) (node (lf 3288703019) (lf 119861130461395) (lf 3408183) (lf 13825441870)) (node (lf 16443154611) (lf 14832738461) (lf 3244397) (lf 16443154611)))) (node (node (node (lf 13490069641) (lf 100617260679318) (lf 827491) (lf 3473785)) (node (lf 972878684850667668) (lf 1679561) (lf 62129722695761) (lf 15369207836)) (node (lf 30239724216359) (lf 15906513101) (lf 1007711) (lf 12214829110)) (node (lf 91277957943849737030778894) (lf 118211661586583) (lf 3342661) (lf 15704342629))) (node (node (lf 43433863667727) (lf 33539064422427) (lf 1044962122311188646) (lf 3539327)) (node (lf 120409073901723) (lf 15503794375) (lf 133605898215603) (lf 10604027934)) (node (lf 1384489) (lf 114912858300615) (lf 3482023) (lf 1753152)) (node (lf 97318524526737) (lf 52233044189267) (lf 3178841) (lf 16241279088))) (node (node (lf 936828446616682632) (lf 68723570860077) (lf 109412288176133265261412394) (lf 9664659472)) (node (lf 6375596047) (lf 15638143177) (lf 7986896999) (lf 15435874339)) (node (lf 58827831894059) (lf 14027448465) (lf 3309867) (lf 917571)) (node (lf 133603213631667) (lf 120960977551514) (lf 3359079) (lf 133603213631667))) (node (node (lf 100615985504407) (lf 4228309039) (lf 110016824868412175078228012) (lf 128653061865496)) (node (lf 4362313745) (lf 119860593524939) (lf 8255332443) (lf 133052584837166)) (node (lf 7315365933) (lf 5973385299) (lf 3391803) (lf 15436791910)) (node (lf 12685058197) (lf 6375989279) (lf 3408241) (lf 12685058197))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11fa3e5c3750741 0x1baa23fc3110846 0x19323e6c1b7037a 0x1f363e68647036a) (w 0x1f3e245848d0ed9 0x1f4614982990865 0x12f610c84bd0749 0x1f4e08181090869)) (q (w 0xe9a3eac2db0555 0x136c21947d7810a 0x1f6e3e684ac8fb3 0x1f763d7848f0df1) (w 0x1f7424584990df9 0x177e31a85de8fbb 0x18742b347df8b12 0xd223f1c5e30fc3))) (q (q (w 0x1f96025835b86b6 0x9422c8c5410b21 0x187430d47e7814e 0x18023f5c58d0fd3) (w 0x10ea3f6c61b0c3a 0x341d347ef882a 0xaaa3f9c34b0fe3 0x18d42b147f5876e)) (q (w 0x1b9a3fcc6170fef 0x13b23fdc27504e6 0x14ba3fec44709b6 0x13c23ffc5430c66) (w 0x18ca400c53d0c36 0x177c30b48038c6a 0x111c3fe8433100b 0x15f2403c4db0916)))) (q (q (q (w 0x204075457d8c6a 0x202e29f85e49013 0x14bc401c8030c2d 0x136c3fe848b101b) (w 0x204630b84ee901f 0xf6a409c00d0699 0x51c229481585fa 0x20661ba83da902f)) (q (w 0x206e1a583150fa9 0x18cc40ec6350bf9 0x15162a08544903f 0x862410c16d0355) (w 0x1fdc2fe482383be 0x18f631e852e904b 0x209e357816d0d65 0x1ad2414c27b0dd5))) (q (q (w 0x1ca2415c7070502 0x1c12416c5030a0a 0x1dfa417c27104e6 0x20ce3c3883189b6) (w 0x20d63c384dd0e19 0x1c5240dc81b0699 0x1eca41bc4db09ba 0x20de41b871d09c6)) (q (w 0x110441cc151042d 0x111c3ed483b826a 0x20f60af819a8fb7 0x20fe13a82710dd1) (w 0xd2a420c13b0881 0x10543c7484386be 0x211626c84db0f2a 0x151c2b7c6230add))))) (q (q (q (q (w 0x3b2423c10d03aa 0x89c1044849811a 0xe941c984c09097 0x96c148484d86e2) (w 0x21460fe84d6909f 0x214e26a825d0a29 0x21560d884510951 0xb6e16982db074d)) (q (w 0x13cc42bc7ed0951 0x124442cc475088e 0x95c3f3485b89b6 0x166630a85988fcf) (w 0xfa61f4829d0b9e 0x1c322e7c1390879 0x2176073807f0102 0x16ba42fc5430c4d))) (q (q (w 0x17542d845af8c0a 0x15e22b5c56b0b63 0x18ac2c5453d8a7a 0x9e435948618c52) (w 0x219631a85c290c7 0x219e39484f90e71 0x189a434c62b0afd 0x14e42cf486b90ca)) (q (w 0x21be2a8829d10db 0x14ba438c2c10689 0xec43fa48738c72 0x1fd61fd87788763) (w 0xaaa43ac53f0ad1 0x1d1439e887786b2 0x1d941ff86ba90f3 0x15d631a857490f7)))) (q (q (q (w 0x1c2a43ec1c50485 0x1ad243fc77509ba 0x18ea440c27104fa 0x14bc2b488838c0a) (w 0x15b2442c19d0ad3 0x89c3c3456d8a82 0x18a2443c73f0e1a 0x13d428b48898c56)) (q (w 0x75c29a85709117 0x1df408d45358a9a 0x22362ca829c8a9b 0x1b2a447c7ab0235) (w 0x1ae2448c6b109ba 0x1542449c6c7091a 0x1ac229cc10d0a72 0x10b4261455184e6))) (q (q (w 0x69244bc427112b 0x9fc375489982da 0x22760b6846c9137 0x227e38384dd0e9d) (w 0x16b2450c41508d5 0x18ac2e248a38c6a 0x15e63f085788b8b 0x20b439885070f21)) (q (w 0x1abc13e86e88fc3 0xa0c13d86b2905b 0xffc357482d905a 0xff43bc48a58dde) (w 0x122436248a78d76 0x4e40d548a98d8e 0x1ae424986c49157 0x96c12c86aa915b)))))) (q (q (q (q (q (w 0x22be223874a84b3 0x99c38148b18e9e 0x9d435748b38d1a 0xa0c37548b58d6a) (w 0x1e5a45ac8b504ee 0x10da45bc6cb07fa 0xffc3ba48b9888e 0x103436248bb8d96)) (q (w 0x7d403948bd8d92 0xfce1f980cc83eb 0x22fe213842d0981 0x12b4460c53f0c05) (w 0x1edc24a86fc9187 0x123c24486fa918b 0x18d42f548c5918a 0xd2a464c617118f))) (q (q (w 0x209425448cb858a 0x183630e860c919b 0x1822467c8c909dd 0x234e2c488d18c6a) (w 0xd2a46ac0bf01cd 0x45411c48d78586 0xb0c00c48d9821e 0x2376463862691b7)) (q (w 0x15da46fc8d10bf9 0x18222bbc60b0c56 0x185c279485f90be 0x238e05f80e891c3) (w 0x23960f881f904a1 0x144c473c8890c31 0x188c29848e989de 0x434001854711d7)))) (q (q (q (w 0x2fc020865291db 0x23c626686ca91df 0x182a479c25704a1 0x234430b460b8c56) (w 0x12dc2bb820a91eb 0x1b322bbc52d0a3e 0x14c400148f191e2 0x2ec07445318a66)) (q (w 0x150c2f5845c8a67 0x23de44485fe8bd7 0x5ca47cc4cd0971 0x18ac2b248fb8302) (w 0x89c342457f8afe 0x89c37548fd844a 0x73c12348ff8dce 0x1612480c52d0a3e))) (q (q (w 0x240648085418a82 0x1062481c08b01d5 0x96c39e4419884e 0x241e2be8626920b) (w 0xd32484c04f01d5 0x111c279490b85fa 0x16b640e85ac921b 0x6a229fc53f0b1d)) (q (w 0x14fc301481d802e 0x180e11386b48a7f 0x17c2466c8cd0335 0x24462c1890f8c0a) (w 0x17b2489c45f048a 0x244422e45ed8c56 0x15041204911848a 0x2096412819a922b))))) (q (q (q (q (w 0xdb42ca86230b71 0x188c2d345b9853a 0xbc614e82f10b2a 0x13ca2d3c4cd0eed) (w 0x6cc32d4917888a 0x6540da89198dfa 0x24663e689189237 0x1462486c5251219)) (q (w 0x8ac3a7491d88ea 0xad41d782aa923f 0xe9a490c3a9074a 0x206a491c3b3056a) (w 0xe9c1d48389001e 0x1d14009873f002e 0x1d041ec80ec924b 0x249e1ff83fb0d6a))) (q (q (w 0xea449389250e79 0x1cfc0078013002e 0x249e07586b4924b 0xcac1a382db10f1) (w 0xea41c4800f124a 0x4c39f8017074e 0x1cf41ff8926924b 0x3c00989251253)) (q (w 0x24ae23a84aa924b 0x39a496c61d0bc5 0xb041a6492f811a 0x1cf41ae88789263) (w 0x24d61f683de9267 0xf6a49bc3ed0555 0x5c1d4493987da 0xe44155493b8026)))) (q (q (q (w 0x24fe027873c927b 0xd2a4a0c017074d 0xe9a4a1c73d1266 0xff44934945875e) (w 0xea439f49278e82 0xebc1d982aa928f 0x8ac10e87069293 0xb0c1d4494b8442)) (q (w 0xbdc490873e929b 0x249e3a2892707b2 0x24a24a7c3d90749 0x39435a4927924e) (w 0x254649383ff1253 0xaac1d382e111b5 0xbdc3a2836f0586 0xbdc49287451242))) (q (q (w 0xb8639f89510e7a 0xb843a083fd1251 0x23d427842e1924e 0xe8e4a483a2924f) (w 0x1d041fe804f0d69 0x1cfc1d3894905ee 0xd0e17083430e8a 0x39a494c10f0475)) (q (w 0xffc35a83a907b2 0x1cf439f83fb0e82 0xb8617080110686 0xd0e2a186090969) (w 0x57c239846d0e91 0x9840cd851502aa 0x158c31486eb0f9a 0x10402687210d26))))))) (q (q (q (q (q (q (w 0x2ec2a1853b006e 0x185c30c80eb017e 0x13341ff84f10d6a 0x252c3a587510e7a) (w 0x1d3c20383df068a 0xe9c1d583b50cde 0x149428f83750e9a 0xb84492852d0a52)) (q (w 0xd3229dc73f0752 0xfec39e82e1127e 0x14ec3a083fd0d6a 0x158e1c582aa8a77) (w 0x1d1418e83a905b6 0xb8439e83450a76 0x24961ea80e68c13 0x1ad43a083ed0746))) (q (q (w 0x1d1430483ff07f6 0xf6a1d1c73f0a76 0xe64204453b85c2 0x1cfc1d187410a76) (w 0x18261f589368a77 0x1d1439f82bd0a76 0xd2229dc7410746 0x1cf41fe86b5127e)) (q (w 0xb86170853b07f6 0x24421a0c34101d5 0x14ee29685290a3e 0xe8c488c01101d5) (w 0xd641b789208747 0xffc3a0873d1266 0xe8c35a873f07fa 0x1ad2170c2e10e8a)))) (q (q (q (w 0x10343a443a38116 0xd1a49bc7471267 0xebc4a4887905ee 0x3400a83a10766) (w 0xe8243cc73d0e8a 0xffc43c4951867e 0x21e6170808b0d6a 0x1ad400683ff1285)) (q (w 0x21e41cf836f0116 0xff41d1487985c2 0xb8617088790e82 0x1cfa1d1c90f08bd) (w 0xd7443b42e185c2 0x1dac1fd878c90ef 0x150c313851890f3 0xc47585948a87))) (q (q (w 0x73447648eb853a 0xfec3cb41cd838e 0xfec38549438eea 0xfec33b49538e1e) (w 0x102c26149558ce6 0x25660ef821e92af 0x9523fac7f50ec9 0x21bc086495b83be)) (q (w 0x1b9c112866890df 0x894092867c92bb 0x14b4105820f12ba 0x109c20b420f8a4a) (w 0x25761ba83a4882f 0x13023ebc3b10fad 0xbf41a2495f872a 0x14d629a810c92c3))))) (q (q (q (q (w 0x258e1f0831707b9 0x13c24b2c1df0991 0x13344b3c52f1006 0x171431b496989b2) (w 0x23aa4b5c52f0796 0x1102174c2e905da 0xf6a176c2dd05a6 0x2fc12848eb8602)) (q (w 0x25be3fd852e92db 0x150e1e585430b85 0x2fc1f0846704a9 0x122423a845a8b87) (w 0x16642da497189ee 0xb3c1bf8357053a 0xeec1dc82aa8b33 0xbac05483ce8773))) (q (q (w 0x18142e449738a06 0x80412745f18be2 0xdbc17f460583ee 0x3c433149758556) (w 0x1403149778c82 0xb041d4497980ce 0x19a411884f292f7 0x25fe02480ea92fb)) (q (w 0x12a21adc2f706b5 0x43422589818376 0xa742ce85d30a9e 0x14641c281ef04ca) (w 0x260e2fe86270a26 0x3a24c2c1df0985 0x11444c049878172 0x1bfc1ba86f29303)))) (q (q (q (w 0x13124c4c4f509f2 0x2636265898b838a 0x8724c7c6370a5d 0x18da4c8c133046e) (w 0x14bc314c6290c56 0xa7231bc5130c57 0x27c334459f8b3e 0x265631385149327)) (q (w 0x10f24cbc2810dcd 0x3aa4ccc43b002e 0x220c2f2499b811a 0x111c3ec85e58a5e) (w 0x19a2441c6fd0fba 0x23fc277499d810e 0x13ca4cfc6350c2e 0x1f7422387d9100a))) (q (q (w 0x1462402c6f90dfa 0x150431f49a190c2 0x269629782471347 0x269e3fe87ed094d) (w 0x18fc2bdc5930af5 0xe924d4c52f0416 0x25224d5c3a1002a 0x26b64d582a50dee)) (q (w 0x26be1a480110689 0x204a4d6c9ad0de1 0x1452409c94d0586 0x1bc2314c52f0c52) (w 0x93c37449b19356 0x26d61d583a09367 0x135a4dbc0150439 0x14bc13c86e90c0a)))))) (q (q (q (q (q (w 0x26e637b86e709c6 0x13cc1d583a50de1 0x18cc03a86350c2e 0x23fc3fd896f1352) (w 0x111c26d86e70dd6 0x29c068868c92df 0x161428c824307ce 0x18fc31a85930c4e)) (q (w 0x9c412d852f0c66 0x77c37486eb04da 0x1c0426d896f03b6 0x1be437e8327038a) (w 0xfec38184f90fba 0xc7c24089af0dde 0x1bdc15583190646 0x18ca2c2c473135a))) (q (q (w 0x136c26589b9133e 0x20343fe4593888e 0x25be0098218901b 0x21442c9899f842e) (w 0x131426484630e02 0x26bc37783fb0b0a 0x1be437e831f0632 0xaac38184f90fba)) (q (w 0x1bca231c6f7135a 0xc8c18c846307b6 0x118e37b89ad0556 0x130426481f709ad) (w 0x118c2c9c4150b0b 0x26ca231c6f7135a 0x1bc24d9c25704b6 0x26ee15589b986e2)))) (q (q (q (w 0x14ba4dec3750de1 0x104075481f903e 0x12a445a87cd137f 0x187431c86010a5e) (w 0x1bac11884f30c36 0xeac1cd83b50cd2 0x26bc37783fb0812 0x136c1ba89890de6)) (q (w 0x1be437e84470fba 0x175c31185948c37 0x186c3784595853a 0xc64191831f0e06) (w 0x26ec380846308e6 0x1f62231c4630dee 0xb1c21d461b888e 0x270609a843c9313))) (q (q (w 0x26224e1c2c10de1 0x10544c449c588a6 0x51c16384429313 0x1bdc37889c51312) (w 0x118e2318989882a 0x110a4e2c4451331 0x102240bc43b102e 0xbe440949c7863e)) (q (w 0x272617c89ae9027 0x273615589cb90ee 0x1bcc49cc2fb1271 0x274605983ce939f) (w 0x131404788510431 0xa72416c82d03be 0x8c4334459d8b3a 0x13e41fe852e93a7))))) (q (q (q (q (w 0x275440184f293ab 0x1302401c2810456 0x1f6426589d78816 0x187430b85e30ffa) (w 0x111c31986390c6a 0x200c41686e693b3 0x20b638086f70d5e 0x1b9c046893b0439)) (q (w 0x14bc110822b105a 0x136c3ee89d9100a 0x1be437e8701088e 0x13e437b85850816) (w 0xa744368558900b 0x10d42698233024e 0x185c2f187fd09e6 0x18cc31c86350c3a))) (q (q (w 0x1abc416880313aa 0x136c37a86cf0dda 0x16142058701088e 0xabc1d4808b0dee) (w 0x1f741fd8805055a 0x19a44e786f90dfa 0x1bbc4d583ab076a 0x1bdc15583071026)) (q (w 0x26fa119c7030de2 0x17542e545598116 0x17564d1852e8b97 0x178e37e87dd1019) (w 0x187637c84db1105 0x178e37c84db0bc5 0x1a32319c3af1355 0x77c3fd463581fa)))) (q (q (q (w 0xbfc2344639907e 0x17562ea82429007 0x201645a808d0ff5 0x1be437e87dd0c35) (w 0x204e4cb86ae901b 0x1bac47f82311339 0x22d405f883e905b 0x8ce4d6823290db)) (q (w 0x26c2441c0a70799 0xe821c9c4c10726 0x268e37889978582 0x2142119c9890465) (w 0x10b426b4851885a 0x114e214845289af 0x120a243c42b090d 0x10ac24244838856))) (q (q (w 0x58e0828162890b 0xaca429c4fb10a5 0xa5417a42b38526 0xbce14a82f285eb) (w 0x75a0b2c10502c9 0x41c0ea41d7820e 0x74e08381d283ab 0x11f2093c103024d)) (q (w 0xa5c1b6447d8846 0x586082816086db 0x4a2095c1030255 0xa4c15841038206) (w 0xac608484108253 0x104a207c109081d 0x20c4c844118212 0x213e138884e8827)))))))) (q (q (q (q (q (q (q (w 0x211a425c2731095 0x8c44a54847820e 0x15de27085769297 0x1f6a2ccc2970b31) (w 0xa5417447db8916 0x150e27c854285d3 0x432001c5370005 0x152408645378a8e)) (q (w 0x15262a5810c8a8f 0xa72086c54f0219 0x166c14e454b8b2e 0x10062e88400853b) (w 0x14ba2a7c63f0a5d 0x188c2eb452f8c76 0x154e31185528b2f 0x16ea2adc6230ab5))) (q (q (w 0x18942a3459b8c4a 0x152e312854a8a8f 0x17622a4c6150a91 0x17ec14e45bb8bf6) (w 0x168e2e985a2853b 0x16da2d4c5d30b51 0x174c00145b78ba6 0x16762e9859c8007)) (q (w 0xac22b0c5870ac1 0xa6420742b18532 0x104614c8410881f 0x103a158c41f0561) (w 0x107c208440f883e 0x106e213841a8823 0x212a2c3c48f10a9 0x122c4c145d189ba)))) (q (q (q (w 0x8cc37b89ba8ba7 0x176600780ea8baf 0x1fec3788805043e 0x17ee37588b50c72) (w 0xd6417c804f0691 0xfec1fe86ef0d5e 0xd3c1b087da8c2b 0x11a418b84088c47)) (q (w 0x2ac1744625897e 0xfdc1e583cd0d1a 0x102436786f507c6 0x20b427984ef070a) (w 0x187415682af074e 0xd9c31284c30816 0x1fa44c785c5088e 0x14bc460862310e6))) (q (q (w 0x17ec27c87dd09b6 0x2ae37c86fd0c2a 0x18ee1d583b512f9 0x187431fc2ad0689) (w 0x130c377840b05f2 0x1fa431d86250156 0x188c375844710e6 0x136c37e852f1182)) (q (w 0x17ec3ee84f90df2 0x12f447f40ab8c2a 0x132c42884ef105a 0x21cc3f4863b0156) (w 0x1c0427c844709b6 0x1be437587030dfa 0x118c3ee85fb054a 0x1bc42eb82330c2a))))) (q (q (q (q (w 0x2ae11989bd0de6 0xdda25ec13d03c1 0x262405545d7858e 0x145414484ee8157) (w 0x230444486170952 0x1856297898f0ffe 0x1b9c310857b041d 0x20b4046808109de)) (q (w 0xff442686af00ea 0x11d426d86150de2 0x7142658639088e 0x1bac38186fd0e02) (w 0x124420b84c90982 0x140c37b82ab0df2 0x26e405586fb0de6 0x1452107c6f70556))) (q (q (w 0xe4a30ec243120e 0x1bdc155820f06e6 0x5c2107c0ab082e 0x5c612a82510306) (w 0xd2a1c9c81f0955 0x47410e4625809e 0x10dc11088ff105a 0x167c16782cb09e6)) (q (w 0x6e40dd853906ee 0x135426984a70952 0x18542fe86171016 0x1bb437a87ff0a5e) (w 0x136c22386eb0d9e 0xd6402788d6886f 0x1bc41fe86ef0d5e 0x11d42fd843707f6)))) (q (q (q (w 0x1c0c37e87010b0a 0x105c37b86f30a06 0x2ac37d86f90922 0x10de1078307054a) (w 0x21b431c8171107d 0x18e60dd810c8bf7 0x161231dc2f7135d 0x83c1528437137a)) (q (w 0x83e05584170dee 0x257a21bc0b9019d 0xe34264484b8716 0x29c074438d8986) (w 0x21561818344909b 0x14ba436c3af0de1 0x1bf44628971121e 0x23ac37948d78df6))) (q (q (w 0x1bbc37883fb06e2 0x146446e8970920f 0x1bcc459840b05d6 0xf8c1f583f51096) (w 0x257e381847509ee 0xcd44bec34f0811 0x1bf44b885f30b62 0x17ce37d8703118a)) (q (w 0x1b9c22282150879 0x71403a89a90c2a 0x2cc12d861c9307 0x259404686e90d5e) (w 0x132c4c184dd0dce 0x102c1c684c1038a 0xab4402882d0be6 0xbac37883a1074a)))))) (q (q (q (q (q (w 0x1c0446288eb0de6 0x257c381847509ee 0xaac37586fd0dde 0x2ac37d820f0dee) (w 0x1bdc15589b910da 0xd7c3e684aa8be7 0x99429c461d869e 0x262643689a29307)) (q (w 0xaac10785f31372 0x257c48345f38dee 0x26e44c486fb0dde 0x2ac37586fd0be6) (w 0x17ce37b82ab041e 0x2b428c886b079d 0x205a483c26107ce 0x16c42058335055a))) (q (q (w 0x124c37b863d11ae 0x113c437495f8df6 0x17144c7498988a2 0x268e1b389d69323) (w 0x116c156840b102d 0x17f445188c7066a 0xd3c1b087cd0956 0x231c205845a9147)) (q (w 0x14641b386270b0a 0xf8c1fb88b30a86 0x102428182a50dee 0x1bac37e84751146) (w 0x83c37b849305d6 0x2ac37d85030be6 0xc5c43886f09147 0x1bbc1ac840906b2)))) (q (q (q (w 0x228e2f9820f1146 0x1bba47bc8f70a29 0x26b617382eb10e2 0xf424dcc08b01cd) (w 0x102c1b389710be2 0xb1c04588170752 0x140c37b89b9014e 0x83c20389ad0dfa)) (q (w 0x1aba2f8c0ab0df6 0x19a42f889ad81ee 0x228c37586f1076a 0x228e1b384c48be3) (w 0x255a2f8c5f10e05 0x17ec3754957838a 0x11d41c945fb8156 0x1a3405d86ae8727))) (q (q (w 0xe924ddc0fd01ee 0x26ec33483b5010e 0x102c46b84dd0dce 0x258c1ed858505ce) (w 0x1c0c27b86f106ea 0x1bec37b87010dd6 0x17ec1f682a50156 0x2ae2f985f10de6)) (q (w 0xf6a2f8c38710dd 0xb0431245fb862a 0xff437786af06b2 0x189637986f107f6) (w 0x22c46bc2c70751 0xdd41ed82f7114a 0x2ac31283ed0de2 0xba2055c20f0be6))))) (q (q (q (q (w 0xf341e7820f86d6 0xcd2174c3fb09fe 0xe444d8436b855a 0x17ce37b82ab0716) (w 0x189630885cb0799 0x200a4d8c49d09dd 0x12d4289840b08e6 0x171c432860d0c4e)) (q (w 0x1baa2e3c4ff079a 0xbac2a149bd81fe 0x8ac27749cf88ea 0x2e404480e693ab) (w 0x1bac41f88b50ff6 0xd9c05385c693af 0x22d440283a501ce 0x99c28b86270ffe))) (q (q (w 0x171e27f83bd07ce 0xd9c1e1836b0741 0x61c4d9851486d7 0x102c4018473090e) (w 0xef425c84b5038a 0x13ba4d9c70309fe 0x98c13284791312 0xe944458513105a)) (q (w 0x16c44d9836706d6 0x18f430b86270c16 0x1a344eb87ff131e 0x1bd4377848d0b8e) (w 0xaac1be86cf0dda 0x1bf427f84d90dee 0x1bfc38184cd0dd6 0x17cc204834f0156)))) (q (q (q (w 0x20141a083a686d7 0x61c2434341916a 0x11a44d9c4710b8f 0x265c19f841913af) (w 0x8c44c9433f8742 0x264e3758221105a 0x95c37484370d5d 0x10de148884f01f2)) (q (w 0x1f7420582c1102d 0x162446887ff096a 0xd9c1c78993086e 0xd0407f868d067e) (w 0xdac1af86470f9a 0x17cc37b82ab0812 0x1bc437e84ff09b2 0x1bfc38184cd0dd6))) (q (q (w 0xd9219fc7010156 0x20141a080eb0082 0x257a1a0c6eb116a 0x1be4377836585d6) (w 0x18542fe84470c3a 0xd3c37883410ffe 0x13fc26c85f30812 0x1bfc26686eb118a)) (q (w 0x1c0c23a87010156 0x21b419f86fb0dfa 0x17e219fc6f70556 0xf7a1a0c47d0b3a) (w 0x23244b8436b85fa 0x10de266840d0ffa 0x26ba23ec36f1355 0x11d431445f387b2))))))) (q (q (q (q (q (q (w 0x1bc22fcc6fb118a 0x1bdc155847d88fa 0xaac436833f0de6 0x13c481433f8dee) (w 0xfec1fe86ef0d5e 0x11f623e86f30de2 0x11f230ec08901d5 0x1bdc155833f10da)) (q (w 0x11ec23c886e867f 0x18a640f84a688fb 0x275a402c475094d 0xf9c1e6486d85fa) (w 0x1c406940a98152 0x257e00883a89193 0x46a4c9c3e50b39 0xbac4b549d78dee))) (q (q (w 0x47421e496b8926 0x276e04083a493b3 0xe9a4eec3670795 0x55445049119222) (w 0x12b40a084ee93bf 0x11d428949e188a2 0xab41b383a093c7 0xdec1d049e58796)) (q (w 0x27a604083a693cf 0x11a2159c2b30669 0x1b41b649eb882a 0x27b646884b7096a) (w 0xcec19a802905e9 0xbd604788d68053 0xc4e189830b08b5 0xe824f7c3751355)))) (q (q (q (w 0xa8411949f18576 0x278a119c6f70b26 0xa7c24349e3899a 0x27ac2388463030e) (w 0xb5c21e4187882a 0xc5c40144638886 0xe9a4f9c41513d6 0x7cc0f149f5858e)) (q (w 0x27de12a825303c7 0xaaa4fcc2bd074d 0x71410549fb857a 0xa941bc893893fb) (w 0x1314053887c93ff 0x8bc427487d87ba 0x12842774a018376 0x28161b385849407))) (q (q (w 0x8cc4eec2e713b9 0x102c5024187830e 0x274e4e989688467 0x26f632389bd0d19) (w 0x12ac3f784750df5 0xb4c3ed87cd0df2 0x2ac1a7836305ba 0x281e0dd8290940b)) (q (w 0x1354269847d045e 0x25c2504c5190a2e 0x17b4175896b0466 0x121a119c48d131e) (w 0xb742044a0b82d6 0x20c0514a0d85be 0x19247fc22111fe 0x3cc0d686af0082))))) (q (q (q (q (w 0x19a401188ff0522 0x100c0558635137a 0xfbc459868d080a 0x282c23446358dd6) (w 0x11e425348ff88e2 0x271c23449bd86a2 0x12d4334840b076a 0x24e41ef83671376)) (q (w 0x21cc30684cd05f6 0x12d24ddc4f509b2 0x1be41b3843b0816 0xd8c16987db0742) (w 0x25245068409069e 0x183446089bb067e 0x1bf424688730a5e 0x136437586f10dee))) (q (q (w 0x1c0c37f84cd09ea 0xed44e949bb8e02 0xaca4e3c4f50756 0x2f42d183df05ce) (w 0x113c1a786e9021a 0x994131844708a2 0x1854204825b1166 0x271c37e84750a2a)) (q (w 0x263c31e88890b62 0x1bd44dd86fb0926 0x136437586f10d9e 0x1c0c37f84cd09ea) (w 0x123437e42b38e02 0x22cc44586270ffe 0x1bac15983e307de 0x1bfc26684f509b2)))) (q (q (q (w 0xba2159c7010e06 0x12d41b483c90786 0x12b42058335089e 0x279c3e68469055a) (w 0xa941b0831f062a 0x1bfc26c86cf0dea 0xba61a7848d0de6 0xb4e15082d313cd)) (q (w 0xba437c83650df5 0xd3c169833f0c46 0x17142d888c10812 0x18f429789c70c1a) (w 0x1bf42468873131e 0x13d426c86eb0de2 0x1c0438186ff099a 0x279a169c2b30de6))) (q (q (w 0x200a174c2a10576 0xfdc19f82e90832 0x144c37d88b308e6 0x271c44489e31116) (w 0xf8c37e848d131e 0x13d426682b305a6 0x1c0419586ff09b2 0xace37586f10e06)) (q (w 0x1374080899d0dcd 0xb6c2fe86470ffe 0x2ac3758a0506c6 0x1bf427c848d0812) (w 0x1c0c38089ef0de6 0x1bc415980ab0766 0x17a42c8863485a7 0xab415d840b101a)))))) (q (q (q (q (q (w 0x1bdc1ba87cb0b0a 0x2ac1d982a10e02 0x13bc28885d285b7 0x26f44fc882d09e6) (w 0x28240c386f9088e 0x171444488c10df6 0x1ffc11985910fd2 0x153c439898f0a5e)) (q (w 0x1b3c37686f50dee 0xa841f182c90dd6 0x123416d86f309f2 0x2ac1d987010dfa) (w 0x1c0c37882b305a6 0x2344d68668830f 0x1b9c15d83a7010e 0x61c26d84dd0df2))) (q (q (w 0x2ac1d986eb0e02 0x12d20c3c6f10566 0xecc3784233881e 0xb4e0ef82168567) (w 0x171a16dc1550481 0xd9623484710646 0xf0e2a4855d02c5 0xe9a1e4c08b13e9)) (q (w 0x171e15e85a38116 0x87c10e81f103c9 0x224311c13d0ba7 0x11c4240816e8c6b) (w 0x23c4fa46e988d2 0xe4418e87d4901b 0x20b61bc83da8fab 0x58629b855b02c1)))) (q (q (q (w 0x2676439860d0969 0xcfa4d6c1630489 0x83a4ddc2a1054a 0xe6c10c420f86d2) (w 0x28162ca82b093a7 0x942505c31d0555 0x16542084a0d83be 0x283e0ef899e8b2b)) (q (w 0x284620885970a6d 0x20b231fc2e70c7d 0x20b64368365054a 0x1fca509c2c10875) (w 0x4c22147f38586 0x20b617e882c942b 0x279a50bc7f30de1 0x26ba4f3c2a1056a))) (q (q (w 0x17cc1ef4a1985fa 0x222a2f9c2fd102a 0x16840944a1b899a 0x2141d2454b8a96) (w 0x6e40dd85388b43 0x11340918434943b 0x81e10384ee889b 0x24f250fc1e9108d)) (q (w 0xae41a54a21862e 0x28961cc83449447 0x21c2513c2f90689 0x1fc10c4a298606) (w 0x158e18b85629457 0xdea516c1c50985 0xb7c40b4a2f8712 0xec44f44a318876))))) (q (q (q (q (w 0x270e4e1884293d3 0x210c1ad82d5067d 0x13344e185e286b7 0x210c16a80ab0dfe) (w 0xeac38081870dde 0xed437849c389f2 0x12435780f70cd2 0x21dc20486eb1386)) (q (w 0x61c37786f71376 0x1bcc022835a9387 0x26ec43b84091386 0x1c0c37b81870dde) (w 0x14442cc85e286b7 0x12a450483cb08f2 0x17f431385cb095a 0x1ffc31e81ad0b12))) (q (q (w 0x1f744188065088e 0xad416c82e70df2 0x1bd44218349056e 0x26ec43b86cf0dda) (w 0x15437b81870dde 0xb2438086fd0dd6 0xcfc379804509f2 0xd6c1f183f707de)) (q (w 0x15638181870dde 0x271c43882f91189 0x1bbc4dd88771292 0x1c0437586f7030e) (w 0xeac2f1835b8de2 0x166638084cd09f2 0xfdc19f89e70de1 0x21dc25785990812)))) (q (q (q (w 0x1bdc0c386ef1376 0x40433445998de6 0x285c05583bb8776 0x166437f86470dd6) (w 0x26ec43b80550e06 0x16660c386ef0dee 0x111c37c835b0811 0x21dc26c84cd0c2a)) (q (w 0x1bdc0c386ef1376 0x13dc46287010dd6 0x178e37e86fb08ea 0x1bfc05583bb0811) (w 0x16641f785f30bc6 0x21dc02a86470dd6 0x1bdc0c386ef1376 0xd6c3ee40558e06))) (q (q (w 0x1c0426c84f50ffe 0xf9c28b8627142e 0x1bbc4dd88770de6 0x13d434686f7030e) (w 0x133402a86eb1166 0x1bf21adc7030e02 0xadc20c43bb8bf2 0xfb41a28365067e)) (q (w 0xd6c1dd85f305fa 0x1c0445984d9099a 0x21dc25784f50dd6 0x1bdc0c386ef1376) (w 0x2aa1adc0550e06 0xace1ad86ff0566 0x26ec43b83f90811 0xa7c37b81870dde))))))))) (q (q (q (q (q (q (q (q (w 0x1541ad86ff0156 0xad43e540558566 0xacc02a86f10777 0x1bbc1ad86ff0156) (w 0x71410b4055830e 0xace2a08244830f 0x3aa0e8c1d10a61 0x534229435b80fe)) (q (w 0x134c23e459985be 0xc6c01945e389aa 0x17ce05683cc8067 0x105a2fcc415102d) (w 0x1b3e0b681a90276 0xe9a376c08b01d9 0x1f407546f58586 0x66a37dc0410df3))) (q (q (w 0xed41d346fd82aa 0x3ac008870d0e07 0x8c438e48b380fa 0x19ac0808648918b) (w 0x22ce38388b30082 0x9524ddc00d01cd 0x22c38649c382da 0xe9c1c4881a938f)) (q (w 0x3aa50bc94d0586 0x11f2459c8b3138e 0x24aa4e3c44f08a2 0x13dc48e492b8912) (w 0x274628389d0923b 0x2be05780b10005 0x28ce1fb83f50555 0x1ac23f2c2f90fc9)))) (q (q (q (w 0x10c0d44a3581f2 0x28e60b68252946f 0xdda51dc41908e1 0x23ec0d54a3d8712) (w 0x22cc35848fb8352 0x192451a8706947f 0x1ac407b87068c93 0x2906029834a946b)) (q (w 0x11c4235831905fd 0x1f7e3ef84349487 0x17a522c7130235 0x12c0d44a478016) (w 0x27ac20a89b29493 0x268e4d189709367 0x27ae0d3800f0349 0x292e1618045068d))) (q (q (w 0x293616180450695 0xe46155839107b9 0x12da527c11d0339 0x237c2534a51839e) (w 0x294e00983a691bf 0x12a421a819708b9 0x14a4460880b121e 0x66a52ac51f0a4a)) (q (w 0x57c4124a578ada 0x1441a648259256 0x296e51783a694b3 0xf841ef838b1415) (w 0x5ce08781729417 0xdd426081f70991 0xe464b1839083ef 0x1c9a52ec1390439))))) (q (q (q (q (w 0x297e12b825b04a2 0x6624bfc39d12fd 0x230c3074a6182be 0x25341c483a68c1f) (w 0x13c30e48c38586 0x2996160844294c7 0x12d2533c2bb0555 0x23dc2544a69881a)) (q (w 0x156e2ad853694d7 0x822149c2930a95 0x284c3ce454b839e 0x206a536c4270852) (w 0x23b2537c3890732 0x121a14cc299083e 0x3c2e9441f8322 0x3c008844291db))) (q (q (w 0x29ce00a844294e3 0x61a53ac08901d9 0x15040cc8241023a 0x22410e41878ada) (w 0x239e473851494ef 0x9e40e3825d0481 0x232e02788ca94f3 0x1e6253dc089114d)) (q (w 0x29a253ec795099a 0x12da534c51f0a4a 0x147c2928a7f881a 0x11ac18c84709503) (w 0x23360da88cc8633 0x2a0e01e803f0c89 0x2a0c35c80390c9d 0x2a161aa84ac9507)))) (q (q (q (w 0x1fee3fd889b0e0d 0x226e141827f0d61 0x94a49ac2fb1269 0x107e18c846b083e) (w 0x96c48ac9150a9d 0x1e9c08d4a8789f6 0x2a2e02680ea9513 0x218c3584a8d80fa)) (q (w 0xa0413e870490c7 0x204e44d8812951f 0x27aa431ca8f10c5 0x226e360811b02ce) (w 0x154641582770aa1 0x8dc11a889b1169 0x20ae2a888810d66 0xf54547c38b06f5))) (q (q (w 0x4438186ba9523 0x60409b80830356 0x20ae45a85511056 0x20ac549c6c10235) (w 0x20ae2a88237046a 0x13ba54ac5970821 0x149c29088e791ce 0x2a660b3811a952f)) (q (w 0x11ac4994a9b8e8a 0x27ac20c818d096e 0x111c277861711a2 0x7142938521085e) (w 0x77c3a687450236 0x183a499ca9b049e 0x11041aa84b7088a 0x44326873d0816)))))) (q (q (q (q (q (w 0x6b40df805114e2 0x2a763a2811a8c1f 0x1d1c4f5860f0355 0x1d34266874b1266) (w 0x93c0e281df0422 0x88429585270a42 0x22043908a9b0e9e 0x8d411b8a9d116a)) (q (w 0x20ac13b87510aa2 0x11d42238a968c1f 0x130c1c688509267 0x183c0c489ea90a3) (w 0x9dc3908a9b153a 0x154411a82371056 0x6a2307c881116a 0x1be4307482b809a))) (q (q (w 0x1be630787fb009a 0x1892440c07f01cd 0x1d0434984b907ce 0x256405f80b90e9a) (w 0x29c29685270a42 0xd6e1ad860e8c4b 0x1fea414c8290e41 0xd9c4a3435b86b6)) (q (w 0x87c0e286250022 0x25643a684cd01ce 0x183c1ad800f0e9e 0x1bac13d87210ff6) (w 0x1896073860e86b7 0x183a4a3c4150885 0x1f41ad8a97951a 0x7e4127435b8c1e)))) (q (q (q (w 0x5240a281a49537 0xd6e1ad8750953f 0x1892010c0210139 0x2a6a312c60f00fa) (w 0x5140d14a9b83e2 0x4dc0d54aa18292 0x10407f86469547 0x183c41f80b90d1a)) (q (w 0x2a5c1ad82750c4a 0x183c37c807f01d6 0x183e1ba80c286b7 0x87a312c83f1051) (w 0x189411d813703e2 0x20ac31241f186b6 0x2340f88149028a 0x1c8413c870683e3))) (q (q (w 0x13448146f9905e 0x14e42ee82b09053 0x20fe17583349057 0xc020f8c1f10df1) (w 0x87a37cc3e112c6 0x2345454a97826e 0x2a7413a89d69517 0x1fec04685d893af)) (q (w 0x296c4af4aa59052 0x2a9e05f8a5b8022 0x234552895901ce 0x3ac0f888290ff6) (w 0x7c641487fb011a 0x12e2552c0bf04a5 0x440764aa991a2 0x169c3b940ed8116))))) (q (q (q (q (w 0x19419080348b4f 0x5140d4432180ba 0x1cfc139870c9557 0x290e0b68a42955b) (w 0x2abe54e82731489 0x2ac634782730d25 0x2ace3fd88290e19 0x20a455982730e7d)) (q (w 0x132c4514ab38ff6 0x1c3c13987409147 0xa7c15083f8956b 0x2ae623a86c4956f) (w 0x6a2559cab30aa1 0x2af65388abb8276 0x2a4c097c12f146d 0x10c0d34abf82ce))) (q (q (w 0xd8c1554abf957e 0x4c0d44ac186c2 0x45444d4ac3801a 0x12b2562c18d021e) (w 0x182435e4ac7891e 0x2b2636086cd09f2 0x6d4565c4470951 0x3fc3224acd8932)) (q (w 0x141c2f94acf8d12 0x2b46187886e8be7 0x2b4e4c785ed08b9 0xf3a56ac2eb0d79) (w 0x2f41ee4ad785d6 0x18a623a862895b3 0x2b6e0a882df08a5 0x15cc095810b03a9)))) (q (q (q (w 0x91403580030aae 0x1fdc2be81990482 0x125428282910b12 0x94122400382be) (w 0x16243fb857d0336 0x125428282910006 0x57c22e400382be 0xb7c16a87ee804b)) (q (w 0x4ae16386ba8217 0x5ba0eac4fb0a5d 0x155e26181dd0276 0x14d22b7c56f0a6d) (w 0x8240d781b100ee 0x15b42bd8199041a 0x123c11e84ef0c42 0x1abc0b788130456))) (q (q (w 0x4f409d86b11122 0x55408e86bf0d5a 0x28433240778d96 0x243638a3100ee) (w 0x79c3f78445095e 0x1b0400982030996 0x110c08a855703fa 0x135a03bc4150256)) (q (w 0x12f4050c4c3071a 0x51c03b8a9302d6 0x4ac3f784150886 0x6be25e844280ef) (w 0x45409c8ac503c1 0x105409581ae8363 0x88c114855a835f 0x674104802702ca))))))) (q (q (q (q (q (q (w 0x181c2b6857b0332 0x18432281b70952 0x1ac4448881314e2 0x123c0d7823d03be) (w 0x130c0e281b10d5e 0xa8416e82e309ae 0x1afc35686cb08a6 0x51c08e844508aa)) (q (w 0x11cc09587ef0886 0x6340ba81150d8e 0x11ac18c84870326 0xd22030c41500ee) (w 0x114a03bc35f0096 0x22cc431412b85ba 0x620d7c279047a 0x660268089026e))) (q (q (w 0x14520d8ca8b0e7d 0x79410b420390be 0x9c40d886b48447 0x8f431281af04fa) (w 0x3ac007821c835f 0x1b2213cc07f0363 0x136c26c86c300c2 0x5340a381a884fb)) (q (w 0x14d62b085aa897b 0x11b22abc9bb01d1 0x125441e455b82aa 0x16ae1cd8a3c8ae7) (w 0x29e2312c3fd13a1 0x23c54b481389f6 0x217e1fd8972907b 0x26f2054c3fd0151)))) (q (q (q (w 0x13742264863891a 0xa660848298889b 0x924b9c48d1509 0x22fc2c240258a0a) (w 0x241e27d89068b0b 0x23324dec4fd13c5 0x344af48cd84ea 0x25ae281896a92bf)) (q (w 0x271a23ec42308f9 0x108c2f149c78842 0x9c61388a868bc7 0x2092314c4890c51) (w 0x9ec0c34825892a 0x2a627c80a8830f 0x2332012c4950049 0x13d44b4427b891e))) (q (q (w 0x25a61fd896a919b 0xc0a314c4f70c51 0x4dc2e9430387ae 0x25ae17e807687af) (w 0x21ba4e8c4470865 0xbac483447788ee 0x29e6215880293c7 0x114a542c427054e)) (q (w 0x872543c43d08c6 0x22410f4a8b801a 0x2b1618d8034952f 0x111c3e44add80c6) (w 0x5bc2354adf8f6a 0x2b8e09b8a7695c3 0x3aa029c0530c39 0xc64243461d808e))))) (q (q (q (q (w 0x111c3e24ae588d6 0x1ea408d4ae78f62 0x2bae17583d095d3 0x2bb63c284cd0f11) (w 0xcd2263c4cb098d 0x77c42849e593ca 0x2bc61fb894895df 0x1ea43d384cd0f55)) (q (w 0x46a57ac11b15e7 0x76408d4af7884e 0x1f0c26687be95f3 0x2bf622384ee95f7) (w 0x130257fc16d13d5 0x2f41ef4b0186ea 0x2c1602181aa9607 0x85a583c1df049d))) (q (q (w 0x2be44cf4b09827a 0x25be4b782d29617 0x4c0998af90431 0x2c3e50e859e961b) (w 0x1992588c0510355 0x3410e835b0202 0x59c0d586450d6a 0x10c08086449627)) (q (w 0x22d435a81370352 0x2c562a8835b0cca 0x2c5e2a881371169 0xe941d482d51279) (w 0x24f607e868885ab 0x1acc0fc8a9304d6 0x1ad41ad8665035e 0x6fc1088b129633)))) (q (q (q (w 0x4540b3889b049e 0x2c6445a81af0d66 0x2c4e41e86ba9137 0x1b0444d8af9116a) (w 0x2c5244dc1af0d66 0x226e559889b0292 0x2c5610e808f0d75 0xd1a545c00f1515)) (q (w 0x21c3324b198572 0x2b940c6846a9637 0x2c7e0db8644963b 0x2acc44d81371629) (w 0x4d457c489b916a 0x286a58ac219043a 0x145a590c4f50c56 0x189c451c3cd1146))) (q (q (w 0x13e431e87ff0b96 0x2c9626c8b209647 0x129a593c48b0d85 0x177c46089d10662) (w 0x111c28a86270c5e 0x80c25b4b29899a 0x2a7c57b420389ea 0x73c1014a9f9536)) (q (w 0x2c52595c4e104b6 0x10f42218151002a 0x1fcc33a4135826a 0x39a596c4050806) (w 0xf541ff8665073e 0x2cb4339867512aa 0x25541f689490b46 0xffc33286750cf6)))))) (q (q (q (q (q (w 0x25244d58b2d0ce6 0x2cb44aa83ed0cea 0x1624504439f8cf6 0x2cb64c787ff1112) (w 0x46a597c7a10235 0x4943854b318ed6 0x1f8c21a4b338eda 0x126424a87ac8fc7)) (q (w 0x57c24a8912966b 0x912489c1af0a0a 0x5540d24b378a0a 0x2cee01e87729673) (w 0x152a59ec0790ce9 0xff435c454b835e 0x124c41f4b3f87f6 0x2cf659e870c907f))) (q (q (w 0x46a42fc5c510bd 0x15ac19c4b418f3a 0x4943d9456b8336 0xb7c3e54b438e3a) (w 0x6bc0ea42d785ae 0xb7e0d785d483ab 0x255a2eac7df0521 0x13bc2e884350996)) (q (w 0x1f7e3f4853d125a 0x155a4abc16b160d 0x2c3410e4b45817e 0x14e423d8514968f) (w 0x104426185dd0996 0xac0b14b498816 0x2d2e0d782410486 0x12a2193c327090d)))) (q (q (q (w 0x9dc44d4b4d88f6 0xa0e141889a84ef 0x90c25c83c50a2d 0x14ac434860b1112) (w 0x1d2a1e2c5230a3a 0x1eb225cc91b0f9a 0x6742b98717024a 0x246e4d0884e8a57)) (q (w 0x924d0c1490385 0x52c0e14b4f88ea 0x1b0a0a5c06300be 0x13125a8c67d01ee) (w 0x4544944b5383be 0x64c0c680629253 0x43c08e8a86831b 0x2d560aa816f0332))) (q (q (w 0xd3c02b80630ca1 0x1e0c566873e96af 0x3ac01c86ba96b3 0xd241af80150ca2) (w 0x1ffc1998765069a 0x111c13d8275006e 0x20c417387830e7e 0x2bbc5074039885e)) (q (w 0x2d62199c72704f7 0x1e2427b80390bfa 0x1e1201cc45908ae 0x115e27a84fb0666) (w 0x135450844598f12 0x2bfc3934831899a 0x2b8a508c78909f6 0x98c4c14b5b86b6))))) (q (q (q (q (w 0x10241f18b2c9307 0x2304256834f059e 0x1652596c3ab0a5e 0x133426982cf08f2) (w 0x230427784ad0952 0xa442c6858f0fd2 0xe0c167847c8b2b 0x230428b8515095a)) (q (w 0x2d762c5858f1112 0x21b432883610c75 0x1aec453887b01f2 0x19d45b0ca8d16bf) (w 0x1d5459685950462 0x20cc20586d90ef6 0xa425b1c7810f0e 0x20c23f5c4f30fd6))) (q (q (w 0x23043fe84a908f6 0x122c2c6858f0fd2 0x23045a64b65888e 0x122c407852f1062) (w 0x19d45b08b4d888e 0x2d8c3f5822f0462 0x20cc20586d90ef6 0x111c2458781085e)) (q (w 0x27aa5b0c7830f0e 0x1c9c5b1c16d163a 0x5b458e4b6784b6 0x2da627d8a110e4e) (w 0x1e042058b6716c2 0x8b45ae4b618f12 0x4845b288310b2a 0x11ac23d81550332)))) (q (q (q (w 0x230456684730f12 0x1d542c4858f0fee 0x20cc20586d90ef6 0x111c2458781085e) (w 0x2d8437887870f06 0x2d9613c8b5e96bb 0x1b643bd8755165a 0x2cb63c487871066)) (q (w 0x1b643bd8b651699 0x19d4596822f1066 0xa4411088870462 0x122c3c3844716ba) (w 0x102c21787810f06 0x14442774b4d8f12 0x21cc46087e9159a 0x2d76223848b0a5e))) (q (q (w 0x2d7c5b2c0b90aad 0x1e1c217883316ba 0x99c34c825b0e4e 0x28c18c83b896bb) (w 0x8745a3800902d6 0x221c11886750106 0x96c3938b5d0442 0x102c3be8b4d0f12)) (q (w 0x1bc43c387830f02 0x16543f54b4796c2 0x1d5422c88870b2b 0x1e1c419840b0ef6) (w 0x111c245842f0f12 0x1fae5a387870f06 0x142c286885709dd 0x10bc419878910af)))))))) (q (q (q (q (q (q (q (w 0x1e1c3c184470916 0x2c2a3f5c7eb168e 0x1df4235816b0826 0x1fac22c88869617) (w 0x187222cc40b168e 0x1ffc5af87eb9586 0x1dec41884ef0c2e 0x1e1c419840b0db2)) (q (w 0x21ea5a3c7890f02 0x2d1a5a6c8a7105a 0x111c245842f051e 0x6ec0dc81ad0f0e) (w 0x6f432881b50de2 0x1bc4508878308b2 0x1e0422c81ad036a 0x2da43c444598f06))) (q (q (w 0x116622c873e9423 0x2d1e265898515d9 0x2d8637882750e7d 0x11640d7872716c6) (w 0x1aea22cc40b0f02 0x71410580dd16ca 0x2d1c34c84c30e1a 0x13bc13387270996)) (q (w 0x2da63c48291109e 0x29c06c885d0d75 0x130c0e2824310bb 0x2dae12d85150996) (w 0x19d45b58a0f0e4d 0x88411388870462 0x1ffc44487e916d2 0x18042c8857b0a82)))) (q (q (q (w 0x12a430385fd0bfe 0x10225b6c7890f0e 0x13cc5b7c3e30756 0x21cc44487e90a32) (w 0x150416d4b71931e 0x11431882db834e 0xd441878765123a 0x11416d4b7389ee)) (q (w 0xd4c48687650c42 0x7145b9859d059e 0x135426984c3021a 0x1b643bd87550996) (w 0x96c5b888e709ee 0x13dc22384910e4e 0xd2a16dc34f08ea 0x238a40ec045103a))) (q (q (w 0x207443d87f5008e 0xb3c2ce48e396e2 0x134c22f84f30612 0x21cc30a890f0fd2) (w 0x2dc623a84f70a5e 0x93440e855710f5 0x1d925b9c9eb0986 0x117c173832f00ee)) (q (w 0x132c2778617118e 0x4340aa8b7116e6 0xb6c471826313d6 0x1b643bd8755069e) (w 0x11d427b84470922 0x69c02386ba85b7 0x904121815501b2 0x47451b48e384b6))))) (q (q (q (q (w 0x2d1c38685d116e3 0x130c0e288e30e4e 0x15043f484ef0996 0x129c30386010af6) (w 0x111c24882db0c52 0xb6e3c4847509ee 0x28f41a9863b0ec9 0xc3c204859d0772)) (q (w 0x134c28c84c107c6 0x263c30a88890996 0xd3c3be877b0eaa 0x69c0aa845e8983) (w 0x1dc02588c705ce 0x129c43d85fd0c77 0x28f623a84f70c52 0xd3c260881d10f5))) (q (q (w 0x19d40868ae3147a 0xa244438231045a 0x6ec32882db0442 0x2db40d681bd0372) (w 0x10bc41986d90ef6 0x13dc3c384470922 0xcca16dc78908ea 0x2da422f888702be)) (q (w 0x15ec46387ff0fd2 0x181c2fe86010b22 0x1bc40da8acd0072 0x10bc419840b05b6) (w 0x111c20687850922 0x1e2423a84f70f0e 0x221a01cc73f08b2 0x1e0a199c221141e)))) (q (q (q (w 0x2fc1bb40398072 0x80405044c184a2 0x77c4b2838d0982 0x1c9c13b8aad130a) (w 0xe439f84c1835e 0x102c22c840d0f0a 0x116601381648073 0x14e440ec22f09dd)) (q (w 0x14540e5849d08f6 0x163444483c50fd2 0x133412d84fb0b16 0x88c0888a86878b) (w 0x213c11088870272 0x12bc4168779078a 0x1dfc20586d90ef6 0xe420785dd0f02))) (q (q (w 0x12343b287270f0e 0x132c51642238f06 0x11ec2778b4b078b 0x16242be84fb093a) (w 0x2b92416c58d0fd2 0x2d2c120817502aa 0x2d24117882c92cb 0x28426581e70a2a)) (q (w 0x22244b281c50986 0x102c2c4858b0afa 0x19d2416c25b09f6 0x8c452e8a2d8106) (w 0x1dfc4278221110e 0x1e125b4c7870072 0x1b643bd8223105a 0x103c2ee85610f02)))))) (q (q (q (q (q (w 0x6543c387830072 0x2a5a111c72716d2 0x73c5a6870d0272 0xe43bf840b095e) (w 0x114440e482d838a 0x28426581e71692 0x1ffc41687850986 0x1fa44b281c50446)) (q (w 0x162c2c6857d1112 0x1dec0ca8b690b12 0x15843c0840b0db2 0x1e0c01c840f0bba) (w 0x1c9c12d84fb0f0e 0x20765aa846a8447 0x134c227830f0b39 0x145428c84a90956))) (q (q (w 0x2224460881d08e6 0x16242c5858f0fee 0x5bc572481d891e 0x8b429c8175105b) (w 0x1bc440e884f1402 0x1c9c27d825b0446 0x102c36c877b0eaa 0x17742ed87810efe)) (q (w 0x1e1c3c18039081e 0x4d444384ee8447 0x47421e8a87088a 0x11ac0aa816b0332) (w 0xe43bf840b0efa 0x1fdc3c1848f0f0e 0x2a5e2c687e90b12 0x11cc2c389830a29)))) (q (q (q (w 0x177436c877b152e 0x1e1c3c18039081e 0x1e041118b630de2 0x23042c588890816) (w 0x11142ca45878b1e 0x474418843d04ca 0x221c0e28209023e 0x2bb45a384c30e1a)) (q (w 0x1b643bd87550996 0x123c3c380390efe 0x1e041118b630de2 0x1fba2cac7830816) (w 0x1e14222843d002e 0x161c23984f50952 0x15d44608595152e 0xe43bf85890b1e))) (q (q (w 0x88c5b186f1091e 0x161e3c1840b0f02 0x14e40ba80831629 0x221c118822d0cea) (w 0x1df43bd8221045e 0x103c2ee877f0db2 0x6723f7c7870072 0x13ba22cc19908b2)) (q (w 0x159c3f4853d0b2a 0x1144543811d08b2 0x98c1328539027e 0x123c2c387ef0522) (w 0x88c11e8b630de2 0x1dfc20586d90ef6 0x103c2ee85610f02 0x4fe3c387830072))))) (q (q (q (q (w 0x4e40e28851042d 0x1dfc20586f112ca 0x103c2ee85610f02 0x65440e42238072) (w 0x1d542c4857d0446 0x1e043bf840b0ef6 0x1e0c01c840f0bb6 0x18c2111c7270f0e)) (q (w 0x55c22cc515030e 0x139c29c86f108f6 0x28045b48221045a 0x1c9c12d8223109e) (w 0x103c2ee86d90ef6 0x146c29187830072 0x4fc26c8785106a 0x4c16942238f0e))) (q (q (w 0x1e1413d82228b0f 0x1e1c09f883509b2 0x440d4413f8816 0x45457242238886) (w 0x71412081e102aa 0x47c2e845958986 0x1fbe261870d038a 0x207609e80830439)) (q (w 0x20d426c827b0f09 0x280c4294a978f0e 0x6ec50e8831045a 0x1dec3c187870372) (w 0xe420785dd0db2 0x1fa42c58889027e 0x6d43784a038b1a 0x4fc5a4c78316c6)))) (q (q (q (w 0x280c393840b0f02 0x71441c870c9407 0x4c44b28813087a 0x5a4310854d0a82) (w 0x128423584ef02aa 0x1e043bf840b08e6 0xe420785dd0ac2 0x79c3c186f109f6)) (q (w 0x25940e3870c8263 0x18c422285410b9e 0x8b4098885311ce 0x28040dc8a1d1062) (w 0x102c36c877b0f06 0x13ec2b087810efe 0x4fc501878704b6 0x1bc401c840f0bba))) (q (q (w 0x5a60da87828263 0x1c9a098c13f0262 0x1e0420581311692 0x4e41114131827e) (w 0x88e01c877f0816 0x20d411181690de1 0x4c609f81ad0262 0xc3c1c384cd1409)) (q (w 0x247428a84a905a2 0x13dc24484751256 0x1dec3aa8783027f 0x23042c588890072) (w 0x5a609887870b1e 0x88e26684d51055 0x11d40dc81bb0a2a 0x5a43c182d189ee))))))) (q (q (q (q (q (w 0x222401c86d90ef6 0x5a609887870b16 0x122423a89c50951 0x113c2cf45618816) (w 0x13c4277830b0706 0x5544de84cd08be 0x1bc42ee89eb0562 0x6b414481b5143a)) (q (w 0x1e0c24484750ac2 0x23043c3816904c6 0x163c46388890fd2 0x1d542c4858b0b1a) (w 0xe43bf86d90ef6 0x1ffa0b4c13109ee 0x181c2fe854116d6 0x1d5428a813f15da))) (q (q (w 0x13dc01c840b0ef6 0x89c23a848904b6 0x4c43c382310cea 0x1bc209fc169109e) (w 0x10f42e7811d14c2 0x15b446084a9088a 0x221c09f86310c5e 0xe43bf840b109e)) (q (w 0x4c423a848902d2 0x2a1c0b981a4827f 0x71c50e85dc82e7 0x221c2a585d10562) (w 0x5cc08e81390e1a 0x1e1c16886310af6 0x4fc0d681b50de2 0x102c36c877b0f06)))) (q (q (q (w 0x4c422a80390efe 0x10f209fc72704b6 0x12a422282b1827a 0x2d1c28a862f1182) (w 0x1dfc2058291110e 0x4fc3c384f70072 0x4c423a848902d2 0x2a1c087813482d3)) (q (w 0x187435d41358272 0x152e106807501ba 0x239c222843d023a 0x1ffc09a870d110e) (w 0x88c31886270af6 0x6e416886f10ca2 0x5a40da81bd0376 0x1dec3c1848908ea))) (q (q (w 0x1dfc20586d90efa 0x4fc3c384f70072 0x2b0c52e41698262 0x88c2288b6c85a3) (w 0x102c36c877b15da 0x5a4132878709ee 0x4c423a84890072 0x20c604983ac9057)) (q (w 0x47438685c1041a 0x114421e85cf0a72 0x13bc1c18445089e 0x1b643bd828b09e2) (w 0x1fa401c877f0816 0x13dc2b085130c02 0x1e0c41584750f0e 0x5a413182650efe))))) (q (q (q (q (w 0x20e62ba80390262 0xfbc15582b70fe9 0x10ec20483f507ee 0x13c41a784450756) (w 0x23043f4892b0952 0x1ffc41c862f0c5a 0x11d4244878709ee 0x4d444387831056)) (q (w 0x1a643be840b0efe 0x4c409f816904ce 0xd3c5b742b78072 0x24ac27885131073) (w 0xadc2fe86170c4e 0x1df44158135110e 0x1e1c27b877f0816 0x1e0c23a8039027e))) (q (q (w 0x1fbc11142b78262 0x1dec2658aed168e 0x1fbe01c840b0db2 0x102c14589c509dd) (w 0xadc37885750fde 0x1e0c2b086010fd2 0x4fc0b482650f0e 0xade01c877f0262)) (q (w 0x1e0c15b85fd0ac1 0xade01c81310efe 0x2c0a2b0c047130d 0x117c45382e707de) (w 0x10f23f7c8c70ffe 0x13bc222882b8276 0x5542b087ef0c2e 0x1bc4328822313d6)))) (q (q (q (w 0x11d40da81bd0376 0x1b643bd87830912 0x1e1c27b877f0816 0x4fc13282670d32) (w 0xa240d680390262 0x5ca09fc169056e 0x173c09c8a87029a 0xe43bf840b106a)) (q (w 0x5a6098813f08aa 0xc11084e708b1 0x1e1c41a84dd09b2 0x5a437881b502be) (w 0x1b643aa872704b6 0x4fc29184f70072 0x2a5c098878308ea 0xb42098c13f0816))) (q (q (w 0x4e4543814d02a2 0x4c43c4413f8b9e 0x17442a981028263 0x10f425e8a868207) (w 0x5444db844282d3 0x1cfa0b9c43d150e 0x4d437841318262 0x1df439f8aad04ea)) (w 0x1c9c01c877f0816 0x1cc131035e 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,10414392394696977833757592181333626404861173424162),(12,891813343278653576),(16,972888030699503764),(18,13355929156955920621615),(20,55501962291568291390370549320192196678),(25,111611974123661),(28,1753187),(41,113811735830687),(42,95663820357678),(48,1094503917570736158),(59,113813010899089),(80,133605830852786),(84,12765709898993713274909),(85,133604085973038),(87,14942272563556993196059),(118,118210855952538),(129,7890624895218626202583703195336744),(133,1094503917571219657),(134,14905419600110310195234),(147,1324087980348211239),(148,179225630408775),(149,15638077608),(151,96768768680081),(159,127008761110703),(165,7674629255566067875980),(176,2028384577127457100133599765872650),(177,10994736874783114616842),(178,10994736881380184383498),(180,1040455770481934478),(184,1053945129088696474),(185,127008761110694),(195,71948197688348574202777934867376496682),(198,1067467472507117710),(215,516155),(216,101167351980182),(230,2028404386284037923462673126932490),(232,117572279005929654859350026),(233,11289668611578937106450),(234,15643401989337689866299),(235,11289920815357093109778),(241,133053592027315),(248,118209916428351),(250,116560246309013),(251,1094498968963571893),(257,309520677413186298723403530290),(259,930967483902603385387201486887),(263,284756435538809092576119423010),(273,2535600817310809674953263623241762),(281,7505368051775523558423482646446162),(300,85766269542459),(312,309520677191730770604596805674),(315,10603733055),(316,101167351980185),(317,133605830910135),(318,1058432781971808286),(321,10603716655),(329,3689727159996663791687),(332,3652689537967054798858),(334,14794739153262386675778),(344,127558852821175),(345,130870721258093759498108954),(361,1094477526137757862),(362,8412710711340798935190),(363,1094502817254269129),(365,4929185147269101123677484334194750),(367,302093036956018486206422990874),(368,778304),(372,8929264583050610270409),(374,127007620407462),(376,2028463814962558657141726528421898),(377,12175328513094859710474),(378,127008023134391),(385,1053963822531436699),(393,109412288176132714901774413),(396,129207784546474),(400,6494028618853308809352),(403,15906209933),(409,133605025603641),(415,112163609231406),(416,2271899778577775247328590166507564),(417,124826092412252982841458770),(429,12416393279),(434,129207784677578),(437,1058466873409659034),(438,1522266157712302098),(454,133605831123122),(456,8412701705241055789210),(457,20771662180298961502433198090561765424),(463,121506236194840),(465,128452869835063674763034666),(472,1026940026482163865),(476,125358889861273),(477,8966104026902922125513),(481,2150183021712667094620374800023562),(482,133605830336563),(484,127008090284191),(491,1089973376687399062),(500,247616118703174372530829410332),(505,8080597228530393317516),(512,1765463286771990558),(519,194620672491619),(520,194621209395299),(521,12282306713),(523,15705358563),(524,16242229475),(525,16242262243),(527,1058470169796755610),(539,309521584070648513799190675530),(550,108203325463027739284398121),(553,15638003880),(555,1017931175811850363),(561,127008761258150),(571,153825742750172195952898288667683769876514),(574,2535581007851665260734022372622370),(575,13429788191944845434924),(577,15906717900),(578,15906717868),(579,15906472108),(604,95667175694383),(606,128104850071694),(608,1094498968626798655),(611,1094498968359288949),(619,16443408564),(661,50183103494235256947628264095243165710),(663,15643388478538807754814),(664,1751936541212688394),(665,120407194837134),(666,2711851),(667,14315123789751604543522),(668,15089887040847405711394),(669,267427390867306544109615136794),(670,3449143),(671,3023169),(672,3547451),(673,309517654286876930768894509116),(674,3547423),(675,14499591230488700059682),(676,14647165183078376472610),(677,51511925705643513197196852268588523558),(678,117659825176744),(679,15938536383718160580670),(680,12215107647),(681,3186983),(683,1302682),(684,14429708433),(685,129758144315435),(688,842269348257308817),(689,1026942225236975816),(692,11179276412701096263742),(693,18278791686639621810442803507880083470),(694,3547439),(695,11326751249810657181730),(697,91277847263391892245962766),(698,3383607),(699,287236849347511855567058911254),(700,2548015),(701,3547447),(702,3383611),(703,2580783),(706,133605831114962),(707,1094477526137757847),(712,3547457),(713,8966176092744169717970),(714,427435199235777583861113931542198951051323),(715,3187043),(716,15638143153),(717,3219795),(718,14942313105852063088706),(719,15052993570294320398402),(720,118761685926041),(721,118761685827743),(723,1089984367642452046),(724,3318091),(725,119861331779735),(726,3023183),(727,3481935),(728,3514703),(731,3318097),(732,247615211787444229074806390802),(733,3285347),(737,71032767710572707816292511),(738,3416411),(739,118761685852319),(741,3514715),(743,1044962122311065775),(744,11437526296992653131814),(745,1089973376687325334),(746,160631556181250641396912691026179830186022),(747,1040451374918820039),(748,11208482966),(751,3383655),(753,2535600817311215543840439949131810),(754,13245311748956566044734),(757,124826092376219787239112746),(758,3416427),(760,19441987909594579362542394847122489378),(761,104575551798932480008347677),(764,8966176092744169619654),(765,990912328639324365),(769,711635265403674654),(770,134702725243050),(772,125359158419656),(773,3416435),(774,3449203),(775,8966086009753686999195),(778,1393962652810188412132481321011536066955976766),(781,108203325476542386793103430),(782,96217938968721),(785,1089998115900416150),(786,12765561280205473407007),(788,309520677302469803284835729470),(789,14056968488199786315838),(793,14430150866),(794,1089998115900416159),(795,2535603293493636254492482014511166),(796,1000289707586632952700958244898),(797,8377147726683597109082528609566827),(798,15790962431128484167742),(799,114363101438023),(804,100066162507830),(871,8375664079363223412878),(884,8670987640872774353070),(886,118208171557006),(890,118761685901462),(892,1053962723422486682),(893,10671562897),(894,91280208662807758449795086),(897,118210788794518),(997,1094495120471548102),(998,95667176218673),(999,126457662546031),(1000,13208400242012188368963),(1001,13208400242012188368931),(1002,125359158403281),(1003,1026938926232289433),(1004,108203325463028289376108614),(1005,111227595520068409375907920),(1006,15436464239),(1007,573075883649696088432383189173180679249958),(1008,128657491705979),(1009,91580484762862695966588966),(1010,1058459725644292241),(1011,102816283074587),(1012,3449209),(1013,96768768598161),(1014,3088753),(1016,118761685827727),(1017,118761685909711),(1018,119861130412127),(1019,3383599),(1020,3088687),(1021,12215238719),(1022,13872496542763753201752),(1023,15237560108917197619262),(1024,15532703510497325678648),(1025,8707921672962785788108),(1026,111225787599531549674766416),(1027,36574286196931022469922886),(1028,118208171548814),(1029,3481959),(1030,127008090284215),(1031,302093943871829718097587798078),(1032,15200662117170553880632),(1033,11585118260682304167978),(1034,1058466873409683663),(1035,1040456873416392902),(1036,1094495670428688586),(1037,8412692695292820635790),(1038,127005942538393),(1039,13614246630430757077054),(1040,1058448728514674830),(1041,1094477526137757846),(1042,2535581007247054731934273276076046),(1043,8670739917045080899614),(1044,14429839519),(1045,127558852821167),(1046,1058470169729679532),(1047,102266795728959),(1048,1549287205720621079),(1049,15436791927),(1050,14362787959),(1051,15436529783),(1052,6241853521),(1053,1040440377856114857),(1054,118209782366383),(1055,100949253964441708053258310),(1056,127558852591791),(1057,113812742217870),(1058,8670992151613790937178),(1059,282280554095039643588122443794),(1060,968374535870169230),(1061,133605831188693),(1062,10671472667),(1063,11806479192865622130736),(1064,133605830893746),(1065,14020088512500382261301),(1066,8634058125577939419334),(1067,20771682470137716657784402711098622000),(1068,20771641897889357850762779091649626160),(1069,309521583996834513706558095408),(1070,963854439272595483),(1071,126034464712438064106168349),(1072,3121473),(1073,13577366650333038239821),(1074,3383643),(1075,119859250683962),(1076,3416379),(1077,3121499),(1078,1058470171944542412),(1079,2028448957264014187371642338213922),(1080,1040449725382910154),(1081,15495814525949131341886),(1082,3481903),(1083,125358554357967),(1084,125908712800351),(1085,117661569892447),(1086,52177148344206597112451215731802472507),(1087,113261912449102),(1088,100615985512601),(1089,104577802436819111333552210),(1090,2474746158743703448004168880799758),(1091,14362787897),(1092,3416445),(1093,14020088509752073224252),(1094,14315123807345938333762),(1095,98967590600828),(1096,100066162303006),(1097,113260301770782),(1098,133606032556210),(1099,16309330098),(1100,1058448728581857446),(1101,10603716638),(1102,1062978718233223343),(1103,12214788160),(1104,1094504467595583658),(1105,517286691759710440200607293248786412306458),(1106,927837191353917486),(1107,119861130018911),(1108,128653464559646),(1109,1040432130981970062),(1110,1053955573106466846),(1111,66527500755008),(1112,7047274560),(1113,12215115830),(1114,11678236735),(1115,119857371611231),(1116,886401642488316187993707167782),(1117,113260301844575),(1118,8929278060856559296542),(1119,16309330130),(1120,3481969),(1121,118211795869846),(1122,819690870134980633),(1123,3383659),(1124,66498742345067553988214924),(1125,127007553347743),(1126,309521584070634995852476137528),(1127,13392881197947017822264),(1128,3383667),(1129,3039553),(1130,120409073901718),(1131,127008023134358),(1132,12416630957),(1133,7933032288087505485960),(1134,3121515),(1135,13687993069930768302160),(1136,15200662117169748443192),(1137,3501508307121957844535015489734369015646085170),(1138,102816753819802),(1139,2535603294400404433201347168796728),(1140,2535603294400404433201347169058872),(1141,8634067138824709456076),(1142,1089973376687194255),(1143,6899798441129872670736),(1144,86869271273502),(1145,102816283836477),(1146,3088755),(1147,13614260143429065211964),(1148,916113412504594915006008148018),(1149,1053944579131490446),(1150,83567246254135),(1151,1058470170937868475),(1152,130870463152294965243363354),(1153,14429708430),(1154,927810247950049339),(1155,37782916783065480691146781),(1156,13892837526),(1157,1058466322848465038),(1158,113643491664804369251631160),(1159,3481963),(1160,118761685508246),(1161,32644945066126123295170586),(1162,2474746158743703448010766755971114),(1163,13873000948671133188152),(1164,95667175825457),(1165,2535603290470436059051997159424048),(1166,14020088508102268911676),(1167,35188197744665),(1168,8412683686994054316182),(1169,118211393167510),(1170,995415928333394070),(1171,13688029103126370517048),(1172,12416557208),(1173,13577366650333239574576),(1174,3449191),(1175,118209782210714),(1176,1040449725315760270),(1177,2535600817008984079946625629782072),(1178,129207314784410),(1179,1053968764360220736),(1180,129207314825421),(1181,14430126247),(1182,711654507393826841),(1183,87420771614784),(1184,118761685573782),(1185,119860592836703),(1186,118211795796118),(1187,1094503917571063974),(1188,125358889951436),(1189,747680009636225049),(1190,118211594543254),(1191,8080646800015419990166),(1192,7969961829225159319755),(1193,981897980679020598),(1194,981897978665754648),(1195,8966176069101918019757),(1196,1094477526070509718),(1197,1094477526070542490),(1198,1094495120471548054),(1199,14430126223),(1200,1058466322915647686),(1201,120410617782426),(1203,2474753588802602672452393478111288),(1204,35667259696244533498601534),(1205,1058466322848276625),(1206,986391685037965471),(1207,1094477526137757874),(1208,13356005721448725102666),(1209,13577312602188029493265),(1210,68916704768358342830153928),(1211,702645114417438744),(1212,114361021636748),(1213,1040449725517127830),(1214,14765719633),(1215,8006855315722639499409),(1216,111225640025578960065142825),(1217,123617277192009961460531234),(1218,1099011914909311159),(1219,102815008792718),(1220,20106865608529699711243525526577840162),(1221,134156727762995),(1222,133604756594739),(1223,15348240573359454928958),(1224,12802589891187536805950),(1225,1002769214442788679370135896130),(1226,15200680133768086650940),(1227,1040450275608510671),(1228,15571149026),(1229,118209782210702),(1230,2474746160557867156877481502982206),(1231,12349530290),(1232,101716705263788),(1233,896342341883292443312474710090),(1234,2474746158743703448010216396111898),(1235,2454458798287179503776825562824784),(1236,2474746158743703448008567464280086),(1237,14497276114),(1238,427444169070258131900660545140406677094410),(1239,13960339658),(1240,930967483902603390338762383416),(1241,1094503917571113162),(1242,118211594469465),(1244,14429708442),(1245,10671571087),(1246,114852565094406983399596124),(1247,10671538321),(1248,1044962122311065769),(1249,1058448728716075162),(1250,15503999081),(1251,2535600816102142132265419658395682),(1252,129206576603341),(1253,1058471270986408141),(1254,1058471270986408136),(1255,2535581007247571375893920432644156),(1256,886401642488316187993707397190),(1257,8006855317920656318642),(1258,113643491687329514817773593),(1259,810743601982406719),(1260,127558852821031),(1261,972895731106177177),(1262,104579868836962329917358171),(1263,1094504467595583531),(1264,7627097171416302116710106792591401),(1265,309517654766501283884396142621),(1266,3858483572481521083620998521262091103413854282),(1267,8929206035155875651785),(1268,8412683683694915084441),(1269,11812593834),(1270,8377472050651288254484417142800468),(1271,133605361385687),(1272,1040450275608510665),(1273,73450951463264434129682638),(1274,127008090284182),(1275,1089973926376063130),(1276,118761685852310),(1277,1026938926769209543),(1278,93698355485970993707933718),(1279,1090000317138518221),(1280,96718677800186443045756969),(1283,96718234826099057001693225),(1284,284378989985809742634159955213967892797199856072884258),(1285,8412701700842472407194),(1286,1094478076094898330),(1287,133603213639863),(1288,1058470171608735867),(1289,1044962122311327951),(1290,127008761233559),(1291,1026938926433222798),(1292,129207314809039),(1293,14020088512500852293692),(1294,123616834470152191827386402),(1295,282280554205729115229634494482),(1296,1026942225639629000),(1297,114363102470286),(1298,8006855317922267128010),(1299,1058460275534569670),(1300,70730683825120790760251596),(1301,828762948696793241),(1302,117660026331160),(1303,133055538471123),(1304,1040456873416532166),(1305,125359158263965),(1306,100066161770521),(1307,96768768655505),(1308,1058449279075868826),(1309,1090000317876617386),(1310,19549547103102209264643329500435048623474001707070),(1311,12214255646),(1312,936862535235526815),(1313,8670987648019868377263),(1314,819754099772031030),(1315,936858133631975564),(1316,932341891634348177),(1317,968388282987135121),(1318,118211460325521),(1319,91280061088855168773382158),(1320,916112505662633731795905372215),(1321,118761685827751),(1322,8620303888645783627377463232553007),(1323,130870278536229392593797134),(1324,113813011087535),(1325,1089990971020722319),(1326,1040432681274695830),(1327,7896008188952144519229),(1329,13893034143),(1330,1040455773166624934),(1331,8523422700980582056135),(1332,111829918476951087208980562),(1333,2535603292889062664220725840674864),(1334,125908511481958),(1335,8412692696942356586638),(1336,15503999119),(1337,127008760971415),(1338,100615985512590),(1339,101167352037535),(1340,8671001163217602461900),(1341,981902378793099359),(1342,1089990964712218714),(1343,916112505662633731796509712434),(1344,111829918476951087208980530),(1345,927828394320977935),(1346,129207985979598),(1347,127008760987814),(1348,1089970077414260850),(1349,12349530255),(1350,11745353881),(1351,133055739805907),(1352,133055739748507),(1353,810742502202261534),(1354,213862662881379),(1356,8412557569709665771688),(1357,102816753819818),(1358,98967590600768),(1359,8375664084311025746090),(1360,833262149740863630),(1361,100617059385486),(1362,986391685037899935),(1363,73147945028897312072712335),(1364,124826092412252982841327666),(1365,833262699832221838),(1366,14362787903),(1367,819754099772031039),(1368,100066027626524),(1369,1491007),(1370,119858981978175),(1371,121510666248348),(1372,8633787863964255625246),(1373,127005405601934),(1374,127008761053359),(1375,56523923687580201645121566),(1376,125358554357905),(1377,11812593815),(1378,111611974221965),(1379,13577312602188096602159),(1380,995405479415865374),(1381,111225640025578960065454128),(1382,111225640025577860217970735),(1383,711654512695713822),(1384,16617236419402998021066510551551901730),(1385,2474746158744220159527706924924970),(1386,8043492043707663343646),(1387,856691383371008017142481805338),(1388,990912328639144093),(1389,15638143161),(1390,62871632790782746050044046),(1391,126452159619177),(1392,8707921672960638042284),(1393,101167352111263),(1394,129207784276138),(1395,1089997561312190569),(1396,98967590600824),(1397,856691383371008016592122011674),(1398,133055269249141),(1399,1094498966815842487),(1400,1026942225639727261),(1401,16242221173),(1402,1089970077414260853),(1403,124806650757288),(1404,8412557571359201657000),(1405,133049028092016),(1406,113643491687329515422146616),(1407,129205167063215),(1408,1099011914909573335),(1409,990912328102273181),(1410,96218677297297),(1411,1094478076094898346),(1412,127005942538418),(1413,584378731273494043670061965465),(1414,8412557571909225906343),(1415,18777373889419200718953653516160606242),(1416,113811198918822),(1417,824256600089018398),(1418,69823878640316744065187990),(1419,11208474687),(1420,936862535504175246),(1421,7932924197298468274200),(1422,129207784317098),(1423,5829819707764255350814),(1424,2535600817613520790236088081301564),(1425,330784038505651788419230822538409901785114),(1426,309521584070634995852744572988),(1427,1035914783298019358),(1428,11419342051821063451906877378074828535157519671356),(1429,309520072913351472564232740919),(1430,11802361327557383548911383473974753937026498763688729926664240),(1431,1053941280395296874),(1432,927840490828922958),(1433,8486430115490425069607),(1434,128658296397871),(1435,94904624722236330264051738),(1436,96768768655403),(1437,8929151935873978343439),(1438,963870386016215063),(1439,113260301639771),(1440,1035926881885814886),(1441,1035927977906790439),(1442,14698373279),(1443,8338892194453593727093),(1445,6369414464686187078001509626396716),(1446,8929282601847031578719),(1447,109412398870107956040917039),(1448,1035914785915191361),(1449,1099011913835569335),(1451,7895999175156826775567),(1452,13577767475098189357103),(1453,824254949747793983),(1454,2620645211646429238039899387020080662798860335),(1455,8670987645817623142465),(1456,14362722367),(1457,129207784399023),(1458,12550660253),(1459,71032730794547316645175357),(1461,284378443238581283176598313873427091650028555385397302),(1462,2709848192440490873473711249264454973799252016),(1463,13959405657),(1464,96768768483367)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2242575,get4 s2242575 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2242575 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2d32098c02d02c1 0x87c10b808910a2 0x90421a81c5023a 0xe42be85df0ffe) (w 0x9c209ac46b02aa 0x130c57181c516be 0x2cb43fe84cb15da 0xa4411082310cea)) (q (w 0x55409a85890c2e 0x111c245883308d6 0x2d9c3c3813f0efe 0x5865b187271422) (w 0x2db42548aed11ed 0x2d9c508816108e6 0x1dfc223848b1066 0x1de20b0c787027e))) (q (q (w 0xf1c17383e307b6 0x29a44b889bd06ce 0x185446388d11112 0x1e1457685fd0bfe) (w 0x13dc23a82db0952 0x20cc01c81610f02 0x4fc3bf84470916 0x5863c4873f0f0e)) (q (w 0x1c9c265859515d9 0x11ac0aa881284e3 0x1144239838308fa 0x145428b84f1089e) (w 0x22243f4827109de 0x16242c5858d0afa 0x2d9c50887270522 0x1c3436c875516c6)))) (q (q (q (w 0x262215bc8350f0e 0x214c254815b09a6 0x230422e83130a2a 0x162c2c788c71112) (w 0x96c427891b0b12 0xb4623a848909ee 0x134c197844f05e1 0x12a401683c10616)) (q (w 0x117448e85151256 0x1ffc44488c112e2 0x16242c5858f118e 0x11d424484f70522) (w 0x2e405e88a685e3 0x1ffc22e815504a6 0x4c422e43c7918e 0x11d424484f712e2))) (q (q (w 0x111c415877e8263 0xf1c2fe84a9088a 0xbc412b82670d32 0x122423a82d10e4e) (w 0x1d5415b878109ee 0x1e1c01c86d90ef6 0x5844438789106a 0x10f43bf41618e7e)) (q (w 0xade08e84450862 0x13bc27982cd0bc5 0x1dfc22389d10242 0xa442c687e902e6) (w 0x123c01c86d90eaa 0x872218c11d0f0e 0x10c41108231145a 0x11ac0aa8199023a))))) (q (q (q (q (w 0x1fdc3c3848f08e6 0x4f40b944318bbe 0x23045ac877f08b3 0x16563c386f10b1e) (w 0x4740ce803716ad 0x2d64255877f02e6 0x2bb20b9c787091e 0x8c433a851516d6)) (q (w 0x5ca3f7c4fb0522 0x2c742358ae50326 0x18bc0c388c102aa 0x13ec3ff87ef0c62) (w 0x1fdc3c38205091e 0xa4411084310afa 0x7145158b4c82e7 0x1e1427a84b70ffe))) (q (q (w 0x5cc3938b4704f6 0xa4411082310cea 0xe446884310b2a 0x5ce3c386f1091e) (w 0x6645af811d14ed 0x10c623581550de2 0x1594434885d0489 0x13ec0c3854f0862)) (q (w 0x11ac58581550e4e 0x14520c3c2050de2 0x13ae254843189d6 0x8c433a818708e6) (w 0x17f431382910442 0x1bc424781730b12 0x19d20b9c4570f0e 0x2d7411082311616)))) (q (q (q (w 0x1e1c37884590efe 0x5cc12d872708ae 0x114456884aa830f 0x26742fe8381089e) (w 0x2d343ff86370c2a 0x1e140c3847316ca 0x1c9c34c8b4704f6 0x98c12d826704ca)) (q (w 0x1b643bd875502e6 0x1e1c378848f0072 0x139c535417388ae 0x1164419418789d2) (w 0x5ce0b0873f02e6 0x13cc25682cf0bc5 0x1dfc4cc844509de 0x5540cc8125023e))) (q (q (w 0x1b643aa847308d6 0x1fa438686f1091e 0x115e2c788c10b1a 0x2d6425489c50efd) (w 0x163c460845708b3 0xdaa22bc6f1091e 0x229c43d83ef017a 0x111c4cc877e86d7)) (q (w 0x1ffc42b8565888a 0x1c9c34c8b6506d6 0x115c148884f04ce 0x115e378848f0fee) (w 0x165627785110951 0x17f430b82910aca 0x221c41a84570b12 0x1cfc3c081730f0e)))))) (q (q (q (q (q (w 0x5ce0b086f1091e 0xd5c21e8057149d 0xcbc222844f0efe 0x24ac2548b590612) (w 0x18bc08688c10b6e 0xbc428a822d045e 0xe436c877b0eaa 0x15e23a84f7091e)) (q (w 0x95c13383c70d31 0x5645a38057065f 0x25c45a7845d0e4e 0xe43fb88c70ffe) (w 0x123c27b84750f0e 0x13dc21882f080af 0xac43bf415988ea 0x17f42548b59088a))) (q (q (w 0x123c39f878700ae 0x5cc23a81610de2 0xac60aa8b0680af 0x26140ef86050141) (w 0x2d3c22e872702aa 0x11d427b848f0072 0x95c15887268863 0xadc28a82d10332)) (q (w 0x189c25484e509d2 0x17d4463856d0bfa 0x1e1c26c87850862 0x1b643bd875500ae) (w 0x1bc4247873f0072 0x5cc23a84f702c2 0xf1c2fe845880af 0x1c9c12b82670d32)))) (q (q (q (w 0x1e1c44382d105e2 0xe436c877b0eaa 0x584378848f0e7e 0x15c0b9847509ee) (w 0x15e3c48057106a 0x58622381250869 0x14441041738efe 0x1fa44d885148563)) (q (w 0xa442c5858d1112 0x71410b8221056f 0x96c3c38aed096e 0x147446880390f12) (w 0x1e14245877f0272 0x105409c82b10e4e 0x122c246877f0eca 0xe044e343c78f02))) (q (q (w 0x286c218c51509de 0x162c2c688890fd2 0x72c10b82210522 0x2bb425a84b7038a) (w 0x1d5420a81390f0a 0x96c27d80390db2 0x258445344578f12 0xd3c19887651482)) (q (w 0x36435d4459855a 0x19d40e2807f0486 0x8841188217043a 0x181c2c885658522) (w 0x10d408e8459095a 0x115c3bf844713a2 0xe427d825b0ffe 0x1e1c46885df0afa))))) (q (q (q (q (w 0x7142e144578f12 0x12dc43d87f506ce 0x1e1457682b1096a 0x16de01c84150272) (w 0xac441080e310f5 0x10d44e1811d12b2 0x1dfc20c844703be 0x177c01c87ff0b6e)) (q (w 0x283a071c78711a2 0x2c1c4f58189153e 0x5b407184f50f0a 0xf1c3c484570e4e) (w 0x1e1a071c6f10f02 0xe40e784b715da 0xada1e3c7850a3a 0x12dc0e2824f04ae))) (q (q (w 0x5b43c3888715da 0xe43c483c70e4e 0x147438688d10e7e 0x122c3bf84150f0a) (w 0x38c378878100ae 0x294215bc73f00ae 0x1e2427d878515da 0x274422c84ac878f)) (q (w 0xf1c20a877f088e 0x221c427858f1182 0xe427d87ff0f0e 0x23442ef80570e7e) (w 0x1a6222bc7890e1a 0x10c428b45b7817a 0x162c2c688890fd2 0x72412782570522)))) (q (q (q (w 0x2bb425a84b7038a 0xe436c87550f0a 0x2d941b544318f12 0xa441b5c2670d32) (w 0x116425686070b22 0x10543bf844713a2 0x177c01c87ff0862 0x1e243c3816d11a2)) (q (w 0x13bc28484a888b3 0x16342c787e91182 0x1dfc22388570522 0x116427a8785082a) (w 0x115c3938787110e 0x1c3402b873f0f12 0x1cfc37880e3056e 0xa72071c78100ae))) (q (q (w 0x16f4563876506a6 0x1de41b689c7102a 0x11e41f183bf0702 0x222446085151116) (w 0x1dec3aa858b0b1e 0x1aea14ec3670db2 0x47403f819d01be 0x8c410b82190cea)) (q (w 0x72c14e82910442 0x12d425b806d038a 0x1fdc01c878515da 0x123c3ff878711a2) (w 0x145a06fc78904b6 0x178c14984ed0706 0x2b1c23c82cb0662 0x22243f488c116b2))))))) (q (q (q (q (q (q (w 0x1d542c5858d0b1e 0x1e1c22386d90ef6 0x47409085650397 0x1dfc22389d1086a) (w 0xe412d80df082a 0x1e1c3c485df0afa 0x16e206fc48f0ffe 0x74a15bc3bf0702)) (q (w 0xadc50d82630ade 0x2784227847908f6 0x1b42478ac70956 0x16343f4858b1112) (w 0x11f20e9c58f1182 0xdfc167822d045e 0xcc627684ef0952 0x127c289830f056d))) (q (q (w 0x23040e98331089e 0x16342c788890fd2 0x74e036848f0b16 0x74c14882211611) (w 0x2bb425a84b7038a 0x1dec3aa87850832 0x1e1c10280390db2 0x74e3c4872706d6)) (q (w 0xb4c0e582210521 0x274421a811d0242 0x74c20a877f088e 0x1e1c06f872706d6) (w 0x23442ef80390ffe 0x297a06fc789091e 0xb4a0e5c2670b6e 0x142408e84ef0442)))) (q (q (q (w 0x1e1c2238b59086a 0x16342c787e91182 0x13ec393848f0072 0x13d43c284150efe) (w 0xa441108a0e83a7 0x1c9c0ef81cb03a6 0x13e427d87850ef2 0x1e242ef80df09ea)) (q (w 0xdac14e829081bf 0x12dc393806d0392 0x1e1457683c7096a 0x7263c387890072) (w 0x221c0e4841502e5 0x177c01c87ff0f0e 0x37c386848f11a2 0x1e1a0b9c73f00ae))) (q (q (w 0x1dfc0928435088e 0x5cc27a8785082a 0xe43c480df0e1a 0x123c2ef80570e7e) (w 0x1e1a06fc78101c6 0x20ca071c78509b2 0x1e040b9c0e3082a 0x1c9a06fc05701be)) (q (w 0x1d5416882f1065e 0x122401c86d90ef6 0x72627b878708ea 0x221c118881d0ce9) (w 0x1e1c0e481d38442 0x37c22a84170e7e 0xb420e4c78900ae 0x11d428d8489030e))))) (q (q (q (q (w 0x1d543c3818784b6 0x1e2401c86d90ef6 0x139c28a429d8e4e 0x16444448291056f) (w 0xb4628d86070bfe 0x13a428a88610521 0x95c16884a909ca 0x146c3c38835160e)) (q (w 0xe423a845d02aa 0x146c22a841b0912 0x37c0e4829d0f12 0x37e02b873f118e) (w 0x726245881d0efd 0x27341cb8083013d 0x10241f18a090592 0x1dec3aa89c90772))) (q (q (w 0x27e3c386d90efa 0x178c23e83830ff9 0x27c3b283531412 0x111c25684a9069e) (w 0x19d40e4881d0efe 0x221c5008231045a 0x1b643bd87550f0e 0x13ec31386170bfa)) (q (w 0x1cfc427822104b6 0x7263c480df0b12 0x82a14ec1390561 0x7142e083831062) (w 0x15ec12785390a26 0x994228849d089e 0x13c4309825704c6 0x221c218829109de)))) (q (q (q (w 0x1e1c576829d0e1a 0x1bc43b2841502da 0x122c247848d0efe 0x1cfc36c877b0a3a) (w 0x189c30b858900ae 0x724393878901be 0x271c1bf899c853b 0xa44278826306d6)) (q (w 0x13d401c86d90eaa 0x1cfc25584ad03a6 0x37c30b85fd0b12 0xa740e487270f12) (w 0x10543c38aed0f0a 0xf8c31b42b180ae 0xdac24f83ab0812 0x1e1c14884ef09e2))) (q (q (w 0x2bb415881d3069e 0x10543c284f50f0e 0x185c2c480570e7e 0x724393878901be) (w 0x10d20e9c781053a 0x47404f887b0bca 0x208c169867500fe 0xa4411088870462)) (q (w 0x111c256834f0072 0x162431384190f0e 0x17f43bf873f00ae 0xa2c2ca407f81be) (w 0x111c30b807f013f 0x1cfc06f85fd0f0e 0xccc148407f8efe 0x111c254807f0a1a)))))) (q (q (q (q (q (w 0x74c3bf84190f0e 0x1e240e48727053a 0x17f42c480570e7e 0x1e040b9878101be) (w 0x229c569407f80ae 0x77c58381cb02aa 0x1c9c12b84f70072 0xbac3bc41c984b6)) (q (w 0xc241298357017a 0xe422e897102aa 0x74e23a84f70912 0x229c06e89fd0395) (w 0x17d42f6857b131e 0x122414580f903a6 0x96c393825709ee 0x1c3435d82670d32))) (q (q (w 0x15245b285b50392 0x99c13287270d32 0x564227826304b6 0x11d449584a908a2) (w 0x1b643bd87550f12 0x37c31385fd0072 0x15c22a841b0912 0x37639f807f0f0e)) (q (w 0x9943bc89930219 0x14540e5830f04c6 0x114422781df0a26 0x61c254872709ca) (w 0x1dec3aa84751256 0x146c24480390db2 0x3743c388350f12 0x189c03f84550836)))) (q (q (q (w 0x1cfc02b80df0bfa 0x1d940258aba80af 0x6b4245848d0efe 0x6f432881b50de2) (w 0x204203fc73f00ae 0xf1c59588d10942 0x1cfc01c870d110e 0x1e1c57687850f12)) (q (w 0x11cc09a861681bb 0x13ec3c388e709de 0xb344e840df8f12 0x203c4058381075a) (w 0x2d340ea8b21133a 0x8b450e85c115c6 0x111c06f82210462 0x2bb406e813f0efe))) (q (q (w 0xe436c877b0f0a 0x1e1c02b81b50de2 0x1e2439f825b09f6 0x1fa413884ee826b) (w 0x13ec2a788730a82 0x3a20acc7890e4e 0x36435d8187808e 0x71408140d9814e)) (q (w 0x132c26a84c30a6e 0x40e3f4853d09de 0x1454122847313bd 0x1604316827101b2) (w 0x1b643bd81590206 0x1c9c12d84fb0de2 0x726386842f0f12 0x150444482710a29))))) (q (q (q (q (w 0x1c9c27d854f131e 0x14f42e841cb8f12 0x9c42618581038a 0x1c9c12d84fb0996) (w 0x152a0e9c70d0f12 0x74c28a86310af6 0x128421e811d0396 0x1c3444381c9088a)) (q (w 0x1bc40dd81b9027e 0x15c0de8651036a 0x1cfc12d84fb0f0e 0x72639381350f12) (w 0x202c093c1270869 0x15742a98b4b0b06 0x130c2a48537038a 0x111c27d84cb09aa))) (q (q (w 0x49e22381268397 0x229c43d87e510d9 0x2b8c093880b0a5e 0x88411685370aa6) (w 0x1dec10281cb01be 0x6ec0dc80390db2 0x6f432881b50de2 0x1cfc12d84fb00ae)) (q (w 0x1e0403f81350f12 0x74a06fc787088e 0x36412241cb96e2 0x1884235854102aa) (w 0x72c47384ef08e6 0x111c06f888702b2 0x6b409a81c90efe 0x6f432881b50de2)))) (q (q (q (w 0x1fc3c3878100ae 0x1cfc393825b09f6 0x4e451b40df8f12 0x155426a8546826b) (w 0x202c3f4812709de 0x111c27d81d510e6 0x1ac00089ac82b3 0x17a42a088e3108e)) (q (w 0x14dc2ae8553024e 0x194437881ad0a92 0x56412d84fb037a 0x6d40dd878700fe) (w 0xe439f80570372 0x912000c77b0db2 0x10d406c811d1672 0x188430b85410bbe))) (q (q (w 0x56400084d509de 0x6b401c86d90ef6 0x6d437881bb0372 0x1fc02b81bd0ca2) (w 0x111c39f825b09f6 0x25ac45340018f0e 0x49c405852f10f6 0x8b429b855315c6)) (q (w 0x106425780010442 0x1dec10281350efe 0x6e40d680390db2 0x19440da86f10376) (w 0x1e1c3c08057037a 0x1cfc39384fb00fe 0x129a000c0df0f12 0x178c504859f061e)))))))) (q (q (q (q (q (q (q (w 0x135426982cd143a 0x1fa44e884ef09e6 0x230440585911112 0x7542a7898f10e6) (w 0x111c12d84fb0376 0x4745248764824f 0xe44e88435055e 0xcdc3b24135888e)) (q (w 0x69c01680270096 0x24340aa8163059a 0x15042d88617048a 0x4d42f485e70bbe) (w 0x13ec0d684a30bc6 0x6e426a85490aba 0x49c12d81bb01b2 0x1b6401c878700fe))) (q (q (w 0x6f432887550ef6 0x1cfc02b81b50de2 0x566023887a804f 0x47409481a90656) (w 0xe44e88435026a 0x20e44864129888e 0x17f430b8519094e 0x4a42f085df1112)) (q (w 0x135450e85a5004e 0x19440da86f1035a 0x111c12d84fb037a 0x37420a877f024e) (w 0x444380df0f02 0x1e1c03f87890e4e 0x1b6401c873f00ae 0x1692013c7550ef6)))) (q (q (q (w 0x238c09481c7143a 0x188430b85410bbe 0x111c093802709de 0x221c06e84150efe) (w 0x13ec06f80010e1a 0x1b643bd87550e4e 0x6d437881ad0072 0x1cfc02b81bd0ca2)) (q (w 0x1e2403f87870f02 0x6d437881ad15fe 0x63c0873f00ae 0x20d44198173027d) (w 0x6d437887810002 0x1d92000c73f00ae 0x145459486270c76 0xb6c3c28aed0c2a))) (q (q (w 0x6b401c847504b6 0x6f432881b50de2 0x111c244873f00ae 0x1e2400085050f0e) (w 0x1bc409f877f004f 0x1fe39f8057036a 0x189c11688c70261 0x11d427b851511ce)) (q (w 0xa24467813081bf 0x1dec5a380df04c6 0x6d40dc80390db2 0x1fc3c487270376) (w 0x1bc409f877f088e 0x439f8057036a 0xc2c2f8407f8f0e 0x14644298515089e))))) (q (q (q (q (w 0x243c444810312e2 0x12240ea898f10e6 0x37e12d84750a0a 0x14ea081c04b02b1) (w 0x40c0d3815501b2 0x11d412d80dd01be 0xe436c877b0eaa 0x1bc40dd81b9035a)) (q (w 0x15c0de8651036a 0x221c38687870e7e 0x9c3c4800100fe 0x98c26a8514804f) (w 0x263c48788890262 0x11d427b84890a5e 0x1bc40d68abc81b3 0x37639f8057036a))) (q (q (w 0x13bc0aa85eb0c2d 0xb6c0818aed034e 0x1dec27b847501b2 0x6e40d680390db2) (w 0x19440da86f10376 0x122439f8057037a 0x9c03f88870002 0x1e1c06e877f088e)) (q (w 0xd4c51e40278f12 0x167c3b28047089e 0x28741c38077034e 0x1454173830b02aa) (w 0x25c422e88530a32 0x7544c7890f1112 0xe436c877b0eaa 0x19440da86f1035a)))) (q (q (q (w 0x1e1c2448057037a 0x96c00084750a0a 0x213443d40478e7e 0x10e40aa88430a76) (w 0x11c08181a9034e 0x6b401c847504b6 0x6f432881b50de2 0x9c20b873f00ae)) (q (w 0x11e3c4800108aa 0x36408186cf034d 0x6b401c86d90ef6 0x6d437881bb0372) (w 0x1cfc02b81bd0ca2 0x1c9c00080270f0e 0x28da013c789008e 0x4fc41940478276))) (q (q (w 0x11c20b407f906a 0x422a802700fe 0x6d40de86f10ca2 0x639f8057035a) (w 0x9e27b84890725 0x1e0a02bc0150881 0x28ac33a40018002 0x2ab413b82210462)) (q (w 0x4dc4ac407f8002 0x9dc0d787270112 0x413a86f1155a 0x9dc02688aa81b3) (w 0x6bc393816d155a 0x37600082750de2 0x36406e841916c5 0x9d437881af0e4e)))))) (q (q (q (q (q (w 0x2244ac40d98002 0x1c9c26084170272 0x1bc45568277035e 0x24ca06ec00104ea) (w 0x80c3bf81c500fe 0x1e1420d8aed027e 0x1e0c3c380dd08ea 0x2ab437880d90f02)) (q (w 0x4293803904ea 0x13453a40398e7e 0x366559800080ff 0x99c34c80b900fd) (w 0x40d7872704ee 0x1cfc06c87890072 0x153a000c00116c2 0xbf445340398566))) (q (q (w 0x6f44b940d990f6 0x13241c6837681bb 0x22242e288a281bf 0x49e08e85d08207) (w 0x73203dc07b0a61 0x47e0ab815d023e 0x6bc24a815f1229 0x4c62c482908253)) (q (w 0x43420784d1096d 0x2cf435d41358bb6 0x9040358a1e82b3 0x12ea035c1af048a) (w 0x5444e04173881a 0x6ee27484a88373 0x71e0f981f9042d 0x57c2b9857f166d)))) (q (q (q (w 0x1a9c26686aa8393 0x13dc27c87908397 0x74e113868e839b 0x40a101c4f50f29) (w 0x14455d410389f2 0x1b1c0308b2684e3 0x120423642899152 0x80e27c8202853b)) (q (w 0xac627b84f50f71 0xa72159c16d1609 0x12243b842d182d6 0x13fc3e342d38926) (w 0x1db2101c2030f32 0x69a16dc49b0932 0x19aa178c167037e 0x19ba187c8fd118a))) (q (q (w 0x19a2197c8fd123e 0x2b1a198c66f04ea 0x4944424333903e 0x1e9a19bc4e30932) (w 0x123c3b84357917e 0x25a43ae436b8936 0x174214bc2970eae 0xb7a1b6c19f0af2)) (q (w 0x13ec3cc437f838a 0x1a3c26e86a8870f 0xe4e46084a8871b 0x3321cbc0310199) (w 0xe1a1dfc3f100de 0x1d44d443878a0e 0x4f420b43c7838a 0xf3c10783cc87e3))))) (q (q (q (q (w 0x1f0c27b87b6841f 0x1e6428187bc879f 0x13e43c941cd839a 0x11d43b8440f8f86) (w 0x74c35444318ede 0x1c2c113877483a7 0x29141138ae88873 0x115e03780a488a3)) (q (w 0x116636584db0d85 0x1e2c36d875710dd 0x2c417783d08903 0xb6405142ef8a06) (w 0x6060c0811a892b 0x127636484e10d61 0x1cda24fc4fd0f79 0x128e397873315fa))) (q (q (w 0x13063cb84dd0e1d 0x1b1a264c0130139 0x13ec39844e9963e 0x141427b873889fb) (w 0x1c7c26e87c88a63 0x1b1427b86cc8a77 0xe1e1c388668a8f 0x152e28084fb0f8d)) (q (w 0x152c39c84f50e69 0x198427c86528a97 0x9620680248aa7 0x155627f85070e69) (w 0x155439485010f29 0x1c6426e87c08aab 0x19ac271867c8abb 0x15be3d1811a8acb)))) (q (q (q (w 0x46a2b9c50315ad 0x10c428c45798caa 0x14c427e457f8eee 0x1606006895889fb) (w 0xac6158849f0f8d 0x127e29884fd0f79 0x1cda27eca31074d 0x1ec2298c72f09b6)) (q (w 0x1f122c1c4d909b6 0x29b427e45a589be 0x4ac1a544fd8582 0x16de0098a868b6b) (w 0x9227ec42f09f9 0x1974330864b08ea 0x1eca012c6590cb6 0x10ea2c1c5830b4a))) (q (q (w 0x1ffc47045a58852 0x206a2dec4470b73 0x105c57745c18582 0xcca2edc9570b87) (w 0x29fa199c4db088e 0x17863df87b715f6 0x223a2f2c4750c6d 0x1a7c08d45e789ea)) (q (w 0x17c626d879c8bd7 0x6c22ffc91d0f25 0x4f453b41b1811a 0x120c18f818c8c0b) (w 0x2244df418d890a 0x1216020899a8907 0x10fa31dc4db0f75 0x23b40754651897e))))))) (q (q (q (q (q (q (w 0x1972367c08d0ceb 0xc5c18146d99676 0x64e0c983268607 0x90a193c1950971) (w 0x6bc1224243835e 0x91e0d78246848b 0x20fa120c1af0481 0xff417744b987f6)) (q (w 0x7260d781c885df 0xd02386c1af1049 0x42411143418846 0x4a628281288213) (w 0xcda083c107023d 0x6bc4d2411f84fe 0xcde24d856a8447 0xdb2282c1af0a55))) (q (q (w 0x6bc01c436d84fe 0x14ae26d85e08073 0x83a2b5c1af10f9 0x136409a420f89fe) (w 0xe13a8002826b 0x2b2a2f0c48b0c35 0xfec2b9461b8916 0x42621281088ae7)) (q (w 0x14aa212cb350a09 0xfec10743cf879e 0x1f041e787ae841f 0x141630d8792879f) (w 0x14ae34185010cd9 0x1aaa393c1c50485 0x3d433b4755815a 0x190a3bcc6bd0ca6)))) (q (q (q (w 0x25dc332477b81ea 0x1b3407786aa8eff 0x1dfc077877a8f03 0x1c361aa870c8ef7) (w 0x1dfe30d87ed0ff9 0x2b9a096c12d1131 0x2a1a3c1cadf099a 0x125c3b847878272)) (q (w 0x1a1a3d9c7cf0f5e 0x122c2de47cf899a 0x1f9627a87c88b7b 0x2d023f6c1f115c5) (w 0x15bc57a84ef088e 0x25244d5456f8b06 0x16da3f7c3751272 0x284c53284fd028e))) (q (q (w 0x13f60db870c828f 0x87a2dbc60f12bd 0xb1c307cadb0ca2 0x3ac4af89f5027a) (w 0xaaa328c08d0362 0x3ec322470d93e2 0x1dee3bd86890cca 0x6c2282c5050f2d)) (q (w 0x4f44ac481183e2 0xab42f04813811e 0x2b6c220481f868a 0x20ae2818740904b) (w 0x1d02418c3710989 0x1cf241ac7210a0e 0x20e63a4874115d6 0x20fe36184910d89))))) (q (q (q (q (w 0x21da426c3ab0749 0x29ec484437386e6 0x312428c7f5114e 0xffc3b3485781d6) (w 0x135a42ecb3f0d7a 0x27bc0fb8b01075e 0x23b41a341f78002 0x295430f434785ee)) (q (w 0x111c3fe840d08ea 0x1e9c3d187ab15e6 0xcfc3d4879d0f42 0xd1a19fc3ab1292) (w 0x105c0fb833f06b2 0x23c16183a71246 0x14447d43478002 0xd1e1a38861826e))) (q (q (w 0x219e36083ff0ed5 0x26ac1d3836f13f5 0xffc3b6486f9292 0x23c43bf487d8d86) (w 0x1b143668475036a 0x19ca442c6c70d92 0x22141ff888781ee 0x1c0c1d383ab110b)) (q (w 0x22942e982e1002e 0xf5c43e88bb011e 0x7dc000808f068e 0x13a442c4347882e) (w 0x1b1c36286af0d9a 0xf3a274c5250a52 0xf3e2928afb124e 0xf7c52580bd0ef5)))) (q (q (q (w 0xcfc1f6835905ee 0x248c1a3841703ee 0x23c16183a70e06 0x101c1a5433f8002) (w 0xb0c1d3833f00a2 0xb8219fc001011e 0x21f445d88a5110a 0x1b144788a808d5f)) (q (w 0x169c54048598d92 0x21641ff876f0ee6 0xf3c486861711a2 0x20f410e81c50442) (w 0xeac1da86af026e 0xf3e43e88bb011e 0x1abe36383ff0ee1 0x2f43bd81f50139))) (q (q (w 0x102418a8ac11416 0x7d61f682a5053e 0x6a40d581491531 0x2c0fa821e8ef7) (w 0x21bc1e783a7002e 0x23c1a3833f10ce 0x7d620b81f70002 0x212219fc08f1211)) (q (w 0x4dc02685d3017e 0x1b3c0004347811e 0x404781f511aa 0x19ca0fac41703ee) (w 0x110a0fbc66507fe 0xbd416383750836 0x7d600081f5027a 0xdd449c88bf10dd)))))) (q (q (q (q (q (w 0x5bc17e846e879f 0x5be08b842b10ce 0x5bc43782fb0dd1 0x23c0fa83cf0832) (w 0x21b4433416f8002 0x21dc4d7446f90de 0x2c34126829c8d9f 0xa76153808f0432)) (q (w 0xb4410f824d15c9 0x13cc3fc8198849b 0x88454d83ab02aa 0x5c14e811b074e) (w 0x6d4126811d0266 0x229422382d105c2 0x1b3c43e86af1176 0xa9c152893505f6))) (q (q (w 0x14a4296816f08de 0x7d41e784190a4a 0xc620b7c001011e 0x4dc23785d302da) (w 0x7d41e7841902de 0xa420b7c001011e 0x874552822104ae 0x66c08e81550ba6)) (q (w 0x181c2c8856d033a 0x1dac223803d01ba 0x1bdc3ce87a30caa 0x298c294852d0f52) (w 0xf3c1a382e11232 0x120c000808f03ea 0x2fc33a40dd82de 0x5bc06e886f126a)))) (q (q (q (w 0x404781f5079e 0x86c58a81e481bb 0x114c56d8111021e 0xb1c22083b30852) (w 0xf3c06e813d101a 0x376000808f03ea 0xdc44fd416f90a2 0x7964a489ab074e)) (q (w 0x7d63c783fd0d85 0x9363cc83fd0d99 0x1de214ec00f14dd 0x236c02284e907fa) (w 0x76c110823b029e 0x37445b821f043a 0xb0c1d383ab0e06 0x7d414e816f011e))) (q (q (w 0xb0c1d3894d01ba 0x29ba14ec16f011e 0x25341d3829d00a2 0xdec0b7808f0586) (w 0x37442e88c3129a 0x1e3214ec16f011e 0xa741a3c6c107fa 0xcfc0b7429d81ba)) (q (w 0xf3e42b8848867f 0x11be0b7808f01ba 0x1e4c3c8885b0f31 0x1ddc42d877089d3) (w 0x13a627483fb0ede 0x19d63c783fb0ed9 0xeac007894b09d1 0x4438183a712aa))))) (q (q (q (q (w 0x13a413d83ce89d3 0x5bc04780ab064e 0xa744a18483082e 0xf3a274c0dd0cea) (w 0x13a409b804d12b2 0x3740f2829f067e 0xcfe14e816f011e 0xf3e461837b1299)) (q (w 0xa74274c99b02dd 0x23c06e833f14b6 0x2614237433f82de 0x10b443c804f079e) (w 0x37420b829d067e 0x272a14ec16f011e 0xfec3b8433f854a 0x13a442e46e98f26))) (q (q (w 0x24a441644e981ba 0x256410f8703097e 0x2a2c007801112be 0x23c0f2833f09d2) (w 0x256423744e982de 0x21742748137009a 0x23c06e81e5067e 0x11ba19fc29d02de)) (q (w 0xff457086c1009a 0x45c215878d130a 0x37419f8427085a 0x3ac42e429d853a) (w 0x37414e83cf14b6 0x194a14ec16f011e 0xfec53e433f87f6 0x234c47c446f8b4e)))) (q (q (q (w 0x110456d821a89d3 0x181210dca65097e 0x23c10d885d0c1e 0xebc1bd82c7027a) (w 0xa7417a80dd101a 0xffc3bb40dd82de 0xff4363416f8d9a 0x16ac2c2429d8f26)) (q (w 0xff433242f5875e 0x165414845a78cee 0x177c2c885fd0c2e 0xdc449045ab8bd2) (w 0x1b1a302c35910ee 0x183e36186c9086e 0x13b415683671369 0x23443f485e114d2))) (q (q (w 0x1494313862d0bbe 0xf6a37bc447081a 0xff43ca477992a2 0xa740fa84370c1e) (w 0x1e441fe86c48c1f 0x20b637b89bc8ff3 0x1e843d58af30f52 0x21263ce87a30f4e)) (q (w 0x2bcc3d486f70a25 0x1eac23a87a70a3e 0x215e1ff877290a3 0x231c4b888bd081a) (w 0x14a423a84a70bfa 0x1b141ff876e90b3 0x215e42b86c8910b 0xf6c468836714d1))))))))) (q (q (q (q (q (q (q (q (w 0x216425382e70bfa 0x11d42948447099a 0x1ff242cc857110a 0x22ec2668a6911ea) (w 0x133441648a38756 0x22ae1c7809c905b 0x1e563ca83fd0d91 0x10dc31fc63f100d)) (q (w 0x1e9c3d08af3081a 0x2bcc23a89a6900f 0x111c29487a10f56 0x11d446f8a689187) (w 0xfec3bb48c58a52 0x6d40ce48cf8f32 0x16962d28a3091a7 0x236e1cc841b102d))) (q (q (w 0x237e39283ff0d65 0x238637783fb0de5 0x1a6a19fc33f0c9d 0x1912471c69707f6) (w 0x1c2a473c64f07fe 0xffe06e86b107fe 0xecc476c2c7102d 0x10fa47ac87b10ce)) (q (w 0xa4a47bc445023a 0xb2c19683810ed2 0x216441688a3086e 0x17844338949060e) (w 0xeac48686170bbe 0x21ec1da81f70456 0x215c442840d07fe 0xe064d5887a865b)))) (q (q (q (w 0x219c43d829f11d9 0x228e47a8408886f 0x234453483670701 0x111c19684ef0c2e) (w 0x221420d88a310fa 0x5bc26686af0a4a 0x22ec170822710ae 0xd9c554432d87fe)) (q (w 0x252427889390c2e 0x102428f85250756 0x228e11384cd039e 0x185c20583670685) (w 0x252427884371272 0x21ec28f85250756 0x89c20488bb10ce 0x22921a1c3ff1176))) (q (q (w 0x11a40b68473159a 0x1022476c2fb0632 0x187c46088ed1292 0x21f420c844709de) (w 0xcb445188df0686 0x1abc17084cd044e 0x21ec29288bb02de 0xcb61ff885710ce)) (q (w 0x10ea1a1c5fb11d5 0x10dc15582bb05ba 0x216443e886710f6 0xdbc357816f1176) (w 0xd3c43d841b0686 0x13a442742dd865a 0x89c28f8525039e 0x2a0c52b8612886f))))) (q (q (q (q (w 0x102c0aa88a5096a 0xc7c234846d113a 0x1494294852d062a 0x7da274c8570a3e) (w 0x13a443780850202 0x239c0de843711be 0x13341b3836f1582 0x22ec35782e10702)) (q (w 0x215c433887b080e 0x5bc16e832d07fe 0xcb617b894885bb 0x10de3ce88c30f45) (w 0x1e8c3d588070f51 0x51c1d5832d0f3a 0x28941ed44e98836 0x13a616e84e90bf7))) (q (q (w 0x13a44b083991029 0x13a6000840905ba 0x1ea44368147086d 0x21661d58949084e) (w 0x1e843ce84471189 0x1eac3d387a915e6 0xd9c1b788770f46 0xdbc213887690df)) (q (w 0x228e1ac881510da 0x106c0a3886f0ef1 0xd641a788591146 0xb8216ec2dd09d2) (w 0xb7400044e9844e 0x1ac41fe870e85bb 0x18fc307485981ba 0x103414e84cd10ba)))) (q (q (q (w 0x1202307c79503ea 0x25c418982cd0782 0x177c46387d9089a 0x98c13284ef0c2e) (w 0xb841c18515044e 0x1034307882d0dee 0x51c23a81f5088e 0x147c2928529053a)) (q (w 0x133442c885d114e 0xb743fc8795116e 0x81c54043138836 0x177c46887e9086a) (w 0x103425385fd0c02 0x51c23a81f5088e 0x106c189834f053a 0x229c29285290ff2))) (q (q (w 0x22dc266885910ba 0x2522103c2dd0f2a 0x21c43f9831385f2 0x12060d681a48783) (w 0x11cc3bf828d0a29 0x1864444846905c2 0x147c1d583130ffa 0x102442e8347114e)) (q (w 0xa741e081f50832 0x13341a3885d114e 0x9341038795116e 0x2524453420785ba) (w 0x11144ea43c1868e 0x294c3eb84410b4e 0xb0442c83470a4a 0x185c1e088a710ba)))))) (q (q (q (q (q (w 0x102c1b384b511a2 0x147c2928147132e 0x217445b8795114e 0x1912307c2dd0782) (w 0x12b40de865307fa 0x89c277861f1182 0x183c0fa844705c2 0xd3c1af8359053a)) (q (w 0x14a445b84cd040e 0x21643ca885d0a4a 0x235a103c2dd049a 0x13140e2820b00ea) (w 0x15ec3f484f10996 0x149429685f50bde 0xed40fb822b0756 0x25c435741f787fe))) (q (q (w 0xdd41ed82e703ee 0x102c20b89ef040e 0x5bc47582a50b0a 0x81c1ba88851176) (w 0x7dc196840883ef 0x81c1ba83db117e 0xd0c196877883ef 0xdd445f83db03ee)) (q (w 0x26bc43d41f7840e 0x7de0fb800085bb 0x205449c89490701 0x7dc1038375117e) (w 0x20541b982dc8687 0xd0c43d877d01b2 0x110206cc20703ee 0x1fa42798445001e)))) (q (q (q (w 0x25c416085250bde 0x17042d282e70816 0xebc1d588710582 0x29bc02880aa83ef) (w 0x105c42d8585036a 0xa7417081f703ea 0xecc2d3822b049a 0x21741d583b5075e)) (q (w 0x1fe41038859068e 0x102406c88a7116e 0x13bc0e284c683ef 0x13a4292852d0416) (w 0x181c300857b0fd2 0x11d445b8447094e 0x265c12681f5082e 0xa744a4837100ea))) (q (q (w 0xd3c1ac88770c0a 0x217429487f903ee 0x3644538859068e 0x102c2c241f7840e) (w 0x243430b85df0bc2 0x8ac0fa82ad0732 0xc4c2d38871068a 0x21641d583b5075e)) (q (w 0x7dc14e88b7040e 0x364453885d068e 0xdc44d541f58812 0x7d41ac88770782) (w 0x364453885d068e 0x13a445d40d9840e 0x23dc27741f587fe 0x18b42bd87e9041a))))) (q (q (q (q (w 0xe9c4de80750c62 0x149429682bb0d5e 0x22141ff80d907c6 0x21f20fbc16f099a) (w 0x22ec35781f7105a 0xf8c20d888503ea 0xaac4a4816f10ae 0x219c06c83eb07da)) (q (w 0x237c4798a1a83ef 0x23440e281cf0c4e 0xd9420584b50aee 0xd9c1e983d500ea) (w 0x147c29283a1074e 0x219c4a483ff07c6 0x3640b784cd07da 0x7dc0fa88bb057a))) (q (q (w 0xfb443388570556 0xaaa0b7c0d907d6 0x1fca0fac3b30f52 0x5be06c816f0806) (w 0x185c105898d09dd 0x10cc2f485df0af6 0xb8411384470816 0x21f445d85850d5e)) (q (w 0xaac3e582ad0576 0x14a429683ff1292 0xb5403a83eb0a4a 0xdd445f80d907da) (w 0xeec15541f782de 0x7dc1ba88bf1292 0x3641f583ed02de 0x5bc20280d882df)))) (q (q (q (w 0x7de20180d882df 0x28a20b7c16f0001 0x23a2103c871062e 0x1fca105c51f0a4a) (w 0x5bc453885d03ee 0xd9206cc0d9080a 0x5be42585850ac6 0x4940da85ab0869)) (q (w 0x111c29285290a5a 0xecc3f941f7844e 0x1f0401e84fc849b 0x1eec32f87010e6e) (w 0x174201ec7750f92 0x3fc320429d824a 0x198a1a1c0fd05bb 0xd0e1a186430202))) (q (q (w 0xe6c4b14347876a 0x3641a380bb01ce 0xd542d28436868f 0x1e8c3b586550732) (w 0xeac1a3894911d6 0x156406c43478836 0xf21a3c34706e7 0x23541b980eb009a)) (q (w 0x240a01ec0d90116 0xe4405f80bb0b6e 0xf41a38375117e 0xdcc19f403d81b2) (w 0xb841da89550202 0xf6170803d068f 0x36449a80bb0685 0xdce17083b506e6))))))) (q (q (q (q (q (q (w 0x188405389010e59 0x13c42ab808b11aa 0x2b9457a8a8902aa 0x44c21681171602) (w 0xdcc4a48119084e 0xb8418783ab0a4a 0x36406e88b3076a 0x2ec07e86a886e7)) (q (w 0xdcc0fa8685126a 0xebc1da80d905c2 0x1a7a01ec347007a 0xfec3c841f581fa) (w 0x1ba42188475068f 0xd1e1a3876e86e7 0x22ca01ec4030079 0xb8406c80dd044e))) (q (q (w 0xeee01e84088703 0x19ec040892513b5 0xfbc155869f01fa 0x3641dd83ed07d6) (w 0x10221e0c03d05c2 0x187447043d38c12 0x255419f81b50102 0x164407e80ff0522)) (q (w 0xd1c374891d0c62 0x254c11380d90a5a 0x99c1f1894301ba 0xb841dd8a3311c6) (w 0xcfe1e08879119e 0xc8c44e80c30aad 0x158c0fb82ab0156 0x10544d5867506e2)))) (q (q (q (w 0x3640b786e90816 0x250c06e895305c2 0xeec519803d119e 0x30e19f83c110f2) (w 0x2044ed8a9101cd 0x30c07e895503ef 0x21e41dd8a3311c6 0x36401e82e10782)) (q (w 0x404321403d8002 0xa743d740c381fa 0xb0c520429d8e32 0x232c06c433f81b2) (w 0x105c17a8908868f 0x36401e87f3068e 0x7de0fb80d885eb 0xd22061c0c305c1))) (q (q (w 0x3a606c80e90606 0xe7c07480490185 0x3642048a3303ee 0x198a074c2f5007a) (w 0x30e17080c305ba 0x13c4279878315f5 0x40434041f78a4a 0x216c33e42dd8cb6)) (q (w 0x191a181c67f0d0e 0xc0c0808657004a 0x24640618b6505ba 0x206a012c2e101b2) (w 0xebc06c80eb073a 0x185c46380248187 0xcbc20d814703ee 0x9606e80d91166))))) (q (q (q (q (w 0x1a140a3c1010cbd 0xcfc0618049004a 0xbd407483ab076a 0x9617080d9007a) (w 0x30e3f98399117d 0x30c4248b6f100d 0x29b43d18a2910aa 0x9415387a90f56)) (q (w 0x25fc1a54025807a 0x1b3a024c0d90092 0x943f983af0626 0x40432a4025807a) (w 0xed4012867b0092 0x9601e82e10fe6 0x10344f6404987a6 0x1e9c57986170706))) (q (q (w 0x284c2b78851100e 0x21b42288b01165e 0x1ea453687ab0f46 0x10b408b82a70852) (w 0x149408c84270226 0x10042cd80dd0a3e 0x36406a832b077a 0x12419685fa8187)) (q (w 0x9417080c30c12 0x1f44844025807a 0x960128000807b 0xecc06c82bb0b45) (w 0x792024c0250fea 0xa8c14f80d90116 0x82c1b283728187 0xbfc061846f0832)))) (q (q (q (w 0x19d4223840907c6 0xa7c46786e90092 0x1fd41d989430702 0x9340004049804a) (w 0xe92024c049004a 0x102404580d9124a 0x12401280d90766 0x99c48e40258002)) (q (w 0x30e53387ca8093 0x1cc439980490e71 0x4440440dd8d22 0x19ea074c0810e06) (w 0x3fc2f541e58202 0x82e045891083ef 0x82a126c53f0521 0x401280d9080e))) (q (q (w 0x28c0fd8072804b 0x3f43484073813a 0x137438b40d98cda 0xbd6197870685c3) (w 0x1ef43bb85730f31 0xc4e3aa87988607 0x1eda196c9910ae5 0x1e4219fc2d3091a)) (q (w 0x443f843478bfe 0x1b1c23a89e28693 0x1af435c86c50d12 0x3cc3214373804a) (w 0x1e433d438181f2 0x25a4362439d8e26 0xf321cfc6bd0d72 0x1db21ddc0250166)))))) (q (q (q (q (q (w 0x1a6a1dec77509b6 0x3bc35a43c181e6 0x198a1e9c6930cde 0x3dc33d43d581ee) (w 0x15cc11f891c87b7 0x243c2e5862708be 0x6bc0ea863d0ffe 0x196211fc02508ea)) (q (w 0x96c1a343fb8df6 0xb843dd43fd8e82 0xffe37d864a85c3 0x940d7837f1645) (w 0xc8c42583f886ff 0x1d02200c9f3082a 0x1b32218c6bd0782 0x29e221bc6ab01e6))) (q (q (w 0x1c9c081446f884e 0x131e04089108207 0x67a274c0a70aad 0x9409284e30ad2) (w 0x162c2be810289e3 0x96c2bf41038b12 0x96c3a444fd8e7a 0x263c2e2837f0ae6)) (q (w 0x8fa28fc025035e 0x1d2c3a4823f85d6 0x1a9411f86a28a4b 0x13f4274851e8a53) (w 0xe1c0d7898f1112 0x13a601283e3047a 0x13a4363823f0d89 0xf8c4c7888909fa)))) (q (q (q (w 0x9411e8387035e 0x1374328870a847f 0x1c32274c6b90eea 0x944e7452d917e) (w 0xfd41fb8a668a7f 0xd9c1c688bf0742 0xbac23a853f120e 0x227c2ae825b05c2)) (q (w 0x19442b7c02507c6 0x14b22bbc23f09d2 0xfdc12d853f06ce 0x1b1c35a86c507ea) (w 0x8fc274857706e6 0x147c482423f87c6 0x79c26b437386fe 0xd9c2628847072a))) (q (q (w 0xeec0ad81c500da 0x219450082450486 0x18c431385910a82 0x1dd427e825b09ba) (w 0x1da43b8876f0e7a 0x1b605984af07c6 0xdcc036880d0add 0xe1c1f1823f0166)) (q (w 0xb24504406d847a 0x1eec12d81e79466 0x1e84370879f0f6e 0x14a414a82eb0a4a) (w 0x222405683cb09fa 0x263c1b985910b8a 0x940d783e30a9e 0x9160468910847f))))) (q (q (q (q (w 0xa5612183c50a2d 0xdce3a784db0e8d 0x1504313829504b6 0x2cc1dd85cd10ca) (w 0x8fc41b824508b2 0x105c425858506ce 0x8f41c383e300da 0x8fe07b867680db)) (q (w 0x28cc15d83a7010e 0x1e3c32886bd0782 0x189c3ff84c109b6 0x1e343a083fd0f2e) (w 0xe1c0d783e300da 0x1dba036c025047a 0x1b414ac2d3067e 0x984056837e80db))) (q (q (w 0x22240f38696815b 0x153c4c780ad0b22 0x1d4c3b481af07c6 0x9412d876b0dae) (w 0xd9c173854283cf 0x212c2c2836504c3 0xb4e4f9841508e6 0xcfe01283e30f66)) (q (w 0xcfc0f382d30779 0x1dc439e877504b6 0x9411e838707c6 0xc3418889e483cf) (w 0x89c427817d0682 0x134c36382450e32 0x146428b82c90166 0x1a9412d8a3306fe)))) (q (q (q (w 0x11543d1875f0e96 0xf8c056806d03ce 0x22242e2854f0b22 0xe1c31e85b1131e) (w 0x5f601281af047a 0x135415782990fb1 0x111c05b80b508f6 0xdfc28c85171412)) (q (w 0x1a5412d8a010d42 0x1a4c200869d0d16 0xf8c056806d03ce 0x263c444854f0b22) (w 0x8f41c38873125a 0x2d6012817d035e 0x1b7c51982c908f9 0x178205bc79d0eb6))) (q (q (w 0x14e415785dd0822 0x111c3e987d11412 0x6bc1f18a01016e 0x113205bc47b0846) (w 0x178c4468299952a 0x1c1c3a38a330592 0x2dc3a286d50e76 0x11e426a84d313e6)) (q (w 0x146428b84730846 0x164422a84af07c6 0x24b44c788890a9e 0xb4e01281af10e6) (w 0x942c989dd1365 0x20424a89e8861b 0xd063a2822105ea 0x167c44682990a71)))))))) (q (q (q (q (q (w 0xd042de84ef070a 0xc343a3844710c6 0x1cec3838a330592 0x97c3a287430daa) (w 0xf8c169825b04ba 0x1b40f38455095e 0x185c2fe898f0b8a 0xe1c439892d0ffe)) (q (w 0xfd40be81af047a 0x91401280b507ee 0x1ad403080b684bb 0x145c05984d509a6) (w 0x12bc1f1837f0a32 0x22242a7859108aa 0x6bc439892d131e 0x102c2f04061804a))) (q (q (w 0xe842c280b7855a 0xc341dd874706ce 0x18412d87450d6a 0x2d41fa83f704ba) (w 0x1b40f383e302fa 0x21cc496898f0b8a 0x940d7823d070e 0x2cc2ab86ca80c3)) (q (w 0x1d3c12d837f014e 0x8f41c383e300c2 0x123412d874a80c3 0x3cc13e40b5867e) (w 0x20dc3508747048a 0x2d403084db0802 0x9820bec06d03ce 0x164c12ec9b308e6)))) (q (q (q (w 0x1d2c3d7825b13e6 0x97e01283e30f46 0xf8c4f9825d0a59 0x94081425d804a) (w 0xe940438b508207 0x189c43283cd06ce 0x1d6c3cd81af1412 0x1d1c01280b30dbe)) (q (w 0xb2413e80b30206 0x20dc3ce8a33048a 0x8f41c383e304ba 0x5f41fa83f704be) (w 0x79c05a806109b6 0x854050410380da 0x121c23183a7022a 0x28cc4f984150576))) (q (q (w 0x96c3a2889f0e8e 0x136c0be83f70206 0x1b40f380b500c2 0x91407986ca8207) (w 0x18420086a9106e 0x1d3c03681e7016a 0xaf4381417d8206 0x28cc07b8685010e)) (q (w 0x20dc12286cb0f52 0x5f41fa83f704ba 0x184081874f04b6 0x18603681e7016a) (w 0x2d611481230419 0x1e3c2d482af0051 0x11ec26a89f3021a 0x145c14d835308e6))))) (q (q (q (w 0x16c45008a090a32 0x263c31e85911112 0x11540d783e30a9e 0x123436d878b0eae) (w 0xa6012825b0ece 0x27cc1b2832305fd 0xa442284db0f1e 0x1e5c3c9823d070e)) (q (w 0xa603680610e82 0x18648e886b0ae5 0x14ea036cab90d8d 0xc0c2e2898f101a) (w 0x6bc1f184010626 0x1ddc246823d070e 0x40e01280290f86 0x25a42e2830d0f79))) (q (q (w 0x1f0c24687ab131e 0x3dc3664123804a 0x5f6043808d0d0e 0x5f4091c53b0245) (w 0x14b415d8367074e 0x40c1fa83f71466 0x8f41c381af07c6 0xa43cc87770f56)) (w 0x81c0290ea2 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,214),(1,1271288134118283426971757827006145081196797986),(12,891813343278653576),(16,972888030699503764),(18,95),(19,309520677302469797786337919024),(20,601705660287981833731078856763),(25,111611974123661),(28,302093036956018486206422925338),(30,13892837529),(35,127005405601937),(36,114852565058373786924490781),(41,113811735830687),(42,95663820357678),(43,127558852329623),(48,309519165923766794971609792538),(53,427414925892076731037272061131940495179816),(54,1053929182612791326),(57,7969948288735704694920),(59,113813010899089),(61,117570471175457090184601610),(63,100617059295386),(79,511845826872498372792515987967441275166768),(80,133605830852786),(84,12765709898993713274909),(85,133604085973038),(86,4928935055573768683382034779299869),(87,14942272563556993196059),(90,767559398716874619215617007638),(91,13208891183300980121703),(97,601708682971479263127449272524),(108,837755302798958650),(110,114856586777371566439669818),(111,1094498968896454834),(113,16242098295),(116,14429708441),(118,118210855952538),(129,601708682713220342495888130107),(131,247607957310063223079140941863),(132,37783396502000237560561704),(133,1094503917571219657),(134,14905419600110310195234),(143,36876037950893978760372238),(145,2709854997757185609343901002687823965323911230),(147,11437733493362508881970),(148,35667259705234688779370543),(149,15638077608),(150,8670811988390934077609),(151,96768768680081),(152,15200409884801337065520),(154,4505254168279410255556399132841752717999538210),(159,127008761110703),(163,79172890796057),(165,7674629255566067875980),(172,963870386419859479),(176,7261402255264286212044450997657647),(177,10994736874783114616842),(178,10994736881380184383498),(180,1040455770481934478),(183,8966176091094768132296),(184,1053945129088696474),(185,916112505662629223798567223346),(192,1026919682966642856),(195,96217939001489),(198,130307832553614),(201,1941645),(215,516155),(216,118209849516191),(220,1040455771153162409),(221,911160443310917281639444193328),(227,103916131229862),(228,32340979549718945017839630),(229,1089956879851757596),(230,15705260155),(232,117572279005929654859350026),(233,819740898450939932),(234,15643401989337689866299),(235,11289920815357093109778),(241,133053592027315),(242,125904282460177),(248,118209916428351),(250,125904550895641),(251,6641602578040792555537),(257,16242131067),(259,70730683838633239379574991),(261,14497276063),(263,7017998479299053705295269300813850),(269,40379986145916227773438749987652812950),(273,302093036956018485656063131674),(281,7505368051775523558423482646446162),(287,981868287690809375),(288,11585104750433446281258),(289,11585104750433446281242),(291,11585104749883086422042),(294,13613989894462315626544),(300,85766269542459),(312,127007485984943),(315,10603733055),(316,101167351980185),(317,133605830910135),(321,10603716655),(324,133601266884638),(329,3689727159996663791687),(330,15705161839),(331,70730203759347282951561278),(334,767592344306723451577204883503),(344,16242262139),(345,1058448728514674833),(347,940872213290302521053276504121),(360,1058458625931436205),(362,8412710711340798935190),(363,1094502817254269129),(365,126457662529583),(366,83572548304961),(367,302093036956018486206422990874),(368,128655075237994),(372,8929264583050610270409),(374,127007620407462),(375,12765628834200420605963),(376,842269349196734606),(377,12175328513094859710474),(378,100065759199289),(385,104580717454789896468922394),(390,57494040025132941201884321467547222107),(391,100065759207481),(396,129207784546474),(400,6494028618853308809352),(403,9664077871),(406,20273120532432348835753702309352685594),(407,10201014327),(408,95667712679960),(409,20273181387089707052892361249954070575),(411,1906744597028558015456429025345550),(417,85772108693569),(419,114856586921469712085499964),(420,14497276047),(427,15369650290),(429,12416393279),(434,129207784677578),(437,13825335343),(438,2454443928497568840749750063251470),(441,15436013632),(448,85771571175455),(451,14631256187),(454,100066028085276),(456,8412701705241055789210),(457,15680241429891399876656),(459,8117490716677812420753),(462,1031424380426772503),(463,4746623651377128717759546602799134),(465,128452869835063674763034666),(472,1026940026482163865),(476,125358889861273),(477,104576584816600607743238175),(478,126457662595150),(479,8080633257327412322444),(481,2150183021712667094620374800023562),(483,3630925213822104616024803016900663),(484,127008090284191),(487,1089990971021189270),(489,86871888822336),(490,702645109115838492),(491,1089973376687399062),(493,125904282460191),(500,247616118703174372530829410332),(504,128658095661223),(505,8080597228530393317516),(509,1053929734247628816),(511,837756952133451792),(512,73450914551756390441533596),(519,14630740080),(520,194621209395299),(521,12282306713),(523,15705358563),(524,16242229475),(525,16242262243),(527,1058470169796755610),(530,747786514375139103323181146126),(536,119857371906138),(539,86871888592961),(540,927841584031473721),(552,6715425585332478287929),(553,15638003880),(555,7969952807728763314312),(556,126454441369630),(561,127008761258150),(567,1058471821144867020),(571,153825742750172195952898288667683769876514),(574,2535581007851665260734022372622370),(575,13429788191944845434924),(576,96218677297201),(577,12282224785),(578,118209782210705),(579,15906472108),(590,1089971175985963038),(591,15704998011),(593,113647513383783458478178360),(604,12322906976431257542726),(606,128104850071694),(608,119858982215770),(611,118761685508249),(612,972869339001815176),(629,517290344743235864994702917160069933506608),(632,302090618845980721978479558670),(642,13577785482349537607728),(661,1089973374606598168),(662,73450766910246507417059532),(663,15643388478538807754814),(664,126456320417850),(665,120407194837134),(666,2711851),(667,14315123789751604543522),(668,15089887040847405711394),(669,12214829175),(670,3449143),(671,309519165923766794971811274812),(672,3547451),(673,309517654286876930768894509116),(674,3547423),(675,128653464657950),(676,14647165183078376472610),(677,16241868923),(678,117659825176744),(679,15938536383718160580670),(680,12215107647),(681,119856432111632),(682,133055538217083),(683,1302682),(684,14429708433),(685,129758144315435),(686,12214788208),(688,842269348257308817),(689,1026942225236975816),(690,1035927980054863896),(692,11179276412701096263742),(693,6369280803736156874078517545369659),(694,3547439),(698,3383607),(700,810742502202146832),(701,3547447),(703,114856586867424867289514044),(704,1094477526070509711),(705,16242229367),(706,133605831114962),(707,1094477526137757847),(712,3547457),(713,8966176092744169717970),(714,511845826872498372792515987967441006690352),(715,3187043),(716,15638143153),(718,14942313105852063088706),(719,15052993570294320398402),(720,118761685926041),(721,118761685827743),(722,127008761389254),(725,488666250540365522891256685519419453407280),(726,3023183),(727,3481935),(728,3514703),(730,1049452525919731854),(732,2474753588802381284501911199268920),(733,3285347),(734,2474753588802491960462753829208120),(737,8966171588592034848951),(738,3416411),(739,118761685852319),(741,3514715),(743,1044962122311065775),(745,1089973376687325334),(746,160631556181250641396912691026179830186022),(747,1040451374918820039),(748,11208482966),(749,73450729890642175456633005),(751,3383655),(752,13208413754460270772294),(753,2535600817311215543840439949131810),(754,20771662180299868307491891451347566654),(755,810742502201974899),(757,810742502202245148),(758,3416427),(760,126459206115447),(761,104575551798932480008347677),(764,8966176092744169619654),(769,711635265403674654),(770,8966144558749409992854),(772,125359158419656),(773,3416435),(774,3449203),(778,1393962652810188412132481321011536066955976766),(781,13577348635934797389872),(782,96217938968721),(785,1089998115900416150),(786,12765561280205473407007),(788,309520677302469803284835729470),(789,14056968488199786315838),(793,14430150866),(794,1089998115900416159),(795,2535603293493636254492482014511166),(796,1000289707586632952700958244898),(797,128650847273063),(798,15790962431128484167742),(804,100066162507830),(876,8929151952371149299727),(886,118208171557006),(890,118761685901462),(892,1053962723422486682),(893,10671562897),(894,91280208662807758449795086),(897,118210788794518),(957,68915671633582329186009230),(960,86871888592921),(963,1040455771018879144),(985,15436726383),(997,1094495120471548102),(998,95667176218673),(999,684613671666475032),(1002,125359158403281),(1003,1026938926232289433),(1004,108203325463028289376108614),(1005,111227595520068409375907920),(1006,15436464239),(1007,573075883649696088432383189173180679249958),(1008,128657491705979),(1009,91580484762862695966588966),(1010,8255373427),(1011,102816283074587),(1012,3449209),(1013,96768768598161),(1014,968374536943951935),(1015,1094503917369909463),(1017,118761685909711),(1019,3383599),(1021,12215238719),(1023,15237560108917197619262),(1024,15532703510497325678648),(1025,8707921672962785788108),(1026,111225787599531549674766416),(1028,118208171548814),(1029,3481959),(1030,127008090284215),(1031,302093943871829718097587798078),(1032,118209782210623),(1033,1094501717473976503),(1035,1040456873416392902),(1036,1094495670428688586),(1038,127005942538393),(1039,886427939908814077713378500706),(1040,1058448728514674830),(1041,1094477526137757846),(1042,1040450824223269030),(1043,8670739917045080899614),(1044,14429839519),(1045,119855022694464),(1047,102266795728959),(1048,1099011914171326642),(1049,15436791927),(1050,119859250683968),(1051,15436529783),(1052,7018293144695921301700897181007898),(1053,1040440377856114857),(1054,118209782366383),(1055,1053968767246000158),(1056,127558852591791),(1057,113812742217870),(1061,133605831188693),(1062,118211594076249),(1063,11806479192865622130736),(1065,14020088512500382261301),(1071,126034464712438064106168349),(1072,1053956124741918895),(1073,13577366650333038239821),(1074,3383643),(1076,3416379),(1078,1058470171944542412),(1080,1040449725382910154),(1081,15495814525949131341886),(1082,3481903),(1083,125358554357967),(1087,113261912449102),(1088,100615985512601),(1089,104577802436819111333552210),(1091,927825091357057055),(1092,3416445),(1093,14020088509752073224252),(1095,98967590600828),(1096,100066162303006),(1097,113260301770782),(1098,133606032556210),(1099,16309330098),(1100,1058448728581857446),(1101,10603716638),(1102,1062978718233223343),(1103,12214788160),(1104,1094504467595583658),(1108,128653464559646),(1109,7969952822571901829256),(1110,1053955573106466846),(1111,66527500755008),(1112,7047274560),(1113,12215115830),(1114,11678236735),(1116,886401642488316187993707167782),(1118,8929278060856559296542),(1119,16309330130),(1120,3481969),(1123,3383659),(1124,66498742345067553988214924),(1125,127007553347743),(1126,309521584070634995852476137528),(1128,3383667),(1129,747749939941350263593151807502),(1130,120409073901718),(1131,127008023134358),(1132,12416630957),(1133,599233709697994210938191503560),(1134,3121515),(1138,102816753819802),(1141,8634067138824709456076),(1143,6899798441129872670736),(1144,86869271273502),(1148,916113412504594915006008148018),(1149,1053944579131490446),(1151,1058470170937868475),(1153,14429708430),(1155,37782916783065480691146781),(1156,13892837526),(1157,1058466322848465038),(1159,3481963),(1161,32644945066126123295170586),(1163,13873000948671133188152),(1166,14020088508102268911676),(1169,118211393167510),(1172,12416557208),(1173,13577366650333239574576),(1174,3449191),(1175,118209782210714),(1176,1040449725315760270),(1178,129207314784410),(1179,1053968764360220736),(1180,129207314825421),(1181,14430126247),(1182,711654507393826841),(1183,87420771614784),(1184,118761685573782),(1186,118211795796118),(1187,1094503917571063974),(1188,125358889951436),(1189,747680009636225049),(1191,8080646800015419990166),(1196,1094477526070509718),(1197,1094477526070542490),(1198,1094495120471548054),(1199,14430126223),(1203,2474753588802602672452393478111288),(1204,35667259696244533498601534),(1206,986391685037965471),(1207,1094477526137757874),(1208,13356005721448725102666),(1210,68916704768358342830153928),(1212,114361021636748),(1213,1040449725517127830),(1214,14765719633),(1216,111225640025578960065142825),(1217,123617277192009961460531234),(1218,1099011914909311159),(1219,102815008792718),(1221,134156727762995),(1223,15348240573359454928958),(1226,15200680133768086650940),(1227,1040450275608510671),(1228,15571149026),(1230,2474746160557867156877481502982206),(1231,12349530290),(1232,101716705263788),(1233,896342341883292443312474710090),(1236,2474746158743703448008567464280086),(1237,14497276114),(1239,13960339658),(1241,1094503917571113162),(1244,14429708442),(1245,10671571087),(1251,2535600816102142132265419658395682),(1257,8006855317920656318642),(1259,810743601982406719),(1260,127558852821031),(1261,972895731106177177),(1267,8929206035155875651785),(1269,11812593834),(1271,133605361385687),(1274,127008090284182),(1275,1089973926376063130),(1276,118761685852310),(1279,1090000317138518221),(1280,96718677800186443045756969),(1283,96718234826099057001693225),(1284,284378989985809742634159955213967892797199856072884258),(1286,1094478076094898330),(1287,133603213639863),(1289,1044962122311327951),(1290,127008761233559),(1291,1026938926433222798),(1292,129207314809039),(1294,123616834470152191827386402),(1296,1026942225639629000),(1297,114363102470286),(1299,1058460275534569670),(1303,133055538471123),(1305,125359158263965),(1306,100066161770521),(1308,1058449279075868826),(1309,1090000317876617386),(1311,12214255646),(1313,8670987648019868377263),(1314,819754099772031030),(1315,936858133631975564),(1318,118211460325521),(1321,118761685827751),(1324,113813011087535),(1325,1089990971020722319),(1326,1040432681274695830),(1329,13893034143),(1334,125908511481958),(1336,15503999119),(1337,127008760971415),(1339,101167352037535),(1345,927828394320977935),(1346,129207985979598),(1347,127008760987814),(1348,1089970077414260850),(1350,11745353881),(1351,133055739805907),(1353,810742502202261534),(1356,8412557569709665771688),(1357,102816753819818),(1358,98967590600768),(1360,833262149740863630),(1361,100617059385486),(1363,73147945028897312072712335),(1365,833262699832221838),(1367,819754099772031039),(1368,100066027626524),(1369,1491007),(1370,119858981978175),(1371,121510666248348),(1375,56523923687580201645121566),(1376,125358554357905),(1377,11812593815),(1378,111611974221965),(1379,13577312602188096602159),(1380,995405479415865374),(1382,111225640025577860217970735),(1383,711654512695713822),(1386,8043492043707663343646),(1388,990912328639144093),(1390,62871632790782746050044046),(1391,126452159619177),(1392,8707921672960638042284),(1393,101167352111263),(1394,129207784276138),(1395,1089997561312190569),(1399,1094498966815842487),(1400,1026942225639727261),(1401,16242221173),(1402,1089970077414260853),(1403,124806650757288),(1404,8412557571359201657000),(1406,113643491687329515422146616),(1407,129205167063215),(1408,1099011914909573335),(1409,990912328102273181),(1411,1094478076094898346),(1415,18777373889419200718953653516160606242),(1416,113811198918822),(1417,824256600089018398),(1419,11208474687),(1420,936862535504175246),(1421,7932924197298468274200),(1426,309521584070634995852744572988),(1431,1053941280395296874),(1432,927840490828922958),(1433,8486430115490425069607),(1440,1035926881885814886),(1441,1035927977906790439),(1442,14698373279),(1448,1035914785915191361),(1449,1099011913835569335),(1453,824254949747793983),(1457,129207784399023),(1458,12550660253)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2242575 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17144c784db0f91 0x1aac4d583670be6 0x8f41c381af07c6 0x1f0c3bb848d0f32) (w 0x9401481030f6a 0xd9405b83a082fb 0x1894181836705ce 0x171c36680b30776)) (q (w 0x263c43985c5125a 0x6bc1f187c909b6 0x12343cc823d070e 0x943da87c30eee) (w 0x40c3d5817d1466 0x3cc1ea40298052 0xa62018028816f 0x25c2072c04101c9))) (q (q (w 0xd9c4b4410385d6 0x105c26d858502fb 0x79e3de87c90f6a 0x193a10ac63b0f59) (w 0x8a639e86b901f2 0x1c1a122c2bd0fad 0x9444f82f51352 0x109c214899884bb)) (q (w 0x9862f887a884bf 0xa4213ec08f13f1 0x294c2314299836a 0xabe20a829b8576) (w 0x1dac45f817d0f41 0x1ad442f898e82fb 0x1cf444f87490d26 0x102c08142d3804a)))) (q (q (q (w 0xc4e46385850607 0x37429f862706ce 0x1a44390873304ce 0x37639287310e72) (w 0xd0a19fc93d0cc9 0xd0604580eb0082 0xd0444f832d0e91 0xcb60128557014e)) (q (w 0x2de1e980b7067d 0x19342428ab30659 0x1cf4337869301f6 0xa540e680b70682) (w 0x18ac2bf432d87c6 0xcfe012829510fe 0x1b1c448862b0091 0x9407986cd0d8a))) (q (q (w 0x17b426589a28687 0xbac4c785e512d2 0x1a8c1c686a506ff 0xb4c1a186ab0d2e) (w 0xb4e01282951566 0xd0e0438941043d 0xed407482d303be 0xa41f180dd065a)) (q (w 0x237402440dd839a 0x1a4439087330206 0xcb639287310e72 0xb4c4ed834104b9) (w 0x7141968b531566 0xb54262840b00ea 0xe2c1ca884b075e 0xa5406e82a9054a))))) (q (q (q (q (w 0x37601483e3039a 0x3cc07f83ff0d65 0xa4390869101b2 0x9761c5863281b3) (w 0x15a2169c2f50b79 0xc9c4cf819b106e 0x9bc0a588e51506 0x55406082510692)) (q (w 0xd9423682d1097e 0xc9418e87b31356 0x36444e88b50156 0x9741fc8323062e) (w 0x9406e8ab70802 0x121455982d28157 0x1d1c27c80fb0c9a 0x1d2c337869306e6))) (q (q (w 0xed41a087510e9e 0x366012820b0756 0x1aac12ec0f30ea1 0x2ac27c8ac904df) (w 0x100406c80b7076a 0x39a055cab701ba 0x19dc404808111de 0x3cc07e80ff0d7a)) (q (w 0x1d0434d80290e52 0x941bf40ab8156 0x3760ee8a9881b3 0x942168cac313e9) (w 0x20f206ec25301ba 0x2604084425383be 0x243c31381030a26 0x9942e488651182)))) (q (q (q (w 0x11d4175853f0796 0x2bc429642d3804a 0xd9c16ac3f507ee 0x1c84399873705a6) (w 0x1cb439287310e72 0xc76217829507c6 0x263c12885c51105 0xa5419f887f04ae)) (q (w 0x243c0814325804a 0x25a41e5855d0b92 0x2822196c02505d6 0x22242c483cd0fce) (w 0x1edc4c787ff0b8a 0x1e7c3dd874905c2 0x48c196875d0dc2 0x12fc51982c9064a))) (q (q (w 0xa541f1840b084e 0x941b383f707ea 0x118c29e812685c3 0xc945198873038a) (w 0x1cf43ba870b10fe 0x9414a83e30ed6 0x100c14d8a32824f 0x1e8c16987a88537)) (q (w 0x48c14d87a10e8a 0xd9c1708123824e 0x94c2018ab30a5a 0xfd4217829507c6) (w 0x1fec170412787ee 0x49c21382d51026 0xf8c3fd812284a7 0x49c1fb842f052a)))))) (q (q (q (q (q (w 0xfd4129858506ce 0x227c06c41239026 0x3663a887490e96 0x2ac0e681230639) (w 0x9ac57b41238052 0xb1c09d8442824f 0x1f5c11f86bc84a7 0x28cc15d878d0792)) (q (w 0x1d043c683f715e2 0x1ea2091c0ab0246 0xa14390423f89ba 0xf2c2e488c10c36) (w 0xbac23a853f12d2 0x1ccc39b872f0a62 0xf8c39287310e72 0xf1c1d34285804a))) (q (q (w 0x28cc13982bd064a 0x1cf421c870b15e2 0x9414a83e30ed6 0x99413186388537) (w 0xf345048595015e 0x185c22382270592 0x171444485890bfa 0x1eb438b87b71466)) (q (w 0xa5c370879f0f76 0x5f44c787ff03ce 0x15441cf896901b2 0x9ec41b829b16ca) (w 0xd9c142829507c6 0x48c20b884b0b0a 0x9401480ab039a 0x167c05a898281b3)))) (q (q (q (w 0x134c1a88075068e 0x1c3c1d388890a7a 0x263c43986370c52 0x2d9413b827b057a) (w 0x1b6c3c58757039a 0x111c3c8879908ea 0xb243cb84db0f26 0x2bc45198741004a)) (q (w 0x1e3c3c6841707c6 0xa406c87670e52 0x2d609182950156 0x186c50e88630b3d) (w 0x7bc2698511088e 0xc3450484a30e5e 0x22242c485fd0c2e 0x89c4c787ff0b8a))) (q (q (w 0x1cb4382882f09ba 0x1cdc391872b0da6 0x94399848d0e72 0x2bc451982c904fa) (w 0x2ac1f183f507ee 0x1c9405a83870e5a 0x290a06cc0290e42 0x5b412789ab097e)) (q (w 0x95425f89aa8247 0x252409180c9083e 0x5b405583f708de 0x5f606c8123816a) (w 0x97c0b78af1055d 0x111c2ca416f882a 0x1db421c8a09036a 0x1d4c36b87770ee2))))) (q (q (q (q (w 0x16244c788890ed2 0x1ecc3ff86170bfa 0x1b0a0f3c025106e 0x234a0f7c65701f2) (w 0x1b2c3e08b43007e 0x32412742858eea 0x7140cf815504aa 0x1b1c14e8125007e)) (q (w 0x2d42064c7af0e32 0xd942058161048a 0x21cc49680b505fe 0x27a0b0c0250f66) (w 0x1c4438a8a09088e 0x58438f87090da2 0xf8c0f380c9036a 0x28cc16483f701b2))) (q (q (w 0x16244c7888900aa 0x14f43ff86170bfa 0x1ecc297887510e6 0x2d40be816f106e) (w 0x15414280250156 0x20dc3d9852f10ea 0x2ac05a817d02de 0xbfc1b2409f804a)) (q (w 0x22c409284350816 0x2d9404f87470e0e 0xfdc06c8873125a 0x2d40b788370f66) (w 0x5f43fd80550156 0x89c3ef409f804a 0xfc5b286cc8193 0x4940648567033a)))) (q (q (q (w 0x1c7c3e48adf036a 0x103c3bb87510f6a 0x1fec02a809f09f2 0x5bc41b87b301b2) (w 0x9405580b502fa 0x2ac1fb80b508de 0x2bc413e8a32813f 0x27c0ef889702c3)) (q (w 0x66a04fc0d90156 0x102c3f140d99506 0xa44286850482df 0x3242c6860110e6) (w 0x1e3c09281b5088e 0xabc37987b30f26 0x2ac5788a330246 0xa4394878d016a))) (q (q (w 0x89c55a87990982 0x27c3cb870f0e82 0x3e43294029804a 0xa43c68160816b) (w 0x1b12014c0ab013e 0xe04567409f95aa 0x137427087c48157 0x1c6c26c871c8247)) (q (w 0x2bc417441618246 0x94070417d9466 0x79e01283ca81c3 0xce213ec02507a1) (w 0x9419d4285804a 0xa6e0128334852f 0x150a14ec0250679 0x9446642af804a))))))) (q (q (q (q (q (q (w 0xb4e01289a88577 0x259a16ac0250ffd 0x9430a42e1804a 0xbfe012854e85d3) (w 0x263a186c02510e5 0x9431e431d804a 0xcb6012852e864b 0x241a111c0250445)) (q (w 0x9402a4335804a 0xce6012862880ab 0x203a19dc0251339 0x9419b433d804a) (w 0xcfe0128636866f 0xb7a1a3c0251649 0x940ea42df804a 0x4a6012812883ab))) (q (q (w 0x47a013c025004d 0x9401c411f804a 0xd9601285bc8073 0x20e21bfc0250b71) (w 0x941994381804a 0xcce0068aa2804b 0x19321cac1a700a9 0x6a402a40f581ea)) (q (w 0x79e17381e6873f 0x5f21e0c00d14b5 0x57c19b417d87de 0x13402a415f85d6) (w 0x39c5538622866f 0x38c046858301d6 0x106a1e2c1230e36 0x2be40a481b9025a)))) (q (q (q (w 0x4e452e821f1252 0x21c1da89f48273 0x48c38d80e30b06 0xf1407b86c881c7) (w 0x38e3a680e30d06 0x1102091c08f0de9 0x151417f41b9888a 0x41c0ce43c581c2)) (q (w 0xbfc16f80390ada 0x1e943b986d90936 0x2822083c0e30ec2 0xbfc16a85910c4e) (w 0x39a1e3c1af04b6 0xf1c39a80b900fa 0x38c37187610f4a 0x3e436487c707c6))) (q (q (w 0x1efc1f782030592 0x1e9c07f86a71466 0xf43b9848d0e9a 0x3e436487bf0f8a) (w 0x1bec1e3c74d0cba 0x1e9c5118a328797 0x11402f43cd801a 0x10141e6809d0196)) (q (w 0x1a9c51980230806 0x1d341e586c901e6 0xb921e6c7a7078e 0x16542228ae7057e) (w 0x189c504828d0516 0xb542c885fd0c2e 0xf343b9848d05fe 0xb2401182030f8a))))) (q (q (q (q (w 0x28cc1f784050806 0x1b2413b80f30d4e 0x1d843d287a70796 0x1f1c1f180e30dc6) (w 0xa2e3df83c70e9a 0xa3615889ff0405 0xafe20483b50f09 0x222418e43c78516)) (q (w 0x152c12d80388797 0x2b9405e81550e6a 0x12343e380e31006 0xf3605387bf0ee6) (w 0x106422081510255 0x4c00a88d9079a 0x1d34052809d0106 0x1bf21e6c06f0036))) (q (q (w 0x78c37f8255007e 0x8dc0a288210fee 0xa44544826d0b12 0x16c052822103f2) (w 0x33412b818f00b2 0x63e037874d019e 0x121c0c9819101a5 0x1bc0c783cd0323)) (q (w 0x3cc01386a70f72 0x123437d86c904ee 0xd84560835f0ee6 0x38c1e3834f080e) (w 0xa2c3e387bf0e9a 0x11c573418f8f4e 0x6441e687b90672 0x1b2407986a700de)))) (q (q (q (w 0xd84560835f0df6 0x1f1c071834f080e 0xa1c3df81b500aa 0xa2c0c781ad0e9a) (w 0x64e14582bf0f4e 0xc4066809700cd 0x2aaa04bc4090772 0x2940fc8a8900b2)) (q (w 0x334067805b005e 0x25c2038ac100de 0x61c36480f30d4e 0xa1c0da80550326) (w 0x1e9c3df818f035a 0x4c2017c28b0e9a 0x155c364405985aa 0x1d34017865d01f2))) (q (q (w 0x33e2c882fe812f 0x96c2e981070e35 0x3ac01e87c7001e 0x2a340d786ff0366) (w 0x2ec03e87350aaa 0x1a9c04b80a70172 0x197407c80ff0d92 0x1cd2017c74d005e)) (q (w 0xf63e3884f16ca 0x1dcc3d8835f1195 0x1f63df848d0916 0x1b242a58041130d) (w 0x1a9c080865d01ee 0x1d34017868301fa 0xf403e80ce812f 0x158437f403d81c6)))))) (q (q (q (q (q (w 0x1f60d782750e6a 0x6b40da87eb00a9 0x1efc1188097007a 0x3f4353807d0f8a) (w 0x3dc36481010cba 0xbe3a6802f0d06 0x193201ec0bf07bd 0x23c39f407d81e2)) (q (w 0x2c5c10e40978aa2 0x87a04bc551012e 0x13ca05dc551162e 0x25c1108527115e) (w 0x764108877a820f 0x22d42a880970176 0x4c63a281af0e42 0x4b446881730e91))) (q (q (w 0x8ec08381490c2e 0x257c1d583670e9e 0x1d1c39f81310692 0x77c0ec874d0272) (w 0x14843a280bb038a 0x22d40d787210a4e 0x2ee04b835b0aa2 0x84c45a883d0e7d)) (q (w 0x25e04b85510176 0x2aca05dc5ad0509 0x25c39f81079022 0x4b618782f4812f) (w 0x1094397811f0e09 0x4e613b80968263 0x200a0b9c7fb00a9 0xcb20c3c469062a)))) (q (q (q (w 0x98c4e3418f9182 0x78e0de84aa8327 0x58a056c3e70159 0xb418582f30a6a) (w 0x90c1dd827d02f2 0x18442a085cb048e 0xb605984bb0c26 0x58e14a84150f65)) (q (w 0x5e6021801b00c9 0xe5a108c3a30659 0x4540e1421387ee 0x243c19642478222) (w 0x11d416a899484ef 0x12bc51d427d89ee 0xa2e09d8b10850f 0x84215fc5b10649))) (q (q (w 0x846249850305d6 0x75c20885bb0ae1 0x824106843500d2 0xf2c28c4069824a) (w 0xd4c1a8859e83af 0x6bc28082d485e7 0x96c27d81d685eb 0x13d4266833e83af)) (q (w 0x196c07c874a8617 0x4e418e433f8d8e 0xe5e1da800086a3 0x1d2213bc27708c1) (w 0xeee35183a381e6 0xd21e3c3b90811 0x17c15c818b1466 0xd7c022801b0696))))) (q (q (q (q (w 0xd7c1cb8409062e 0xd41af89ae806b 0x13840e78222806b 0x6660da81988447) (w 0x191215cc48b0649 0x38a18bc64101ee 0xa0444d43cb89be 0x2ee05d84aa8503)) (q (w 0xe7e0d681b5073d 0x36609c832701b1 0x24aa1e6c41911fd 0x13d434143d1836a) (w 0x9d404b43d38d0e 0xf56160800084eb 0x11aa0f7c1ef0e8d 0x122c17f43f982da))) (q (q (w 0x514472811a87fb 0x24ac240805487ff 0xa041e2440187a2 0x814559428181aa) (w 0x226c53186e6878b 0x2aca1e2c3c50dde 0xf1213cc35b04f2 0x14c44d435b84ea)) (q (w 0x1d92029cab306b6 0xd6c55980530fda 0x35409c40539136 0x3ec352405380a6) (w 0x5c00a895881f7 0x1104176845286b7 0x170c50743c59076 0x4cc09380c0883f)))) (q (q (q (w 0x3060ef821f1212 0x103c07c87db0d95 0x163c16a88c10aa6 0x15419382910b12) (w 0x1d0427c8024824f 0x49c3a8874f0e96 0x1543ee832703de 0x95c06080890666)) (q (w 0x20cc58382551536 0x77c485841508ce 0x96507822106b6 0x9420f813d0789) (w 0x210c1a784070246 0xd6c0ef834b069a 0x1602012ca0f15de 0x23c3b240c1801e))) (q (q (w 0x5bc0cc412392b2 0x2a6c0fe8155130a 0x95c20585d4824f 0x49c59885db15de) (w 0x14c3ba83bd088e 0x1cf40da876d0442 0x4cc08e8771141e 0x4f43d9813700aa)) (q (w 0x14c06080250246 0xffc57b8894804b 0x5140ef895b0306 0x86410f8a0d03f2) (w 0x92c4f5412383be 0x1fe05f807e824f 0x2b041af836f11d5 0x105c40980008267)))))))) (q (q (q (q (q (q (q (w 0xac44b781fd130a 0x5be1258170828b 0x2fc35183a30d89 0xac40b7895b017a) (w 0x283c158416f839a 0x68c0c48b2e8307 0x60c06081371542 0x5bc0a282b10496)) (q (w 0x1d2407b867e8307 0x2cbc04482370d8a 0x48c4ad81670b0e 0x514158816f0306) (w 0x1a8c05e81cc828b 0x514506874901e6 0x2fc0e641678562 0x51450681670d8a))) (q (q (w 0x13dc3c441458562 0x151a0b3c08f028a 0x2f405f86ab04ba 0x48c0a284f7039a) (w 0x48e24f82b102ce 0x1ad20a2c34f052d 0x1f6055869300fa 0x1b3434386fb0cc1)) (q (w 0x59e07980fd01fe 0x11a0b7c9bb0a65 0x2840b884170382 0x151c07c866102e3) (w 0x9a4135888f02de 0x1d440b386ab017a 0x59e0e6849f0562 0x151c07c81710cb1)))) (q (q (q (w 0x9a41358b2f02de 0x73424f82b1017a 0x5be0b384f70e92 0x3fc2a383fb0cfd) (w 0x5bc35180f301fa 0x3f60b384f70e92 0x22e207fc2790505 0x136447c41678916)) (q (w 0x5c614f824482df 0x13c20c1c4db06c9 0x6bc0af41998932 0x41608283c282bf) (w 0x75a0d1c4d90615 0x123405d41d7835e 0x3661b580d88177 0x2b20f7c21b12f5))) (q (q (w 0x138c03440ad89f2 0x7f60b681a680d3 0x5ba0b3c4db02cd 0xa8c0b8416f89ea) (w 0x66613f819882e3 0x7ba10dc48904f9 0x138c06441ef8582 0x1a613f80688193)) (q (w 0x8de24f80fd04a1 0x2f413784f70775 0x7344b68547046e 0x27ba07ec49f01fa) (w 0x20ac3a44237876a 0x53402885b4848b 0x146162884104e2 0x235a0a6c6030d61))))) (q (q (q (q (w 0x77c3f0424b86ea 0x13e43a841238246 0x1b2a12ac74104a3 0x2bf4365414d829a) (w 0x221c39e425d8d86 0x99c39c42718d72 0x1b3212cc2590d22 0x1cb213cc6bd09f2)) (q (w 0x15213ec78d0a0e 0x13ec336427f836a 0xdc14e42838d0e 0xa8e4f78000853b) (w 0xc2e34884fb0d55 0x90401581770209 0x23458d402b8486 0x6fc0e08a92820b))) (q (q (w 0x2afa097c12f0383 0x10c0fe42418382 0x2dc134824083fb 0x4be088812e8667) (w 0x83436380930305 0x47409b86b10456 0xc3429e81a91136 0x226c02186cb08b2)) (q (w 0x151c41f86c30cca 0xd960c186ca869b 0x1b0a023c0470699 0x564049825306ca) (w 0xac420d822505a6 0x7640ee86b1093a 0x1b1c332889b038a 0x11c0e086b51152)))) (q (q (q (w 0x56603686cc8127 0x1b0a1a6cb130939 0x12a445e8445087a 0xcb42f688c108ba) (w 0x226c20d834d063a 0x293207ec0fd0d8a 0x84401386b9069e 0x1b3435d883d1122)) (q (w 0x3f406e80bd0d7a 0x93c0aa81a102b2 0x6b436388a90126 0x1b0444d86c5008e) (w 0xff2023c333025e 0x89410486c30af6 0x1274101811d0276 0x7640ee82b30d62))) (q (q (w 0x93c36386b5038a 0x2bfc51c81c1017a 0x226c0ca8047104e 0x2dc1998665047a) (w 0xd9c26286c8808f 0x226c1f3853f068e 0x1b241ba86ba8127 0x1aea07ec89b068e)) (q (w 0xd84097c409076a 0x3f41f183df0602 0x24c35e81270df2 0x1b1c36682570d8a) (w 0x24e44986b90d96 0x654049882713d5 0x12c56e4093847a 0x804049835f00ee)))))) (q (q (q (q (q (w 0x1a2455f811503e6 0xbc456e4093808e 0x3f61af80770096 0xd8c30481330d75) (w 0x1b22093c3610d82 0xb5406e81030966 0x37631380a7118e 0xf9c48e8061055e)) (q (w 0x1b409386bd05d6 0x1b1c366854704ce 0x1ae435a86c11136 0x56657f88ad0d8a) (w 0x247403080dd0a7d 0x5e2030c6c11136 0x3f4344809302b2 0x4441204093808e))) (q (q (w 0x1861f3806081bb 0xb5446081bb0521 0x18c4313862f0b22 0x14641f1812e81fb) (w 0x1ad444d86cb01fa 0x18435e81270d9a 0x1b1c362854700da 0x1b3413386b91126)) (q (w 0x23c425b40618d6a 0x1b2427a831d0c16 0x7140ec81dd093a 0x209c572824f0816) (w 0x226c0ca86cd00c2 0x6fc0d68893047a 0x18636080350382 0x71c448814d00b1)))) (q (q (q (w 0x6b435a889b0342 0x4ec0d5412784ae 0x1b242618043082e 0x1b2c07e851511e2) (w 0x49c2a386cd1136 0x224c36381ad0d6a 0x7cc12b86c1006a 0x1b3403685470402)) (q (w 0x4c04d406d8382 0x7e403682b30036 0x24c0e0806103fe 0x11e06e80470d12) (w 0x18144918a330811 0x4043328105076a 0x1b0402286450156 0x265a030c8910d6a))) (q (q (w 0xd2c1ae87d50ac6 0x1b0422c82c11262 0x30c22c406180c2 0x18241f683eb0766) (w 0x1aec36080610052 0x1d8c23b87ba80c3 0x111c22584490dca 0x1b625684ab0842)) (q (w 0xa12049c1f10271 0x7ec04e409b85d6 0x60c3a340ab8146 0x1d02061c8350e96) (w 0x1a8205ac6bd016a 0x37635286a9067a 0x4160e980f30299 0x78a093c24d0955))))) (q (q (q (q (w 0xa4c219412f86aa 0x5661188692829b 0x6bc0498a0f0d21 0x5660ac86628127) (w 0x5e6184831108b5 0x1cfc0d0c37512bd 0x47a0dfc2550377 0x251c3a38037064e)) (q (w 0x13404b8055001e 0x6fe0df80110082 0xeac04b80c30e9d 0x1c1c4ac8a770442) (w 0x251c00683a7037e 0x1cfc0dd800f0022 0x2cc2af8164837f 0xa040bb80b1015e))) (q (q (w 0x2c624c8199023e 0x1c1c05989590e41 0x1b5439d80b101c2 0x126404b82ff0a8a) (w 0x1ad402180f481c3 0x34381866f037e 0x2c20b2c0110e7e 0x1b5439d807904a2)) (q (w 0x30a058c66f0e82 0x256441a80e10122 0x59402a80b10e0e 0x1d1c04b8455006e) (w 0xeac3a081bf0d6a 0xdcc3a787030cde 0x251c39f800d074e 0x6ec048c00f0022)))) (q (q (q (w 0x30e00d84c88163 0x2b1a070c1ff01a1 0x2720b2c48f031e 0x23c412e41998712) (w 0x48e09182028377 0x23c4fa81ef079d 0xe3c0cc41bf827a 0x80c4c2827c8333)) (q (w 0x37e0ef80de8383 0x71e33b84f90d0d 0x1d1436080f30d3d 0xaac005819883b3) (w 0x1f4381836306c2 0x2dc1da8087074a 0x2a3c1d2419983b2 0x76420480870c12))) (q (q (w 0x77605b83b50332 0x18240ee87f30051 0xed40cc840903b2 0xb6403941dd816e) (w 0x10241d2838b03ba 0x6640438703076a 0x78e00081dd816e 0x1a5c351816d0515)) (q (w 0x123c246848900aa 0x6d41ca41ef8d42 0x122c0f741f1835a 0xc07e82b683df) (w 0x24c558400388ea 0x2b3423f84ac83e7 0x177c40585fd03aa 0x165c2fb8411086a))))))) (q (q (q (q (q (q (w 0x4a40ba85370a92 0x76c02a85eb036a 0x122c22384db038a 0x86408e8137035e) (w 0x104c10e86910d42 0x74c507881d0106 0x8840ac822d045e 0x12bc354868b0d3a)) (q (w 0xb1c50a41298d4a 0x4c539417593ea 0xeac0ba869883b7 0x10ec1c6891682eb) (w 0x7ee3548017027a 0x7fe22182c70d31 0x16343f4817503f6 0x7ee09d868c82eb))) (q (q (w 0x5d4148839f036a 0x5d609486a514e2 0x190c02e81850641 0xa440d681bd03e2) (w 0xc2c13d868e83e3 0x16242c682d50192 0x474007800903e2 0x1a94223848b0252)) (q (w 0x1aa40ba86a109b6 0x1a340d688988403 0x142434780690c36 0x2bf4351827b09aa) (w 0x230427d84f70616 0x15d42ef82d50fd2 0x12bc2c4858d0b1e 0x1a94223848b0d56)))) (q (q (q (w 0x1a32034c6a909b6 0x6f40da86430086 0x8040348291073e 0x4a435281750d42) (w 0x1a3403f80de80d3 0x4e455880930d22 0x96203fc1af04ea 0x24e03f806904f6)) (q (w 0x37e538813b02d1 0x11d427b818f0c35 0x1aa41cf88210d46 0x186c0d68afe8253) (w 0xc3427b850d0d46 0x1aac35286a90c02 0x4a41a486988277 0x324279811d0756))) (q (q (w 0x1a84223813b0fd2 0x1aac12c81ef01be 0x24c347838d03a6 0x1fc03486a50d52) (w 0xc34286861a8127 0x1a3c09280c90c02 0x1a4355825904f6 0x24c02a81b5091e)) (q (w 0x136c352844700fe 0x27d434c40698d52 0x1a840ed80170b4a 0x1a435081ff00d2) (w 0x54c22940698d26 0x13e40c1407f85c6 0xeac1ba81590d36 0xe9c1d487030d42))))) (q (q (q (q (w 0x2c00480070882 0x7cc35586a500fe 0x8740e940938d52 0x12c34b40c98442) (w 0x24e049869881bf 0x55420083d103f5 0xb841c185128253 0xa444c1859f09a6)) (q (w 0x4ee16a86270b12 0x8840ac881d03a5 0x113c09d41538d52 0x4ee16a85fd0952) (w 0x134c26a82cf161d 0x4ec25282e906fe 0x1a2c34e812902f2 0xb542fe86a90d2a))) (q (q (w 0x11d4196890f08ba 0x17f40a989810912 0x11d4244841705aa 0x1a420586a908aa) (w 0xbcc06f41298d26 0xe7c50e868d0c86 0x12a456684a7037a 0x122c34a868b0d3a)) (q (w 0x281a06fc6a9088e 0x135406f847d0a22 0x60c57e8385059a 0x162435486950d16) (w 0x122c16a86170bfa 0x74c04180c881bf 0x10d408e80df02b2 0x111c186892d0bc2)))) (q (q (q (w 0x1a8c20a86a10916 0x1a420586a90252 0x24e44a440df8d26 0xab400083750f96) (w 0x6d42d541298d3e 0x30402181d30d1a 0x1784223851d0d26 0x1054350840b0252)) (q (w 0x1a8c27c869b0d52 0x1a406f830b09ee 0x2bf428581f08277 0x283c0e941538d52) (w 0x4ec32141598442 0x5642d58153037a 0x17a42ef85910c2e 0x1a8422381290bc2))) (q (q (w 0x13e4351869b082a 0x37c28e830b09ee 0x1a420586a90d26 0x6206fc6ab0126) (w 0x9d409c868d06b6 0x24c0d786911562 0xb1c412821c8033 0x23c20a83f1101a)) (q (w 0x136c1c686990d42 0x1a4354801901be 0x27d435040198d4a 0x214352848b00d3) (w 0x2da049c3ab0002 0x37e00086930682 0x7740e98afd00d1 0x72c1d58085098e)))))) (q (q (q (q (q (w 0x13d416a86170d4a 0x6435384d90d56 0x1a606f80930d52 0x24e14884a10a29) (w 0x1a634980690d31 0x3fc3468b5b0271 0x1a406fc0df1566 0x3ac1e0869880d3)) (q (w 0x640448557017e 0x3fc04483d681ff 0x176406440ff8032 0xaea044c6930112) (w 0x32635586a5091e 0x1aa407f868d0112 0x37c03480190d4e 0x1a9c06486a88113))) (q (q (w 0x32606f80690032 0x3fe349808903a6 0x37424680510d2d 0x72c35284f50576) (w 0x74c07f868d0d56 0x1aa400c86a70112 0x22634980df00d2 0x22434981e303a5)) (q (w 0x12c1ea884281ff 0xaec346848d0d2e 0x13d406e80ff0192 0x1f435581cb0d4a) (w 0x6435386a90112 0x4d200cc0df00d2 0x22c125406983d2 0x427080e3106e)))) (q (q (q (w 0x10545384089840a 0x81441b84e101c6 0x2064c0011206 0x37e02080dd9206) (w 0xd5405d81b7066d 0x1f0423a80df0cbe 0x13c3ba82eb0a76 0x3243dd80dd006e)) (q (w 0x149c36580890982 0x2882044c20509ba 0xd143f982070216 0x2064c0290582) (w 0x37655981390fda 0x5cc09c88110de1 0xa3206ec0dd04ea 0x29206fc3b9076a))) (q (q (w 0x3441040e38196 0xb0c52c40ff8026 0x24d446d410b85fa 0x4a61d980bd15b2) (w 0xcf209ac0f50d69 0x4ee34284ff0f9e 0xcb4205880b0fb1 0x1a1c26d84f90b0a)) (q (w 0x111c33b813b005e 0xab41cc867d1272 0xeac17c8a2710e2 0x1a141d7867b1292) (w 0x15209dc67300a6 0x4b40cb802510c2 0x4342ce82cb02ce 0x7b4269814102ee))))) (q (q (q (q (w 0x60c19c84a908be 0x199c2238475067a 0xc1c1d586790ce2 0x243c40582d50bfa) (w 0x19fc24884f7065a 0xb9c34284db00a6 0x1a0433d89490ce6 0x16120a0c6870cfa)) (q (w 0x5041a283af0732 0xebc33d867310ee 0x202c40f4141882e 0x19cc43b8053065a) (w 0x1a1426d83af0cf6 0x65c0d2805482a7 0x474165806d035a 0x178422d815502f6))) (q (q (w 0x243c0a68277086a 0x133c17385fd1016 0x54c16a832d09a2 0x10343408447067a) (w 0x136c0a0802f0562 0xeac33c867d0922 0x14c4a483070d0a 0x1a1a036c67f0cf6)) (q (w 0x1a042d2840b12e2 0x19fc029832d121e 0xbdc0e682e70582 0xebc43b806d10e2) (w 0x14e33d89490ce6 0x1a020a0c1bf0ce5 0x19ac26e80530912 0x1b443882f70282)))) (q (q (q (w 0x21dc34289490cfe 0x14e1d7867b0ce6 0x19f4340848b0275 0x21dc02982f910e2) (w 0xebc33d89490ce6 0x1b60e382fe80a7 0xcf209dc0f90c81 0x1a1c1e984cd01ba)) (q (w 0x2d4a0a0c685005e 0x13120a6c8230736 0x96c12181c513a6 0x19940a6866d0166) (w 0x132c110830f0362 0x1b419e81830a82 0x19bc34381c701ba 0xeac0a087ef0cee))) (q (q (w 0x136c02984970cf6 0x1b634086850cfa 0x14dc1b485970465 0x133426c817f138e) (w 0x167c4c1866e8283 0x7ac0a081a307ca 0x183433c86710cce 0x113c0a184d9061a)) (q (w 0x271c2ce80688283 0x222c28a83e508f6 0x19e433886670282 0x183416a8627099a) (w 0x113c0a184d9061a 0x12d420585a480d3 0x19dc49c83670732 0x185c30684ed00d2))))))))) (q (q (q (q (q (q (q (q (w 0x133415d82d5061a 0xeac01783d309b2 0x115433d8949060e 0x1234342806d085e) (w 0x164a0a0c0530d02 0x19ec0a085f90732 0x1a1c03683af0766 0x41e083813880db)) (q (w 0xdd42b5406d80da 0xab42d784b88283 0x124c1aa8817065a 0x50c48783028287) (w 0x49a0a1c493065a 0x50c0de80fd056e 0x11d427b849306aa 0x145414780fc824f))) (q (q (w 0x6b44bc414389ce 0x163c2728392829b 0x53407e884f0a2a 0x19fc23a84f70286) (w 0x40a07ec66d04b6 0x243c0ad8a010212 0xcb4108821b0b22 0x190401880fd05fe)) (q (w 0x96c19a8663024e 0x124c342867b0cda 0xbac23a84f7085e 0xa7452341098cfe) (w 0x40c20585a5055a 0xbac24985af121e 0xbc409866a824f 0x49c19684d909ba)))) (q (q (q (w 0x1a0424986850062 0xba093c68709ee 0x68c31383670626 0xf9c13380490a7e) (w 0x1992024c4750926 0x6f405d803b16ca 0x198c093864106aa 0xecc17581090092)) (q (w 0x1a141d7867b1292 0x19bc203810700a6 0x19fc343868108ea 0xdd4094403b80da) (w 0x23ec02a404995b2 0x29c49d81a11226 0x20641ba82e70722 0x426336867f0cf6))) (q (q (w 0x49e26c84cd0435 0x19b412d8109005e 0x19ec4a483b30092 0x19bc20181070d0a) (w 0x19fc343868108ea 0x12601d867700da 0x19043358b5301f9 0x4bc28a84dd0996)) (q (w 0x17b42fe8627063a 0x1614205845b118e 0x20641ba82e70636 0x641338127005e) (w 0x11d401d86770092 0x19bc343868109ee 0x252408384070806 0x124c34283af0cf6))))) (q (q (q (q (w 0xee029806d0cfe 0x167c30d8a1d0cdd 0xd4c2fe81ed09a6 0xce416a837f067a) (w 0x19c433384f708ea 0x252418383ab0cf2 0x14c33f84930cf6 0x1a1422384db00da)) (q (w 0x1a04343803b0cfa 0x126139866e8077 0x12e201dc1070075 0xcc2029c493057e) (w 0x12433581390fda 0x1b601d820a8093 0x102c33b81cf0059 0x94c08583670cd6))) (q (q (w 0x15433989ab101a 0x123c246867f0cfa 0x12b2016c4890916 0xfa207ec4ef051e) (w 0x111c227809300d2 0xd3c560837d01fa 0x145423c80f30812 0x162430b862707c6)) (q (w 0xbd41a388c10c82 0x133401681d501f2 0x1a1412d84d9024e 0x19c4017852b0d0e) (w 0x1a0401d867b0cf2 0x1b4332866f0092 0x12fc10b402d8cda 0xab421a83a1023a)))) (q (q (q (w 0x104433e85e1088e 0x5542ee88a108d6 0x19e4333806b0a72 0x11ec110867f095e) (w 0xcbc11684eb08e6 0x96c342828f025a 0x75440588c10cde 0x10442f0867c80d3)) (q (w 0x287416685dd05a2 0x13bc27984d50bc6 0x19e433886670942 0x1ae0d684af0cde) (w 0x10240e288311581 0x214c1f184cb0056 0x15403581d70a2a 0x19e4034884f036a))) (q (q (w 0x754405825b005a 0x185c1a8888910d2 0xbfc2c88a0105aa 0x1a1433680490506) (w 0x3e432086870cf6 0x1b401d866f0cca 0x262c16f402b8d02 0x19dc56080b306e2)) (q (w 0x132c1f181410812 0x2224015821b123a 0x124340835110d2 0x96c141867b005a) (w 0x199407c86410d0e 0x19bc336806d0076 0x19f4406866a8057 0x1a1401584db09ba)))))) (q (q (q (q (q (w 0x144339402b8076 0x123c246867d00aa 0x124340802b0916 0x19ec0be80b68057) (w 0xd1c342402d80da 0x1a04016867d0916 0xbc34383e30092 0x172c0f38b18805b)) (q (w 0x15941b382b90692 0xad41ae80250742 0x19dc0e380290656 0xec33d83ef1466) (w 0xf8c01580490d02 0x1b405b40518cfa 0xa41ae80c880d3 0x1a41f78a3300a2))) (q (q (w 0xb633d802d00a3 0x26aa028c67b00a1 0x1034081406986f6 0x434057820e80d7) (w 0x6d401f819d0242 0x1ac33f8b630cd2 0xd442e5856d0bda 0x1ecc1e582b905fe)) (q (w 0x279c33e84190ce6 0xb24028802f02fa 0xfbc5198677038e 0x99c13282630cc6) (w 0x19c43338687005a 0x1a0401d867b0cf2 0x1b4332866f0092 0x285a016c3e30056)))) (q (q (q (w 0x154339834901fe 0x1224247848d0cfe 0x27bc0e340518cf6 0x4dc1cf406b87a6) (w 0x24e0da80550692 0xab433e8a530881 0xce40298445088e 0x14e049866b09ba)) (q (w 0x231c02a8303027d 0x17f401f866b0cfa 0x24ac05d84dd09b6 0x19dc1758053004e) (w 0xd7c1b086730266 0x199433780490cf6 0xec016806b00da 0x1a0423a84550d0a))) (q (q (w 0xec01684090d0e 0xdc44ba83cc804f 0x14e33d89ab101a 0xa4425581930959) (w 0xbfc16a85910bfa 0x14c335812d09ba 0x14433786710cce 0x1a1403586870d02)) (q (w 0x7f402a405186fa 0xd8402881ad036a 0x10241af8ac106c6 0xec33d80270cfe) (w 0xac33780490d02 0xec016897d005a 0x19bc03686650276 0xae4a3802e804f))))) (q (q (q (q (w 0xa601482d70c11 0xcea016c0f70e9d 0x243c22d89690a1e 0x12617580dd065a) (w 0x18c0d381851589 0x12c03b835f006a 0x227a01ac1d900fa 0xd439e404b83c6)) (q (w 0x4e4247848d00aa 0x6642044035816e 0x1aec4488061076a 0x144079801880a3) (w 0x292025c04b016e 0x14603f845302a2 0x2dc00083b50b41 0xc742e280a906ce))) (q (q (w 0x3cc01a804b0272 0x201ac26f0032 0xd4029c431046e 0x64079874b016e) (w 0xd427c8052806b 0x2da01ac0b704de 0x412029c2a3072e 0x5941488353004a)) (q (w 0x282402a844f036a 0x1acc2c48627008e 0x9e41f380ad05aa 0x1b3413380530862) (w 0x1ad414486c70d96 0xd435f86b70d5a 0x12c03e81390032 0x62c0c488c8804b)))) (q (q (q (w 0x40407c8664806b 0x22840174047862e 0x14e1ba802e8097 0xba030c4c3005d) (w 0x12bc20d4063882a 0x1b6257837a80d7 0xde203bc371005d 0x77c0174093895e)) (q (w 0x2a62578418814b 0xba056c585005d 0x164c01740af92b2 0x3fe25786348193) (w 0x174a081c5f9005d 0x26cc0174105895e 0x286050802e820f 0xba084c9ef005d))) (q (q (w 0x12bc579410b9602 0x486507802e821b 0xba094c4af15e9 0x2c1c017412f930a) (w 0x4de25785828267 0xf0209dc4af0a95 0x12bc0b0413f895e 0x50e25789f68283)) (q (w 0x80a0a6c4af145d 0x12bc1584151895e 0x56625783d282a7 0xba060c0c1005d) (w 0xd6c017415b912e 0x246048802e82c3 0xba06fc4af01bd 0x2c4017416792ba))))))) (q (q (q (q (q (q (w 0x5a60d0802e8163 0xba034c4af00d1 0x9401740298052 0xbe0b1802e804b) (w 0x1a3c38380f3147d 0xee4071840882c7 0x58c389805f0062 0x2b04203845681c7)) (q (w 0x340b1871301c6 0x38c1cb80a281c7 0x5240fc8a4481c7 0xfdc46c806701a6) (w 0xa940b187131582 0x1c4c1dc80e30132 0x26401883b88133 0x102204cc1630e26))) (q (q (w 0x5ce03780cb1582 0x5cc04e80850001 0x5d604c81630e26 0x29140a4800d00b9) (w 0xfd446c80d303f2 0x38c04a817502c6 0x34560805e812b 0x2560ba8713012a)) (q (w 0x2b0411c814900cd 0x2ac0ba80e30e26 0x26404a809d00de 0xf1a04ac01b02c6) (w 0x8c519803100b6 0x25445986488047 0x11d417580ba80b7 0xee40b9809c812b)))) (q (q (q (w 0x22cc51a40998062 0x2c0a02dc05b0cd6 0x7d433d40bb85f6 0x2a740fb857881a7) (w 0x544048824481c7 0x24bc05f813e82c7 0x3400780af0e7e 0x3446a8162815f)) (q (w 0x58e0b4873e801b 0x26c2d780890659 0x2c43a481630e82 0x126c01b809701aa) (w 0x19341aa804d0dd6 0x34383893f0082 0x13840dc81648113 0x3408f87470112))) (q (q (w 0x4401b80970e0e 0x1343758327001e 0x24fc020864d06aa 0x45c2a6400d815e) (w 0x1532044c1190226 0x2abc4eb81390fda 0x25e08b81190226 0x44c08c88290a99)) (q (w 0x2d9400c409b822e 0x8840d840af84ce 0x162405781398532 0x1e8c26c848f05aa) (w 0x4640898a9d0f52 0x10b40978097022e 0x44c4478089084e 0x4bc0a881170232))))) (q (q (q (q (w 0x26c02a8427085a 0x96c3d5409b812e 0x123c0678138815f 0x1641108ae2819f) (w 0x2d0432a848b037a 0x33c02a85cf0c3a 0x2bc04b8429084e 0x45c08c8113153a)) (q (w 0x23639687a3011a 0x1ea43d084d90005 0x173c02a8ae1111e 0x10ac2148427085e) (w 0x81404b87590dba 0x44c54e872d015e 0x23429181170232 0x1e8c04d827d0112))) (q (q (w 0x1e8c130878704fe 0x26c13e8089011a 0x4640898a9d084e 0x1e8a001c097022e) (w 0x200c3d0408d836a 0xfc05780b30392 0x284c097876b0e5a 0x4643d4854d09b2)) (q (w 0x45c2168113084e 0x1e342158429054e 0x109c2e78055011a 0x2a4c04b8a9d0852) (w 0x46408b81130006 0x714030409b84c2 0x2cc216842705be 0x4e624587a2819f)))) (q (q (q (w 0x49c3d040cf819e 0x554235888f0f46 0x2bc05980cf0072 0x10ac213872d04fa) (w 0x2a4c3c68097153a 0x4e43d4809b0006 0x46408981171682 0x5c11d821c8167)) (q (w 0x4641d283a9076a 0x21c1ed40cf8226 0x2a74154806d019e 0x44c08b80031526) (w 0x2cc09780890232 0x702043c427085a 0x672059c42d084e 0x10a4213803f13b2))) (q (q (w 0x1dac509854c819f 0x2cc1968875019e 0x15404687a3091e 0x2a4c04d80870b9e) (w 0x2a7421484270006 0x25c08b81190226 0x44c08c84508007 0xed42a64087822e)) (q (w 0x45c08981190137 0x2a1424987a08167 0x33e09c8a6d0ed6 0x2cc030806d0749) (w 0x82403a839d038a 0x33c17f857b041a 0x25c154842d084e 0x1ea426e8a9d010e)))))) (q (q (q (q (q (w 0x223c27c80030e26 0x1e3408c81170226 0x45c08c81130a9a 0x1e3427c87aa80eb) (w 0xb3c2df83ac8167 0x1e84177880500f6 0x78416983f900f2 0x56c1ab81c506ce)) (q (w 0x2bf402a810d070a 0x2d040c18125088e 0x109c08c843d111e 0x10ac21481170226) (w 0x1fa408e87590dba 0x230418e85c5061a 0x1c4c3d484dd065a 0x21c3c680970f46))) (q (q (w 0x45c08c8113153a 0x1e605980750006 0x109c09c843d0f39 0x1d408e80790852) (w 0x1b042ac808880eb 0x2c051407980ea 0x7941da80810e06 0x45c54e80790caa)) (q (w 0xc08c81130472 0xe04480750d82 0x51203ac3ef15b1 0xfbc106840901b6) (w 0x2a4c0ec811d055a 0x20a43b5843d0876 0x1c4c214879d14da 0x2a7404382bb0756)))) (q (q (q (w 0x109c216810b012e 0x44c001888f0f52 0x1e8a03cc119022e 0x2a74043807915fa) (w 0x16bc186853d0fd2 0x42c0948097065a 0x45c08c8427085a 0x2243d481130006)) (q (w 0xed44be80fc80f3 0xfbc3d1867b088e 0x20a454981d901ee 0x1ea403c85cf1682) (w 0x2304044810b0252 0x109c186832d0fd2 0x44c54e8429085a 0xc04b81170232))) (q (q (w 0x173c11f871280f3 0x10a4213807904c2 0x47c06d820c80f3 0x2a4c12f8b41024a) (w 0x14f4057872d168a 0x1ea426e830d00b2 0x2340018713010e 0x2a7404b807900aa)) (q (w 0x1ee08b81190226 0x24c0e283b50685 0x10b4213812f02de 0x28a040c3670552) (w 0x88400d80830136 0x19ec040872d109e 0x154046888f01ee 0x4640898a9d00f2))))) (q (q (q (q (w 0x1624186860d00f6 0xf7404b826105aa 0x45c00183df0066 0x20c24186c08107) (w 0xf7c019807b0f52 0x332019c1170006 0xaa408c80d300e2 0x20413680d08107)) (q (w 0x20c44087a903b2 0x45c089888f153a 0xc1ee80330232 0x984186860d00f6) (w 0x7440304033812e 0x7140ae81570a6e 0xb7c01c81e9045e 0x2f439680af109e))) (q (q (w 0x1b7420e842d084e 0x45c089888f0eb2 0xe6053808d0232 0x1860ec848301c5) (w 0x44c54e87a90072 0x15400181170232 0xb542c4807b00f2 0xce1308033012e)) (q (w 0x45c089811900c1 0xe41f780328073 0x1532019c00300f6 0x46409e843f058e) (w 0x10a408b8113084e 0x1e82019c03300f6 0x1234244876b10da 0xc15384270f46)))) (q (q (q (w 0x179c085854c8073 0x109c00180390066 0x45c08c8113085a 0x11c07a80268007) (w 0xa5c599819c8067 0xc9417f85b10ada 0x18600182aa8073 0x21da03cc0030761)) (q (w 0xc4a4407b8006 0x20e00189748103 0x46a043c0030191 0xc08140898006) (w 0x24e0018ac0811b 0x2bc204bc0030c11 0xc519409b8006 0x2ce0018180815f))) (q (q (w 0xa2064c00301bd 0xc01140298006 0xe00180988047 0x26649c80810211) (w 0xc02880c300ad 0xd8c1df838f0046 0x1a1c06484090126 0x1d405e83ef0cc2)) (q (w 0x3e400c815109ea 0x21a001c0f701e6 0x23452982a106ee 0x6601580630b4a) (w 0x121c0878017150d 0x6418c804b00c6 0x175c043402380c6 0xb14401402b8032)))))))) (q (q (q (q (q (w 0x64031802b054a 0x119415281068033 0x6601580230032 0x8e4bc81890385) (w 0x2c407b827900b1 0x16642208417106e 0xbc033812d035a 0x1400880a10182)) (q (w 0x92409f8045001e 0x9b40a580b9017a 0x95c0118111021e 0xec0188275032a) (w 0x232412389788047 0xc415281950046 0x9e403280328047 0xe9c4d08009080e))) (q (q (w 0x304052808f043e 0x5ac0a881610242 0xae000812302da 0xac20982350111) (w 0x544091816b0242 0x154c07c82548057 0x4840a4814f00ba 0x9ac13c80890182)) (q (w 0xac09980c704d2 0xae05c80bd02a2 0x5441f680bb0f01 0x56427a813b02a6) (w 0x1e041f78408805f 0x564017806105da 0x27d41b78013010a 0xeac0a889ab0792)))) (q (q (q (w 0x3dc3a8402f89ea 0x1b34022c1590067 0x13d404580850097 0xaf449a806080a3) (w 0x21341b783ab074e 0x146028815102a6 0x1a1c330801b00e5 0xa9435580ef01e2)) (q (w 0x2a447f84f50756 0x253c09d8153005e 0x2fc36680bd0756 0xbe27a81510276) (w 0xbc042878102b1 0x54402880bd017e 0x10da017c4f50276 0x4ec0a8802b017e))) (q (q (w 0x1022015c4f50ea2 0xfbc1b780518126 0x1a1c33083b500ea 0x3540ee80f701f2) (w 0x13d43a8813b02a2 0x15c49786cc80af 0x4ea015c02b09ea 0x4ea02bc02b0286)) (q (w 0x2044d540038006 0xf640a9815105f6 0x20a02bc15100ae 0x12a02cc9ab02e2) (w 0xaf40b883a70116 0x13d44d5836f00c2 0x2fc3c0404b82a2 0x4ec27a8151017a))))) (q (q (q (q (w 0x12e040804a80bb 0xed404289f5050d 0xc8c1ef805d0d0e 0x15c0a9846d09ea) (w 0x26e2025c04b02a2 0x100c1d34057817e 0x2fc01e80ed0116 0x1e0201ec13b02a2)) (q (w 0x5c40ac83df07de 0x5441f0836f00c2 0x18201ec4f5007a 0x1e40b889ab06de) (w 0x54401e805d0d0e 0x15c0a8403d89ea 0x12c440040578276 0x14840cf836d0ace))) (q (q (w 0x176113851b0a3a 0xfc02bc0570d99 0xac38f802f00ba 0x12c0b6805502aa) (w 0x1f9429081530276 0x1bb202ec4f50ea2 0xdc01f86cd017e 0x2fc04580e4807f)) (q (w 0x18c00186cc80c7 0xfc0cd81b30cc2 0x111427986210ada 0x4943da82c70882) (w 0x146c28e805d023a 0x5b402a8155005e 0x54c09d81510a42 0x1c7c3a882270096)))) (q (q (q (w 0xe3f284f50056 0xc3bb83591431 0x54c27a8151007a 0x11404080588007) (w 0x54400182fd05f6 0x13d402b84f502a6 0x11c09a866e8007 0xbe01986cc8057)) (q (w 0x235a019c0530131 0x6201ec1cd00a6 0x6616383a900a6 0xaea01fc0dd0335) (w 0x37416a404581ba 0x12e06e82fe808f 0xcb202bc0dd0649 0x37402a405981ba))) (q (q (w 0x17606e833a80ab 0xdfa031c0dd0305 0x37401c406581ba 0xd608a80348073) (w 0xf72024c4930091 0x144330407580a6 0x1d4413780f9015e 0x1b340178687076a)) (q (w 0x182028c2a5053e 0x272041c06f057a 0x9bc38180830016 0xbc34380790d9a) (w 0x8ac022405180a2 0x22c7370e72 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,214),(1,14429413491),(6,842260551090184256),(12,1058472920454709362),(16,972888030699503764),(17,36558171699346267516542390219712897071),(18,10604478578),(19,14429650968),(20,1049460223642288242),(21,10604445840),(22,8053317657),(23,10604216345),(25,129207314866290),(26,8117522252871595434136),(28,313094008879855488871591884468737167187982),(29,119311441264664),(30,8634116676217560064114),(31,11142328842871013457934),(34,56219293858661551235850265),(35,227057339383918),(36,2535603293493599347488037953749071),(37,237502699847790),(40,118208104415356),(41,120410953375858),(42,1425454),(43,235303676592238),(44,233104653336686),(45,1490998),(46,36876591452328371359072338),(48,14228750536),(49,4501550551669362327608),(50,36876702141797263689318456),(52,981903480452710515),(53,15705333875),(54,119860996235379),(57,7969948288735704694920),(58,990912328974418034),(59,118211795902578),(61,14228791503),(62,10604478608),(63,1908873),(64,14564384972),(68,12081004712),(72,1058465768796995648),(73,14228791441),(74,309519165923762285324668370958),(75,14832853192),(77,121510599254173),(79,8634058098081557733406),(84,15436898419),(85,972877035583225992),(86,124259042738290),(87,14832697501),(89,98967926169768),(90,119857371807834),(91,10604478616),(108,11142761248914890154026),(112,8117382630286755537036),(116,14429708441),(125,85769423364113),(127,1040433780786192499),(130,837770147146154099),(132,120411020517490),(149,15638077608),(150,12215058489),(152,6125867125761287662359525789655054),(155,15436013683),(159,119861197004915),(160,12214788211),(163,79172890796057),(166,119861331779699),(168,14630740083),(169,15704481907),(175,264946674421302480245042307086),(179,986407080079573106),(180,120410952818802),(184,14430052505),(195,8707921672962785812686),(198,130307832553614),(200,1067474071657357460),(221,931000428606936423179437408286),(228,32340979549718945017839630),(237,15503999127),(265,923324245609709713),(266,128658296463466),(273,36876480744811541320515610),(276,113260302041166),(291,12148154542),(312,113260302106702),(330,15705161839),(331,12322920481182758518798),(333,12322920481182758551622),(365,126457662529583),(366,83572548304961),(403,9664077871),(415,10604380272),(416,968361341529292865),(420,14497276047),(437,13825335343),(448,856725237389638830773229846554),(451,14631256187),(484,127008090284191),(505,8080597228530393317516),(523,15705358563),(606,128104850071694),(684,14429708433),(685,129758144315435),(694,3547439),(721,118761685827743),(727,3481935),(728,3514703),(741,3514715),(897,118210788794518),(985,15436726383),(998,95667176218673),(1017,118761685909711),(1025,8707921672962785788108),(1040,1058448728514674830),(1109,7969952822571901829256),(1130,120409073901718),(1144,86869271273502),(1149,1053944579131490446),(1179,1053968764360220736),(1181,14430126247),(1183,87420771614784),(1186,118211795796118),(1189,747680009636225049),(1212,114361021636748),(1237,14497276114),(1274,127008090284182),(1318,118211460325521),(1345,927828394320977935),(1388,990912328639144093),(1409,990912328102273181),(1442,14698373279)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2242575 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0xe9203cc0fb0cb5 0x82039c0731156 0xe2010c3b7010a 0x5341d440399506) (w 0x6401e4083874e 0x1940a3874e807b 0x9c222812d06d6 0x3c02780550882)) (q (w 0x13840758041009a 0xf241d580e900b6 0x3fa032c08b058e 0x22c0418065168a) (w 0x3403c4065858e 0x39c05c80270682 0x3a4045855901d6 0x1d241aa815e801b))) (q (q (w 0x1c84326874b0e82 0x1e61938037127e 0x19640e4825b0cc1 0xc9c03c81010c96) (w 0xdc026802700aa 0x3a4045855901d6 0x640538079801a 0x22c16383a900a6)) (q (w 0x6604580e700ca 0x22c00c80030079 0x4fc17d84708033 0x15b4193803f02aa) (w 0x20401b80030096 0x22c0828130807b 0x13402a800f006e 0x22c19388d502a6)))) (q (q (q (w 0xf40a9804b0ada 0x15402782db0152 0x442d18137009a 0x3ac09f80190082) (w 0x252c03140118116 0x40416e86570cbe 0x29c1d580790122 0x3ac073800f0692)) (q (w 0x341c380270032 0x3a42ac808b0022 0xebc20b80ac801b 0x340b380530066) (w 0x3604580190022 0xac01188fb00a9 0x4241da80810066 0x2b6403a893b02d2))) (q (q (w 0x26c029800d004a 0x3e00680250212 0xfbc04b8171016d 0x8c1f94011801a) (w 0x10c123805500e2 0xc41d7805f00ce 0xed405b802b0102 0x6600680110812)) (q (w 0x9601880e10425 0x41402d82230089 0x1c00184410f66 0x9405380bd0016) (w 0x70c04481ab02aa 0x1403f8979006a 0x293400c801d0012 0x20405b802b0062))))) (q (q (q (q (w 0xeac1da803b075e 0x44007800d0812 0x461a4805e801f 0x662048171015d) (w 0x1024057801f0021 0x4600680190056 0xb943f980690051 0xfd405782bd003e)) (q (w 0x3c006802b0812 0x2bc06580208033 0x4600880190812 0x1f4042801b00e5) (w 0x460068011016e 0x1c41094019876a 0x10c02a82470046 0x26c1d7805f00ce))) (q (q (w 0x44040802b0062 0x6e0068019016e 0x2084182818d0651 0x70c0448025018a) (w 0x240028979006a 0xc4526801b003a 0xac1d780810136 0x3c0088019016e)) (q (w 0x1c0c0154005801a 0x26003800b001a 0x1c00489450125 0xe02003c0050016) (w 0xa5c04f80d701ee 0x15c2d885cb0536 0x1ecc09b82ad1006 0x344fa83a70152)))) (q (q (q (w 0x26ac1b38005069e 0x6ec363400982a2 0x1d2449b80488017 0x185c00580f70e82) (w 0x1ac14a81db008e 0x1334016400b82a2 0x15424d805d11e2 0x2a4220812b097a)) (q (w 0x50400581870816 0x23c00a8013025a 0xe3c0a881910012 0xd241b3836f00ee) (w 0xebc138802f1356 0x24c1b0835f015e 0x2dc015802706c6 0xe2004c005001a))) (q (q (w 0x23ec08280550f9a 0x2a409b8b0308d2 0x2ca001c00300da 0x2e0d481ab0292) (w 0x16406c855b0429 0x2542d985af0ada 0x1543e68a83052e 0x42405a84f90016)) (q (w 0x18418a831f0006 0xd2402882ad002e 0x101438181711356 0x8a405580a3069e) (w 0xcfc4fa807b0f66 0x21404e806f0126 0x240028007076a 0x2141da8073001a)))))) (w 0x80070012 0x0 0x0 0x0))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1963 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1981 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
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
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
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
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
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
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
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
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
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
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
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
  intro h16 h43 h67 h95 h112 h128
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u3 := (R u67 Z88 67)
  have u80 := (R u16 Z777 16)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u126 := (R u128 (R u127 (R u112 Z3293 112) 127) 128)
  have u124 := (R u128 (R u127 (R u112 Z3296 112) 127) 128)
  have u120 := (R u128 (R u127 (R u112 Z3298 112) 127) 128)
  have u96 := (R u128 (R u127 (R u112 Z3300 112) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2242575 := ⟨⟨⟨⟨⟨(R u1 Z12 1),(R u82 Z1332 82),(R (R Z2404 u43 43) u48 48),Z3828⟩,⟨Z545,(R u63 Z1572 63),Z2789,(R Z3936 u120 120)⟩,⟨(R u16 Z794 16),(R (R Z1901 u69 69) u97 97),(R u63 Z3137 63),(R Z4032 u124 124)⟩,⟨(R u82 Z1103 82),(R u34 Z2122 34),Z3593,(R Z4119 u43 43)⟩⟩,⟨⟨(R u67 Z176 67),Z1394,(R u34 (R u18 Z2557 18) 34),Z3864⟩,⟨Z615,(R u98 Z1736 98),Z2872,Z3955⟩,⟨Z924,(R u98 Z1944 98),(R u63 Z3240 63),(R Z4050 u96 96)⟩,⟨Z1156,(R (R Z2217 u111 111) u123 123),Z3644,Z4144⟩⟩,⟨⟨(R u67 Z331 67),Z1469,(R (R Z2645 u119 119) u123 123),Z3895⟩,⟨(R (R Z666 u69 69) u73 73),Z1789,(R (R Z2959 u123 123) u125 125),Z3974⟩,⟨(R u18 Z981 18),Z1991,Z3339,(R Z4069 u96 96)⟩,⟨Z1214,Z2278,Z3732,(R (R Z4163 u120 120) u124 124)⟩⟩,⟨⟨Z402,Z1510,Z2726,(R Z3917 u126 126)⟩,⟨Z750,(R u98 Z1840 98),(R u63 Z3031 63),Z4007⟩,⟨Z1044,(R u112 Z2052 112),Z3525,Z4097⟩,⟨(R (R Z1282 u73 73) u81 81),(R (R Z2328 u111 111) u125 125),Z3786,(R (R Z1282 u73 73) u81 81)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z1363,(R u112 (R (R Z2483 u80 80) u111 111) 112),Z3833⟩,⟨(R u67 Z555 67),Z1617,(R u63 Z2808 63),Z3940⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1906 34),Z3182,Z4036⟩,⟨(R u82 Z1113 82),(R u98 Z2145 98),Z3614,(R (R Z4123 u43 43) u126 126)⟩⟩,⟨⟨(R u1 Z207 1),Z1403,(R u98 (R u82 Z2583 82) 98),Z3874⟩,⟨Z622,(R u98 Z1742 98),(R Z2881 u64 64),(R Z3959 u124 124)⟩,⟨(R Z940 u3 3),Z1955,(R u63 Z3244 63),Z4055⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R Z2222 u111 111) u123 123),Z3668,(R Z4150 u124 124)⟩⟩,⟨⟨Z335,Z1479,Z2653,Z3901⟩,⟨Z707,Z1799,(R (R Z2964 u123 123) u125 125),Z3978⟩,⟨(R u82 Z1007 82),(R (R Z2008 u111 111) u119 119),Z3489,(R Z4074 u96 96)⟩,⟨Z1239,Z2294,Z3738,(R (R Z4167 u124 124) u126 126)⟩⟩,⟨⟨(R u1 Z420 1),Z1532,(R (R Z2747 u119 119) u125 125),Z3922⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),Z1854,Z3080,Z4018⟩,⟨Z1053,Z2070,Z3540,Z4106⟩,⟨(R u18 Z1290 18),(R Z2351 u48 48),Z3792,(R u18 Z1290 18)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z127 65) 67),Z1369,Z2512,Z3840⟩,⟨(R u16 Z571 16),(R Z1628 u64 64),(R u63 Z2817 63),Z3945⟩,⟨(R u82 Z907 82),(R u34 Z1917 34),Z3195,Z4042⟩,⟨(R u82 Z1120 82),(R u98 Z2154 98),Z3619,Z4128⟩⟩,⟨⟨Z288,Z1413,Z2603,Z3879⟩,⟨Z633,(R (R Z1768 u3 3) u43 43),Z2919,Z3964⟩,⟨Z950,Z1963,Z3317,Z4060⟩,⟨Z1189,Z2253,Z3686,Z4155⟩⟩,⟨⟨(R u67 Z345 67),(R (R Z1496 u95 95) u125 125),Z2665,(R Z3907 u43 43)⟩,⟨(R Z721 u80 80),(R u34 Z1811 34),Z2969,Z3983⟩,⟨(R u82 Z1011 82),Z2014,Z3496,(R (R Z4078 u96 96) u126 126)⟩,⟨Z1254,Z2302,Z3752,Z1254⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),(R u63 Z1557 63),(R (R Z2752 u119 119) u125 125),Z3926⟩,⟨(R u16 Z779 16),Z1874,(R Z3094 u64 64),(R Z4023 u43 43)⟩,⟨(R (R Z1072 u69 69) u81 81),Z2093,Z3559,(R Z4110 u120 120)⟩,⟨(R u82 Z1316 82),Z2362,Z3806,(R u82 Z1316 82)⟩⟩⟩,⟨⟨⟨(R u67 Z139 67),(R (R Z1390 u95 95) u123 123),(R (R Z2538 u81 81) u97 97),Z3859⟩,⟨Z607,(R u34 (R u1 Z1669 1) 34),(R u63 Z2824 63),(R Z3950 u43 43)⟩,⟨(R u82 Z914 82),(R u98 Z1937 98),(R Z3201 u64 64),(R Z4046 u120 120)⟩,⟨Z1151,Z2198,Z3635,(R Z4132 u126 126)⟩⟩,⟨⟨Z308,(R (R Z1442 u96 96) u124 124),Z2636,Z3883⟩,⟨Z647,(R u67 Z1779 67),Z2935,Z3969⟩,⟨Z961,Z1982,Z3328,(R Z4064 u126 126)⟩,⟨Z1197,(R u112 Z2262 112),Z3697,Z4159⟩⟩,⟨⟨Z383,Z1503,Z2719,Z3913⟩,⟨(R u16 Z728 16),(R u98 Z1829 98),(R u63 Z3019 63),(R Z3995 u43 43)⟩,⟨Z1027,(R u112 Z2039 112),Z3506,Z4088⟩,⟨Z1262,Z2320,Z3771,Z1262⟩⟩,⟨⟨Z518,(R u63 Z1566 63),Z2767,Z3932⟩,⟨(R u16 Z785 16),Z1881,(R u63 Z3127 63),Z4028⟩,⟨(R u18 Z1081 18),(R (R Z2114 u73 73) u97 97),Z3575,(R Z4114 u43 43)⟩,⟨(R u82 Z1325 82),(R Z2380 u126 126),Z3816,(R u82 Z1325 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),(R u82 Z1334 82),(R u128 (R u112 Z2473 112) 128),Z3829⟩,⟨(R u67 Z546 67),(R u63 Z1573 63),(R (R Z2800 u120 120) u126 126),Z3937⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z1903 u69 69) u97 97),(R u63 Z3138 63),(R Z4033 u126 126)⟩,⟨(R u82 Z1107 82),(R u34 Z2128 34),Z3594,(R (R Z4120 u43 43) u120 120)⟩⟩,⟨⟨Z185,Z1398,(R u34 (R u18 Z2560 18) 34),Z3866⟩,⟨(R Z616 u80 80),(R u98 Z1737 98),Z2875,Z3956⟩,⟨Z926,(R u98 Z1948 98),(R u63 Z3241 63),Z4051⟩,⟨(R Z1176 u95 95),(R Z2218 u111 111),Z3649,(R Z4146 u120 120)⟩⟩,⟨⟨(R u67 Z332 67),Z1470,(R (R Z2646 u119 119) u123 123),Z3896⟩,⟨(R (R Z669 u69 69) u73 73),(R u67 Z1790 67),(R (R Z2960 u123 123) u125 125),Z3975⟩,⟨(R u18 Z985 18),Z1997,Z3341,(R Z4071 u96 96)⟩,⟨(R (R Z1230 u96 96) u120 120),Z2281,Z3733,(R (R Z4164 u120 120) u126 126)⟩⟩,⟨⟨(R Z403 u80 80),Z1513,Z2733,Z3918⟩,⟨Z761,(R u98 Z1841 98),(R u63 Z3036 63),Z4011⟩,⟨Z1046,(R u112 Z2055 112),Z3536,(R Z4099 u124 124)⟩,⟨(R (R Z1285 u73 73) u81 81),Z2329,Z3787,(R (R Z1285 u73 73) u81 81)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z118 65) 67),Z1364,Z2488,Z3835⟩,⟨(R u67 Z556 67),(R u16 Z1618 16),(R u63 Z2811 63),Z3941⟩,⟨(R u18 Z891 18),(R u34 Z1910 34),Z3184,Z4038⟩,⟨(R u82 Z1114 82),(R u98 Z2148 98),Z3615,Z4125⟩⟩,⟨⟨(R u1 Z211 1),Z1404,(R u98 (R u82 Z2586 82) 98),Z3875⟩,⟨Z625,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R Z2883 u64 64),(R Z3960 u126 126)⟩,⟨(R Z941 u3 3),Z1958,(R u63 Z3245 63),Z4057⟩,⟨(R (R Z1181 u95 95) u119 119),Z2223,Z3670,(R Z4152 u126 126)⟩⟩,⟨⟨Z336,Z1481,Z2654,Z3902⟩,⟨Z715,(R u34 Z1800 34),Z2965,(R Z3979 u124 124)⟩,⟨(R u82 Z1008 82),(R (R Z2009 u111 111) u119 119),Z3491,(R (R Z4075 u96 96) u120 120)⟩,⟨Z1242,Z2297,Z3739,Z1242⟩⟩,⟨⟨(R u1 Z423 1),Z1534,(R (R Z2748 u119 119) u125 125),Z3923⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),Z1866,Z3086,(R Z4019 u96 96)⟩,⟨Z1058,Z2083,Z3542,Z4107⟩,⟨(R u18 Z1299 18),(R u112 Z2356 112),Z3801,(R u18 Z1299 18)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z1370,Z2513,Z3841⟩,⟨(R u16 Z572 16),(R u34 (R u1 Z1663 1) 34),(R u63 Z2820 63),(R Z3946 u96 96)⟩,⟨(R u82 Z909 82),(R u34 Z1922 34),(R Z3198 u64 64),Z4043⟩,⟨(R u82 Z1121 82),(R u98 Z2157 98),Z3620,(R Z4129 u120 120)⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),Z1414,Z2615,Z3880⟩,⟨Z634,(R (R Z1770 u3 3) u43 43),Z2926,Z3965⟩,⟨(R u67 Z951 67),Z1973,Z3318,(R Z4061 u120 120)⟩,⟨Z1190,(R u112 Z2254 112),Z3688,(R Z4156 u124 124)⟩⟩,⟨⟨Z346,(R (R Z1497 u95 95) u125 125),(R (R Z2699 u120 120) u124 124),Z3908⟩,⟨(R Z723 u80 80),(R u98 Z1826 98),Z2977,Z3985⟩,⟨(R u82 Z1012 82),Z2017,Z3498,Z4079⟩,⟨Z1256,Z2307,Z3756,Z1256⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),(R u63 Z1560 63),Z2753,Z3928⟩,⟨(R u16 Z780 16),Z1875,(R Z3096 u64 64),Z4024⟩,⟨(R (R Z1074 u69 69) u81 81),Z2096,Z3560,Z4111⟩,⟨(R u82 Z1319 82),Z2364,Z3808,(R u82 Z1319 82)⟩⟩⟩,⟨⟨⟨(R u67 Z172 67),(R Z1391 u123 123),(R (R Z2539 u81 81) u97 97),Z3860⟩,⟨(R Z612 u80 80),(R u34 Z1719 34),(R u63 Z2826 63),Z3951⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R u98 Z1938 98),(R u63 Z3237 63),Z4047⟩,⟨Z1153,Z2200,Z3637,Z4141⟩⟩,⟨⟨Z309,(R (R Z1446 u96 96) u124 124),(R (R Z2641 u119 119) u123 123),Z3884⟩,⟨Z648,Z1780,Z2938,(R Z3970 u43 43)⟩,⟨(R u67 Z962 67),Z1983,Z3331,(R Z4065 u96 96)⟩,⟨Z1200,(R u112 Z2267 112),Z3699,(R Z4160 u124 124)⟩⟩,⟨⟨Z392,Z1504,Z2721,(R Z3914 u120 120)⟩,⟨(R u16 Z729 16),(R u98 Z1836 98),(R u63 Z3023 63),Z3997⟩,⟨Z1032,Z2041,Z3517,Z4091⟩,⟨Z1265,(R (R Z2323 u111 111) u125 125),Z3773,Z1265⟩⟩,⟨⟨Z524,(R u63 Z1568 63),Z2768,Z3933⟩,⟨(R u16 Z788 16),Z1886,(R u63 Z3128 63),Z4029⟩,⟨(R u18 Z1083 18),(R (R Z2115 u73 73) u97 97),Z3579,(R Z4116 u43 43)⟩,⟨(R u82 Z1328 82),(R u63 Z2396 63),Z3823,(R u82 Z1328 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),Z1341,(R u128 (R u112 Z2475 112) 128),Z3830⟩,⟨(R u67 Z547 67),Z1608,(R (R Z2801 u120 120) u126 126),(R Z3938 u124 124)⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R Z1904 u69 69) u97 97),(R u63 Z3139 63),Z4034⟩,⟨(R u82 Z1108 82),(R u34 Z2131 34),Z3596,(R Z4121 u43 43)⟩⟩,⟨⟨(R u1 Z205 1),Z1400,(R u34 (R u18 Z2561 18) 34),Z3868⟩,⟨(R Z617 u80 80),(R u98 Z1739 98),Z2878,(R Z3957 u120 120)⟩,⟨Z935,(R u98 Z1949 98),(R u63 Z3242 63),Z4053⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R Z2219 u111 111) u123 123),Z3651,Z4147⟩⟩,⟨⟨(R u67 Z333 67),Z1471,Z2647,Z3897⟩,⟨(R (R Z670 u69 69) u73 73),(R u67 Z1791 67),(R (R Z2961 u123 123) u125 125),Z3976⟩,⟨(R u82 Z998 82),(R (R Z2005 u111 111) u119 119),Z3467,(R Z4072 u96 96)⟩,⟨Z1235,Z2283,Z3735,(R Z4165 u124 124)⟩⟩,⟨⟨(R Z404 u80 80),Z1515,Z2736,Z3919⟩,⟨(R (R Z772 u80 80) u111 111),Z1850,Z3073,(R Z4013 u124 124)⟩,⟨Z1048,(R Z2060 u120 120),Z3538,(R Z4103 u43 43)⟩,⟨(R (R Z1286 u73 73) u81 81),Z2335,Z3789,(R (R Z1286 u73 73) u81 81)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z1366,Z2499,Z3837⟩,⟨Z557,(R u16 Z1620 16),(R u63 Z2814 63),Z3943⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1911 34),Z3186,(R Z4039 u43 43)⟩,⟨(R u82 Z1115 82),(R u98 Z2151 98),Z3616,Z4126⟩⟩,⟨⟨(R u1 Z213 1),Z1407,(R u98 (R u82 Z2587 82) 98),Z3876⟩,⟨Z628,Z1746,(R Z2884 u64 64),Z3961⟩,⟨Z948,Z1959,(R u63 Z3246 63),Z4058⟩,⟨Z1182,(R (R Z2245 u43 43) u48 48),Z3680,Z4153⟩⟩,⟨⟨(R u67 Z343 67),Z1490,Z2656,(R Z3903 u96 96)⟩,⟨(R Z719 u80 80),(R u34 Z1801 34),Z2966,(R Z3980 u126 126)⟩,⟨(R u82 Z1009 82),(R (R Z2010 u111 111) u119 119),Z3493,(R Z4076 u96 96)⟩,⟨Z1247,Z2299,Z3741,Z1247⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z1548 u96 96) u126 126),(R (R Z2750 u119 119) u125 125),Z3924⟩,⟨(R (R Z776 u95 95) u111 111),Z1867,(R Z3092 u64 64),Z4020⟩,⟨Z1064,(R Z2086 u43 43),Z3543,Z4108⟩,⟨(R u18 Z1303 18),(R u112 Z2357 112),Z3803,(R u18 Z1303 18)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z129 65) 67),Z1381,Z2525,Z3854⟩,⟨Z594,(R u34 (R u1 Z1666 1) 34),(R u63 Z2821 63),Z3947⟩,⟨(R u82 Z910 82),(R u98 Z1932 98),(R Z3199 u64 64),Z4044⟩,⟨Z1129,(R u98 Z2160 98),Z3632,Z4130⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),Z1423,Z2616,Z3881⟩,⟨Z637,Z1777,Z2933,(R Z3966 u96 96)⟩,⟨Z952,Z1979,Z3324,Z4062⟩,⟨Z1191,(R u112 Z2256 112),Z3691,(R Z4157 u126 126)⟩⟩,⟨⟨Z353,(R (R Z1499 u95 95) u125 125),Z2700,Z3911⟩,⟨Z724,(R u98 Z1827 98),Z2978,(R Z3987 u96 96)⟩,⟨Z1023,Z2021,Z3500,(R Z4081 u43 43)⟩,⟨Z1259,Z2309,Z3763,Z1259⟩⟩,⟨⟨Z512,(R u63 Z1562 63),Z2755,(R Z3929 u43 43)⟩,⟨(R u16 Z782 16),Z1877,(R u63 Z3125 63),Z4026⟩,⟨Z1076,Z2102,Z3572,(R Z4112 u124 124)⟩,⟨(R u82 Z1322 82),(R u112 Z2368 112),Z3809,(R u82 Z1322 82)⟩⟩⟩,⟨⟨⟨(R u67 Z173 67),(R (R Z1392 u95 95) u123 123),Z2541,Z3861⟩,⟨(R Z613 u80 80),(R u34 (R Z1729 u2 2) 34),Z2860,Z3953⟩,⟨Z917,(R u98 Z1942 98),(R u63 Z3238 63),(R Z4048 u124 124)⟩,⟨Z1154,Z2205,Z3639,Z4142⟩⟩,⟨⟨Z310,Z1447,(R (R Z2642 u119 119) u123 123),Z3885⟩,⟨Z654,(R u67 Z1781 67),Z2948,Z3971⟩,⟨(R u67 Z963 67),Z1984,Z3333,(R Z4067 u96 96)⟩,⟨Z1202,Z2276,Z3703,(R Z4161 u126 126)⟩⟩,⟨⟨(R Z400 u80 80),Z1507,Z2722,Z3915⟩,⟨(R u16 Z731 16),(R u98 Z1837 98),(R u63 Z3025 63),Z4002⟩,⟨Z1037,(R u112 Z2042 112),Z3521,Z4093⟩,⟨Z1268,(R (R Z2325 u111 111) u125 125),Z3774,Z1268⟩⟩,⟨⟨(R u67 Z543 67),(R u63 Z1569 63),Z2776,Z3934⟩,⟨(R u16 Z789 16),Z1892,(R u63 Z3135 63),(R Z4030 u120 120)⟩,⟨(R u18 Z1089 18),Z2117,Z3589,(R Z4117 u43 43)⟩,⟨(R u82 Z1329 82),(R u63 Z2398 63),Z3826,(R u82 Z1329 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),Z1343,(R u128 (R u112 Z2478 112) 128),Z3832⟩,⟨Z548,(R u16 Z1614 16),(R (R Z2805 u120 120) u126 126),(R Z3939 u126 126)⟩,⟨(R u18 (R u1 Z838 1) 18),Z1905,(R u63 Z3140 63),(R Z4035 u96 96)⟩,⟨(R u82 Z1109 82),(R u34 Z2134 34),Z3613,(R (R Z4122 u43 43) u124 124)⟩⟩,⟨⟨(R u1 Z206 1),Z1401,(R u98 (R u82 Z2577 82) 98),Z3873⟩,⟨Z618,(R u98 Z1740 98),(R Z2880 u64 64),Z3958⟩,⟨(R Z938 u3 3),(R u98 Z1950 98),(R u63 Z3243 63),(R Z4054 u43 43)⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R Z2221 u111 111) u123 123),Z3661,Z4148⟩⟩,⟨⟨Z334,Z1473,Z2652,Z3900⟩,⟨Z705,(R u67 Z1792 67),(R Z2962 u123 123),(R Z3977 u120 120)⟩,⟨(R u82 Z1000 82),(R Z2006 u111 111),Z3488,(R Z4073 u96 96)⟩,⟨Z1236,Z2287,Z3737,(R Z4166 u126 126)⟩⟩,⟨⟨(R Z405 u80 80),Z1516,Z2745,Z3920⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),Z1852,Z3075,Z4017⟩,⟨Z1051,Z2064,Z3539,Z4104⟩,⟨Z1288,Z2339,Z3791,Z1288⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z1367,Z2511,Z3839⟩,⟨(R u67 Z558 67),(R u16 Z1623 16),(R u63 Z2815 63),Z3944⟩,⟨(R u82 Z906 82),(R u34 Z1916 34),Z3194,Z4040⟩,⟨(R u82 Z1119 82),(R u98 Z2152 98),Z3617,Z4127⟩⟩,⟨⟨Z287,Z1412,Z2594,Z3877⟩,⟨Z631,Z1752,Z2912,Z3963⟩,⟨(R u67 Z949 67),Z1960,(R (R u63 Z3247 63) u64 64),Z4059⟩,⟨Z1186,(R u112 Z2250 112),Z3684,(R Z4154 u120 120)⟩⟩,⟨⟨(R u67 Z344 67),(R (R Z1495 u95 95) u125 125),Z2664,Z3906⟩,⟨(R Z720 u80 80),(R u34 Z1810 34),Z2968,Z3981⟩,⟨(R u82 Z1010 82),Z2011,Z3495,(R (R Z4077 u96 96) u124 124)⟩,⟨Z1248,Z2300,Z3745,Z1248⟩⟩,⟨⟨Z498,(R (R Z1552 u96 96) u126 126),(R Z2751 u125 125),(R Z3925 u96 96)⟩,⟨(R u16 Z778 16),Z1872,(R Z3093 u64 64),Z4022⟩,⟨(R (R Z1070 u69 69) u81 81),Z2091,Z3553,Z4109⟩,⟨(R u18 Z1306 18),(R u112 Z2359 112),Z3805,(R u18 Z1306 18)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z130 65) 67),(R (R Z1389 u95 95) u123 123),(R (R Z2537 u81 81) u97 97),Z3858⟩,⟨Z606,(R u34 (R u1 Z1668 1) 34),(R u63 Z2823 63),Z3949⟩,⟨(R u82 Z912 82),(R u98 Z1936 98),(R Z3200 u64 64),Z4045⟩,⟨Z1130,(R u98 Z2161 98),Z3633,(R Z4131 u124 124)⟩⟩,⟨⟨Z300,Z1428,Z2619,Z3882⟩,⟨Z638,Z1778,Z2934,Z3967⟩,⟨(R u67 Z960 67),Z1981,Z3325,(R Z4063 u124 124)⟩,⟨Z1192,Z2258,Z3694,(R Z4158 u120 120)⟩⟩,⟨⟨(R u16 Z362 16),Z1500,Z2712,Z3912⟩,⟨(R u16 Z726 16),(R u98 Z1828 98),(R (R Z3017 u124 124) u126 126),Z3993⟩,⟨Z1025,(R Z2033 u48 48),Z3505,Z4083⟩,⟨Z1260,Z2311,Z3765,Z1260⟩⟩,⟨⟨Z515,(R u63 Z1563 63),Z2756,Z3930⟩,⟨(R u16 Z783 16),Z1880,(R u63 Z3126 63),Z4027⟩,⟨(R u18 Z1077 18),(R (R Z2112 u73 73) u97 97),Z3574,(R Z4113 u126 126)⟩,⟨(R u82 Z1323 82),(R u112 Z2370 112),Z3813,(R u82 Z1323 82)⟩⟩⟩,⟨⟨⟨(R u67 Z174 67),(R (R Z1393 u95 95) u123 123),(R u34 (R u18 Z2551 18) 34),Z3862⟩,⟨(R Z614 u80 80),(R u98 Z1735 98),Z2871,Z3954⟩,⟨Z922,(R u98 Z1943 98),(R u63 Z3239 63),(R Z4049 u126 126)⟩,⟨Z1155,Z2211,Z3641,Z4143⟩⟩,⟨⟨Z320,Z1455,(R Z2644 u123 123),Z3886⟩,⟨Z660,(R u67 Z1782 67),Z2958,Z3973⟩,⟨Z970,Z1985,Z3335,(R (R Z4068 u43 43) u96 96)⟩,⟨Z1211,Z2277,Z3725,(R Z4162 u120 120)⟩⟩,⟨⟨(R Z401 u80 80),Z1509,Z2724,(R Z3916 u124 124)⟩,⟨(R u16 Z733 16),(R u98 Z1839 98),(R u63 Z3029 63),Z4005⟩,⟨Z1038,(R u112 Z2046 112),Z3524,(R Z4095 u120 120)⟩,⟨Z1274,(R (R Z2326 u111 111) u125 125),Z3784,Z1274⟩⟩,⟨⟨Z544,(R u63 Z1571 63),Z2778,Z3935⟩,⟨(R u16 Z791 16),(R (R Z1900 u69 69) u97 97),(R u63 Z3136 63),Z4031⟩,⟨(R u18 Z1094 18),(R u34 Z2119 34),Z3591,(R Z4118 u43 43)⟩,⟨(R u82 Z1331 82),(R u63 Z2402 63),Z3827,(R u82 Z1331 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
