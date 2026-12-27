import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s790427 : Store4 := (node (node (node (node (node (lf 1138823) (lf 1693419988130267224) (lf 1138823) (lf 1138823)) (node (lf 1318945) (lf 10940039198) (lf 1318945) (lf 1318945)) (lf 1482901) (lf 63228026216531)) (node (node (lf 13624369291) (lf 3440927) (lf 13624369291) (lf 13624369291)) (node (lf 15100813465) (lf 138550143057966) (lf 15100813465) (lf 15100813465)) (lf 2072749) (lf 123709622395033)) (node (node (lf 14161240211) (lf 3383707) (lf 14161240211) (lf 14161240211)) (node (lf 11879653513) (lf 16913031292) (lf 11879653513) (lf 11879653513)) (lf 109964519030918) (lf 1585320401054597152)) (node (node (lf 120409073901723) (lf 10201251864) (lf 120409073901723) (lf 120409073901723)) (node (lf 96768768655502) (lf 16913309820) (lf 96768768655502) (lf 96768768655502)) (lf 1504246261309063182) (lf 139104396091627))) (node (node (node (lf 1335435) (lf 1024091) (lf 1335435) (lf 1335435)) (node (lf 18144022437905) (lf 10603905054) (lf 18144022437905) (lf 18144022437905)) (lf 1515701) (lf 14832836821)) (node (node (lf 43432789811215) (lf 3424599) (lf 43432789811215) (lf 43432789811215)) (node (lf 1400995) (lf 119859250413626) (lf 1400995) (lf 1400995)) (lf 12349472928) (lf 120960977551514)) (node (node (lf 10671562903) (lf 102264245534736) (lf 10671562903) (lf 10671562903)) (node (lf 129205167055019) (lf 138552290541646) (lf 129205167055019) (lf 129205167055019)) (lf 1663051) (lf 125359560868002)) (node (node (lf 14832345237) (lf 10201481240) (lf 14832345237) (lf 14832345237)) (node (lf 11879702697) (lf 15704408170) (lf 11879702697) (lf 11879702697)) (lf 114363102478478) (lf 8855504637150434525356))) (node (node (node (lf 873787397950750854) (lf 942139) (lf 873787397950750854) (lf 873787397950750854)) (node (lf 53328528777233) (lf 138549069316126) (lf 53328528777233) (lf 53328528777233)) (lf 12550824107) (lf 1540279456911474710)) (node (node (lf 113810124955783) (lf 3490145) (lf 113810124955783) (lf 113810124955783)) (node (lf 1417385) (lf 128655343566906) (lf 1417385) (lf 1417385)) (lf 1859779) (lf 123709890977997)) (node (node (lf 6789122479188201341064) (lf 9664659472) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 8633913990596238000266) (lf 16912449622) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 129207314768011) (lf 2007269)) (node (node (lf 1288047087694561294) (lf 10940022812) (lf 1288047087694561294) (lf 1288047087694561294)) (node (lf 11879653521) (lf 16912449650) (lf 11879653521) (lf 11879653521)) (lf 62127843434513) (lf 132507057660081))) (node (node (node (lf 13355835527) (lf 139104597410012) (lf 13355835527) (lf 13355835527)) (node (lf 10805829777) (lf 1335416) (lf 10805829777) (lf 10805829777)) (lf 1532077) (lf 53332287348761)) (node (node (lf 97316511015049) (lf 3506545) (lf 97316511015049) (lf 97316511015049)) (node (lf 1026919682631073954) (lf 138550948364346) (lf 1026919682631073954) (lf 1026919682631073954)) (lf 1745101) (lf 9298167940976408625308)) (node (node (lf 32437673631771) (lf 10939990040) (lf 32437673631771) (lf 32437673631771)) (node (lf 15906250925) (lf 15033368672) (lf 15906250925) (lf 15906250925)) (lf 15906480331) (lf 128108407095464)) (node (node (lf 87971601793174) (lf 15369207836) (lf 87971601793174) (lf 87971601793174)) (lf 12550824083) (lf 8265082710607389065360) (lf 132506722107568)))) (node (node (node (node (lf 1204359) (lf 1693419988130136120) (lf 1204359) (lf 1204359)) (node (lf 18144022470681) (lf 102265185058846) (lf 18144022470681) (lf 18144022470681)) (lf 2007221) (lf 116562394103954)) (node (node (lf 13624500363) (lf 3473695) (lf 13624500363) (lf 13624500363)) (node (lf 15100813457) (lf 13087752250) (lf 15100813457) (lf 15100813457)) (lf 2072733) (lf 119311240331416)) (node (node (lf 14161436819) (lf 83572547584016) (lf 14161436819) (lf 14161436819)) (node (lf 15637815465) (lf 131955220676686) (lf 15637815465) (lf 15637815465)) (lf 14027399367) (lf 123709823844512)) (node (node (lf 120409073868939) (lf 123155503644696) (lf 120409073868939) (lf 120409073868939)) (node (lf 1450033) (lf 933990) (lf 1450033) (lf 1450033)) (lf 1504246261309030414) (lf 132507057873101))) (node (node (node (lf 1597579) (lf 1024059) (lf 1597579) (lf 1597579)) (node (lf 53328528793625) (lf 15369224222) (lf 53328528793625) (lf 53328528793625)) (lf 1515689) (lf 16443449557)) (node (node (lf 43433863553039) (lf 3375457) (lf 43433863553039) (lf 43433863553039)) (node (lf 1466531) (lf 123157785346106) (lf 1466531) (lf 1466531)) (lf 1630403) (lf 120410617757850)) (node (node (lf 10671546515) (lf 113259361976336) (lf 10671546515) (lf 10671546515)) (node (lf 129205167022219) (lf 15033172054) (lf 129205167022219) (lf 129205167022219)) (lf 129207314784459) (lf 1876195)) (node (node (lf 10551681742394114621454) (lf 10201530392) (lf 10551681742394114621454) (lf 10551681742394114621454)) (node (lf 11879702673) (lf 138554169589866) (lf 11879702673) (lf 11879702673)) (lf 113813011087502) (lf 9298226494919463764140))) (node (node (node (lf 9597689991) (lf 876603) (lf 9597689991) (lf 9597689991)) (node (lf 53328528744465) (lf 12483584058) (lf 53328528744465) (lf 53328528744465)) (lf 12550758555) (lf 1540279456911376406)) (node (node (lf 113811198828687) (lf 3514795) (lf 113811198828687) (lf 113811198828687)) (node (lf 1482921) (lf 131953878499386) (lf 1482921) (lf 1482921)) (lf 1679555) (lf 139103322218715)) (node (node (lf 7969822190145161576584) (lf 138548129792016) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1417387) (lf 14630666330) (lf 1417387) (lf 1417387)) (lf 8634004080183119200394) (lf 1908841)) (node (node (lf 88521357615255) (lf 102265050841116) (lf 88521357615255) (lf 88521357615255)) (node (lf 16174686377) (lf 16912449656) (lf 16174686377) (lf 16174686377)) (lf 62128917192721) (lf 132506990739664))) (node (node (node (lf 11476787339) (lf 3482023) (lf 11476787339) (lf 11476787339)) (node (lf 15100813471) (lf 16912769148) (lf 15100813471) (lf 15100813471)) (lf 1532061) (lf 66526426882073)) (node (node (lf 114909770817679) (lf 3424633) (lf 114909770817679) (lf 114909770817679)) (node (lf 11745435815) (lf 1876163) (lf 11745435815) (lf 11745435815)) (lf 1026937276964864194) (lf 1843297)) (node (node (lf 50029859676187) (lf 102264782405656) (lf 50029859676187) (lf 50029859676187)) (node (lf 1941677) (lf 138553498501216) (lf 1941677) (lf 1941677)) (lf 14832771277) (lf 129758144512202)) (node (node (lf 87971601793166) (lf 10469916700) (lf 87971601793166) (lf 87971601793166)) (lf 837768498751226002) (lf 8855378520966094717072) (lf 7852679251)))) (node (node (node (node (lf 1335431) (lf 1024115) (lf 1335431) (lf 1335431)) (node (lf 18144022470673) (lf 13087522846) (lf 18144022470673) (lf 18144022470673)) (lf 101167016493206) (lf 14564368595)) (node (node (lf 1171471) (lf 3522847) (lf 1171471) (lf 1171471)) (node (lf 8264866511433774596240) (lf 113262180548666) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 1515681) (lf 120960977617098)) (node (node (lf 954862087519248530) (lf 85771570872336) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 8560118009301034123400) (lf 13825359950) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 14564335817) (lf 123709823778976)) (node (node (lf 6862900449933387776138) (lf 15369175064) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 62125695688721) (lf 983142) (lf 62125695688721) (lf 62125695688721)) (lf 114912858300559) (lf 132507057873069))) (node (node (node (lf 1335443) (lf 942187) (lf 1335443) (lf 1335443)) (node (lf 53328528793617) (lf 10604036126) (lf 53328528793617) (lf 53328528793617)) (lf 1515673) (lf 14564368533)) (node (node (lf 43433863667727) (lf 3440993) (lf 43433863667727) (lf 43433863667727)) (node (lf 1859747) (lf 15369453626) (lf 1859747) (lf 1859747)) (lf 1663171) (lf 1810525)) (node (node (lf 10671546503) (lf 131951059927056) (lf 10671546503) (lf 10671546503)) (node (lf 6862972516324592599178) (lf 933974) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 129207314800843) (lf 1908965)) (node (node (lf 1288047087694594070) (lf 138548666662936) (lf 1288047087694594070) (lf 1288047087694594070)) (node (lf 16174686383) (lf 16107061360) (lf 16174686383) (lf 16174686383)) (lf 62128917192783) (lf 9298240007367613317292))) (node (node (node (lf 10134610055) (lf 745531) (lf 10134610055) (lf 10134610055)) (node (lf 10805829789) (lf 1597603) (lf 10805829789) (lf 10805829789)) (lf 102816283967642) (lf 1777753)) (node (node (lf 7600770206283894702214) (lf 3539297) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1876137) (lf 12483182650) (lf 1876137) (lf 1876137)) (lf 1679561) (lf 139103322218709)) (node (node (lf 7969822190145161560200) (lf 85772107743256) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 15906218155) (lf 138553095848026) (lf 15906218155) (lf 15906218155)) (lf 14027432139) (lf 66528037642343)) (node (node (lf 88521357615247) (lf 13087506460) (lf 88521357615247) (lf 88521357615247)) (lf 16174686353) (lf 132506252353743) (lf 132506990739632))) (node (node (node (lf 13624270987) (lf 3547567) (lf 13624270987) (lf 13624270987)) (node (lf 15100813469) (lf 102266258800686) (lf 15100813469) (lf 15100813469)) (lf 2072763) (lf 66526963769369)) (node (node (lf 10134659219) (lf 3449251) (lf 10134659219) (lf 10134659219)) (node (lf 11342766215) (lf 1597554) (lf 11342766215) (lf 11342766215)) (lf 1630279) (lf 1585320401323098144)) (node (node (lf 120407194820755) (lf 13087473688) (lf 120407194820755) (lf 120407194820755)) (node (lf 1433647) (lf 1876082) (lf 1433647) (lf 1433647)) (lf 15906513101) (lf 129758144512170)) (node (node (lf 87971601760398) (lf 10469965852) (lf 87971601760398) (lf 87971601760398)) (lf 1482931) (lf 8855446076609772716176) (lf 68727597867123)))) (node (node (node (node (lf 1204363) (lf 1024107) (lf 1204363) (lf 1204363)) (node (lf 53328528793629) (lf 113260301500446) (lf 53328528793629) (lf 53328528793629)) (lf 1515577) (lf 14832804051)) (node (node (lf 25840603766799) (lf 3359055) (lf 25840603766799) (lf 25840603766799)) (node (lf 1368227) (lf 12482953274) (lf 1368227) (lf 1368227)) (lf 1450145) (lf 120960977617050)) (node (node (lf 47830836387863) (lf 86871082516496) (lf 47830836387863) (lf 47830836387863)) (node (lf 129205167038635) (lf 13825409102) (lf 129205167038635) (lf 129205167038635)) (lf 15638077641) (lf 123709555343520)) (node (node (lf 10537361557) (lf 131951596797976) (lf 10537361557) (lf 10537361557)) (node (lf 132503030849709) (lf 16912449638) (lf 132503030849709) (lf 132503030849709)) (lf 114363102478534) (lf 139104396091565))) (node (node (node (lf 1597587) (lf 942171) (lf 1597587) (lf 1597587)) (node (lf 53328528777241) (lf 10604134430) (lf 53328528777241) (lf 53328528777241)) (lf 12416524441) (lf 14832803989)) (node (node (lf 113811198713999) (lf 3473761) (lf 113811198713999) (lf 113811198713999)) (node (lf 1384611) (lf 12483084346) (lf 1384611) (lf 1384611)) (lf 1728707) (lf 68725987057693)) (node (node (lf 1253401) (lf 9664610320) (lf 1253401) (lf 1253401)) (node (lf 8633859947400709554314) (lf 983126) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 129206509461643) (lf 1941733)) (node (node (lf 1288047087694594062) (lf 86871887822876) (lf 1288047087694594062) (lf 1288047087694594062)) (node (lf 16174686381) (lf 983154) (lf 16174686381) (lf 16174686381)) (lf 53331750412305) (lf 1657386792259289136))) (node (node (node (lf 11208351879) (lf 16980484317) (lf 11208351879) (lf 11208351879)) (node (lf 10805829785) (lf 1335410) (lf 10805829785) (lf 10805829785)) (lf 1532085) (lf 66526963769431)) (node (node (lf 7600842263877932630150) (lf 3457393) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1876141) (lf 12483231802) (lf 1876141) (lf 1876141)) (lf 1745097) (lf 139103322218701)) (node (node (lf 1269787) (lf 86871619387416) (lf 1269787) (lf 1269787)) (node (lf 1450157) (lf 15033319520) (lf 1450157) (lf 1450157)) (lf 14832738507) (lf 132506789159081)) (node (node (lf 88521357582479) (lf 113260167282716) (lf 88521357582479) (lf 88521357582479)) (lf 8855234388183685070992) (lf 132505178595473) (lf 132506990543024))) (node (node (node (lf 11476885643) (lf 3359007) (lf 11476885643) (lf 11476885643)) (node (lf 10805780625) (lf 11677876270) (lf 10805780625) (lf 10805780625)) (lf 2072757) (lf 123709622493337)) (node (node (lf 10403094675) (lf 3506553) (lf 10403094675) (lf 10403094675)) (node (lf 11879653543) (lf 1597560) (lf 11879653543) (lf 11879653543)) (lf 56630687948871) (lf 1585320401323032608)) (node (node (lf 120407194820747) (lf 113259898847256) (lf 120407194820747) (lf 120407194820747)) (node (lf 96768768688294) (lf 1876088) (lf 96768768688294) (lf 96768768688294)) (lf 15906611405) (lf 129207784521898)) (node (node (lf 87421510402190) (lf 138548935098396) (lf 87421510402190) (lf 87421510402190)) (lf 1515701) (lf 1728595) (lf 134705476960436)))))
set_option maxRecDepth 65536 in
private def p790427 : Prog := (q (q (q (q (q (q (q (q (w 0x5a217ac1450275 0x87a17bc16b0286 0x8f411d421f8482 0xbe60ea82008477) (w 0x69210fc21f0455 0x55417a42fb829a 0x87610e822485eb 0x4a2112c2330461)) (q (w 0xb0400842fd81e6 0xa4c00842ff8536 0x6d409d42938546 0x3c03241b5836e) (w 0x74410c400b8016 0x8f4114400f839e 0x64c0dbc22100cb 0x7fc0ae82188327))) (q (q (w 0x12402842298276 0x64c0354051821a 0xb8414d80b8847b 0xc0604b80508537) (w 0x89a181c0c901bd 0x90611582278482 0x4040c780690089 0x63e095814080d3)) (q (w 0x1a20c9c19300e1 0x14c0e1803d807a 0x19c022406980aa 0x1e40c68101007e) (w 0x284024805100d2 0x8141474045821a 0x51c0ec40518522 0x382033c1f703ea)))) (q (q (q (w 0x8da034c0bb01d2 0x4e40be41018436 0x73c0f54137826e 0x5a40a1818e831b) (w 0x61c0dc414382d6 0x2b40e581c882d7 0x7c01081de815b 0x7dc0a381788043)) (q (w 0x740ef418f83ea 0x3940f741b98036 0x6c03d41c982e6 0x7c40f4401f803e) (w 0x4b409781aa8397 0x4ee0d8813a83d3 0x7cc0fb80c303b1 0x97412c80108187))) (q (q (w 0x3fe07f81288363 0x70a057c0af0021 0x4e40d181c702b6 0x12c03c4135826a) (w 0x7c606b812883d7 0x5160e281450385 0x7020c5c18b0431 0x8cc11c41f382e6)) (q (w 0x8ce0a681668437 0x1b603681b70321 0x55e0d58157034d 0x1bc0d3c21f0381) (w 0x90c0428254843f 0x86e10d8230810b 0x8c60c881b700e1 0x5040b4801902cd))))) (q (q (q (q (w 0x18c0d5401982ce 0x7140c481c68283 0x44406980cc82cf 0x2b609880ac846f) (w 0x7fa07dc0ab01f5 0x2a406641d183a2 0x34605480d0819b 0x60a067c0a9019d)) (q (w 0x4b40a9412f825e 0x60e09682f482a7 0x7620f6c1cf03d9 0x2ac11b41d9839a) (w 0x72e0e781ca83ff 0x42007c00f0451 0x2a400840a7814e 0x2ae05580108153))) (q (q (w 0x42114c2810021 0x9c40084237852e 0x4614c80108473 0x2e2002c0050171) (w 0x3405c40098012 0xaec14a80b8801b 0x5760ae81ca8173 0x8da0e5c2850451)) (q (w 0x9d411c4229857a 0x4615f8010846f 0x36405881d903f1 0x8e606181d9831a) (w 0x1aa067c01b019d 0x3540f6406b836e 0x9660ed81df036f 0x66c02380890461)))) (q (q (q (w 0x4fc014823c8463 0x474108829c8053 0x8f614f82050542 0x3de09480d701ed) (w 0x74212cc14d04b1 0x62a081c2190206 0x7d2081c1030312 0x7e20a3c1f7028e)) (q (w 0x52c0ed418b81ea 0x5440d441d183c6 0x7ec17c406380c6 0x6a4020812e83c7) (w 0x76c06381ec83f3 0xf402a40c783be 0x57c0db403d80a6 0x69202ac1db03be))) (q (q (w 0x15409c815f83f2 0x61417d41b784b2 0x35606a80cc830b 0x6120dbc14d036d) (w 0x5640ec41858312 0x65c0e040c38186 0x7e605681b683b3 0x5cc0f9821b03dd)) (q (w 0x6060c0819083f7 0x1f4060803901ed 0x7f4100403980a6 0x1f60c4813a80a7) (w 0x1060d480410349 0x58207bc0470325 0x43c094413b8482 0xbc070418981e2)))))) (q (q (q (q (q (w 0x64e048826e805f 0x2c605880e700cd 0x3560ef80d503b5 0x7b2073c15b02f9) (w 0x61c0d4415b81b6 0x4ba0bec141025e 0x3f407d4187830e 0x7740ac81de81fb)) (q (w 0xac016824682b3 0xa1c013824a834b 0x4fc0b141a5834a 0x5c60b881ee8433) (w 0x6f209dc13b0381 0x56c0ee41ef835e 0x14114415b82b2 0xa4a10dc2dd0012))) (q (q (w 0x9661568009000a 0x1405480a701bd 0x962053c0b90012 0x340534259801a) (w 0x1400481ca814f 0x72e145800d0516 0x2c2120c2410381 0x5cc16140b183ce)) (q (w 0x55c0a9417382de 0x7f412741538356 0x6c068415784a6 0x5340b440d181c2) (w 0xadc0cd825a83cf 0x65c0cd826284bb 0x9ac0cc82d884c7 0x674130426384c6)))) (q (q (q (w 0x42c094419d8596 0xb3a135c0e904c3 0x37a0cec263033a 0x72a00dc0e10036) (w 0x5720e5c0f301de 0x27c0c440d981b2 0x2c605b80b082bb 0x4fc0b7802b02c5)) (q (w 0x62615682588057 0x966164816f04a5 0x98e122816f04ed 0x7360e681cf03e9) (w 0x7d6164813f05cd 0x412033c0bb00cd 0xe001801501fa 0x3f609f816d02c5))) (q (q (w 0x7740ed80230199 0x7740ac81ec8047 0xb8c0ea82ee82b3 0x24006801082c7) (w 0x50a0eec2df000a 0xb42000c001029e 0x2920a1c2cd03fa 0x29a0a7c17702ea)) (q (w 0x76a0bbc119022e 0xb820b2c1f702ca 0x7b616f82dd03fa 0x4417f81fd0435) (w 0x7b40028009001a 0x4b409980c68023 0x5440a040c78262 0x5060cd81808263))))) (q (q (q (q (w 0x62028c11d00a1 0x4ae0a682330256 0x4a40e180c10079 0x340d8403d8142) (w 0x99400282650012 0x3400280a88303 0x7b60e680a68363 0x7f6108820d0561)) (q (w 0x246048808f0485 0x10210dc00d0435 0x39c0b44041829a 0x84416640e785ee) (w 0x7de0f081f682d3 0xb4a033c06701bd 0x5bc1634243840a 0x6fe0de81bf032e))) (q (q (w 0xba2104c2090485 0x942103c207040a 0x6fe0df81bd032e 0x90e13e826303b1) (w 0x6bc179825903b1 0x9320dfc1bf0486 0x5ce0b9824b02da 0x82416a820f05e1)) (q (w 0x11c016807083b3 0x2e400481b08413 0x6c616e821a8173 0xb9210dc2270055) (w 0x65c02942438056 0x8da029c2c5058e 0x260048005001a 0x3614382190519)))) (q (q (q (w 0x7f415a821305d1 0x83610682ea83fb 0x236043808d0489 0x89c037800d0511) (w 0x3611a822b043a 0x64e0468193048d 0x84e152802d0505 0xbc210cc211051d)) (q (w 0xad2105c2110416 0x82e10582b9040a 0x4b60968151015d 0x54610782150569) (w 0x544154821105a5 0x8240b681a682a3 0xa9410882c4834f 0x87a0d3c1a70413))) (q (q (w 0x96c016816d00b2 0x83e12a826704be 0x856159821105d9 0x7020d3c20f034e) (w 0x36016816d001a 0x24412a80930489 0x60404780088123 0x9dc0d782c88127)) (q (w 0x87e08582fc841f 0x9e211bc2050361 0x23e0498181011e 0x24e1288243059d) (w 0xb2401681f501ed 0x4fc07b42438116 0x8e0f08022848b 0x69a123c121015a))))))) (q (q (q (q (q (q (w 0x3740fe82470246 0x82c0cc808b009e 0x3540dc8000834f 0x2b40fe8001829a) (w 0x69e0d3815101ba 0xb14171802d0489 0x6640458243040a 0x79408b80b88117)) (q (w 0x5340ed81df039e 0x81c10682f08173 0x22c05680b90333 0x7e40cc40b9834e) (w 0x76404580b9039f 0x6205cc1a7023a 0x4ac06182390266 0x53c052818b03ae))) (q (q (w 0x2d407981290236 0x13c0dd81cf0216 0x69c05c808b03b2 0xa6a00cc1a7023a) (w 0x814168404f846e 0x2e600c808b859a 0x48408e802303f9 0x8441534023815a)) (q (w 0x47c07d40c3859a 0x6c410881888257 0x47400c80c28267 0x86414140198172) (w 0x6402880190173 0x53e0ea81c88033 0x9a20c4c1230415 0x640c5c25b0422)))) (q (q (q (w 0x7260788008834f 0x4a40f88279023e 0x2360408087011a 0xb8c162802d01f9) (w 0x84c07e402d85da 0x84415982af054a 0x844177402d805a 0x65c00640fd856e)) (q (w 0x9ec16682c500b2 0xb2006c21105da 0xa9c0b681970482 0x400682b3054a) (w 0x82c06e824702a2 0x7f405680fd0312 0x4340c4820b011a 0xbba000c0b9034e))) (q (q (w 0x9a2006c2f3040a 0x64016c26d040a 0x18c0c381308033 0x13a031c1d90332) (w 0x9e4004408d822e 0x4c608c808c8013 0x5ac0d5416d8002 0xb140a6816b8352)) (q (w 0x89c037802b00ae 0x6f411a822b043a 0xb8c12781af004e 0x7640dd820504f6) (w 0x86c115402b8332 0x61e12981bf0592 0x5340ef811302d5 0xac0c382e682d7))))) (q (q (q (q (w 0x5ac015c08b032e 0x6ec0ec819903a2 0x2b4000811b001a 0x61e00c816d02ba) (w 0x4e40a5805502bd 0x6640db802b00ab 0x5b40ae818703b2 0x34000811b015a)) (q (w 0x46c0c9402b8032 0x7220a5c0010056 0x9e409481170232 0x2040a580870236) (w 0x400c810d0056 0x40288001023a 0x9640d782628003 0x7e00f80cc8033))) (q (q (w 0xae114820505fd 0xf2001c0170005 0x1c031403d821e 0x74402a40078416) (w 0x134003802a80a3 0x83a003c0010096 0x5240a680190276 0xb1a00cc1ad0352)) (q (w 0x14c164402b8126 0x1560b7816080a7 0x55c02a80530285 0x77c0a4802b0402) (w 0x414062811103a6 0xdc0098017000a 0x49c08b816b039a 0x2b402881190372)))) (q (q (q (w 0x8b411d822b044e 0x1fc0128019037a 0x25404c8061000e 0x374105819d0102) (w 0x1600080970376 0x63a009c01d02f9 0x54c0978139031a 0x3e400980ab0062)) (q (w 0x140678115024e 0x6ec030807f03d2 0x1c000809901ba 0x412002c20b0232) (w 0x762003c1ff002e 0x13a002c125000a 0x464094811701e6 0x2404781ee802f))) (q (q (w 0x80c11f82250236 0xa6c0ee8011033a 0x41c0858109021a 0x1408c81bb002e) (w 0x12c05440058416 0x1c03f4011809a 0x2b40ad80cb0022 0x82c00280c701ba)) (q (w 0x6dc0ec40078002 0x4403f8007006e 0x2b4063815b0196 0x26400280dd0416) (w 0x562003c1990002 0x66405681190226 0x4941058005000e 0x440558114800b)))))) (q (q (q (q (q (w 0x1e40f580150026 0x76403081e900f6 0x41058005000f 0x7ea008c11d000b) (w 0x924072801383aa 0x5615982af056e 0xb8a00bc01103f9 0x93c17682ef029e)) (q (w 0x6611782110202 0x640e0401d837a 0x6b40d4814d02e6 0x91c00a8151003a) (w 0x5c00ac00501ba 0x67404c80810022 0x660dd8001012e 0x41405e812d03bd))) (q (q (w 0x7605980ad01f6 0x33400e811f0265 0x3740a8805f00ba 0x400c80730022) (w 0x49400280170242 0xae12381fc8033 0x6540ce80490071 0xfc09540318252)) (q (w 0xc040248079020a 0x3c405f80c10122 0x7201bc1290246 0x35402e812d009a) (w 0x3c400a802102a2 0x4cc00080dd015a 0x4400b8121003e 0x6ec00080310252)))) (q (q (q (w 0x1400c811f01ba 0x5401b8132802b 0x640088001023e 0x4ca000c0050242) (w 0x484000810b0212 0x3740158011000a 0x982000c011000a 0x81416b400581e2)) (q (w 0x404d801185b6 0x5e10882aa802b 0x404d82d7023a 0x40084015802a) (w 0x7d40d280f68033 0x8140db829104da 0xb1200ec1d90332 0x4fc0ec8199036e))) (q (q (w 0x9a4171802701ee 0x22c00e828f049e 0x66c016401d815a 0x3400e808b003f) (w 0x860ba8232803b 0x9c07b813d03ea 0x814148825304da 0xae00e81d90332)) (q (w 0xb8c09f80210589 0x3dc09e81d90332 0xa3c1278269004e 0x22c00f801d0056) (w 0x28c050800d003f 0x3600a80810032 0x3408e82110505 0x3200ac015051e))))) (q (q (q (q (w 0xae0fe8021823a 0x416b8021002d 0x93c1088248805b 0xabc0f181908063) (w 0x84412e82b70566 0x5fc17d82c4806f 0x8c407281710073 0xdc17782ed02c6)) (q (w 0x88c11d80650202 0x54402380710442 0x6cc018818b004e 0x8412380c302a2) (w 0xac01680a30142 0x54006808101ba 0x68a003c007001b 0x4d40bd81c702ce))) (q (q (w 0x1e003820a802b 0x95a010c0050261 0x20c13f4027810a 0x7401382050522) (w 0x3401080070236 0x93c044801c8043 0x6c200ec28f04d2 0x740028119022e)) (q (w 0x76003800d0042 0x860e2818302bd 0x8403e82050581 0x2d401e81a1033e) (w 0x9e08b8119009e 0x6840cf807d0041 0xb7415e81b1007a 0x7408c8117004e)))) (q (q (q (w 0x82c0ec800d0032 0x76084804e8033 0x60404180f5003d 0x45c00481cb03ba) (w 0x46400e81290236 0x1c00c8011043e 0x1e1058001001a 0x4a406b808d0415)) (q (w 0x3410f8007021a 0x5c16b40078032 0x362000c0010013 0x840818015030a) (w 0x6cc0e281c3028a 0x1405a800102a2 0x1c006811d0252 0x6d400781c4800b))) (q (q (w 0x54400581e8801f 0x1140d0819f001e 0x2d40608005007a 0x47400081230252) (w 0x4cc0068007023e 0x1c08f811d0242 0x1609081328003 0x47c000810b023a)) (q (w 0x1c06e8023000e 0x1e02d806a8003 0xaaa005c0bb0605 0x562006c2a7032e) (w 0x66410581190192 0x3e000823d015a 0x7340bb800b0331 0x49c0078001047a)))))))) (q (q (q (q (q (w 0x38403b81048017 0x2e005820a8023 0x7b200ac0010479 0x87c11e80ed01fe) (w 0x36c0698066802f 0x5c05b80ef047a 0x6000800b001e 0x3e0fe800b823a)) (q (w 0x79c073813702bd 0xaba00cc033029a 0x4e15b82b30026 0x844176816303f5) (w 0x15410440138026 0x3ec02181ab0292 0x1a4008802500ea 0x38c08f81330176))) (q (q (w 0xc411582270026 0x54400c81730382 0x674000800f0242 0x20404d8099012e) (w 0x26c004800b002a 0x3a409940118016 0x2c008811f0252 0x4600a80010242)) (q (w 0x44084810b0009 0x37a002c00b0002 0x4607480bb01a2 0x8ec03280370589) (w 0x1c407b8221027e 0x2ec034802f004a 0x660c5804701d6 0x641718211055d)))) (q (q (q (w 0x67405c81330186 0x48404080a5023e 0x40058015000a 0x6a200cc0010246) (w 0x53402b81db042e 0x94001803500de 0x4cc05d80690036 0x38c11a821d023e)) (q (w 0x484056801303e6 0x85405c803102a2 0x43400280150012 0x2040078019013e) (w 0x32009c0010016 0x2407e819702d2 0x502004c00b0026 0x6cc0204007800e))) (q (q (w 0xd405780070552 0x1a400d80250006 0xab408f80a70176 0x84413981270546) (w 0x11c051809d0102 0x1b40148038800f 0xb8c15a827b00b2 0x2040238125000e)) (q (w 0xc4050818b013a 0x5440d980b90146 0x5400580fd0186 0x40078121000a) (w 0x66c06140058012 0x284002818b01fa 0x4ca002c00b0012 0x54090826b0016))))) (q (w 0x160008005023e 0x5540bc809b0069 0x5940ed81470076 0x6c00181e103ee) (w 0x42c05d80690022 0x47c0538017015a 0x37407680b1039a 0x40058005002a))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok790427 : (runProg 5 (evenMask 217) (s790427,get4 s790427 0) p790427).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z2 := (m.pinC 0 1 (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h55 h61 h91 h94 h96 h123 h128
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u65 := Z2
  have u82 := Z884
  have u98 := Z1713
  have u59 := (R u123 Z3018 123)
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u95 := (R u127 (R u123 Z3259 123) 127)
  have u66 := Z3894
  have u124 := (R u127 (R u123 (R u91 Z3051 91) 123) 127)
  have u121 := (R u127 (R u123 (R u91 Z3057 91) 123) 127)
  have u115 := (R u127 (R u123 (R u91 Z3062 91) 123) 127)
  have u107 := (R u127 (R u123 (R u91 Z3063 91) 123) 127)
  have good : Claims4 f s790427 := ⟨⟨⟨⟨⟨(R u65 Z24 65),(R (R Z3092 u59 59) u64 64),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z777,Z3962,Z777,Z777⟩,(R u94 (R u82 Z1331 82) 94),Z2076⟩,⟨⟨(R u65 Z238 65),Z3463,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u96 Z822 96),Z4033,(R u96 Z822 96),(R u96 Z822 96)⟩,(R u96 (R u94 Z1541 94) 96),Z2267⟩,⟨⟨(R u65 Z450 65),Z3881,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u82 Z1008 82),Z4102,(R u82 Z1008 82),(R u82 Z1008 82)⟩,(R (R Z1796 u107 107) u115 115),(R (R Z2460 u47 47) u64 64)⟩,⟨⟨Z660,(R Z3929 u107 107),Z660,Z660⟩,⟨(R (R Z1180 u95 95) u119 119),Z4152,(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩,(R (R Z1982 u47 47) u55 55),Z2781⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u63 (R u61 Z3127 61) 63),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z782,(R Z3970 u107 107),Z782,Z782⟩,(R u96 (R u91 Z1421 91) 96),(R u98 Z2154 98)⟩,⟨⟨Z309,Z3719,Z309,Z309⟩,⟨(R u82 (R u65 Z862 65) 82),Z4055,(R u82 (R u65 Z862 65) 82),(R u82 (R u65 Z862 65) 82)⟩,(R (R u96 (R Z1657 u95 95) 96) u128 128),(R (R Z2326 u111 111) u125 125)⟩,⟨⟨(R u91 Z544 91),Z3902,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1064,Z4113,Z1064,Z1064⟩,Z1852,(R (R Z2538 u115 115) u121 121)⟩,⟨⟨(R u94 Z716 94),(R Z3937 u121 121),(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R u96 Z1213 96),(R Z4159 u121 121),(R u96 Z1213 96),(R u96 Z1213 96)⟩,(R (R Z2008 u111 111) u119 119),Z2802⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R u63 (R u61 Z3137 61) 63),(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,⟨Z792,Z3980,Z792,Z792⟩,(R u94 Z1478 94),(R (R Z2193 u47 47) u59 59)⟩,⟨⟨Z344,Z3762,Z344,Z344⟩,⟨(R u82 Z906 82),Z4060,(R u82 Z906 82),(R u82 Z906 82)⟩,(R u98 (R u65 Z1695 65) 98),Z2357⟩,⟨⟨Z612,(R Z3916 u124 124),Z612,Z612⟩,⟨Z1074,(R Z4123 u107 107),Z1074,Z1074⟩,Z1898,(R u98 (R u82 Z2587 82) 98)⟩,⟨⟨(R (R Z749 u31 31) u47 47),Z3942,(R (R Z749 u31 31) u47 47),(R (R Z749 u31 31) u47 47)⟩,⟨(R u96 Z1225 96),(R Z4166 u121 121),(R u96 Z1225 96),(R u96 Z1225 96)⟩,Z2021,Z2901⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z3224 u125 125) u128 128),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u96 Z811 96),(R Z4014 u124 124),(R u96 Z811 96),(R u96 Z811 96)⟩,(R u96 (R u94 Z1528 94) 96),Z2230⟩,⟨⟨Z385,Z3831,Z385,Z385⟩,⟨(R u82 (R Z916 u66 66) 82),Z4064,(R u82 (R Z916 u66 66) 82),(R u82 (R Z916 u66 66) 82)⟩,(R u98 Z1739 98),Z2381⟩,⟨⟨Z621,Z3921,Z621,Z621⟩,⟨(R u82 Z1115 82),(R Z4139 u124 124),(R u82 Z1115 82),(R u82 Z1115 82)⟩,(R u98 Z1937 98),(R (R Z2697 u115 115) u124 124)⟩,⟨⟨(R (R Z773 u95 95) u111 111),Z3954,(R (R Z773 u95 95) u111 111),(R (R Z773 u95 95) u111 111)⟩,(R u91 Z1273 91),Z2059,(R (R Z2910 u119 119) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3094 u59 59) u64 64),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z778,Z3965,Z778,Z778⟩,(R u94 (R u82 Z1332 82) 94),(R (R Z2114 u107 107) u121 121)⟩,⟨⟨(R u65 Z239 65),Z3464,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u96 Z823 96),Z4052,(R u96 Z823 96),(R u96 Z823 96)⟩,(R u96 (R u94 Z1542 94) 96),(R (R Z2273 u107 107) u124 124)⟩,⟨⟨(R u65 Z452 65),Z3895,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u82 Z1009 82),Z4110,(R u82 Z1009 82),(R u82 Z1009 82)⟩,(R u98 Z1826 98),(R (R Z2484 u111 111) u128 128)⟩,⟨⟨Z664,Z3931,Z664,Z664⟩,⟨Z1182,(R (R Z4155 u115 115) u121 121),Z1182,Z1182⟩,(R (R Z1983 u47 47) u55 55),Z2782⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u63 (R u61 Z3128 61) 63),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z784,Z3974,Z784,Z784⟩,(R u96 (R u91 Z1425 91) 96),(R u98 Z2157 98)⟩,⟨⟨Z310,Z3758,Z310,Z310⟩,⟨(R u82 (R u65 Z864 65) 82),Z4056,(R u82 (R u65 Z864 65) 82),(R u82 (R u65 Z864 65) 82)⟩,(R u98 (R u65 Z1689 65) 98),(R (R Z2328 u111 111) u125 125)⟩,⟨⟨(R u91 Z550 91),Z3906,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1069,(R Z4115 u107 107),Z1069,Z1069⟩,Z1886,(R u98 (R u82 Z2577 82) 98)⟩,⟨⟨(R Z746 u47 47),(R Z3938 u124 124),(R Z746 u47 47),(R Z746 u47 47)⟩,⟨(R u96 Z1216 96),Z4161,(R u96 Z1216 96),(R u96 Z1216 96)⟩,(R (R Z2010 u111 111) u119 119),Z2804⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u63 (R u61 Z3139 61) 63),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z795,Z3986,Z795,Z795⟩,(R u94 Z1481 94),(R (R Z2195 u47 47) u59 59)⟩,⟨⟨Z346,Z3763,Z346,Z346⟩,⟨(R u82 Z907 82),Z4061,(R u82 Z907 82),(R u82 Z907 82)⟩,(R u98 Z1731 98),Z2358⟩,⟨⟨Z616,Z3917,Z616,Z616⟩,⟨(R u94 (R u82 Z1107 82) 94),(R Z4130 u121 121),(R u94 (R u82 Z1107 82) 94),(R u94 (R u82 Z1107 82) 94)⟩,Z1901,Z2647⟩,⟨⟨Z751,Z3945,Z751,Z751⟩,⟨(R u96 Z1226 96),(R Z4167 u124 124),(R u96 Z1226 96),(R u96 Z1226 96)⟩,Z2031,(R (R Z2906 u119 119) u128 128)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3335,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u96 Z813 96),Z4016,(R u96 Z813 96),(R u96 Z813 96)⟩,(R u96 (R u94 Z1529 94) 96),Z2233⟩,⟨⟨Z388,Z3860,Z388,Z388⟩,⟨(R u91 Z948 91),Z4090,(R u91 Z948 91),(R u91 Z948 91)⟩,(R u98 (R Z1745 u66 66) 98),Z2435⟩,⟨⟨Z622,Z3924,Z622,Z622⟩,⟨(R u94 (R u82 Z1120 82) 94),Z4140,(R u94 (R u82 Z1120 82) 94),(R u94 (R u82 Z1120 82) 94)⟩,(R u98 Z1942 98),(R (R Z2747 u119 119) u125 125)⟩,⟨⟨(R (R Z774 u95 95) u111 111),(R Z3958 u121 121),(R (R Z774 u95 95) u111 111),(R (R Z774 u95 95) u111 111)⟩,(R Z1286 u121 121),Z2060,(R u61 Z2918 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u63 (R u61 Z3125 61) 63),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z779,Z3968,Z779,Z779⟩,(R (R u91 Z1388 91) u95 95),(R u98 Z2145 98)⟩,⟨⟨Z300,Z3467,Z300,Z300⟩,⟨Z825,Z4053,Z825,Z825⟩,(R u96 (R u94 Z1644 94) 96),(R (R Z2323 u111 111) u125 125)⟩,⟨⟨(R Z510 u66 66),Z3896,(R Z510 u66 66),(R Z510 u66 66)⟩,⟨Z1021,(R Z4111 u121 121),Z1021,Z1021⟩,(R u98 Z1836 98),(R (R Z2485 u111 111) u128 128)⟩,⟨⟨Z665,Z3933,Z665,Z665⟩,⟨Z1192,(R (R Z4156 u115 115) u124 124),Z1192,Z1192⟩,Z1988,Z2783⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u63 (R u61 Z3135 61) 63),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z786,(R Z3975 u115 115),Z786,Z786⟩,(R u96 (R u91 Z1426 91) 96),(R u98 Z2158 98)⟩,⟨⟨Z320,Z3760,Z320,Z320⟩,⟨(R u82 (R u65 Z866 65) 82),Z4058,(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,(R u98 (R u65 Z1692 65) 98),Z2329⟩,⟨⟨(R u91 Z555 91),Z3914,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1070,(R (R Z4121 u107 107) u121 121),Z1070,Z1070⟩,Z1892,(R u98 (R u82 Z2583 82) 98)⟩,⟨⟨(R (R Z747 u31 31) u47 47),Z3939,(R (R Z747 u31 31) u47 47),(R (R Z747 u31 31) u47 47)⟩,⟨(R u96 Z1217 96),(R Z4162 u121 121),(R u96 Z1217 96),(R u96 Z1217 96)⟩,Z2019,Z2805⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u63 (R u61 Z3140 61) 63),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u96 Z806 96),Z3992,(R u96 Z806 96),(R u96 Z806 96)⟩,(R (R Z1499 u95 95) u125 125),Z2223⟩,⟨⟨Z348,Z3764,Z348,Z348⟩,⟨(R u82 Z909 82),(R Z4062 u121 121),(R u82 Z909 82),(R u82 Z909 82)⟩,(R u98 Z1735 98),Z2367⟩,⟨⟨Z617,Z3918,Z617,Z617⟩,⟨(R u82 Z1109 82),Z4132,(R u82 Z1109 82),(R u82 Z1109 82)⟩,(R u98 Z1932 98),Z2652⟩,⟨⟨Z752,Z3948,Z752,Z752⟩,(R u96 Z1228 96),Z2045,(R (R Z2907 u119 119) u128 128)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3339,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u96 Z819 96),Z4018,(R u96 Z819 96),(R u96 Z819 96)⟩,(R u96 (R u94 Z1530 94) 96),Z2242⟩,⟨⟨(R u65 Z434 65),Z3861,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u91 Z951 91),(R Z4098 u121 121),(R u91 Z951 91),(R u91 Z951 91)⟩,Z1746,(R (R Z2458 u47 47) u64 64)⟩,⟨⟨Z657,Z3927,Z657,Z657⟩,⟨Z1129,(R Z4148 u121 121),Z1129,Z1129⟩,(R u98 Z1943 98),(R (R Z2748 u119 119) u125 125)⟩,⟨⟨(R (R Z775 u95 95) u111 111),(R Z3959 u124 124),(R (R Z775 u95 95) u111 111),(R (R Z775 u95 95) u111 111)⟩,(R u94 (R u82 Z1319 82) 94),Z2063,Z2966⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u63 (R u61 Z3126 61) 63),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z781,Z3969,Z781,Z781⟩,Z1394,(R u98 Z2148 98)⟩,⟨⟨Z308,Z3680,Z308,Z308⟩,⟨(R u82 (R u65 Z859 65) 82),(R Z4054 u107 107),(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,(R u96 (R u94 Z1646 94) 96),(R (R Z2325 u111 111) u125 125)⟩,⟨⟨Z519,Z3897,Z519,Z519⟩,⟨Z1058,(R Z4112 u124 124),Z1058,Z1058⟩,(R u98 Z1837 98),(R (R Z2486 u111 111) u128 128)⟩,⟨⟨(R u94 Z703 94),Z3936,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨Z1212,(R Z4157 u115 115),Z1212,Z1212⟩,(R (R Z2005 u111 111) u119 119),Z2794⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u63 (R u61 Z3136 61) 63),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z790,(R Z3978 u121 121),Z790,Z790⟩,(R u96 Z1437 96),(R u98 Z2161 98)⟩,⟨⟨Z336,Z3761,Z336,Z336⟩,⟨(R u82 Z901 82),(R Z4059 u115 115),(R u82 Z901 82),(R u82 Z901 82)⟩,(R u98 (R u65 Z1694 65) 98),Z2345⟩,⟨⟨Z565,(R Z3915 u121 121),Z565,Z565⟩,⟨Z1072,(R (R Z4122 u107 107) u124 124),Z1072,Z1072⟩,Z1894,(R u98 (R u82 Z2586 82) 98)⟩,⟨⟨(R (R Z748 u31 31) u47 47),Z3940,(R (R Z748 u31 31) u47 47),(R (R Z748 u31 31) u47 47)⟩,⟨(R u96 Z1223 96),(R (R Z4165 u121 121) u124 124),(R u96 Z1223 96),(R u96 Z1223 96)⟩,Z2020,(R (R Z2884 u55 55) u64 64)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u94 Z3223 94),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u96 Z809 96),(R Z4012 u121 121),(R u96 Z809 96),(R u96 Z809 96)⟩,(R u96 (R u94 Z1527 94) 96),Z2229⟩,⟨⟨Z349,Z3829,Z349,Z349⟩,⟨(R u82 Z912 82),(R Z4063 u124 124),(R u82 Z912 82),(R u82 Z912 82)⟩,(R u98 Z1736 98),Z2369⟩,⟨⟨Z618,Z3919,Z618,Z618⟩,⟨(R u94 (R u82 Z1113 82) 94),(R Z4138 u121 121),(R u94 (R u82 Z1113 82) 94),(R u94 (R u82 Z1113 82) 94)⟩,(R u98 Z1936 98),Z2692⟩,⟨⟨Z755,Z3949,Z755,Z755⟩,Z1231,Z2047,(R (R Z2909 u119 119) u128 128)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3460,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u96 Z820 96),(R Z4031 u121 121),(R u96 Z820 96),(R u96 Z820 96)⟩,(R u96 (R u94 Z1539 94) 96),Z2262⟩,⟨⟨(R u65 Z437 65),Z3863,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u82 Z997 82),(R Z4100 u124 124),(R u82 Z997 82),(R u82 Z997 82)⟩,Z1763,(R (R Z2459 u47 47) u64 64)⟩,⟨⟨Z659,Z3928,Z659,Z659⟩,⟨(R (R Z1177 u95 95) u119 119),(R Z4150 u124 124),(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,(R u98 Z1948 98),(R (R Z2752 u119 119) u125 125)⟩,⟨⟨(R (R Z776 u95 95) u111 111),Z3960,(R (R Z776 u95 95) u111 111),(R (R Z776 u95 95) u111 111)⟩,(R u94 (R u82 Z1325 82) 94),Z2064,(R (R Z3015 u121 121) u124 124)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p790427 ok790427)
