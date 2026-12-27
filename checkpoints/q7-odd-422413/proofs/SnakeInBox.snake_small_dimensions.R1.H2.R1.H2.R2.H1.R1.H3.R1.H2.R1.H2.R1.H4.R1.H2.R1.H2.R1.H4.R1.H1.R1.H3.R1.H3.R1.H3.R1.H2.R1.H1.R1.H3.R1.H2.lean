import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s2400356 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 138550679928886) (lf 155655) (lf 155655)) (lf 1499191) (lf 1585320401457315920) (lf 3309861)) (node (node (lf 5570453523) (lf 15705350250) (lf 5570453523) (lf 5570453523)) (lf 4228309039) (lf 61030211084387) (lf 3424599)) (node (lf 1482925) (lf 15638143177) (lf 16175145137) (lf 3473785)) (node (lf 15906218125) (lf 5973385299) (lf 136904835801273) (lf 827420))) (node (node (node (lf 13355786375) (lf 14362001475) (lf 13355786375) (lf 13355786375)) (lf 101167352037526) (lf 8634112179769926238370) (lf 3195187)) (node (node (lf 14429905047) (lf 136355146301546) (lf 14429905047) (lf 14429905047)) (lf 1859779) (lf 1941613) (lf 3260771)) (node (lf 100617059360903) (lf 1695823) (lf 16376553698) (lf 3473791)) (node (lf 96768768688270) (lf 103367511432038939215151174) (lf 1711436585663037500) (lf 13825064995))) (node (node (node (lf 5033517067) (lf 16912449603) (lf 5033517067) (lf 5033517067)) (lf 101717107974297) (lf 65427989127207) (lf 3506491)) (node (lf 10738647182) (lf 47834058006599) (lf 132507057627309) (lf 3457387)) (node (lf 11342766217) (lf 1712209) (lf 139104664576181) (lf 128652524994576)) (node (lf 132503030849709) (lf 66526963769429) (lf 2072817) (lf 16643981347))) (node (node (node (lf 13892968591) (lf 128657222615126) (lf 13892968591) (lf 13892968591)) (lf 4094124085) (lf 62129454243881) (lf 3211591)) (node (lf 319523) (lf 7896134315035445444742) (lf 62129856946225) (lf 3539313)) (node (lf 95669055742114) (lf 114912858316945) (lf 66528440295513) (lf 126454038577176)) (node (lf 133602945179827) (lf 136903762043033) (lf 3547567) (lf 133052584837166)))) (node (node (node (node (lf 1597575) (lf 14362001466) (lf 1597575) (lf 1597575)) (lf 65424767508519) (lf 1585320401054597152) (lf 3309863)) (node (node (lf 47832447000599) (lf 16242221170) (lf 47832447000599) (lf 47832447000599)) (lf 3825606689) (lf 61030076801099) (lf 3211609)) (node (lf 1368103) (lf 12175328511995280900106) (lf 1990771) (lf 3219847)) (node (lf 61026184060971) (lf 5973385237) (lf 8389615675) (lf 16107044892))) (node (node (node (lf 11208417415) (lf 1876035) (lf 11208417415) (lf 11208417415)) (lf 66524279136309) (lf 860261) (lf 3359031)) (node (node (lf 48930482233365) (lf 138554572243056) (lf 48930482233365) (lf 48930482233365)) (lf 11953940565911115726914) (lf 68726792478765) (lf 3408231)) (node (lf 6715398561535624495238) (lf 43435743043599) (lf 2007157) (lf 9663905808)) (node (lf 3288719405) (lf 14497276102) (lf 1007735) (lf 15033172003))) (node (node (node (lf 43433863536651) (lf 13825253454) (lf 43433863536651) (lf 43433863536651)) (lf 136901614297241) (lf 108203214782563847118798886) (lf 3408193)) (node (lf 2214830097) (lf 56630687883271) (lf 7584211023) (lf 3244397)) (node (lf 15637881001) (lf 62127843434569) (lf 8121147479) (lf 138548129792016)) (node (lf 1080961228892078224) (lf 53332287234073) (lf 1974497) (lf 100067235512366))) (node (node (node (lf 44533509529617) (lf 138552827412566) (lf 44533509529617) (lf 44533509529617)) (lf 68723570860085) (lf 66528037642281) (lf 3359055)) (node (lf 1368227) (lf 5436416071) (lf 62129722695729) (lf 3506547)) (node (lf 3288703019) (lf 132506252353743) (lf 66528306077753) (lf 136349643374616)) (node (lf 3825639475) (lf 1843405) (lf 3211535) (lf 12214362166)))) (node (node (node (node (lf 1543626759) (lf 15435874362) (lf 1543626759) (lf 1543626759)) (lf 93696104730989123407757334) (lf 15101272225) (lf 3309867)) (node (node (lf 10268893319) (lf 16913309820) (lf 10268893319) (lf 10268893319)) (lf 1441185969377509408) (lf 109412288176133265261609002) (lf 3440993)) (node (lf 56628540203047) (lf 7315529805) (lf 67627817787443) (lf 3441021)) (node (lf 91277957943850287122169894) (lf 1761367) (lf 2072701) (lf 11677319203))) (node (node (node (lf 9740205152083657170950) (lf 15704342595) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 66524279136297) (lf 1908965) (lf 3506487)) (node (lf 7969822186296669536392) (lf 1679561) (lf 110016382146554406048989228) (lf 3539303)) (node (lf 3288670247) (lf 100949364644900102929465358) (lf 68727597867093) (lf 9664151568)) (node (lf 3288719377) (lf 1777753) (lf 974959) (lf 15435874339))) (node (node (node (lf 96216999387271) (lf 131955220676686) (lf 96216999387271) (lf 96216999387271)) (lf 67624059232307) (lf 127008828350631) (lf 3522881)) (node (lf 53328528744465) (lf 127007486189767) (lf 7449960495) (lf 3244399)) (node (lf 32438747504683) (lf 62128917192781) (lf 7986896951) (lf 100065759117336)) (node (lf 63225878454323) (lf 123709622509781) (lf 3195139) (lf 113261375242286))) (node (node (node (lf 6493974569610265067656) (lf 128657893703776) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 4094009373) (lf 136905372803303) (lf 3490127)) (node (lf 434221) (lf 7047094345) (lf 13577312605488510992432) (lf 3342709)) (node (lf 4094042157) (lf 8855446076609772716176) (lf 13872496543863466164280) (lf 11677319196)) (node (lf 3825639445) (lf 16980386005) (lf 3490077) (lf 123157516910646)))) (node (node (node (node (lf 4764917767) (lf 16643981370) (lf 4764917767) (lf 4764917767)) (lf 101717107859607) (lf 106993846205060452603936802) (lf 3457327)) (node (node (lf 118207768879239) (lf 136354877866086) (lf 118207768879239) (lf 118207768879239)) (lf 614467) (lf 129758144512170) (lf 3539297)) (node (lf 100617059377319) (lf 14027432077) (lf 111830139851395719213367346) (lf 3359103)) (node (lf 97318524510375) (lf 52232775720983) (lf 1711436586065756268) (lf 475171))) (node (node (node (lf 92919001391241) (lf 16241279043) (lf 92919001391241) (lf 92919001391241)) (lf 3825541145) (lf 61029942616163) (lf 3359035)) (node (lf 1319063) (lf 1876173) (lf 132507057873101) (lf 3309929)) (node (lf 7046832169) (lf 114363102445710) (lf 112434676557187076642734132) (lf 117657408552976)) (node (lf 7583703085) (lf 66526963769431) (lf 909375) (lf 16107044899))) (node (node (node (lf 113811198713999) (lf 123159664394326) (lf 113811198713999) (lf 113811198713999)) (lf 94905178124558541550665770) (lf 127008761233574) (lf 3227973)) (node (lf 10805780625) (lf 127008023109831) (lf 110620845065368920025317422) (lf 3441009)) (node (lf 58827026554891) (lf 53331750363153) (lf 113038991888536552793096246) (lf 113259898847256)) (node (lf 63225610002451) (lf 136904298930391) (lf 3350935) (lf 15369355310))) (node (node (node (lf 1543675923) (lf 138553498501216) (lf 1543675923) (lf 1543675923)) (lf 516151) (lf 8855486620552901755048) (lf 3293523)) (node (lf 1482915) (lf 14564270279) (lf 16175177961) (lf 3375481)) (node (lf 11879686315) (lf 63227757748243) (lf 16712114393) (lf 1597468)) (node (lf 12416622771) (lf 6510338127) (lf 3178789) (lf 128655075131446))))) (node (node (node (node (node (lf 155659) (lf 548922) (lf 155659) (lf 155659)) (lf 31339772796967) (lf 1585320401457315872) (lf 3326245)) (node (node (lf 14228553877) (lf 16107044965) (lf 14228553877) (lf 14228553877)) (lf 4094107697) (lf 61030211084331) (lf 3473751)) (node (lf 1876141) (lf 15638012041) (lf 132506789224625) (lf 3506553)) (node (lf 1433647) (lf 7852433491) (lf 1121530463204868280) (lf 1875996))) (node (node (node (lf 10134610055) (lf 14362894422) (lf 10134610055) (lf 10134610055)) (lf 100617260679318) (lf 8929260084949279064226) (lf 3277107)) (node (node (lf 118209782145159) (lf 138554169589866) (lf 118209782145159) (lf 118209782145159)) (lf 630857) (lf 68727060930667) (lf 3309923)) (node (lf 127005875364007) (lf 44535523139655) (lf 134156727894194) (lf 3506559)) (node (lf 96768768655502) (lf 103367511432038939215151126) (lf 2072821) (lf 13825761358))) (node (node (node (lf 13691617421) (lf 16913031292) (lf 13691617421) (lf 13691617421)) (lf 136901614297269) (lf 61029808365607) (lf 3522875)) (node (lf 1318945) (lf 56630151028807) (lf 9298240007367613317292) (lf 3506539)) (node (lf 15637749927) (lf 53331750412365) (lf 9298276040562678857908) (lf 131951059927056)) (node (lf 97318524493969) (lf 53332287332377) (lf 2072801) (lf 16644333688))) (node (node (node (lf 927837190414786694) (lf 131955757547606) (lf 927837190414786694) (lf 927837190414786694)) (lf 4094124077) (lf 66527500755017) (lf 3162443)) (node (lf 352291) (lf 8486430125394151096454) (lf 62129856913489) (lf 3359091)) (node (lf 128654404575394) (lf 123709085573321) (lf 66528440295481) (lf 128653061865496)) (node (lf 100067639189666) (lf 9150593986187843240136) (lf 3383707) (lf 136351119769646)))) (node (node (node (node (lf 13020446854) (lf 15033172026) (lf 13020446854) (lf 13020446854)) (lf 65424633258023) (lf 1843417) (lf 3326247)) (node (node (lf 47832446984211) (lf 16643981413) (lf 47832446984211) (lf 47832446984211)) (lf 1441185969646010416) (lf 61030076801067) (lf 3318163)) (node (lf 30239724216359) (lf 1679437) (lf 65428794531939) (lf 3375485)) (node (lf 61026184060967) (lf 1777877) (lf 8255332459) (lf 16241279004))) (node (node (node (lf 13355901063) (lf 1876163) (lf 13355901063) (lf 13355901063)) (lf 3825655849) (lf 893029) (lf 3408183)) (node (node (lf 84628054252200188107210772) (lf 136355683172466) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 1646787) (lf 68727060930637) (lf 3424615)) (node (lf 8486285992611741450374) (lf 52232104534031) (lf 68727597867123) (lf 10939924496)) (node (lf 62125695688749) (lf 14497276054) (lf 1007727) (lf 15033720928))) (node (node (node (lf 43433863536647) (lf 15369617486) (lf 43433863536647) (lf 43433863536647)) (lf 1116994424628740264) (lf 108203214782563847118569510) (lf 3440961)) (node (lf 53328528777233) (lf 98530627489893313900199942) (lf 7584210991) (lf 3309933)) (node (lf 15637749897) (lf 62128917192783) (lf 8121147447) (lf 10200776728)) (node (lf 1466419) (lf 66526963769369) (lf 138555110064352) (lf 11677417518))) (node (node (node (lf 82209907429036952849072140) (lf 15033213024) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 68723570860077) (lf 108807456308923179341512744) (lf 3408207)) (node (lf 1400995) (lf 5973286983) (lf 62129722499121) (lf 3539315)) (node (lf 4094009387) (lf 123709085573265) (lf 66528305946681) (lf 138548666662936)) (node (lf 4094074931) (lf 2072801) (lf 3490065) (lf 13087719478)))) (node (node (node (node (lf 2617368583) (lf 15704342586) (lf 2617368583) (lf 2617368583)) (lf 93696104730988573316399126) (lf 15101206689) (lf 3359023)) (node (node (lf 12282175639) (lf 128658296356966) (lf 12282175639) (lf 12282175639)) (lf 1441184869865881632) (lf 109412288176133265261412394) (lf 3473761)) (node (lf 88858040197222780681601030) (lf 5436448781) (lf 65428660183091) (lf 3473789)) (node (lf 91277957943850287122169870) (lf 52232775721043) (lf 68727732084797) (lf 11678277678))) (node (node (node (lf 84122371432583) (lf 15705071722) (lf 84122371432583) (lf 84122371432583)) (lf 66524279136281) (lf 1941733) (lf 3522871)) (node (lf 7969822190145161576584) (lf 1745097) (lf 110016824868412175078228012) (lf 3178857)) (node (lf 3825541159) (lf 100949364644900102929432590) (lf 68727597867061) (lf 9664225296)) (node (lf 7583703087) (lf 53332287348821) (lf 974943) (lf 15436374118))) (node (node (node (lf 113809185431687) (lf 133054732320846) (lf 113809185431687) (lf 113809185431687)) (lf 67624059232299) (lf 127558852821190) (lf 3547567)) (node (lf 6509830169) (lf 113812943986823) (lf 7449927759) (lf 3285391)) (node (lf 58827026571307) (lf 53331750395921) (lf 7986798679) (lf 10201022488)) (node (lf 63225475784723) (lf 136903762043093) (lf 3285391) (lf 117659421818926))) (node (node (node (lf 7674566190327676371080) (lf 131956428636256) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 8389107757) (lf 132506789404873) (lf 3539279)) (node (lf 10773348927599370633250) (lf 7047159881) (lf 13577312605488510795824) (lf 3211639)) (node (lf 3288702989) (lf 63227757764691) (lf 13872496543863466033208) (lf 12214255644)) (node (lf 7852204085) (lf 16980385997) (lf 3522845) (lf 12214640694)))) (node (node (node (node (lf 4765048839) (lf 16912449594) (lf 4765048839) (lf 4765048839)) (lf 828762948696850582) (lf 106994141352965631956762658) (lf 3506479)) (node (node (lf 118209782161559) (lf 138553901154406) (lf 118209782161559) (lf 118209782161559)) (lf 680003) (lf 15839617194) (lf 3162467)) (node (lf 127005338443943) (lf 1941709) (lf 111830139851395719213236274) (lf 3383707)) (node (lf 97318524477583) (lf 65426915254343) (lf 14020088513050675347516) (lf 1335354))) (node (node (node (lf 900812294115631238) (lf 16241942642) (lf 900812294115631238) (lf 900812294115631238)) (lf 8120639529) (lf 65427989127267) (lf 3391803)) (node (lf 1319055) (lf 1876181) (lf 132507057873069) (lf 3342697)) (node (lf 7046897705) (lf 13960339598) (lf 139104933028083) (lf 123154966773776)) (node (lf 3288670225) (lf 53332287348761) (lf 778303) (lf 16107462768))) (node (node (node (lf 11745222791) (lf 14362124374) (lf 11745222791) (lf 11745222791)) (lf 11585104751533025091634) (lf 1908841) (lf 3260741)) (node (lf 15100813465) (lf 118211393151111) (lf 1974385) (lf 3457393)) (node (lf 90068884478223274941366282) (lf 62128917192721) (lf 2039929) (lf 117657945423896)) (node (lf 92484965266054652776169490) (lf 123709622509721) (lf 3449251) (lf 126455514972206))) (node (node (node (lf 5570207763) (lf 15435874405) (lf 5570207763) (lf 5570207763)) (lf 516143) (lf 9150634525732254580904) (lf 3342675)) (node (lf 1417385) (lf 15638012103) (lf 16175177937) (lf 3408249)) (node (lf 11611234445) (lf 12470386349580669698066) (lf 16712114361) (lf 13825064988)) (node (lf 12148170901) (lf 6376054863) (lf 3195173) (lf 131953610063926))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 1597498) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 65424767508531) (lf 1585320401457250336) (lf 3162407)) (node (node (lf 1237015) (lf 16108003440) (lf 1237015) (lf 1237015)) (lf 4094107681) (lf 59930565173291) (lf 3490135)) (node (lf 1876149) (lf 58829174317131) (lf 16174948529) (lf 3539321)) (node (lf 26941189349415) (lf 5704933397) (lf 8389615731) (lf 15435874332))) (node (node (node (lf 11208351879) (lf 15033172035) (lf 11208351879) (lf 11208351879)) (lf 1515577) (lf 8929278099347788546210) (lf 3309875)) (node (node (lf 1253401) (lf 133057014022256) (lf 1253401) (lf 1253401)) (lf 696393) (lf 62129722712141) (lf 3342691)) (node (lf 127005338427527) (lf 52232238784583) (lf 16376553650) (lf 3539327)) (node (lf 96218677297294) (lf 103367511432038939215052822) (lf 2072813) (lf 14362001443))) (node (node (node (lf 1171471) (lf 117661569302606) (lf 1171471) (lf 1171471)) (lf 101717107875993) (lf 65427854647335) (lf 3350935)) (node (lf 2214830105) (lf 56630687948871) (lf 7584211051) (lf 3539307)) (node (lf 12416589993) (lf 62127843434573) (lf 8121147507) (lf 133050571571216)) (node (lf 132503030849705) (lf 66526426865689) (lf 2040049) (lf 16912449571))) (node (node (node (lf 1187857) (lf 133055269191766) (lf 1187857) (lf 1187857)) (lf 4094124061) (lf 66527500754985) (lf 3244363)) (node (lf 417827) (lf 8486466154191170060422) (lf 62129856913457) (lf 3391859)) (node (lf 128654538793122) (lf 132505178595529) (lf 66528440164409) (lf 131951596797976)) (node (lf 133052988022946) (lf 9150593986187708924056) (lf 3293449) (lf 138550143057966)))) (node (node (node (node (lf 1105927) (lf 827450) (lf 1105927) (lf 1105927)) (lf 93696104730989123407855654) (lf 1843409) (lf 3162411)) (node (node (lf 47832446984199) (lf 16644874360) (lf 47832446984199) (lf 47832446984199)) (lf 1441185969646010400) (lf 58830516477995) (lf 3375457)) (node (lf 56628003282983) (lf 5436448843) (lf 67627817787491) (lf 3391869)) (node (lf 25841409253391) (lf 16443449557) (lf 8255332411) (lf 16643981340))) (node (node (node (lf 13356032135) (lf 15435874371) (lf 13356032135) (lf 13356032135)) (lf 3825655833) (lf 958565) (lf 3424567)) (node (node (lf 119309428072601) (lf 138554706460786) (lf 119309428072601) (lf 119309428072601)) (lf 1679555) (lf 68727060930605) (lf 3457383)) (node (lf 8486322021408760414342) (lf 100949364644900102929465414) (lf 66528306159701) (lf 95667175669776)) (node (lf 3288719401) (lf 118761685827734) (lf 1007711) (lf 1876003))) (node (node (node (lf 9961593089371192508422) (lf 126457662455886) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 1116994424494424216) (lf 108203214782563297027211302) (lf 3473729)) (node (lf 6509830173) (lf 98531217785703672605851654) (lf 7449960551) (lf 3342701)) (node (lf 8560118009301034123400) (lf 53331750412305) (lf 7986896999) (lf 10939990040)) (node (lf 32439284441139) (lf 66526426767385) (lf 3162371) (lf 11677491246))) (node (node (node (lf 82209907429036952849072136) (lf 15369764960) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 68723570860061) (lf 108807751456828358694338600) (lf 3440975)) (node (lf 1466531) (lf 7047028807) (lf 62129454063665) (lf 3277173)) (node (lf 3020251149) (lf 132505178595473) (lf 66527500640313) (lf 286748)) (node (lf 7852171315) (lf 2072789) (lf 3326231) (lf 113261912113206)))) (node (node (node (node (lf 4764852231) (lf 16107044922) (lf 4764852231) (lf 4764852231)) (lf 101717107957927) (lf 1859683) (lf 3408175)) (node (node (lf 14429659287) (lf 131956831289446) (lf 14429659287) (lf 14429659287)) (lf 1597507) (lf 109412288176132714901618730) (lf 3490145)) (node (lf 88859811084653856798556166) (lf 1712333) (lf 63228563054643) (lf 3506557)) (node (lf 91277957943850287122137102) (lf 48934106587159) (lf 68727732019261) (lf 12214255651))) (node (node (node (lf 92919001325703) (lf 16107044931) (lf 92919001325703) (lf 92919001325703)) (lf 3825639449) (lf 2007269) (lf 3211577)) (node (lf 1279055281669775380) (lf 1876169) (lf 110016824881924623227781164) (lf 3211625)) (node (lf 7046766631) (lf 100949364644899552838074382) (lf 112434528969722038816768052) (lf 13087408144)) (node (lf 62125695688721) (lf 66526426882133) (lf 974911) (lf 15704342563))) (node (node (node (lf 11745239183) (lf 136353267253326) (lf 11745239183) (lf 11745239183)) (lf 67623924949035) (lf 127558852821158) (lf 3178821)) (node (lf 6509830161) (lf 127008023060679) (lf 7449927727) (lf 3375473)) (node (lf 32438747488267) (lf 62127843418129) (lf 7986798647) (lf 10201096216)) (node (lf 32439284424723) (lf 119311441764505) (lf 3293443) (lf 123156980039726))) (node (node (node (lf 7674638247921714299016) (lf 133055940280416) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 8389107741) (lf 132506789404841) (lf 3162451)) (node (lf 1384611) (lf 5973286921) (lf 13577312605488242360368) (lf 3252619)) (node (lf 7315267629) (lf 47834460741651) (lf 13872496543862660726840) (lf 475164)) (node (lf 7852236853) (lf 138553499222220) (lf 3178785) (lf 15369420854)))) (node (node (node (node (lf 10134560903) (lf 13825065027) (lf 10134560903) (lf 10134560903)) (lf 101167352135846) (lf 106994141370980030466244642) (lf 3522863)) (node (node (lf 12282159239) (lf 131957099724906) (lf 12282159239) (lf 12282159239)) (lf 811075) (lf 129758144512170) (lf 3195235)) (node (lf 100616656707719) (lf 1679501) (lf 111830139851395168316571698) (lf 3408255)) (node (lf 96218744414351) (lf 48934106488855) (lf 1711436586065756220) (lf 1335363))) (node (node (node (lf 2885804043) (lf 16643981379) (lf 2885804043) (lf 2885804043)) (lf 8120639513) (lf 57731273482279) (lf 3440955)) (node (lf 10805764239) (lf 1026937276964864194) (lf 139104127639757) (lf 3359083)) (node (lf 11879653543) (lf 114363102445710) (lf 136905641320661) (lf 15369109520)) (node (lf 7583703081) (lf 66526426882121) (lf 14093861976347205419070) (lf 16241279011))) (node (node (node (lf 13892706439) (lf 15369683030) (lf 13892706439) (lf 13892706439)) (lf 11585104751533025091626) (lf 66528037642343) (lf 3293509)) (node (lf 15100813457) (lf 127007486173319) (lf 62129856946281) (lf 3482023)) (node (lf 90068884532266470469812234) (lf 123709085573325) (lf 66528440393817) (lf 123155503644696)) (node (lf 92487031301390908245950482) (lf 136903762043081) (lf 3482023) (lf 128654538260526))) (node (node (node (lf 3422740499) (lf 15436914790) (lf 3422740499) (lf 3422740499)) (lf 4228341815) (lf 9150666052578913616040) (lf 3359063)) (node (lf 1482921) (lf 14564335817) (lf 16175177905) (lf 3424633)) (node (lf 15906218155) (lf 12470512450370236071954) (lf 16712016089) (lf 14362001436)) (node (lf 16443154611) (lf 1843297) (lf 3227941) (lf 133053121708086))))) (node (node (node (node (node (lf 1335431) (lf 13825065018) (lf 1335431) (lf 1335431)) (lf 31339772698647) (lf 12986944728738332016672) (lf 3211559)) (node (node (lf 47830433718291) (lf 16241279077) (lf 47830433718291) (lf 47830433718291)) (lf 4094042145) (lf 59930564976683) (lf 3539287)) (node (lf 1026919682631073954) (lf 12175202411205714526218) (lf 1085497268139327664) (lf 3187075)) (node (lf 26941189349391) (lf 7852466261) (lf 8389615723) (lf 15704342556))) (node (node (node (lf 13355835527) (lf 15033983072) (lf 13355835527) (lf 13355835527)) (lf 3825655861) (lf 827491) (lf 3522869)) (node (node (lf 31338296188951) (lf 136355548954736) (lf 31338296188951) (lf 31338296188951)) (lf 696397) (lf 62129722712109) (lf 3359079)) (node (lf 127005875298439) (lf 61028331806791) (lf 16309305522) (lf 83572547584016)) (node (lf 1450033) (lf 103367511432038389123694614) (lf 16980549869) (lf 14362632278))) (node (node (node (lf 43433863553039) (lf 123159127523406) (lf 43433863553039) (lf 43433863553039)) (lf 136901614297257) (lf 108203214782563847118798918) (lf 3375425)) (node (lf 53328528777241) (lf 47834057990151) (lf 7584211047) (lf 3178861)) (node (lf 15637815465) (lf 53331750412361) (lf 8121147495) (lf 136349106503696)) (node (lf 132503030849681) (lf 66526963769417) (lf 2040033) (lf 16912769148))) (node (node (node (lf 44532435656719) (lf 136353804124246) (lf 44532435656719) (lf 44532435656719)) (lf 8389107771) (lf 66528037642313) (lf 3342667)) (node (lf 811043) (lf 1646665) (lf 62129856716849) (lf 3424627)) (node (lf 1417261) (lf 114912858284177) (lf 66528306077785) (lf 133051108442136)) (node (lf 1482805) (lf 1843413) (lf 3162383) (lf 12214288438)))) (node (node (node (node (lf 2617319431) (lf 1876026) (lf 2617319431) (lf 2617319431)) (lf 93696104730989123407855638) (lf 1843361) (lf 3244331)) (node (node (lf 10256777027746147745798) (lf 16912449637) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 1441185969645944864) (lf 109412288176133265261609034) (lf 3408225)) (node (lf 30239724199943) (lf 7315497035) (lf 67627817787475) (lf 3416479)) (node (lf 61026049810471) (lf 2007253) (lf 8255266875) (lf 16912449564))) (node (node (node (lf 7305658333200028598407) (lf 15436636262) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 8120639543) (lf 1876195) (lf 3473719)) (node (node (lf 7969714099905612644488) (lf 138555109113976) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1745091) (lf 68726792233005) (lf 3506535)) (node (lf 1384489) (lf 100949364581849158054887438) (lf 66528306159669) (lf 100065222246416)) (node (lf 62125695688745) (lf 14430027926) (lf 1007679) (lf 1876131))) (node (node (node (lf 9731956871) (lf 128656685744206) (lf 9731956871) (lf 9731956871)) (lf 33539064487979) (lf 128108608643271) (lf 3506497)) (node (lf 2214797329) (lf 118211393167559) (lf 7449960527) (lf 3211631)) (node (lf 1400875) (lf 62127843434513) (lf 7986896983) (lf 95667712540696)) (node (lf 63225610018867) (lf 103972048106303450790821912) (lf 3187075) (lf 13087653934))) (node (node (node (lf 114910844690577) (lf 126458870415456) (lf 114910844690577) (lf 114910844690577)) (lf 8389107765) (lf 108807751488355205353373736) (lf 3457359)) (node (lf 1859747) (lf 5973352521) (lf 13577312605488510992464) (lf 3309941)) (node (lf 7315234859) (lf 132506252353681) (lf 13872496543863466164312) (lf 1335324)) (node (lf 4094107701) (lf 2072781) (lf 3522841) (lf 117659958689846)))) (node (node (node (node (lf 2617434119) (lf 16241279034) (lf 2617434119) (lf 2617434119)) (lf 101717107957911) (lf 63229100089443) (lf 3440943)) (node (node (lf 100615582834823) (lf 133056342933606) (lf 100615582834823) (lf 100615582834823)) (lf 581699) (lf 15839617250) (lf 3514795)) (node (lf 88859811120682653817520134) (lf 15906513101) (lf 111830139851395719213367378) (lf 3539325)) (node (lf 91277957943849737030778894) (lf 52232775721031) (lf 68727329366077) (lf 12215148598))) (node (node (node (lf 110511187370119) (lf 16107724912) (lf 110511187370119) (lf 110511187370119)) (lf 8120639541) (lf 1892455) (lf 3326265)) (node (lf 1279055281669775372) (lf 1745101) (lf 139104396091627) (lf 3228009)) (node (lf 3825606697) (lf 13960339654) (lf 112434676543674628493180980) (lf 113259361976336)) (node (lf 3288702993) (lf 53332287348809) (lf 909407) (lf 15704809578))) (node (node (node (lf 13892722831) (lf 138552290541646) (lf 13892722831) (lf 13892722831)) (lf 11584834534455804051498) (lf 127558852591782) (lf 3195205)) (node (lf 10625756950164750401552) (lf 118210990497927) (lf 7449731119) (lf 3408241)) (node (lf 58827831894059) (lf 62128917192777) (lf 7986667575) (lf 13087473688)) (node (lf 63225878470707) (lf 123709622509769) (lf 3326211) (lf 11677769774))) (node (node (node (lf 7674638256168252850312) (lf 136354475212896) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 516155) (lf 136904835915945) (lf 3277139)) (node (lf 1417379) (lf 14027399367) (lf 13577312604388730732592) (lf 3342711)) (node (lf 7315365933) (lf 63227623530515) (lf 16712114409) (lf 548892)) (node (lf 93091568025198314593337364) (lf 6510338135) (lf 3244321) (lf 126456051843126)))) (node (node (node (node (lf 11208302727) (lf 13826023502) (lf 11208302727) (lf 11208302727)) (lf 101167352135830) (lf 133606435250403) (lf 3162419)) (node (node (lf 14429642887) (lf 133056611369066) (lf 14429642887) (lf 14429642887)) (lf 1630403) (lf 15772434602) (lf 3228003)) (node (lf 127005875314855) (lf 15906480269) (lf 134706483716275) (lf 3441023)) (node (lf 96768768688294) (lf 47834326425623) (lf 1711436586065690684) (lf 1597603))) (node (node (node (lf 5033287691) (lf 16644595832) (lf 5033287691) (lf 5033287691)) (lf 94300641405253634983526424) (lf 61029942616103) (lf 3473723)) (node (lf 1237135) (lf 1630279) (lf 139104127639725) (lf 3391851)) (node (lf 12416524455) (lf 13893157006) (lf 136905641320629) (lf 126453501706256)) (node (lf 7583703057) (lf 66526426882073) (lf 2072825) (lf 16241680498))) (node (node (node (lf 113811198697607) (lf 126458199326806) (lf 113811198697607) (lf 113811198697607)) (lf 11585104751532957909034) (lf 62129454243913) (lf 3342661)) (node (lf 123156108083344) (lf 127008023044231) (lf 62129856946257) (lf 3506545)) (node (lf 129204361732267) (lf 132505178595533) (lf 66528440393785) (lf 15369175064)) (node (lf 92487031319405306755432466) (lf 119311441666201) (lf 3514795) (lf 131953073193006))) (node (node (node (lf 5570224147) (lf 15704342629) (lf 5570224147) (lf 5570224147)) (lf 4228341807) (lf 1925227) (lf 3408215)) (node (lf 1876137) (lf 15638077641) (lf 16175145169) (lf 3449251)) (node (lf 15906250925) (lf 1744981) (lf 16712016057) (lf 15033171996)) (node (lf 16443154581) (lf 53332287299617) (lf 3260709) (lf 136351656640566))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc44458c42b0965 0x6fc0d9872c9167 0x13241fc832c916b 0x132442648b78696) (w 0x39c22448b9898e 0xbf415e48bb81c2 0xcfc17b833a917b 0x23062a38446917f)) (q (w 0x230e44a84cb0fb5 0x230c26384d50fbd 0x231638d86a69187 0x231e35586ff0c2d) (w 0x2326437845d10ed 0x1d92465c71b0c8d 0x233645388730796 0x1942467c3610675))) (q (q (w 0x234614886518bc2 0x192c469c6ff0df9 0x1bf437f86d891ab 0x236620f845291af) (w 0x184a1efc3df0579 0x9e43e448db8e36 0x1bfc34848dd84f6 0x237e20386fd8dfa)) (q (w 0x151c2b748e18ae6 0x1c642de48e388ba 0x1c6c37c48e58bc6 0x23a638d868c91cf) (w 0x1a34475c71b0e31 0x23be20388ed8b7a 0x18e2478c8c50df1 0x23ce34686398e36)))) (q (q (q (w 0x23d644a835b0e7d 0x113447bc5dd0d59 0x23ae47586f891f3 0x1be42b848fb8b7a) (w 0x184e465861291fb 0x125a473c8e70c51 0x50c23e48ff8542 0x240e38d86d49203)) (q (w 0xd9c15e49058e32 0x53c24c490786c2 0x17f437a86c89213 0x1a5c2f544b38966) (w 0x242e08881908bd7 0xa42486c8db0da9 0x1c8c2de490f8366 0x244e15f833e9223))) (q (q (w 0x30248ac2650f11 0x34420349178122 0x1840d1491986b6 0x247604a83aa9237) (w 0x247e13b82790fcd 0x24862a3854910bd 0x248e26284cd1129 0x248444c855310cd)) (q (w 0x1f8c2a487d2924b 0x15242ab87fe924f 0x219c2a587ee9253 0x152c3fb492b9252) (w 0x155444c492d8a8e 0x872496c92d0ffe 0x55c0c9492f8292 0x9ec13b87ca9263))))) (q (q (q (q (w 0x24d62b684f49267 0x1a3436a8291080e 0x49422b49378c8e 0x24ee1b5833c9273) (w 0x187a49ec0dd0181 0x3cc0ee85f90e0e 0x187e117820c83bb 0xa2a49fc38d0a41)) (q (w 0x9a42cd494184ce 0x11a427849438a66 0x240c35341af835e 0x13c24a3c4ef128b) (w 0x7e40f1494991ae 0x253631c86469297 0x14924a7c12308a9 0x12dc24b49518a76))) (q (q (w 0x1c34387868e92a7 0x208c3d3800a92ab 0x1fac3cb800a92af 0x1f1c421800a8f2f) (w 0x178e2f1870a92b3 0x1a524adc277051d 0x257e327895d8d2e 0x1b743374961880a)) (q (w 0x19c634b867092c7 0x176c316461b8c36 0x1c3438786488c5b 0x259e387863a92cb) (w 0x2a4b4c961051d 0x2a3d5c7ab104e 0x197a3cdc8050f36 0x25ae30182a90bb2)))) (q (q (q (w 0xcda1b1c3630579 0xfa41b1496d85b2 0x25be38f85bc86c7 0xfce1f983f10579) (w 0x18621eac3d507bd 0x19340ca83df8bba 0x1eac1fb895692e3 0xfe41fd885892e7)) (q (w 0x211c03087d492eb 0x1f4c1fb87d492ef 0x1ebe3d7800a92f3 0xfec4ab497b857a) (w 0x18a638d862892fb 0x191a4bfc8d50ae5 0x260e10889818c52 0x1a02318c5df0c61))) (q (q (w 0x1c6c33e46818dfe 0x22ba4c3c6f9130b 0x1c824c4c8690a92 0x16f430c898b8dba) (w 0x18724c6c1950c33 0x263e0ca861d8bc2 0x219a4c8c6810cd9 0x88a4c9c7ef045e)) (q (w 0xfbc15e49958246 0x1fbc1dc87fe932f 0x261434649998fe2 0x2676387870c9337) (w 0x267e3f8822f10ed 0x3cc31a87090bf5 0x21642a488768c6b 0x177c34a84049343)))))) (q (q (q (q (q (w 0x268e1f382bc8bbf 0x16724d2c0610341 0x174c31149a78b0a 0x41a2e9c5ff03be) (w 0xaa2311c85d0f4e 0x1f1c08347a78caa 0x152440c47c79122 0x176430149a99012)) (q (w 0x7c432f85d981e6 0x10d429141f18552 0x257c1474603885e 0x202c1fb88089357) (w 0x3a40768222935b 0x26c614f83ae935f 0x18aa259c4b301e5 0x84c12d89b392ce))) (q (q (w 0x26de20f8498936b 0x10124dcc971051d 0x1c6c33449bb87ee 0x112a4dfc68d137b) (w 0x1a0a2edc5db0d56 0xa7c17249c191ee 0x271609184569387 0x271e13382650f1d)) (q (w 0x16f414788cb0e31 0x204413287849197 0x1e2c13288169393 0x1dc413a87e49397) (w 0xa7c1508458939b 0x274622e844a939f 0x18d64458635047d 0x274e3c987cf0015)))) (q (q (q (w 0x26be4d889af0015 0x275642284d310bd 0x1e8e40f87a30015 0x20a4ebc41710e1) (w 0x10d429041fb83f6 0x130428349d9885e 0x3a409544c186be 0x1334263889c8257)) (q (w 0x154c2a6886493b7 0x277e2ee86da93bb 0x278644e84d10fbd 0x278426584c50fb9) (w 0x1f4c1dc87e293c3 0x2796268887093c7 0x1c6c35e49e78faa 0x27ae16e833c93d3))) (q (q (w 0xa424f6c02b067d 0x25c414849ef8362 0x16ec2db81b113e3 0x27d648684f093e7) (w 0x1af2373c6ff0dcd 0x1af624884f11206 0xa324fbc71b0dc5 0x4444f949f992ca)) (q (w 0x27ee4f4870a93e7 0xcfa2f1c5e30dc5 0x1be42ba46e385b6 0x27fe04f800a93fb) (w 0x96a500c99d0df5 0x28161468a03929a 0x142fc87070b99 0x54c0ac8a0781e6))))) (q (q (q (q (w 0x201c02b873082a7 0x28261e5857282b3 0x832505c70f0dc9 0x55c0cb4a0d91ce) (w 0x1b9438786a8941f 0x284611788a08dcb 0xa3a509c341066d 0x1250ac1930c26)) (q (w 0x270a2e6c5cf0b9a 0x267436b45cf85ee 0x146e295851a9387 0x15d250bc3df0321) (w 0xcea50cc21111ce 0x58a2e7c33f0b9e 0x1c3c30a4a1b82f2 0x8bc3b4463b8c76))) (q (q (w 0x25341464a1d845a 0x28864a6825c943f 0x55c3f14a23851a 0x8bc3e44a259032) (w 0x21d41fc8852944f 0x1fc41fc87ec9453 0x21dc1fc88549457 0x215c1fc8878945b)) (q (w 0x28c61b282bc945f 0x16ec2d681d704bd 0x17862f086429467 0x2822321c4a10b3d) (w 0x1843714a098466 0x28d6088844c8dc7 0x108e077842f0845 0x30251bc6390e15)))) (q (q (q (w 0x17743174a3980ba 0x53c25084988c5f 0xfdc4224a3b8b36 0x8bc1484a3d908e) (w 0x290622e8574947f 0x1932334c9030cd1 0x99450245dd8bba 0x1b6a481c5bb0b5a)) (q (w 0x26cc10645dd8bba 0x28160eb89028db7 0x1472521c22f107d 0xfb44cb4a4583ae) (w 0x209c1fc881e932f 0x25d64ba8a3c948f 0x83a4fac9f50325 0x265a51ec28d1302))) (q (q (w 0x1b743604a49859e 0x682525c63f0d83 0x18bc3564a4d827a 0x16dc226820d0c5f) (w 0x75c12d4a4f8b76 0x1afe38786be94a3 0x294e3d583f90f45 0x292e12e8a4b0921)) (q (w 0x6c43ad80d90e71 0x178412c4a55847a 0x2436486819294af 0x296643783f91099) (w 0x19d252dc22f1459 0x297632a86758e0e 0x215a331c7070cc5 0x20fc0054a5f8a56))))))) (q (q (q (q (q (q (w 0x298e1f3836294c3 0x299602e806113a5 0x15d248bc05d122d 0x6c43a14a6788b6) (w 0x60c0d98a698fbe 0x29a645a8a6894d7 0x167a536c5b31481 0xf4415e4a6f8946)) (q (w 0x29c61d783ab059e 0xeba539c2cf0759 0x13ca53ac029005a 0x1bfc3554a778946) (w 0x29ee16c833e94f3 0xaf253ec3e90579 0x18419d4a7f8716 0x40608081c89503))) (q (q (w 0x2a0e1e883d70579 0x29f2542c2db075d 0xbe41d54a8787ce 0x16dc2d68a4a9513) (w 0xb3c1d44a4b8b76 0x112c31782109517 0x2a360a7849e8c5f 0x2fc19f4a8f8322)) (q (w 0x15c19c4a91853e 0xcfa54ac36b1527 0x4fc0954a9780c2 0x2a54cc223043e) (w 0x281a3a6c7570e9a 0x2a54dc1cd03aa 0x105429140f581ea 0x2a7e01383ae953b)))) (q (q (q (w 0x2a8642e83fb1095 0x3ca551c97d0f45 0xfec40f496b92d6 0xfec4304aa59046) (w 0xfec39b4aa7909e 0xfec3e94aa98e72 0xfec4284aab8fa2 0x10bc2104aad90c6)) (q (w 0x213c1fc88708843 0x1f441fc87d4955f 0x2ace17c82e09563 0x101a4d5c9ab0805) (w 0x1a5c36f4ab586b6 0x2ae61c78520956f 0x28f2501ca0312b5 0xeba55dc5a90b5e))) (q (q (w 0x26041484a899512 0x174e2e980f2957b 0x2afe18a831d00e9 0x108a504c54b1411) (w 0x23ac2b94ac188a2 0x151429588eb8b7a 0x23b647684029587 0xbde17f82f708ad)) (q (w 0xa32562c2750519 0x128c247497f92fe 0x101a563c587098a 0x2002564c3a51336) (w 0x44a565c5bf04ce 0x2b36226844708c2 0x2b3e20182850ae5 0x11741e588df0ae9))))) (q (q (q (q (w 0x21e42df887691bf 0x2b4e16c83ae95a3 0x125a526ca4d0349 0x36406044bd897a) (w 0x1a5256bc05715ab 0x6f42784ab7956e 0x2b6e02b833a95b3 0x117e22f835709dd)) (q (w 0x1f4456ecadb0e59 0x2b7e1a0834b06b6 0x167a56cc46915b1 0x1f942d68ae1939a) (w 0x2b962d7859e95c7 0x1a345718adf0809 0x72c2924adf8e16 0x101c4df832c95c7))) (q (q (w 0x18c6318868495cf 0x83c571c52915c5 0x11d422a4ae98ae6 0xd1c2034aeb823e) (w 0x2bbe38e85bc95db 0x2bc608e82450441 0x1c36386870f0e39 0x1c762cc870f8b7a)) (q (w 0x166a32fc65f0551 0x262c3564af38e16 0x230c22e88c10b7a 0x26c3a7498b8fbe) (w 0x160c2e2847895eb 0x2bde0f1894b01fa 0x117446088f10ae9 0x2be63ed87df1186)))) (q (q (q (w 0x230257dc9650b3d 0x23a42004947928e 0x251422348e98e32 0x134c22e834b09de) (w 0x1a1634b8684928b 0x1c362de870d0b3d 0x97c57ec5e10e49 0x19445624aff8b7a)) (q (w 0x194c3194b018d32 0x16f410787250c67 0x2c1604482331607 0x2c1e1d4802b0755) (w 0xcda584c0d311d9 0xcfa585c33b004e 0x2c3654282db0046 0x14c19f82bf128d))) (q (q (w 0x1174585834106e2 0x1c545728ac4928f 0x100c34a86970c9e 0x160c4e680cd044a) (w 0x1f6426180fb08f2 0x17143f287710942 0x1f44162894495cb 0x154c3ea87df128e)) (q (w 0x15a42d7828c928b 0x1c5446085a10b3e 0x1a5434b864f0d5e 0x3343e88403058a) (w 0x251427d8b0b139a 0xfdc3f287710942 0x13ec58545a18faa 0x168446184d30fa2)))))) (q (q (q (q (q (w 0xfdc3ed8ae50fc6 0x92457b45a18faa 0x130c07d84790b06 0x1d3c3ec87930b8a) (w 0x10542d089e30776 0x2c1c29085250fa6 0xfb41c5838f0faa 0x16864e982b707ce)) (q (w 0x25162778ab70801 0x1f2a4a3c3691615 0x107c55c4ae58b12 0xb8c1d445a18b42) (w 0x15c3964ab9960e 0x2c3e1d883a895ef 0xb9619b8b0b05c9 0x238a588c34b09e5))) (q (q (w 0xc6c15e4b1391f6 0x16863ec87cf0b42 0x1952482c9050b79 0x1956154869b0e0e) (w 0x88258ac45d1181 0x47c22a4b17828a 0x148a58dc4771633 0xaa258ec53f03c2)) (q (w 0xb417046598cb2 0x116258fc45308aa 0x240422c4b2185ba 0x1e4c4ff490188a6) (w 0x2c3400549ff8f9e 0x2c963e787931647 0x28c11082251589 0x15543e489d314ea)))) (q (q (q (w 0x1d3c06387db0b6a 0x2c9e3e78ab907c2 0x2ac4594cae50b79 0x9f43e54b2b87fa) (w 0x2c9c4998b2a965b 0x1a5434b864f0e46 0x2ae41a583b10802 0x1f9459287d11562)) (q (w 0x1f3c1fe89970ee2 0x1c8e46187df0fb2 0x1c8e39185c70fa9 0x1cb4005803300e5) (w 0x30c06580450e9e 0x10044dd83330776 0x1c6c36e868d0cde 0x1f3c3c987190e42))) (q (q (w 0xb141a58b2907ee 0xc543b882e50fa2 0xaf41fb8b2d063a 0x230c3ef87d90f9e) (w 0x1f243ed87d30aa6 0x1ce1b182e48067 0xcc18ec3e90fa9 0x1c8c3ec87cf057a)) (q (w 0x2c9e4cb87e48067 0xce3ec87cf0066 0x107456680130899 0x197434586a30c12) (w 0xccc1db83b30552 0x1a34355866f0802 0x1c8438d86ff0dba 0x1e443e687190e3e))))) (q (q (q (q (w 0xb141fb85530fae 0x50c23c46098696 0x230c4998b288cdf 0x1f4c1fb87db0aa6) (w 0xc5417287d10c12 0xaf4185847f0a12 0x1f4c46187d90f9e 0x8043ed87df0e46)) (q (w 0x14a42ce40338066 0xaf4019831c8c13 0x1f3c59387d90f9e 0x197415440338fb2) (w 0x230434582c3063b 0x148407984150c02 0x14a42988533026e 0x1b7c471857509ea))) (q (q (w 0x1a5434b87030d5e 0x151c4a28401095a 0xec432ec34b08ba 0x2c943e88ab11572) (w 0x1f5c3c887cd0faa 0x1f3c15e830b0fb6 0x1f8c46187df0fb2 0x7f42a146ab8066)) (q (w 0x1aaa2a1c5210a4e 0x1f643e782bd07d2 0x2aac4f1865c8d57 0xfa417287d50fa2) (w 0x1e443e686ab062a 0xaf418587db0fae 0x230c3ef87d90f9e 0x1f3c59380330fc6)))) (q (q (q (w 0x1bf42b740338fb2 0x1b7e06a8af68d57 0x1dc237fc8e90b79 0x24cc4764719819a) (w 0x1f3c55c83b10e32 0x134c3ea87e30a8e 0x2c3457287db0fa2 0xfa44cb87e50b8a)) (q (w 0xcc3ec87cf057a 0x1e4c0058b0d1562 0x1f643e782bd07d2 0x1c8e52e82a88e3f) (w 0x118c03c838506fa 0x230405a83a1074a 0x1c6c35785f30cfa 0x1a6434686970ca6))) (q (q (w 0x100c26982c50d2a 0xb9455589e30fa2 0x9d4066871f0fa6 0xfa43f287710faa) (w 0x1f5c3e68997062a 0x125c20a830b0a12 0xcc2e287e30a8e 0x16843ec87cf057a)) (q (w 0x83c3e440338fb6 0xf4c583800a80f3 0xe1657e85bc8617 0x1f2c231c58915fd) (w 0x17ce0e5849b029e 0x149449983ed0fca 0x1f4c1fb85530a7a 0x17143ea88c30616)))))))) (q (q (q (q (q (q (q (w 0x16843e787930b8e 0x2c4a185c0330fb6 0x262a29ec7df1186 0x14f233ec7db0a8e) (w 0x251229ec7db0a8e 0x134c2f946958956 0x2aac1e88ab88e3f 0xdc21e8c7cf1562)) (q (w 0xdc6172833f00ae 0x2143968ad70e9d 0x100c1d2835b014e 0x1b7434686830802) (w 0x230435386ad0e36 0x1174461854715f2 0x1002053c7db0fbe 0x53c1a0825911e6))) (q (q (w 0x100a353c49b05ca 0xe1412d46ad9602 0x1f7c4618b14870b 0xd2c34a46dd8fb6) (w 0x2bd232ec45d0cba 0xdc234aca27047a 0x19743e880a7057e 0x1f3c3eb87910f9a)) (q (w 0x148420a87db056e 0x1f4c1f387d513c6 0x1f7c18580330fc6 0xfb43f240a79186) (w 0x1c7a053c033014e 0x1a9c3e543718a8e 0x1f442f989cd0b56 0x17043f2893306e2)))) (q (q (q (w 0xf9c3ea89e3014e 0x16843e785250396 0xc2c3f185470066 0x29e019838f0fb6) (w 0xcc053838b1571 0x1f3c3c98b230f9e 0xf9c3ea40a7814e 0xf4459287d307ee)) (q (w 0x15ba019c033014e 0x249c58f89e308b6 0xea2053c7e30f9e 0x28dc2ce430b85b2) (w 0xf4620f849686e3 0xa42019c5a10066 0xa8421145f3845a 0x197614f8ac08847))) (q (q (w 0x792210c0ef0841 0x3a409441e581da 0x109607784248253 0x582170c29f05c1) (w 0x3ac0b1416181d6 0x4b6074812c82c7 0x78a171c29f05c5 0x3ac0b241e381da)) (q (w 0x11e6218847882cb 0x130a23ec43108f9 0x10c423d44c38866 0x1a9e076894a88f7) (w 0x2aca38dc0eb1435 0x38c0ad471f853e 0x11ae214846a82b7 0x250a29bc42d0a6d))))) (q (q (q (q (w 0xa6418447938b12 0xc1e14c83068613 0x11b20aec0e302b9 0x10a4237446d8852) (w 0x14e6216853888df 0x77a29ac42d0a69 0x3940ed41df81ca 0x44e070811283b7)) (q (w 0x12c225ac42b0969 0xa6c1be44b18856 0xdee14d837a86fb 0x45208bc0e1022d) (w 0xa5c166411581c2 0xb2e14b82ca859b 0x106220dc0e70835 0x39c20e441981ce))) (q (q (w 0x230604b8af0883b 0x187a474c2771281 0x1f0c530461f84f2 0x77607281dc8f87) (w 0x293a31ac7c10c69 0x9f44da49418aaa 0x252e4d88a709287 0x2b220a9c0e302a5)) (q (w 0xfe4573498b87ee 0x286e2ab8b04936b 0x122eac5d50009 0x174400245d78bae) (w 0x17462fc80f2800b 0x3ca2fcc5fb01e5 0x17fc07945fb8bfa 0x3ce30080f28bfb)))) (q (q (q (w 0xaa20fbc62703ed 0x196c15445ff8cae 0x180636884d88553 0x156226cc6cf09b1) (w 0x1bdc2ac46278de6 0x195e39285bc8ab3 0x17c22dec7210b79 0x194c2f745f18d2e)) (q (w 0x7de32981f68bdf 0x179a329c7070d35 0x1c1c30245e78e0e 0x1836383860c8c0b) (w 0x188232dc7090d39 0x1c2400246218e12 0x17e638485f8800b 0x1a7a2ffc7090bfd))) (q (q (w 0x1bd435b46978dea 0x17ee37a85fa8d37 0x1a8232cc6f50cb1 0x1b4c2fe469d8da6) (w 0xaa636982a88bfb 0x19e22f2c68b0bc9 0x1a2c2ea46798d16 0xc76345831c8bab)) (q (w 0x182a2f6c6450bd9 0x191431b460b8c8a 0x175e32285d68c6f 0x2a074c0e90015) (w 0x3bc00540f981f2 0x3ae075800a81df 0x2a076c0ed0015 0x1e7400540f781ee)))))) (q (q (q (q (q (w 0x1a2e3d9800a8c8b 0x2a34fc7bf0015 0x1dbc00546a18f76 0x1b3e3db800a8d6f) (w 0x41a005c72b0015 0x1e7c0834007800e 0x106e14e841a820f 0x107220cc29d0831)) (q (w 0x109c20d441d853a 0x106621384188837 0x1eba20ec4270839 0xa8421046d19056) (w 0x109621784248da7 0x1912077c2a101dd 0x20ac0834645852a 0x1a2e417868a820f))) (q (q (w 0x1a8234fc83b0d3d 0x1de435b46a1906e 0x1b3e41986ce8d6f 0x6ba005c7350015) (w 0x152c30f41af8996 0x1bce2a388de8c3f 0x1bd61de83b50639 0x15c210bc2170d4d)) (q (w 0x1be4278859b0506 0x2bbc47289df133a 0x1f644d146a78b7a 0x9411146f78f9e) (w 0x1c2600380ec8e0f 0x238a390c2650519 0x239432347259402 0x1dbe48284f28e57)))) (q (q (q (w 0x8823cec5dd09e5 0xfa437b479f8212 0x2b1c36085bc8f5f 0x1ece3ee87df13c2) (w 0x17623dbc9fb158d 0x273414747bb84e6 0x237e01580c08f7f 0x256a4d1c09d01dd)) (q (w 0x1a924fdc2670bba 0x1e741474a4f8bae 0x270e4e1859a8f3b 0x15d252ec72b0521) (w 0x115a530c29111aa 0xafc538c45b0212 0x2a760e58a9c9567 0x1f7c4f084a30e19))) (q (q (w 0x128c3b74ac18fba 0x2b2605189d28edf 0x2b362488041060d 0x1482573cac50ee1) (w 0xb7c1d74af18a52 0x2bde328828c95eb 0x125a57cc4dd0ae1 0x5f42614afd8942)) (q (w 0x2c4e24b849f160b 0x1ae258fc02501d1 0xc7436546b9863a 0x1ad423546cb8962) (w 0x13c0604b238bf2 0x2c9e04e80c0964b 0x25aa594c0850181 0x13ba595c4ad0956))))) (q (q (q (q (w 0x177427a4b2d920a 0x3344d54b2f8522 0x13241a586fe9663 0x2cce09d846a8dff) (w 0x19ca59ac8eb0ade 0x17643664b378ca2 0x2cee0a789b69673 0x1c7259ec0d30519)) (q (w 0x128c2cc4b3f8a56 0x2d0e15f83a89683 0x16644d381770961 0xb5423984528963) (w 0x14ac56789a6968b 0x2b3e2a285c10fca 0x1b3423582a30961 0x4ec0f785d90d76))) (q (q (w 0x269c2b7857302ee 0x1a444ce88d30b32 0x2d12151c4010d1e 0x107c2a14b45883e) (w 0x2d262988598968f 0x15bc2ba81f30a6d 0x2d3604d83ac9697 0x175a5a7c5410a45)) (q (w 0xccc196803f0022 0xe9403f837c96a3 0x2d4433d4b538742 0xe841d2807f06fa) (w 0x168423988d896ab 0x25bc4698b3488e7 0x12de25b83d0966b 0xd1c391c72316a5)))) (q (q (q (w 0xb9c1544b57864e 0x1f5c5a986770066 0x15ca154c7e10f9a 0x1ad433bc56f1666) (w 0x2041bd4b338bfe 0xca040c5190a2e 0x12e424b437b968a 0xcb401f8308968b)) (q (w 0x28c57a4b598666 0x1bec4ce84b096b7 0x14ac32c8b330d92 0x19dc34d86c896bb) (w 0x267437c86778962 0xdcc1d0867f130a 0xc9c1a3834316ba 0xa8c29584cf09a6))) (q (q (w 0xa8e26784d30a56 0xa8c193c5c10fc9 0x1f8c3c887cd0fae 0x249c37f87df0fa6) (w 0x26744ae8ace8547 0x25bc577891111a6 0x1bfc3ef87e30546 0x261c5ab42a3924e)) (q (w 0xd0c1a384d31666 0x19fe2ec86ba86e7 0x2bc41b9837f168d 0x1f8c3e687d70fb2) (w 0x1f7425b841f0fa6 0x249c37f87df099e 0x134c3ed82a30fc2 0x4ec1738b2286e7))))))) (q (q (q (q (q (q (w 0x15cc053817703de 0x1f5c2cc859d0ade 0x1f6c49387e30f22 0xdfe23983d0814f) (w 0x26744698af1014d 0x1f94200868f0d22 0x107c19084b706e6 0x134c3ed84cf0fba)) (q (w 0x1bfc3ef82a30fc2 0x14c41544373924e 0x107c1bf80a7057e 0x1f8449387d30fc6) (w 0x1762053c7df0fb6 0x4ec35d84a903de 0x2cd42cc859d0ade 0x26744b788d311d6))) (q (q (w 0x4e414542a995de 0x12a4079823b0aea 0x2d4c191848f0b2e 0x1e9c35186750836) (w 0xaa42998531063a 0x1f343eb80a70fba 0x1f4c3f183210f22 0x195c32882a30dfe)) (q (w 0x1afc4b788d30d02 0xd0c1a38aef133a 0xdcc488895d0802 0xa142ce40a7924e) (w 0xaa6577899d11d6 0xb1415485310e45 0x1f8c3e687d7014e 0x1a0447682a30fa6)))) (q (q (q (w 0x10041a1834712de 0x249c1b9891112ba 0x249c37f87df064e 0x26744698676814f) (w 0xa8e295868f0d22 0xd0c15187190805 0xa9c04042a3868e 0x194c36484190962)) (q (w 0x3cc2e885fb0cf2 0x15cc0bb813b03de 0x234c4d385990ade 0x1a3c34889f7133a) (w 0x14ac15184010d1a 0x1f841c887910fae 0x1f6c26787dd06f6 0x1f8c19387df09a6))) (q (q (w 0x1c6447640818fbe 0x20605386ff0102 0xa8e2ce89550805 0x1a3c4ce89cd0b39) (w 0xaa62c887190806 0xa34191c95f0805 0x99c57b8698868f 0x157c3e587190806)) (q (w 0xacc01942a98552 0x2021b9c7d9168e 0xea2154c7e30552 0xcc16a88d90602) (w 0xb5405083ae86f7 0x1f2415487e5132e 0x2042a3854b0fb6 0x1f8c3ec87cf014e))))) (q (q (q (q (w 0x29e1d8891c8103 0x1d3a154c3cb0e9e 0xaa44f1437f923a 0x274a040c7e30102) (w 0x14ac5a04473960e 0x12de04d83aa8963 0x1f2a33ac585064d 0x20433bc7e10b1a)) (q (w 0x5f415884c28d37 0x107c1e8849f0b42 0x116417d84548b43 0x14842d383d08e47) (w 0xdcc59ac41f1667 0x163c3e54b478d36 0x2045a387dd16af 0xe841c188e2968f))) (q (q (w 0x26f44c288d316aa 0xd2c200868d0d22 0x2b943f24b5d858a 0x2cc25b0c08116bf) (w 0x17045b04b3184ca 0x2d1c3ed8b5d0fbe 0x1f4c4f1869b0a12 0x1f8c04085ab0b52)) (q (w 0xeb234dc7cd0f22 0x16241934b4785be 0x22c41538b4a864f 0x7cc2ec86cd0de2) (w 0x238c2ba8175026e 0x1a444ef88d309ea 0x117420089450d26 0x1f7c1a582a91697)))) (q (q (q (w 0x1f7459a87db064e 0x16242c787e10fca 0x16ac3c887d70b1a 0x8cc10742a98b52) (w 0x1f8c15487ca864f 0xa42040c69b0102 0x17243ef42a98c8e 0x269c38588e50992)) (q (w 0x6f411d88e88d37 0x2d762748570966b 0x2d8604085c90fa9 0x14cc2988b351655) (w 0x19444ce859f0b3a 0x1f7c264865715de 0x1f5c3b8826d16c2 0x1f943f187910f9a))) (q (q (w 0x1ebc17387cb124e 0x256a5b0c0810faa 0x16725b1c2670e56 0x6f41454b658ad6) (w 0x14c4595823b16cf 0x2da62cf859d0a66 0x2d863f28ae516c1 0x2dae1a284ab09dd)) (q (w 0x2043ea89cd0d35 0x1f8429585850a8a 0x19f234dc7e30fca 0xafc16a841515ca) (w 0x1f8c3ec83a90a86 0xf5c2e482b30fca 0x1f545b0869b0f5e 0x1634472469b8102)))))) (q (q (q (q (q (w 0x1f541f5869a8f5f 0x25744dd40818102 0x2d862e280808d37 0x13241a5869b1221) (w 0x1a6e2a78b610fbe 0x125c24f831b1609 0x1f8438c869a960b 0x27c5a3469b8faa)) (q (w 0x2dbe04f83ac96db 0x1f6c3e48b5b13a5 0x1a34472854d0aa2 0x1f7c264834b080a) (w 0x1a6c3e987e116c2 0x1a6e3ea87190faa 0x2d865ac86630f4d 0x11b22efc5df1221))) (q (q (w 0x25542cf4b718d72 0x4a25b9c26d080a 0x2dd622a8453005a 0x88c11081f903c9) (w 0x2de604e812716ef 0x1a6a5bdc5c50fbd 0xf4c15e46778cee 0x28c5a3469b87ba)) (q (w 0x2dfe1d9840096fb 0x22f61c583151179 0x2dc25c0c2670519 0x13bc27982f30272) (w 0x2e16133895a9707 0x19de04085c70ced 0x145a5c3c4eb0b3d 0x9725c4c96f0dce)))) (q (q (q (w 0xadc37b4b8b82b6 0x27ec27a46f78566 0x2e36180803293f7 0x2e3e46c82f90065) (w 0x1f4c1eec3dd0065 0x2e345c787db0aa6 0x16725c6c0810cee 0x15543e449f993f2)) (q (w 0xdec1d587db1592 0x1f6c2e285a09593 0x2e3456487d30aa6 0x2042df86770102) (w 0xd2c2518944971b 0x2e4655b8404971f 0x2e4e29a82a508d9 0x108437686b5086e))) (q (q (w 0x5c429085fd0bf2 0x167c09c852903ea 0x277c4ce84f30b32 0x2e3c20086930d1e) (w 0x2e3e284834b0946 0x1f5c3e787e516f6 0x16c4040855b0f22 0xec433b87dd0b52)) (q (w 0x2042df87d5171a 0x2e5e04283ae972b 0x167a5ccc0d3080d 0x1b5c4ce87cb04ce) (w 0x1f7c251834b09de 0x116c3ed808108e2 0x1d3c1dd8b989737 0x19445734b998492))))) (q (q (q (q (w 0x2e643a7869901a6 0x2e6604082250492 0x277c45b83051705 0x1c4c1d9839b137a) (w 0x1f3c2cc8b8f0e16 0x16c43c887cd0fae 0xd2c3e985530b52 0x160c29487dd0946)) (q (w 0x2e6c2ad834b1732 0x1f4c2a985570f92 0x1f94040867708e6 0x2dec2d885a90fba) (w 0x2e345ca85bf0102 0x1a6a239c7d50102 0x1c64202467787de 0x2042e287df0696))) (q (q (w 0x11cc472868d0faa 0x2e0e2d087da88e7 0x20423984c916f5 0x195632a841c88e7) (w 0x2042df8b5f08e5 0x107432985d088e7 0x2042e3847296bf 0x11ce16c84528103)) (q (w 0x1cb402b89ff0181 0x274a4ffc0c301a2 0x1f3c45e8b7b9616 0x2e3604087d10fb2) (w 0x274a5c7c17d02c1 0xc2c3ed4b9580a6 0x1f442a7854d0fa6 0x1144894b998102)))) (q (q (q (w 0x1f4c5a184469737 0x2045bd87d0973b 0x1384141859e973f 0x26743f28ae70f7e) (w 0x1a34347865111ca 0x2e7c1a084050d32 0x1f942c28b990e32 0x1f542e285bf0fbe)) (q (w 0xb323dfcb8d0fc2 0x661d183a10032 0x14ac2b784dd0b31 0xb4419b42cd8a8a) (w 0x267446982cc89bb 0x1a34347869111ca 0xd6c56e42cd8802 0x15141664add8682))) (q (q (w 0x15d42728290859b 0x1f3c45e830a89cb 0x2043e8896d0fb2 0x13bc38c8b9095cf) (w 0x1f6c3ef88c308ba 0x2dec27d83410942 0x1f545738423092e 0x2043e887bf0fc6)) (q (w 0x100c4aa89a695cf 0x1f9429586df139a 0xcdc19d82d1132e 0x1f443f087d90f9e) (w 0x16141664b8d8102 0x22d459887ca859b 0x1f944cb83670ee2 0xd043ec87cf059a))))))))) (q (q (q (q (q (q (q (q (w 0x76a166c0810fa2 0x99c137822f06f2 0x15cc28b85190c42 0x14ac20a84d9134e) (w 0x19d43f2849711ca 0xb343ef85c109f6 0x1a444fb899d11a6 0xd04200868d0d1e)) (q (w 0x1f842a28437171a 0x76e3e9808108fe 0x1a3437c870b159d 0x230c22e8944859b) (w 0x2dec1a084fb0fbe 0x1f6c21184970942 0x1f4457389e303b6 0x1efc3f187d50102))) (q (q (w 0xde629589a683b7 0x265c26cc7e5139a 0x2402310c7d90f9e 0x11cc4b684ff05fe) (w 0x100a33ac7d905b2 0xd9431046fd8dfa 0x1a3c472899d13c2 0x2e7c1a084010d1a)) (q (w 0x2043e8867513c6 0x1efc3f185450faa 0x1f742c587cf084a 0xb2a310c7e103b6) (w 0x11242ff801b0cc2 0x11741ab83510a5a 0x1f5c3ef867d0a7a 0x29e43ed80810f9a)))) (q (q (q (w 0x1242165c54512de 0x3cc25384f102d2 0x15d4224831d0266 0xd5c1a8852d0a5e) (w 0x1f5c3ef853d08ba 0x1b5420b87910f9a 0x25bc53c88e50df2 0x1f6c2668aef0d7e)) (q (w 0x100233ac58b0a8a 0xb34165467d9426 0x1514472868d0802 0x1f7c22e8b9c8597) (w 0x15144b78a790fb6 0x170426c49458762 0x1c2c1c882cb128a 0x19d2165c54511ca))) (q (q (w 0xb2c4f18401059a 0x133420b88e50d1a 0x1f742c586210fb6 0x1f8c2a287d503b6) (w 0x17620edc7e10f7e 0x1002165c1b9037a 0xf7456442cd95ba 0x76c1bd88c311ca)) (q (w 0x154c5c1437b8d1a 0x23942d088c287bb 0x76c1bd87d307ba 0xdee3f28ae50d1a) (w 0xcea26cc2cf0065 0x10041a084030dbe 0x2043e887d506f6 0x1aec3788b9286f7))))) (q (q (q (q (w 0x13cc09c81710bb2 0x25b2310c1f509de 0x267457046758682 0x1f742c384a30d1e) (w 0xf843a747bf8fca 0x14d24a2c9ff0616 0x4aa4e6c31d0dde 0x88405982db0072)) (q (w 0x30c124809b075a 0xe64ff874f07c2 0x23943858af10b31 0x108401c87c90aaa) (w 0x1f443e789450fb6 0x128c2c389e10102 0x2b5a01cc7df0fba 0x2516069874f0126))) (q (q (w 0xe0c1d082bf1525 0x1a142cc81f5139a 0x2b0447289110e16 0x1f5c4a287c90aae) (w 0x278404087d10f9a 0x1f7c3ee84a30b0e 0xd5c39680390fa6 0x10041a0835b06a2)) (q (w 0x1f941bd87bf0806 0x1f7c0ed85090faa 0xe63f185bf0fc6 0x152c472868d0cf9) (w 0x27842c380a10f92 0xb641b98ad30fba 0xe42ad81db0faa 0xdce04087d10fca)))) (q (q (q (w 0x198c20d8acd0f65 0xd5c29887a70ca6 0x1afc200859906a2 0x2394577868d0e16) (w 0x1f744f085870946 0x10dc1b989270b42 0x142404087cd0fae 0xe43f2855b0fbe)) (q (w 0xfd21b9c7d503b6 0xdee01982b10566 0x161c29085290a79 0x1f3c1bd87dd0842) (w 0xdcc0ed80390fca 0x234c5138ae886e7 0x152c34c86910c66 0x214050867d0f92))) (q (q (w 0xe43ea82d915a6 0x14f604087d103b6 0xb4446c82ff066d 0x289c2b9467d8066) (w 0x2d5c47247b38a52 0x1f4433e87dd0d1a 0x19f44f082cd0102 0x2043e8853d124e)) (q (w 0xe42ad87df0faa 0x284c5a5453d83b6 0x108436e847f057e 0x238c2948521082a) (w 0x1a3434888c511a6 0x14243c887d70f9e 0x1f6c2a388c30fbe 0x1f4416680810fa2)))))) (q (q (q (q (q (w 0xb362c887df0102 0xb3233ec0c31651 0x1f5401c83730a7a 0xd444e6403983b6) (w 0xb362cc862103ea 0xf743ee84a30b3e 0x1e443e687d711ca 0x1a343f287df0a12)) (q (w 0x1a3c4ce869313be 0x161c2d087dc86e7 0xecc1b943dd8fca 0xec418587d3076e) (w 0x2043e883dd086e 0x14f62d089e086e7 0x354396437386e6 0x27a456f4621928a))) (q (q (w 0x1b745668ac68dbb 0x1e9c35186630836 0x18842028351063a 0x1f343eb85570f92) (w 0xecc1db84370a12 0x1f441d8830b0fa6 0x18863f284a30102 0x239436a870b0599)) (q (w 0x1f7425186211582 0x1e443e687d70b42 0xf7421b87df0a12 0xc2c3e983b3076e) (w 0x1f441d887e506e6 0x2732166c53d0102 0x167c2cc81f5070e 0xea416d89d286e7)))) (q (q (q (w 0x1f6c1d885530fa6 0x136626c83a887bb 0x17f229ec37b03b5 0x13cc376846102e2) (w 0x7d41a8853509de 0x117c2cc8373070e 0x239456086d50e16 0x14f43ee85870946)) (q (w 0xb343ed88c307ba 0x1e443e687d70fca 0x14243ea80810fa2 0x16fc01c87df03b6) (w 0xb645a642cd8fc6 0x151c2a587db0f92 0x156c18589e287bb 0x14f604087d10762))) (q (q (w 0xec42ad84d913c5 0xe416680810fa2 0x112a2d0c7d503b6 0xc7407981311686) (w 0x16641a881710a66 0x1c2c53c84ef09e2 0x23944b78ac10daa 0x16843ee85870946)) (q (w 0x1e443e687d70fca 0x1d3c1ee83c1078e 0xec42ad89e30796 0x117446180810fa2) (w 0x1f5401c853d0fb6 0xea21eec2cd0fbe 0xf743ec87cf1492 0xec4166855b13c6))))) (q (q (q (q (w 0x1f5404087d10072 0xb361af896c8073 0x28c21eec5c50071 0xac4172453d86be) (w 0xf761ee87e28b43 0x150a310c8d10d31 0xadc019896d0842 0x76c3ec87cf0562)) (q (w 0xf742ad80810fa2 0x161c26688ec856f 0x1f6c2a3837b0fba 0xf543a789ff12da) (w 0x1f543ec87cf056e 0xf7404087d103b6 0xc9a15bc3b10fca 0x21405087c90a96))) (q (q (w 0x149421081cb15a6 0x1d3c1c686330a42 0xf5415e80330d32 0xd041af83650802) (w 0x1f543ec87cf056e 0x2043e8803903b6 0xcda15bc3b107ba 0xe2c1f1832785f2)) (q (w 0x156c15b80810fa2 0x120c12c437b87ba 0x198e2c382670b3e 0x149436ec1cb0f96) (w 0x17844ce858711ca 0x1a34347838d0fba 0x10041f180330d32 0x249c1bd834106ca)))) (q (q (q (w 0x76c3ea83b1056e 0x156c04087d10072 0xdfa15bc7e507ba 0x72c03c437b93fe) (w 0x149c042809b0d2a 0x100c1e5874f0756 0x25bc31687cf0842 0x161c26688e50d1a)) (q (w 0x1f6c2a384d90fba 0xdec04087d10616 0x1e63f280810fa2 0xdee04083370fa1) (w 0x1b7429282230f65 0x1b74293437f810a 0xafc1d2837f08a2 0x1f742c388ed06f6))) (q (q (w 0x261434c85e10fca 0x234c347899d0d1a 0x1f4c38c84030d22 0xcc2ad89e3124e) (w 0x2043e887cf05ca 0x198c571859c86ff 0x17842c387cb04ce 0x2394347899d0d32)) (q (w 0x161c1a084010d1a 0x1f9401987dd06fe 0xce2ad89e3124e 0x69c28385890c85) (w 0xbec3e58267170a 0x1f441b287e506f6 0x1a3c328899d0102 0x156c4f184030d32))))))) (q (q (q (q (q (q (w 0x274a17dc0790066 0xbec36f833d05a6 0xadc03c803306ca 0x1f4401c81db0faa) (w 0xcda019c3dd0102 0x1704019407986ca 0x2adc20340338072 0x76e16e833e8073)) (q (w 0x115a15bc1271641 0xce217dc12705ba 0xc04480437b857e 0x1aac203437f88a6) (w 0xf761d8830a871b 0xa421f1c13d0251 0x191c203857509da 0x25bc472895d11a6))) (q (q (w 0x2adc27a44219222 0x13661ad8ab508a3 0xcea169c2d30679 0xdb419d466394ca) (w 0x14ac2a2897e8d2b 0x1bdc1b186628d57 0x1f4401987cf0fb2 0x72c10e40338102)) (q (w 0x1b762f0825c8103 0x101a36fc1e50439 0x24c060445188a2 0xc040a3847c8def) (w 0x14cc2988b2a8e33 0x1fb40ed87f68e5b 0x10123a7c4c9098e 0x25743f68a2b069a)))) (q (q (q (w 0xeb23c8c7f10c9e 0x1fbc1d887b385b6 0xd6c3dfc9bb0812 0x1e443f8864f12ba) (w 0xfdc4d547cb8e5e 0xcf416d87ef1332 0x1fec2e287bf0682 0x1fc439787910f96)) (q (w 0x193c4ae80db01b2 0xfdc2014791851e 0xcf416d87ef1332 0x17143f887bf0682) (w 0x18340ae47bf8b92 0x68c3e4460d8ba2 0x1fda3e5c1a70366 0x13d422d845d08ae))) (q (q (w 0x2664203869313be 0x1fbc3f883f70ffe 0x8f431084068f9f 0xc4c1c481f08fa3) (w 0x2dc05a813702e6 0x2de0668772816b 0x1284251849b0ff1 0x5ce26489df09e6)) (q (w 0x64a0f8c5890fcd 0x16f41ef8173029e 0x23741a781f10992 0x200449487fb14d6) (w 0x1f242e185c70b92 0x101a0b9c3fb0e5e 0x1a6432b83330736 0x1f9a189c3fb0ce6))))) (q (q (q (q (w 0x2dc1898651170a 0xc4e3f884d703e2 0x1f3a1c4c27f0fcd 0x16fc2e087fb016e) (w 0x6c41c483131002 0x135c0b987f1069a 0x9c3f687c90e5e 0x17402d804f004a)) (q (w 0x2de3cb8391008a 0x1ffa0b9c2751355 0x8c54f4313847a 0x2dc3f787970713) (w 0x68c01480ea816f 0x69c0d887c90342 0x107c24f47cf8fd6 0x1f6e39588e88faf))) (q (q (w 0x7c411e84cb07f6 0x1ffc49587fb0fda 0x171c2e4893b1002 0x1f763f780b70b86) (w 0xa423efc95d0805 0xfdc3ff823d0646 0xc8e3f783bb01a6 0xeec1918acb1355)) (q (w 0x1f743f883f701a6 0x1d4404f87ef0056 0x1f9c39787970122 0x117449c87f68fbb) (w 0x25bc469857508b6 0xefc11e84c907f6 0x1ffc49587ed03e2 0x170c2e3893b1002)))) (q (q (q (w 0x1af23f1c7ef016e 0x105420f87f90946 0x1ff449c845908b6 0x23b42a9854f0fee) (w 0xfdc05b81a5029e 0x132419f87ec8d7b 0x16fc40081f10d7a 0x1fc406983bb0646)) (q (w 0x68c0e387fb0fc6 0xa405b87dd0f92 0x1d4404f87ef0056 0x247c39787970122) (w 0x1f2c01487968647 0x1af605b85c90ff6 0x7603b801d0f2d 0x1fb40f884d71221))) (q (q (w 0x17141b688011256 0x1f2c46e87fb0b82 0x2dc0d381a30f92 0x1f76136859e8f97) (w 0x31c203895d0f95 0x1fbc3a883f70776 0x1e5c04f80910052 0x1fc400e83410ee6)) (q (w 0x2e419181a70d7a 0x68200ec72f016e 0x7c43e4825d029e 0x16fc3fd88010366) (w 0xa3411e87ff0b8a 0x1d4406186510bc2 0x99448f81a701b2 0x7406087730fce)))))) (q (q (q (q (q (w 0x167a191c72f016e 0x1fec40084eb03e2 0x1f9c13285c50b7e 0x1af619187170ee6) (w 0x1af43ff83cb0805 0x1fc406c8751080a 0x7406080c3127a 0xc8c34c872f016e)) (q (w 0xfdc54287ee8647 0x1e5c19186bd9456 0x2dc00e893d0fe2 0x17143ff43238e5e) (w 0xd2c59887fb0796 0x10141a08b0b0fda 0x9944ad864f12ba 0x3643a887e7123e))) (q (q (w 0x1fc43cb83230ee6 0x304061872f127a 0x1e5c35e80b7003a 0x1cbc00e893d0fe2) (w 0x2a143cb401d816e 0xff451583f70fde 0x1fec3df87ec8647 0x23cc202835b069a)) (q (w 0x53c40081f104ba 0x1f243fd81a10b82 0x1e440d381b1037e 0x247c3b980df04ca) (w 0x2e419187970fce 0xff400e8065016e 0x1f9c48f8b308647 0x7406087cf0ee6)))) (q (q (q (w 0x1fbc1dd83f7016e 0x1e5c0488751013e 0xc8e05b83230182 0x1af623384691655) (w 0x2c1a3dfc4c514ed 0x2dc04f80c10822 0x29b43fb44118f2e 0xcf411e83bf05ba)) (q (w 0x3043c884130ea2 0x1fec2e387ff016e 0x27b41fd87ed0b92 0x10443f783fb0fda) (w 0x192c4698797016e 0x17243fd81bf170a 0x1f9c132891f003a 0x1fc42e188010ee6))) (q (q (w 0x104449547918646 0x19443c8874f0cae 0x1e5c3f3891f170a 0x20040f885c7016e) (w 0x17243fd81bf0b86 0x2de19187f1003a 0x1dca191cafb1709 0x7600e80b70192)) (q (w 0x1efa05bc58714dd 0x8f41a344118bba 0x9bc146474f8796 0x6b42e84791846e) (w 0x28845c247c98352 0xa323e5c2670b12 0x3ca3e7c261046a 0x1eba3f1c1a9035a))))) (q (q (q (q (w 0x14ac28b47af8a9a 0x23462e487fa8fcb 0xc9a493c23b0bb1 0x66c1f142fd85fa) (w 0x1c3cb419b804a 0xf8e02881a2864f 0x682494c41f127d 0x4b40d2493b8382)) (q (w 0xb40d24945949a 0x120e241859a9377 0x6924f1c38b14f9 0x68a38dc1a30e36) (w 0x25542cd49ed838e 0x46c22a49ff880e 0x289e030833c9427 0x2d8a518c98513f9))) (q (q (w 0x1fd41934a498b12 0x29be02c81a2864f 0x29de0d9845d14c1 0x23c62ba88f10895) (w 0x1bbc0ef85890a6d 0x13ba0efc1ed0c4a 0x19c41a2832d061e 0x189646286d50d5e)) (q (w 0x1d72377c5891015 0x29f6116899f07c2 0xb6e16d80530671 0x145a549c1d70a31) (w 0x4240d245178dca 0x1efc0ab890c8dcb 0x16c0308a52921b 0x69c0a787ca956b)))) (q (q (q (w 0x29d451781a3034a 0x209c43685bb132e 0x27c06080c31016 0x28be55a897514a6) (w 0x994560ca2112b5 0x68c0d281a7029e 0x2b2606185ad0b76 0x16cc2dd822d1479)) (q (w 0x27c16b83ae947b 0xb5e517897514a6 0xa42517c2651479 0xac54b4a3d9306) (w 0x2b3607d81629597 0x2b3e16b8acb0f55 0x149c29081fd03c5 0x2b760168a9683fb))) (q (q (w 0x1dfc3d58adf9592 0xb5c55a8acf0182 0x12a42cd42d79016 0x8b44c1828c8953) (w 0x260e2d985bb04ca 0x25d4060809f14a5 0x2ad402d8a52956b 0xb8e17c82e2959f)) (q (w 0x21d2570c3af0756 0x2b8e0e581d70a4e 0x2b22503c16b140d 0x1dec4038acf14ea) (w 0xfe402d83f7108a 0x10445c24ac985ae 0x2b245294411837e 0x2b3e09182209593)))))))) (q (q (q (q (q (q (q (w 0x2b9607580e90349 0x1df2573c29f152d 0xb5c1fb89ad15be 0x2b9c5728acb0182) (w 0x2b2c5428ac900c2 0x2b24573806115ca 0x2b2616c8a9685af 0x114c22c81430251)) (q (w 0x2b2e0ab81908253 0x256a56fc09f0181 0x1fc2574c2650192 0xdb439d4a7d94fa) (w 0x2ca60d981b110e6 0x76a598c057067d 0x1745934b4380ba 0x27aa5a6c7ab1697))) (q (q (w 0x11419d4b5780ba 0x17525bdc19516c7 0xa2c12e87e302aa 0x7540e686510bc2) (w 0x16ec22689410d62 0x4442d685b30b6e 0x2b8c36d825a9283 0x29640888941082a)) (q (w 0xeac15f82df14fa 0x16b42d985bb075e 0x1f543d4886b104a 0x34515897505ae) (w 0x25d41c48a528db7 0x18ec12c4a7d956a 0x127c5c7849695c7 0x29f402e87aa9707)))) (q (q (q (w 0xcfc01587aa971b 0x29f653e8b8d0182 0xfdc4228a9f14a5 0x2a7e05f8a7d07f2) (w 0x1a2c5c6c2d908b1 0x3bc00580e913e6 0x15c0228a6512e6 0xb3c01d49f380ba)) (q (w 0x1f0c1f083ad0166 0x3544f98225045e 0x3d402b800b14fa 0x1e5c02e89731362) (w 0x26bc05f8a9f00ba 0x2a7c02e89730e9a 0x8b44f9403b817e 0x26c406889af003a))) (q (q (w 0x2fc01d89730016 0x29f454f805700ba 0x2fe1f0891c8077 0xafc16f894114b1) (w 0x28a40fe83af082a 0x994515800d140a 0x250601d80c0859f 0x26b40ab82651445)) (q (w 0xcfa4b9c5ad0b76 0x255c01589750076 0x27ce4a08a7d07ee 0x1adc3cd80c71305) (w 0xcfc16c868b0222 0x1e5c04a874d010a 0x27c4e9809f0142 0x281614f833e9307))))) (q (q (q (q (w 0x25044f989831569 0xee01d8a7d05ae 0x1b3a4a0c2d90251 0x113420b8983893e) (w 0x99412d863f11ee 0x16b42d985b70b76 0x1a2c08881d701de 0x1a7c1d782bf05b2)) (q (w 0x3ac4d7879703fa 0x274c35b80ef0f36 0x79410f49f39362 0x2ddc09580fd027e) (w 0xb5c0d987d48257 0x288e27d849a8fab 0xec05c82d713e5 0x29f60da873093e7))) (q (q (w 0xec05c8a8513e5 0x2a7e4e184f093e7 0x83255ac61d0321 0x11cc43e4b8f83ae) (w 0x17ca5c9c42f0862 0x184c0c845f38366 0x212c1fc886c8c27 0x191c314820c9733)) (q (w 0x2e7e132877a973b 0x2e860d980c312b6 0x202c52982650db5 0x296236dc2010efe) (w 0x424088802f05be 0x2e8e16b89f31562 0xb3a36dc9f30db5 0x1d72167c5c514b6)))) (q (q (q (w 0x6c411e873b01b2 0x72c1128902974b 0xec06182230442 0x1b6c5158ba794ea) (w 0x27cc529880b0efe 0x9940d98ac08db7 0x16b42dd8aaf02ae 0xb5c558803b0186)) (q (w 0x294a557c3f910a2 0xfe43bd8807174e 0xb3a5d3c9f30db6 0xb5c558803b0186) (w 0x1e8440e88491456 0xb3e1fc877b100e 0x28b452d8a0d14d9 0x285a506c5b30b76))) (q (q (w 0x28cc39b863f036a 0x53c0b08179157e 0x283434d831b093a 0x16ec514842303ae) (w 0xb5c5588a470b6e 0x29641d888071732 0xd6c204449d93e6 0x1ac43288ba08813)) (q (w 0x12740fe8415089a 0x8452c8aaf1746 0xebc1d582bf05be 0x2ac401d85b30b6e) (w 0xb3c428877b05ae 0x294c5d388071456 0xb3e4f986db07f2 0xb3e16780b90075)))))) (q (q (q (q (q (w 0xebc1d5802705c5 0x94013845885c7 0x1b6e505851c893b 0x27ce0d88267051d) (w 0xb3e01d80bb059d 0xb5e16782d712f1 0x255a29dc53b0a41 0xac22c4979813a)) (q (w 0x12841a084f2941b 0x55c430849b1616 0x18e44ef825d029e 0x9944ad86470c9a) (w 0x16dc2dd877d12ae 0x26b44ba80c30b5a 0xec16b83f70366 0x9943bf4a17859e))) (q (q (w 0x972515ca171453 0x191c31c85ad0b76 0x30c50b87d512b6 0xcea516ca2b0076) (w 0x13cc1a08a338176 0x55c438849b0942 0x19344ef8a2d029e 0xec06185b712b6)) (q (w 0x1f5416b82cf12ea 0x2023eaca2b142e 0x17840c882590212 0x2740764a178c3a) (w 0x166a515c221043a 0x1f544d64a019402 0xfdc43947d5859e 0x1f563ea82cf10c6)))) (q (q (q (w 0xcea516c11110dd 0xb3c4ba87d51446 0x25cc5d287ca9447 0xec06185bb02ae) (w 0xb3c3bf89ad05ae 0x53c59487ca948f 0x291c4388a230676 0x21e443b80bb135a)) (q (w 0xec06185bb07ee 0x25d42e285c105ae 0x1ce2523c7d5059e 0x53c1b687cb0362) (w 0x30c2dd8a230676 0x1704523886905ae 0xec05d89750faa 0x1f2a05dc2cf135a))) (q (q (w 0x21840ab897314aa 0x16ec4d6877d0176 0x21a416b803b0186 0x171452388670b82) (w 0x1a5201dc7d5059e 0x9a412c40bb80ae 0x28ba134c27d039a 0x48c0d2427d83ae)) (q (w 0xa4446a8a6c859f 0xb5e2dd823d077e 0x13d23eac1b313e9 0x28b43f84973869e) (w 0x12ee25d849892eb 0x1a7a4d6ca570cad 0x1e6a4fac889000e 0x302511c80f000e))))) (q (q (q (q (w 0x28be0488a2d80b6 0x1c07580e9033d 0x2c7c0cf4a47820e 0x194c20e4a538342) (w 0x2806500857094ab 0x3aa52bc05b01f1 0x67c52cc1a300b6 0x2b40604a5b8382)) (q (w 0x1bf42b940ad923a 0x7e410a824a8dfb 0x1c8c170424b827e 0x2ac620f8458955f) (w 0x126a58fc41f08a9 0x4fc0cf417f82fe 0x3645924b99828a 0x6940af871a9743))) (q (q (w 0xd341ad88509747 0x247c09081a4974b 0x2ea606d80c0974f 0x2e9e13b8ba70f35) (w 0x9dc5d3805b0f35 0x2b604980ac974f 0x288a5d3cba71265 0x16c0d14bab84ee)) (q (w 0x5e44998121175b 0x247c12082451756 0x9dc3cd4ba7974e 0x26ba5d3cba7175f) (w 0x31c3ba4bb18142 0xf2c3a54bb38ea6 0x2841d54bb58f1a 0x2ee61ad86f2976f)))) (q (q (q (w 0x93409081f90445 0x24ca5ddcba71266 0x2eb60a2813f175a 0x2eee5d880a11776) (w 0x2eaa5dcc0d11771 0x24cc090805b1746 0x2ec45d68bbb0486 0x2eb6352841a9757)) (q (w 0x2eac48f4bbb8bb2 0x16c02a800a9757 0x2efe0908222977b 0x2f06050804f135d) (w 0x1fda52fca5f10a5 0x18143594bc3882e 0xc6402146b3822e 0x1dca03bc07100ee))) (q (q (w 0x4940d1431984f2 0x2f1e5ce828a978b 0x2f2601180290345 0x12ea5e5c54711c9) (w 0x132c27a4bcd82be 0xbd40078030979f 0x3c2f280f2801f 0x3e035806d02da)) (q (w 0x2e62018c34b0809 0x13c2035c0fb02c6 0x13540d9806d88ba 0xe844c8832c82c7) (w 0x153428b844682db 0x145e2518b2c85eb 0x16040a4830108f9 0x179631c825c8b03))))))) (q (q (q (q (q (q (w 0x55c2c78a210515 0x17962c785e49323 0x2362510c1570921 0x1152180c30105f2) (w 0x186c0ca48d988ee 0x2cb62c485bc8c37 0x14da5ccc57f0441 0x16419d4bd18de2)) (q (w 0x3b25eac36b17a7 0x2f5e0d1821d00a2 0x162c20b88f90b79 0x20641df875291f3) (w 0x2f6e17f847c97b3 0x2f763a683bf0f85 0x1d725efc0e91455 0x21da5f0c3b9077e))) (q (q (w 0x2f8e5f087690776 0x2f9642c83cb0eb5 0x21125f3cbe310ce 0x255a5f4c7590776) (w 0x178c2cd4beb935e 0x1d9c1dd88748bc7 0x7de0e881f697db 0x50e0a381430345)) (q (w 0x1e8a5f7c2c51315 0x2dc25f8c0e915ce 0xb0621482970582 0x238c2638bcb0df1) (w 0x1fec1a587ec96e3 0x2fce0a7849a9797 0x25a2498c4d11261 0x278a4b4c265019a)))) (q (q (q (w 0xa8421249e387ae 0x19be218866e884b 0x25e25cac0591729 0x2f845f249798142) (w 0x77e28881de97c3 0x2e82134c58904d1 0x28c5df45118122 0x117e263845e9743)) (q (w 0x2daa5bfc3f716fd 0x9dc3e74b6b8992 0x25ce26489728f9f 0x150a510c58f1441) (w 0x162c258454393b2 0x273621689cc8963 0x27ca3e5c2770f95 0x9e42f949f384f6))) (q (q (w 0x9f6062827c8be7 0x5ca3eac27b0fa9 0xb141604173819a 0x2dce2c48b728583) (w 0x1af2595c42b1655 0x10ac39646bd8852 0x285613d8a148e5b 0x118a524c2771491)) (q (w 0x131428b446384ee 0x23e626688f88a2f 0x29da0b6c3fb02d9 0x13444864a7784f6) (w 0x9fe13f8a16921b 0xc2384c1070e11 0x1344510403187f2 0x1f5626587d4942f))))) (q (q (q (q (w 0x1bfa510c5851585 0x34c3a746ff87f2 0x145e2c385168e9f 0x232a47cc54d11f1) (w 0x2efe2c78ac384ca 0xb141a680470665 0x4845bb4be587ee 0x111e22e844697eb)) (q (w 0x25aa5fbc0290181 0x105c224496b82ee 0x2fee00d811297f3 0x2ff642b834d0e91) (w 0x2ffe394834d0ef5 0x112a600c243043d 0xb1444d4c03858a 0x267405b4c0590ae))) (q (q (w 0x2b82604c68f180f 0x1c8c23e4c0b8142 0x28c41d24c0d88aa 0x16ec2da82c508ba) (w 0x2fbe2da8bee981f 0x304644d845d115d 0x304e2dc85b513a1 0x11b2089c6070225)) (q (w 0x48407446078cfe 0x2b9260aca2b0cff 0xd3c4234c17813a 0x15449e4c198e76) (w 0x307601580ec9837 0x22aa60fc0ed0439 0x2282610c89708ba 0x1f0a611c89308ba)))) (q (q (q (w 0x1162612c88d000e 0x2b9c60a4aaf955e 0x255c4bc89b0984f 0x14ac43449798012) (w 0xc7c0214c2990ca 0x222429588908087 0x14ac4fa431f911a 0xc7c00387c312b2)) (q (w 0x10bc00380ee9857 0x22a429588a4985b 0x30c614f8336985f 0x76a619c45d0ae1) (w 0x302401841db80be 0x30d60e381a09813 0x197a015c02b0441 0xbe453f4c378596))) (q (q (w 0x29fe1d583af1362 0x30e601280230441 0x872089c5f90225 0x47c5574c3b8246) (w 0x16143878378987b 0x30fe22e84488e1f 0x2d52620c5450e1d 0xa7c1724b55858a)) (q (w 0xef42b74c43866e 0x2862622cb2b0d7a 0x286611983bf0112 0x83a623c0a1159d) (w 0x178c28c4c4983ae 0x91c61645e38b0a 0x75c2f14c4b8486 0x8722f1c55104ce)))))) (q (q (q (q (q (w 0x172401d4c1d983a 0x313e2518762989b 0x28f2628cb0b0e99 0x314251ec5b30b76) (w 0xec3ab875f14c6 0x25964b2837898a3 0x1d6c5418b070e99 0x31443ac83fb07d2)) (q (w 0x31463ab875f0076 0x1d32629c09f0e99 0x191c5b44c55813a 0x315e57788e5133a) (w 0x316644080070d9d 0x1e8a62dc00701d5 0x65262ec84b000e 0x134444948c7918e))) (q (q (w 0x24cc0194c5f89aa 0x1ae635c846e98c3 0x67a631c58f04b9 0x319e0848c65829e) (w 0x162e2c6858b1025 0x18ba634c555112d 0x55c3fc462f8222 0xf2c4764c6b8fce)) (q (w 0x31b601d88750ece 0x1a2a5c7c277171d 0x195a637c87d000e 0x44444c4ab5956a) (w 0x9dc5964c718ffe 0x31ce0d8828e965b 0x6540c8803d140d 0x31d613b8384940f)))) (q (q (q (w 0x31de10e809701d9 0x31e62c485a310f1 0x1eac1f7809f14fd 0x31ee2c4887910da) (w 0x95c0618225143d 0x99404880af0162 0x126c3bf81fb029e 0x265c2d283ed006e)) (q (w 0x21c42d7882710da 0x14940e588790b1e 0xec463c858d10ea 0x31ec2c48ad117c2) (w 0x894515899e806f 0x234c22485750212 0x95c31f863d11ee 0x126c3bf814f04ca))) (q (q (w 0x16ac2d788270b4a 0x21cc4648ad10b52 0x148420a85bf0b82 0x163443a85250396) (w 0x21c43d5803718f2 0x10dc2c488790b1e 0x15c42868448806f 0x16a42d588d314f2)) (q (w 0x11242948a9c815f 0x18b453c85710c3e 0xdc4054a1f91a6 0x2a760a78190806f) (w 0x84a568c1b3051d 0x12b42cd4be183aa 0x148c35285290bb2 0x96a63cc415083a))))) (q (q (q (w 0x4d42364c7b84ee 0x264075446d8882 0x31fe25684f098fb 0x13842cd8a3718f5) (w 0x219251bc2670b56 0x228a640c5510aae 0x2bec4744c8391d2 0x135c268884e95f7)) (q (w 0x321e2518a16990b 0x2976117854b14b9 0x322615082af0a85 0x30d2645c277100d) (w 0x134c1994c3580aa 0xd3c3b74c8d858a 0x98411b8990991f 0x2f9c3e84c918b6a))) (q (q (w 0x1d6c42c803b10ce 0x17240b188628fa3 0x173c20988de9927 0xcac422833f0676) (w 0x1f5413d804511ca 0x24842e4886308ba 0x9dc404432b886e 0xcac01d88e48fab)) (q (w 0x149a195c4371242 0x118c40448df8396 0x324c01d85270396 0x24843ea832b0daa) (w 0x122420a88690b0e 0x105c4328437091a 0x657 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14499438098204019736582),(3,1026919682631073927),(5,9664774160),(7,203543699398976242476939802418115188018589915515330574),(12,56831109177520624359330127009915977800),(14,1490998),(21,896317493198766215),(24,1585329197751590944),(25,95663820357678),(27,123153557545056),(28,13614134027244456771616),(29,1835103),(33,15906209933),(53,128655277023401),(54,111225640025578960065454128),(57,569521335144991680368236626114),(59,6494028621052332064904),(60,132505044328646),(64,101167352037427),(83,14429659225),(86,968375636992401550),(87,1042382692011873378288561225766),(90,3166841945927421368051857362902655245186498589),(91,1711436585461702716),(93,16174932113),(95,16711868569),(116,13020487814),(117,13020520582),(118,13020586118),(119,1859718),(121,14905419600110310195234),(122,13020504198),(123,13020536966),(124,13020602502),(128,1080963428250878096),(131,107214464712872),(137,2028374673607142817089751238328326),(138,10847144907794660253702),(139,10847144912192706764806),(148,8523413684433464967302),(149,8929260060206710308998),(150,1035927981128999046),(161,128104850071694),(169,2170465435547780508135207559380998),(172,78620316352528),(173,10994736874783114616842),(174,10994736881380184383498),(176,11678351531),(177,13577348635934797389871),(178,15704899755),(182,2393596706639118028016075976294470),(185,37782510954694209008173085),(191,129204495949994),(205,100067437764751),(215,13577348635934796931113),(237,127007485976711),(238,282280554095039643588122443794),(239,14905523218638552064018),(241,12215287987),(242,16241819827),(248,100063947743286),(251,1072091137112929527678898708500),(253,14228545685),(254,16309305526),(267,12416606359),(293,136351858450599),(308,11585118260682304167978),(318,34760122461037210118594582),(319,71948197688348574202777934867376496682),(337,309521886338924840862033084448),(340,1855517135095595040),(347,1040455772629557383),(352,297137346941367964621597106216),(357,15089945614031377539106),(358,1085494518219399373),(359,1040432130981970062),(361,936862535436583047),(363,299615645461923308780518637593),(365,968388282986668167),(368,963883583378350214),(369,1035946125620854927),(370,8486466158589753491650),(378,2474741208495294065993138800574534),(379,127007620407462),(381,1044962121035997319),(382,14564319433),(384,1094503917571219657),(387,1486230763086635018),(388,1486246156249423882),(389,127008090284239),(393,1116992766971658265),(396,12214329372),(398,14942313105852063088706),(399,1135043461781430389),(401,37783433354932895904825376),(403,819754099772031030),(405,41875022602494165906199425590971949103),(419,29319919509891470978383904),(433,8412728724089973891266),(440,1418702610286673980),(441,517249969382011715488146614414893856129090),(444,1711436585998639164),(445,114363101986887),(446,1522279351851835410),(447,74962256293719262833090758),(450,302093036956018487306001801266),(452,14429577351),(454,2454463750953809599534918059819040),(488,133606502392039),(490,8412692696941886718105),(494,127008023109721),(495,3481903),(497,792729752825897095),(505,1139536065151434946),(516,12987016787981636993041),(520,37783101309046964621672465),(524,194620672491619),(525,194621209362531),(526,194621209395299),(528,166077902024458357951519215615742084317216),(529,16242229475),(530,16242262243),(547,886401642488316187993707397190),(552,2292184663456931943283924251574304),(559,13577312604388663763017),(561,37783285790006197180842026),(565,13282160193960348811304),(566,13282196230454150496295),(567,13282196226605859799080),(569,1044962122311327951),(572,1080992019110232232),(573,1117020816129196200),(574,1117024664621220008),(577,940872213290279998657026031659),(590,127008760782983),(596,114852565098911132379742253),(600,14020088512500852465771),(601,2515288693821595256373964144181282),(602,13429788193594314162220),(603,118761685704857),(605,1085496717980573866),(606,139103993348301),(608,8892375592454766067885),(609,1135039063399170220),(620,2292184663456931943283922103959569),(622,127007553347785),(626,62480206472581371549219361639499235360),(648,10268844167),(651,309520677302469803284835729470),(653,916113412504594915006008148018),(666,13724918087124272185396),(667,13724936101522781667380),(668,13724936103172250435636),(669,139104933011682),(670,8892357580805304344770),(673,1135043461848514772),(684,123314861355260900778098742),(704,131957033476281),(709,15704481907),(720,8486466158589753532610),(734,15643388478538807754814),(742,14351864145614343323654),(743,1035945575932084358),(744,14315123789751604543522),(745,2312442300355490579888528234397714),(746,14942159955973048975366),(747,15089733908562725388294),(748,15089887040847405711394),(749,127243796441494256620191782),(750,3023169),(751,302093036956032015698412159008),(752,3547451),(753,37783212025555599678201911),(754,15237492524133105754154),(755,3186959),(757,3514641),(758,3350807),(759,3547417),(760,3514653),(761,11806425144171730042905),(764,14499591230488700059682),(765,14647165183078376472610),(766,14794739135668052885538),(767,14499591248083033849922),(768,119687788712478638835613742),(769,16309330098),(770,3186983),(771,2434149150677748454006948261855266),(772,1711502556964798524),(773,3350823),(774,2150183023526277184971203076702218),(777,97020355587019775702024230),(780,11179276412701096263742),(781,101251595955670977813463054),(782,3547439),(783,1396182408629731366),(784,1589804757080735776),(785,963869287847886934),(786,888875104420059272911453265990),(787,118479158076802384079274038),(788,3383607),(790,3449143),(791,19608344260406571403115386503294214166),(792,2810167),(793,3547447),(794,614054529363309102598229131288),(795,3350841),(796,3383611),(797,2580783),(801,1711498158918287420),(802,1097795),(808,3547457),(809,3187043),(810,282282369181081207639739269186),(811,15938536383718160580670),(812,14647165200672710262850),(813,3219811),(814,133056142303399),(815,15052993570294320398402),(817,13960339502),(820,3023183),(823,1080992019110232231),(824,3514703),(826,127008023109713),(827,9335174022963138322626),(828,3318099),(830,9529729047),(831,106664910250151),(832,3449175),(834,3514711),(837,15436136550),(842,132505043869838),(843,3252579),(845,9187505488733838868674),(846,3285347),(847,16241442930),(848,16107225200),(851,170161456641868702652890786256291023798334),(853,309521584070535899066608844832),(854,309514329740854960195490807837),(857,13319008618069786681350),(859,1097756),(860,2434166482744992868098160277864488),(862,2535600816102142132265419658395682),(863,3416427),(864,3481963),(869,2271899778577775247328590166507564),(871,15704572010),(872,1876102),(873,15705358563),(877,126035018231867061119369266),(878,15975429841075898376234),(879,1089972277175812262),(881,118211392954503),(882,96218677100583),(883,3449203),(887,123153691926624),(889,2454451367624149564049094705676313),(890,122408203798455938494070850),(891,100616052613262),(894,299617157098822184033665351712),(895,36876591438807675395760190),(899,824256598411174023),(900,1026919683100868776),(902,309521886412770371649011171388),(903,309521584181337987089365975100),(908,1117024664621359281),(909,128654605861006),(910,309521886412797394347226808382),(911,977398780709625990),(912,11806195462790361382941),(913,127008761258150),(914,14056963983500848717912),(917,11843359199354640121918),(918,2535600817311215543840439949131810),(934,10201645080),(935,4464548966682774175769),(951,20771662180298961502433198090561765424),(968,11806479223652149010464),(969,14020088512500382261301),(971,12214911030),(973,1097786),(974,279807698323392386409846669344),(975,101167351906343),(977,13825523790),(979,14315123807345938333762),(981,15033483360),(983,124825834121800005653610555),(985,972895730904776839),(987,14056981996249688064074),(989,123617277192007761833295906),(991,13577366650333239574576),(993,16644096120),(995,1135006073687965820),(996,14315123789751940145186),(997,562982392235900960),(999,1441184319908610073),(1000,5030592243526353662436694257172512),(1002,14362001471),(1003,133606435250346),(1005,2535603293493414821480712345419824),(1006,14020088513050138075165),(1007,1932097572764844064),(1009,14905419600110645796898),(1010,916113412504594915006008279122),(1112,13429788191944845393964),(1113,13429788191944845434924),(1114,95667176218673),(1115,12322934001327489499206),(1116,126457662546031),(1117,13208400242012188368931),(1118,125358889902274),(1119,13893181582),(1120,100616656593031),(1121,131956831797359),(1122,3383655),(1123,108505150873358752861700110),(1124,9150621011627119288416),(1125,302093036956018487306001711136),(1126,9150666047626010296409),(1127,113813211979918),(1128,123707272855606),(1129,3449209),(1130,3088705),(1131,3088753),(1132,1121523315976249510),(1133,3383599),(1134,12215238719),(1135,16309305395),(1136,2454463750953551331603788172034080),(1137,13872496542763753201752),(1138,15237560108917197619262),(1139,3088695),(1140,1441220604195176496),(1141,2474753588802602672452393478111288),(1142,302093036956032015698949029920),(1143,2474746158743814272605791661309984),(1144,2454463749140420897131272318943270),(1145,2892091),(1146,8855473062466563088465),(1147,3481959),(1148,34760565381074805980643366),(1149,13909394535610109902910),(1150,15200662117170553880632),(1151,15839617219),(1152,74962256293719262832951494),(1153,3505147117172510949405),(1154,13614246630430757077054),(1155,8412670175645416308881),(1156,129758144512043),(1157,747749032988717620942231429162),(1158,2535581007247054731934273276076046),(1159,11806425148020624842784),(1160,15790962431128484167742),(1161,13892698183),(1162,131948912025659),(1163,113810192146567),(1164,106389641527148872540037137),(1165,113811266068646),(1166,14497276057),(1167,1491007),(1169,131956831281259),(1170,136354878636151),(1171,123617129618052973133660194),(1172,1094503917571219669),(1173,136353804632183),(1174,136354878374007),(1175,1049439330438029478),(1176,91277847263391892245962766),(1177,1425471),(1178,911160443089542830409296322608),(1179,68457696234292907224294438300601942048),(1180,1044962120431952007),(1181,1085463729074946190),(1182,123705125642382),(1183,133605831155925),(1184,69823804979453883109982342),(1185,302093035111186450099126714390),(1186,8486322025257252274310),(1187,132506252337287),(1188,13909353998815282921520),(1189,8412728725739107090582),(1190,2629947),(1191,1044962122311065775),(1192,139104933011634),(1193,139104396075234),(1194,3121505),(1195,14362394710),(1196,16912531580),(1197,1441184870067208224),(1198,3514721),(1199,2892097),(1200,1445708813008764960),(1201,3481935),(1202,1445724207983779900),(1203,3416379),(1204,29319919473862673892245533),(1205,18112759891526742782501747786997104674),(1206,127008023118031),(1207,15495814525949131341886),(1208,97020355587019775701991438),(1209,13577312602188029493265),(1210,8486511180284925698087),(1211,1008884938055467054),(1212,13087727702),(1213,954875284611940486),(1214,117656737538127),(1215,299617157098781634042953924640),(1216,2629943),(1217,124256223543402),(1218,3383639),(1219,3088727),(1220,1135043459901522039),(1221,292183168969494213759305252886),(1222,2474746158743703448004168880799758),(1223,130870278536229392593764366),(1224,32341053341204887401529391),(1225,1117010367546572857),(1226,1040432131183337622),(1227,139103523373250),(1228,9150593984536427307062),(1229,2892119),(1230,3416445),(1231,1117015865104793657),(1232,1117015867252465760),(1233,15235211415),(1234,113811266068650),(1235,1711436585663094844),(1236,136353804116026),(1237,29319919509891470978318368),(1238,2474746158743703448010766755971114),(1239,118209782136966),(1240,14430003350),(1241,2580791),(1242,272376128340896603614040604704),(1243,1094504467595583658),(1244,272365549206813174698348904462),(1245,896312544523829383),(1246,3383631),(1247,2892111),(1248,2941271),(1249,13614260143429065211964),(1250,1044962120432017583),(1251,16911933499),(1252,15435874365),(1253,16241279037),(1254,297140974714950986839901093940),(1255,15503745190),(1256,886401642488316187993707167782),(1257,11678040110),(1258,1035945575864721494),(1259,8634085096041432768608),(1260,1990885),(1261,131957099716711),(1262,133055269232743),(1263,3481969),(1264,131957100232815),(1265,1026944424662982850),(1266,1053965465556877359),(1267,1053965469784858720),(1268,3383659),(1269,1040445877024571527),(1270,1085463728604979342),(1271,11806195461140489961489),(1272,272365549059239222108672491534),(1273,11806479189566281744401),(1274,1089970077414260850),(1275,3383667),(1276,37783433390962792502591520),(1277,309519166034501296560739319840),(1278,15200662117169748443192),(1279,20771662175345689708343262694357827616),(1280,2535603294400404433201347168796728),(1281,36874525164759746404024352),(1282,13893132430),(1283,225993278109537287556041821817481411195216556070158342),(1284,13872496542762679066649),(1285,3416435),(1286,1040455769877831815),(1287,747749033136291575730863915022),(1288,1117021357562339383),(1289,1044962122311000233),(1290,33247673864889770906484750),(1291,13355929156955920621615),(1292,299617156656055272673961623577),(1293,2474753586383939272883506078171161),(1294,136349642858551),(1295,69955552203332042044968651021512794150),(1296,309521584070634995852476137528),(1297,98967590600762),(1298,1116988373153439787),(1299,114363102445743),(1300,123151745261627),(1301,106664977424550),(1302,96218006077575),(1303,96218006102151),(1304,12655011434997830320184),(1305,13960339617),(1306,886400735498758529246915125295),(1307,37783212016550047073583153),(1308,113810192121991),(1309,940905462587282706735481454635),(1310,28714054498908068703895574),(1311,11806461176817576706080),(1312,113643491687327865483493432),(1313,136352528539703),(1314,916112505662629218849355423799),(1315,8412526042313250930856),(1316,37783285790006197180825632),(1317,32644945174231755872755754),(1318,96218677321870),(1319,13097485548602093813766),(1320,94905178363250421380112439),(1321,106664440488106),(1322,213862662881379),(1323,106664776032399),(1324,873795096478572710),(1325,1085474174569652390),(1326,302093943650383198277547196448),(1327,9298248997517256466510),(1328,299617156656059776273656184864),(1329,1026944424126046402),(1330,13892706350),(1331,13873000948671133188152),(1332,131953073455153),(1333,131951059410991),(1334,113643491664804369251631160),(1335,932341891634348177),(1336,127006881423399),(1337,972895730905194646),(1338,14429773959),(1339,299617156988168737888489824288),(1340,3449191),(1341,127008023109774),(1342,648580472641036335),(1343,125358755643542),(1344,13960339631),(1345,8412728726839155589314),(1346,118211392749703),(1347,125359426699458),(1348,14430052502),(1349,118761685901513),(1350,15772434475),(1351,747786816458695796866895175718),(1352,13893132439),(1353,916112505662633731795905372215),(1354,123708951281809),(1355,13893157039),(1356,8486326530506415587462),(1357,16616688732438838669006218255830958086),(1358,91280208662807758449795110),(1359,2535603292889062664220725840674864),(1360,125908444364895),(1361,117661569695839),(1362,117661570195551),(1363,1053959974374162527),(1364,963883579619401744),(1365,963883581632667694),(1366,1080981572138434655),(1367,8523413693231168536710),(1368,1094503917571063974),(1369,127000640020519),(1370,2474746158743703448004168880832550),(1371,3023201),(1372,8486475169637231820994),(1373,37176682814670511326625814),(1374,1400653572731174944),(1375,923334690366144648),(1376,36874525164759746269757472),(1377,2474746158743703448010216261812253),(1378,11806479191216153165853),(1379,13356005721448725102666),(1380,127008023109807),(1381,747749033136291575730931097638),(1382,15704875177),(1383,1040432681274695830),(1384,11806425148020893278240),(1385,127008023109782),(1386,84122707042446),(1387,113809722359953),(1388,13577348635934931648553),(1389,13960339601),(1390,113811198894215),(1391,118208238567559),(1392,1035946125620854918),(1393,91580632120618311320223786),(1394,106664373108870),(1395,13893132463),(1396,1441184319573041169),(1397,1085494518957400233),(1398,106389051217824415813804064),(1399,15348240573359454928958),(1400,16309305461),(1401,15200680133768086650940),(1402,127008022642823),(1403,1950092727538876448),(1404,930967483902603390338762383416),(1405,37783433354932895904890928),(1406,15772434541),(1407,302093036956018487305934618666),(1408,13023964300080983572509),(1409,2474746158743703448008567464280086),(1410,138554573152482),(1411,14497276039),(1412,302093036956032015698949029913),(1413,13960339591),(1414,14430101639),(1415,14430027865),(1416,111225344864161881580494896),(1417,1135039063265132748),(1418,108203325476542386793103430),(1419,824256049930616982),(1420,1044962122311065769),(1421,1121523315976364201),(1422,1121529913046130869),(1423,1094503917638443174),(1424,1040455772629418119),(1425,2271889873848535090615370251567138),(1426,87970997739655),(1427,100616052523143),(1428,8265082711149895884847),(1429,2535581007851665260734022372622370),(1430,15643401989337689866299),(1431,279807698175818433819901820960),(1432,13893157009),(1433,1139544312159985890),(1434,11806479223655571611689),(1435,2744641),(1436,13466573562360965169186),(1437,1094504467595583531),(1438,11806353090426855424025),(1439,2535603294400404428698847321767998),(1440,14020088513050675388523),(1441,15503843463),(1442,132506923581645),(1443,1040450275608019079),(1444,14020088513051010891861),(1445,113811735707783),(1446,1008920128266698848),(1447,1139544311555596466),(1448,556757449782777159774275282973507859963922),(1449,6937420967582946161722907503001670),(1450,255945292865768860939152507149877989464952293298815010),(1451,127007553347719),(1452,6775141881294957445108094821040198),(1453,127008022913159),(1454,930967483902603390338627731505),(1455,282282369181081190045405478946),(1456,3724374190010358695429007099075661467423916098),(1457,13960339471),(1458,114852565098913879950852153),(1459,11806425148020893351977),(1460,4237577169922139385851620960353658233883688994),(1461,13577366650333038239821),(1462,127008090284167),(1463,118761685827719),(1464,302093943871829718097587798078),(1465,309517654397566396361548759069),(1466,8560329705972183711912),(1467,133053189243030),(1468,133056410607751),(1469,747778655508437123319002947622),(1470,1040450275608289415),(1471,1585320400987529296),(1472,11806479191216354689056),(1473,15772434606),(1474,1441220604195110944),(1475,114852565098909481367470129),(1476,2474746160557867156877481502982206),(1477,52178243294709244616779851701709799434),(1478,1040455773166624934),(1479,93696104969681552993083430),(1480,1661881595122548768),(1481,125908511481958),(1482,113809185431598),(1483,14430027799),(1484,1121524412602171542),(1485,13892116495),(1486,97020650734929353638297638),(1487,113254932652091),(1488,968374537145409671),(1489,96218878623886),(1490,1080977166776803345),(1491,12416393279),(1492,123705327009934),(1493,14429921343),(1494,224308023312483),(1495,1097791),(1496,14429905030),(1497,83569393745953),(1498,1116976276981882908),(1499,14497276087),(1500,299615645461932319828600889361),(1501,282281160255261575416230772770),(1502,11745222672),(1503,2393596712381773835519056989650973),(1504,118209782096015),(1505,8486321992267675230262),(1506,1040428282691043463),(1507,292172589835415292292605804582),(1508,96768768532615),(1509,8855364996965891448886),(1510,1085496717980590253),(1511,13577312602188096602159),(1512,15053101674829869383732),(1513,114363102257297),(1514,123708951093393),(1515,58639691477384140665700497),(1516,1116976276444995642),(1517,1117024664621293736),(1518,1116976279464910935),(1519,106664977424518),(1520,767558489956276409755230191635),(1521,1117015863091470423),(1522,826977195503139602116999766033),(1523,1117015867252736089),(1524,7896134288640320413774),(1525,100615381368918),(1526,8929233021562488823895),(1527,2089328376143321542761969745133590),(1528,96218475708494),(1529,15839617067),(1530,1089971726882881671),(1531,91819959500935),(1532,886400735683257500131486654502),(1533,10847005300604660940839),(1534,9298086833846011830353),(1535,927820694585745436),(1536,1121496924677357718),(1537,886400735498763035596462612518),(1538,9298194954321929101383),(1539,1878069771674411068),(1540,37783101309056311812915232),(1541,1035946125621125254),(1542,9150666051479267508390),(1543,2454451367623817491130021256298518),(1544,9298276032309361516649),(1545,108203325476538536287526950),(1546,106664977424559),(1547,873798944769106062),(1548,8265069165717538734161),(1549,123706803404945),(1550,7342677940831463456919),(1551,873799495061913734),(1552,9150675058121249792105),(1553,9150639029324163661929),(1554,1116991675178483832),(1555,113811803005103),(1556,9298249001915302977622),(1557,76171477310752275358351477),(1558,124806650757288),(1559,9298249016208954138736),(1560,13960339651),(1561,113643491687329515422146616),(1562,132502896590993),(1563,2292159898610742275262896285294626),(1564,101167351849095),(1565,1040432681274720431),(1566,69823804974949733793865862),(1567,886401642488316187993707397158),(1568,37783396492997436016934972),(1569,1035945575999725768),(1570,34346682438567400797444304795534294061758384767010),(1571,1040449723772100783),(1572,767558491911644794567556259862),(1573,1121521114201645228),(1574,1974367),(1575,8633760842366491402264),(1576,10201325592),(1577,118207701770264),(1578,100615515725848),(1579,11419342051821063411334627507704577905793968865314),(1580,1053941280395296874),(1581,8412589094906856038568),(1582,927840490828922958),(1583,128658296397871),(1584,11677712430),(1585,11585037197538614534186),(1586,96768768655403),(1587,96768767647783),(1588,1089997561647743031),(1589,1053942371987087403),(1590,40213690508615571774412530790217269280),(1591,1035926881885814886),(1592,9150620988537844391975),(1593,11806195463339513217041),(1594,36876591425295225366994994),(1595,7158165463547197464727),(1596,284371957100153918979504478566359971143860868287365154),(1597,1414197357230645298),(1598,968380583989420183),(1599,111225787599531549472981037),(1600,133055269232695),(1601,96723363782084074471358512),(1602,128656685785135),(1603,109412398870107956040917039),(1604,138555110088899),(1605,13825065023),(1606,100949106390486919353589774),(1607,170161456581009092627932758757332226539537),(1608,36574396850349674686971951),(1609,911191878887144663699973390383)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2400356,get4 s2400356 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2400356 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd2c42285a11625 0x122643188230682 0x72c38286330c3d 0x14cc2938571091b) (w 0x142420e86a50bb2 0x23ec2b845a1882a 0x16844328c290b0a 0x313443387a510b6)) (q (w 0x20222d0c5c110d2 0x128438e88fb8b12 0x17044348c4d092e 0x2392490c861082a) (w 0x159c4904c958b0a 0x24864338437124a 0x14cc293848d0ae5 0x219420e86a50bb2))) (q (q (w 0x4442d089211442 0x1e9442d87ef1326 0x219c21b8925082a 0x13542e08869189a) (w 0x14445f5448d84f6 0x23ec43445a18126 0x10741888b3e9243 0x17440798653063a)) (q (w 0x195c3288791080a 0xf1c1e0891112ba 0x17242d08be6967f 0x2c242d0875a992f) (w 0x325c2e48859189a 0x6c439c848d1242 0x135413d81ad0352 0x12362e08437124a)))) (q (q (q (w 0x202264bc36d17a5 0x90460a4c9984ce 0x148c6144c9b9046 0x15c464ec1cb0a52) (w 0x25bc31988d30c3e 0x327e62685c10cae 0x23ec64f8c9b0fdd 0x291c39c8c9713aa)) (q (w 0x1194098823b0376 0x10dc492885d025e 0x69c2e0886910ce 0x1840604c9b979a) (w 0x2d7a650c093193f 0x21a2651c52b0a66 0x1012652c5c11932 0x3cc4ae831d06a6))) (q (q (w 0x27e42ce82370e2a 0x328c06a83c70782 0x275464b8739036e 0x1e9442d88210b56) (w 0x32942e08869189a 0x219c43185c910b2 0x167c0ba8ca2994f 0x2bbc654c99d0b3a)) (q (w 0x216c64d8ca71957 0x219c21b89250f4a 0x24846528869189a 0x21842e0848d0fa6) (w 0x218c2e48be7082a 0x194459e4ca78faa 0x326c2ba875b0e0a 0x10dc49284650476))))) (q (q (q (q (w 0x32942e4885910ce 0x15bc65486fa9937 0x325c39c81b71946 0x1e9442d89d50872) (w 0x21a44338437124a 0x326c2e08921194a 0x1054430848d0fa6 0x1bee11e8b3c8873)) (q (w 0x216c64d84391955 0x219c21b89250f4a 0x24846528869189a 0x21842e0848d0fa6) (w 0x218c65387d5082a 0x7845e387ee8873 0x14a461485230396 0x239446984430ae2))) (q (q (w 0x291c14586470c96 0x217409784650476 0x219c21b8925082a 0xc74257859e8887) (w 0x14ac651841d0d46 0x166a246c3c70782 0x267424684af95fa 0x1ce406a828f0c92)) (q (w 0x1e9442d8821192e 0x21a42e4885910ce 0x21842e08921194a 0x12342ce4a47882a) (w 0x2754577899d091b 0x32944908443148e 0x24943d2885b1042 0x21646268867086e)))) (q (q (q (w 0x10e42e088690b92 0x218420a8863179a 0x110c27e84968887 0x110e4318861082a) (w 0x21640b9c1730ef9 0x17044348c4d0b92 0x89460a899289fb 0x218c22184fc948f)) (q (w 0x1f6c40444438872 0x23ec2e08869189a 0x219c21b89250476 0x10e443185c110d2) (w 0x13f622187d309aa 0x24823ddc26f0f75 0x2cfa3edc8630b82 0x328c21e8571050a))) (q (q (w 0x12340a782730322 0x1e9442d8821093e 0x21644308867082a 0x10e42e088690b92) (w 0x26742de83df09fa 0x1f6c4b788d315de 0x218c6268437124a 0x110e22187d309aa)) (q (w 0x1d6c246c5a10e71 0x1bec4c984fd81aa 0x2164433828b051e 0x110c0b945a18b92) (w 0x21a42e48859189a 0x1f5421c88630b82 0x13d41778c5682e7 0x195221cc5bd13be)))))) (q (q (q (q (q (w 0x14ac29882ef0956 0x277c2b884f509e2 0xa2c325864d11a6 0x19244ce859c8887) (w 0x28bc4be88448fb7 0xa3c061897d9942 0x8f42b5875b0fb6 0x208421c84431326)) (q (w 0x219c49287a510b6 0x15d446a828a8873 0x13c42568ca28887 0x193446989df11c6) (w 0x15ae22e84c70c96 0x16f465189df18fd 0x25f422e84c716e2 0x1d6c2b5828f0186))) (q (q (w 0x110c11d8993047a 0x24943d2885b0872 0x219c22e84c7086e 0x164464c892102e6) (w 0x1d6c65088448873 0x1bec1a589930186 0x194427a828b051e 0x219c2de865713be)) (q (w 0x14341a886548ad7 0x234c4ef857109ea 0xf04145864b0c9a 0x3343be4655878e) (w 0x13c259fc28f12fb 0x31fe4ef8c5795fa 0x131c43084150c9a 0x326e433817308ba)))) (q (q (q (w 0x21a42e18859167e 0x31fc2de4ca18872 0x170c01d8861082a 0xd444b54c7f90d2) (w 0x2d7a4b5c4f509e2 0x8dc404858d04c6 0x25f41488b5f8476 0x21646508c7f1936)) (q (w 0x216c21c88690b86 0x131c21b89250f4a 0x10e6433817308ba 0x6440868ca30fb5) (w 0x21a424c84ad029e 0xec0b185c30942 0x193446d88e513be 0x10543d2885b0c8e))) (q (q (w 0x131c4308437124a 0x10e43e9886702e6 0x2ea461c89568fb7 0x136c2c885cb0126) (w 0x8944c9823d0eb6 0x5cc43387db0516 0x123606a848c9943 0x328443485c310b2)) (q (w 0xa3c4c9823d0eb6 0x1f6e43387db0516 0x24943ed8c9918fd 0x5cc22e84c7086e) (w 0x195422147db90ce 0x195657e81628887 0x1d6c2468c9b051d 0x21642218993047a))))) (q (q (q (q (w 0x208447d88690b86 0x131c21b892510b6 0x1f6c433817308ba 0x16544a485709943) (w 0x4452745958b26 0x84420e803d00fa 0x2bc0c881950c3e 0x1b8436c861d0c66)) (q (w 0x12343f786550222 0x326c14880d30eb6 0x165443485c310b2 0x249420a87a51042) (w 0x11742638861086e 0x10e43e9886702e6 0x32845af8ca10fb6 0x219c3d2885b0fb6))) (q (q (w 0x10e65e48956815f 0x12362c885cb1836 0x216432b897d15ed 0x123443485c30076) (w 0x208c60a448d924a 0x1ce42468993044a 0x69c0d987d3037e 0x5cc21b84db098e)) (q (w 0xd44202448d815e 0xf041e3865f0b2b 0x19540fa85d88cab 0x257446985750ae2) (w 0xec42c891112de 0xa0c64c88690b86 0x216c410848d050e 0x131c21b89250f4a)))) (q (q (q (w 0x6f40dc886708ba 0xc72246c173015e 0x143420e86a30b2a 0x15d42b883c1078e) (w 0x192c32788d312ba 0x9842d6845d051a 0x107435285d9046e 0x21644be88090b1a)) (q (w 0x6f424689210b86 0x216c41080af0372 0x219c21b89250f4a 0x122427a40af82e6) (w 0xf041e3831c82e7 0x12360a28c148913 0x2022057c7d5015d 0x72c12d450d91d2))) (q (q (w 0x99c2cd85290a46 0x17844ce880904b7 0x21a427886e10dae 0x99c5788a008b2b) (w 0x128c2c3845d1012 0x53c02a81a08db3 0x21a23edc26704b2 0x24944118a470db2)) (q (w 0x202236cc867086e 0x1b544f4849302ae 0x1b643e981630656 0x105c43284cd082a) (w 0x21a4251858710ce 0xf04476432b815e 0x7bc11d896b0927 0x20844be856b0522))))))) (q (q (q (q (q (q (w 0x195c32887a510b6 0x219c22e84f506ae 0x10dc49285bd13be 0xa441ff85748ad7) (w 0x2526049875a87ff 0x89411e8a478442 0x4443f783ff149f 0x15ac3e981910212)) (q (w 0x117427884f5090a 0xf7c4ef885910ce 0x234c32b86510b7a 0xec21b892512de) (w 0x2bc266832b0b86 0x326e16586f096bf 0x15c41e081f50a6e 0x1222650c28d0aea))) (q (q (w 0x277c27788ef094a 0x2f4c42244898b7a 0x1224252c3410696 0x25f4650823701e6) (w 0x6e40de87d30e72 0x234c5af81b3037e 0x208432b896f0ca2 0x10dc49287a510b6)) (q (w 0x11740578417099a 0x216401d859110ce 0x2022195c32b0b86 0x2bc19584898b1e) (w 0x21a413385a08657 0x2d7e40485a18b82 0x2024133897d0519 0x195c32885c910b2)))) (q (q (q (w 0x24942e088690b0e 0xcac43184cd189a 0x318a652c437015e 0x195c2f0859f090a) (w 0xa0c2c38aef133a 0x19445af8ca51012 0x313443485870cae 0x249419588630b82)) (q (w 0x2be05784cd086e 0x2114195cbd30e71 0x1f54057448586b6 0x195c21d8172815f) (w 0xec21b84150b12 0x16fc43485c710b2 0x2bc2e28863098e 0x19344ef865110c2))) (q (q (w 0x21944ee8c9482e7 0x5ce0b9880896bf 0x21a464ac97d1709 0x21640b98ca59012) (w 0x5ce05785bf0b8e 0xb2c63d81ed095d 0x1ebc4ce841d0d4a 0x216c32386490c72)) (q (w 0x131c2e3803b0f4a 0x5cc40485891932 0x105443085c510c6 0x329e05785bf10d2) (w 0x23943858b870bbd 0x1624263803b170f 0x171c42c897d1012 0x171443181731932))))) (q (q (q (q (w 0x32a605785bf10d2 0x31ec31c870b095d 0x1a9416581e903e6 0xa34654854d083a) (w 0x25f44048589194e 0x216c43081731932 0x171c42c84150f4a 0x171443185bf10d2)) (q (w 0x99c05b4173815e 0x1f4a654c70b194f 0x211439c8bd316f6 0xd041a5835b087a) (w 0x1b5430e87bf09e2 0x216401d88e50cae 0x128c2c384c70b8e 0x171443185bf10d2))) (q (q (w 0x13f2655c173015e 0x2e1440444fd81a6 0x1b8432884fd195b 0x155421d87ef09e2) (w 0x131c2e388591956 0x218c2df88690946 0x32ae0b980af0b8a 0x23b41a883871399)) (q (w 0x2dc13785df0e3a 0x239436a870b08be 0x117e2518587098e 0x1c76422834117a5) (w 0x128c2528b9109dd 0x1f4c0df873912fa 0x117c21d84a58366 0x5cc20b8cab12fa)))) (q (q (q (w 0x216401d855b1042 0x131c2df88690b8e 0x1f5405785c510c6 0x164420a8b04815f) (w 0x10ee546825882e7 0x31dc3ad445f91be 0x264c11e8123159e 0x217c41188e9044a)) (q (w 0x2e462e38867015e 0x1054655c52b095d 0x32be2c485c710ce 0x72c657852710c9) (w 0x192431c899d0876 0x218420a8b910c8e 0x2e4640482670b12 0x2674321c643092d))) (q (q (w 0x58424f4caf8c92 0x2cd411b85d902ce 0x99c5c88caf11d2 0x1e9442d88090b12) (w 0x10643528861082a 0x219c2e48863015e 0x4245474b918b8e 0x117a657c455151f)) (q (w 0x5ca22fc861082a 0x2bb20b9c8610b8a 0x14c418e4aed878e 0x10142cf859d0622) (w 0x2084300897d15da 0x162442c803b10b6 0x784311460184ce 0x187c2ec87ef025e)))))) (q (q (q (q (q (w 0x53c0c781510976 0x14cc29181cb04b2 0x16243d2885b0a52 0x32ac43284af04ce) (w 0x219c2e584db0c02 0x23944ce895d02e6 0x192432786290c72 0x21842c884150c8e)) (q (w 0x106434b86a50d46 0x99c2c4803b015e 0x2e4442c8c9502e7 0x188c0af84988c03) (w 0x166c09786978942 0x734294853f18f2 0x144c43286270a46 0x1714431843b0396))) (q (q (w 0x10543d2885b0ab6 0x2bc20c865b10c2 0x267432386390b12 0x125a63cc7d30c92) (w 0x172c495894f09f2 0x217c20a87d318f2 0x13e64308591015e 0x144c2858a3b04b1)) (q (w 0x191c31c8589082a 0x1262289c649133a 0x11542508109153a 0x148429485770b36) (w 0x188a51dc5b10b12 0x54425d8ca3025e 0x72c0f08259029e 0x1e9442d85290a46)))) (q (q (q (w 0x12bc2c48861082a 0x28ec43385cb1256 0x267427c851310ca 0x191c32488db0c72) (w 0x21842c8885f082a 0x13e64048589015e 0x325251dcae30321 0x2024133860109f2)) (q (w 0x88227ccb9110b2 0x1e4a300c127012e 0xb2c651823716ba 0x218c43381b9037a) (w 0x216c0b985c90b8e 0x2bc20c86a50f4a 0x234c324899d09f2 0xe120b9c8090c96))) (q (q (w 0xa340f981e9146e 0x216443182cb12fa 0x216c2e385c50076 0x7a613385890f4a) (w 0x11540e5892f0fdd 0x178408d843b04d2 0x53c0af87050c46 0x128427484990ae2)) (q (w 0x2bc430885f082a 0x79c43187d30b12 0x10ec0e687ee84d3 0x1c5c22d85e1129e) (w 0x8dc13487931402 0x2cd40dc82cb1946 0x10543d2885b10c6 0x99c2c4886110be))))) (q (q (q (q (w 0x13e40b981e910ce 0x1f4c05784190d4a 0x2b3c60e845884d3 0xa3411289930246) (w 0x9a42e4885912fa 0x217c20a88230fa6 0x13e40b981e904ce 0x9a605784190d4a)) (q (w 0x17241c2c97d10b1 0x1f2443187910877 0x219c13487938366 0x1a943d2885b03d2) (w 0x13e405784190ca6 0x117a0b9c80902e6 0x219432386390b52 0x5cc13388610a26))) (q (q (w 0x9a628486de83d3 0x89c3f786270246 0x79c4be828d044a 0x218c0d982cb0fa6) (w 0x156c2e385c510b2 0x79e42f87a510b6 0x11640d1802712ad 0x2bc42f84150246)) (q (w 0x117c3c987d288bf 0x7a40f388671256 0x69c0b9880904ce 0x1a94329865b09f2) (w 0x2bc3d2885b0832 0x218c26288e482e7 0x79e2e385c50076 0x120412c8c9d0b35)))) (q (q (q (w 0x161c2c884150916 0x313405b886283d3 0x18e413381e911ca 0x79c4338649133a) (w 0x7a60b985870c8e 0x166c29585331775 0x161c25181b9037a 0x14a42908c288903)) (q (w 0x144e0928b2089f3 0x32a20f4c1e91011 0x5ca313c58703ce 0x2b2c3e9465b994e) (w 0x116c22a894f0212 0x1c4c30e89df09e2 0x189c4c9865b0e2e 0x2bc42f841511d2))) (q (q (w 0x5cc25184c503d2 0x79c38580b68cb7 0x2b340cf47138b0e 0xb2c3524793981a) (w 0x2e3c30f841b039a 0x42409187ef1326 0x120438b86330f26 0x6cc3e9871310ce)) (q (w 0x216c431865b034e 0x2bc42f84150f4a 0x2024133817308fe 0x117c4c9828c8903) (w 0x194c3e487d312fa 0x216c29585330836 0x69c43380af0f4a 0x89461d89928cb7)))))))) (q (q (q (q (q (q (q (w 0x1672389c97d051a 0x325432d81730b0e 0x12042e285c910b2 0x196e0f4880904ce) (w 0x1f4c12c81cb0e25 0x178447284d10916 0x216432d87170e16 0x12042e48c4d0b8a)) (q (w 0x2bc42f880904ce 0x7a60f481730b0e 0x120610880851835 0x101221cc439159d) (w 0x45a245c0310e3a 0x45e0c881930026 0x192223ac4751425 0x25f4147865b980e))) (q (q (w 0x51c3c9471d82e6 0x24ac4a78123181a 0x142c0f98bba925f 0x1c544ae848a83e7) (w 0x196c14681f30b36 0x6e40df81bd0e72 0x171c42c897d0e3a 0x10543d2885b125e)) (q (w 0x161c23f80af10be 0x218c25181e90b66 0x7ce404826702e6 0x55c13385e51951) (w 0x20240f987d302e6 0xd2c24241f390c6 0x140422f44858682 0x2bc42f8415129e)))) (q (q (q (w 0x176438b84a888bf 0x8942af823b04fe 0x16c42c38c911322 0x962285c15704ce) (w 0x14cc29381cb06e2 0x99c0ab850b0f92 0x161c20a87a510b6 0x106c32986a502e6)) (q (w 0x219422f87d3015e 0x171449588670a8a 0x5ce40481f303d2 0x30340a381490871) (w 0x217c20a894f0246 0x7a62df85c1015e 0x31ea0f9c4df0809 0x117e31c837183ae))) (q (q (w 0x2194285c5a30a41 0x7a43f7841508be 0x188a2d1c17310d2 0x7345a785d902ce) (w 0x42408d861f0396 0x219422d846908aa 0x168c2d5858d0886 0x10543d2885b1042)) (q (w 0x219c2e0886310be 0x2bc20c86a50fde 0x264c14886470c52 0x21644be85bf03d2) (w 0x168e0b988690b86 0x4241e08b8f0a6d 0x11a460685750ae2 0x98c13085d9025e))))) (q (q (q (q (w 0x192c31488d30b46 0x1e9442d82910c8e 0x1704431885f082a 0x170c42c897d10ce) (w 0x16fc0f489930fde 0x1bb4352817310d2 0x168e05784190d3a 0x83c2f2c0170229)) (q (w 0xa3432386290c3e 0x6f41658261039a 0x1064352860b0b46 0x218c05787a510b6) (w 0x25f40c188670b82 0x264c3f785c310b2 0x5cc43485bf03d2 0xb2c5c78bac8b47))) (q (q (w 0xa343c982610212 0x29743168647034e 0x13142c7896f11ca 0x1fbc4c985a308fe) (w 0x1e9442d897d03d2 0xec057885f082a 0x170443185c310b2 0x5cc43485bf10ce)) (q (w 0x105465745a39012 0x218c26580af10be 0x5442ec469d8b82 0x8dc117823b022e) (w 0x239434e845b0886 0x1e9442d882111b6 0x219c2e188590076 0x132c0d988090b7e)))) (q (q (q (w 0x170443185a30fa6 0x182c430817310d2 0x110e05784190d4a 0x21642218647167d) (w 0x168c3e981b30b86 0x5cc43485c110c6 0x1b541ff8bce8887 0x185c46d88d30c8e)) (q (w 0x31fc08482530322 0x4bc11d8469181a 0x110c13182610bb2 0x1e9442d84190d4a) (w 0x2164057885f082a 0x20242df88670b86 0x168c3e984cb0366 0x5cc43485c110c6))) (q (q (w 0xd2c19d88448887 0x115422d8bcf0682 0x24c40c880450212 0x239432b86d50c3a) (w 0x132c221858f02ae 0x20242d187d30366 0xec057885f082a 0x170443185c310b2)) (q (w 0x3032221c17310d2 0x15ba2d1c109025e 0x185e4b583c10a5a 0x187c10786050bc9) (w 0x217c20a8b328d3b 0x219c221854510ca 0x2bc0b988690b7e 0x98c13089268e3b)))))) (q (q (q (q (q (w 0x1e4e0d9828f121e 0x55c0c885a3022d 0x191c46d871d10c2 0x1e9442d88090f26) (w 0x6cc2d8885f082a 0x218c49581e90fa6 0x106c352860b0b82 0x152c4be80af0a8a)) (q (w 0x21642df88670886 0x2be0b988690b86 0x5ce22a81431819 0x17620f4c8df10c9) (w 0x315a114c2310452 0x2ba221c45508b6 0x15fc60f40af8faa 0x21144a781230a26))) (q (q (w 0x208c26384c910be 0x1c7609184428b47 0x14fc10e81190c45 0x9640e585230af6) (w 0x21a42c4814f02be 0x2d7c2bdc49f0b7e 0x277c2d1871d10be 0xa3c323864d0c72)) (q (w 0x21a401d8c991012 0x171c42c897d0b7e 0x1c7632d8b848b47 0x218440488df84ce) (w 0x2164434897d0b46 0x3b22d1c5c70b7e 0x5240a1821d004e 0x253c0918459181a)))) (q (q (q (w 0x13c461489c28287 0x248424b84a10b2a 0x217c22e84c71932 0x219c41184db0286) (w 0x12c22cac5910b46 0x13c443286d7133a 0x165443084a30db2 0x217c22e84c70b22)) (q (w 0x219c41184db0286 0x42452345958b46 0xa442248225047a 0x1b8436a8651118a) (w 0x24940578afd09e2 0x21644be886708ba 0x217c26388690b86 0x208c26d85a30286))) (q (q (w 0x1b6424488608db3 0x170c01d88590ad6 0x217c263859510d2 0x136c41185a30286) (w 0x16fc26d8b048ad7 0x16fc46f88688b2b 0x165443088090b47 0x16562e3885912fa)) (q (w 0x19244ce84f90b39 0x219c64c89210516 0x2bea36cc5910b2a 0x237e251858704ce) (w 0x202232dc65b0515 0xec0f9492191be 0x2bf443049278b86 0x148422f886492d7))))) (q (q (q (q (w 0x2f1a22fc5710a52 0x11540848b8f03d2 0x217c314845f08b6 0x117e132877c83d3) (w 0x192c469864703d2 0x131c2d5897d0522 0x7a62e188591012 0x25ac0f4848509e5)) (q (w 0x25f4148864d13be 0x7a643485c310b2 0x7a4262848914b9 0x170c01d885912fa) (w 0x264c49586d910d2 0x15ac3f7859510ce 0x132c524880883d3 0x21644be803b0fa6))) (q (q (w 0x115442f456b8b8e 0x1656084845b0882 0xd2c0ca8b631089 0x13c427985950682) (w 0x191c32688db13be 0x15ac57e8cad0996 0x1f4c2e3885912fa 0x217c54784428ad7)) (q (w 0x19344ef84439926 0x165643387d30996 0x16442cd825b1851 0x2a3413f425b8b12) (w 0x132c2c4825b0e2e 0x89457e863910ce 0x2bf42ca88090516 0x96e2b587d311b6)))) (q (q (q (w 0x13c413fc5690b35 0x125c36cc4a10b2b 0x191c36a870b0516 0x219c3e984cb04b6) (w 0x96e64c856b11f6 0x25ae2b1855f153d 0x136c2b5825b0b95 0x118a12dc59103d2)) (q (w 0x148443281d7151a 0x1c2c40484af0a52 0x1fbc3e984cb11ca 0x14822b5c8fb0076) (w 0x132c46d8caf0aee 0x155442f8c810fa6 0x15de3f785c70ad6 0x1c2c257caf1095d))) (q (q (w 0x23ec2b58c810aee 0x218464c85c70fde 0x13d4177872c8ad7 0x32bc22d85710aea) (w 0x644088810b10be 0x20842508499029e 0x1fbc3e984cb0f4a 0x19344ef864b11a6)) (q (w 0x132c32689df0886 0x110e46d850d0fa6 0x172c22186470a19 0x15ac43389931256) (w 0x7a426d886104b6 0x321c404425b8b22 0x161c13f865a8887 0x9fe2788c990946))))))) (q (q (q (q (q (q (w 0x2022286c0af0885 0x32a4404456b8c4e 0x96c28689e90aef 0x125a12dc1e90fa6) (w 0x96c434850d8b4a 0x181408b45a590c2 0x303409786278ba2 0x32440c884a70212)) (q (w 0x132c26d8157142e 0x20242a389e911b6 0x80424488e5124a 0x132c05787a510b6) (w 0x219c2e1803b0fa6 0x444224412f8b7e 0x239232dc85f08ba 0x4bc49584898912))) (q (q (w 0xec0f487d30996 0x96c43485bf0b86 0x124c32f412f8b4a 0x124e265858f0f26) (w 0x1e9442d88211012 0x16fc433897d0076 0x170c42c835706a2 0x270e2b284028f27)) (q (w 0x25f448789370f26 0x170c42c803b0996 0x1a3432385bf10ce 0x96c43485a5025e) (w 0x7ca097c1e90fa6 0x193c4ae81e98b6e 0x19244ce859f170a 0x202413381f3970a)))) (q (q (q (w 0x166a12dc97d0b56 0x192c4ce88d315f2 0x874112828b0c92 0x219c61485190396) (w 0x99c12d88590b8e 0x16ac4fb80af10d2 0x2194263885f0246 0x31dc567425b9012)) (q (w 0x19442d2c291044a 0x137c3e881e90d32 0x48c42c897d1046 0x3ba0f4c4c710be) (w 0x13dc22d89c505ba 0xcaa3c9c64d13be 0x1692195c34106b6 0x7a419587d10f26))) (q (q (w 0x170c2df885912fa 0x211420f812304b6 0x208c26384c910be 0x23ec47241e990c2) (w 0xa2a12dc5c70076 0x72c10e822512ca 0x48c4328c290a32 0x99c2c480af083e)) (q (w 0x289c422432b90d2 0xc9615f8341064a 0x19442d2ca4f0515 0x42419284f50dc2) (w 0x217c22e84470892 0x162413388e50656 0x219c4fb88c5015e 0x96e404886904b6))))) (q (q (q (q (w 0xd041a583371089 0x8ec13181128657 0x1944148828f046e 0x6c19584f50dc2) (w 0x11742238449057e 0x1634432841f10be 0x25f405787a510b6 0x216443388e51012)) (q (w 0x96c2e185bf0076 0x2184462820103d2 0x26742cf41138fa6 0x21644be81f283d3) (w 0x146461488670b8e 0x16ac057826703ae 0x27dc404886910ca 0x131c42f841f0fde))) (q (q (w 0x159c27b41f3825e 0xf2c047425b880e 0x138c32f85750bda 0x14b412d835106ae) (w 0x147428c801700fe 0x75c6248b8f124e 0x18a4057885b1042 0x21642db85ab13ee)) (q (w 0x20242df88670b86 0x193c46989df12ba 0x25f4148864b0c9a 0x170c2df88591326) (w 0x217c20f886503e6 0x44c3f78861098e 0x30a45494017825e 0x23e434858910ca)))) (q (q (q (w 0x1174223832509e9 0x277c047841f10be 0x219c4c988e90c9a 0x1624472803b0b8e) (w 0x27dc462812f015e 0x7ce40488690fde 0x107c27a845d10bd 0x20242c68865090a)) (q (w 0x170c42c85bf10ce 0x25f4148864d13be 0xec42c899311ca 0x5c0f985c30b7e) (w 0x218409787d30226 0x19244ce89a6802f 0x8f44a4821e8227 0x72c089828b044a))) (q (q (w 0x2bc4328c290a32 0xec2e3886713ee 0x21a413384cb11ca 0xba4396859c8227) (w 0x26744ef8c93179e 0x1e9441086490c9a 0xec2e3886708ba 0x1124084810d0b4a)) (q (w 0x107c42f845d088e 0x231405782670226 0xec2e3886710d2 0x23ec40484cb11ca) (w 0x23c404410d90d2 0xec2e38867015e 0x7ce20f865a8227 0xec2e388670226)))))) (q (q (q (q (q (w 0x27dc46280af11ca 0x4bc08687ef0996 0x2022086c86911f6 0x882089c8650b1a) (w 0xa44112825b8126 0x1f445e786e10ca2 0xafc42c897d0656 0x117422384490212)) (q (w 0x2bc089841f10be 0x16fc4338861118a 0x132c2e1803b11ca 0x1fbc0f9811285d3) (w 0xec43388e505d2 0x132c08685c30b7e 0x231409780af002e 0x25845c2401790c2))) (q (q (w 0x25f42428809021b 0x151443385c710b2 0x44e3e985b310ca 0x10120f9c15f1895) (w 0x2e14327895d0b66 0x24942e3885912fa 0x21642428861083e 0x218420f89250b8e)) (q (w 0x44e3e981131012 0x1554640841f10bd 0x21644be810c85d3 0x1ce2086c8670b8e) (w 0xd2c1ad884515b6 0x16cc08683258682 0x151443385c710b2 0x642086c80910ca)))) (q (q (q (w 0x13cc22084a117e6 0x16c443088db13f6 0xc945c2864d13be 0x21644be885f0226) (w 0x43420f89250b8e 0x2192086c80910c2 0x219c4928545083e 0x43443485bf0227)) (q (w 0x5e0978861002e 0x1f4a086c093159d 0x8f43ad810d0886 0x219c49082251326) (w 0x27a4057858703ce 0x4bc00b847f0da6 0xc9602989ea83cf 0x21a42e1803b0911))) (q (q (w 0x79e00b84c503ce 0x157c42c85c710cd 0xa3c474859b12fa 0x1b8436b8651133a) (w 0x16a425182670f7e 0x13d42b084068657 0x193432789df12ba 0x159422844418b66)) (q (w 0x25f422082910ac6 0x170c2df885910ce 0x16cc262832b10d2 0x13144b588de8657) (w 0x110613384a30b52 0x219c2e383850b45 0x16438d44438882 0x1ce41a588450246))))) (q (q (q (q (w 0x2d8c498445186b6 0xd2c42284510fa6 0x170c2df88591256 0xcac1a0844310d2) (w 0x1b4c0f3847f1012 0x4bc46d801708fe 0x18040918c1e802f 0x131c265885f0fa6)) (q (w 0xde443241e79046 0xb92195c869083e 0x216c4108b6905ce 0x171c43388230f4a) (w 0x21141a48b688887 0x117427a83410886 0x1d6c0f3832b10be 0x171c4338993047a))) (q (q (w 0x4bc3d2885b1042 0x99c2c4870b0daa 0x5c32388e9044a 0x191c5c2838510d2) (w 0x21844048869002e 0x8f40f3875a8657 0x25f414882251326 0x170c42c80170c8e)) (q (w 0x23b20f3c5bf10ce 0x7bc11d86170ada 0x24dc147829106ae 0x216c410858d12fa) (w 0x1be436a86470f4a 0xa3c13184b2870b 0x264c11b823b09fa 0x13d4278835107fe)))) (q (q (q (w 0x219420f885f08ba 0x4bc3d2885b070a 0x5c37c86d50c8e 0x170c42c803b0b22) (w 0xcac0f385bf10ce 0x21620f3c80910c2 0x44c2e385bf194a 0x191c097886103ce)) (q (w 0x15ac43441e7802e 0x128c13f432b8b7e 0x5c38586d510d2 0x79c1958867098a) (w 0x124c22887d284ff 0xa441a883571326 0x2084404897d126e 0x5c32387a510b6))) (q (q (w 0x4bc23f86d3098a 0xec0f3832b10ce 0x4be13f85c310b2 0x9fe2df857710d1) (w 0xa42195c4411011 0x170c42c897d1386 0x9fc433832b10d2 0x1a340f3812f0b66)) (q (w 0x255a00bc0170c8e 0x1640d1812f824a 0x131c264885f108a 0x1f4c0df8739034e) (w 0x2e1a0f3c0170366 0x21a401d858904ce 0x171c42c897d0b7e 0x9fe40481e7002e))))))))) (q (q (q (q (q (q (q (q (w 0x178c4fb84e911f9 0x2bc3f78993011e 0x219c614886510d2 0x219c57e8a00811f) (w 0x3052195c8690b12 0xcae1958385844a 0x23c0a1885f08ba 0x6cc3e988231852)) (q (w 0x99c26d8867002e 0x72c34e43ff90d2 0x14a429985230ba2 0x1106469862d0ae2) (w 0x166c12e84a11675 0x110431e871109f2 0x99c2c487a510b6 0x1fbc21b88691012))) (q (q (w 0x1c5c31984808883 0x115408484f90b36 0x264c220845b09d2 0x6e441181430fde) (w 0x1ce40d987d3037a 0x172c4338017037e 0x21a4133858909b6 0x1122220c80907fe)) (q (w 0x23dc221c44717f6 0x72c3028c7b0c7e 0x14a429985230ba2 0x110a228c45d0b12) (w 0x1144195444388ba 0x208c3d2885b0402 0x1f4c0de81b9015e 0x21a413380170366)))) (q (q (q (w 0x117443081e707fe 0x255a195c27f10ce 0x9721ffc1a300a2 0x1c1424c85e1029e) (w 0x13e450085710942 0x217c22e832b1326 0x9fc43388610882 0x21a440482670b12)) (q (w 0x110602a81a28657 0xc5c544518246 0x1ac42f087db03ba 0x174430786050886) (w 0x1ce43e981a70bf6 0x79c1338589037e 0x6cc0de827f10ce 0x1e9405780170372))) (q (q (w 0x319412e400390b6 0x178446284490212 0x14cc2b887050df2 0x1f4c0d380af0006) (w 0x16240f380170366 0x9fc433845d04ce 0x217c2118509070a 0x69c411820108a2)) (q (w 0x6fc39c81b30fa6 0xcac4348809002e 0x15d41758b688007 0x19444ce88d3088e) (w 0x195c577896f11ee 0x11741338589165a 0x4245378844870b 0x2bc22384490586))))) (q (q (q (q (w 0xcbc42242c388ba 0x684020803d00b2 0x29b40a7815b05d6 0x178433886f904ba) (w 0xb0c35886af118a 0x16240d384eb0e5a 0x6e429985fb0c1e 0x79c1c28267037a)) (q (w 0x1e94057827f10ce 0x6fc39c882110b6 0x10600b81b30fa6 0x2bc22481090881) (w 0x7a4354415b88ba 0x1f4c0d3804102b6 0x16240df87390366 0x23c20f885f04ce))) (q (q (w 0xc4c9832b10c2 0x219c0f388691012 0x56a020c01704fe 0x1042b886f9118a) (w 0x23c20f885f08ba 0x202419580031326 0x1ce40d987d3034e 0x219c4308017037e)) (q (w 0x452001c1e704fe 0xec4b040418c0a 0x23e2e1885912fa 0x1214047845f0519) (w 0x136c41181431326 0x170c42c897d04fe 0x5c0d987d30006 0x1640188844811f)))) (q (q (q (w 0x23dc22481090346 0x16343d785bd0d1a 0x6fc39c81a7015e 0x21644be803b03ce) (w 0x6cc3e980030b86 0x9fc433845d002e 0x15d4305865482b7 0x2314469895d0886)) (q (w 0x1174323864b0c9e 0x2314302844283d3 0x328413086f90ba2 0x6cc0dc81e9051a) (w 0x101a0f4c45d037a 0x1abc161c95d0caa 0xb2c2e886050886 0x6cc0dc81e9046e))) (q (q (w 0xb2c16141e9837a 0xa3465082610e06 0x12140f4822f12c2 0x56e42f845d02b6) (w 0x1e9442d8821011e 0x79c13f8867015e 0x21644be803b0b22 0x6cc3e980030b86)) (q (w 0x12142ef408f802e 0x5c0d987d312fa 0x56c20f88650b1a 0x1e9442d8821011e) (w 0x9fc4338861015e 0x25f401d859103ce 0x1f4c00185c310b2 0xe40480170366)))))) (q (q (q (q (q (w 0x116424e805905c1 0x166a047c1a30e46 0x1484294853f0d2e 0x46c09187ef1902) (w 0x16fc43485a9011e 0x2020adc649133a 0x53c0af82591896 0xba43f78123033e)) (q (w 0x16a4323863902b6 0x167c27584048103 0x69c097808e82b7 0x6cc3e981bf0e72) (w 0xba421c87ee825f 0x2041468225025e 0x21840df8739034e 0x171c42c897d0006))) (q (q (w 0x99c00b81b30fa6 0x15ea040c5bf10d2 0x255a097c6470c72 0x8940f3cbd70242) (w 0x25f4411812f051a 0x21a413385c710b2 0x7cc5eb412f8b7e 0x25740ad41e9833e)) (q (w 0x16a4324864f133a 0x484077415b8b66 0x27743f7812f03d2 0x208c040885f0aaa) (w 0x21840df8739034e 0x5c0d987d30006 0x44c0a140819012 0xc040892b124a)))) (q (q (q (w 0x1f4c26d882310c2 0x1c32001c0170366 0x99c251858f098a 0x6840a78a4a8103) (w 0x128c133808100aa 0x6cc3e981a7015e 0xc00b81bf0e72 0x6fc24587388103)) (q (w 0x6cc3e9885912fa 0xec488895d002e 0x163c04088690b86 0x2064048003098a) (w 0x25f4133815b0519 0x171c2df885910d2 0x1f4c26d892f015f 0xc23f80170366))) (q (q (w 0x2bc49241138102 0x44e04080170226 0xa94179853513fd 0x181c276812f8de2) (w 0x154411384a50596 0x216443487ef0946 0x156c2e385bf0246 0x216c21b892f011e)) (q (w 0x6e40d384db0f4a 0x1ce40d987d3037a 0xc262847f037e 0xa0c04085b30b52) (w 0x1fba047c0170512 0x23c42f855503ce 0x69c4118113044a 0x6fc39c81b30fa6))))) (q (q (q (q (w 0x5a047c081002e 0xffa057c081015e 0x2f5a089c92b0246 0x4bc303415b8246) (w 0x56c3f782270596 0xa2425184a509da 0x216443482250506 0x156c2e385bf015e)) (q (w 0x1b4c28484370226 0x1e9442d808f084a 0x6f40dc81a71046 0x6fc39c81b30fa6) (w 0xc262847f002e 0x202404085b30b52 0x5e36084908007 0x2062c384c50edd))) (q (q (w 0x269a047c49d155d 0x170443488651852 0x190a057c5c510ce 0x170443482670b12) (w 0x12ba089c00310c6 0x19244ce82670b12 0x25f42e08869170a 0xc43185c910b2)) (q (w 0x14145858956825f 0x255a0adc8631236 0x107c4ea815b15ba 0x19244ce80af025e) (w 0x21a45248267170a 0x21644be8c4d0b82 0x202400188630b92 0x162439585a082b7)))) (q (q (q (w 0x170443485c5189a 0x20240f3c00310c6 0x1f4c20f885f09aa 0x4be404812f02b6) (w 0x2be324899d015d 0x17044348267170a 0x4bc2e4885912fa 0x4be404800310c6)) (q (w 0x79a0adc3411615 0x4bc430885f099a 0x7ce02f871a83d3 0x4bc13fc957024a) (w 0x1f4c422880903d2 0x20240f384d1099e 0x1b2a097c12f10c2 0x1014298831106b2))) (q (q (w 0x19244ce859d0b3e 0x68a0f3c64f12ba 0xb0e02f81e98242 0x79c146899312ae) (w 0x208464b8739036e 0x17144338c4d10b6 0x21a41338589034e 0x172442c897d0b82)) (q (w 0x217a0f3c00310c6 0x79c23f84cd04fe 0x267408941e79012 0x264a089c41f0c92) (w 0x44c146871303c2 0x107c5e684750c46 0x21144ea84cf10c2 0x202413385c503ce))))))) (q (q (q (q (q (q (w 0x21644be85c110d2 0x44e00188630b92 0x255c0f3cc3903d1 0xa34112899303d3) (w 0x313408988e50c8e 0x162409781a70b8a 0x1704434880904ce 0x218c2e4885912fa)) (q (w 0x99c05741138006 0x7a2057c5c110d2 0xa341128993034e 0x99c09785c5015e) (w 0x21644be85c110d2 0x44c00188630b92 0x182429140af9012 0x217c12c841f0396))) (q (q (w 0x134426a818910c2 0x192431c88e5133a 0x99c2c48c4d0c8e 0x1f4c2e088691012) (w 0xc431812f015e 0x62620f8b828227 0x134426a886110be 0x2d9447641e98fa6)) (q (w 0x10ec14688e50e16 0x2164626811303d2 0x16242e288670b92 0x1704434880904ce) (w 0x44e0018863015e 0x21141b6832512ad 0x1ce426a84d710be 0x4bc05787d30362)))) (q (q (q (w 0x2194387800310c6 0x313440482670226 0x171443385c110d2 0x1f7a057c00310c6) (w 0x16744fc87150aca 0x16c38d41138b52 0x157c2ae8346825f 0x21a462681138226)) (q (w 0x172442c897d0b82 0x218c2e28867015e 0x17044348c990006 0xe3ea800310c6) (w 0x107c057c11b11b1 0x128c00b8b2c83d3 0x195a13fc589098a 0x69c47442e98dba))) (q (q (w 0xcbe25c849a8657 0x25ca1a3c6d30a4d 0x2144a14385837e 0x107c39143ff8212) (w 0x10ee1c185388873 0x682220c6050ba1 0x16345284443808a 0x191c31c844784ee)) (q (w 0x117e2c6886488a3 0x96223ac967088d 0x82e13b81910416 0x112422682ed08dd) (w 0x12060d988e888df 0x82e46d86390415 0x23a410282091475 0x162413b820b0c8e))))) (q (q (q (q (w 0x55c4d6420584ce 0x1472104c27709a2 0x1064105c5190876 0x17442ec86530de2) (w 0x121620f853a8877 0x1462244c4a7142d 0x1a8c07984190a5e 0x124e0a881908917)) (q (w 0xf3e2ff8689079d 0x1c720bfc17902fd 0x962252c2670366 0x9dc12e44a782ae) (w 0x8745e480ec895f 0x219225cc123159e 0x52458c44f78a8a 0x13f60f08b4e89f3))) (q (q (w 0xe1c29b452d883e 0x12d2297c5710aea 0x18e425745399672 0x292229fc95b0c8e) (w 0x2ea22aec4cb0366 0x46436f455f8126 0x24c431d8c628acf 0x14ac3c7456b82ae)) (q (w 0x276c44945778f16 0x133c429457b9246 0x8bc3b945a1913e 0x15242a788aa8b47) (w 0xee41a688548b4b 0x23b22f1c403080a 0x68a2f6c4d10b0e 0xa6c1d345ff80be)))) (q (q (q (w 0x17c5e24609852e 0x6ee0dd82908c1f 0x69230bc2c51469 0xee43a3463b80be) (w 0x21422f1c5e30806 0x1d0a31fc4cf098a 0x190e5d287370696 0x195626b84d51099)) (q (w 0x1fda32dc47708ad 0x2aea344c5570aa6 0x1d4234bc22d0112 0x1d8a189ca1d0626) (w 0x4640d1469d899e 0x1b2e0d988ca8d53 0x2f3a36bc10718b5 0x4444c646dd920a))) (q (q (w 0x222236fc55509aa 0x11c50a470d93b2 0x132c428470f8362 0x8bc397471389ae) (w 0xa340d887158e8e 0x6cc588471d851e 0x1cbc55b80308e5f 0x1dbe463844a8eb7)) (q (w 0x186e088861b1919 0x15ba25dc14f0975 0x8823c9c42d0852 0x6541488109044a) (w 0x256c0c3825c8f4b 0x1e3212ec64f0c82 0x114a3e8c7730a96 0x2a3e9c2a1053e)))))) (q (q (q (q (q (w 0x162440a47d5800e 0x289445047db9152 0x216e2a288528fbf 0xa84004829f0251) (w 0x132c0d98a5c8253 0x15440eb8c74918f 0x33406a872891b3 0x169427b886691bf)) (q (w 0x1b4c09380ee89ef 0x26f44c28b5491f7 0x24160888c0291fb 0x246e11783b90ae9) (w 0x185a490c2c50899 0x128c42846178aae 0x168c3c64923909e 0x1fb411788548b47))) (q (q (w 0xc9c1178c24924f 0x24be1dc877c864f 0x1a2442f85550fdd 0x250e00386b68fdf) (w 0x277442f854f112d 0x258613d89b89293 0x1dea4b2c0070d41 0x334561496b819a)) (q (w 0x5e60bc86d692fb 0x26362a8854d0fed 0x26364c68c690ff9 0x31624c9c11117f1) (w 0x227a4d3ca230b1e 0x26b62c588170b1e 0x26e6403858f109d 0x204440a8c331031)))) (q (q (q (w 0x20640ab88a09387 0x20642c788a093ab 0x27762c4881293b7 0x27ee2c785871035) (w 0x27fe3f3858f0ff1 0x280640a81571139 0x2362509ca7d1029 0x10cc24b48d98b1a)) (q (w 0x288c2c487c6944b 0x16342c488ac944f 0x206c2c28816946f 0x152c40c4a37946e) (w 0x152442a4a3b8fce 0x1d442aa8760948f 0x259644289649497 0x2152527c2c51129))) (q (q (w 0x2062528c7590796 0x1cf43ea4a6d8796 0x1f5c0be83d08fab 0x29b6536875287a3) (w 0x29be3b583bb10d1 0x233253ec5490c45 0x100c2028a510696 0x291c42248cd87fa)) (q (w 0x21a42a9889a908b 0x2a3e1dd8760948f 0x2a4e3c685490ef9 0x2a764318549114d) (w 0x20524eec9fb13b9 0x228a54fc89d0b1e 0x224a4eec9fb13ba 0x2b824fdc8110b1e))))) (q (q (q (q (w 0x2ade11083af005a 0x23ba49fc93f0a85 0x151c40c4abb8696 0x28c0774ac39022) (w 0x15142a388969597 0x2b762a688aa959b 0x1d12571c5450e8d 0x229257cc853069a)) (q (w 0x228a57dc8a91442 0xcf257ec81b02ae 0xdfc1854b1197b6 0x2c6621b82d91726) (w 0x2c865bb812717d5 0x2b365668add1131 0x229a56ec43108a5 0x216c42a4afb95f6))) (q (q (w 0x2cce2a6889490b7 0x2ce6426854d10a5 0x3a259dc2d90759 0x27f259fc107000e) (w 0xbe41f249fd91ca 0x27f21f2c3ab075e 0x151c4764b5588ba 0x654222833296bb)) (q (w 0x1b5430e89bd11ca 0x6d426a89730dc2 0xd6c0da8bce888b 0x117436e4b5f88ba) (w 0xd6c3df46dd8a8e 0x2da60da84d896cb 0x127a5b1c34116c5 0x1e0c4a14b8781d6)))) (q (q (q (w 0x2e2e2a3887c9287 0x2e46449855310c1 0x2e963b283bb10c5 0x2eb6394835b0f11) (w 0x2eee44a855310c5 0x2f163c285530ef9 0x2f1e3a983bb1011 0x2f363a583bb0ef9)) (q (w 0x28aa5ebc12701d1 0x2c925fdcbdf024e 0x2840604b25813a 0x151c4504bc19782) (w 0xf961c583e49807 0x301e0508b5b135d 0x86610c89cf01ed 0x30763a3804710a9))) (q (q (w 0x314a021c1810085 0x24c62a4181812a 0x97e13b825e983f 0x96212bc27704ad) (w 0x9dc498425984ee 0x2e3e2a88b8e9263 0x1eba614c3fb1919 0x135c5f247af84ee)) (q (w 0x31262a88c4897cb 0x15aa1fcc3f915d9 0x9ec4f7456b84ee 0x246e2a5891a93df) (w 0x129a30bc4d30c2d 0x16243ee44a78b1e 0x29de2a38a768fbb 0x181a312c4c90c49)))))))) (q (q (q (q (q (q (w 0x9dc48646078852 0x28662a58a18921b 0x812104c58f0411 0x135c39742058b62) (w 0x1b7e14086de8e5f 0x2412387c4d70e1d 0xa04463490589a6 0x14e62158538918f)) (q (w 0x2bfa10cc09d0431 0xa043174aed84ee 0x297613c8a5c8c5f 0x1d6a54dc0e51535) (w 0x9dc174475b8992 0x23c62a388f085d3 0x323a57fc277177d 0x9dc12e4bbf899e))) (q (q (w 0x186e269861a84bb 0x31121fbc3f70bc5 0x151424545e38a92 0x264613d89908917) (w 0x23f2007c0e3001d 0x107c29048fd87f6 0x2c562638b14988b 0x243a624c2771891)) (q (w 0x131c036490f84f6 0x129e13b84a680db 0x25a2482c5531209 0x1554317496984ee) (w 0x1ab606686ac8c5f 0x44a5dfc587177d 0xa0430d41138b6a 0x2d165a28b048c37)))) (q (q (q (w 0x1b5a47ec55311f9 0x117426c417d82fa 0x1b5e084821a89b3 0x1ce639c85490e8d) (w 0x214253eca7d1849 0x26ba612c89517ca 0x312e05080c11872 0x314e40882c5100d)) (q (w 0x1d1462ac58d0e61 0x316e2c6875298af 0x318e3b1858f0ea5 0x3042632cbd91011) (w 0x30a2634c9fd1442 0x307442a8c77869e 0x243263cc7471132 0x1824410490d869e))) (q (q (w 0x31fe33c837c8c13 0x218643083bf0ec5 0x31de3a38c1d18ed 0x202a643c0970435) (w 0x2054408873109b2 0x202a26cc2770b72 0x2142404c8090772 0x323645c889509a6)) (q (w 0x31a64fe8c691841 0x323e42f83bf0ec1 0x324609189cf0971 0x324e44f84cd112d) (w 0x325645184cd1135 0x325e43784d3108d 0x2bea64cc4d310ad 0x131c5aa4afb98d2))))) (q (q (q (q (w 0x21e41dc886896ab 0x204c266881098d3 0x1e142668786993b 0x17ec33283069943) (w 0x19965da877e860f 0x684651c14f095d 0xfa45418ab8994b 0x159e07e8566994f)) (q (w 0x2132654c61d1261 0x326444d4cab899e 0x205426388109933 0x21cc263886e995b) (w 0x288c2c689f4995f 0x32ce2c688109963 0x32d6405858d10e9 0x205265bc045067d))) (q (q (w 0x32ee4528cb98b1a 0x229c43183b910e5 0x32f62c6881890c7 0x117c4044cbf9156) (w 0x117e65a8cbf0772 0x2182660c8091031 0x330e63289db0b1e 0x202c662c58f10e1)) (q (w 0x2c3e15f8b0e998f 0x115a625c2251895 0x131c44c45818b02 0x201460a4cc9914e) (w 0x33361a58c289997 0x1d34667c23d14ed 0x2ef2668c68b0d42 0x34c3a64cd381aa)))) (q (q (q (w 0x335e1fe85ca99ab 0x336635084c70d15 0x30c0498cd30181 0x12de25b800299b7) (w 0x136256ac05515a9 0x1bda26cc731037e 0x2b9c5724cdd80ae 0xd2c540880699bf)) (q (w 0x1d4c11e86f30682 0x1362670c2771022 0xff4670809315aa 0x330226cc2771266) (w 0x9dc1fe83b1176e 0x136466d8bb299c3 0x205413b893319c2 0x26c4ab44d984ee))) (q (q (w 0x184e309828e99c3 0x2f3a671c651121d 0x158c67140398072 0x6cc20380390d32) (w 0x2f3c2ee890e8ac7 0x24dc47285610aca 0xeac00145618366 0x1e8a2b2c3b10772)) (q (w 0x307c005874d15ae 0x2da401c823d0696 0x1a2c0d9845d14ee 0x33843a64b698066) (w 0x307e1dc83cb0aca 0x2da626c88c316d2 0x2da4670c0cd0d6d 0x326c2974b698d42)))))) (q (q (w 0x194446984e49937 0x13962d886990d22 0x101c27384e314c1 0x201a272c5b109ca) (w 0x307c5ae4a618b1a 0x108266cc68b19b2 0x136466c442189ca 0x1634285869e89b3)) (w 0x335c26c80ef0f36 0x136466d8cd489b3 0x4d996d2 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1753174),(2,14499438098204019736582),(3,1026919682631073927),(5,9664774160),(7,24846642993039092099235815724867576661325478240270),(11,128452869835063674763231274),(12,56831109177520624359330127009915977800),(14,1490998),(21,896317493198766215),(24,1585329197751590944),(25,95663820357678),(27,123153557545056),(28,2292169806060729626904584190812192),(29,1835103),(32,14352026281799475060742),(33,1941645),(53,128655277023401),(54,13577348635934797389872),(57,569521335144991680368236626114),(59,6494028621052332064904),(60,132505044328646),(64,309520677302469797786337919024),(71,8523413693231168536719),(83,14429659225),(86,968375636992401550),(87,1121523315976298665),(90,3166841945927421368051857362902655245186498589),(91,1711436585461702716),(93,16174932113),(95,16711868569),(116,13020487814),(117,13020520582),(118,13020586118),(119,1859718),(121,14905419600110310195234),(122,13020504198),(123,13020536966),(124,13020602502),(128,1080963428250878096),(131,107214464712872),(134,1040432681274695833),(137,37783396511004687700820000),(138,10847144907794660253702),(139,50184320141681686332046676450519367720),(148,127006680727726),(149,8929260060206710308998),(150,1035927981128999046),(151,128654605860999),(161,74962256293718161173700783),(169,2170465435547780508135207559380998),(172,78620316352528),(173,13892640849),(174,10994736881380184383498),(176,11678351531),(177,13577348635934797389871),(178,15704899755),(182,2393596706639118028016075976294470),(185,74962256293718159898493070),(188,1026919682966642856),(190,1067478468093370536),(191,15772033197),(192,14429642776),(196,133606435250350),(205,100067437764751),(215,13577348635934796931113),(221,11806195461140087308305),(237,127007485976711),(238,282280554095039643588122443794),(239,14905523218638552064018),(241,12215287987),(242,16241819827),(243,828762948562706567),(244,9187573052624927580329),(248,100063947743286),(249,1053956124003582087),(251,1072091137112929527678898708500),(253,14228545685),(254,16309305526),(258,37783322453789322389086250),(260,35667259705234688779370543),(261,61816606602597945616106508825640992818),(267,12416606359),(268,1040433231030493335),(276,123617129618052973334986786),(293,136351858450599),(299,1414163272303001642),(300,11585104750433446281258),(301,101167352037529),(302,129359563974567723213783055),(303,1414197357163462698),(308,828762948831068275),(318,34760122461037210118594582),(319,309520677302469799986300674090),(337,309521886338924840862033084448),(340,1855517135095595040),(347,1040455772629557383),(352,297137346941367964621597106216),(353,932345739992227975),(357,15089945614031377539106),(358,1085494518219399373),(359,1040432130981970062),(361,936862535436583047),(363,299615645461923308780518637593),(365,968388282986668167),(368,963883583378350214),(369,1035946125620854927),(370,8486466158589753491650),(372,36876591425295225366994986),(378,2474741208495294065993138800574534),(379,127007620407462),(381,1044962121035997319),(382,14564319433),(384,1094503917571219657),(387,2028434101983653380217992707850250),(388,1486246156249423882),(389,127008090284239),(393,136351656902713),(396,12214329372),(398,14942313105852063088706),(399,1135043461781430389),(401,37783433354932895904825376),(402,1040445877024596103),(403,9150404814659709632569),(405,1441249195926708280),(407,132506923409578),(419,133606368133298),(433,8412728724089973891266),(440,11585104780670083227703),(441,517249969382011715488146614414893856129090),(444,1711436585998639164),(445,114363101986887),(446,1522279351851835410),(447,74962256293719262833090758),(450,1657386792259280913),(452,14429577351),(454,2454463750953809599534918059819040),(487,2434136767347830231678982132613144),(488,133606435250349),(490,8412692696941886718105),(494,127008023109721),(495,3481903),(497,792729752825897095),(498,9150593986187909857430),(505,1139536065151434946),(507,106394622638968621897539616),(508,12987052816778052313120),(511,413517614572544475798121668658),(516,12987016787981636993041),(520,37783101309046964621672465),(524,194620672491619),(525,194621209362531),(526,194621209395299),(528,20273181399470013918749950484358299680),(529,16242229475),(530,16242262243),(540,1094503917571088550),(541,276878198174164375577057872769416134793868303904604194),(544,10884029392041627942946),(545,96768768688143),(546,166076572512484074947406682942610411233294),(547,1414193508939948087),(552,1445718706331541559),(559,9150675054829425877081),(561,37783285790006197180842026),(565,13282160193960348811304),(566,13282196230454150496295),(567,59822521210100598451419113466395688998),(569,1044962122311327951),(570,1878064270559109175),(572,1080992019110232232),(573,1117020816129196200),(574,1117024664621220008),(576,11806479219253901197359),(577,940872213290279998657026031659),(578,1139547611231772903),(580,109411956121223638827786285),(581,4505254168279410255556399132841752717999538210),(582,873798944903520425),(585,747749031476071092250808262694),(590,127008760782983),(594,4612194984013112664096),(595,11585037196439035723823),(596,114852565098911132379742253),(599,1414197357230645290),(600,14020088512500852465771),(601,2515288693821595256373964144181282),(602,13429788193594314162220),(603,118759537975382),(604,8523269561548874842287),(605,1085496717980573739),(606,139103993348301),(608,8892375592454766067885),(609,1135039063399170220),(620,614090803521052000414050558046),(622,127007553347785),(635,136355683942519),(636,1040455771153162409),(638,1139544311555612853),(646,16980467938),(648,10268844167),(649,1040455772629491847),(651,309520677302469803284835729470),(653,916113412504594915006008148018),(662,9335147005214604058805),(663,7627107075843421453935468731629620),(666,13724918087124272185396),(667,13724936101522781667380),(668,307042983687456028022492430370),(669,139104933011682),(670,8892357580805304344770),(671,4501275802401587413024),(673,1135043461848514772),(684,123314861355260900778098742),(686,37783285803516996062928928),(687,123707340300430),(688,166077901923038878363905534479973174599712),(689,2454466225926935537653366089179168),(690,82471493050457),(691,1089972277175771305),(693,3947873480190300905486),(699,1135040155125456924),(701,131957100691567),(704,8855477606204808044710),(709,15704481907),(714,517290344743235864994702917160069933506608),(720,1089999766509469807),(721,136351656124444),(722,136355683164247),(734,15643388478538807754814),(742,14351864145614343323654),(743,1035945575932084358),(744,14315123789751604543522),(745,2312442300355490579888528234397714),(746,14942159955973048975366),(747,15089733908562725388294),(748,15089887040847405711394),(749,127243796441494256620191782),(750,3023169),(751,302093036956032015698412159008),(752,3547451),(753,4192710258614144095408718211193115768867061794),(754,10847144907794660253719),(755,3186959),(757,3514641),(758,2535593386648074919166660326055968),(759,3547417),(760,3514653),(761,11806425144171730042905),(764,14499591230488700059682),(765,14647165183078376472610),(766,14794739135668052885538),(767,932341891634348167),(768,1040432681274515591),(769,16309330098),(770,3186983),(771,297137347494716228791800496162),(772,12618536781615085412374),(773,3350823),(774,2150183023526277184971203076702218),(775,1040445325188653191),(777,272365549206813174698617389088),(779,108202661326189092844003375),(780,11179276412701096263742),(781,2089320948200596116642836349575182),(782,3547439),(783,1396182408629731366),(784,1589804757080735776),(785,963869287847886934),(786,108505261742999670383812678),(787,27587070084458534076700648891946116545352124661794),(788,3383607),(790,3449143),(791,272378244514438202784450207766),(792,2810167),(793,3547447),(794,614054529363309102598229131288),(795,3350841),(796,3383611),(797,932341341542989959),(799,131955220668523),(801,1080977169931051089),(802,1097795),(808,3547457),(809,3187043),(810,126457662529583),(811,15938536383718160580670),(812,14647165200672710262850),(813,1121523314097201318),(814,133056142303399),(815,15052993570294320398402),(817,13960339502),(818,1117015863091470364),(820,3023183),(823,1080992019110232231),(824,3514703),(826,127008023109713),(827,9335174022963138322626),(828,3318099),(830,9529729047),(831,106664910250151),(832,3449175),(834,3514711),(836,126456051982423),(837,15436136550),(842,132505043869838),(843,37177678956864890151895065),(845,9187505488733838868674),(846,1053925883138138136),(847,16241442930),(848,16107225200),(851,170161456641868702652890786256291023798334),(852,824255500577480846),(853,309521584070535899066608844832),(854,37782510954694209008238621),(857,13319008618069786681350),(859,1097756),(860,2434166482744992868098160277864488),(862,2535600816102142132265419658395682),(863,3416427),(864,3481963),(869,2474746159650988252648384997220384),(871,15704572010),(872,1876102),(873,15705358563),(875,828762948696719399),(876,517290347014873168546452333244546512527408),(877,126035018231867061119369266),(878,20273181387089707052892361249954070575),(879,36876037950893978760372238),(881,118211392954503),(882,96218677100583),(883,3449203),(887,123153691926624),(889,2454451367624149564049094705676313),(890,122408203798455938494070850),(891,100616052613262),(893,11806461196059500052505),(894,299617157098822184033665351712),(895,36876591438807675395760190),(899,824256598411174023),(900,1026919683100868776),(902,1876082),(903,2914855805465093472273),(905,131955220668463),(906,1116992772810154000),(908,1117024664621359281),(909,128654605861006),(910,792356585258722878209776803872),(911,977398780709625990),(912,11806195462790361382941),(913,127008761258150),(914,14056963983500848717912),(917,11843359199354640121918),(918,2535600817311215543840439949131810),(919,13577312604388260962351),(924,1117010364996706320),(934,10201645080),(935,4464548966682774175769),(941,4169450602749730611232),(951,19608344260406571403115382104710758414),(968,11806479223652149010464),(969,1693419988264460376),(971,12214911030),(973,1097786),(974,279807698323392386409846669344),(975,101167351906343),(977,13825523790),(978,53175245572228330875867989472664879118),(979,14315123807345938333762),(981,15033483360),(983,15237528579321289752635),(985,972895730904776839),(987,14056981996249688064074),(989,15089999657227509891106),(991,13577366650333239574576),(993,16644096120),(995,1135006073687965820),(996,14315123789751940145186),(997,562982392235900960),(999,1441184319908610073),(1000,136351656632348),(1001,15571148995),(1002,810742502202146832),(1003,133606435250346),(1005,138554572234864),(1006,1711436585125765149),(1007,1117021362126258219),(1009,14905419600110645796898),(1010,916113412504594915006008279122),(1015,126458199982199),(1028,1008923972396064826),(1058,1117010369157455950),(1069,1117025762320244814),(1072,8634040080387332194393),(1073,9150666047630171045977),(1112,13429788191944845393964),(1113,13429788191944845434924),(1114,95667176218673),(1115,12322934001327489499206),(1116,126457662546031),(1117,13208400242012188368931),(1118,125358889902274),(1119,13893181582),(1120,100616656593031),(1121,131956831797359),(1122,3383655),(1123,36876702119270466170773536),(1124,9150621011627119288416),(1125,302093036956018487306001711136),(1126,871584749913088801011032375328),(1127,113813211979918),(1128,123707272855606),(1129,3449209),(1130,3088705),(1131,3088753),(1132,4243246584593281146935),(1133,3383599),(1134,12215238719),(1135,9664471073),(1136,2454463750953551331603788172034080),(1137,13872496542763753201752),(1138,15237560108917197619262),(1139,3088695),(1140,1441220604195176496),(1141,2474753588802602672452393478111288),(1142,302093036956032015698949029920),(1143,2474746158743814272605791661309984),(1144,299614738804488115304308080678),(1145,2892091),(1146,8855473062466563088465),(1147,3481959),(1148,34760565381074805980643366),(1149,128658095661223),(1150,562165413883650375342038409035738713178146),(1151,15839617219),(1152,74962256293719262832951494),(1153,3505147117172510949405),(1154,108202698242195238399959087),(1155,8412670175645416308881),(1156,129758144512043),(1157,747749032988717620942231429162),(1158,2535581007247017824929279593553934),(1159,1441214006924009504),(1160,15790962431128484167742),(1161,13892698183),(1162,131948912025659),(1163,113810192146567),(1164,106389641527148872540037137),(1165,13872496536165609562167),(1166,14497276057),(1167,1491007),(1168,886400735498758529248056172582),(1169,8855491110951476633678),(1170,136354878636151),(1171,1117005969499996217),(1172,1094503917571219669),(1173,136353804632183),(1174,136354878374007),(1175,963836847221055516),(1176,11142315338119512449038),(1177,1425471),(1178,911160443089542830409296322608),(1179,68457696234292907224294438300601942048),(1180,1044962120431952007),(1181,1085463729074946190),(1182,123705125642382),(1183,1135043461848514777),(1184,69823804979453883109982342),(1185,98967590600732),(1186,8486322025257252274310),(1187,132506252337287),(1188,133056343752823),(1189,8412728725739107090582),(1190,2629947),(1191,1044962122311065775),(1192,139104933011634),(1193,139104396075234),(1194,3121505),(1195,14362394710),(1196,16912531580),(1197,1441184870067208224),(1198,3514721),(1199,2892097),(1200,33247673864889770638049294),(1201,3481935),(1202,1080962878159519856),(1203,3416379),(1204,3579091732649050767389),(1205,113256207859745),(1206,127008023118031),(1207,15495814525949131341886),(1208,97020355587019775701991438),(1209,13577312602188029493265),(1210,8486511180284925698087),(1211,1008884938055467054),(1212,13087727702),(1213,954875284611940486),(1214,2474746158743814272591496600748061),(1215,299617157098781634042953924640),(1216,2629943),(1217,124256223543402),(1218,3383639),(1219,3088727),(1220,1135043459901522039),(1221,292183168969494213759305252886),(1222,133056343490679),(1223,130870278536229392593764366),(1224,3947873480190837784623),(1225,7261394826717245441077138673819695),(1226,1040432131183337622),(1227,139103523373250),(1228,9150593984536427307062),(1229,2892119),(1230,3416445),(1231,1117015865104793657),(1232,1117015867252465760),(1233,15235211415),(1234,113811266068650),(1235,1053941280395296891),(1236,136353804116026),(1237,29319919509891470978318368),(1238,16242262139),(1239,118209782136966),(1240,14430003350),(1241,2580791),(1242,272376128340896603614040604704),(1243,1094504467595583658),(1244,128656685883470),(1245,896312544523829383),(1246,3383631),(1247,2892111),(1248,2941271),(1249,931005871798895121906824331320),(1250,1044962120432017583),(1251,16911933499),(1252,15435874365),(1253,16241279037),(1254,297140974714950986839901093940),(1255,15503745190),(1256,886401642488316187993707167782),(1257,11678040110),(1258,1117021358501781547),(1259,8634085096041432768608),(1260,1990885),(1261,136355146326136),(1262,16913350779),(1263,3481969),(1264,131957100232815),(1265,1026944424662982850),(1266,1053965465556877359),(1267,1053965469784858720),(1268,3383659),(1269,1040445877024571527),(1270,1085463728604979342),(1271,1441182670238515217),(1272,272365549059239222108672491534),(1273,11806479189566281744401),(1274,1089970077414260850),(1275,3383667),(1276,37783433390962792502591520),(1277,128658296496230),(1278,2474753588802381284501911199268920),(1279,128655075270710),(1280,1080992560945946667),(1281,36874525164759746404024352),(1282,13893132430),(1283,225993278109537287556041821817481411195216556070158342),(1284,13872496542762679066649),(1285,3416435),(1286,1040455769877831815),(1287,747749033136291575730863915022),(1288,1117021357562339383),(1289,1080943079298834479),(1290,33247673864889770906484750),(1291,13355929156955920621615),(1292,36573843357957120254591001),(1293,2474753586383939272883506078171161),(1294,136349642858551),(1295,69955552203332042044968651021512794150),(1296,309521584070634995852476137528),(1297,98967590600762),(1298,15772459234),(1299,1135006073687965819),(1300,123151745261627),(1301,106664977424550),(1302,96218006077575),(1303,96218006102151),(1304,12655011434997830320184),(1305,13960339617),(1306,886400735498758529246915125295),(1307,16913416315),(1308,113810192121991),(1309,136351656632378),(1310,28714054498908068703895574),(1311,11806461176817576706080),(1312,113643491687327865483493432),(1313,136352528539703),(1314,916112505662629218849355423799),(1315,1135033564296872055),(1316,37783285790006197180825632),(1317,1035927980054863896),(1318,96218677321870),(1319,8855473044873370263623),(1320,9150512885652569923662),(1321,106664440488106),(1322,213862662881379),(1323,106664776032399),(1324,873795096478572710),(1325,1085474174569652390),(1326,36876702105759667288670240),(1327,9298248997517256466510),(1328,113257952993358),(1329,1026944424126046402),(1330,13892706350),(1331,13873000948671133188152),(1332,131953073455153),(1333,131951059410991),(1334,1116976276981882938),(1335,9298122867041077305433),(1336,127006881423399),(1337,972895730905194646),(1338,14429773959),(1339,36574175471422334782791712),(1340,3449191),(1341,127008023109774),(1342,9150548929847785488503),(1343,125358755643542),(1344,13960339631),(1345,8412728726839155589314),(1346,118211392749703),(1347,125359426699458),(1348,14430052502),(1349,118761685901513),(1350,15772434475),(1351,8486186877131357364311),(1352,13893132439),(1353,136353804115996),(1354,123708951281809),(1355,13893157039),(1356,8486326530506415587462),(1357,2028404386284037923462673126735878),(1358,1117024663345487984),(1359,131957099815024),(1360,125908444364895),(1361,117661569695839),(1362,117661570195551),(1363,1053959974374162527),(1364,963883579619401744),(1365,963883581632667694),(1366,1080981572138434655),(1367,8523413693231168536710),(1368,1094503917571063974),(1369,127000640020519),(1370,2474746158743703448004168880832550),(1371,8486470661088325591190),(1372,8486475169637231820994),(1373,20273120539860895876520164922873069600),(1374,1400653572731174944),(1375,923334690366144648),(1376,36874525164759746269757472),(1377,136354877857850),(1378,11806479191216153165853),(1379,13356005721448725102666),(1380,127008023109807),(1381,124808999657623),(1382,136355684073591),(1383,1040432681274695830),(1384,11806425148020893278240),(1385,127008023109782),(1386,96217536315537),(1387,113809722359953),(1388,13577348635934931648553),(1389,13960339601),(1390,127008962789574),(1391,118208238567559),(1392,1035946125620854918),(1393,1116971880411979792),(1394,106664373108870),(1395,13893132463),(1396,1441184319573041169),(1397,1085494518957400233),(1398,36876591425295225299812394),(1399,15348240573359454928958),(1400,16309305461),(1401,15200680133768086650940),(1402,127008022642823),(1403,1950092727538876448),(1404,8929151952371149709393),(1405,23021416409799551443575869436910800848680852635704),(1406,1135035757279698987),(1407,292187098679415749756129116189),(1408,13023964300080983572509),(1409,2474746158743703448008567464280086),(1410,138554573152482),(1411,14497276039),(1412,302093036956032015698949029913),(1413,13960339591),(1414,14430101639),(1415,14429134919),(1416,74962256302714915336290446),(1417,1135039063265132748),(1418,13208413754460270772294),(1419,824256049930616982),(1420,9150666051479267893455),(1421,1121523315976364201),(1422,1121529913046130869),(1423,1094503917638443174),(1424,1089998115698819158),(1425,2271889873848535090615370251567138),(1426,100616052547719),(1427,100616052523143),(1428,8265082711149895884847),(1429,2535581007851665260734022372622370),(1430,15643401989337689866299),(1431,279807698175818433819901820960),(1432,13893157009),(1433,1080990362393010288),(1434,11806479223655571611689),(1435,2744641),(1436,1089997567486255182),(1437,1040450275608486038),(1438,11806353090426855424025),(1439,1026919682631073959),(1440,14020088513050675388523),(1441,15503843463),(1442,138554237534413),(1443,1040450275608019079),(1444,14020088513051010891861),(1445,113811735707783),(1446,1008920128266698848),(1447,1139544311555596466),(1448,556757449782777159774275282973507859963922),(1449,6937420967582946161722907503001670),(1450,2474753588802491960462753829208120),(1451,127007553347719),(1452,6775141881294957445108094821040198),(1453,127008022913159),(1454,2474753586384271359330423524540448),(1455,111225640025575111036100625),(1456,3724374190010358695429007099075661467423916098),(1457,13892198415),(1458,111225787599529899735777297),(1459,11806425148020893351977),(1461,13577366650333038239821),(1462,127008090284167),(1463,118761685827719),(1464,302093943871829718097587798078),(1465,309517654397566396361548759069),(1466,8560329705972183711912),(1467,133053189243030),(1468,133056410607751),(1469,747778655508437123319002947622),(1470,1040450275608289415),(1471,1585320400987529296),(1472,11806479191216354689056),(1473,15772434606),(1474,1441220604195110944),(1475,129207784456326),(1476,2474746160557867156877481502982206),(1477,126459206115447),(1478,1040455773166624934),(1479,11437499272096421175334),(1480,1053968771004162154),(1481,125908511481958),(1482,113809185431598),(1483,14430027799),(1484,1121524412602171542),(1485,13892116495),(1486,97020650734929353638297638),(1487,113254932652091),(1488,968374537145409671),(1489,96218878623886),(1490,8855401009271242760281),(1491,12416393279),(1492,123705327009934),(1493,14429921343),(1494,1080943081916342300),(1495,1097791),(1496,14429905030),(1497,83569393745953),(1498,1116976276981882908),(1499,14497276087),(1500,299615645461932319828600889361),(1501,1080990368768385136),(1502,11745222672),(1503,2535593388461832583465130476830737),(1504,118209782218897),(1505,8486321992267675230262),(1506,126458199466012),(1507,963853889651286074),(1508,96768768532615),(1509,8855364996965891448886),(1510,963853889651286044),(1511,13577312602188096602159),(1512,15053101674829869383732),(1513,114363102257297),(1514,123708951093393),(1515,127006613627047),(1516,1116976276444995642),(1517,1117024664621293736),(1518,1116976279464910935),(1519,106664977424518),(1520,767558489956276409755230191635),(1521,1117015863091470423),(1522,100949106403997718168330257),(1523,1117015867252736089),(1524,7896134288640320413774),(1525,100615381368918),(1526,8929233021562488823895),(1527,2089328376143321542761969745133590),(1528,96218475708494),(1529,15839617067),(1530,1089971726882881671),(1531,91819959500935),(1532,886400735683257500131486654502),(1533,127006613635255),(1534,9298086833846011830353),(1535,927820694585745436),(1536,1121496924677357718),(1537,1117021358435156071),(1538,9298194954321929101383),(1539,15503909047),(1540,37783101309056311812915232),(1541,1035946125621125254),(1542,9150666051479267508390),(1543,2454451367623817491130021256298518),(1544,9298276032309361516649),(1545,108203325476538536287526950),(1546,106664977424559),(1547,873798944769106062),(1548,8265069165717538734161),(1549,123706803404945),(1550,9150512881256066572303),(1551,824232407208829017),(1552,9150675058121249792105),(1553,9150639029324163661929),(1554,6774919088359350094986369808326673),(1555,113811803005103),(1556,12322888959833724805134),(1557,76171477310752275358351477),(1558,124806650757288),(1559,9298249016208954138736),(1560,13960339651),(1561,113643491687329515422146616),(1562,132502896590993),(1563,2292159898610742275262896285294626),(1564,101167351849095),(1565,1040432681274720431),(1566,69823804974949733793865862),(1567,886401642488316187993707397158),(1568,37783396492997436016934972),(1569,1035945575999725768),(1570,134156727967975),(1571,1040449723772100783),(1572,11437499272096421175318),(1573,118209782218809),(1574,1974367),(1575,8633760842366491402264),(1576,10201325592),(1577,1035941169831927866),(1578,79173092532240),(1579,133050571644944),(1580,1053941280395296874),(1581,83571139043352),(1582,927840490828922958),(1583,128658296397871),(1584,11677712430),(1585,128653062004760),(1586,1117010365533331514),(1587,96768767647783),(1588,9298167937122211668057),(1589,1053942371987087403),(1590,40213690508615571774412530790217269280),(1591,1035926881885814886),(1592,9150620988537844391975),(1593,11806195463339513217041),(1594,36876591425295225366994994),(1595,55500299371676765250809424672625123375),(1596,6774938895399978805198602399047727),(1597,1414197357230645298),(1598,968380583989420183),(1599,1824020526885658642),(1600,133055269232695),(1601,96723363782084074471358512),(1602,128656685785135),(1603,6789226075724599992455),(1604,138555110088899),(1605,13825065023),(1606,131956832059503),(1607,8486466127797655748697),(1608,1040432681274704047),(1609,1089999768120082543),(1610,1135035764393869423),(1611,1035951073422860384),(1612,1135033563760001135),(1613,4192708897484716978951161292687259717874360354),(1614,128658296397882),(1615,113811198836886),(1616,128658296397852),(1617,1414224299426283579),(1618,94907170881870344279785531),(1619,69521647356566916585554114),(1620,15975362285431414972430),(1621,1035941171442835558),(1622,131956831281210),(1623,1080990369439408224),(1624,1089970077414260859),(1625,126452092526694),(1626,133055940354144),(1627,13893156879),(1628,131949650665584),(1629,133057014095984),(1630,136347697217651),(1631,136355683197048),(1632,1117015867252219962),(1633,9150639020530688024665),(1634,1053965466362183739),(1635,128657893843040),(1636,1117024664419237999),(1637,101167352111162),(1638,100949475365906288218857486),(1639,36574175471422334178689049),(1640,594280737700024120413256015904),(1641,96216864792609),(1646,932345738918305937),(1647,113811198689414),(1648,8993382433)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2400356 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x32920e4c17f0391 0x13643e144e58bc2 0x142e066878c89b3 0x1cae13d872b13dd) (w 0x2da634584cd0d9d 0x149a0ddc23b0375 0x67a652c0ef01da 0x305a66ac1c50232)) (q (w 0x14ac15140bd817a 0x204426988068547 0x336613284ae99af 0xcda655ccab1125) (w 0x1624629453d8a7a 0x5a40ee4c53980a 0x256413382a282d3 0x77651b879b0d3e))) (q (q (w 0x77266dc8f3095d 0x134c42741dd983e 0x23b2655ccab099a 0x2da44d68acd175e) (w 0x108c0ee8953183e 0x163c3cd41dd89b2 0x162442b4b698d9e 0x17046448ca4975f)) (q (w 0x1c9a0eec4d903ba 0x77260fc0d501a6 0x89436b41dd99c2 0x338e4a68c7a8daf) (w 0x280e2d685bb1405 0x339601d80dd1649 0x129a673c5c70075 0x1c1c5d44ce98396)))) (q (q (q (w 0xb5c50187590396 0x201c42682650192 0xfec0df88550ef6 0xec2e48003155a) (w 0x3394554809d19ce 0x201c064890285af 0x72c00183fb0ef6 0x49c5fd8223044a)) (q (w 0x2aa404e800905ae 0x104c19d42d799ca 0x17451c803b0e0f 0x108a16bc09d05ae) (w 0x240e19f8b8305ba 0x16dc1c9839705e9 0x4840f942f58b5a 0xec5418b068727))) (q (q (w 0x28c5424a398012 0x2fd2676c2d719d7 0x170c01d4cef8146 0xfa44ec8a3899e3) (w 0x4245bb4cf38076 0xe14370861d032a 0x1cf4425845d008e 0x22343ec887d110a)) (q (w 0x33b467385b70b76 0x28c6798cef14d2 0x280a2dbcce505ae 0xfa451c47d9938e) (w 0x313416b803b0b6e 0x289216bc2d716b6 0x253412c45b7885e 0x129e4e384a69407))))) (q (q (q (q (w 0x22bc40c89f3129a 0x3b41a34a258e8e 0x1ada548ca9105ae 0xfac00587d90192) (w 0x3b40d9829f152a 0xec4e9879b0d42 0x1f6616b8a990396 0x1f644e9c06119bd)) (q (w 0x2a8a3ecc2d71522 0x2e0a3ecc7d905ae 0x173c03082d701de 0xb5c55187d905ae) (w 0x2841f4894a8fb3 0xb5c60589d90076 0x2c3c2b747d98fb2 0x1c4446288d3162a))) (q (q (w 0x117420b85b30e16 0x16b418f888d0b32 0x1c4644884a31112 0x21524a5c29f0751) (w 0x932433c86707f6 0x3b45ef82230126 0x3e607c80f501d2 0x117420b82f50e49)) (q (w 0x1a7c29584a30b32 0x255c3e186cf0d16 0xbd62d689590d42 0x108c6788b0505ae) (w 0x171c16b8bb10fb2 0x25c22cccc4d0076 0xdfa392c90f0366 0xa7c480437f95ba)))) (q (q (q (w 0x3bc36880f90556 0xb5c01d85c70da3 0xb5e01d85c90b32 0xea2ccc1b309e1) (w 0xfc41b1440d881a 0x150e369854287e3 0x271c3ecc2751035 0x2766064872692e3)) (q (w 0x72205c40b0075 0x1d7a548c2d7045e 0xc7c4fc80c5123a 0x22443c1852104ea) (w 0xf9c15e842f086a 0xec2d685bb07d2 0x170c205894b1522 0x20fc54343e98076))) (q (q (w 0xfa601d83e9111a 0x215a205c09515a9 0x2a945434a9587f6 0xfa61f4803b1542) (w 0x1ca2550c3bf0eb1 0x1d2a551c0c5019e 0x1c4462c49d993b2 0x2e4c4428b130a42)) (q (w 0x3fc21a81030572 0x17245438105085e 0xfa401d8c310b86 0x1b4c5ab80ee8e23) (w 0x3a407a8c0c954b 0x2d5c0778b5701eb 0x30c4543803a95bb 0x2a045ba4b0f87d2)))))) (q (q (q (q (q (w 0x3fc21783e905ae 0x30c41728b0f0862 0x28e2172c3e90e22 0xaac65282b50562) (w 0x1c460778b8687d3 0x1ada51cc40f0075 0x1e6c1f4869f04fa 0x21404f809518a2)) (q (w 0xf5c1d582d7003a 0x21a213ec2e50076 0xfec3bd43d7952a 0x28bc3d143e98efa) (w 0x3140d98c511556 0x1c5c328828d0516 0x2ab41fd822f016e 0x25c42e48003003a))) (q (q (w 0xb5c01d85bb07d2 0x9f455383d710ce 0x1af42ba4a399472 0x192c4ce88d30b3e) (w 0x2b1429885330c92 0x16ec1df80c512fe 0x10e254ac5ad0b66 0x2c5451e884d0212)) (q (w 0x1a8c1cb8399083a 0x1af418e81bd0aea 0x234c2cf84ab0e5a 0x14c429988c5133a) (w 0x27e432386490c96 0x16b42d985bb158a 0x8bc23f850905ce 0xfec3d0881d1092)))) (q (q (q (w 0x2aa428887a285cf 0x314417380c9072f 0x8bc40e87a1152a 0xc00e8aad07f6) (w 0xec1f489710b92 0xf5c43382e505ae 0x214a16bca3904fa 0x3142173c86507f6)) (q (w 0x31406483fb072e 0x9d454889f90006 0x14ac2d685bb07d2 0xb5c173827d10ce) (w 0xec2e1827d07ae 0xb9e13a80b685af 0xe5e16b84dd05c9 0xe5c17282b30a85))) (q (q (w 0x2c4c58580ee872f 0xb5c17282b1072e 0xe5e01d83eb189a 0xbd21cccb0b0e21) (w 0x108c589833b00ba 0x31341cb8cf115ba 0xaac15882d704fa 0x103401d85c705ca)) (q (w 0x9f615081fc8077 0x276216bcae71705 0x3143ba42e59546 0x132444e42f58ea6) (w 0x8c1d643978c7e 0x9dc5c04023804e 0xfa6069876287af 0x1cea1fdc09f01d9))))) (q (q (q (q (w 0x103660f875d019e 0x4442aa8619032d 0xe5c42744398076 0x15543fd43978c7e) (w 0x151c44a4543912a 0x16ce2aa88008b5b 0x1e322ddc45d0709 0x18664e482650a8e)) (q (w 0x21c231fcc031125 0x133c43843e987d2 0x16b445346a3908e 0x1af65c5888c8b5b) (w 0x2b42396c1b30515 0x2645a3486784f6 0xf8e09283e292e3 0x196a4ecc2df1271))) (q (q (w 0x152c446411b8236 0x28e620a8b828cb7 0x1fea50fc22f143d 0x211a51ec8950222) (w 0x334439496b92d6 0x297c42a4a918f12 0x152c2a888aa94bf 0x1ff42a287fe952b)) (q (w 0x133c4504aa7952a 0x133c4514aa990aa 0xec37e4aab90ae 0xe8601d83a08dfb) (w 0x100a203c03b080d 0xec48c44038076 0x101601d84049233 0xe92200c03b0801)))) (q (q (q (w 0xec1d343a58076 0xe8e01d83a2874f 0xcc249bc03b126d 0xec19943318076) (w 0xcb601d832c8667 0x23b219ac03b0669 0xec4d548ed8076 0x288601d8a209357)) (q (w 0x2c0a379c03b0de5 0xec50d4aad8076 0x239601d88e49437 0x1a9a475c03b11d5) (w 0xec32b46a78076 0x25be01d896e8caf 0x2442568c03b15dd 0xec2de49118076))) (q (q (w 0x2bbe01d8b588b7b 0x2bb2581c03b16a1 0xec5a94aed8076 0x2d4601d8b72961f) (w 0x1eba5a9c03b16c1 0xec3a747af8076 0xce01d80328e9f 0x292200cc03b0031)) (q (w 0xec4774a498076 0x118e01d846291df 0x145a312c03b0c49 0xec47c45178076) (w 0x2d6601d8b8891f3 0x23821c6c03b0719 0xec5dc48e18076 0x2c2601d8b0896c3))))))) (q (q (q (q (q (q (w 0x25a257fc03b15fd 0xec2ef49698076 0x2dc601d8b708bbf 0x31025b9c03b18c1) (w 0xec63a4b758076 0x297601d8a5c9703 0x2cb25c3c03b177d 0xec13f4b2d8076)) (q (w 0x82601d820884ff 0x1572040c03b0101 0xec465455d8076 0x44e01d81129197) (w 0x2ad22f6c03b0bd9 0xec36f4ab58076 0x186e01d861a8dbf 0xba2356c03b0d59))) (q (q (w 0xec46642e98076 0x25f601d897c919b 0x1b2a463c03b118d 0xec46c46cb8076) (w 0x2d7601d8b5c91b3 0x2d5257dc03b15f5 0xec2224b558076 0x27f601d89fc888b)) (q (w 0xe2304c03b0c11 0xec15140398076 0x77601d81dc8547 0x1362395c03b0e55) (w 0xec55d44d98076 0x108601d84209577 0x158a36ec03b0db9 0xec2b045638076)))) (q (q (q (w 0x15860d080328077 0x14825c4c045008e 0x1a141d24b8b8542 0xae016802a9773) (w 0x20425dfc1a30065 0x652601c78504da 0x1f840da803914e2 0x246434c861d00c2)) (q (w 0xd84452874501a2 0x1a6c43a853d0ece 0xec41ec83d307c2 0x16c42da883b1112) (w 0x25b41a082d9152a 0x8044c68a7b008a 0x2634640830b1902 0x2fc64043618402))) (q (q (w 0xf2432f498d952a 0x1a640184a718786 0xd861b08853183f 0x8b4620c3d7102d) (w 0xd84328898d0ece 0xd842df88ac86c3 0x171c43a4361952a 0xd8654a8361189b)) (q (w 0xd84628c0c50f15 0x101a1b0c98d0ece 0x1714452498d92be 0xd8654a836118b3) (w 0x8940d384b90065 0x12e61478867051a 0xeaa54ac3d9176d 0x17244524bb787b6))))) (q (q (q (q (w 0x31d63f081b318c3 0x2842d28b211599 0xd843fe85c709ee 0x16c42da89f08b4b) (w 0x2c86346840493e3 0x28c3d94c8186a2 0x4845d889488f67 0xd843fe8221159e)) (q (w 0x339604e869e99bf 0x337e1b087fd19be 0x2522673c0a30d3d 0x27d41118ce70432) (w 0x1ff466f82470486 0x337c12181e506c2 0xd843fe869f0242 0x8664ae840683cb))) (q (q (w 0x794566812316ed 0x13dc05083610ffa 0x7961b087fd03ca 0x27d61b08ce50ff9) (w 0x64266fc5c11159 0xeac4a44ce58266 0x27d41d54ce793ea 0x26364c689ee99db)) (q (w 0x169443a82670225 0x337c40b85c51156 0x55c5c288b08227 0x16d401d85629163) (w 0x181a2b1c5a90b62 0x339431346078276 0x16d44e589aa99cb 0x22940d985a510ea)))) (q (q (q (w 0x33c60f287e10226 0x13dc1a58b3b10a5 0x16c42da855b0076 0x1f842d288750b52) (w 0x44c45289f503ca 0x33b201dccf10762 0x2fea59dccf10762 0x2cec4328bed0492)) (q (w 0x16941b087fd1076 0xee01d88ab19e2 0x2a140954b3b99ce 0x7944fa83610ffa) (w 0x1e9201dc03b1292 0xa3a1b0c6510c3a 0x101c34c86511396 0x214c1a58b3b0762))) (q (q (w 0x44c45281b30076 0x1f842d288750b6a 0x3343c5403b83ca 0xee2d288750076) (w 0x3cc11382610515 0x43c0a881550baa 0x18740ca81930216 0x1a7a089c2790ca2)) (q (w 0x24434f41e5809e 0x1e9613b88168b4b 0x25263a280c90f15 0x25244fac5110d3d) (w 0x2cee4ce8ad09293 0x25264a48c510ecd 0x314641d8889132d 0x2bb2365c27b0d95)))))) (q (q (q (q (q (w 0x25742014ce782ae 0x243c678c64f19db 0xcca67ac23d19e7 0x26fe1a58407137e) (w 0x219267bc27510cd 0x132c3654cf992da 0x33ee09184588d97 0x2b9267ec1950065)) (q (w 0x57c49d4cff800e 0x11c43e9493b99fe 0x34064a7803288e3 0x20ca411c94b1045) (w 0x23941544d0391fe 0x202c390877e8553 0x341e26688709a0b 0x2dda46ec8dd0065))) (q (q (w 0x1b9c4b74d09813a 0x1c4c0d98b2e9a17 0x343e4ef85bc9a1b 0x24d2688c1bf09e5) (w 0x24d62de82a913be 0x195a689c685074d 0x1b042de4af795ee 0x128c4728af29a2b)) (q (w 0xd6c2024af38b0e 0x9bc03e85d29a2f 0x18cc146820d0422 0x195c0de81b90ca2) (w 0x101a68cc5870552 0x49431d4d1b8696 0x2d960df8b649a3b 0xcf2591c1391645)))) (q (q (q (w 0x1354485419b8336 0x347e59d859e9217 0x1f7425784a117e5 0xedc32f47dd84da) (w 0xd1432f4bf38766 0xeec2034d218692 0x32413288ca9a47 0xb145dc89109a4b)) (q (w 0x6fc5244bb989a6 0x9dc2c688e49a4f 0x2aee2648aba9a53 0x199a56fc05b15bd) (w 0xa9c1ba8aef1606 0x26f44c288fd0742 0x101c477868d0b1e 0xdd613b82c509a6))) (q (q (w 0x2bbe13385891a3d 0x1252581c05b0349 0x8bc40c4d159a2a 0x34ae0a784629a3f) (w 0x259c4ce848304b1 0x15440eb8aec8907 0x34be0d981909a5b 0x2606624898107ad)) (q (w 0xe941d3838106f9 0xe9e1f58a3686fb 0x242a698c5dd0e5d 0x194430e828f04a6) (w 0x34d62e288aa9a67 0xd944cb4d37845e 0x34c6698886686cb 0x2af61178abd0c3d))))) (q (q (q (q (w 0x2af269cc95d0809 0x34e43274abd8b5e 0x1bca69ec34d1a77 0x11743174d3f8696) (w 0xd0415f898a9a83 0x69c0d98bbe9a87 0x7060e08708977f 0x21ba384c34b0101)) (q (w 0x6cc3df49d793ae 0x351e13d89109a8b 0x22a25d2cba510e5 0x30644394d498366) (w 0x132c43946438c86 0x2e941a58be89833 0x20442c4889a9a97 0x353e1a783329a9b))) (q (q (w 0x2e8a6a8c2f10c0d 0x354e0918aaf093a 0xe926aac471106d 0x35661dd8d578112) (w 0x1ce1b182d300e5 0xb4e0308ae7182d 0x18416984130181 0xd8e499891f1502)) (q (w 0x2a02209c3eb1035 0x2f1c2da8a971a86 0x24c206880b0006 0x247c13b80850142) (w 0x309a206c3631266 0x18406080df174e 0xd8c499891f081a 0x3040378a8086c7)))) (q (q (q (w 0x68a037c2d300c2 0x1841b1806f0cfe 0x322c48f893315ce 0xd8e1b4833a80df) (w 0x31ca1b4c4d50e55 0x9419f440d8ca2 0x247e469891a8cff 0x16a42d78b9d121d)) (q (w 0x309e1dc8402973b 0x5f2639c3b9080d 0x16fc4ee417d8866 0x202c0698cf49917) (w 0xfa467a4d43902a 0x350c2c7889d10e2 0x48c01985c10b86 0x27740508cc30b5e))) (q (q (w 0x276c10f809318c6 0x26b41a3821d1916 0x2e2c5eb86d2868f 0x4fc1268541169e) (w 0x156c1a389ad13ba 0x268c111413f814a 0x4fe4d68527027e 0xc1dc8cc51981)) (q (w 0x23ec29343478ab6 0x318c0498223135a 0x25444ed413f827e 0x27744d6813f07d3) (w 0x15060d98a00827f 0x2d3e398858f0e81 0x2da2645c3eb13b9 0x163c3c34cc58a22)))))))) (q (q (q (q (q (q (q (w 0x33146314cf58eea 0x33d40658b4f018e 0x1b3a662cc8b198e 0xa044854d438a22) (w 0x353e2648d4e9217 0x18ba6acc5571ab1 0x131c4e8462f89aa 0x146e2a2851a93a3)) (q (w 0x34ba390c2770e41 0x252c55c4d2f84f6 0x2fbe5f7806e9573 0x25f2607cc0f00dd) (w 0x151c5aa497d84ee 0x2d1625e8b4496ab 0x33fa21cc4d50871 0x13244df4107820e))) (q (q (w 0x33fe13b8d24937f 0x2c8a4c9c4cd1325 0x154c5dc4b238852 0x2bbe13b8aee9773) (w 0x270a392c27b0e49 0x9ec30949c39586 0x1c7613d871c8c27 0x1112636c03b18d9)) (q (w 0x5bc4584445869e 0x349613d8d329163 0x23f2039c00900e5 0x9ec1b048fd89a6) (w 0xdd62a9837486c3 0x27421b5c36b15b5 0x156c0ee49d18a8e 0x146e2c2851a83bb)))) (q (q (q (w 0x10e256dc4cb1a5d 0x15544c944398502 0x2bce2628af29327 0xa8a392c4cb0e49) (w 0x132c36e42a38b0a 0x120e2c384828dbb 0x3432222c0470889 0x156c57d4d0d84f6)) (q (w 0x287e2aa8a1e95f7 0x2c1a697c0cb1a79 0x163c4014d3387c2 0x14a437e4d3d9062) (w 0x26b42d483b90a4a 0x27fc4ed822f198a 0x322c6634d5b827e 0x27744d689511ab6))) (q (q (w 0x261434684029ab7 0x51c02f8b109abb 0x24e616e89390c1e 0x2c8a01ac0350299) (w 0xb7c077414d8352 0x1b4c16a89969623 0x277429383a91296 0x26b46ad80030c06)) (q (w 0x2c4658883ae9abf 0x35865b682df06fd 0x331c63182330df9 0x27fc1f783eb07aa) (w 0x149415083b10a52 0x33142d485271abe 0x356c001860313ba 0x277209fc9ad027e))))) (q (q (q (q (w 0x4fe09f89ad07d2 0xf564a0849d14f5 0x1d0a135c26b0951 0x128c5a843e9808e) (w 0xc8460543ef8696 0x1bbe37788788953 0x202a662c1b10e75 0x8f440c4bb39766)) (q (w 0x34e43204d5b8ea6 0x4f609e8b169a73 0x24d22d9c5b31135 0x347c3f34b17837e) (w 0x1fec11788a69a3f 0x1bce11e86f29abf 0x2336466895d1221 0x358e3f385551021))) (q (q (w 0x345a6b2c22f07ad 0x6fc147864f12ba 0x21545288cce9acf 0x35a642688510eb2) (w 0x34fa466c92d1199 0x1f643ba4d6b8466 0x7140e047d9938e 0x215426988988383)) (q (w 0x35b616283a0938f 0x3cc16582390521 0xf3e1e7831d0cbe 0x127a191c2670645) (w 0x339a0bec49702fa 0x131c44d4ce789a2 0x293c4284d6f9152 0x1f9c2c687fc949f)))) (q (q (q (w 0x3fc0818cb09ae3 0x163441d4d73820a 0x16fc51b4d75900a 0x7c60f888009aef) (w 0xe8c3fb80890ec1 0x32439d43a39ada 0x1d4a6bcc8df0efe 0xfd26bdc76b0b12)) (q (w 0x16fc15982b10b8e 0x16ac2d7876e9afb 0x1624406476f8b52 0x2ebc4034d7f911e) (w 0x3f451581e2975f 0x160c29284790cde 0x10bc20f82bd071e 0x3aa0f1cb050542))) (q (q (w 0xc6c18a849b1616 0x78e58282a103c6 0x10bc0f188bd0731 0x17146bb8b050542) (w 0x78e2df8d7d13ba 0x1c4223ccd4912d1 0x30540f8466f8a22 0x7c63378d7b045a)) (q (w 0x1a643a48651051a 0x25a40198031037e 0x1e3c23c80cd0fb2 0x27742d785891086) (w 0x1bbc2e287db0696 0x11e62df81e3175e 0x359c01981f10e61 0x1f6c4ee85af19ee)))))) (q (q (q (q (q (w 0x19443ba881b100a 0x2b143ed80310d32 0x19443ba881b0b5e 0x1f643ed80310d32) (w 0x1dd40668baf0dde 0x171437781e308f2 0x162440241e38b7e 0xd0462141f19086)) (q (w 0x2574018840510ae 0x3343ec828d0c9e 0x3114292821714fe 0x35dc2d783f5071e) (w 0x1e3c2e287db13ba 0x2a1c0f182250dde 0x85e2df889103e2 0x1a641c7c6510e41))) (q (q (w 0x2ebc06682250062 0x78c10b83150732 0x2774543878f0dde 0x22440f885c50fb6) (w 0x85e6be85bf0b12 0x16bc5d78b010061 0x17438843159036 0x7c43ed89dd062a)) (q (w 0xd0458084048733 0x85c40d85af0676 0x78c11285bf0dde 0x1f6c3ba8399062a) (w 0x16fc37782170b8a 0x1dd20f1c1e3044a 0x1bbc10b81e3019a 0x35f454341e38b7e)))) (q (q (q (w 0x203c2df81f103c6 0xd2c40a41e3842e 0x3fc0818a26842f 0x16243a44315820a) (w 0x16243c743998e62 0xdc43744798eea 0x346c4cd8d6c9603 0x311653488ca9887)) (q (w 0x149467bc1cb18f5 0x259c2c4859d0a52 0xbbc05a4d67933a 0xee45838002816b) (w 0x1e7c2254d778762 0x11c0da861a8897 0x20542628812836b 0x1fe451f88a08c37))) (q (q (w 0xb1420b8b148f3f 0x1e0c3bc83f2947f 0x35f60ab884e87e7 0x1e126c0c15705d1) (w 0x360e3c4878d16e2 0x3442163c2c706f9 0x9dc3ba437d869e 0x361e12486009b0b)) (q (w 0x362606685c310ed 0x362e43b80d50e8d 0x17426c6c23d0e95 0x89c11587c90926) (w 0x55402484388927 0x2f860458be08873 0xc361868311091d 0x123e0d1805b1949))))) (q (q (q (q (w 0x295c60bcc171329 0x123c0e28a7d03c2 0x152441f84f714b6 0x249449581230006) (w 0x24945eb8222891f 0xc2a4892b107e 0x363e04e80f897af 0xc2a4892b107e)) (q (w 0x364e1128bfa9b23 0x249454980c50e42 0x1524495883f1352 0x97c31c86470006) (w 0x16a46c88bd70396 0xc2a4848f0fbe 0x35e451247df9352 0x1da43e185c90a22))) (q (q (w 0x2f5c0e585c10fbe 0xc2a488a11b22 0x62424785b50066 0x62627b8925091e) (w 0x2fec247c4f91819 0x49c492892b0312 0x2494495841f0f86 0x2cf20c4c83f09ee)) (q (w 0x23a23efc769143a 0x82455a86470406 0x99c0ab820511ca 0x1d2c066875c9257) (w 0x2cf6062877e944b 0x2f5e40984171021 0x23ba5e1cbc30ff1 0x55c4854d918772)))) (q (q (q (w 0xe2c17e82bc9b2b 0x101c27185749b2f 0x30d451780ea89c7 0x27f41ce82109b33) (w 0x112420e86a50452 0x195c31985bd11ee 0xe7606689aa8453 0x366e229857d06fd)) (q (w 0xc0649483010579 0x3461a680d111dd 0x2f3a494c0c31695 0xc1a687c4cb1a1e) (w 0xc1e215830f02ee 0x21ba6cec3b90741 0x217e42f889918e6 0x29a653488c30551))) (q (q (w 0x2c4a667cccf0eb9 0x30b415c85c50b7e 0x48438d8ba3000e 0x68c004848d00be) (w 0xcfa003c05f0242 0x1c121848d8056 0x24515400780be 0xb433f4d9f8492)) (q (w 0x157443c467f9b3e 0x20526cfc80b10e6 0xaa40d98da1922a 0xcf26d1c03315ee) (w 0xd0439880530056 0x202c5e388ef1232 0x257433f88150ea6 0x1bc00380331a8e))))))) (q (q (q (q (q (q (w 0x367a48cc1e30642 0x16fc5374da58b7e 0x31ec1a0826711de 0xac10f833d0396) (w 0x178433f805d013a 0x78c190806f0cae 0x1c01989191b4a 0x368a48cc32100de)) (q (w 0x1bc0038919044a 0x2a3a48cc1e30642 0xec43d980030cfe 0x19444f9467f9686) (w 0x101c2df86991136 0x23d439f88110cfe 0xa47acb430b8a 0x23d647a855319d6))) (q (q (w 0x1bc0ad81e311dd 0x24643d983b10642 0x60c46185c711ea 0x33b20adcb430b8a) (w 0x243c2a9864f0cfe 0x171c48c8bbb0006 0x2d0c2e281831186 0x123233fcceb044a)) (q (w 0x14e0ad867f00a6 0x33ac42c85531231 0xcc2e3805310de 0x1c461832100de) (w 0x1e4948b430b8a 0xaa029c5c113b9 0x194419f828d044a 0x10143ec869900ba)))) (q (q (q (w 0x24a42db83650dde 0x1bc4a38b0b0682 0x14e02980090642 0x56e1d887b31985) (w 0x47400481491455 0x26b409f81e1134e 0x56e003815a891b 0x8f40ad892914ed)) (q (w 0x2a7c00389db18c6 0x91401a415b80a6 0x123417d89fb02b6 0xc8403782c30066) (w 0x4fc0f089a7023a 0x5145154035935a 0x244d3811d006a 0xd64d6813f03c2))) (q (q (w 0xbec15b8bdb1549 0x14c01a80fb000e 0x331c1a38038823b 0x6cc4ee834107e2) (w 0x243d98b0b153e 0xc8403783930066 0x276c08e89fb08ba 0x24a40298a9f000e)) (q (w 0x331a0adc0350206 0x2c2c1a083f10072 0x1174494815b0762 0xcc0d9811d13f6) (w 0x2a7c01a81030726 0xc8403789dd13b6 0xd602980070012 0x265a01cc1b30071))))) (q (q (q (q (w 0x17445f411d8012 0x1cc2e5411d823a 0x33ac02e833f05ba 0x1ce08e8053000e) (w 0x47403983e70b95 0xd42db8053000e 0x6fc4c78032806b 0x315c4e281090d32)) (q (w 0x241c17f82f70802 0x14f419b8cbb0682 0x11418582d108be 0x32d445f82fd03ba) (w 0x35d41f683a7132e 0x1bc51b8d73197e 0x78c01a85ab0642 0x163c2d38d0280a7))) (q (q (w 0x3ac3cd8c891716 0x14e0f1803500a6 0x3bc3cd858f1305 0x269a01ac03500a6) (w 0x3fc0818433092e 0x2bba029c105085e 0x1ce52485df09d6 0x30c6bc8b250d6d)) (q (w 0x4845ef411d8b8e 0x191c08e88670066 0x8840e58c7b0c72 0x17143c48779043e) (w 0x11e43ba87d91b0a 0x27435b411d8b7e 0xba208ec11d02b7 0xf8c3c284c70aaa)))) (q (q (q (w 0x1adc02a81a1029e 0x6cc0df80330e52 0x36142e28789034e 0x99c2c4811d0ee6) (w 0x356217bc5bf0f1e 0x2c3454b877d057e 0xec45838bcc85ff 0x1d2c17f877b1a36)) (q (w 0x193c4ae8647130a 0x68217fc78f170a 0x1f2c0a78a4d0392 0x1dfc3c382ff0a22) (w 0x1e3c2e287890b8e 0x1dea0d0c05b0b7e 0xd2c01681c9867a 0x11fc3df871b0682))) (q (q (w 0x171c3bf805b0342 0x19344ef85c50f12 0x6862df878f170a 0x27c5a3841f1b35) (w 0xc3c5878505be 0x155c2a885550f0e 0x684019855d094a 0x17143c482f70d6e)) (q (w 0x1dcc6c285bf0f1e 0x144435b411d823a 0x6860698d79144a 0x4762e3877f023a) (w 0xd2c5d682db0ef5 0x1dea16dc7890682 0xd041a58bad064a 0x144451242f78f12)))))) (q (q (q (q (q (w 0x1dd217fcd7901a6 0x6cc2b0411d823a 0x64c0194325834e 0xcec0a7804500b2) (w 0x2eb426f84eb0936 0x1e1c250877b0682 0x2dc2cf8031080a 0x193c46d899d12ba)) (q (w 0x1dfc14686470c92 0x1e3c2e287890b8e 0x1f646c2811d044a 0x1dfc0d085bf08f2) (w 0x132c154411d8b8e 0x155457b43e78366 0x25c435b43ed898e 0x3f607e810087e3))) (q (q (w 0x6cc13d893511dd 0xc2c3bd41018ac6 0x24e43c244018f0a 0x12ec3c3448d8ef6) (w 0x250c26a820908c6 0x4840e581e10066 0x88446085270f0a 0x36342d180970c02)) (q (w 0x1f6413b897f044a 0xbfc2e0878f0eea 0x1dfc1dc85490d6e 0x2bc408e878d0b92) (w 0x13ae49f8b068977 0x4742e084bb0006 0x22cc27a44bb8d6e 0x23dc36a8b2d02c6)))) (q (q (q (w 0x1b2420e8449118a 0x59c2e885fb0ca6 0xcc4a181b30412 0x11742a381cb03c2) (w 0x4240908277098e 0x8843ba8785043e 0x168c30080971182 0x8946c682370476)) (q (w 0x4743c6876d0f02 0x12ec3c486b70a12 0x11746bb857482cf 0x12ec3c4811d0f1a) (w 0xbfc146864b11a6 0x15860b386b70efe 0xbdc22d8d0d0065 0x49c15b84550286))) (q (q (w 0xbfc3c4811d0ef2 0x151c2b045638efe 0x4743c685630f0a 0x15860b386b70976) (w 0x1e243c68af11865 0xa3432588d30976 0x59c35b877f05fe 0x158608e85610fa2)) (q (w 0x19941dc89710005 0x1e1417b84070762 0xa34327895d0ac2 0x4743c6877f05fe) (w 0x15860b384bb0d6e 0x1d2a014c0291419 0x13ac3be83bf1752 0x12742e1811d0f1a))))) (q (q (q (q (w 0x299a275c6b70052 0xb409384530fa2 0x15d22b1c11d0f1a 0x115416f845b1526) (w 0x234c275856308b2 0x1adc08e878d0c96 0x6cc092877089d7 0x1274275828b177e)) (q (w 0x59c25d87890d6e 0x5ec03b45638ac2 0x6fc192872900e2 0xa3414580c3034e) (w 0x191c23c88e480e3 0x9400f807102f7 0x15842e181670d6e 0x151c25d8789098e))) (q (q (w 0x4743c685630f0a 0x1e24263817a80e3 0x4743c685470976 0x1ca4028877082f7) (w 0xa2c5df81bf0366 0x158c3c2807102f6 0x1e2435b85610b86 0x1d2a038c1670976)) (q (w 0x23043948d8d16c2 0x68c0d281790386 0x48408e878d0f06 0x5ee0df8b2e82cf) (w 0x8940e1c729175a 0xbfc0b38c3900a2 0x1f642e184fd0efe 0x50c3c284c708ba)))) (q (q (q (w 0x1adc08e878d0ef2 0x361403884bb0f12 0x2eb422e817a82cf 0x1443c288b90e52) (w 0x4743c6849d00be 0x5ee3bf82ff0f12 0x1df20e1c1c30f11 0xa4416d864b123e)) (q (w 0xbfc2d18773165e 0x1e2422e84c70efe 0x1dea2b0c11d0f1a 0x1a446bb833f1a36) (w 0x2efc084802d143e 0x1e34263845d0ac2 0x1dfc17f87730f12 0x4740b385a302f6))) (q (q (w 0x158e35b84bb1b0a 0x158c3c2812502e5 0x361425d86b702f6 0x59e08e81670b46) (w 0x59c0b9c5c30fb1 0x1c20b3cd8500e2 0xe2038cd850fb2 0xd43bd834b1aee)) (q (w 0x2d7416d892e82f7 0x158417f817b0202 0x117403885c30efe 0x132c35b811d0f1a) (w 0x36140b380330366 0x882038c4bb0f12 0x3032247c127091e 0x149a0a4c4550292))))))))) (q (q (q (q (q (q (q (q (w 0x148a0a4c1490496 0x2c404181fb03fe 0x116c3be8a190e96 0xdfc22982b3168e) (w 0x42400f802d1202 0x1dcc6c2878d0f06 0x1e14014848f0292 0x47435b84bb00e2)) (q (w 0x30c03b87288107 0x19444ef890f070a 0x243a03bc7050e02 0x1d2c27580b30186) (w 0x246c1d883bf0efe 0x1dec3be80770aea 0xb7c22d80fb028e 0x1154606802105ba))) (q (q (w 0x168c0a4808308b2 0xa424787730fa2 0xcc0388785093a 0x4743c68d8502ce) (w 0x1c625d87890d6e 0x1de1a0834b0391 0x20e181814b08f9 0x7c0a081dd0259)) (q (w 0x89411085a2803f 0x17243bf40b1823a 0x30cc2b987890772 0x474549877d0f1a) (w 0x4b602c877a8167 0x6fc19280550e51 0x53c6a280810ee2 0x1eec5a4865e8283)))) (q (q (q (w 0x239438586470516 0x168c30086b6828f 0x4743c682251b1a 0x13c423381468293) (w 0x30da0a3c8e50daa 0x27f4298853305de 0xc340a384ed0d4e 0x1ddc3b687810282)) (q (w 0x239436a811d0f1a 0x128c2de86c10922 0x1b540a48ad9098a 0x128c26286d311ca) (w 0x105408e878d08fe 0x3484096414180e2 0x2efc16587710e52 0x13c40b184ef037e))) (q (q (w 0x131c3bb876d0f02 0x4b608e878d08ba 0x4b4595859716cd 0x30cc1c382eb0a66) (w 0x1e343bb876d16aa 0x1be436a8647023a 0x1ada096c4c711ca 0x36342d180b1012e)) (q (w 0x2c542248109025a 0x131c22e896f14f2 0x5043c3841f0f0a 0x1c420a811d0f1a) (w 0x1ada096c59108f2 0xec41dc80030046 0x170c3bf811d0f1a 0x29dc5ca877a8283))))) (q (q (q (q (w 0x1adc17f8d1b0386 0x5042ba870312ba 0x136c08e878d08ba 0x4b43c785c30efe) (w 0x116c02781c28283 0xbfc012802708ae 0x16ac0a087850d6e 0x1e3c2e1877f09b6)) (q (w 0x144394404f825a 0x40449b8771037e 0x4743c682f705fe 0x239435b877f09b6) (w 0x1c420f8787098a 0x13c096878f0b86 0x1e142638140809f 0xb45df404f809e))) (q (q (w 0xbfc04c8b2f075a 0x2ed400186b705b6 0x4743c683b10772 0x13d20a0c77f09b6) (w 0xafc0848077177e 0x23144ef8b150892 0x5042ba86f90e02 0x105408e878d08ba)) (q (w 0x1e3c2e1877f00e2 0x1082027c04f025a 0x1dfc08e878d19ea 0x506096878f0b86) (w 0x170c0a5c1a10efd 0x107c096878f0282 0xfc4001414180e2 0x5041d883b9176a)))) (q (q (q (w 0x170c3bf811d0f1a 0x13a0a0c12d0f1e 0x13e0a08785098e 0x1dc40bd81b30db9) (w 0x1dc058845d0242 0x25c3c282ff1872 0x168c0a481dd0056 0x1dfc02782251b1a)) (q (w 0x1e34096878f0b86 0x1604110404f823a 0x1adc47d8b7d05be 0x2a4c3c28acb083e) (w 0x361402785470fa2 0x1c408e878d09b6 0x2a4c5ad8784809f 0x1de08e878d0a8e))) (q (q (w 0x133c3b881f30ef5 0x1dd43ec8af70412 0x1e1c11185870396 0x1c420f8149024e) (w 0xbfc6c285c10f1e 0x13c3c485c90efe 0x7042ff407180ee 0x134c26a877b0ee2)) (q (w 0x78423c87d915ee 0x17043c180b10446 0x17243bf82ff1b0a 0x1e1403b804f0f12) (w 0x11e4476412d80e2 0x170408e878d0aca 0x17243bf82ff1b0a 0x135403b804f0f12)))))) (q (q (q (q (q (w 0x1e1409681210ee2 0x1f6457b407180e2 0x274038407788f2 0x17240a540718d6e) (w 0x1e32096c04f0f12 0x1f442e4877f0dfa 0x1e2408e80710b46 0x5062928529009e)) (q (w 0x174421f818b0081 0x164c139813911ca 0xa34148861f0aea 0x14cc328863311a6) (w 0x1bf434c868d0d22 0xf5c3ba40418806 0x159420186990ca2 0x17243bf878d025a))) (q (q (w 0x1c42d185c10f1e 0x5260278789023a 0x3b400682ff0081 0x1db43c087790396) (w 0x1e3c2e4877f0f1a 0x1f443b98d850b82 0x1e2408e80710b46 0x1ada006c141009e)) (q (w 0x2ed400180418132 0x524096800d0772 0x13c3c485c90efe 0x1002006c11d0f1a) (w 0x1592027c4c70992 0xee45da80030082 0xaa2038c11d0f1a 0xb464680b1177e)))) (q (q (q (w 0x15141d68b47150a 0x4743c6800d0f16 0x1dd2011c0230f12 0x28c3b985a31302) (w 0x161408e8023010a 0x2dba011c00d0f16 0x8c18c8bab0056 0x146a011c6b70f1e)) (q (w 0x2604323839513ee 0x2cd4595859a8133 0x1ddc3b687750fb2 0x161408e878d0aee) (w 0x4b6006878b0f1e 0x1dc323870b046e 0x4743c6854511ca 0x343c5878f0b0a))) (q (q (w 0x131c264848c80ef 0x1dd42ae877100ee 0xef41da86b71b0a 0x1e3c3c480230efa) (w 0x1c43bf85c30b92 0x1e34006878b0a8a 0x1ada011c3b1023a 0x1dec3b880719272)) (q (w 0x131c26484cb0f0a 0xee43bf85c90f12 0xeaa03bc11d0f1a 0x1dc00180418082) (w 0x1f645ba40778762 0x4743c685c10f1e 0x1020a0c00d0f16 0xc7424540418762))))) (q (q (q (q (w 0x8dc0e884ab0166 0x2cd4579859b01e2 0x1e3c2bb87d9025a 0xee41da877f0b86) (w 0x1e24020877d077a 0x1be438586e70282 0x1dc472896f0c8e 0x15143bb876d0f02)) (q (w 0x1dd42c6811d0f1a 0x4b2020c00d0f16 0x195c323870b03ee 0x1dd42c6854511ca) (w 0x1e3400685770f16 0x1e2402787d9023a 0xf342e185c90006 0x19941df83c50152))) (q (q (w 0x1e340208d8d0e96 0x8e01183b1023a 0x10614584e90b35 0x346a011cd850045) (w 0x1ada027c90f12be 0x1de0ad800d17ea 0x17043c787d90d55 0x1e342a283e70f12)) (q (w 0x16346c28023023a 0x2a6006878b0eea 0x1dfc6bc8bff11dd 0x1e145d4833f09aa) (w 0x2fec28880250056 0x8946c680b10d6e 0x4743c685450ef2 0x16340ad8d850046)))) (q (q (q (w 0x1dc4006878b0eea 0x52c054402580ee 0x1dc3b880250153 0x1e242658a208163) (w 0x2ce2e185c90f1e 0x1dc3b880250162 0x343c5811d0f1a 0x1e32012cd850046)) (q (w 0x343c5811d0166 0x168c0548d850046 0x1dd203bc11d004a 0x2a6006878b0b1a) (w 0x1e242e085770df9 0x1dfc0a580a90842 0x1e34006878b0a8a 0x942d18d850046))) (q (q (w 0x1c43bd40a9823a 0x16145108d830992 0x17243c785770f12 0x1dc3b880a90b86) (w 0x343c580250b46 0x3614011811d0f1a 0x8e04b8bf4801b 0x139c2cf89550809)) (q (w 0x27c3e1402589c2 0x1de58881fc80e3 0xec2ab800300e2 0x152c100892d0aa2) (w 0x2c602b8a7a8153 0x2a2059c1bf0e81 0x140c0cd40f18b8a 0x47616c8473171a))))))) (q (q (q (q (q (q (w 0x292a096c14f04bd 0x155c00180c7017e 0x1a3a0a0c201125a 0xf4c55c41499ace) (w 0x2c1c345414b8566 0x5040a4840282b7 0x19dc44d87851806 0x21f4496815b0762)) (q (w 0x8042ab8003105e 0x155443785510076 0x506100892d0b8e 0x52653d805d01dd) (w 0x56e03b809f01dd 0x8042ab80030282 0xea0b1c5510076 0x58c100855103fa))) (q (q (w 0x1a8425286ce82c7 0x2de4557416792b2 0x7e40bc417b8246 0x4be09780ee8317) (w 0x62a0cdc05b164d 0x66460a8223027a 0x62e06d8c64827b 0x2bba0ccc66912e5)) (q (w 0x22840d0c4c50946 0x31fc0ef41c19032 0x8bc1eb8d188387 0x253c22a87fd0212) (w 0x6cc22d8c210fc2 0x221c3de80810a2e 0x1944455847f084a 0x161c262803b0cae)))) (q (q (q (w 0x14c469088528393 0x1f843a286a717a6 0x6cc0df84ed0596 0xec44388390f7a) (w 0xd0425184c50b0e 0x77e0928b0283a3 0x7ce11e83bf181d 0x177a0fbc05b0d3d)) (q (w 0x245c34f41fb9292 0x34c67987e083ff 0x2292125c3cb047a 0x31b2159c24b0176) (w 0x1d9c06983fd0f4a 0x1d3c2c98cde85b7 0x214c26b82db0dfa 0xf2c12588a50566))) (q (q (w 0x1f843d2803b047a 0x22aa159c76701a6 0xbae15982db83c6 0xf3c138c2710f15) (w 0xf24177c6471902 0x239411a83c317da 0x132c1f386cb11da 0xec44388390f7a)) (q (w 0x34c1fe87e10f4a 0x22ac1758c590ece 0x2fb467c42b38566 0x8d417742eb87fa) (w 0x132c1f386cb11ca 0xec44388390f7a 0xf0c06987e10f4a 0x232a177c3cb0792))))) (q (q (q (q (w 0x1e943f081a904e2 0x8e415442718076 0x2fb417742f7835a 0x92e12582da85df) (w 0xd6c12582ef11dd 0xff43d2803b0996 0xacc3a2876701a6 0x29c4476424b8fc2)) (q (w 0x9c42ec85df06a6 0x20e43de872b046a 0x34c3d2803b110e 0x34d2138c7e10e8a) (w 0x33c44f742db847a 0x34c1a082eb05b6 0x229415987450ece 0x1f8426a88970496))) (q (q (w 0x8f41e5898c85b7 0xb6c177cd3501a6 0xacc3a287670fc2 0xb6e429824b114a) (w 0x34c1168d3b13dd 0xb6444b42ff8fc2 0x35640ca88650222 0xcdc19d82bf008a)) (q (w 0x236c4c282ff0682 0x1ff411689ef0c8e 0x214c16d8271006a 0x6c43b380d30f4a) (w 0x9c63f082b30e8a 0x1f843a2834d05dd 0x42c1a08b7a85b7 0x16ac01a87fd05fe)))) (q (q (q (w 0x191c46d81b10f4a 0x1f84069823913de 0xd04175840285df 0x225c4f7864f12ba) (w 0x1d1442982ef06d2 0xb6c138823901a6 0x1d9c159824b114a 0x257420287e10076)) (q (w 0x9c411c89ef0c9e 0x1d1412588a505b6 0x1d9c3f080d30566 0x92e2e488748473) (w 0x171c45542718472 0xf9a16dc23d0567 0x229416d82eb874e 0x21d43d2803b04e2))) (q (q (w 0x1d1406787e10472 0xbac45242db8ece 0x1e9401d87e104e2 0x9c611c88751292) (w 0x1ff406e8b250d3d 0x21d416d8271045a 0x205a11cc7670472 0x31d42e188ad170a)) (q (w 0x1e9401d88e50c8e 0x132c63042719292 0xe9c13842db8fc2 0x1704452427185b6) (w 0xbae4fa823885b7 0x205c0d88d2f15d1 0x1d14138887510a6 0xbbe3c587e105d6)))))) (q (q (q (q (q (w 0x22944e58d3b10cd 0x20ec44482ef06ca 0xd04138894910ea 0x1d12177c7e1115a) (w 0x10141758699081a 0x252443a87e10f4a 0x205a17fc34104e2 0xbbc17f830384ce)) (q (w 0x2be451981fe85df 0xa3c327895d080a 0x1e9417587450362 0xbbc11c89490fc2) (w 0x7fe13888750606 0x177c57b85f10169 0x229205ac91111da 0x193c4ae85c11a2e))) (q (q (w 0xbac3a281b1051e 0x252443a87e10f4a 0x272c0ff88ad04e2 0xbcc2b686b883ff) (w 0x170c43a42398276 0x1ef41418c9a84e3 0x12ca175c03b110e 0x13d411d82ef8622)) (q (w 0x984175829109e2 0x1e9444387bd04c6 0xbfe23f845d102e 0x229206fc9ed01bd) (w 0x25c3b34303838e 0x25e117823d0ffa 0x1a7a186c06103fd 0x8cc10843199792)))) (q (q (q (w 0xdfe18c81fe86cb 0x25241bf81a71491 0xdfe01d8817115a 0x8941178c910ff9) (w 0xec5248af7034e 0x99c51b81ff0f4a 0x7fa1e1c817115a 0xd2c2ef43c59502)) (q (w 0xefc6ab43c98992 0x1ff4090869e879b 0x1ac4328828d045e 0xb2c352841d0892) (w 0x1e9401d88870f7a 0xf3e08484c703fe 0x7fc0df8bd50e89 0xf4c1b188a487a7))) (q (q (w 0x34dc3fe43d3861a 0x229444b83f19922 0xf4c42984c909a6 0x18e4323828d044a) (w 0x99c0d384af05d2 0x7fc3d2803b0f96 0x8941f843d38b12 0x191c4528897051a)) (q (w 0xba431c84c909a6 0x1f2c13381a7095e 0x16240ff87a50076 0xd0420243f190a6) (w 0x19044ae830d0676 0x21d41f88267095e 0xd8a1f8c58907a6 0xfc466f4401861a))))) (q (q (q (q (w 0xd2c1e28852881b 0x21d43c589690682 0x22941f888ad07d6 0xba21e2c1a7081a) (w 0x92410f44539396 0x131c01d845288af 0x114e20688a5112e 0x13c40d181cd079d)) (q (w 0x18e44ef830d04ae 0x128414686470c9a 0x1ff44e58497045e 0x163c01a88ab1842) (w 0x1e9422989ad03c6 0x225c2638423078a 0xf3e0ff840d114a 0x205a229c3b91a69))) (q (q (w 0x26521e9c14f07a6 0x16fc455447383f2 0x310223ec7670796 0x7ea245c22f1292) (w 0x21920fdc7a50076 0x1e9463683b90136 0x232a246c3fd1292 0x25243d2803b1396)) (q (w 0x88409081dc8923 0xbc459144b39922 0x10dc2b285750842 0xb6a178cbf503ba) (w 0x984178848d0842 0x7fc3de828d02e2 0x191c4b788d31292 0x7ec3d2803b11ca)))) (q (q (q (w 0x7720b8c8170922 0x89464884b3012e 0x12440d381ff02e2 0x13b417540979156) (w 0x234c40b826105b6 0x8bc146859112de 0x239432389490ffa 0x7ec04b87a50076)) (q (w 0x1d1204bc8ab0922 0xd2c1ad885317a6 0x16fc04b4171914a 0xc741e088ec812f) (w 0x6dc1ac835301e6 0x239432387910376 0x48409181dc85b7 0x8bc562878a85d7))) (q (q (w 0x7940d182eb0ffa 0x239432381ff034e 0x171445582db0e8a 0x7ec2488097115a) (w 0x221c01d87a51292 0x7fc0b887bd1072 0x28da04bc1fb0682 0xd2c69d41718b82)) (q (w 0x1ff404d84b283cb 0x1bec112822f0ece 0x25240ff87a50e42 0x31446cb8a7283f7) (w 0x22245698423097a 0x7fc18c89ad1076 0x22ac0fd81e510a6 0x272c51b81e30f16)))))))) (q (q (q (q (q (q (q (w 0x7ee04b8949102e 0x25c0fd81711149 0xbac643869e82e3 0x1bec11787670ffa) (w 0x25240ff87a50e42 0xb6e4a48c2683f7 0x95c178c14f14a5 0x19442f081fb0396)) (q (w 0x7fc41d82db0d32 0x22ac3c588171396 0x257416d41fb83c6 0x7ec112828d0c9e) (w 0x22ac4e589490f4a 0x5c4432809703c6 0x2be41a5830282e3 0xa3a0fdc32103fe))) (q (q (w 0x5c40d389490f4a 0x7ec4a48d3a84af 0x94c1e242db82e2 0x5c404b894904ae) (w 0x18ea04bc2db102e 0xf1434f814f005a 0x205c04b8853152e 0x25e4a481ff02e2)) (q (w 0x69454b865d093d 0x25a20b8c1ff00c2 0x69c0b8885303f6 0x272c229839c82e3) (w 0x2294167811d10ca 0x168464984c500c2 0x1e940b88425113e 0x1e2c0d3809703fe)))) (q (q (q (w 0x205c4a483c5029e 0x257446984e2823b 0x22ac320863d0466 0x272c2df87fd095e) (w 0x22b409188a508fa 0x205c1f883cf081a 0x1d9c2d589490076 0x1840d189a5029e)) (q (w 0x5c608e81ff012e 0x20ec0fdc2f10819 0x229408e894903fe 0x25c0b888530992) (w 0x6fc5604171902e 0x53c20688a51396 0x16ac4a487a5134a 0x169456a8745102e))) (q (q (w 0x5c40ff811d012e 0x13240fd88a482e3 0x7fc41d817110a6 0x205c08e80971292) (w 0x1e61688078812f 0xcda08ec0970495 0x25c138417186ba 0x92e04b8c4c83f7)) (q (w 0xcfc32e83d30349 0x25c43a894903fe 0x214c4568b05061a 0x22ac4a483c30992) (w 0x21d42e188a50496 0x494074424b812e 0x21d42e4824a84af 0x49434f424b812e))))) (q (q (q (q (w 0x8bc159427183fe 0x68a159c09710ea 0x7de0ff827103ee 0x8941598bfb0ff9) (w 0x1841b142719076 0xaa426285a1114a 0x25243d2803b04e2 0x26b40ff809710ea)) (q (w 0x7dc0d3824b113e 0x30cc29981d083ef 0x1be40e4822f14ba 0x239445288ad1156) (w 0xec2e485c30b8e 0x25c43a89490f4a 0x227c4d681f7112e 0x122c17f8af68393))) (q (q (w 0x191c36a86f9045e 0x25243d2803b11ca 0x4741d388a5112e 0x171c45581f70392) (w 0x214a0e4c09710ea 0x131c45284d30802 0x7dc04b8875112e 0x7ec51b40978392)) (q (w 0x89467b821e8393 0x195c2f0826707ae 0x25240fd88ad06fe 0x229426388e50c8e) (w 0x1ff40fb8897023a 0x7243d2803b012e 0x6646a7403b902e 0x4762a48d90812f)))) (q (q (q (w 0x14720ccca6b1261 0x173432c81d306ee 0x12d429c86c70d92 0x540ba813909d2) (w 0x65c55a82ed007e 0x23dc32b861d17f2 0xc3c5688a0b0b7a 0x72626884171a2a)) (q (w 0x7463ac84c90ec9 0x74e3af875713c5 0x2dd20fbc54b15ed 0x14ac57941fb84da) (w 0x148401d41ff8a8a 0x9c62628afe8497 0x6060e981810755 0x7da0e9c1bf0e4d))) (q (q (w 0x7de3b487510626 0x17845c78c6704b1 0xea159c1d70c66 0xa1c55a42d19562) (w 0x14ec01d42db85d2 0x2e3c0c2825885e3 0x149c01d42ff83ae 0xc3633983328607)) (q (w 0xc66162834d1315 0xc0a18ec9510075 0x2ae2199c4150a2a 0x1b9c21d435387b2) (w 0x6d61a781b486b3 0x27f21aec5650805 0x119c1a484f50512 0x16521a4c8e50daa)))))) (q (q (q (q (q (w 0xa2c11b823b1656 0xb1a1bbc65f0596 0x22451240018002 0x201c3848814858f) (w 0x21421bfc81b1026 0x26dc01d439d87d2 0xf164d9825e8787 0xea0f0c1e10075)) (q (w 0x107c01d43cf8a46 0xfa6284842487a7 0x108a1f8c51f0075 0x14245bc44018a12) (w 0x7f60fe803a881b 0x2dda095c5090255 0x142418f441f8a12 0x108e2848c2e863f))) (q (q (w 0xea212c5091855 0x14b401d44539912 0x122e27e803a88fb 0xea246cb1d0075) (w 0x1f5c01d4485890a 0x7a60f4803a8923 0xea259c50909ed 0x142457d43d187a2)) (q (w 0x12ee2848acc896b 0x216a270c5091671 0x142451b44e38a12 0x13ae284856689cf) (w 0x32c2276c5091969 0x329401d44ef8a12 0x13f6284890289ef 0x117a281c50919dd)))) (q (q (q (w 0x1424553445f8a12 0x147e50f803a8a2b 0x297a13ec27d0075 0x142468445218a12) (w 0xe9e28483a68a47 0xea292cb1f0075 0x14246b845278c06 0x14ee2848d748a5b)) (q (w 0xea03bc0770075 0x14245fa43018602 0x5ee284817a8ac3 0xea011c5090045) (w 0x22d467e403b82b6 0x14260be857a82b7 0x1c622b1c8c90709 0x140438c45678afa))) (q (q (w 0x21e2280cb6d13b2 0x2bda2bbc5b30bbe 0x2ec43cb4581845a 0x165e0c08a248b0f) (w 0x2542cb80c50d6d 0x2edc0c04597813e 0x30402a8d791546 0x1a622cbc0c30b2e)) (q (w 0x26ac20181a709ca 0x201c267881289cb 0x16f420b80168b3f 0x16e42688032802f) (w 0x204c47c8810882f 0x5e2a680168b43 0x168e2798d5109e1 0x204c40889930fcd))))) (q (q (q (q (w 0x82e376820a8b4b 0x2aea2d9c34b1369 0x202c3f388070aa2 0x75c67345f1902a) (w 0x180606d83128bff 0x1e32301c5290ae1 0x11436f463d9b12 0x1dd4066880a8cb3)) (q (w 0x1de406287568cbb 0x19a64cf8d048ccb 0x179610785e50419 0xbfa339c3b916a9) (w 0x34c59e4677850e 0x3244a1467f944a 0x3343c2469f8faa 0x3243c646b990de))) (q (q (w 0xe0c6b646c78e8e 0x1c0e4c2834b11fa 0xa140a786e50419 0x25bc31684471a5a) (w 0x75c2a88ad112ce 0x16c66987aa8dcb 0x1c6626488148e13 0x195c323832b0565)) (q (w 0xace133827711ca 0xcae00580d50f55 0x211a3a2c2630875 0x6c467f474b97d2) (w 0x1d7e117828c8ea3 0x1d9e32b86510515 0x2da3b6c40d01f1 0x220205bc4c51676)))) (q (q (q (w 0x257c613477182fa 0x1dc23c0c75f0efb 0x5a3b8c42f099a 0x2c14440478b8946) (w 0x1e962178885098a 0x312a3d9c277101d 0x132c465872d0186 0xfcc44847bb8366)) (q (w 0xfce15a826704ca 0x195a3dec94f10f9 0x1eee26587bb0ca2 0x131c0df8cff0f05) (w 0x253c60d8c6f0e7a 0x10c421787bb0066 0x41407f83f30f66 0x1f5239ec0a10206))) (q (q (w 0x69c0d8850706de 0x10c408180ff020a 0x1724442436f8866 0x1cf6407873d0f77) (w 0xdbe0d9836f1109 0x1eea35ec5c70d79 0x171c19347bf898e 0x1f2e08180ff020a)) (q (w 0x10bc3df845510f9 0xf6c48e47d18862 0x4243148b8e87b7 0x2bdc3af87d10c8e) (w 0x1ecc40784ef07e6 0x10bc21a824b0a8a 0x3fc2e3888d045e 0x1cf23e8c103020a))))))) (q (q (q (q (w 0x4143e887f509de 0x22342a2810301fe 0x10bc21a824b0b8e 0x1f5e2e3888c8e7b) (w 0x27441628bd51095 0x4240df87d50fae 0x29e42e48269110a 0x2bdc4b788cb044a)) (q (w 0x10bc4a78c6f0f7e 0x1f443fa87b30862 0x188c2a7880f07e6 0x41408184ef0e7a) (w 0x1b2c3dd47d581fe 0x153c27787d50066 0xfcc39e86230f66 0x40c08280ff101e))) (q (q (w 0x40c2e38a7c89df 0x14223ddc0ff020a 0x1eec46586cb1a02 0x10c421785c9110a) (w 0xfcc3e887f50f66 0x1cf42e18a27101e 0x142607f81050206 0x31bc2a987bf1701)) (q (w 0x14241b78033129e 0x170c2938a270396 0x1fd440783f309de 0x10bc39e86230fa2) (w 0x40c08280ff0862 0x2bbc40744ef8f66 0xfac3e388810946 0x2214082810301fe)))) (q (q (w 0xed42f145098b92 0x2dc4353823b046e 0x234c41487ad0ae2 0x178e22e87b312de) (w 0x203c0e58d2b0931 0x178c18f85270a12 0x172444285c7111a 0x10cc21783eb0f8e)) (q (w 0x3fc08281030c46 0x4245c7880e863f 0x1fd43e584550e1a 0x10bc18f887d129e) (w 0x1ecc4b7862d0862 0x63f 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,846853145456902603783295647751),(1,1753174),(2,14499438098204019736582),(3,136903090692231),(5,9664774160),(6,28),(7,24846642993039092099235815724867576661325478240270),(11,302092130261716851470801289258),(12,6937391257021560563716393039151176),(14,1490998),(15,1035919732711039073),(17,824254949344993395),(18,309521886228307428461947265056),(20,127008760848519),(21,109413756493959),(24,1585329197751590944),(25,11677450286),(26,13893034107),(27,123153557545056),(28,34155991763778153507840032),(29,1040456322922233970),(32,63144820480378558836463402985368027192),(33,1941645),(39,34155733468823775514845216),(41,1876091),(53,128655277023401),(54,13577348635934797389872),(55,639039),(56,136353871487096),(57,2535603293493525574021990295494688),(59,1040449723637612658),(60,132506654990537),(64,37783285803524144297918512),(65,136355549880457),(71,8523413693231168536719),(75,34155991682703462462791694),(76,436943330768375441550184362326044099100704),(83,14429659225),(84,16643973175),(86,968375636992401550),(87,1121523315976298665),(88,127008023109777),(89,1053921485226065969),(90,1360506088666468117771709131969922420200177693),(91,37783433399998032458006588),(93,16174932113),(94,873798944769187991),(95,16711868569),(104,2474746158743814245579244886499345),(111,72846045561347634715885710),(116,13020487814),(117,13020520582),(118,13020586118),(119,1859718),(120,16174211127),(121,14905419600110310195234),(122,9150666051479267721350),(123,13020536966),(124,136352462463110),(126,131953543487632),(128,302093943761135739556973633568),(131,8412526041763293757582),(134,1040432681274695833),(137,589387338420411847595855157372424506458126),(138,10847144907794660253702),(139,50184320141681686332046676450519367720),(141,1121523314097250473),(142,302093943650396722822002491424),(148,127006680727726),(149,8486326528305781588083),(150,1414224299426275378),(151,128658095595686),(158,68915929878990512597590166),(159,15704932475),(160,126451823632439),(161,74962256293718161173700783),(163,766339072725140696806631738179338789467939835910482624546),(164,127008828481743),(165,1121522765482598606),(166,277330306866150144393750110242),(169,2170465435547780508135207559380998),(172,78620316352528),(173,747768377314694182871715069966),(174,10994736881380184383498),(176,11678351531),(177,7986438199),(178,15704899755),(179,76171182126793002634829856),(180,2312442299146564760276648040136722),(182,2393596706639118028016075976294470),(184,123708951339206),(185,1843261),(188,1026919682966642856),(189,69823804974949733793914995),(190,129207784341672),(191,15772033197),(192,123709487775768),(196,1117021914566426743),(197,9150598488134645391418),(204,91282754466637057448337422),(205,100617059303559),(208,563014832191529019),(215,13577348635934796931113),(218,34155954825249060334985233),(221,11806461176816637050897),(224,9150638971600273064049),(225,37178786004719637736349714),(228,760209090287612127810839824327350054739793551167175573538),(232,1080977170468036632),(233,684626315781218328),(237,127007485976711),(238,1035928528602734689),(239,127005338452103),(240,100617462112370),(241,2039931),(242,1445717609303105568),(243,828762948562706567),(244,9187537021625127215218),(248,16913031291),(249,36574175471421785496559638),(251,5030488237823596789898923267588120),(253,37783396492997433869426717),(254,15168094322),(255,37783396492999086156791868),(258,37783322453789322389086250),(260,4353913519544891490351),(261,66468904587845151171269833536622198834),(267,1080917242319331386),(268,1932097572362125344),(276,6127193109887676862546272231309878979940887817534254212235298),(284,277330306792439746886575341625),(293,16376414322),(299,127006613561511),(300,11585104750433446281258),(301,101167352037529),(302,129359563974567723213783055),(303,1414197357163462698),(308,828762948831068275),(309,114852565098911132379734061),(312,35667481124709817955647517),(318,13087719538),(319,37783285803524145505853482),(337,37783396492990288788684832),(340,36876591425277632912424992),(345,3549731202525455117081513285845047),(347,1040455772629557383),(352,297137346941367964621597106216),(353,932345739992227975),(355,8264825939997686505495),(357,15089945614031377539106),(358,1085494518219399373),(359,1040432130981970062),(360,1058472919313989746),(361,113811735830679),(363,129207784562883),(365,2474746158742522842872102496026657),(368,963883583378350214),(369,1035946125620854927),(370,10201727009),(371,1711436585461702685),(372,4501537039218326855722),(373,824254950284402785),(375,2515288693821595278891962281033762),(376,139104932872306),(378,10201022497),(379,302093036955874363870313447449),(381,1044962121035997319),(382,14564319433),(383,52178486683627208446127590441239322671),(384,71032915325061543570718834),(385,15168061554),(387,269894505384981744420605149194),(388,1486246156249423882),(389,127008090284239),(390,15938482319629830635534),(393,136351656902713),(394,16913309819),(396,2393579378198688042830735677243409),(398,139104932479090),(399,69219305171637225263120494),(401,4612235516959514820640),(402,765690009562366001),(403,9150404814659709632569),(405,123154967085089),(406,12322920481182758551622),(407,132506923409578),(408,12322920481182758551566),(409,97863179329587),(410,12322920480632667160590),(419,8634085150468600701017),(420,20273181399470014398338269855978340385),(425,9187514500331140137160),(428,315040928928148912577192491121303717003124014466793506),(430,1585349540327464992),(432,1072111387911905331810694070286),(433,132506252337294),(434,767559398716689967781463138326),(436,36876591393749136381837329),(437,15101190289),(439,125909181276207),(440,11585104780670083227703),(441,517249969382011715488146614414893856129090),(442,1271282688770091462077457424766480533688680471),(443,156341414694711391951317054951014067583323612843953179340139036706),(444,1711436585998639164),(445,114363101986887),(446,13577312605488510787601),(447,5111761502068838966858920464171056),(450,1657386792259280913),(452,14429577351),(454,299617157098853710880324583456),(455,1950091078002802717),(457,1053956124540526727),(459,131957100494959),(460,138548129783824),(462,8855364976076176875535),(464,12618104419557713788998),(465,6937153591878675694053589070266447),(466,12618104419557713690646),(467,15100502131),(481,1062978720179241074),(482,1400686558281351210),(484,36876591438807674791641120),(486,103367622220589221632466969),(487,134155586650226),(488,129208119828594),(489,129208120270962),(490,8523413693780991590574),(491,1441220604195176480),(493,15101255833),(494,127008023109721),(495,3481903),(497,1040428282691068039),(498,9150593986187909857430),(499,36876591438788431794528288),(500,15705333875),(502,302091525540345435699743744032),(503,309519165923789306371334471709),(504,134705409581170),(505,125909181374523),(507,106394622638968621897539616),(508,12987052816778052313120),(509,118210520572055),(511,413517614572544475798121668658),(512,15436898419),(513,193520556769312),(514,193520556703776),(515,1585320401054597152),(516,12987016787981636993041),(517,118209245290641),(518,127005875036275),(520,37783101309046964621672465),(521,15100510266),(523,11677851755),(524,194620672491619),(525,194621209362531),(526,194621209395299),(527,100616455241843),(528,2474753588802491933437855785222176),(529,9298239943588489093232),(530,76171477031524700146016371),(540,36876037883342183842832395),(541,276878198174164375577057872769416134793868303904604194),(544,10884029392041627942946),(545,96768768688143),(546,302091525577423581877648089105),(547,1414193508939948087),(549,7261558255355645833790912595812422),(552,1445718706331541559),(553,138555109695602),(555,1121496924475826326),(559,9150593984532468097113),(561,4612217503660516982826),(565,13282160193960348811304),(566,13282196230454150496295),(567,59822521210100598451419113466395688998),(568,136905372786883),(569,8523229028602338467990),(570,1878064270559109175),(572,16912441372),(573,1117020816129196200),(574,9335110974215340597362),(576,11806479219253901197359),(577,1032479775976014689914732372018),(578,1139547610694869106),(580,109411956121223638827786285),(581,1139534962821079154),(582,1121520564311597170),(583,74962256293718160435232903),(584,129208119804018),(585,528168414049450039019427508702675732840482),(590,127008760782983),(594,4612194984013112664096),(595,11585690244223527698479),(596,1035946124077219919),(599,1414197357230645290),(600,14020088512500852465771),(601,136353804116083),(602,343044507361435821431098541716338131845176),(603,118759537975382),(604,792351447766887042227961823264),(605,136354877857907),(606,139103993348301),(608,8892375592454766067885),(609,1135039063399170220),(620,9150666050926625734753),(622,127007553347785),(624,1035941171979771982),(625,1117005965272440910),(626,3549773292486015935136185903964192),(627,16912441459),(629,828762948495548531),(630,123153557643360),(631,15369773088),(635,13020217458),(636,1040455771153162409),(638,8670902055433397133427),(640,9150625510283239874695),(641,968374536943755379),(645,136347495702561),(646,16980467938),(648,10268844167),(649,1040455772629491847),(650,136351656632435),(651,37783285803524145908678718),(653,13651153631026661179442),(655,1042382087290686635943903289382),(656,9298276019114752237646),(657,100616455118963),(658,1058473471284396146),(662,100063813460022),(663,7627107075843421453935468731629620),(666,13724918087124272185396),(667,13724936101522781667380),(668,307042983687456028022492430370),(669,13087236211),(670,8892357580805170053314),(671,4501275802401587413024),(672,1080992556718088235),(673,1080990366620901488),(684,123314861355260900778098742),(686,4612217505309784399904),(687,123707340300430),(688,824254949143666803),(689,911198830801367131686362013713),(690,82471493050457),(691,131957033476273),(693,3947873480190300905486),(699,41875347376085838180652288961900167200),(701,131957100691567),(704,302093036955874371018078552089),(707,14429503542),(709,15704481907),(714,517290344743235864994702917160069933506608),(715,14429839393),(716,13577312605488510992431),(719,128656685785146),(720,70730646467682157329858598),(721,500915584819742856622223042931777964703778),(722,886435798775101724901966823471),(726,1117024664419229808),(729,279807697917600054932044038176),(731,1925349),(733,13577348635934461648913),(734,1909593320134131774),(742,14351864145614343323654),(743,1035945575932084358),(744,14315123789751604543522),(745,2312442300355490579888528234397714),(746,14942159955973048975366),(747,15089733908562725388294),(748,15089887040847405711394),(749,127243796441494256620191782),(750,3023169),(751,36876591425296875976638496),(752,3547451),(754,51513548157273642833525578956932497448),(755,3186959),(757,3514641),(758,309520677081063829605806628896),(759,3547417),(760,39881383643385000973181831203537764384),(761,11806425144171730042905),(764,14499591230488700059682),(765,14647165183078376472610),(766,14794739135668052885538),(767,36876591447820370262286383),(768,1117016414861140025),(769,13873054991866661765176),(770,3186983),(771,297137347494716231541116469282),(772,1540348728224276502),(773,3350823),(774,2150183023526277184971203076702218),(775,1040445325188653191),(777,33247673864889770906533920),(779,108202661326189092844003375),(780,1117019159411531835),(781,131957099716666),(782,3547439),(783,1396182408629731366),(784,1589804757080735776),(786,13245271208861257801798),(787,27587070084458534076700648891946116545352124661794),(788,3383607),(790,3449143),(791,31435871654542306642878486),(792,2810167),(793,3547447),(794,614054529363309102598229131288),(795,3350841),(796,3383611),(797,932341341542989959),(798,139104864895009),(799,1117021365884346474),(801,1080987069696835665),(802,1097795),(808,3547457),(809,3187043),(810,126457662529583),(811,1945622117153095742),(812,5276318300864011173935),(813,136354810748983),(814,15032860705),(815,15052993570294320398402),(817,13960339502),(818,13087473697),(820,96723216163137272446173216),(823,129205636636817),(824,3514703),(825,302093943761104214360051925048),(826,127008023109713),(827,52178486683627208409220590944779624481),(828,3318099),(830,9529729047),(831,15033630753),(832,3449175),(834,3514711),(836,126456051982423),(837,15436136550),(842,132505043869838),(843,37177678956864890151895065),(845,9187505488733838868674),(846,1053925883138138136),(847,810742502202146849),(848,16107225200),(849,1053965471932342368),(851,20771662187728113116807957306676150334),(852,824255500577480846),(853,309521584070535899066608844832),(854,4612122915973915672605),(857,13319008618069786681350),(859,1097756),(860,126458870415393),(862,126459206967415),(863,3416427),(864,3481963),(867,136349106503713),(869,4501537040867594199072),(871,15704572010),(872,1117024664486862982),(873,15705358563),(875,824256598410469415),(876,517290347014873168546452333244546512527408),(877,126035018231867061119369266),(878,302093943761104205012525252655),(879,4501469454986541129742),(881,118211392954503),(882,3549773292486680117002031182831649),(883,3449203),(887,138553498493024),(889,36574175471427284195606553),(890,122408203798455938494070850),(891,100616052613262),(893,11806461196059500052505),(894,36574359997414816984006688),(895,36876591438807675395760190),(897,4605264516216032274536673765178836418197733410),(899,123708950978702),(900,123157047533601),(902,1876082),(903,2914855805465093472273),(904,15772172422),(905,131955220668463),(906,1116992772810154000),(908,131948845064250),(909,128654605861006),(910,96723215973965194959642656),(911,977398780709625990),(912,1441184320109936669),(913,127008761258150),(914,4169216388078565064718),(917,36876591425274333773430801),(918,11806425148020893351983),(919,13577312604388260962351),(924,1117010364996706320),(930,2268186199442754564727258093727056976563451075708653469730),(933,8265105228602035347534),(934,10201645080),(935,544988885387018265),(936,36876591425275983040847889),(941,4169450602749730611232),(943,11806461176817912307744),(947,36876591425277633180926000),(950,1117019714201510003),(951,304564685535858085533243981838),(952,1031423281989541991),(958,1445722007349682208),(960,36573585103540088656551968),(965,2535603292586831209316518724091946),(968,11806479223652149010464),(969,1693419988264460376),(971,12214911030),(973,1097786),(974,279807698323392386409846669344),(975,792356587177355422850800287776),(977,13825523790),(978,138554573103215),(979,14315123807345938333762),(981,15033483360),(983,1860049875405430843),(985,1876031),(987,14056981996249688064074),(990,8560320698772996087910),(993,16644096120),(995,1135006073687965820),(996,14315123789751940145186),(997,125909182365753),(999,1441184319908610073),(1001,15571148995),(1004,2064445),(1005,138554572234864),(1006,114859538477082701292068893),(1007,792356584151810166637734625335),(1009,14905419600110645796898),(1010,916113412504594915006008279122),(1015,126458199982199),(1028,1008923972396064826),(1041,14497112150),(1058,1117010369157455950),(1071,871584749544235018415329902624),(1072,8634040080387332194393),(1073,9150666047630171045977),(1075,1441214007192444960),(1112,7383589410300383433029353218596896),(1115,12322934001327489499206),(1117,13208400242012188368931),(1118,125358889902274),(1119,13893181582),(1121,131956831797359),(1122,3383655),(1123,4501550551666140766240),(1124,9150621011627119288416),(1125,36876591425277633180860448),(1126,337599989490908798379657651128918052683808),(1127,113813211979918),(1128,123707272855606),(1129,3449209),(1130,3088705),(1131,3088753),(1132,517974434314149943),(1133,3383599),(1134,12215238702),(1135,9664471073),(1136,299617157098822180734593597472),(1137,13872496542763753201752),(1138,1860053724233056318),(1139,3088695),(1140,1441220604195176496),(1141,302093943945630209039195947064),(1142,36876591425296876513509408),(1143,302093036956032012399877275680),(1144,299614738804488115304308080678),(1145,2892091),(1147,3481959),(1148,4243233078742872473638),(1149,128658095661223),(1150,68623707732133345900019043124610875426),(1151,15839617219),(1152,74962256293719262832951494),(1154,108202698242195238399959087),(1156,129758144512043),(1157,11142297321521979711530),(1158,2535581007247017824929279593553934),(1159,1441214006924009504),(1160,1927607718643613758),(1161,13892698183),(1162,131948912025659),(1163,113810192146567),(1165,13872496536165609562167),(1168,886400735498758529248056172582),(1169,8855491110951476633678),(1170,136354878636151),(1171,1117005969499996217),(1173,2535603291075452357670174126899247),(1174,136354878374007),(1176,11142315338119512449038),(1177,1425471),(1179,8356652372350208401395431885897760),(1180,9150666051477992497287),(1181,596758131740044746872449204366),(1182,123705125642382),(1184,69823804979453883109982342),(1186,8486322025257252274310),(1187,132506252337287),(1189,14497276099),(1190,2629947),(1191,1044962122311065775),(1193,139104396075234),(1195,14362394710),(1196,16912531580),(1197,1441184870067208224),(1198,3514721),(1199,2892097),(1200,33247673864889770638049294),(1201,3481935),(1202,1080962878159519856),(1203,3416379),(1204,436893148279865373),(1205,123159127375905),(1206,127008023118031),(1207,1891578921624649790),(1209,13577312602188029493265),(1210,8486511180284925698087),(1211,1008884938055467054),(1212,13087727702),(1213,954875284611940486),(1214,36876591425296874567237661),(1216,37783174879837282938126358),(1218,3383639),(1219,3088727),(1220,1135043459901522039),(1221,292183168969494213759305252886),(1224,3947873480190837784623),(1226,1040432131183337622),(1227,139103523373250),(1228,9150593984536427307062),(1229,2892119),(1230,3416445),(1231,1117015865104793657),(1232,1117015867252465760),(1233,15235211415),(1234,113811266068650),(1236,136353804116026),(1237,3579064701155749003296),(1239,118209782136966),(1240,14430003350),(1244,128656685883470),(1245,896312544523829383),(1246,3383631),(1247,34155733468823776454246414),(1248,2941271),(1249,113648177709826064551198776),(1251,1117019165250486383),(1252,15435874365),(1254,297140974714950986839901093940),(1255,15503745190),(1257,13892968582),(1258,1117021358501781547),(1259,8634112177563386011744),(1260,1044962121572802695),(1261,136355146326136),(1262,16913350779),(1263,3481969),(1264,131957100232815),(1265,1026944424662982850),(1266,1053965465556877359),(1267,1053965469784858720),(1268,3383659),(1269,1040445877024571527),(1270,1085463728604979342),(1272,35967609385070096604725262),(1273,11806479189566281744401),(1275,3383667),(1276,37783433390962792502591520),(1277,128658296496230),(1278,302093943945603184142896840760),(1279,128655075270710),(1280,1080992560945946667),(1281,11843359167465380003882),(1282,13893132430),(1283,225993278109537287556041821817481411195216556070158342),(1284,13872496542762679066649),(1287,747749033136291575730863915022),(1288,1117021357562339383),(1289,1080943079298834479),(1290,33247673864889770906484750),(1291,13355929156955920621615),(1293,302093943650351673080155619353),(1294,136349642858551),(1296,37783396492997435614281784),(1297,98967590600762),(1298,123155503128600),(1300,123151745261627),(1301,106664977424550),(1302,96218006077575),(1303,96218006102151),(1304,12655011434997830320184),(1306,886400735498758529246915125295),(1308,15772008547),(1309,136351656632378),(1310,8855473083357954695207),(1311,886401642377635721902182555727),(1312,113643491687327865483493432),(1313,136352528539703),(1314,916112505662629218849355423799),(1315,1135033564296872055),(1316,4612217503660516966432),(1319,8855473096552094556231),(1320,9150512885652569923662),(1322,213862662881379),(1323,106664776032399),(1324,873795096478572710),(1325,1085474174569652390),(1326,4501550550016873332768),(1328,113257952993358),(1329,1026944424126046402),(1330,13892706350),(1332,4868347809888058541707421242818592),(1333,131951059410991),(1334,1116976276981882938),(1335,9298122867041077305433),(1336,123314123386405014953541657),(1338,14429773959),(1339,36574175471422334782791712),(1340,3449191),(1341,127008023109774),(1343,125358755643542),(1344,13960339631),(1345,8412728726839155589314),(1347,125359426699458),(1348,14430052502),(1349,118761685901513),(1350,15772434475),(1352,131956428636193),(1354,136904298913975),(1355,13893157039),(1356,8486326530506415587462),(1357,2028404386284037923462673126735878),(1358,1117024663345487984),(1359,131957099815024),(1360,7600743172038122463310),(1364,1117021364273741935),(1365,1135035762783256687),(1366,302093036955874368819055443990),(1367,8523413693231168536710),(1369,127000640020519),(1370,302093036955874364420471996454),(1371,8486470661088325591190),(1373,302093037066712476842067476512),(1374,37178933312941155351314464),(1375,923334690366144648),(1377,136354877857850),(1378,11806479191216153165853),(1379,13356005721448725102666),(1380,127008023109807),(1383,1040432681274695830),(1384,1873564523115167806),(1385,127008023109782),(1386,96217536315537),(1387,113809722359953),(1389,1360149213027319846),(1390,9150666051478059868354),(1391,118209245347975),(1392,1035946125620854918),(1393,1116971880411979792),(1394,106664373108870),(1395,13893132463),(1396,1441184319573041169),(1397,1085494518957400233),(1398,4501537039218259673130),(1399,563014831990210619),(1402,127008022642823),(1403,36876591425277633180925984),(1406,1135035757279698987),(1407,35667370444245375698337821),(1408,126458870587488),(1410,138554573152482),(1411,14497276039),(1412,36876591425296876513509401),(1413,13960339591),(1414,14430101639),(1415,846853145456902604333588840518),(1417,1135039063265132748),(1418,13208413754460270772294),(1419,20273181399470014398342774004623081489),(1420,9150666051479267893455),(1421,1121523315976364201),(1424,226505905537056),(1425,277330306866150144393750085666),(1426,100616052547719),(1428,8265082711149895884847),(1429,2535581007851665260734022372622370),(1430,1909594969401573435),(1431,279807698175818433819901820960),(1432,13893157009),(1433,1080990362393010288),(1435,2744641),(1439,1026919682631073959),(1440,14020088513050675388523),(1442,15772434637),(1445,113811735707783),(1446,1008920128266698848),(1447,128652525133840),(1448,37782916796570231252451357),(1449,454635521241498861165649090654472680030274),(1450,36876702119275416187813944),(1451,127007553347719),(1452,302093037177474018173520592958),(1453,127008022913159),(1455,111225640025575111036100625),(1457,13892198415),(1458,13577366650333239713809),(1460,15704572027),(1461,13577366650333038239821),(1462,127008090284167),(1463,118761685827719),(1464,36876702132791713634910270),(1465,1425454),(1466,4612231017211600814140),(1471,1585320400987529296),(1472,4501537039218326855730),(1473,15772434606),(1474,1441220604195110944),(1475,309520677302469789538792636433),(1476,6494019569317285339151),(1478,1040455773166624934),(1479,11437499272096421175334),(1480,1053968771004162154),(1481,125908511481958),(1483,14430027799),(1484,1121524412602171542),(1485,13892116495),(1486,304567403884890722625290289184),(1487,113254932652091),(1488,968374537145409671),(1489,96218878623886),(1490,8855446079355061403737),(1491,12416393279),(1492,123705327009934),(1493,14429921343),(1495,138552290533454),(1496,14429905030),(1497,123155503333409),(1500,36876037923889975262691350),(1501,1080990368768385136),(1502,11745222672),(1503,747675611052884017),(1504,118209782218897),(1505,8634112154473641828406),(1506,126458199466012),(1507,963853889651286074),(1508,96768768532615),(1509,8855364996965891448886),(1511,13577312602188096602159),(1512,15053101674829869383732),(1514,123708951093393),(1515,1053968764360220730),(1516,1116976276444995642),(1518,1116976279464910935),(1519,106664977424518),(1520,767558490878627126439754121235),(1521,1117015863091470423),(1522,100949106403997718168330257),(1523,1117015867252736089),(1525,100615381368918),(1527,255044967790932805511861764118),(1528,96218475708494),(1529,123314123386405015691821122),(1531,91819959500935),(1533,127006613635255),(1534,9298086833846011830353),(1536,1121496924677357718),(1538,9298194954321929101383),(1539,15503909047),(1540,37783101309056311812915232),(1541,1035946125621125254),(1544,9298276032309361516649),(1545,108203325476538536287526950),(1546,106664977424559),(1547,8523269560998783475854),(1548,1080987063321100335),(1549,123706803404945),(1550,9150512881256066572303),(1551,1945617167941230624),(1553,9150639029324163661929),(1554,6774919088359350094986369808326673),(1555,1585333595798167584),(1556,12322888959833724805134),(1558,124806650757288),(1560,13960339651),(1561,113643491687329515422146616),(1562,132502896590993),(1564,101167351849095),(1565,1040432681274720431),(1566,69823804974949733793865862),(1567,886401642488316187993707397158),(1569,2393604138813194525759505223508000),(1570,4868209151535903257248873954377760),(1571,1040449723772100783),(1572,11437499272096421175318),(1575,8633760842366491402264),(1577,9298194954321861992519),(1578,79173092532240),(1581,83571139043352),(1582,927840490828922958),(1583,128658296397871),(1585,128653062004760),(1586,1117010365533331514),(1588,9298167937122211668057),(1589,1053942371987087403),(1591,1035926881885814886),(1592,9150620988537844391975),(1593,12987052816778589241376),(1595,55500299371676765250809424672625123375),(1596,6774938895399978805198602399047727),(1597,1414197357230645298),(1598,968380583989420183),(1600,1855545175393804320),(1601,96723363782084074471358512),(1602,128656685785135),(1605,15705317499),(1606,131956832059503),(1607,8486466127797655748697),(1610,1135035764393869423),(1611,1035951073422860384),(1612,1135033563760001135),(1614,128658296397882),(1615,113811198836886),(1616,128658296397852),(1617,1414224299426283579),(1619,69521647356566916585554114),(1620,15975362285431414972430),(1621,128658297176175),(1622,131956831281210),(1623,1080990369439408224),(1625,126452092526694),(1627,13893156879),(1628,131949650665584),(1630,136347697217651),(1632,1117015867252219962),(1634,1008885487811043375),(1635,128657893843040),(1636,1117024664419237999),(1637,101167352111162),(1638,100949475365906288218857486),(1639,4543636121564092401994488598618144),(1640,594280737700024120413256015904),(1642,1085468127255675049),(1643,126457662529594),(1644,1414197357163397149),(1645,1589837742698094634),(1646,932345738918305937),(1648,8993382433),(1649,1445722554622238770),(1650,27587070084458534076708077136792317092154812219426),(1651,4501537037568992231471),(1652,11585361481450796834863),(1653,118211393020039),(1654,235851754438688),(1658,15704481820),(1661,1040455772025577647),(1663,36876591425275983107956753),(1666,11806925066271363366944),(1667,1053965465556934752),(1669,1670902539883495486),(1670,594273482706125264357905784864),(1671,302093037066743997640271593519),(1672,13577312605488510795793),(1673,15827837887833084313622),(1674,302093036956077053893306466346),(1675,1585329197751205905),(1677,12987016787981637378080),(1678,1040445325121503367),(1679,136351656132665),(1681,12986944724889504055321),(1682,1072093252290387489711737659424),(1683,37783285803525792155828241),(1684,1860051525008474171),(1686,4501523528419377602602),(1688,34156139337725794039750688),(1689,136903627317383),(1692,173179591589920),(1694,15704481859),(1695,299615645461932311582263738393),(1696,2454451369739991001203995012620310),(1697,128653129293930),(1698,13577366650333239574575),(1699,1927607718643613743),(1700,1135039055814598703),(1701,594278926599015239825683587153),(1702,138553901146214),(1703,12322933991431280402446),(1705,69823804974949733793915053),(1706,136904701403248),(1708,12618009843414642122777),(1709,136349642866745),(1710,188572754444320),(1711,1117024661197946937),(1712,9150666051479267893383),(1713,126456051982394),(1714,11806479223651947700256),(1716,5030631862445306618670890688569376),(1717,299615645461932311582196629529),(1718,103367511472571335861485647),(1719,1135039062928752751),(1723,74225155842137),(1724,15033565217),(1725,138548666654744),(1726,8634004010904221769771),(1727,16912441445),(1728,36876591425302372192575535),(1731,1121523313090437255),(1733,1117015862554853409),(1734,83571004350492),(1735,136352462463127),(1737,127006613626937),(1738,91277847448039477437923375),(1740,8892204438073719857297),(1742,103367622220594720331677766),(1743,76171182081748212751130656),(1744,16107044925),(1746,75264487717037240870101024)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2400356 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc7e18f859709dd 0x253c3fa85c70cb5 0x10c4217831f0d7a 0x1d9c1f9880e863f) (w 0x1f2c2e3888d0a96 0xc7c019836f0fea 0x2c944bd431f8f66 0x3fc15a81050d3e)) (q (w 0x20ac15d82b90206 0xad618f84ef0186 0xae61f585c90f49 0xfac15c83150569) (w 0x41407f8770856b 0x99c3d9870d16ea 0x40c07f87c7101e 0xae62e2888d020a))) (q (q (w 0x8240e58b75079d 0x99c3d98435085e 0xaec2a2870c8577 0xcc24b8881082e) (w 0x1f1c40787b30866 0x2234082810301fe 0x96215dc42f0b8a 0x120c4b388811212)) (q (w 0x75c5c782b30c56 0xc9c078870d084a 0x42415d894f0fea 0x171415c887d08aa) (w 0x14c2198431085e 0x3fc3e3880f04ce 0xace2e081050206 0x9a215cc2650f05)))) (q (q (q (w 0x22341758673044a 0x4144a78c6f0b7e 0x10c408180ff085e 0x14c15a886d0f66) (w 0x9a638682b3110a 0xaee11783b90841 0x21b418ac0cd0f05 0xaec3fa431f856a)) (q (w 0xad443687b304d2 0xc7c159888500a6 0x1c342df888d0a8a 0xdbe28184d884d3) (w 0x21b4218842f129e 0x212a1f9c2b3056a 0xfb457b8b930992 0xacc44280530f66))) (q (q (w 0xfcc3fa83270572 0xc7c2a2826910ba 0x41407f85bf111a 0x9a6386880f0206) (w 0x22342a2897d0f05 0xcc0d984cb0b7e 0xad443687b304d2 0x203c159888500a6)) (q (w 0x1ef43fa42698e1a 0x220215cc5510a9a 0x203c13385b7016e 0xacc44280530f66) (w 0x40c07f82690f8e 0x10bc15c4053820a 0x14e029870d0862 0x14c01983150949))))) (q (q (q (q (w 0x9a43e385b71102 0x40c08280ff101e 0x221415a886d0f66 0xd6c68840538566) (w 0x40e029853c81ff 0xf9a082cd0710dd 0x9a640a88110a9a 0x22ba159cd131221)) (q (w 0x5046b142b598d2 0xae602982bc8283 0x2a0a15ec053132d 0x14c480431580a6) (w 0xc9e029869a863f 0x298a1f6c0531179 0x14c53f43f380a6 0x10be0298ca6884b))) (q (q (w 0x24ea218c053150d 0x14c083443380a6 0x5e60298178820f 0xc0221ac053167d) (w 0x14c09e430180a6 0x14e02989e2827b 0xd92241c1f90605 0xa743f243658112)) (q (w 0x55c68a44998536 0xa7414c8b73082e 0x200c13b847f1a7a 0x53c221833489df) (w 0x3c44888d150ce2 0xa7414c82971a7a 0x110e13c84cf08fe 0x2974284c5c51079)))) (q (q (q (w 0x19c419a832d00ce 0x9e414c82971222 0x1ccc0788d3d099e 0x11fc22181a7038e) (w 0x297433e8210865b 0x6342e2883d045e 0x18cc19a8045030e 0x351c32b8d150ce2)) (q (w 0x9e414e8299052e 0xcb410088dd099e 0x11fc69e881d01e2 0xcb6193830a830f) (w 0x155c41e8821059a 0x27aa166c2950a96 0x17e02f860f0a0a 0x11fc14a82570e35))) (q (q (w 0x61c16684ef00c2 0x95e1eb8802830f 0x1d7a166c5850931 0xe2c081433584ce) (w 0xa742c68a448207 0xb64081438b8536 0xf4c0fe41038616 0x8040c388310887)) (q (w 0x12663568776830f 0x135c3e6859704ad 0xee4410830b103a 0x194437c85730762) (w 0x14ac37589f716b2 0x21041178585059a 0x170413c883d104a 0x61c2a885c50b92)))))) (q (q (q (q (q (w 0x1d520c3c29b053a 0x172441283cb014e 0x209424c85c5107a 0x29e2e088410b92) (w 0x155448885891005 0x2140618c9e859b 0x1f3440e821104ae 0xb3426a84d3087e)) (q (w 0x194431986f91236 0xe8434389850d0a 0x8bc05388210772 0x9e441e88251082) (w 0xa5c2e285c90b82 0x61c41685550536 0x61e0f1883c814f 0x180a096c12d093d))) (q (q (w 0x9dc40142cd88b6 0x126653c896e887f 0x132c14e82971469 0x2d62282c0a7106a) (w 0xa6c14e85850a56 0x14f60b5860c8a4f 0x21022cbc5c31049 0xa0449585b78b7e)) (q (w 0x1f340d988030996 0x8122f1c0a7106a 0x12141e98841151a 0x20f40d985e31062) (w 0x16a40a085510a96 0x1f3405388350402 0x165c42042059006 0x23dc3388b2d116e)))) (q (q (q (w 0xf4c41685050d5e 0x80414c829703fa 0x29c41a87cd0996 0x81427788311006) (w 0xe2c2c68d0a8bc7 0xa0410285e30717 0x29c41a87cd0996 0xa041c542059006)) (q (w 0x29c41a87cd0996 0xee42cb45e39006 0x155c14d82970742 0x22dc2cb46039042) (w 0x18361e98b828b2f 0x14144188623905a 0x23dc3e684ef0bc6 0xf64185465b8d06))) (q (q (w 0x5042ab80a91042 0xf66102881d0402 0x188a33ec3eb1081 0x2cb447b86238a0a) (w 0x178c41885c31082 0x1f3426583d909de 0xf6640180a7106a 0x78c4b78a790c45)) (q (w 0x20d43e684cb0502 0x13bc41885e3014e 0xa6c14b8d9c8503 0xf4c6b089408c47) (w 0x1a6e45f82bc8d07 0x2d7c420873300ae 0x231447b86d5165a 0x2084341882d0a0a))))) (q (q (q (q (w 0x20c4140883d0c46 0xa5427785e30cb6 0x20d43e684cb0402 0x81440e8803014e) (w 0xf52140c3d9104a 0x5042ab88210292 0x81440e82010502 0xaf417e8a8a840b)) (q (w 0xbf658686448503 0x210458a89c10c05 0xa5c0f18589107a 0x200c0538835053a) (w 0x81c061872087b3 0x1944042844d0182 0x25bc32b82b314f2 0x1843bb880307b2))) (q (q (w 0x131c14d829d052e 0x8140538835105a 0xbf4410832100de 0xbf613b838a840f) (w 0x20f41c5c5c71049 0x29e44b18b15116e 0xa6414b896f0b7a 0x9dc103881d053a)) (q (w 0x29c41a882d098e 0x1abc338859687b3 0x162441e8841162a 0xa5c40183d903c6) (w 0x20d4416829d0532 0x81e103881d014e 0xd2c06689bd1641 0xfac4128777116e)))) (q (q (q (w 0x200a1ecc299052e 0x80422144ef8b1a 0x81c2778d3d0a0b 0x207468e86448b2f) (w 0xa5c2e18825116e 0x81405388350532 0x3454338814f040e 0xa6440182771222)) (q (w 0x20c42628597053a 0x19122f1c0a7106a 0x180e103820503b6 0x200a0b8c1710629) (w 0x180c40e84c905fa 0x81c22180a7106a 0x178c42042078402 0x13142de86c1158e))) (q (q (w 0xa642cb82071062 0x10fc0538835053a 0x1644678326840f 0x2d9440e87330616) (w 0x27a433886d5116e 0x110c4188ac70d86 0xa6414b85bf1082 0x20d4100829d052a)) (q (w 0x152c41e8551014e 0x155441685571042 0x20f41c58205040e 0x10c2053c2070a96) (w 0x14a102c3a905aa 0x14e14a8205052a 0x1ddc41a87b705cd 0xa641f588410b92))))))) (q (q (q (q (q (q (w 0x8163068831053a 0x1b04103cb2d1005 0x152441884c5158e 0x21040a1883d07a6) (w 0x17242e188350b8e 0xa640298821040a 0x29c3f4829d052a 0x151c47b820680a7)) (q (w 0x170c41e8841162a 0x172441a84c70b8e 0x14c416829d052e 0x16f41dc818680a7) (w 0x22dc1a5896302da 0x9dc14d8299052e 0x20c20b6c4c91006 0x2b1c08f843507a2))) (q (q (w 0x92442081e10442 0x20f43aa85bf08ae 0x2141d086230776 0x25bc15986c10d02) (w 0xa7414c82970b7a 0xd402988250536 0x3aa08fc0a70fd2 0x20c41e984910a26)) (q (w 0x47c26584c50f9a 0x9243aa411f852a 0x20f408483bb0442 0x21458a844d0742) (w 0x25bc15988f70d02 0x47c41684c70b7a 0x9dc0b6881d006a 0xa6c14e82971006)))) (q (q (q (w 0x14c41280a70fd2 0x3ac248411f9042 0x3343bb416d852a 0x1b1432884b9030f) (w 0xa5414c8267158e 0x20d405387e9053a 0x200c0b688310b6e 0x29c3f4881d000e)) (q (w 0x20f42da8053104a 0x47c2a9882d0a92 0x21020b6c821106a 0xa74102cac707b2) (w 0x209445b866b0d7e 0x81e14b829900a6 0xf4c58d848d02f9 0x5b4103883102fb))) (q (q (w 0x15242a9883d105a 0x29c3f48821023e 0x5f43f4411f906a 0x302c3f4416d814e) (w 0x34c2d94207814e 0x2c1c69983b10eaa 0x14c4128299052e 0xb5641a84c9023e)) (q (w 0xb541908207023d 0x5b41028830840f 0x19ac35f829d040e 0xa640298825116e) (w 0x19120b6c297106a 0x20f458a882d16b6 0x22dc3368a7902da 0x1fa414e8299052e))))) (q (q (q (q (w 0x20d40298825014e 0x33ac5d8416d823e 0x1fa408f816d103a 0xaf4420411f814e) (w 0x1ddc1128bab0d5a 0x2ec41d882f90056 0xa5405083ab075e 0x14c41280a70fd2)) (q (w 0x8162a4850882db 0x1424311899b184d 0x20941028187040f 0x5b4410811f00a6) (w 0x20d4081882c80a7 0x1843e684cb09aa 0x268c20f4103852a 0x20b43e6812302f6))) (q (q (w 0x14c19084d309ae 0x2b4208fc0a70fd2 0x35741d0416d8db6 0x153c066829b052e) (w 0xa740b6417b80a6 0x78c0b6c0530536 0x1d5404984570396 0x5ec1dc83bb107a)) (q (w 0x1fa421f80530a9e 0x13bc029417b814e 0x22dc59b84b8830f 0x200c13285c5106a) (w 0xa5414c8297103a 0x151441e854d105a 0x10fc0e5818702da 0x29c3f48777019a)))) (q (q (q (w 0x20b45698053104a 0x72c0c3816d0a9a 0x2084050843f00a6 0x1fa4412877702f6) (w 0x27c4395416d814e 0x1f3402287330362 0x8944ca8a7b0162 0x2841118109043e)) (q (w 0x81605387e9006a 0x20b42a684990899 0xa7414b8035040a 0x284111810900a6) (w 0x200a102c0a70fd2 0x20d216acaf704ca 0x191c4de88b70b8a 0x151441e88030e42))) (q (q (w 0x81440e818705aa 0x2840b6821f044a 0xa5c21f817b1042 0x1ddc06680530532) (w 0x5b641280a70fd2 0x2074081c10314f5 0x2844ca87cd09ae 0x20d20bdc0a70fd2)) (q (w 0x3343e684cb040e 0x18460b41878b62 0x208408f881d030e 0x1fa43bb829502f6) (w 0x47e0b68825014e 0x37e10d824101bd 0x37c1758c011079 0x3042638835104a)))))) (q (q (q (q (q (w 0x13543e682d300c2 0x134c40e80a70fd2 0x71435440df82da 0x1f3403080df0866) (w 0x135441a8831103a 0xa5426384cd09a6 0x37e0b680a70fd2 0x37e06f811f1059)) (q (w 0x17143e684cb1069 0x20f43aa8249159e 0xe8431180850776 0xa6c14b88210c12) (w 0x47e2d880a70fd2 0x2b3c420822504ad 0x135c41a87cd0b82 0x284081881d0992))) (q (q (w 0x29e05387e9023e 0x1334418812d1005 0x1a14053882d0802 0x1bac37486510bc2) (w 0x16c406f81cb0a3a 0x1ddc066816d0b56 0x2094029829b053a 0xc2c1f6896c814f)) (q (w 0x40e2e380a681bf 0x20f42a285270cf9 0x9ec05380530206 0x172405341038f9a) (w 0x1f3408184cb106a 0x20b449c86448207 0x149c26484c7103a 0x20f44208545087e)))) (q (q (q (w 0x17242e385c3106a 0x14e08180a700a6 0x16a4621850f0719 0x1152053c34b08ba) (w 0x6b42ec41039732 0x4b604f8958823f 0x243a0b6c5c109cd 0x1634276865d03ca)) (q (w 0x1cc428880dd1ab6 0x5b45308cb9008e 0x162c2d7803309fa 0x3042c6879b03c6) (w 0x35ac62d4033808a 0x1cc4092840b1966 0xa440d381bf0346 0x140c29685af1a3e))) (q (q (w 0x78c65e858d03ca 0x202a0b6c6e314c2 0x139c2c6816d07d6 0x20520b6c0c10186) (w 0x1e6c019816d0b82 0xce02284e70b1a 0x1e6a017c083005d 0xcc04f80838b1a)) (q (w 0x5b61f283aa8067 0x5ee41380d50e69 0x1fec3a180d514b9 0x188468b4187914e) (w 0x6b429c41c581aa 0x1c820bac1750366 0xb341e74205818a 0x42409f83d30a4a))))) (q (q (q (q (w 0x152c10782110396 0x3b2103c62d11a6 0x26c409f83af05be 0xeac25e83008437) (w 0x90610d83d31362 0x1fec45383351029 0x26c407542579152 0xa561e98af5093e)) (q (w 0x191c4338d5f15ed 0xf9a13dc27b11ca 0x206214bc851124e 0xa662e188af0aba) (w 0x231c14c8031133d 0x24444ae83e7003a 0x24b414b81831186 0x12c02485cc8533))) (q (q (w 0x93c40a404b80a6 0x7ac3e4804b032e 0x8441068a5d00fa 0x1fec51e88a71abe) (w 0xa5c14c88830f72 0x16f41ef896f0c5a 0x60c461892d04f6 0xa5e13b881483d7)) (q (w 0x7f214cc4c3092d 0x66c3cd429b8da6 0x24cc13c82770fce 0x2e9c0fc824c8337) (w 0x1cc2166c223053b 0xa4a16ac80b01ba 0xa4e343865102e6 0x11742ba88d70709)))) (q (q (q (w 0x16d413b88191ab6 0x62c66042e780de 0x15843cd418b84ee 0x9e413b87e71266) (w 0xbf604e879a85f3 0x9e413b87e705f2 0x199c5a0830885f3 0x23f44ce85d7054e)) (q (w 0xfc03f80110e06 0x16cc5f7868d0d1e 0x16bc4df8c431a36 0xb141a585b90b6a) (w 0x96a03fc05300de 0x2f1c03f42a78492 0x9dc40d87990006 0x1fc2e2881480ff))) (q (q (w 0xa9c2df807f84ee 0xbe440582790fce 0x66c06182771022 0x2845d58220854f) (w 0x9e413b87e7054e 0x1f9c254806e854f 0x1f9a180c27904ee 0x24cc13c82771996)) (q (w 0x85418e807e8613 0x4841808309174e 0x66c0618933054e 0x9e43f382f91022) (w 0x24ca03fc2771016 0x202c13c87e705d6 0x85613b807f1032 0x882153c09d03b9)))))))) (q (q (q (q (q (q (q (w 0x206410a82a7059a 0x9dc3f3880b00fe 0xa4c1d2407f84f2 0xb140d18085034e) (w 0xc0c58a570446 0x16d45d5824d03f2 0x30c402893300de 0x1fc06d8d5b1022)) (q (w 0x9e413b87e70336 0x7cc52d881483f3 0x2840f080031446 0x7e4110821d010a) (w 0xbe440888051266 0x36c3a982790fce 0x9dc40c819b00fe 0xeb415f8c1283e7))) (q (q (w 0x62c36a80a1118a 0x117417383850762 0x1bc40c81f30212 0x37439880db1022) (w 0x1fc2e482970336 0x171c13c82770fce 0x284170407f80fe 0x1c8c081857f0056)) (q (w 0x1bc190894f19f6 0x9e413b87e70246 0xf4c09741039266 0x1fc49981230206) (w 0x40e13c82770fce 0x40c0c5c40d0f35 0x9e413b87e700fe 0x28ac14e89948207)))) (q (q (q (w 0x48c0cd8805017a 0x9e413b87e700fe 0x28aa03fc1031266 0x1f9c08c880500d6) (w 0x9dc03f893304f2 0x13e43b683d280d7 0x464402806b1456 0x9dc3f3893300fe)) (q (w 0xfc42c1406b84f2 0x30ec623802b0e3e 0x91c23b811b09d6 0x1bc190806b015e) (w 0x24cc13c82770fce 0xbf4110402b80fe 0x1f9c03f8119048e 0x1ae13b893304f2))) (q (q (w 0x1bc69f82e705a9 0x30c13b87531032 0x201452c8cd480df 0x9dc3f3807f0232) (w 0x66a057c93304f2 0x3194057829700de 0x8941228bab028a 0xac408806b0612)) (q (w 0x9e413b87e700fe 0x1ae22e80968057 0x38407389210f61 0x2154530811c80df) (w 0x9b4151407f8056 0x2be54482bc812f 0x2f605088370fb6 0x40e0158da115ed))))) (q (q (q (q (w 0x160208cc5e1095d 0xa2433b411b8056 0xac08883648337 0x656015819483e7) (w 0x6420c9c02b0325 0xac0cb41918056 0x7e60158290832f 0xa2a10ac02b051d)) (q (w 0xac10742458056 0x8460158210841f 0x24da13bc02b0519 0xac10642798056) (w 0x84e0158212841b 0x23b20a9c05302a5 0xac4d5428b8056 0xa3e0158ac4851b))) (q (q (w 0x2ab2148c02b1441 0xac50d42938056 0xa7601588e4852f 0x1a9a153c02b11d5) (w 0xac37f42cd8056 0xb86015865685ab 0x2b42173c02b12dd 0xac48842f98056)) (q (w 0xc0601585bc85fb 0x1752184c0530de9 0x14c2eb431580a6 0xcd602987a6863b) (w 0x17321c5c0530cbd 0x14c002438d80a6 0xdce0298372800b 0x27e21d0c0531399)))) (q (q (q (w 0x14c5a943cf8056 0xf960298b2a87b3 0x1e421f6c02b0e9d 0xac35543f18056) (w 0x10d601588ee8867 0x23e221fc02b0a2d 0xac5ac44558056 0x12460158b0888af)) (q (w 0x2dc224cc02b0bbd 0xac08b44a98056 0xac0298a06822f 0x13be0158b74897b) (w 0x2e1a27cc02b0df5 0xac04045098056 0x143e01588ca8103 0x17b228bc0531535))) (q (q (w 0xac55a45278056 0x155601586ac8a73 0x2d5225ac02b0969 0xac31345618056) (w 0x111601584448aff 0x2cba2c0c02b13f9 0xac55d45978056 0x108601584208b5f)) (q (w 0x33922d9c02b0db9 0xac5c445b58056 0x12e601584b88b6f 0xaa22dcc05314e1) (w 0x14c08942a98056 0x16f60158d048227 0x2ee20ddc02b0375 0x14c5f945cd8056)))))) (q (q (q (q (q (w 0x175e0158d148bab 0x23321bac05306e9 0xac62245df8056 0x17b60158af68bc7) (w 0x1e72301c02b162d 0xac5f046098056 0x188e015879e8c43 0xbda249c02b0925)) (q (w 0xac1f342f78056 0x189e0158a6887cf 0x1f7a039c02b00e5 0xac68746458056) (w 0xc9601583248caf 0x10211cc0530471 0xac0a340418056 0xac068414780a6))) (q (q (w 0x14c01580b481a3 0x196e0158bbe816b 0xf22114c02b0451 0xac16d43c98056) (w 0x14c01581c885b7 0xdfe015837e8393 0x14e029802b06ed 0x56a0fbc02b03ed)) (q (w 0xac08e415b8056 0x7fe01581fe823b 0xd221bbc02b0e59 0xac3c043498056) (w 0x7ee01581fa8cbf 0x1d7a15dc02b0575 0xac33946678056 0x19b6015878a8cd7)))) (q (q (q (w 0x1b92159c02b0565 0xac2f846738056 0x2de01580b68be3 0x283a00bc02b002d) (w 0xac2d046778056 0x139601584e48b43 0x179233ec02b0ecd 0xac2bb45e58056)) (q (w 0x9a601582688aef 0x19a21b2c02b06c9 0xac0e246698056 0x81e0158206838b) (w 0x7aa12bc02b04ad 0x18cc108402b8056 0x2dcc4618a3d05c2 0x1e220f5c5430ff6))) (q (q (w 0x8040a045438192 0x1a062a98d6c8283 0xdf2341c5471865 0x155c310437d8992) (w 0x8e621482388c43 0xf3200bc4cd002d 0x15241b243cd8a92 0x19b6263866c86cb)) (q (w 0x7ca2ffc5510bfd 0x136c68641f38a8e 0x1a7e2638d408d1f 0xc621d1c6890745) (w 0x152415d43198aa6 0x12d62a284b48577 0x1c5223dc47b0981 0x19442878277037e))))) (q (q (q (q (w 0x13143c344c185c2 0x204c6b288a08d13 0xba2353c8a30ff2 0xdd418c426d84da) (w 0xcd61c683348d53 0x1aae0d880470325 0x171407d817f08f5 0xd7c197896d02c2)) (q (w 0x78c15a40fb8562 0x258c3468301080e 0x15da158c3fd137a 0x10dc1fe82b503c6) (w 0x1f6446c86a909a6 0x134c10087c51036 0x68a197c869069a 0x256409081a5027a))) (q (q (w 0x30a45b980451086 0xd3404282b117ca 0x2004434855309a6 0x78c24c42b1865e) (w 0x154c1588319056a 0xd341fe886909a6 0x101c4af81f88563 0x1960328bfd01aa)) (q (w 0x41a028c05113d9 0xc660d18221028a 0xc640d18c1b01f9 0x1724090805b1746) (w 0x1c1c06040fd813a 0x92a18cc05d013a 0x15d2197c8e30a52 0x8cc3ac435f8a8e)))) (q (q (q (w 0x18439b447b90aa 0x2fdc4e9457780aa 0x1e8c26486a08d53 0x2a44264896a8d5b) (w 0x1af6066800c8d5f 0x34b2361c27d01d5 0x1e6c29d86c5829e 0x133c5f846db81d6)) (q (w 0xa7c07784590db6 0x1b760b286cf01d6 0xfda1e2c1d70789 0x30c3d58d5512ba) (w 0x2ea456a84c90c82 0x1d5c696825f0182 0xf1410980850112 0x75c2a8814f0212))) (q (q (w 0x97e0758a050f46 0x3bc12f829f08b1 0x1e5c36180eb0a76 0x6744e7425f8f36) (w 0x97e10080eb04be 0x15ba1e2cb8302c9 0x2141d8821311ce 0x256429589b11296)) (q (w 0x1ab42388953107e 0x116c084819d14f6 0x1f4c22c86db0dba 0x75c1e2825f0006) (w 0x1e6c14f80ef0aa2 0x33ec1e2419d81d6 0xa7c077819d0fd6 0xf440b0419d81d6))))))) (q (q (q (q (q (q (w 0x6743618cfb02ca 0x596075829f01de 0xf1200bc1c9002d 0x15e441f419d81de) (w 0x154c2a3824b1046 0x3ac573881e8393 0xd4c41f419d833a 0xaac2a9854712ae)) (q (w 0x2d4287425f8d16 0x15340e440b584ea 0x92a0e4c68b01de 0x14ec5b488ff0b4e) (w 0x7c4136424b81de 0x53c35b83eb12b2 0x1e6c345819d09a6 0x9b607581650392))) (q (q (w 0xfd4125826505d1 0x1e6c0e4826d0d6e 0x3ac15682af029e 0x594345819d09a6) (w 0x1d9452783cc81d7 0x15f428081a2833b 0x276402d82df16de 0x181a125c6ad024a)) (q (w 0x7e468d81ef05e6 0x9b6323868d042a 0x215a13ac43d0a31 0x2b3a16fc8a90992) (w 0x2534333435388e6 0x2c8c2b843c5888e 0x10f6165838a87a3 0x13d4279817704d9)))) (q (q (q (w 0x11ce49c8b7288b3 0x145a279c2330ac1 0x31ec174815102aa 0xb82280c2e10bc2) (w 0x21c4663880b1952 0xc0e07683028a77 0x30210dc2950435 0x15be04f80c30712)) (q (w 0x5e22bcc71b16e5 0x5160d181a5028a 0x1adc06283db0301 0x33843d541818ade) (w 0x23620c0c56f0302 0x2a2415c41a58fb2 0x30d45b942b99362 0x7060e088ae87b7))) (q (q (w 0x15c20e3c1c716e5 0x176c17340418082 0x80c12c42298452 0x12c2e8849302a2) (w 0x8ac11382850226 0x1d8a2b7c61d0512 0x32c3a080c71a86 0x154401d40c78f0e)) (q (w 0x5422a403b83fa 0x4cc0c840cb8026 0x99c08d4133826e 0x4de0e583328237) (w 0xcce08886170426 0x16d2219c2670865 0x98c4ad445584c6 0xdd61ba898a8afb))))) (q (q (q (q (w 0x2dca2d3c1090421 0xa0c1b845db9aa6 0x181e3a2821486e3 0x191c524837107ad) (w 0x1ade17c8967053a 0x1e22361ccc10be1 0x51456746898d12 0x22a426288a28db7)) (q (w 0x1b8e13380b68dbb 0x1fda372c65103f1 0x92408646e989a6 0x1fe41f787fa821b) (w 0xfbe3f687e70ee6 0x1bd60188c2710a9 0x1a9237dc4410bc9 0x65237fc41d063a))) (q (q (w 0x36020cbc1970a82 0x1e4c445454184ce 0x48c1a986da8e07 0x81611e820486a7) (w 0x111a1e8c27307a1 0x111e3ff88af04ce 0x97204dc09b0ac9 0xf74001425d92ba)) (q (w 0x1fb46b2885687bb 0x206a36dc80710aa 0x1c1e40c8d1f0522 0x26e42a809b14a1) (w 0x402386c0e91719 0xd6c13c47158e26 0xc2c660471f837e 0xc2c00147238762)))) (q (q (q (w 0x1084396c3b10772 0x347c210880a8e67 0xb640b847359032 0xa1414941718616) (w 0x13d216cc1d711b2 0x50a136c34b04da 0x48c4e7873d87a6 0x10a421584f08e8b)) (q (w 0xd0e1a1840489e3 0x8d42ec85b90805 0x1f6427742358686 0xc5430844ef9036) (w 0xf1c13783d0862b 0xa7438385ed0df2 0x139c68f87990a2a 0x9be40c881b0a56))) (q (q (w 0x9b626486d504d9 0x8f45ef80230eb1 0x26c0014023844a 0x108204dc8550772) (w 0x2154428809b0046 0x15f4136402389c6 0x1cf4306409b8c8e 0x17b4103864a84db)) (q (w 0x1e421842078cce 0x10c41f984dc80f3 0xf4667d8b72878f 0xfce61386f5114d) (w 0x2972210c5d50805 0x9be40587e704de 0xfe41c583c10805 0xadc386438b8686)))))) (q (q (q (q (q (w 0x228426288a68783 0xade15b87c287f3 0x2bbc2ce83110741 0xa7438582670932) (w 0xe8413585d88863 0x41bb811484d7 0xb2c2e8867b0c0a 0x191c33e81b9037a)) (q (w 0x617e8685053a 0x4560708adb0f71 0x215a1d0c54b0039 0xa142ca44dd8aba) (w 0x35140d78345028e 0x205440d84a30366 0x203440388191026 0x277414e870b0daa))) (q (q (w 0x28041338118868b 0x46617088151152 0x204c40a81ff1035 0x8bc0e041ff9032) (w 0x140c0ee45159abe 0x7160df81c48a97 0xc2a586e90db5 0x1c5c11783b90ca2)) (q (w 0x139c1bc83cf0546 0x271c295865516e6 0xa8e66b8c9904ce 0x1b427a817705dd) (w 0x117411b823b0506 0x3cc18484b682ef 0x356c11d84ab095a 0x15c416683f11a3e)))) (q (q (q (w 0x11741d886470df2 0x32b440a84a9053a 0x12ec40687991022 0xf9a079c52b0b0a) (w 0x882177c6cb02ee 0x23541af430985d6 0x6fc2cb44a984ee 0x14ba25bc35b095b)) (q (w 0x512297c5d90de2 0x4845d0822103c2 0xbac0a240a38146 0x78411143098612) (w 0xc0a175c2eb0612 0xe4c5b9430399d6 0xb0e1618b728613 0xe4e216842b0b35))) (q (q (w 0x10ae37e85930cbd 0x10ba2a5c4d30ef5 0x16451c442f9512 0xcdc19d82bf162a) (w 0xc1de834880b3 0x14cc02043378302 0x16244574041846e 0x6f40fc43499032)) (q (w 0x85e10b88068afb 0x13aa2bec22b0af9 0x1adc4514247848e 0x1616231889a89d7) (w 0xa7436a84590a1d 0x1ed413f87c488b3 0x21ca13fc0e301ce 0x21522c9c8470992))))) (q (q (q (q (w 0x1c64403459b9542 0xaac14f831e8b73 0x2acc6a742ab8542 0x215218fc19512e6) (w 0x279a2e8c8a70992 0x21c220bc417018e 0x26ec4a240c7818e 0xec41454605867e)) (q (w 0x39e07386fe8c23 0x231402c83670579 0x5a02ccc270d1a 0xb240a940178cda) (w 0x11840ec81cf002e 0x4442d282130b42 0x1f9c4088799101a 0xb9c53c862d1026))) (q (q (w 0x2e0a00bcd63193a 0x166c52041cf8802 0x2144426885508f6 0xd9e1198574857b) (w 0x20543a984f31031 0x142f4447b9022 0x309c1ee4005809a 0xf7617e895d0516)) (q (w 0x1c6a279c0610d35 0x8a2030c0610d52 0x5be036890b02de 0x177c24c840b0c85) (w 0x2b7c388459b991a 0x177e1f980028b43 0x1f0a2f4ca6d0be1 0x92c5b9462d945e)))) (q (q (q (w 0x25e1dc80968497 0xc233dcadf0f35 0x70a354c2fd12ba 0xe0c055820f00f6) (w 0x23419982b280f7 0x185c21c862101ce 0x18cc23f8111058a 0x2ae1738a7905c2)) (q (w 0xa6014849d0181 0x2407582a1093d 0x83e5f3828a8387 0x125c58983171501) (w 0x144c35043179706 0xdd616283748667 0x8cc044807b1411 0xdd41d187611132))) (q (q (w 0x231446982bd00de 0x1a442f78633130a 0x2f9c20386990d1a 0xd9c40c407b8006) (w 0xd0469c42338ea6 0xe8e2a5878486cf 0x34224eca6d0515 0x1d4c398880714da)) (q (w 0x2e3c13a857081a3 0xb5a13ac1d70a56 0x319423d42d78542 0x22841e6876288f7) (w 0x201c22e8904893f 0x152e40a88111032 0x15c65b98a2f0e21 0x5ba2f7c08d01cd))))))))) (q (q (q (q (q (q (q (q (w 0x205440c8a1308ba 0xb8430e880d0f32 0x5be088829d0daa 0x7ce0f9845d0ec9) (w 0x10fa348c45d0339 0x206c4038731069e 0x3d607780f4887f 0x2dca0afc15f16e5)) (q (w 0x4945b941218242 0x16e02d8b72824b 0x2dca031c18300c5 0x68c5b9419f833e) (w 0x5860c181608347 0x230a091c12316e5 0x1545b946e98306 0x1bfe0c189e080ab))) (q (q (w 0x2e0a383ca9716e5 0x60c095470d8306 0x1c5e0c18a988257 0x250238ccae516e5) (w 0x2b9c5b9471b8306 0x1d3e5178b728e7b 0x2dca3aacbbd16e5 0x2fc45b9475797aa)) (q (w 0x1d9e60a8b728ebf 0x2dca3b8cbc916e5 0xb3c5b9477794ae 0x1e0660d8b72859f) (w 0x2dca0a1c14316e5 0x7a45b941e783ce 0x18ee31d8b7283d3 0x2dca27ec18309f9)))) (q (q (q (w 0x27645b943e387c6 0x41e0838b728f07 0x2dca3c5c9a516e5 0x102c5b94791932a) (w 0x183e3078b728817 0x2dca1eac18307a9 0xb4c5b9479395aa 0x178e0c185e285a7)) (q (w 0x2dca313c1830c4d 0x36645b9413d827a 0x1e764f68b728f2f 0x56a097c12f16e5) (w 0x19cc5b9415b8306 0x13962728b728ce7 0x2dca3cfcac916e5 0x274c5b941df83be))) (q (q (w 0x1c263848b728f4b 0x7aa02fc05f16e5 0x60c07d41eb8306 0x4360868b7281f7) (w 0x2dca0a2c14516e5 0x28b45b9405180a2 0x3f607e8b728f4f 0x2dca2bbc57716e5)) (q (w 0x16845b9436f86de 0x13ce2798b728b43 0x105a306c1830c19 0x60c0e744178306) (w 0x4a60c18128839f 0x2dca0c1c59b16e5 0x18b45b94247848e 0xbae1758b728b37))))) (q (q (q (q (w 0x2dca1a9c35316e5 0xccc5b9406180c2 0x144e2898b728667 0x2dca0edc1db16e5) (w 0x8c5b946058c0a 0x140e2818b728047 0x2dca316c67b16e5 0x28c5b9467b8e8a)) (q (w 0x1d1600480ea8147 0x6523d6c1810005 0x17ba033c06900ce 0xb52034c6170872) (w 0x2443cd44398772 0x1146ac80c10ea6 0x20544038ccd058a 0x1e6a048c8111016))) (q (q (w 0x15438c45ef8a22 0x2acc1b247b387c6 0x2f6411983cd0f6b 0x8ce40c85570ea6) (w 0x12623dbc061072d 0x131e263866b0f5a 0x100416b870d09e5 0x2044335881489e7)) (q (w 0x69c0d147bb9016 0x18cc5c782a90212 0x17bc62a47bd85c2 0x19746b584b718b6) (w 0x85c403845d098e 0x5044058811102a 0x3aa263c22f191a 0x69c3de819f00b6)))) (q (q (q (w 0x8bc100802b14ba 0xb84319861f0212 0x3ae0eb8c8d0b1a 0x30c3d387930655) (w 0x67c08886b8833f 0x21407587ad058e 0x18cc30f822f0526 0x75c646858d05c2)) (q (w 0x3ae2798141098e 0x229c43b86a910a9 0x32f431e8c8d033f 0x3ae0a084f301d6) (w 0x3ae075840112a5 0x231c163c40b0e61 0x1eb4001871f14da 0x5043dd829d0ac2))) (q (q (w 0x2054408880b195a 0xcae1008d1f1032 0x1cc414080590005 0x347c40582d7096e) (w 0x204440c845d0402 0x2ecc3a787a480b3 0x192a02cc0590186 0x80468f890f0a3e)) (q (w 0x131e088881908ba 0x277c19e8341179d 0x5644788701057e 0x1eb406a88091236) (w 0x4440d984c70302 0x206468f845d00b2 0x32b44058811102a 0x16619080eb0402)))))) (q (q (q (q (q (w 0x18740a881ab0321 0x44422e82e10452 0x6ae16b869a82a3 0x984297422994ca) (w 0x17b437c81bd0372 0x6f6117829d14ba 0xa04279cc270005 0x8bc487864f12ba)) (q (w 0x147e02e869a8503 0x8a416b82810d42 0x1c945b185968503 0x21cc4ba88c90366) (w 0x1ba411782010502 0xe0c00c42818452 0x17e437686610a6e 0x98c13080198bfa))) (q (q (w 0x119c23483770f62 0xb5e21483b90cd6 0x44402b891311e1 0x8bc35c8d7908ba) (w 0x1eb437483b91522 0x1ac432882448707 0x10543bf844904ca 0x25d446481b30e1a)) (q (w 0xa041c1886f10e6 0x80411782290dd2 0x132122c0590282 0x1b2400888b101fe) (w 0x124c2fd82130bce 0x18cc131824f02aa 0x191c36a8c810c3a 0x1b7c29c822b044e)))) (q (q (q (w 0xf9c14e82e104f6 0x2582026c1b30402 0x113413282bf196e 0x1c3435884150f1a) (w 0x1f04190804d1a4a 0x18f445381b31116 0x2264664822918e2 0x80402c824510ee)) (q (w 0x144438c404d8282 0x12dc3a9873100aa 0x204410b845d0de6 0x9940064059991a) (w 0x1c646bb84a901ff 0x12dc3aa8229845e 0x1b92122c22f08ba 0x1c6453a86990cb6))) (q (q (w 0x1e1213dc1c30062 0x9ec42f8699071e 0xa06026884d0696 0x914140805b0d15) (w 0x70c1178059191a 0x261c1af4059809a 0x21643ae8be7079a 0x232401b81bc848b)) (q (w 0x202c3d4886b10de 0x134646814100b2 0x2ba01bc59101d6 0x1e2202cc1c3013e) (w 0x1a4434386510e42 0xc1ba86430a22 0x16c1148d7700b2 0x1ee444a88510d42))))) (q (q (q (q (w 0x8bc01b881510e6 0x70c02680eb0282 0x1d3c3848718806f 0x30c0698059944a) (w 0x8a63a787aa815f 0x211c46482c5048a 0x8bc057886f10e6 0xdc06181810f5a)) (q (w 0x1f0c01bc1c3009a 0x14440e28746815f 0x2bc02d827b00f6 0x229c43b88550696) (w 0x3ac0268c8d033e 0xdc40c82010282 0x6fc0f28ae880f7 0x1f0c28887470f1a))) (q (q (w 0x215440c807b143a 0xdc4538877009a 0x2e7201bc0370c7a 0x444263890b04aa) (w 0x243c32388db0366 0x1ec018884c80f7 0x3ac487864f12ba 0xdc026802b191a)) (q (w 0xe3c35840af8402 0x105415f8a350f12 0x8040fe809f075e 0x6720cfc6a1102a) (w 0x144444a81f30c62 0xb141ba88f10c86 0x1a846bb819f0006 0x20541178c8d0282)))) (q (q (q (w 0x80451e88950f72 0x3ac11780af10a2 0x21ca057c037009a 0xac057886f00f6) (w 0x32340758201045e 0xb5a03dc037009a 0x1a2057c3b905aa 0x28f442881eb0c42)) (q (w 0x18cc53c80af112a 0x160415386850c8e 0x351c14e82e105ce 0x32340a082010656) (w 0x187a034c3b9045e 0x18cc403837704a2 0x23c438282c50ca2 0x8bc22e81111236))) (q (q (w 0x1a435c8a910772 0x1ec3d68c8d0b22 0x11fc075804d006e 0xed41de833480d3) (w 0x22c04680490c4a 0x18bc3b7890511e2 0x23240a881b3058a 0x21bc4398975108e)) (q (w 0x1a440587a910d6 0x80403d87ad045e 0x3234075814108fe 0x307a034c037009a) (w 0x2064100802b1a4a 0x229c0d9889910aa 0x188407386168057 0xb84173863314f2))))))) (q (q (q (q (q (q (w 0x21dc31e802a80f7 0xae026803700d2 0x34c512879711bd 0xafc5cb40378186) (w 0xae2e0802a809b 0x172a034c2bf1661 0xc442b40af8056 0x546454887901d7)) (q (w 0x234280419f8d1a 0x1e9448b8a24838b 0x30c3748caf01a6 0x14e299805283d7) (w 0x17b20f9c02d0e0d 0x1f641e242458fb2 0x9ee58687a484a3 0x8bc3c7877d0e41))) (q (q (w 0x9ec16ac0030503 0x1dd216bc02b1036 0x9ec40483358aaa 0x13ca1afc2d7045e) (w 0x3594327895d04f6 0x28d213dc2d706be 0x2e3c15f86a5083a 0x29e4130833d0bb2)) (q (w 0x15c0d481ad0c66 0xb8417385ed06da 0x44426a874914ba 0x1f14447889b06d2) (w 0xb5e11781411036 0xda439881590d29 0x1e1219ec3211022 0x18e44ce84d50fba)))) (q (q (q (w 0x99c32386490bda 0x9ec16b833d1aca 0x2bc015814108fe 0x35dc10c427b845e) (w 0xd0433387a50c9e 0x1e6a10cc6630fb2 0x202421542d7961a 0x206c16b833d8006)) (q (w 0x3ec21242d7845e 0xb5c2c482d5025a 0xac0a0827b0432 0x335c12240fb815e) (w 0x91210cc22f0282 0x3ec11781411932 0xa8c2f6427b8056 0xa8e133822f0282))) (q (q (w 0x70c27b809f06b9 0x193c4ae82a309e6 0x3ec10c827b1aca 0x155423c409f8056) (w 0x206c31680b90aca 0x866117833c8173 0x2314108804d1469 0x47a026c1110c52)) (q (w 0x7e41f8838b04e6 0x134323868d0cce 0x8640fe84150172 0x50410087991036) (w 0x35fc27385ab045e 0x27c6a680fb175e 0x1941cc40b98056 0xb40d18051034e))))) (q (q (q (q (w 0xebc2b282e315c2 0x10c2834051825a 0x7c478807508b6 0x71c02a879d0212) (w 0x30141ba83990682 0x14400182b50562 0x35345d784e70b56 0x199a00fc5890f8a)) (q (w 0x13432380438fb2 0x8bc10081fd082a 0x197a026c4e70b56 0x7c02680030fb2) (w 0x3ec04f8d4d0172 0x8bc057802b0282 0x1366518604803f 0x325c26a84d312ee))) (q (q (w 0x99c32385ed0c72 0x21bc37788791aca 0x804117801f1016 0x5ea00fc02b0282) (w 0xde01b874507b6 0x23416d824f0a01 0x18cc232861f0422 0x44426a82e10b02)) (q (w 0x50440d888f1136 0x19f2028c22f0f5a 0x1f42e982730352 0x1194299861f0422) (w 0x160414882a70c66 0x204408884d505c2 0x8bc0a08799101a 0x4440e2821080cb)))) (q (q (q (w 0x19f40d682e10c66 0x19e45874075845e 0x1ec459187e305da 0x14c429981a900ea) (w 0xa9c33e86850852 0xee417e85810522 0x195204fc267045e 0x19404f88df0176)) (q (w 0x136c015814100a2 0x7c01b87ad0772 0xac0668479015e 0x30c1144051803e) (w 0x135403a40658cfe 0x1bbc43c826700ca 0x144405886b10de 0xac0a0801f0f5a))) (q (q (w 0xc03883aa803f 0x1392028c01f0762 0x14414589c714ca 0x206413383490282) (w 0x21dc01b802b115e 0x132028c0af003e 0x191c4e3863914ca 0x22bc13382770bda)) (q (w 0x21dc35b843080cb 0x13ec24b4071915e 0x13203aca650676 0x27e532833b06ce) (w 0xedc03880b9938e 0x99c43b82010766 0x2e41454071915e 0x144032822700e2)))))) (q (q (q (q (q (w 0x2bc0a08201006e 0x2064133834910ee 0x14600f802b115e 0x1ad423788d90839) (w 0x124c0d486530bf2 0x17b4524822b044e 0x1874133888b0f82 0x13541738a7905c2)) (q (w 0x2340d6850080cb 0xb8431982110cfa 0x142c032407189aa 0x22bc44c805118e2) (w 0x7c40c88770692 0x80401580af09b6 0x165a00fc14108fe 0xfac00f402b869e))) (q (q (w 0x191c31c804c80a3 0x36c2b840658cce 0x2e61178244815f 0x7a06dc14100a2) (w 0x1f6403240fb8b92 0x1ba46568c8d14ca 0x14406d85c90402 0xefc5184065803e)) (q (w 0x6fc01540db879a 0x2054403873108ba 0x39c61f402b9022 0x4401e807d102a) (w 0x2af40ca821104aa 0x236c2d581111216 0x7e432388c50c52 0xd0425640e7845e)))) (q (q (q (w 0x29943ab833b0732 0xb1406d411f8b56 0xc20785a081b7 0x35ec08f8baf01b6) (w 0x7c43ed80af08ba 0x39a08fc5c9045e 0x172427387db0366 0x1940288d4d023e)) (q (w 0x19600f814108fe 0x1b9c64782750ed5 0x12d414b86f90c66 0x75c69482e105ce) (w 0xc5c189847b191a 0x30c0a082010ae2 0x14403287ad0302 0x1d5c17240e78802))) (q (q (w 0x99c5b58052823f 0x36c1da842d0ed6 0x8bc34885610d06 0x1c2c37c86d50c8e) (w 0xbf4342819d053a 0x32341738a7900de 0xd94020800080a7 0x226c3b082670112)) (q (w 0xcdc037805310f6 0x1a1453c82bd033a 0x191c37c870b0c66 0xa7417082fd05ce) (w 0x15c423d811f191a 0x604061801f0282 0x8bc02880650f5a 0x2eba000c1c301ce))))) (q (q (q (q (w 0x11746bd811f01b6 0x35343ed8571045e 0x7c0a0800103e2 0x14403287ad0186) (w 0x270a000c01f0b92 0x226a020c81b0a56 0x312408883950a36 0x12d40208b8f03ae)) (q (w 0xb84319829d0df2 0x50437482e70dce 0x19f4127819080a7 0x83430e8a6b02de) (w 0x1be17086330222 0x93c03d837710a1 0xdac2a582db02aa 0x834108808d00de))) (q (q (w 0xa74323801f0222 0xb9c53c82e10c66 0x8bc02981410dd2 0x1eb4028800108fe) (w 0x120444d405380ca 0x8bc0298811112a 0x1440a0829d0c8e 0x13d2029c0010dd2)) (q (w 0x231430e86d500ce 0xdac22483990d62 0x19e0d9870d082a 0xe6404280451279) (w 0x314c0da869f0ede 0x6cc22e8067175e 0x35343ed8111045e 0x7c0a086e900a6)))) (q (q (q (w 0x402880650f5a 0x18042cd400181f6 0x8041eb811b03ee 0x99c664829d0c8e) (w 0x1e043b887c280a7 0x1960d381bf0e8e 0x194474859b1439 0x191c45380530186)) (q (w 0x1072029ccc9053a 0x541098a3503ae 0x1884329838d011a 0x6540aa87ad0926) (w 0x6cc56d855d06ee 0x22bc133805318e2 0x18743198a7900a2 0xa7417082e70c8e))) (q (q (w 0x7c0a0847f0402 0x226444587c11032 0x560008cc9114e 0x7c00a83eb0691) (w 0x1d4a000c0fb0002 0x84404280890f26 0x6fc0d187310212 0xb8431982a9034e)) (q (w 0x7e2df8000802b 0x12f2028c1eb1919 0x84c31080e3011a 0x14f2029c1111216) (w 0x204436f890b007a 0x1ec421d40678f32 0x19c0eb826300a6 0x1b2c2be83e703de)))))))) (q (q (q (q (q (q (w 0x187414e86470366 0xb9c37382e10c66 0x109c28c40538282 0x1f418a406f885a) (w 0x44071816b02ba 0x2e3c1068211007a 0x4608886df1216 0x2e3c130810b0875)) (q (w 0x20443d881d704c6 0x6cc0a083770022 0x6cc008837680f7 0x188406a80048023) (w 0x211c3d082c9007a 0x28d436f890b100e 0x18cc30e81110c2e 0x1eb41738a7905c2))) (q (q (w 0x6fc02a8730800b 0x19a00ac2a9002a 0xf6365857d044e 0x1bc03d828518f5) (w 0xeaa033c14103ae 0xb843198213010a 0x191c147877480f7 0xf24403407d853a)) (q (w 0x202c40a83170113 0x7c00081e30282 0x7c18b40db8802 0x1adc0a840e78802) (w 0x50414e868d01ce 0x36c00f800103c6 0x99c22883d681b7 0x36c18b8c8c81cf)))) (q (q (q (w 0x1ea06dc401003e 0x1ee088800307c2 0x19ca07dc26711b1 0x1e3a08fc1eb14ca) (w 0x21e20a8c0cd01f6 0x47c646815101f6 0x7c00081e30cba 0x206dc1cf01b6)) (q (w 0x67a06dc0db0b8e 0xb40d140fb853a 0x143c026879b034e 0x1784532833f0fb2) (w 0xc4403404d85c2 0xa74346880b102a 0x1cfc33787608063 0x13a4352841d0892))) (q (q (w 0x11fc0df8aef0596 0x99c1c982e714f2 0x3208fc29d0e16 0x80c08f8873016a) (w 0xe4c1138c7b01ca 0x99c08d8a4907ae 0x7c02680fb0062 0x191c10080db04fa)) (q (w 0xb842f0829d0e16 0xc600081e30282 0x32346b78267013d 0x78c0188caf195a) (w 0xc61008001003e 0x20540d9803d07cd 0x187414e8647101a 0xf60a086e905c2))))) (q (q (q (q (w 0x352451a8b9b0dbd 0x1ba41738a791136 0x1d0c0348a34809b 0x1342ae89f3112a) (w 0x191c00f870d082a 0x1ba41738a79053a 0x78c018803d0282 0xa034c47f0002)) (q (w 0x21443b280ab017e 0x3ec2ae811b112a 0x36c00f814100d2 0x78c018803d0dd2) (w 0x42e3847f0002 0x30c2b8867e8063 0x36c100827d007b 0x197401840698062))) (q (q (w 0xa2432c833e813f 0x44451a8071057e 0x1ae41738a790f5a 0x13404f82670726) (w 0xc400f870d082a 0x40f1829d0e16 0x242026c0690282 0xbf434286710186)) (q (w 0x1340a0800103c6 0x215a048c0310f5a 0x1204fc89b0156 0x1e84144849314aa) (w 0x11fc08880ab00e2 0x99c1c982e10c3a 0x1a40268091013e 0x7c06d80310f5a)))) (q (q (q (w 0x78c0a0829d0e16 0xbcc1d240058002 0x15bc1f282c10116 0x13d4255822b044e) (w 0xd2c397837716fe 0x21bc44a884d0366 0x99c1c980050f62 0x156c0268091013e)) (q (w 0xc43d680db003e 0x1c2c36a868d0c8e 0x1a1417085e1053a 0x50400081e305fa) (w 0x171c018805100d2 0x600085c50002 0x1e5a002c6b710ad 0xc74210401f81b2))) (q (q (w 0xc61a18621011a 0x4026c1db0f49 0x1b0c30182c680a3 0x205440c87350bd2) (w 0x1a62dc880b042e 0x69c0df87b318a9 0x201c03481e503f2 0x20144058d1f102a)) (q (w 0x1e0c2b381a280e3 0x3d45b6812500b6 0x27e0df82a88123 0x19a2055c0910001) (w 0x34a4323868d07e6 0x2a4028820100e2 0x24541e240b58002 0x2d42c985d10576)))))) (q (q (q (q (q (w 0x804038858d0006 0x1c600080a900a2 0x403882ab0155 0x4155809080e3) (w 0x541e385b88157 0xc03880010152 0x20541008d1f0156 0x1bea055c071074e)) (q (w 0x98c130813101c2 0x18cc2f682a9171e 0xb9c373806f05c2 0x181a05ac58d03ae) (w 0x8ac11383710f82 0x1bc35b80b5045e 0xb9c32385e10dce 0x16340eb8d2905c2))) (q (q (w 0x36e5cf83c4817f 0x77c333814f1405 0x36c26486ad122a 0x16340eb83c70ba2) (w 0x10dc23f80ab017e 0x1c603880010152 0x20143d286ad0169 0x10dc03880091486)) (q (w 0x162038c0010152 0x75c3d680c3052e 0x15433940598b1a 0x1abc2c680591b16) (w 0x4038804d0cba 0xbd43a7879a80b3 0x2e02055c0710186 0x2a42c681d701fe)))) (q (q (q (w 0x3140e840ab8156 0x2ac026800d015e 0x70c038800100b2 0x139c3ec83ce80b3) (w 0x347c2e0881b0a56 0x1c602c82011032 0x94204cc0990865 0x2ae03880590b82)) (q (w 0x25a420288f306e1 0x198c42a40bf8b1a 0x1d1c05f8341069a 0x22bc0738a1d003e) (w 0x2ac43b878d0b82 0x19fa038c05900e2 0x1640388d79003e 0x1d2202cc0590b92))) (q (q (w 0x162038c78f0192 0x19d400140598386 0x201c3918c27080e 0x257440c880b03ca) (w 0x243c27383eb0c9e 0x206468f8815118e 0x2ae00080590402 0x101c06dc34115b9)) (q (w 0x1c4c327872d12ba 0x21cc535818703f2 0x40c058871281cb 0x4054820101ca) (w 0x2ac2c688c7045e 0x147c38940b180b2 0x10cc45486a10206 0x8bc46380b110c6))))) (q (q (q (q (w 0x2ac2c680590152 0x89c13183588163 0x157436582e70456 0x222c45384cb07ce) (w 0x11fc05880e58f82 0x16400080a9086e 0x2c6055858d03ae 0x16340b887130205)) (q (w 0x22a404c825681f7 0x231c07d80030b86 0x1640548201045e 0x2ac2c681d70002) (w 0x75c2c680e50162 0x2a421b847f0156 0x197404cc0590002 0xa1c0c681128157))) (q (q (w 0x1bc0708b811a5a 0x18cc373808b171e 0x1eb417082e70526 0x3062058c58d03ae) (w 0x2a405580b10d7a 0x2ae117809900b2 0x8bc05481730cf9 0x20540d984cb0156)) (q (w 0xbfc47440e180b2 0x99c32886330bc2 0x146420a870c81cb 0x108c07dc0e50dd6) (w 0x2c426585c31152 0x2ac1d380e103ae 0x26402c80a9045e 0x2c41428b808157)))) (q (q (w 0x229c0eb84cb01c3 0x2640558819197a 0x172404cc0590152 0x2064273826e8157) (w 0x421b82010b82 0x1704021411389b6 0x2a40898d290c8e 0x89c0d4843a823f)) (q (w 0x1e34390897d0456 0x191c21b847f0b22 0xb9c373806f1a52 0x111c3e0858d03ae) (w 0xb842f0811f10ee 0x2a410081130b1a 0x44e04c80590002 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,15772467255),(1,1753174),(2,41874860345696239381135249965756899360),(3,136903090692231),(5,9664774160),(6,28),(7,24846642993039092099235815724867576661325478240270),(8,3568541232080713253381239272152655636212408367),(10,20273120539860895507423136268299911200),(11,38884584281564679947270622177843863574),(12,2096546698500366146693921713243299061142531067561977905186),(14,1490998),(15,1085474173093027886),(17,337599989004101257632199330554475671044128),(18,309521886228307428461947265056),(20,127008760922247),(21,4868347819559465094116456698150944),(23,614090803631800036444850995335),(24,32156492772914701869657529723986857847990113198090),(25,118205755318287),(26,13893034107),(27,1085490662008537121),(28,34155991763778153507840032),(29,8523364136037242519607),(30,1058469070753873953),(32,7626810007715084200219547525398584),(33,1441290427344281632),(37,14351922699557398528015),(38,15503843374),(39,34155733468823775514845216),(40,129206508249134),(41,21010468848911774157924400711241632388359507009568),(42,9731956782),(44,1117021907922116654),(45,9597673518),(47,1085494517681938478),(48,128656753295406),(49,927820697673187375),(50,9150598436454377332782),(51,18582182966027898591056127335899688103674783445472769797906465),(52,337599989369214340756640805929159624081440),(53,299615645461851241840631750670),(54,13577348635934797389872),(55,13651140118578511781938),(56,138548129792033),(57,309521886412783883547606212640),(58,1085496717980852270),(59,1040449723637612658),(60,1085494518890488002),(61,41375324879567902205764891577124536367),(62,37783433399996379902181408),(63,5030547647762475876325979612364832),(64,4612217505313005895728),(65,8993595507),(68,62264181247194272574685216),(71,8523413693231168536719),(72,9150666051478529523758),(75,309521584070576445207083221021),(76,9150666053676142846007),(77,68457675951880885720917219554778955808),(79,36876591438814820073472017),(81,7932924188501302198318),(83,20439334891515488388525084402573238304),(84,16643973175),(85,9150643530180447854647),(86,968375636992401550),(87,1058469620510564398),(88,292188609947213104849099284513),(89,1053921485226065969),(90,2393609092689156188425509535072288),(91,4612235522460697321532),(92,76166828186276056617377824),(93,16174932113),(94,1080982120350834800),(95,284755528438507913495600955421),(99,128657893703713),(101,517972787932028935),(104,5030547658946294198965346855821370),(109,9150666051477992652881),(111,127008023109826),(112,2474746160255451004825863664820257),(114,1072093857454525775605980913711),(115,4612203964823887077408),(116,13020487814),(117,106394770212910217531498528),(118,13020586118),(119,1859718),(120,16174211127),(121,614090803520790784488434516000),(122,1117024664486953094),(123,13020536966),(124,136352462463110),(125,319886196567862455523953180141987144548399),(126,123707340152878),(127,499771),(128,302093943761135739556973633568),(129,72540050713918071676272672),(130,1053968771675185248),(131,810742502202130478),(134,1121523313090437166),(137,614089292142466082392869625888),(138,1360219032015683619),(139,6126015642295127690047820937904168),(140,623994323982634266828953468975),(141,309521886412770344708358799385),(142,36876702105761318703857696),(144,100616522227758),(145,127005875298350),(146,127004801294382),(148,127006680727599),(149,8486326515110568157231),(150,138552894742652),(151,128658095521838),(153,11142328847818815782953),(155,6644457523),(158,7158160956649370730542),(159,15704932475),(160,15436013623),(161,74962256293718161173700654),(162,833264898251276334),(163,11419342051821063411334629925777596072836844552226),(164,127008828481743),(165,1121522765482598606),(166,277330306866150144393750110242),(169,264949393471234821048244518918),(172,78620316352528),(173,91279212552164965228003342),(175,129204227498030),(176,11544125487),(177,7986438199),(178,15503548550),(179,76171182126793002634829856),(180,2312442299146564760276648040136722),(182,1117015867319845014),(184,1040455223410811074),(185,1843261),(186,37480722140563735369343010),(187,500916249596007454154219261460411784306722),(188,98967926169768),(190,1121525515335164018),(191,15772033197),(192,1761313),(193,2765619113909890041419386513178966963205292064),(196,1117021914566426743),(197,127005874872378),(201,11142328842871013457934),(202,11142328842871013425166),(203,91282754871962672373743630),(204,91282754466637057448337422),(205,6369444175247461964015635259580449),(208,563014832191529019),(209,96768164479022),(210,1134970335398420535),(213,139103993192590),(215,13577348635934796931113),(221,1441218403963764753),(222,11327998199487881999236737472230802937650052612128),(224,9298276034508116377713),(225,1925315),(227,132503030603822),(228,126456924520567),(231,129208052244527),(233,684626315781218328),(238,1035928528602734689),(239,127005002620974),(240,100617462112370),(241,2039931),(242,1445717609303105568),(243,828762948562378798),(244,9187537021624724111406),(248,16913031291),(249,113810661761070),(252,175925618933792),(253,4612231017211600789533),(255,76171477301774759091470394),(258,1441218405171699737),(259,38383912842039795397981431274433413142),(260,4353913519544891490351),(261,66468904587845151171269833536622198834),(263,5030592243526353824587174785064992),(265,11437512780695877238806),(266,175925887369248),(267,1080977166776803386),(269,1040449721489907826),(281,7627032855660800925121601107083319),(282,58488060295680909584238072413102014489),(284,4132543599405718667321),(288,9335092951018523025522),(290,9297708517182721687584),(291,1121496923871535150),(293,8855477605105832681518),(296,9297704011930404315168),(299,96723363845208144788455456),(300,11585104750433446281258),(301,101167352037529),(302,106692204856793426188042255),(303,8486515697085337092215),(308,594280736593133872960999120928),(309,2507447066034495323205290653272719041276097636463995584546),(310,74962256311735308462252146),(312,35667481124709817955647517),(315,175925887434784),(316,1020099166546656298998465691680),(318,13087719538),(319,9298212920341188534307),(320,623959260964788674887856611360),(325,4501537039220810121248),(326,436897546393485344),(330,1058472920454709362),(331,36876702105755818997989401),(332,9298240006267967471788),(333,128658296979570),(334,227057339383918),(339,36876702141800562626854968),(340,4501537039218058330144),(341,136355549864131),(345,36876591425291378552782870),(346,9298276029016866521177),(347,9150625516332567158904),(348,118211728736406),(349,36876702119272117585764384),(353,932345739991900206),(355,968358036416872464),(357,15089945614031377539106),(358,2535603294400404433204096350912616),(359,1040432130646196270),(360,1058472919313989746),(361,113811735633966),(364,302093037140557983987532046358),(367,1135039061318140015),(368,237502699847790),(369,1035946125620854927),(370,10201727009),(371,230905630081134),(372,4501537039218326855722),(373,55313890910169072799588398),(375,33615920470890978041777884318858711198561384808480),(376,139104932872306),(379,36876591425269385568452633),(380,228706606825582),(381,1044962121035997319),(382,235303676592238),(384,233104653336686),(385,8338896709049076080754),(387,269894505384981744420605149194),(388,1053956124540198958),(389,127008090284239),(390,15938482319629830635534),(396,123708951158919),(399,500951145502305101212948513423655077814286),(401,4612235516959514820640),(402,93468018745393),(403,1121515618656944322),(405,74962256289213457201840183),(406,9187518998432672481474),(407,113647365517094693798469720),(408,12322920481182758551566),(409,8855477611153213751342),(410,563003285641314360),(411,302093943945616698239709945889),(417,1585320400450592800),(418,343045836792533026641961719208730100514849),(419,8634085150468600701017),(420,138555109105784),(425,1040432129304018990),(432,1072111387911905331810694070286),(433,132506252337294),(437,15101190289),(439,614090803521196142539758641198),(440,94905178363248771911311409),(441,63140865403077601988299147267443097672),(442,160632220774951265949223236720373067431968),(443,1441214007192518703),(444,1711436585998639164),(445,114363101986887),(446,1657386792527716369),(447,623994323983012569196645531696),(450,1657386792259280913),(452,14429577351),(457,1711436586065633340),(459,131957100494959),(460,138548129783824),(462,8855364976076176875535),(464,12214804599),(465,126457662529564),(467,15100502131),(480,8523413693780991688887),(481,1062978720179241074),(488,1040455772025577518),(489,129208120270962),(490,8523413693780991590447),(491,1441220604195176480),(492,55497500151550153950884898761532309574),(493,132502560841774),(494,571990864562561298481797668896),(495,3481903),(497,1040428280677720110),(499,4501537040867325763616),(500,15705333875),(502,66526963531801),(503,594281948618308269984803373088),(507,106394622638968621897539616),(508,1117024664687673455),(509,118210520572055),(511,413517614572544475798121668658),(512,15436898419),(513,193520556769312),(514,193520556703776),(516,12987016787981636993041),(517,118207768829998),(518,127005875036275),(520,37783101309046964621672465),(521,15100510266),(523,1053965465556475937),(524,194620672491619),(525,194621209362531),(527,100616455241843),(535,8486515702033878106262),(537,37783396492985339040170016),(538,36876591425296876513656864),(540,36876702141798912486989903),(542,279804675123381625397363220514),(543,623984044792735592065625030714),(544,10884029392041627942946),(545,129208119902322),(546,36876406930837839584550929),(549,7261558255355645833790912595812422),(553,138555109695602),(554,27587070084458534056430620200065957891522343288866),(555,36876591452328371359072338),(556,1360508812254895184586502828744692704672497696),(559,9150593984532468097113),(561,4612217503660516982826),(565,13282160193960348811304),(566,13282196230454150496295),(568,136905372786883),(569,9150666051477992169518),(570,1878064270559109175),(574,9335110974215340597362),(577,124257230561394),(578,1139547610694869106),(580,109411956121223638827786285),(581,1139534962821079154),(582,1121520564311597170),(583,74962256293718160435232903),(584,4501537039220810121241),(588,4501537039220810055712),(590,614064203168231011479414325280),(591,846825948905777046959218540599),(594,4612194984013112664096),(595,11585690244223527698479),(599,1414197357230645290),(600,14020088512500852465771),(601,136353804116083),(604,96722588838731328396951584),(605,136354877857907),(608,5030488235405745186726502839320608),(609,1135039063399170220),(611,5030319866190784483553736753799200),(620,9150666050926625734753),(622,623984043833482362989916315680),(624,1035941171979771982),(625,1117005965272440910),(627,16912441459),(629,41875428253165141627907135881955696672),(630,123153557643360),(631,1134973634269265978),(632,1657386792662114352),(633,1585384724699553824),(635,13020217458),(636,1441218407722090521),(638,8670902037840741163055),(641,968374534259236910),(642,129208119345207),(644,37783285803524144230694929),(646,16980467938),(647,4501537039218326765600),(648,10268844167),(649,1040455772629164078),(650,623996742056138863314857304119),(651,247605841542286926641138581510),(653,13651153631026661179442),(656,9298276019114752237646),(657,100616455118963),(658,1058473471284396146),(659,37783285776497049512304672),(662,100063813460022),(666,13724918087124272185396),(667,13724936101522781667380),(668,36876591425269935727001638),(669,579423642585383438020818362382),(671,4501275802401587413024),(672,37783433399996383190540335),(673,131948911796241),(684,123314861355260900778098742),(686,4612217505309784399904),(687,123707340300430),(689,911198830801367131686362013713),(693,3947873480190300905486),(699,78620316254224),(700,128654001684526),(701,131957100691567),(702,1441214006856851488),(703,3367562266169254628227101940138291628173754402),(704,36876702141797263689318456),(706,623991297388386553160221999146),(707,14429503542),(709,15704481907),(713,1080987069696565344),(714,517290344743235864994702917160069933506608),(716,13577312605488510992431),(719,128656685785146),(721,500915584819742856622223042931777964703778),(722,886435798775101724901966823471),(723,11437733491712637460502),(726,1117024664419229808),(727,36876591438807675395760160),(729,36876702119275415650828335),(730,3367562266169254635655346786338838430861312034),(731,792726998207307791),(732,131955220668474),(733,13577348635934461648913),(734,1441275032503779360),(742,4501469473131100495894),(743,1035945575932084358),(746,15052993577442018517068),(747,36876591425302374742835242),(748,15089887040847405711394),(749,69823804974949733793898542),(750,3023169),(751,106394622792129499450056736),(752,3547451),(753,594254744688025697820195807264),(754,6288274921542192701679705044402216),(757,3514641),(758,4501537039218326831136),(759,10268844090),(760,4868332964280395626609110254305312),(761,11806425144171730042905),(765,14647165183078376472610),(766,14794739135668052885538),(767,4501523526770110160943),(770,8486434619096227233838),(772,34156213174242234534854688),(773,3350823),(774,129208119345199),(775,1040445325188325422),(776,8006436432023053410336),(777,33247673864889770906533920),(780,1117019159411531835),(781,131957099716666),(782,3547439),(783,1396182408629731366),(785,96723216208173269390852128),(787,594280737404822170386959818784),(788,3383607),(793,3547447),(794,614054529363309102598229131288),(795,3350841),(796,3383611),(797,932338592495231022),(798,139104864895009),(799,1117021365884346474),(801,1080987069696835665),(802,96723215838844014482128951),(808,3547457),(809,3187043),(810,126457662529583),(811,36876591438811523149332527),(813,91268995489841),(814,15032860705),(815,4464548962834349219872),(817,13960339502),(818,13087473697),(820,11807033223039217827872),(822,37783433386487233576230954),(823,129205636636817),(824,3514703),(827,91277958146518317667762190),(829,74962256311735307723489326),(830,4501537039218326831152),(831,15033630753),(832,12618036865563303231567),(833,13872496542763753201720),(834,3514711),(836,131957099716636),(837,15436136550),(839,62263849142732406326157344),(843,37177678956864890151895065),(846,1053925883138138136),(848,16107225200),(849,1053965471932342368),(851,96723363845204846253522976),(853,11142328859913443688465),(854,131955220856943),(857,13319008618069786681350),(859,309521886412792890744310784032),(862,794657),(863,3416427),(864,3481963),(866,6309335975592506908727),(867,136349106503713),(869,4501537040867594199072),(871,15704572010),(872,1117024664486862982),(873,15705358563),(875,824256598410469415),(876,517290347014873168546452333244546512527408),(877,96723363845189453090504736),(878,1135039063197188207),(881,4612235522460697321531),(883,3449203),(884,131956831281199),(887,138553498493024),(890,106394622638951579467309088),(891,100616052613262),(894,36574359997414816984006688),(895,131957099716655),(897,1693489807252824152),(900,123154899255329),(902,15772434479),(903,2914855805465093472273),(904,15772172422),(905,131955220668463),(906,4868288373049288597692715863760928),(907,8486326530504804843567),(909,69823804979453883109654575),(910,96723215973965194959642656),(911,124523824041339880248442897),(912,1441184320109936669),(913,9150625515233054761018),(917,36876591425274333773430801),(918,1040445321497026649),(919,13577312604388260962351),(921,4685749162496502157164535771234336),(922,5030592233853840445008570049052704),(924,1117010364996706320),(926,13893132334),(930,1597611),(933,8265105228602035347534),(934,10201645080),(935,87971198984238),(936,36876591425275983040847889),(938,9596944400),(939,123708950847534),(941,4169450602749730611232),(943,91818214146094),(947,106664977424430),(950,1117019714201510003),(955,106664775770158),(960,123705125642286),(961,1044962121572474926),(965,113811266027566),(968,1040432131183132718),(969,84122707042350),(973,1097786),(975,127008023109678),(977,13825523790),(978,13892632622),(979,87970997657646),(981,15033483360),(982,704545),(983,1860049875405430843),(986,767592644287603506904402681881),(987,1080992564167696430),(993,16644096120),(996,14315123789751940145186),(999,1441184319908610073),(1004,2064445),(1015,126458199982199),(1028,1008923972396064826),(1058,1117010369157455950),(1071,871584749544235018415329902624),(1072,8634040080387332194393),(1075,1441214007192444960),(1112,7383589410300383433029353218596896),(1117,13208400242012188368931),(1123,4501550551666140766240),(1124,9150621011627119288416),(1128,123707272855606),(1129,3449209),(1132,517974434314149943),(1133,3383599),(1135,9664471073),(1136,299617157098822180734593597472),(1140,1441220604195176496),(1147,3481959),(1149,128658095661223),(1151,15839617219),(1158,2535581007247017824929279593553934),(1159,1441214006924009504),(1162,131948912025659),(1165,13872496536165609562167),(1169,8855491110951476633678),(1170,136354878636151),(1176,11142315338119512449038),(1187,132506252337287),(1190,2629947),(1193,139104396075234),(1197,1441184870067208224),(1198,3514721),(1199,2892097),(1200,33247673864889770638049294),(1201,3481935),(1202,1080962878159519856),(1203,3416379),(1204,436893148279865373),(1209,13577312602188029493265),(1212,13087727702),(1214,36876591425296874567237661),(1216,37783174879837282938126358),(1218,3383639),(1220,1135043459901522039),(1224,3947873480190837784623),(1228,9150593984536427307062),(1230,3416445),(1232,1117015867252465760),(1233,15235211415),(1236,136353804116026),(1239,118209782136966),(1244,128656685883470),(1246,3383631),(1251,1117019165250486383),(1252,15435874365),(1255,15503745190),(1258,1117021358501781547),(1259,8634112177563386011744),(1261,136355146326136),(1262,16913350779),(1263,3481969),(1266,1053965465556877359),(1277,128658296496230),(1279,128655075270710),(1280,1080992560945946667),(1288,1117021357562339383),(1290,33247673864889770906484750),(1291,13355929156955920621615),(1294,136349642858551),(1300,123151745261627),(1301,106664977424550),(1306,886400735498758529246915125295),(1309,136351656632378),(1311,886401642377635721902182555727),(1313,136352528539703),(1315,1135033564296872055),(1316,4612217503660516966432),(1319,8855473096552094556231),(1320,9150512885652569923662),(1326,4501550550016873332768),(1328,113257952993358),(1330,13892706350),(1333,131951059410991),(1334,1116976276981882938),(1335,9298122867041077305433),(1338,14429773959),(1339,36574175471422334782791712),(1340,3449191),(1341,127008023109774),(1352,131956428636193),(1354,136904298913975),(1358,1117024663345487984),(1359,131957099815024),(1364,1117021364273741935),(1365,1135035762783256687),(1367,8523413693231168536710),(1371,8486470661088325591190),(1375,923334690366144648),(1377,136354877857850),(1379,13356005721448725102666),(1385,127008023109782),(1387,113809722359953),(1389,1360149213027319846),(1392,1035946125620854918),(1393,1116971880411979792),(1396,1441184319573041169),(1397,1085494518957400233),(1398,4501537039218259673130),(1406,1135035757279698987),(1407,35667370444245375698337821),(1408,126458870587488),(1410,138554573152482),(1413,13960339591),(1418,13208413754460270772294),(1420,9150666051479267893455),(1426,100616052547719),(1428,8265082711149895884847),(1433,1080990362393010288),(1442,15772434637),(1445,113811735707783),(1446,1008920128266698848),(1447,128652525133840),(1448,37782916796570231252451357),(1451,127007553347719),(1457,13892198415),(1458,13577366650333239713809),(1461,13577366650333038239821),(1471,1585320400987529296),(1472,4501537039218326855730),(1474,1441220604195110944),(1479,11437499272096421175334),(1480,1053968771004162154),(1487,113254932652091),(1490,8855446079355061403737),(1492,123705327009934),(1495,138552290533454),(1496,14429905030),(1497,123155503333409),(1501,1080990368768385136),(1504,118209782218897),(1505,8634112154473641828406),(1506,126458199466012),(1509,8855364996965891448886),(1511,13577312602188096602159),(1512,15053101674829869383732),(1515,1053968764360220730),(1518,1116976279464910935),(1519,106664977424518),(1521,1117015863091470423),(1523,1117015867252736089),(1525,100615381368918),(1533,127006613635255),(1539,15503909047),(1540,37783101309056311812915232),(1541,1035946125621125254),(1544,9298276032309361516649),(1550,9150512881256066572303),(1553,9150639029324163661929),(1554,6774919088359350094986369808326673),(1555,1585333595798167584),(1556,12322888959833724805134),(1558,124806650757288),(1560,13960339651),(1564,101167351849095),(1566,69823804974949733793865862),(1572,11437499272096421175318),(1575,8633760842366491402264),(1577,9298194954321861992519),(1582,927840490828922958),(1583,128658296397871),(1585,128653062004760),(1589,1053942371987087403),(1593,12987052816778589241376),(1595,55500299371676765250809424672625123375),(1596,6774938895399978805198602399047727),(1597,1414197357230645298),(1598,968380583989420183),(1600,1855545175393804320),(1601,96723363782084074471358512),(1602,128656685785135),(1605,15705317499),(1606,131956832059503),(1610,1135035764393869423),(1611,1035951073422860384),(1612,1135033563760001135),(1614,128658296397882),(1616,128658296397852),(1621,128658297176175),(1622,131956831281210),(1625,126452092526694),(1628,131949650665584),(1630,136347697217651),(1632,1117015867252219962),(1634,1008885487811043375),(1635,128657893843040),(1639,4543636121564092401994488598618144),(1640,594280737700024120413256015904),(1643,126457662529594),(1644,1414197357163397149),(1645,1589837742698094634),(1646,932345738918305937),(1648,8993382433),(1649,1445722554622238770),(1651,4501537037568992231471),(1652,11585361481450796834863),(1653,118211393020039),(1654,235851754438688),(1658,15704481820),(1663,36876591425275983107956753),(1677,12987016787981637378080),(1679,136351656132665),(1681,12986944724889504055321),(1683,37783285803525792155828241),(1684,1860051525008474171),(1686,4501523528419377602602),(1688,34156139337725794039750688),(1698,13577366650333239574575),(1699,1927607718643613743),(1701,594278926599015239825683587153),(1702,138553901146214),(1703,12322933991431280402446),(1709,136349642866745),(1711,1117024661197946937),(1713,126456051982394),(1714,11806479223651947700256),(1716,5030631862445306618670890688569376),(1724,15033565217),(1725,138548666654744),(1726,8634004010904221769771),(1728,36876591425302372192575535),(1731,1121523313090437255),(1733,1117015862554853409),(1734,83571004350492),(1735,136352462463127),(1737,127006613626937),(1738,91277847448039477437923375),(1743,76171182081748212751130656),(1746,75264487717037240870101024)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2400356 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x44a08fc5c10131 0x1bf2089c0990b92 0x170440d81318a56 0x347c40588070e46) (w 0x63c30f41519032 0x99c314863904b2 0x80436d88570c8e 0x2b4a0aec4d70b56)) (q (w 0xc2c1d88433025a 0xa0443c412d845e 0x1bac28d416f8006 0x10cc4c080e5072a) (w 0x574096800302de 0x75c2d58001045e 0x17427e40e580b2 0x39442a87c3025b))) (q (q (w 0x2a41008151023e 0x44c26b80990002 0x1e440340e580b2 0x16408984d70002) (w 0x5720a8c09901ca 0x5440eb85c100f2 0x44c04c80590002 0x1e442a415181ca)) (q (w 0x44c26b80e502a2 0x1e604c80590002 0x3ea04cc26718f5 0x8bc35e88790a56) (w 0x197408f858d03ae 0x16603c80590152 0x1e402c86bd10ed 0x428281c30156)))) (q (q (q (w 0x2054027880680b3 0x2ae2df805880f3 0x11641a182cb0ba9 0x202c2f88807042e) (w 0x1a343cc880d102a 0x19bc32140e5853a 0x257420184051a96 0x70c3ec82590c82)) (q (w 0x1642e2829881f7 0x1c42089cb450156 0x47e0e184770f06 0x206c3a9822d00f9) (w 0x78c0a78c7d1a5a 0x70c055855100b2 0x113c1d441518302 0x146411285290b06))) (q (q (w 0x18cc20a81d71892 0x154417386e705c2 0x11643bb832482bb 0x20544058807042e) (w 0x30b40a8815d0f32 0x78c2ad8437023e 0xcb40c081130aa2 0x16419383ab010a)) (q (w 0xcb412580010386 0x47e00081c300b2 0x85c0a8c1b308b1 0x5743cc8815100e) (w 0x21408f87131b3e 0x60419683270756 0x1640f1855b086e 0x40e180ab0aa2))))) (q (q (q (q (w 0x89c00a41138226 0x10dc100881501ca 0x1640f1855b0002 0x77c38840e58aa2) (w 0xf407286c5023f 0x78c00081c300a2 0x58424d40e580b2 0x58626e885082bb)) (q (w 0x396001815d01c9 0xf407d814f023d 0x1442c985b903ae 0x1640e180ab03c6) (w 0x3940ae80518002 0x2ac261811301cb 0x39207dc0590b8a 0x37e00081c301be))) (q (q (w 0x22640a80891015 0x154402c81e30d8a 0x39400081810496 0x3ec18d849b01be) (w 0x171407d831b02ba 0x26c45440df80b2 0x1adc1b887c510f2 0xb8400280b50bc2)) (q (w 0x1e2a002c551053a 0x39606f815f02fe 0x394094812d01ed 0x37e06f80010402) (w 0x215c1a581510009 0x15443e288a905be 0x10dc125800481cb 0x19bc3b240f78ab6)))) (q (q (q (w 0x1c4c2ae811b0bc6 0x70c072826701ee 0x10dc2ad85510112 0x1640f180ab01be) (w 0x164c35b40f78002 0x1207dc55110f2 0x22407d80f700a2 0x37c21b855b0aa2)) (q (w 0x402c81e30156 0x5540188212800b 0x220c3468633030a 0xb8452484630f72) (w 0x1c4c2ae8161053a 0x39407b8003000a 0x10dc04481d701f6 0x402c81e30ab6))) (q (q (w 0x171406f80ab0aa2 0x19bc398400580b2 0x70c4058bb301aa 0xf438980e08063) (w 0x78c01881d70aa2 0x37c0e1800500b2 0x1642e380590b8a 0xf4c2428b04800b)) (q (w 0x1400080590063 0xcaa000c0590b8a 0x16000858b0b7e 0x154302832506fd) (w 0x2d943368731029e 0x205440580051036 0x1b5410088111026 0x162c2a8857b053a)))))) (q (q (q (q (q (w 0x7cc3d240058002 0xf653280010af2 0x80433481830bbd 0x15ec14e868d0c8e) (w 0x42a8858b007a 0x15ec0d240518b7e 0x1602880050002 0x146060808505b1)) (q (w 0x16606185510e12 0x146061855100a1 0x162c00280590cb9 0xfac002c0010af6) (w 0x226c693873e80b3 0x2ae0df850e8113 0x171c40c8d1f0081 0x15ec14e86f90402))) (q (q (w 0x142a880010b16 0x15ec02c81a500b2 0x76410540058002 0x5ac06581530bfa) (w 0x219c113819715b6 0x9a4088845d08c2 0x2f5c2d28813102a 0x8043cc880d1022)) (q (w 0xb8430e829d0c8e 0x15ec17386e714f2 0x142a880010b16 0x1d8c029807a8083) (w 0x75c037889d1126 0xb9c00280410dce 0x42c585510af6 0x231c2f988a10ab6)))) (q (q (q (w 0x1414e8647113a 0x42c585510af6 0x36541418b8e80a7 0x75c2a882090222) (w 0x14c10489c900b3 0x18cc30e804103ae 0x162c2a8857b05c2 0x1062c880050002)) (q (w 0x54c28e81ed08ad 0x2340458adb073e 0x5c0888a3508c2 0x2f5c2d28813102a) (w 0x1874100880d1022 0xb9c3738a7905c2 0x1544000858b0af6 0x8bc0084017800a))) (q (q (w 0x191c44e889300ce 0x1784319861d053a 0x15ec17386e705c2 0x142a880010b16) (w 0x1043d680170b22 0x1043d680170bfe 0x4600280010b16 0xd040228339100d)) (q (w 0x35140cb82bf0652 0x206c0888a35158e 0x20445eb8813102a 0xb8430e829d0daa) (w 0xbe435f82e714f2 0x42c585510af6 0x161200bc011000a 0x75c2a8815700b2))))) (q (q (q (q (w 0x10404c88a28083 0x14008801703ae 0xb8430e86330bc2 0x42c585510af6) (w 0x2c642e18068800b 0x80468f80150006 0x41f4858b0aa2 0x462df8815000a)) (q (w 0x8bc46c82650f19 0x562a88437016a 0x4600280110b7e 0xccc26282bb10e1) (w 0x2c6400183f90b16 0x14000839707d2 0x462df80110b86 0x1c2200bc3eb0cb9))) (q (q (w 0x162c00b805107d6 0x30c3db80110002 0x1d4a008c0010022 0x2d9411687310bde) (w 0xa7436a880b00fa 0x440985510b16 0x106008881b102a 0x4400087d903fd)) (q (w 0x692020c0410b8e 0xc8a020c0410022 0x1a2401280bf09be 0x39c13384c510e2) (w 0x1b741f4858b0666 0x10430d8011072e 0x14542e38001000a 0x10436e861b01ce)))) (q (q (q (w 0x4400085510402 0x1460d2865c8083 0x1c2c029c4b11031 0x204c2c58551053a) (w 0x4440d88150002 0x4402080510b8e 0x15e202cc011034a 0x75c53280c107fe)) (q (w 0xe5c36e861b04ce 0x4402080c300b2 0x46000858b0aa2 0x347a020c0e30229) (w 0x191c40a890f0b7e 0x9cc2d14059853a 0x89c02c881b0946 0x6cc48786cb118e))) (q (q (w 0x8043cc8813102a 0x1b543238005086e 0x154400886ff053a 0x188a002c0010b16) (w 0x17fc02cc89d0366 0x1bfc14e86470402 0x162c00885bf0aa2 0x13aa033c0050002)) (q (w 0x75c03384a70aa2 0x1bfc17085e1000a 0x1544000858b0022 0x31a033c017000b) (w 0x1a6000858b0bfe 0x14008806707d6 0x1be32e800480cf 0x206c03785c700a5))))))) (q (q (q (q (q (q (w 0xa743858813102a 0x162c2a886ff00ce 0x12029c0110002 0x1a6029801100d2) (w 0x80464185c70a29 0x4437f829d0c8e 0x19c000858b0aa2 0x14c2ff806900a6)) (q (w 0x66c000858b0022 0x18cc2f0800500a6 0x162c00886ff05c2 0x29b2002c0010aa2) (w 0x1cd438f8cc1058e 0x16fc14e880b1032 0x2054000861b0402 0x4002829a8023))) (q (q (w 0x1e4c39840538402 0xc66082330812 0x18a44c288d312ba 0x191c325864f0436) (w 0x202c1038277010a 0x80468f800113b6 0xfec120406783c6 0x1a6000813f000a)) (q (w 0x1102037c4730f35 0x15f40fc85e50372 0x1a640fa86510c66 0x201c10b8d1b11c2) (w 0x19c0348cc100de 0x72c68f8053086e 0x4409f81e313b6 0x20343cc82011016)))) (q (q (q (w 0x2054000861b100a 0x16fc51d4011800a 0x4610085c30022 0x2062033c3870a69) (w 0x277414e86470086 0x1f6405b406f8002 0x2054008881b13ba 0x302203dc0011026)) (q (w 0x202c3cf88070fb2 0x204c40a80111036 0x358c2ab80030002 0x28ec2e3820100f6) (w 0x1e6a008c20100f6 0x31cc03c834116ae 0x1a44ae80031982 0x297448788110c9e))) (q (q (w 0x80440c8d1f098e 0x6cc000861b100a 0x1440588150022 0xdcc293407b8b7e) (w 0xa741ab83510e16 0x128c46381b30102 0x22e0a483d480fb 0xc045875b100d)) (q (w 0x128c03e85571ac6 0x202c03d89dd1036 0x186c40680050402 0x4440a80011026) (w 0x206203ec5c300f7 0x1f44ee88c70b8e 0x2054000801100f6 0x10f200bc0170023))))) (q (q (q (q (w 0xcdc0368b6b0a66 0x206468f845d0d06 0x1be436a880d0f32 0xacc1c085c7053a) (w 0x1cc43c080850b9a 0x18440382c506fa 0x197406182011022 0x204c40a881b0946)) (q (w 0x5c4ee829d0daa 0x1eb42ab80010c36 0x3a42bc406d8022 0x1ee3a7880514ca) (w 0x1f604285a70af1 0x1cc4045c78100aa 0x8cc03d880706fa 0x128c2ab82011a3e))) (q (q (w 0x171c00088131036 0x1be4319868500da 0xa7417082fd0daa 0x186c32e801713ba) (w 0x155c06188150002 0x42036c0110f5a 0x121c198407b8cba 0x1aac1be8047069e)) (q (w 0xd541b58730811b 0x347c1a281af028e 0x20436a85c71032 0x277440d829d0946) (w 0x1b40d9807b002e 0x205400887ad0aae 0x1e64406861b1026 0xa6a008c0010402)))) (q (q (q (w 0x1c8400640178402 0x1b614e8647045e 0x1541f180e90cb5 0x2bfc13281a70982) (w 0x80403688a10f1a 0x8bc399887080db 0x1b41cb83f9098a 0x9f405480110002)) (q (w 0x1b6002820100a6 0x275456d820319cd 0x187446383e700b2 0x1bfc14e82e10c8e) (w 0x44000820100da 0x2a4081406d8152 0x1e9203dc2011abe 0x403d839708e6))) (q (q (w 0x1ec37f810280f7 0x4100806d1abe 0x3a2036c0530152 0x9f43848579024a) (w 0x1b4002820100a6 0x106c244407b8002 0x17d42fb86530bf6 0xa9c23380188103)) (q (w 0x1be41dc891b0e06 0x8bc17e8685053a 0x125401f83068033 0x1764352841b142e) (w 0xbe435f801910d6 0x2b6c08581b31262 0x984170861d02ae 0x191c117837704c6)))))) (q (q (q (q (q (w 0x35a00cc4c5053a 0x21ac0408517052e 0x6404680490872 0x43c132826104c6) (w 0x2b6c1bb89310216 0x1644020822f0366 0x1b5432387ad086e 0x19c4170861d053a)) (q (w 0x131417c86bf05fa 0x18f406381570152 0x14029801100f6 0x1b4548800100da) (w 0x10243c98b4e8033 0x1a5c4ae808518c6 0x1c84132864f040e 0x163c54f85ab0f0e))) (q (q (w 0xc09f81cb0022 0x9f4000822f00d2 0x31ca024c201000a 0x193c4dc895d01b6) (w 0xd1c0248059009e 0x8bc06380690006 0x276c6638a9f0b1e 0x2a4029827d0032)) (q (w 0x1400880010402 0x30440de40198b7e 0x14540e083d7111e 0x191c12b827f000a) (w 0x8044ee857b053a 0x12605480110002 0x30202cc5150489 0x172a034c70900fa)))) (q (q (q (w 0x4034406d8032 0x6fc10a40698186 0x1ee06c87d90e92 0x1ec3b58a6f0921) (w 0xedc1d9826a80f7 0x206001828b0baa 0x14c030879f00f5 0x1b7414e86471152)) (q (w 0x3ac00c800113ba 0x1b74454829d0d1a 0x1ee000801913ba 0x69c3c5860f02c9) (w 0x4403d80531492 0x1de04a8076811b 0x23442883430102 0x1cc3dc889d0eca))) (q (q (w 0x1c2c113822b0726 0xa7408d85ed0d1a 0x644ee80050402 0x14c036855b0002) (w 0x1b6008807b04ce 0x9419184df12d1 0x2774008868904ce 0x4036807b0032)) (q (w 0x3bc0928578804b 0x94532807b8666 0x14c000806d072e 0x1b8a012c01102c6) (w 0x21cc438887902c6 0x644ee8011004a 0x365444d40258002 0x14e0d9855d1146))))) (q (q (q (q (w 0x22a4500826705d1 0xb8430e805300db 0x644ee80110282 0x14e00080250dfe) (w 0x2bf456d820315d9 0xb841f3855d0c3a 0x1bfc00c89dd0022 0x440b180250002)) (q (w 0x155c01d80028103 0x204454889d0a82 0x44002820100a6 0x9437f801913ba) (w 0x155c37140258002 0x3343c78a910f5a 0x68443c403b818e 0x155c063803b10e6))) (q (q (w 0x4400c89dd0f5a 0x170c00cc0250002 0x2a41008058804b 0xee000802513ba) (w 0x2994000807d1751 0x127c3da857480a7 0x16600188610ec6 0x14c02c84c500f5)) (q (w 0x192c314898511a6 0x29946b28a7b0c8e 0xec1cb86dd07f2 0x80402480a90a2a) (w 0x401280190022 0x70201dc0190b8e 0xa743238257118e 0x1bfc100802513ba)))) (q (q (q (w 0x6201dc0010076 0x228a01dc03b0b8e 0xea024c89d0aba 0x1e1a01dc01102c6) (w 0x62029c7410192 0x155c17086330116 0x944ee803b0f5a 0x2dc03840598002)) (q (w 0x1d3c36780590fb2 0x155c10085150186 0x944ee803b0f5a 0x33c3b540718002) (w 0x164172407b8e92 0x155c100851500e2 0x4012803b0f5a 0x13143ab805280e3))) (q (q (w 0x640008071072e 0x150c3a140718076 0x1643ab839680fb 0x80428a807100fa) (w 0x1eb42ab80190002 0x642e380250076 0xfc28b8aec80b3 0x1764352841b0bae)) (q (w 0x24c456d80130216 0x98c4478afd1b2a 0xddc4748c8304c2 0x191c00880050366) (w 0xb8430e8041053a 0x1eb42ab802513ba 0x16400086ff0076 0x44100851500da)))))))) (q (q (q (q (q (q (q (w 0x1eb42ab802513ba 0x16400086ff0076 0x1e92002c0190b8e 0x19da008c3e90a26) (w 0x1f240ea82030096 0xb8430e850f0412 0x17040024013844e 0x6427788188033)) (q (w 0x142e28019034a 0x640738c94804b 0x198a01dc001193a 0xec65080bf0682) (w 0x46558c5f193a 0x960008025020a 0x1d8201dc01900a2 0x34c46f882f003e))) (q (q (w 0xec20b8105099a 0x140008025018e 0x12012c0050b92 0x64037403b8b92) (w 0x40128016807f 0x191c02188ae802f 0x19c2ce4025853a 0x1d1c0db85fd0dda)) (q (w 0x89c115801f0516 0x20fc3e088770c8a 0xe4c6b28a4907ae 0x7c6c5404384ce) (w 0x1a41178a1d1486 0x14078803e803f 0x140788024807f 0x10c000801913ba)))) (q (q (q (w 0x3c414e870b0c8e 0x400c89dd000a 0x172400b803f002a 0x277405c4015800a) (w 0x1b6a012c0010032 0xf5c38e80130176 0x222c45787c104ce 0x191c353803f004a)) (q (w 0x277400280f1053a 0x5410080010032 0x14078801e8027 0xb8431985c9002b) (w 0x4c00089dd01e2 0x14e200fc0050032 0x8c408585810272 0xfe32e8012804b))) (q (q (w 0x5342ec82a517a1 0x82433e81cd0352 0x11ac15285368087 0x9842ec86bb0de2) (w 0x15cc012804304c6 0x223c43c82b51236 0x8bc14e86f90f8a 0xfc058854102ae)) (q (w 0x5c21b84db045e 0x644ee800501e2 0x31c00f87ad0302 0x22ba012c0130002) (w 0x31c01288190a82 0x644ee800501e2 0xec00f80130002 0x4c2009c0050b8a))))) (q (q (q (q (w 0x206468f880b0e46 0x64100859f1036 0x400985b1002e 0x9612888ae803f) (w 0x39c11780111551 0x5c0008019004a 0x10ca008c01f0026 0x228c4508a110e5a)) (q (w 0x442688c8513ca 0x5c00c8001003e 0x18455540118026 0x4c20b80c30032) (w 0x11d4315401f8002 0x197400f8267002a 0x4c0008011082e 0x202c39183348023))) (q (q (w 0x8042cf881b1a3e 0x4c00b80190002 0x4c01e8aaa802b 0x294200fc0010032) (w 0x100c55483cb0d3a 0x3594327895d00ee 0x8043cf86a31552 0x1cf402f84f6804b)) (q (w 0xee00280170022 0xec351865f1551 0x7c13380250006 0x440098001002a) (w 0x1cb46764011802e 0x279435388a10c9e 0x80400884d1190a 0x5c00980190002)))) (q (q (q (w 0x15e4092875e8023 0x105c06384cf0e12 0x4c00b80010022 0x1d0406787628003) (w 0x142e480008023 0x1eaa000c0050b8a 0x4f431d400589b2 0x14009c1210586)) (q (w 0x40e1801d05a6 0x5e000801c802b 0x5400b83090009 0x2cc5244015809a) (w 0x1c3d240199146 0x2f7a00ac015002e 0xb3c0d181790486 0x7e09189cf048e))) (q (q (w 0x32b43988d5b013d 0x3f43d24025902a 0x1e9200ac017002a 0x1d400a403b8612) (w 0x5600b803b0802 0x1cf4169801309ed 0x4e0268017002a 0x4aa00ac55d05dd)) (q (w 0x3bc386403b8142 0x3e400b403d8026 0x6ac2e5403f8386 0xfe00b803f0632) (w 0x70c01f805d01f1 0xd041bd403f802e 0x275c0d985b3162a 0xfc439887710de)))))) (q (q (q (q (q (w 0xd425d82e714f2 0x10e00986e9002e 0x204c44e80151125 0x10414e86d510fe) (w 0x5637482e10c3a 0x29ac3138aff1b19 0x3045d480dd004a 0x2f74668404b8dd2)) (q (w 0x540258093009b 0xc01a84bb007e 0x5c01d84d90086 0x9c43c6403b8026) (w 0x206445388a10366 0x12ec01f80130076 0x54498879a8077 0x15c535819313aa))) (q (q (w 0x187401f803b008a 0x4c37484bb05c2 0x148a01dc017006a 0x1b5c56d40518212) (w 0x309c021405987ce 0x540258ceb0006 0x12ec17e895d007e 0x17400986e9006a)) (q (w 0x10e01d8017013a 0x228467381cb00b1 0x10c40c88a713aa 0xb8430e803b013a) (w 0xfc00986e90976 0x339a01dc017006a 0x284021c7170396 0x11402b819880bf)))) (q (q (q (w 0x228431f801480c3 0x12c0498d5a802b 0x205440c880b07ce 0x21bc5f38cce8097) (w 0x134001406790e6 0x12c021809300be 0xd401f801509b2 0x1e32021c0170026)) (q (w 0x10c45381b315fe 0x136401f80150096 0x4c00b80350dd2 0x13604983608087) (w 0x15c0308a6b004a 0xb8430e8043008a 0x5c01a80150dd2 0x2492012c013007e))) (q (q (w 0x401280438b0e 0x356c2888730804b 0x206402583e70e3e 0x12e374829d102a) (w 0x72c13280590f11 0x12c0ab8ce71b02 0x5437482e10c3a 0xc0c4924015813a)) (q (w 0x94004805d002a 0xfc36980130076 0x4200ac017006a 0x4606186f706d6) (w 0x21c4008805700a5 0x1eac1b582e48023 0x5426c80c30dee 0x1843cd4025802e))))) (q (q (q (q (w 0x187426c8011004a 0x1ba40c0892505c2 0xfc00b8015006a 0x540618b4b0026) (w 0x961b18015802e 0x5640d881730a1d 0x20640ee880b004a 0x4c01e8c5f0642)) (q (w 0x1f0a012c017006a 0x17c2e7403b83ba 0x541b1803510e2 0x5c01e80250076) (w 0x331429d40258026 0x1d1c0d88192807f 0x172401f404b93aa 0xec012804500ae))) (q (q (w 0xf462f8017002a 0x9600080430026 0x33ac0018c271015 0xbf44ae8819004a) (w 0xd4009881109aa 0x33fc3c6403d802e 0x4743a381b1007f 0x92021c34106da)) (q (w 0x170443c40539616 0x14c0218b291492 0x33ac00180350026 0x9400b8947007a) (w 0x27244ad4043802a 0x1cfc34c81b10ca2 0x33ac1a0836d10be 0x4c02184d5007a)))) (q (q (q (w 0x540128017128e 0x33ac49280251616 0x2d32012c025002e 0x2d2c01d85c90186) (w 0x5401280c3003a 0xc4445840158002 0x14642b485990cae 0x93c35286cd0832)) (q (w 0x1874373857f0bb2 0x98c11d86470daa 0xa7417082e704c2 0x6cc26586cb07ce) (w 0x18741308454804b 0x6cc17086cb07ce 0x1f9c2968024807b 0x10e00087f30f2a))) (q (q (w 0xd6c0498ad70e61 0xf9c26584351ab6 0x4c40a87231016 0x4a029c035002a) (w 0x3e202cc0150c1a 0x1034009870d0542 0x16400b805f802a 0x41ee87fe80c3)) (q (w 0xe8400a801309a2 0x1ffc3f889ff0ff2 0x3d2034c0610002 0x1b600a840d0556) (w 0x10d41a08c3101f1 0x4c39686cf09a2 0x542068061006a 0x5420687c300d2))))))) (q (q (q (q (q (q (w 0x5420687ab00d2 0x20fc1e0406f80d2 0xfa403785450966 0x1be034801500c2) (w 0x18400986ff07b9 0x1c600a8069006a 0x3e417d84ff16ad 0xf203ac5c108a6)) (q (w 0x1ea4438887302ae 0x1de37f800110d6 0x1f044ea803d114d 0x14c03b80711116) (w 0x4c00080750dfe 0xd40308015086e 0x26ba029c06f00d2 0x1c60508a7b00ba))) (q (q (w 0xbec16e805d005d 0xadc4d187c311f6 0x1a403880030a92 0x1d40308053002a) (w 0xbe00a806900de 0x10dc009804311a1 0x400a802f08fe 0x10e00a80130c1a)) (q (w 0x10c4ff86cb11a1 0x43f3877304ca 0xba021c02f0026 0x17c02140538b92) (w 0x1a600a80130c1a 0xf9c022855f1ab5 0xb8430e8815032e 0x1b4021406f8dfe)))) (q (q (q (w 0x96c6ad405380a6 0x1bc1f38109044a 0x223c01e406d902a 0x104024855d02ae) (w 0xb8430e806d0232 0x10dc00980010dfe 0x542e18069006a 0x14c03a8043005e)) (q (w 0x162021c0150086 0x402187ff00be 0xf42e488a68093 0x1244ea88a109a2) (w 0x1ffc44587c1006a 0x4c00080431032 0x10e0178015086e 0x1740a480710e35))) (q (q (w 0x4c2a4800314f6 0x1832024c043002a 0x5400981710966 0x12441f8043005e) (w 0x28545b1860880a7 0x1c44c482670946 0x16c445381b30b86 0xf0425940599142)) (q (w 0x16403a883f07d2 0x20643ff805313aa 0x401780430092 0x19fa00ac0150026) (w 0xbe0618d7919ba 0x6cc1bb84a30b29 0x1bfc40988151036 0x10c6c080108087))))) (q (q (q (q (w 0x1b5438585c30fb2 0x1eb42a4829d0c8e 0x1bfc01783fd006a 0x400e80610026) (w 0x1bdc3b44011802a 0x1e3436380c500ae 0x5400e80c30022 0x7401785c90002)) (q (w 0x1c42008c001002a 0x560e18011000e 0x200201ac5bf0021 0x43f387fb0aba) (w 0x5600a80168087 0x1fe425280351001 0x5400087e70ff6 0x59c3cd40498026))) (q (q (w 0x4c00a803500a7 0x17140088049000e 0x171c01740078022 0x440038001003a) (w 0x1c2818c0a800f 0xdbc4bc80908023 0x1a3437a40138722 0x12cc0018007053a)) (q (w 0x204200ac0170026 0x117c53080a70316 0x1c00a8cbd0b1a 0x5600b80130006) (w 0x323426482ab0045 0x5c00380150b56 0x8f42888764802b 0x323408e81030c86)))) (q (q (q (w 0x229c65c86a1081a 0x4c00184b3002a 0x2002009c007002e 0x56003800107de) (w 0x107a008c011002d 0x4605080110246 0x1cc42b4023802e 0x1264003834b042e)) (q (w 0x257c204402f83c6 0x99c3a585770972 0x1034086801f103e 0x16e464684c905be) (w 0x8c001854f005e 0x5c00980070b7e 0x8e0498792803f 0xf5c01ac2250ecd))) (q (q (w 0x20dc2df88a90093 0x24c5d285cc80af 0x191c02b4059810a 0x205444a8c8d0f5e) (w 0x5c009801f000e 0x17620686a08027 0x4e00b801f0026 0x7e00080110fe1)) (q (w 0x2f8c3ae823d0ae9 0x158c464873b0046 0x28a425c405f90ee 0x202c00087f100be) (w 0x1b543238847104e 0xc2a7829d0df2 0x1c2c98873003e 0x21e2030c01309da)))))) (q (q (q (q (q (w 0x12641385bf0092 0x153c14e864700c2 0x164c276801f0006 0x400987f11016) (w 0x89455b4013800e 0x2ec200fc0a107ce 0x1c00f8061881a 0x2f3a00fc013002e)) (q (w 0x1b844878d1b0ada 0x85c1b081e50d32 0x32f42c68a610066 0x4c38981b3003e) (w 0x7e00b80a1000e 0x7c25d8061002d 0x1b2c2df87d8803f 0xce00f81e30026))) (q (q (w 0x65468d89c904b9 0x4241d688db0762 0x1ec420f802d0136 0x1c09584e11022) (w 0x1840d9854d0142 0x1c4c2ad81e30066 0x5c00f8013000e 0x1c6be8806803f)) (q (w 0x1a61b0830c8067 0x1fc6b485110c85 0xc00380130e26 0x1b600b84d9003e) (w 0x32f422f80a71965 0x98c31a406f8006 0x4ec0f78cc10776 0x1b2c2d787150cae)))) (q (q (q (w 0x1b41a5806f07ce 0xc2a780070002 0x1b600981b3003e 0x212401e81570049) (w 0x298440388550f42 0x1162012c0070002 0x6cc38987150f82 0x94041806f8696)) (q (w 0x1c4c0368437081a 0x153c00b80070026 0x201a012c01f0006 0x78c3658007173e) (w 0x1b6001854f0026 0x17542308637047d 0x16bc32b8d2308b2 0x1b2c0f78c810696))) (q (q (w 0xa7436a84f107ce 0x16fc0b040718366 0x104038806c80e7 0x351c170895d0c3a) (w 0x153c012855b03c6 0x1c4c000801f0006 0x1d9200fc0070026 0x96288891509f2)) (q (w 0x4ac01686110759 0x1c00987131666 0x7c050841f1972 0xb600b8061002e) (w 0x245434081371701 0x424288844d174a 0x1d0c02c841f0256 0x205444a8a4f184a))))) (q (q (q (q (w 0x351c342867110a2 0xc2a782e714f2 0x17465c80070e26 0x7c00b8013005a) (w 0xb651486ca803f 0x190c39d804700d1 0x21cc0d988470e26 0x21bc20687aa80bb)) (q (w 0x13b4405802d0a9a 0x7c43980010fe2 0xb8c05140138026 0x253413b401f95c2) (w 0x284003801e805b 0x2faa030c013002e 0x284030835300b6 0x512030c391002e))) (q (q (w 0x16c3b3822303c2 0x13640048121013a 0x50a036c013002e 0x19ec1558123025e) (w 0x1b6009806d002e 0x48402d82430289 0x154c0e1868b0ece 0x1c6468003005e)) (q (w 0x18400b806d0b7e 0x1c646802e80eb 0x2f12017c06d0b7e 0x2134251834b16a2) (w 0x154c5c88a471022 0x16fc0018007005e 0xbe03a806100da 0x41a03ac5530d15)))) (q (q (q (w 0x7a42ed848d011e 0x1fe091800707a6 0xd4c3c8805b01d9 0x2740978aae8103) (w 0x48c4e7807f0102 0x18400b806d005e 0x35a2017c013000e 0x2b41d88225009e)) (q (w 0x2841d58389156e 0x1c017801709b2 0xec43ec828c80c3 0x20e05085bf0756) (w 0xbc00b80610366 0x10c2df899880c3 0x2f2c3fb87ef06ea 0x43f387950fda))) (q (q (w 0xc0178013000e 0x190c01c408b80c2 0x21341dc845d0a22 0xe2046c8551ad2) (w 0x2064404881108ba 0x2f9c2888c1c811f 0x11743e040918772 0x1a404883750072)) (q (w 0xd2c0d9809d058a 0x19444e488668123 0x23c048885f0d32 0x1364492808d0696) (w 0x1c01787130026 0x22e04580610006 0x201c426855300e5 0x1040384073800e))))))))) (q (q (q (q (q (q (q (q (w 0x351c170895d0c3a 0x1c600387130002 0x2dfc1db839b07b1 0x193c255895d1a36) (w 0x99c5c289bd1a62 0x1ec443d84a50136 0x1c42a98a471022 0x6cc039834b0b7e)) (q (w 0xc045855b03c6 0x1c017871300c2 0xcc5cf853e80c3 0x86c0d98007100e) (w 0xbc00b80a1052a 0x1a3a038c0610026 0x45c56d8133026a 0x275404d860b11b6))) (q (q (w 0x40440c87c10ab2 0xa54038834b00de 0x6cc00b80a10436 0xbc38980130002) (w 0xe440308437000e 0x110c2df801480df 0x301c009806100de 0x94c56d401580c2)) (q (w 0x194429288670212 0x1a6422d89ff11b6 0x346c01c810104f2 0x1fb45e589990ffe) (w 0x1c4c00980010fce 0x6cc00a8061000e 0xcc01e406f805e 0x1e8440380011372)))) (q (q (q (w 0x125a019c0071092 0x30f462e803d897e 0x1c623e83d3000e 0xf4c038809d091d) (w 0x201c42281610066 0x10dc00387130026 0x30406c87308067 0x1a641b08045008e)) (q (w 0x202403c8d5b18e6 0xc00387131032 0x1bc019834b0366 0x1c60178061002a) (w 0x1ce1e9850d0b95 0x26c31c8cd90f19 0x6cc08e87c113aa 0x364c02740798696))) (q (q (w 0x276c2c783471066 0x1c389807300f2 0xcc0018013086e 0xbc030801500de) (w 0x474450407180e2 0x53c12981570786 0x7bc13184a10b6a 0x277c43380410e5e)) (q (w 0x1a4c21486510c3a 0x346c01c8d5b0d32 0x1c40498be3009e 0x403780330696) (w 0x10dc00387130026 0x6cc00a800300c2 0xc43fc4033805e 0x1f9c2df8801094a))))) (q (q (q (q (w 0xbc03080130002 0x16fc42b40318066 0x201c0be884f094a 0xbc0098061000e) (w 0x34c201cc0310066 0x5f440984a30fb2 0x1daa020c5bf1036 0x1f646c38d31189e)) (q (w 0x5f42df83bb00a6 0xc01980310072 0x4c0178061002a 0x2e1457e8ada802b) (w 0x884328861d0212 0x13c68d82250d32 0x5f42df81b3002a 0xcc01880390082))) (q (q (w 0x56009802f00c2 0x5f42df809d02cd 0xcc01880390082 0x54009802f00c2) (w 0x27402d82ea802b 0x7e050801e805f 0x2eec170865100ad 0x202018cc8d003e)) (q (w 0x1c018807f0142 0x1fec40a88370026 0x1b40f18001002a 0x92411c844a8063) (w 0x2e941d983d70686 0xa2c47b86510d1a 0xc04170829d1152 0x2eec2df8a4f00b2)))) (q (q (q (w 0x205444a801f0006 0x4c00087fb10a2 0x1c1cb806d03c6 0x1a82018c0150062) (w 0xc40408033813a 0x400a87fb106e 0x29ac1ce83608063 0x1c4c40a8651004a)) (q (w 0x43fd809d000e 0xb8405e84f2804b 0x16b426c80250d32 0xc438980010ff6) (w 0xe600a88a7000e 0x1060008c070ff5 0x30f4245803d12c9 0x1c1e985cb091e))) (q (q (w 0x1a8201ec0010ff6 0xf454f82e1004a 0x2a7445380070e26 0x4c01880390082) (w 0x543fd8033002a 0x8455f40258002 0xb8c15c81a714d6 0xc404183af15c2)) (q (w 0x400a87fb0142 0x8600380250296 0x2e04287808702d1 0xbdc3e785cd05d2) (w 0x14443b28ba5122a 0x225440a88830026 0xb84328800110a2 0xc044b18c250e86)))))) (q (q (q (q (q (w 0x940f187131776 0x1c01080030062 0x8600a86a1002a 0x89448a802d095d) (w 0x4c0be8a0117f6 0x543fd8815106e 0x940f180310002 0x8143ae40158042)) (q (w 0x1cec001840b0efe 0x194437c856300be 0xc04170829d13be 0x43f888770a8e) (w 0x21bc00388471016 0xb8432880488043 0x21bc40580030aa6 0x43f88b010042))) (q (q (w 0x5443980070b26 0x543f88007003e 0x29da00fc0130002 0xeac55b83b1044a) (w 0x17428887aa8043 0x840018067058a 0x1fc4003884710e6 0x21dc00f886f0002)) (q (w 0x24c0334021802a 0x1fc443b80210142 0x8600f80150002 0x72c1118a750e2d) (w 0x2e14323863918f6 0x202c2df887904ce 0x7c0d980010fe2 0x840f1801510e6)))) (q (q (q (w 0x7c00a8da4804b 0x284012401f8042 0x21bc00f85530006 0x7e00080150fe2) (w 0x209c040809d0f55 0x7c00080150fe2 0x202c66380768043 0x8400f8437002a)) (q (w 0x7c60389a100e6 0x4c00a80010fe2 0x18e4674821c804b 0x184c32382250212) (w 0x55c0d988671322 0x940be88711452 0x21cc2c9801f0042 0x4c00a87f11016))) (q (q (w 0xaa2009c0070002 0x56524850f02ee 0x4c40c80f30825 0x19401f8746803f) (w 0x143c10281d28043 0x4c05787d9001a 0x70c69486470b1a 0x1634009802107d6)) (q (w 0x12ec0038c8d003e 0x215c49182cc801b 0x23dc22e8a3f0a42 0x349c45740218602) (w 0x22400c80210e8e 0x7c2c6800d07d6 0x12ec0038c8d0026 0x3600b80110006))))) (q (q (q (q (w 0x1e8c5ee858d0b99 0x21404e879b0d16 0xc00687810046 0x5c00980070022) (w 0x20442dd8730801b 0x660038819100e 0x117445d89df0029 0x1a8200ac30111ee)) (q (w 0x3400b801301fa 0x6fc4e4850e801b 0x1cdc5cf80aa803f 0x171c0064021800e) (w 0x25e4217400d8026 0x41c8801d0142 0x3f427b4025800e 0x363c3c0402d8386))) (q (q (w 0x11741f5843e8063 0xc400388191026 0x944928017005a 0x52019c013001a) (w 0x5643f88a10166 0x1d1c3c681bf15fd 0x1d542af87268073 0x11741978385077e)) (q (w 0x277c37c80150072 0x56180829d0042 0x2cc1c285dd15d1 0x2d3c4dc8cf51846) (w 0x1b4c00380150b1e 0xc0038c8d0066 0x249400b802d0062 0x56009800d004a)))) (q (q (q (w 0x5439f89fb003d 0xb40038c8d0062 0x4c0128925002e 0xfac2294015801a) (w 0x56009800d002a 0xb454f80350205 0x249400a87fb106e 0x32340098001004a)) (q (w 0x4c2e3800d000e 0x5604e87a6801b 0x22200fc3eb0085 0x2c9407c40218b86) (w 0x132016c0dd004b 0x1cc43708d5b008e 0x206440380190056 0x5c0038c8d102a))) (q (q (w 0x582015c00d14d6 0xb401580070b86 0xc6009800d002e 0x1d22019c0a1085d) (w 0x31dc22e83850b86 0x191c32689bd13be 0x3fc4334035800e 0x32345248013006a)) (q (w 0x840068a6b000e 0xc0158c8d0062 0x4c00b802d0066 0xfac4544021800e) (w 0xac52480210063 0x3234009802d14d6 0x171c00b800d000e 0xcc49240218026))))))) (q (q (q (q (q (q (w 0x8400b80070026 0x2f0403a80028057 0x8400b80dd164a 0x2a5400140338026) (w 0x4d435940358aa6 0x25cc176801b08da 0x19344de89df1a9e 0x272443389610c8e)) (q (w 0x29ac2ad8c8d0002 0x2134019873f008e 0x5c010802b006a 0x225400680070026) (w 0x4c010802b006a 0xfac421401b802e 0x201441b825f0aba 0x1c006801b0012))) (q (q (w 0x274368400d8026 0x6e00680170102 0x206c40981bf0a11 0x8600388070e62) (w 0xae00985c70035 0x7e015801f0025 0x7c0068d9307cd 0x9b400640338056)) (q (w 0xcc1d38c8b006b 0xc2019c01f0026 0x1c4c0098a6b1492 0x1a82018c815000e) (w 0xc406e8039964a 0x7c01580330026 0xc7a00fc0130b8e 0x277c0168ae3183a)))) (q (q (q (w 0x191c32688db137a 0x5c2d888af170a 0x206400384e30366 0x26a2015c5c30a8a) (w 0x5a018c017180e 0x7c00d802b006a 0x5a00dc013001a 0x32015c013005a)) (q (w 0x170c4c44033980e 0x15241a788a10822 0xcc00188450e72 0x5c018801b0056) (w 0x7c0068013000e 0x1fec6038a9c8037 0x7c00680010036 0x3415580130b8e))) (q (q (w 0xbc41338842801b 0x4c2e3800c8037 0x165928004801b 0x14009cd790019) (w 0x34000801d0186 0x400e802d000b 0x30c00a80f8803f 0x560068001003a)) (q (w 0x1140ad805100c5 0x7406180070dee 0x1112015c001001a 0x1d84393875908ba) (w 0xac03d88e9047a 0x258c323801918f2 0xc0414e89df07be 0x32343d683a70b86))))) (q (q (q (q (w 0x340c08925000e 0x1400a801f14d6 0x215c22287488057 0x64474889b1822) (w 0xc0414e89df0c8e 0x1ac1a44019800e 0x35341cc8baf18a6 0x13dc61c82250032)) (q (w 0x1eb400386f7008a 0x740618181124a 0xac1f582e50002 0x29ac0068007191a) (w 0x160028015003e 0x3400e80c30049 0x4e00980158002 0x6617280930101))) (q (q (w 0x841338ce71145 0x228200fc9dd0cfa 0x21144d48989121a 0x170c00f85490e72) (w 0x9c11182d10396 0x18c112840d024e 0x24c37b8bfb008a 0x1c4c3d681810186)) (q (w 0x4c00c8a6b000e 0x34000801d000a 0x3400a82e5002a 0x740618038800b) (w 0x3403e8001001a 0x9245ef4005800a 0x35e40618b250cfe 0x142e38001003a)))) (q (q (q (w 0x33844134005801a 0x267436c40138012 0xbe433e88ff13be 0x7c442188330602) (w 0x99402283eb0ad6 0x1de401186f70366 0x1ab441b80c30cca 0x1eb441f85490012)) (q (w 0x1440280070026 0x4e0068001003a 0x2400580c90ef1 0x31ec2a7801a802b) (w 0x18541ef89670602 0x11408481cb032a 0x1bdc0d98221043e 0xa8412480930046))) (q (q (w 0x5400981e30cca 0x2440288370d5a 0x30c3d6801d000a 0x160038001001a) (w 0x8d2006c26706f1 0x4e52483d70352 0x1200ac5c50009 0x48407440198b82)) (q (w 0x1402a81c70346 0x7ec43c401b802e 0xfdc40588770efe 0x139c003829d0d1a) (w 0x326404b83a2803f 0x7c66b89c7192e 0x12ec00380110006 0x6c200850d002e)))))) (q (q (q (q (q (w 0x860e5821e803f 0x32ac14e868d07ed 0xc2c584bb000e 0x21e2008c0170022) (w 0x202c43b8023801a 0x32ac14e870b0022 0x6425d858b000e 0x5d2008c01b003e)) (q (w 0x1c844be801b846e 0x285c24a830f0ee6 0x254c5e187f918d6 0x1c2c360800d1002) (w 0x14b469483010c8e 0x1f9c3ca87f10ffe 0x12ec20080050002 0xea006c0070caa))) (q (q (w 0xbdc009401f8a22 0x1f0442a8769115e 0x42009c8191116 0x8143b14027839e) (w 0x12746c088130f0e 0x162c14e86470fb2 0x4c00386550976 0x351c4ae801f0032)) (q (w 0x12ec2c5829d0c8e 0x2bfa009c0070caa 0x16443bf85bd0036 0xc1401187a91016) (w 0x21c450b8157092a 0x202c423887713ae 0x1b0414e870b0c8e 0x1c32a858b0602)))) (q (q (q (w 0x8dc007401b8976 0x6ec3558195086a 0x11c0d8834d0e56 0x1c40688070e62) (w 0xa743238d470bd6 0x1e1a007c2e10c3a 0x1dea011c7410ea2 0x82015c7370ea2)) (q (w 0x9943908259044a 0x55c01586ab0e52 0x187414e86470046 0x19542c582e10bc2) (w 0x2940074021800e 0x77404e802101a2 0x1c32a84bb0b16 0x3e006801b0026))) (q (q (w 0x3c0038c1d0095 0xb8430e801b0026 0x195425d80270b16 0x36008800d000e) (w 0x36006876d002d 0x1a2007cd930bd9 0x4602381b1069a 0x3600285c90019)) (q (w 0x7406180251af1 0x3600680010027 0x3400dc5c90009 0x1a2c1dd85cc801b) (w 0x3200ec7a30e9a 0xbc0ee400d802a 0x5632a89c7192e 0x2adc17180ad02d9))))) (q (q (q (q (w 0x8600380170142 0x89451581e701d1 0x5428785ed034e 0x1f64003800d002e) (w 0x7c10740238032 0x1a34001800707ee 0x144407c4025853a 0x1cec102875d004f)) (q (w 0x9443b880b0efe 0x1f64011850f0362 0x5414e86470032 0x84003800d002e) (w 0x7c1f68d7a8047 0x27401780110732 0x314c1a486ef03ba 0x8c00c87d9175e))) (q (q (w 0x5c00a80210006 0x338a008c007001a 0x89411182770396 0x28455b8ae114ea) (w 0x16a456189250c32 0x172400b80070022 0x363c0404011800a 0x25741fb8846802b)) (q (w 0x93432784d701b2 0x89424182770bda 0x2bac07c8bfb0052 0x543ec800707a6) (w 0x342e08c070006 0x6600b80050022 0x1c00c8c85001d 0x442e080150fb2)))) (q (q (q (w 0x2772007c017000a 0x170400a800f0c1a 0x5c0028011001a 0x3e6038188801b) (w 0x9c5f38cdb0805 0x3c4ea870f0e72 0x26a42a48267002a 0xc4d088451312)) (q (w 0x442e08007180e 0x342d48017000a 0x400980050b92 0x142e280050b92) (w 0xd342db8c28801b 0x25e4287800b034e 0x210c133803707b6 0x78c18085c112c6))) (q (q (w 0x7740e484d3107e 0xa8400283d1105e 0x1fac3a2829f0012 0x1c40f88050002) (w 0x72005c00d104e 0xc00380850126 0x77441f81e31762 0x3400087eb0012)) (q (w 0x4ac17883f4801f 0xa840ee883f001e 0x209c15682af0012 0x400687eb0016) (w 0x1a346708402801f 0x7c42a483b9053a 0x3c23885c1107e 0x2c26b8bb10006)))))))) (w 0x43f58009000a 0x344138007103e 0x36 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1963 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1981 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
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
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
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
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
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
  intro h32 h79 h95 h96 h101 h105 h109 h128
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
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
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have u110 := (R (R (R u109 (R (R Z2323 u101 101) u105 105) 109) u111 111) u125 125)
  have u77 := (R (R (R u109 (R (R Z2328 u101 101) u105 105) 109) u111 111) u125 125)
  have u46 := (R u110 Z2329 110)
  have u13 := (R u77 Z618 77)
  have u78 := (R u109 (R u79 (R u77 Z648 77) 79) 109)
  have u73 := (R u109 (R u79 (R u77 Z657 77) 79) 109)
  have u69 := (R u109 (R u79 (R u77 Z659 77) 79) 109)
  have u93 := (R u109 (R u79 (R u77 Z660 77) 79) 109)
  have good : Claims4 f s2400356 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4049,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1341,(R (R Z2456 u46 46) u64 64),Z3495⟩,⟨⟨(R u1 Z426 1),Z4144,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u63 Z1571 63),Z2701,Z3719⟩,⟨(R u82 Z910 82),(R u98 Z1839 98),(R u128 Z2903 128),Z3862⟩,⟨(R u82 Z1121 82),(R u34 Z2119 34),Z3117,(R Z3953 u78 78)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4081,(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R Z1392 u95 95) u123 123),Z2537,Z3555⟩,⟨⟨(R u79 Z557 79),Z4160,(R u79 Z557 79),(R u79 Z557 79)⟩,(R u98 (R u65 Z1695 65) 98),Z2753,Z3771⟩,⟨Z960,Z1958,(R (R (R Z2959 u105 105) u123 123) u125 125),Z3884⟩,⟨(R (R Z1179 u95 95) u119 119),Z2191,(R (R Z3203 u46 46) u64 64),Z3993⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4101,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1423,Z2603,Z3595⟩,⟨(R (R (R u79 Z775 79) u95 95) u111 111),Z1751,Z2795,Z3806⟩,⟨(R u82 Z999 82),Z2011,Z2998,Z3913⟩,⟨Z1212,Z2235,(R u128 (R u127 Z3292 127) 128),Z4013⟩⟩,⟨⟨⟨(R u79 Z346 79),Z4119,(R u79 Z346 79),(R u79 Z346 79)⟩,(R u32 Z1501 32),Z2654,Z3644⟩,⟨(R u18 (R u1 Z833 1) 18),Z1794,Z2863,Z3832⟩,⟨(R (R Z1070 u69 69) u93 93),Z2041,Z3079,Z3934⟩,⟨Z1265,Z2259,Z3339,Z4031⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4054 u93 93),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1350,(R (R Z2461 u46 46) u64 64),Z3505⟩,⟨⟨Z522,Z4148,Z522,Z522⟩,(R u32 Z1623 32),Z2712,Z3726⟩,⟨Z917,(R Z1877 u45 45),Z2912,Z3868⟩,⟨Z1133,(R u34 Z2132 34),(R u63 Z3128 63),(R Z3957 u78 78)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4088,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1398,(R u34 (R u18 Z2557 18) 34),Z3572⟩,⟨⟨Z578,Z4164,Z578,Z578⟩,(R u34 (R Z1729 u2 2) 34),Z2762,Z3786⟩,⟨Z964,Z1971,Z2965,(R Z3896 u78 78)⟩,⟨(R u32 Z1184 32),(R (R (R Z2217 u105 105) u111 111) u123 123),(R u63 Z3237 63),Z3999⟩⟩,⟨⟨⟨Z316,Z4106,Z316,Z316⟩,Z1430,Z2616,Z3615⟩,⟨(R u32 Z791 32),Z1766,(R u63 Z2814 63),Z3813⟩,⟨(R u82 Z1011 82),Z2017,(R u63 Z3024 63),Z3917⟩,⟨(R Z1234 u96 96),Z2241,(R u128 (R u127 Z3298 127) 128),Z4017⟩⟩,⟨⟨⟨Z373,Z4123,Z373,Z373⟩,Z1507,Z2665,Z3680⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1800 34),Z2872,Z3840⟩,⟨(R u18 Z1077 18),Z2045,Z3086,Z3938⟩,⟨(R u18 Z1290 18),(R u110 (R u109 Z2357 109) 110),Z3384,Z4036⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z4059 u93 93),(R u1 Z99 1),(R u1 Z99 1)⟩,Z1366,(R u128 Z2480 128),Z3524⟩,⟨⟨(R u79 Z543 79),Z4152,(R u79 Z543 79),(R u79 Z543 79)⟩,(R (R u32 Z1631 32) u64 64),Z2722,Z3760⟩,⟨Z935,(R u34 Z1917 34),Z2919,Z3876⟩,⟨Z1151,Z2170,Z3177,Z3981⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4093,(R Z165 u2 2),(R Z165 u2 2)⟩,Z1403,(R u98 (R u82 Z2583 82) 98),Z3578⟩,⟨Z615,(R u98 Z1735 98),Z2776,Z3792⟩,⟨(R u18 Z971 18),Z1982,Z2977,(R Z3902 u93 93)⟩,⟨(R u32 Z1190 32),Z2223,(R u63 Z3241 63),Z4005⟩⟩,⟨⟨⟨Z332,Z4110,Z332,Z332⟩,Z1454,Z2636,Z3619⟩,⟨Z795,Z1778,(R u63 Z2821 63),Z3821⟩,⟨Z1025,Z2025,(R u63 Z3031 63),Z3923⟩,⟨Z1242,Z2250,Z3319,Z4022⟩⟩,⟨⟨⟨Z400,Z4136,Z400,Z400⟩,(R u32 Z1514 32),Z2678,Z3686⟩,⟨(R u18 Z894 18),(R u34 Z1811 34),(R Z2881 u64 64),Z3849⟩,⟨(R u18 Z1087 18),Z2063,(R Z3093 u64 64),(R Z3943 u78 78)⟩,⟨(R u18 Z1302 18),(R u110 Z2367 110),Z3456,Z4041⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R Z4063 u93 93),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1375,Z2511,Z3540⟩,⟨⟨Z547,Z4156,Z547,Z547⟩,(R u34 (R u1 Z1666 1) 34),(R (R Z2748 u119 119) u125 125),Z3764⟩,⟨Z948,(R u98 Z1944 98),Z2934,Z3880⟩,⟨Z1156,Z2177,(R (R Z3198 u46 46) u64 64),(R Z3985 u93 93)⟩⟩,⟨⟨⟨Z184,Z4097,Z184,Z184⟩,(R u32 Z1411 32),Z2595,Z3589⟩,⟨(R u79 (R u77 Z751 77) 79),(R u98 Z1740 98),Z2782,Z3799⟩,⟨(R u18 Z983 18),(R (R Z2006 u101 101) u111 111),Z2991,Z3907⟩,⟨(R u32 Z1197 32),Z2229,(R u63 Z3245 63),Z4009⟩⟩,⟨⟨⟨Z336,Z4115,Z336,Z336⟩,Z1469,(R (R Z2646 u119 119) u123 123),Z3635⟩,⟨(R u79 Z808 79),Z1789,Z2829,Z3828⟩,⟨Z1039,Z2029,Z3042,Z3928⟩,⟨Z1251,Z2255,Z3328,Z4027⟩⟩,⟨⟨⟨(R u1 Z408 1),Z4140,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u63 (R u32 Z1560 32) 63),Z2696,Z3704⟩,⟨(R u82 Z903 82),(R u98 Z1827 98),(R u128 Z2896 128),Z3858⟩,⟨(R u82 Z1103 82),Z2080,(R u128 Z3109 128),(R Z3948 u78 78)⟩,⟨(R u82 Z1316 82),(R u63 Z2390 63),Z3488,Z4045⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4051 u93 93),(R u1 Z12 1),(R u1 Z12 1)⟩,Z1343,(R (R Z2458 u46 46) u64 64),Z3496⟩,⟨⟨(R (R (R Z510 u66 66) u73 73) u78 78),Z4145,(R (R (R Z510 u66 66) u73 73) u78 78),(R (R (R Z510 u66 66) u73 73) u78 78)⟩,(R u32 Z1617 32),Z2704,Z3721⟩,⟨(R u82 Z912 82),(R u98 Z1841 98),Z2904,Z3863⟩,⟨Z1129,(R u34 Z2125 34),(R Z3121 u123 123),(R Z3954 u78 78)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4082,(R u65 Z125 65),(R u65 Z125 65)⟩,(R (R Z1393 u95 95) u123 123),Z2538,Z3559⟩,⟨⟨Z558,Z4161,Z558,Z558⟩,(R u34 Z1719 34),Z2755,Z3773⟩,⟨Z961,Z1959,(R (R Z2960 u123 123) u125 125),Z3885⟩,⟨(R (R Z1180 u95 95) u119 119),Z2193,(R u128 (R u110 Z3215 110) 128),Z3994⟩⟩,⟨⟨⟨(R (R (R Z298 u66 66) u69 69) u78 78),Z4102,(R (R (R Z298 u66 66) u69 69) u78 78),(R (R (R Z298 u66 66) u69 69) u78 78)⟩,Z1424,Z2607,Z3596⟩,⟨Z777,Z1752,Z2805,Z3808⟩,⟨(R u82 Z1000 82),Z2013,Z3017,Z3914⟩,⟨Z1214,Z2236,(R u128 (R u127 Z3293 127) 128),Z4014⟩⟩,⟨⟨⟨(R Z349 u69 69),Z4120,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u32 Z1502 32),Z2655,Z3661⟩,⟨(R u18 (R u1 Z836 1) 18),Z1795,Z2865,Z3833⟩,⟨(R (R Z1074 u69 69) u93 93),Z2042,Z3080,Z3935⟩,⟨(R (R Z1282 u73 73) u93 93),Z2270,Z3341,Z4032⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73),(R Z4056 u93 93),(R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73),(R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73)⟩,Z1356,(R u128 (R u110 Z2473 110) 128),Z3506⟩,⟨⟨Z528,Z4149,Z528,Z528⟩,(R (R u32 Z1628 32) u64 64),Z2713,Z3756⟩,⟨Z922,Z1905,Z2914,Z3873⟩,⟨Z1136,(R u110 (R u98 Z2154 98) 110),(R u63 Z3135 63),(R Z3958 u78 78)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4090,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u32 Z1399 32),(R u34 (R u18 Z2560 18) 34),Z3574⟩,⟨⟨Z588,Z4165,Z588,Z588⟩,(R u98 Z1730 98),Z2767,Z3787⟩,⟨Z966,Z1973,Z2966,Z3899⟩,⟨Z1186,(R (R (R Z2219 u105 105) u111 111) u123 123),(R u63 Z3238 63),Z4000⟩⟩,⟨⟨⟨Z319,Z4107,Z319,Z319⟩,(R Z1442 u96 96),Z2619,Z3616⟩,⟨Z792,Z1768,(R u63 Z2815 63),Z3816⟩,⟨(R u82 Z1012 82),Z2019,(R u63 Z3025 63),(R Z3918 u78 78)⟩,⟨Z1235,Z2242,(R u128 (R Z3316 u96 96) 128),(R Z4018 u93 93)⟩⟩,⟨⟨⟨Z377,Z4133,Z377,Z377⟩,Z1509,Z2670,Z3682⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1801 34),Z2875,Z3841⟩,⟨(R u18 Z1081 18),Z2046,Z3087,Z3939⟩,⟨(R u18 Z1293 18),(R u110 (R u109 Z2358 109) 110),Z3397,Z4037⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z4060 u93 93),(R u1 Z100 1),(R u1 Z100 1)⟩,Z1367,(R u128 Z2481 128),Z3536⟩,⟨⟨(R u79 Z544 79),Z4153,(R u79 Z544 79),(R u79 Z544 79)⟩,(R (R u32 Z1632 32) u64 64),Z2724,Z3761⟩,⟨Z938,(R u34 Z1918 34),Z2927,Z3877⟩,⟨Z1153,Z2171,Z3184,Z3982⟩⟩,⟨⟨⟨Z172,Z4094,Z172,Z172⟩,Z1404,(R u98 (R u82 Z2586 82) 98),Z3579⟩,⟨Z616,(R u98 Z1736 98),Z2778,Z3793⟩,⟨(R u18 Z972 18),Z1983,Z2978,Z3904⟩,⟨(R u32 Z1191 32),Z2224,(R u63 Z3242 63),Z4006⟩⟩,⟨⟨⟨Z333,Z4111,Z333,Z333⟩,Z1456,(R (R Z2641 u119 119) u123 123),Z3620⟩,⟨(R u32 Z796 32),Z1779,(R u63 Z2823 63),Z3823⟩,⟨Z1027,Z2026,(R u63 Z3035 63),(R Z3924 u93 93)⟩,⟨Z1245,Z2252,Z3324,Z4023⟩⟩,⟨⟨⟨Z401,Z4137,Z401,Z401⟩,(R u32 Z1515 32),Z2679,Z3688⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1813 34),(R Z2883 u64 64),Z3852⟩,⟨(R u18 Z1088 18),Z2067,(R Z3094 u64 64),(R Z3944 u78 78)⟩,⟨(R u18 Z1303 18),(R u110 Z2369 110),Z3458,Z4042⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),(R Z4064 u93 93),(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1388 u95 95),Z2512,Z3542⟩,⟨⟨Z548,Z4157,Z548,Z548⟩,(R u34 (R u1 Z1668 1) 34),(R (R (R Z2750 u101 101) u119 119) u125 125),Z3765⟩,⟨Z950,(R u110 (R u98 Z1948 98) 110),Z2935,Z3881⟩,⟨Z1161,Z2178,(R Z3199 u64 64),(R Z3986 u93 93)⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4098,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u32 Z1412 32),Z2596,Z3591⟩,⟨(R u79 (R u77 Z752 77) 79),(R u98 Z1742 98),Z2783,Z3800⟩,⟨(R u18 Z985 18),(R (R (R Z2008 u101 101) u111 111) u119 119),Z2992,Z3909⟩,⟨(R u32 Z1199 32),Z2230,(R u63 Z3246 63),Z4010⟩⟩,⟨⟨⟨(R u79 Z343 79),Z4116,(R u79 Z343 79),(R u79 Z343 79)⟩,(R Z1470 u13 13),Z2647,Z3637⟩,⟨(R u79 Z810 79),Z1790,Z2859,Z3829⟩,⟨Z1046,Z2031,Z3071,Z3929⟩,⟨Z1256,Z2256,Z3333,Z4028⟩⟩,⟨⟨⟨(R u1 Z415 1),Z4141,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u63 (R u32 Z1562 32) 63),Z2697,Z3706⟩,⟨(R u82 Z906 82),(R u98 Z1828 98),(R u128 Z2899 128),Z3859⟩,⟨(R u82 Z1108 82),(R Z2086 u45 45),(R u128 Z3110 128),(R Z3949 u78 78)⟩,⟨(R u82 Z1322 82),(R u63 Z2399 63),Z3489,Z4046⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4052 u93 93),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1345,(R (R Z2459 u46 46) u64 64),Z3498⟩,⟨⟨Z512,Z4146,Z512,Z512⟩,(R u32 Z1618 32),Z2707,Z3722⟩,⟨(R u82 Z914 82),Z1855,(R u128 Z2905 128),Z3864⟩,⟨Z1130,(R u34 Z2126 34),(R u63 Z3125 63),(R Z3955 u78 78)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4085,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1394,Z2539,Z3560⟩,⟨⟨Z565,Z4162,Z565,Z565⟩,(R u34 Z1720 34),Z2756,Z3774⟩,⟨Z962,Z1963,(R (R (R Z2961 u105 105) u123 123) u125 125),Z3886⟩,⟨(R (R Z1181 u95 95) u119 119),Z2195,(R u128 (R u110 Z3217 110) 128),Z3995⟩⟩,⟨⟨⟨Z300,Z4103,Z300,Z300⟩,Z1428,Z2614,Z3613⟩,⟨(R u32 Z789 32),Z1763,(R u63 Z2808 63),Z3809⟩,⟨(R u82 Z1007 82),Z2014,(R u63 Z3019 63),Z3915⟩,⟨Z1215,Z2239,(R u128 (R u127 Z3295 127) 128),Z4015⟩⟩,⟨⟨⟨Z353,Z4121,Z353,Z353⟩,(R u32 Z1503 32),Z2656,Z3665⟩,⟨(R u18 (R u1 Z838 1) 18),Z1796,Z2866,Z3835⟩,⟨(R (R Z1075 u69 69) u93 93),Z2043,Z3081,Z3936⟩,⟨(R (R Z1286 u73 73) u93 93),Z2275,Z3357,Z4033⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4057 u93 93),Z88,Z88⟩,Z1363,(R u128 (R u110 Z2475 110) 128),Z3517⟩,⟨⟨Z532,Z4150,Z532,Z532⟩,(R (R u32 Z1629 32) u64 64),Z2719,Z3758⟩,⟨Z924,(R u34 Z1906 34),Z2917,Z3874⟩,⟨Z1141,(R u98 Z2157 98),(R u63 Z3137 63),(R Z3959 u78 78)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4091,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u32 Z1400 32),(R u34 (R u18 Z2561 18) 34),Z3575⟩,⟨⟨Z610,Z4166,Z610,Z610⟩,(R u98 Z1731 98),Z2768,Z3789⟩,⟨Z967,Z1979,Z2968,Z3900⟩,⟨(R u32 Z1187 32),(R (R Z2221 u111 111) u123 123),(R u63 Z3239 63),Z4002⟩⟩,⟨⟨⟨(R Z322 u15 15),Z4108,(R Z322 u15 15),(R Z322 u15 15)⟩,(R Z1446 u96 96),Z2620,Z3617⟩,⟨(R u32 Z793 32),Z1769,(R u63 Z2817 63),Z3817⟩,⟨Z1021,Z2020,(R u63 Z3029 63),Z3921⟩,⟨Z1236,Z2243,Z3317,Z4020⟩⟩,⟨⟨⟨Z378,Z4134,Z378,Z378⟩,Z1510,Z2671,Z3683⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1802 34),Z2878,Z3847⟩,⟨(R u18 Z1082 18),Z2047,Z3091,(R Z3941 u78 78)⟩,⟨(R u18 Z1297 18),(R u110 (R u109 Z2361 109) 110),Z3430,Z4038⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z4061 u93 93),(R u1 Z101 1),(R u1 Z101 1)⟩,Z1369,Z2488,Z3538⟩,⟨⟨(R u79 Z545 79),Z4154,(R u79 Z545 79),(R u79 Z545 79)⟩,Z1659,Z2726,Z3762⟩,⟨Z940,(R u110 (R u98 Z1942 98) 110),Z2932,Z3878⟩,⟨Z1154,Z2174,Z3186,Z3983⟩⟩,⟨⟨⟨Z175,Z4095,Z175,Z175⟩,(R u32 Z1406 32),(R u98 (R u82 Z2587 82) 98),Z3582⟩,⟨(R (R Z694 u13 13) u46 46),(R u98 Z1737 98),Z2779,Z3794⟩,⟨(R u18 Z974 18),Z1984,Z2989,Z3905⟩,⟨Z1192,Z2226,(R u63 Z3243 63),Z4007⟩⟩,⟨⟨⟨(R u79 Z334 79),Z4112,(R u79 Z334 79),(R u79 Z334 79)⟩,Z1465,(R (R Z2642 u119 119) u123 123),Z3632⟩,⟨(R u32 Z797 32),Z1780,(R u63 Z2824 63),Z3826⟩,⟨Z1037,Z2027,(R u63 Z3036 63),Z3926⟩,⟨Z1247,Z2253,Z3325,Z4025⟩⟩,⟨⟨⟨Z402,Z4138,Z402,Z402⟩,(R u32 Z1516 32),Z2680,Z3697⟩,⟨(R u82 Z901 82),(R u34 Z1814 34),(R Z2884 u64 64),Z3854⟩,⟨(R u18 Z1089 18),Z2068,(R Z3096 u64 64),(R (R Z3945 u78 78) u93 93)⟩,⟨(R u18 Z1306 18),(R u110 (R Z2381 u78 78) 110),Z3469,Z4043⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4079,(R u65 Z116 65),(R u65 Z116 65)⟩,(R (R Z1389 u95 95) u123 123),Z2513,Z3543⟩,⟨⟨(R u79 Z555 79),Z4158,(R u79 Z555 79),(R u79 Z555 79)⟩,(R u34 (R u1 Z1669 1) 34),(R (R Z2751 u101 101) u125 125),Z3767⟩,⟨Z951,(R u110 (R u98 Z1949 98) 110),Z2938,Z3882⟩,⟨Z1167,Z2179,(R (R Z3200 u46 46) u64 64),Z3991⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4099,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u32 Z1413 32),Z2598,Z3593⟩,⟨(R u79 Z755 79),(R u98 (R Z1745 u66 66) 98),Z2787,Z3801⟩,⟨(R u82 Z997 82),(R (R Z2009 u111 111) u119 119),Z2994,Z3911⟩,⟨(R u32 Z1200 32),Z2231,(R (R u63 Z3247 63) u64 64),Z4011⟩⟩,⟨⟨⟨(R u79 Z344 79),Z4117,(R u79 Z344 79),(R u79 Z344 79)⟩,(R Z1471 u13 13),Z2652,Z3639⟩,⟨(R u79 Z812 79),Z1791,Z2860,Z3830⟩,⟨Z1048,Z2039,Z3074,Z3931⟩,⟨Z1259,Z2257,Z3335,Z4029⟩⟩,⟨⟨⟨(R u1 Z420 1),Z4142,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u63 Z1566 63),Z2699,Z3716⟩,⟨(R u82 Z907 82),(R u98 Z1836 98),(R u128 Z2900 128),Z3860⟩,⟨(R u82 Z1109 82),(R Z2089 u45 45),(R u128 Z3114 128),(R Z3950 u78 78)⟩,⟨(R u82 Z1323 82),Z2435,Z3491,Z4047⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),(R Z4053 u93 93),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1349,(R Z2460 u64 64),Z3500⟩,⟨⟨Z516,Z4147,Z516,Z516⟩,(R u32 Z1620 32),Z2710,Z3724⟩,⟨(R u82 (R Z916 u66 66) 82),(R Z1874 u45 45),(R Z2908 u119 119),Z3866⟩,⟨Z1132,(R u34 Z2131 34),(R u63 Z3126 63),(R Z3956 u78 78)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4086,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u32 Z1395 32),(R u34 (R u18 Z2551 18) 34),Z3570⟩,⟨⟨Z571,Z4163,Z571,Z571⟩,(R u34 Z1723 34),Z2757,Z3784⟩,⟨Z963,Z1964,(R (R (R Z2964 u105 105) u123 123) u125 125),Z3895⟩,⟨Z1182,Z2196,(R u110 Z3220 110),Z3996⟩⟩,⟨⟨⟨Z310,Z4105,Z310,Z310⟩,Z1429,Z2615,Z3614⟩,⟨Z790,Z1764,(R u63 Z2811 63),Z3810⟩,⟨(R u82 Z1009 82),Z2016,(R u63 Z3023 63),Z3916⟩,⟨Z1218,Z2240,(R u128 (R u127 Z3296 127) 128),Z4016⟩⟩,⟨⟨⟨Z362,Z4122,Z362,Z362⟩,(R u32 Z1504 32),Z2664,Z3670⟩,⟨(R u18 (R u1 Z840 1) 18),Z1799,Z2869,Z3837⟩,⟨Z1076,Z2044,Z3085,Z3937⟩,⟨Z1288,(R u110 (R u109 Z2356 109) 110),Z3382,(R Z4034 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R Z4058 u93 93),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1364,(R u128 (R u110 Z2477 110) 128),Z3521⟩,⟨⟨(R Z534 u15 15),Z4151,(R Z534 u15 15),(R Z534 u15 15)⟩,(R (R u32 Z1630 32) u64 64),Z2721,Z3759⟩,⟨Z934,(R u34 Z1911 34),Z2918,Z3875⟩,⟨Z1142,(R u110 (R u98 Z2160 98) 110),(R u63 Z3139 63),(R Z3960 u78 78)⟩⟩,⟨⟨⟨Z139,Z4092,Z139,Z139⟩,(R u32 Z1401 32),(R u98 (R u82 Z2577 82) 98),Z3577⟩,⟨⟨Z613,Z4167,Z613,Z613⟩,(R u98 Z1732 98),Z2773,Z3791⟩,⟨Z970,Z1981,Z2969,Z3901⟩,⟨Z1189,(R (R (R Z2222 u105 105) u111 111) u123 123),(R u63 Z3240 63),Z4004⟩⟩,⟨⟨⟨(R u79 Z331 79),Z4109,(R u79 Z331 79),(R u79 Z331 79)⟩,Z1452,Z2623,Z3618⟩,⟨(R u32 Z794 32),Z1777,(R u63 Z2820 63),Z3820⟩,⟨Z1023,Z2021,(R u63 Z3030 63),Z3922⟩,⟨Z1239,Z2247,Z3318,Z4021⟩⟩,⟨⟨⟨Z399,Z4135,Z399,Z399⟩,(R u32 Z1513 32),Z2673,Z3684⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1810 34),(R Z2880 u64 64),Z3848⟩,⟨(R u18 Z1083 18),Z2057,(R Z3092 u64 64),(R Z3942 u78 78)⟩,⟨(R u18 Z1299 18),(R u110 (R u109 Z2363 109) 110),Z3439,Z4039⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R Z4062 u93 93),(R u1 Z102 1),(R u1 Z102 1)⟩,Z1370,Z2499,Z3539⟩,⟨⟨Z546,Z4155,Z546,Z546⟩,(R u34 (R u1 Z1663 1) 34),(R (R (R Z2747 u101 101) u119 119) u125 125),Z3763⟩,⟨Z941,(R u98 Z1943 98),Z2933,Z3879⟩,⟨Z1155,Z2175,Z3195,Z3984⟩⟩,⟨⟨⟨Z176,Z4096,Z176,Z176⟩,(R u32 Z1407 32),Z2594,Z3587⟩,⟨(R (R Z695 u13 13) u46 46),(R u98 Z1739 98),Z2781,Z3795⟩,⟨(R u18 Z981 18),(R (R (R Z2005 u101 101) u111 111) u119 119),Z2990,Z3906⟩,⟨(R u32 Z1196 32),Z2228,(R u63 Z3244 63),Z4008⟩⟩,⟨⟨⟨(R u79 Z335 79),Z4113,(R u79 Z335 79),(R u79 Z335 79)⟩,(R Z1468 u13 13),(R (R Z2645 u119 119) u123 123),Z3633⟩,⟨(R Z799 u15 15),Z1781,(R u63 Z2826 63),Z3827⟩,⟨Z1038,Z2028,(R u63 Z3037 63),Z3927⟩,⟨Z1248,Z2254,Z3327,Z4026⟩⟩,⟨⟨⟨Z404,Z4139,Z404,Z404⟩,(R u63 (R u32 Z1557 32) 63),Z2682,Z3703⟩,⟨(R u82 Z902 82),(R u98 Z1826 98),(R Z2885 u64 64),Z3857⟩,⟨(R u18 Z1094 18),Z2074,(R u128 Z3108 128),(R Z3947 u78 78)⟩,⟨Z1311,(R u63 Z2388 63),Z3471,Z4044⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4080,(R u65 Z117 65),(R u65 Z117 65)⟩,(R (R Z1390 u95 95) u123 123),Z2525,Z3553⟩,⟨⟨(R u79 Z556 79),Z4159,(R u79 Z556 79),(R u79 Z556 79)⟩,(R u98 (R u65 Z1689 65) 98),(R (R (R Z2752 u101 101) u119 119) u125 125),Z3769⟩,⟨Z952,(R u98 Z1950 98),Z2947,Z3883⟩,⟨(R (R Z1177 u95 95) u119 119),Z2185,(R (R Z3201 u46 46) u64 64),Z3992⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4100,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1418,Z2601,Z3594⟩,⟨(R u79 (R u77 Z761 77) 79),Z1746,Z2788,Z3803⟩,⟨(R u82 Z998 82),(R (R (R Z2010 u101 101) u111 111) u119 119),Z2995,Z3912⟩,⟨(R u32 Z1202 32),Z2233,(R u128 (R u127 Z3291 127) 128),Z4012⟩⟩,⟨⟨⟨Z345,Z4118,Z345,Z345⟩,(R Z1473 u13 13),Z2653,Z3641⟩,⟨(R (R Z829 u78 78) u96 96),Z1792,Z2862,Z3831⟩,⟨Z1053,Z2040,Z3075,Z3933⟩,⟨Z1260,Z2258,Z3337,Z4030⟩⟩,⟨⟨⟨(R u1 Z421 1),Z4143,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u63 Z1568 63),Z2700,Z3718⟩,⟨(R u82 Z909 82),(R u98 Z1837 98),(R u128 Z2902 128),Z3861⟩,⟨(R u82 Z1115 82),Z2117,(R u128 Z3115 128),(R Z3952 u78 78)⟩,⟨(R u82 Z1334 82),Z2453,Z3493,Z4048⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
