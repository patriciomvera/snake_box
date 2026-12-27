import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s2259379 : Store4 := (node (node (node (node (node (lf 90119) (lf 16174686381) (lf 123709622509721) (lf 3244303)) (node (lf 43431850270727) (lf 696397) (lf 6376087631) (lf 3473751)) (node (lf 84122774184073) (lf 6241755211) (lf 1630362445917470794) (lf 3441023)) (node (lf 123705863905425) (lf 6107603027) (lf 68727597867061) (lf 138555109113976))) (node (node (lf 11208351879) (lf 16443154581) (lf 12765570287955625000986) (lf 3309861)) (node (lf 82209907429036952849072140) (lf 127008023060679) (lf 123709622460577) (lf 3162467)) (node (lf 7969822190145161560200) (lf 1695823) (lf 68727060930637) (lf 131951596797976)) (node (lf 3825541159) (lf 6241853525) (lf 13872528070709319761976) (lf 3825541159))) (node (node (lf 900812294115631238) (lf 12416524441) (lf 53332555816989) (lf 3211577)) (node (lf 10134659219) (lf 14564270279) (lf 128108608643271) (lf 3244397)) (node (lf 51129505521691) (lf 53331750412361) (lf 1135039063399415980) (lf 2031736)) (node (lf 352267) (lf 52232641470487) (lf 14020102025498824769596) (lf 352267))) (node (node (lf 7453250302387237781643) (lf 12685058205) (lf 139103053766813) (lf 3293509)) (node (lf 1677910035) (lf 12175328519691929477130) (lf 132506789404873) (lf 3375481)) (node (lf 8117414157133615939732) (lf 132505178595473) (lf 132506990739664) (lf 136354072559706)) (node (lf 15906349229) (lf 53332287348821) (lf 8658034785) (lf 15906349229)))) (node (node (node (lf 1204359) (lf 1080961228892078224) (lf 136904298930389) (lf 3522835)) (node (lf 9961593089371192508422) (lf 1745101) (lf 53332555800657) (lf 3359067)) (node (lf 101715094462601) (lf 7315628109) (lf 130307900334283) (lf 1179664)) (node (lf 1417385) (lf 6107586579) (lf 139104664330421) (lf 1417385))) (node (node (lf 13356032135) (lf 170428060712982) (lf 121510733439131) (lf 3440943)) (node (lf 97316510998665) (lf 127007486173319) (lf 123709555343520) (lf 3408231)) (node (lf 6107144219) (lf 12322848423588720623630) (lf 13429788191944845393964) (lf 119857237147676)) (node (lf 11879653543) (lf 14295916693) (lf 136905574121688) (lf 11879653543))) (node (node (lf 5033385995) (lf 21072674858) (lf 53332555702301) (lf 3391803)) (node (lf 14161207443) (lf 15638077641) (lf 1044962122311188646) (lf 3408241)) (node (lf 51131384602653) (lf 62128917192781) (lf 1974385) (lf 126457662455886)) (node (lf 11544125578) (lf 12617996332616565440534) (lf 139104127525053) (lf 11544125578))) (node (node (lf 86321394720907) (lf 16980091037) (lf 123709890863261) (lf 3162443)) (node (lf 10256777027746147745798) (lf 129207314784459) (lf 128108608430249) (lf 3473785)) (node (lf 18143888220177) (lf 132506252353737) (lf 132506722107568) (lf 131956428636256)) (node (lf 166029477363750) (lf 66526426882073) (lf 3195139) (lf 166029477363750)))) (node (node (node (lf 2617368583) (lf 7852204085) (lf 123709622395033) (lf 3293467)) (node (lf 113259362508938) (lf 56630151028807) (lf 106390194929471084095537232) (lf 3539291)) (node (lf 119307280490633) (lf 13758980237) (lf 1062978719843958954) (lf 128652524994576)) (node (lf 1368103) (lf 120410953375891) (lf 138554908508340) (lf 1368103))) (node (node (lf 84122371432583) (lf 8120639541) (lf 120960977617050) (lf 3211569)) (node (lf 7674638256168252850316) (lf 1035945575462789254) (lf 1884387) (lf 3309929)) (node (lf 120407060603027) (lf 113813078204559) (lf 132507057873069) (lf 138548935098396)) (node (lf 12416589993) (lf 14832803989) (lf 136904768684216) (lf 12416589993))) (node (node (lf 11476770955) (lf 1548349) (lf 123709890978005) (lf 3522875)) (node (lf 29139004497941) (lf 15638012041) (lf 66528037642343) (lf 3539313)) (node (lf 103914654638235) (lf 123709085573325) (lf 13577380161132188991568) (lf 138552290541646)) (node (lf 7315267629) (lf 118211661586583) (lf 139104060407996) (lf 7315267629))) (node (node (lf 95118293082253) (lf 1548465) (lf 9298167940976811344076) (lf 3359055)) (node (lf 117657945956498) (lf 120410416439435) (lf 136904835670185) (lf 3375485)) (node (lf 1297054836503805968) (lf 8855446076609906966728) (lf 24831230034) (lf 131956831289446)) (node (lf 1450033) (lf 53332287234073) (lf 3350935) (lf 1450033)))) (node (node (node (lf 10134560903) (lf 12416622741) (lf 1794139) (lf 3293473)) (node (lf 44532435656719) (lf 12027736550504451858438) (lf 106390194929469984315408416) (lf 3408225)) (node (lf 6789122479188201341064) (lf 15906611405) (lf 1941613) (lf 1245208)) (node (lf 843815) (lf 119861130453138) (lf 66528305946681) (lf 843815))) (node (node (lf 110511187435657) (lf 11511308765289616048152) (lf 1810525) (lf 3424567)) (node (lf 1812127763) (lf 7047028807) (lf 1612345848116297798) (lf 3457387)) (node (lf 119857237680266) (lf 114363102445710) (lf 139104396091597) (lf 1835104)) (node (lf 15637749897) (lf 48934106587207) (lf 68727329235005) (lf 15637749897))) (node (node (lf 13624270987) (lf 8389107757) (lf 139103053766869) (lf 3178821)) (node (lf 117108525703317) (lf 58829979639883) (lf 66528037642313) (lf 3539315)) (node (lf 121506572181645) (lf 132505178595529) (lf 132507057856721) (lf 123159932829786)) (node (lf 15906218155) (lf 972895731106496662) (lf 8658067577) (lf 15906218155))) (node (node (lf 918828892453707914) (lf 1450145) (lf 6510338139) (lf 3539279)) (node (lf 48930482233367) (lf 1053955576194228362) (lf 1117020816129196200) (lf 3539325)) (node (lf 10805813393) (lf 8855446076609906933904) (lf 8121131093) (lf 136355146301546)) (node (lf 62125695672337) (lf 136903762043093) (lf 3514795) (lf 62125695672337))))) (node (node (node (node (lf 155659) (lf 11879653521) (lf 136903762043081) (lf 3375377)) (node (lf 5301739535) (lf 178126521466952) (lf 6376054863) (lf 3490135)) (node (lf 101715094462613) (lf 7315497035) (lf 1630362445917470762) (lf 3473791)) (node (lf 15100813465) (lf 5704933395) (lf 13724936103172250435636) (lf 15100813465))) (node (node (lf 13355835527) (lf 9002857885867424759956) (lf 12765570287955624935450) (lf 3326245)) (node (lf 82209907429036952849072136) (lf 118210990497927) (lf 123709823844560) (lf 3309923)) (node (lf 1269787) (lf 44535523139655) (lf 68727060930605) (lf 136349643374616)) (node (lf 3825606697) (lf 14564368595) (lf 136905641238745) (lf 3825606697))) (node (node (lf 900812294652502150) (lf 16711622825) (lf 68725718605853) (lf 3277113)) (node (lf 10403094675) (lf 15638012103) (lf 127558852821190) (lf 3309933)) (node (lf 51129237069845) (lf 62128917192783) (lf 1080994218401956012) (lf 2064508)) (node (lf 876587) (lf 12617996333166656897094) (lf 14020102025498287898684) (lf 876587))) (node (node (lf 1155085) (lf 16980091061) (lf 139103322218709) (lf 3342661)) (node (lf 5838675991) (lf 120410416455883) (lf 132506789404841) (lf 3408249)) (node (lf 8117414157133615939724) (lf 132506252353741) (lf 132506990739632) (lf 138553095848026)) (node (lf 8707709976289488486540) (lf 53332287348809) (lf 8657969249) (lf 8707709976289488486540)))) (node (node (node (lf 1204363) (lf 1466514) (lf 123709622493337) (lf 3293463)) (node (lf 113809185431691) (lf 14228750536) (lf 53332555800609) (lf 3391835)) (node (lf 119307280507017) (lf 14027432139) (lf 130307900334251) (lf 113259361976336)) (node (lf 1482921) (lf 120410953392339) (lf 138555110105300) (lf 1482921))) (node (node (lf 7305658333200028598407) (lf 20804059158) (lf 120410684874907) (lf 3457327)) (node (lf 114910844559497) (lf 127008023044231) (lf 1859683) (lf 3424615)) (node (lf 6107127827) (lf 12322848423588720590862) (lf 13429788193594314162220) (lf 123155772080156)) (node (lf 12416524455) (lf 14832836821) (lf 136905574121656) (lf 12416524455))) (node (node (lf 5033517067) (lf 21072674842) (lf 68725987057693) (lf 3440955)) (node (lf 12013756563) (lf 14027399305) (lf 127558852591782) (lf 3441009)) (node (lf 51131384569877) (lf 62128917192777) (lf 70926084186217) (lf 128656685744206)) (node (lf 15704883371) (lf 119311441748167) (lf 139104597410012) (lf 15704883371))) (node (node (lf 95117487743115) (lf 139100905906333) (lf 139103322218653) (lf 3195211)) (node (lf 118207768879251) (lf 120410282221707) (lf 136905372803273) (lf 3539321)) (node (lf 53328528777241) (lf 123709085524113) (lf 1085497268139327664) (lf 136354475212896)) (node (lf 166029477363726) (lf 66526963769429) (lf 3227907) (lf 166029477363726)))) (node (node (node (lf 4764852231) (lf 7852236853) (lf 136904298930329) (lf 3490077)) (node (lf 113259362508934) (lf 56630687948871) (lf 106390194929471084095537184) (lf 3244381)) (node (lf 119309428007061) (lf 14832771277) (lf 129758144315562) (lf 131951059927056)) (node (lf 335911) (lf 981902380739747986) (lf 2039929) (lf 335911))) (node (node (lf 92919001325703) (lf 3825541145) (lf 120960977551514) (lf 3391797)) (node (lf 7674638256168252850312) (lf 1646665) (lf 1917155) (lf 3359083)) (node (lf 120407060603019) (lf 114363102478534) (lf 139104127639757) (lf 1687630)) (node (lf 11879653513) (lf 9003002018649834406036) (lf 2072701) (lf 11879653513))) (node (node (lf 13624254603) (lf 4094074909) (lf 123709890977997) (lf 3244349)) (node (lf 86321931657363) (lf 8560262142083443769480) (lf 62129454243913) (lf 3359091)) (node (lf 103914386186389) (lf 132505178595533) (lf 13577380161132188991536) (lf 119861129461846)) (node (lf 7315365933) (lf 118761685926086) (lf 1139544861982818492) (lf 7315365933))) (node (node (lf 112710479126669) (lf 1548449) (lf 8265136760400524181660) (lf 3440975)) (node (lf 117657945956486) (lf 129206509461643) (lf 1117024664621465800) (lf 3391869)) (node (lf 88521223381137) (lf 8265082710607389065360) (lf 24831082578) (lf 136354877866086)) (node (lf 7583703085) (lf 66526963769369) (lf 3416479) (lf 7583703085)))) (node (node (node (lf 11208302727) (lf 16443187381) (lf 51133398278171) (lf 3178789)) (node (lf 44533509398543) (lf 118211393167559) (lf 123709890961617) (lf 3473761)) (node (lf 7969714099905612644488) (lf 14832738445) (lf 68727060930667) (lf 117657945423896)) (node (lf 11275657350) (lf 5973385299) (lf 13872528070710125199448) (lf 11275657350))) (node (node (lf 110512261177481) (lf 12416622745) (lf 53332555817045) (lf 3473719)) (node (lf 5570224147) (lf 5973352521) (lf 1612345848116297766) (lf 3506539)) (node (lf 119857170497674) (lf 113813011087502) (lf 139104396091565) (lf 1884262)) (node (lf 8560118009301034123400) (lf 48934106587159) (lf 68726792364093) (lf 8560118009301034123400))) (node (node (lf 11476885643) (lf 8389107741) (lf 121510733455517) (lf 3195205)) (node (lf 954862087250813074) (lf 50033081278475) (lf 66528037642281) (lf 3277173)) (node (lf 121508719730837) (lf 114912858284177) (lf 132507057856689) (lf 126458467762266)) (node (lf 11879686285) (lf 118761685827734) (lf 8658067569) (lf 11879686285))) (node (node (lf 1171471) (lf 12416589985) (lf 6510338135) (lf 3359063)) (node (lf 48932092846103) (lf 1053962173263995018) (lf 1117024664621220008) (lf 3359103)) (node (lf 123705863938193) (lf 8855446076609772716176) (lf 8121131061) (lf 138554169589866)) (node (lf 62125695639569) (lf 119311441764505) (lf 3547567) (lf 62125695639569))))) (node (node (node (node (lf 141838208024582) (lf 16174686377) (lf 119311441666201) (lf 3490065)) (node (lf 5301723147) (lf 1679561) (lf 1843297) (lf 3539287)) (node (lf 119307280507029) (lf 6241787981) (lf 1630362445917274154) (lf 3506559)) (node (lf 15100813457) (lf 6107619411) (lf 139104933028053) (lf 15100813457))) (node (node (lf 11208417415) (lf 20804206630) (lf 12765570287405265141786) (lf 3359023)) (node (lf 88520417992841) (lf 127008023109831) (lf 123709823844512) (lf 3342691)) (node (lf 1946378259) (lf 52232104534087) (lf 68726792233005) (lf 138548666662936)) (node (lf 7046832169) (lf 14832804051) (lf 136905641238713) (lf 7046832169))) (node (node (lf 1812062219) (lf 16711622809) (lf 68725987057749) (lf 3309881)) (node (lf 14161191059) (lf 13490512009) (lf 127558852821158) (lf 3285391)) (node (lf 51131384569883) (lf 53331750412305) (lf 1135037413930401964) (lf 119860592590926)) (node (lf 7181000715) (lf 12617996333166656897046) (lf 139104664527069) (lf 7181000715))) (node (node (lf 15944059559947) (lf 12684992669) (lf 123709890928797) (lf 3162439)) (node (lf 5838659603) (lf 129206509478091) (lf 136904835915977) (lf 3424633)) (node (lf 8117414157133615890572) (lf 123709085556881) (lf 1085497268139327664) (lf 126458870415456)) (node (lf 3288686631) (lf 66526963769431) (lf 3162371) (lf 3288686631)))) (node (node (node (lf 9799024774) (lf 1482805) (lf 136903762026649) (lf 3490073)) (node (lf 113809185431687) (lf 1630279) (lf 53332555735073) (lf 3473755)) (node (lf 119309428007063) (lf 14832738507) (lf 129758144512202) (lf 119856431841296)) (node (lf 1482925) (lf 118211795902611) (lf 138555110105268) (lf 1482925))) (node (node (lf 1122313) (lf 1515577) (lf 120960977617098) (lf 3506479)) (node (lf 6493974569610265067656) (lf 963883583378350214) (lf 7181492323) (lf 3457383)) (node (lf 6107127819) (lf 12322848423038629232654) (lf 139104396091627) (lf 131951865233436)) (node (lf 11342766217) (lf 16443449557) (lf 136905573990584) (lf 11342766217))) (node (node (lf 9597722763) (lf 172627352436762) (lf 68725718556701) (lf 3473723)) (node (lf 14161240211) (lf 15638143177) (lf 127008761233574) (lf 3457393)) (node (lf 85837127663781805736280084) (lf 53331750363153) (lf 62129722695729) (lf 131955220676686)) (node (lf 15704875146) (lf 119311441748119) (lf 139104597409980) (lf 15704875146))) (node (node (lf 95118293049483) (lf 1135011022027194524) (lf 139103053717661) (lf 3293515)) (node (lf 118207768879239) (lf 129206375243915) (lf 136905372803241) (lf 3187075)) (node (lf 53328528777233) (lf 132505178546321) (lf 203417436569682) (lf 138553498501216)) (node (lf 166029477330958) (lf 53332287332377) (lf 3293443) (lf 166029477330958)))) (node (node (node (lf 4765048839) (lf 11363716799950966136852) (lf 136903761928345) (lf 3178785)) (node (lf 113259295359110) (lf 47834057990151) (lf 106390194929471084095471648) (lf 3318163)) (node (lf 101715631349897) (lf 15906513101) (lf 1062978719843958954) (lf 136349106503696)) (node (lf 6912548903) (lf 117661972979858) (lf 66528306077785) (lf 6912548903))) (node (node (lf 110511187370119) (lf 8120639529) (lf 990912328639266970) (lf 3359031)) (node (lf 7674638256168252833928) (lf 5436416071) (lf 1892455) (lf 3391851)) (node (lf 85772310036618) (lf 936862535504150670) (lf 139104127639725) (lf 1753174)) (node (lf 15637815465) (lf 1761367) (lf 68727329366109) (lf 15637815465))) (node (node (lf 10403045515) (lf 8389107765) (lf 139103322218715) (lf 3350935)) (node (lf 117108257235091) (lf 1663051) (lf 62129454243881) (lf 3391859)) (node (lf 121506572230805) (lf 114912858316945) (lf 13577380161132188794928) (lf 123159664394326)) (node (lf 11879686315) (lf 972895731106496662) (lf 1056863) (lf 11879686315))) (node (node (lf 112711552966797) (lf 1515697) (lf 9298154428528259072156) (lf 3457359)) (node (lf 117657878806662) (lf 129207314768011) (lf 1117024664621465768) (lf 3416479)) (node (lf 10805813401) (lf 8855378520966094717072) (lf 2007157) (lf 138553901154406)) (node (lf 7583703081) (lf 103972048106303450790821912) (lf 3449251) (lf 7583703081)))) (node (node (node (lf 13355786375) (lf 12685058197) (lf 51133398212635) (lf 3195173)) (node (lf 44533509529617) (lf 127007486189767) (lf 123709890961569) (lf 3490145)) (node (lf 7969822190145161576596) (lf 15906480269) (lf 62129722712109) (lf 119856968712216)) (node (lf 15436406918) (lf 6241820755) (lf 13872528070710125199416) (lf 15436406918))) (node (node (lf 110512261243017) (lf 16711622837) (lf 53332555817037) (lf 3506487)) (node (lf 5570256915) (lf 7047159881) (lf 1612345848116068390) (lf 3539307)) (node (lf 1286173) (lf 1712209) (lf 132507057627309) (lf 1917034)) (node (lf 1400875) (lf 52232775720983) (lf 14020102025498824900700) (lf 1400875))) (node (node (lf 13624369291) (lf 68723570810909) (lf 139103053766861) (lf 3227973)) (node (lf 954862087519248530) (lf 58829174300683) (lf 13282196226605859799080) (lf 3342709)) (node (lf 6936696433977169445004) (lf 132506252353743) (lf 132507057660081) (lf 128657491050586)) (node (lf 15906250925) (lf 118211594469526) (lf 8658067553) (lf 15906250925))) (node (node (lf 1140973579) (lf 103366442483872) (lf 6510338127) (lf 3408215)) (node (lf 48932092911641) (lf 1679437) (lf 1925227) (lf 3383707)) (node (lf 15100813469) (lf 1728595) (lf 8389566517) (lf 136355548954736)) (node (lf 11216124826914660876304) (lf 123709622509769) (lf 3383707) (lf 11216124826914660876304))))) (node (node (node (node (lf 1138823) (lf 16174686353) (lf 136903762043033) (lf 3490067)) (node (lf 5301723143) (lf 1745097) (lf 53332690018385) (lf 3211609)) (node (lf 101715631349911) (lf 7315529805) (lf 1630361895557480490) (lf 3539327)) (node (lf 160532187676712) (lf 5839151123) (lf 139104933028021) (lf 160532187676712))) (node (node (lf 13355901063) (lf 20804206614) (lf 121510733439179) (lf 3408175)) (node (lf 97317584773263) (lf 118211393151111) (lf 123709823778976) (lf 3359079)) (node (lf 1946378251) (lf 12322848423588720623686) (lf 13429734148749316948012) (lf 1277980)) (node (lf 7046897705) (lf 16443416787) (lf 136904835801273) (lf 7046897705))) (node (node (lf 5033287691) (lf 4093992987) (lf 68725987057741) (lf 3359035)) (node (lf 10403111059) (lf 14564335817) (lf 1044962122311188646) (lf 3375473)) (node (lf 33537319477269) (lf 62127843434513) (lf 1135039063399170220) (lf 123159127523406)) (node (lf 129204227498123) (lf 12617996333166656798742) (lf 139104664527037) (lf 129204227498123))) (node (node (lf 24740957921293) (lf 16980091053) (lf 139103322218701) (lf 3211591)) (node (lf 5838659591) (lf 113813212455051) (lf 136904835915945) (lf 3449251)) (node (lf 1318945) (lf 132505178579089) (lf 132506990543024) (lf 128657893703776)) (node (lf 2886000655) (lf 53332287348761) (lf 3187075) (lf 2886000655)))) (node (node (node (lf 1543626759) (lf 4094107701) (lf 136904298930377) (lf 3244315)) (node (lf 79174434898054) (lf 47834058006599) (lf 53332287299617) (lf 3490139)) (node (lf 101715094446217) (lf 15906480331) (lf 129758144512170) (lf 123154966773776)) (node (lf 12081004712) (lf 120410819158163) (lf 136355885252788) (lf 12081004712))) (node (node (lf 13745036271623) (lf 3825639449) (lf 990912328639266970) (lf 3522863)) (node (lf 7674566190327676371080) (lf 1035941177416278150) (lf 194620672491619) (lf 3539303)) (node (lf 10404368996933625331722) (lf 114912858300615) (lf 132507057873101) (lf 136349911810076)) (node (lf 15637749927) (lf 16443482325) (lf 1121530463204868280) (lf 15637749927))) (node (node (lf 10403029131) (lf 21072527386) (lf 105181121517887267174711324) (lf 3506491)) (node (lf 15944596496403) (lf 14564270217) (lf 1908841) (lf 3482023)) (node (lf 85837127663781805736280076) (lf 62128917192721) (lf 62129722499121) (lf 136353267253326)) (node (lf 4094042157) (lf 119311441649815) (lf 139104597278908) (lf 4094042157))) (node (node (lf 112710479093899) (lf 1548473) (lf 139103053652125) (lf 3342667)) (node (lf 83573018345606) (lf 129207314800843) (lf 132506789159081) (lf 3219847)) (node (lf 53328528744465) (lf 132506252353681) (lf 24831230050) (lf 128658296356966)) (node (lf 166029074677774) (lf 66526963769417) (lf 3326211) (lf 166029074677774)))) (node (node (node (lf 9597689991) (lf 12685090997) (lf 9150562459341049888920) (lf 3244321)) (node (lf 1187857) (lf 12027664488512367419398) (lf 106390194929471083827036192) (lf 3375457)) (node (lf 119309428007049) (lf 14027432077) (lf 129207784521898) (lf 138548129792016)) (node (lf 319495) (lf 119860996235410) (lf 66528306077753) (lf 319495))) (node (node (lf 92919001391241) (lf 8120639513) (lf 120410617757850) (lf 3408183)) (node (lf 1204243) (lf 5973286983) (lf 57731273482279) (lf 3441003)) (node (lf 119857237680274) (lf 114363102478478) (lf 130307900154029) (lf 1785946)) (node (lf 15637881001) (lf 52232775721043) (lf 68727329366077) (lf 15637881001))) (node (node (lf 11476787339) (lf 4094009373) (lf 123709890977949) (lf 3547567)) (node (lf 99516339658901) (lf 50033081294923) (lf 66527500754985) (lf 3424627)) (node (lf 103914386137229) (lf 123709085573321) (lf 13577380161131920359472) (lf 136353804124246)) (node (lf 12684992683) (lf 118761685926038) (lf 25636634718) (lf 12684992683))) (node (node (lf 918828891648401546) (lf 1515681) (lf 9298167940976408625308) (lf 3490127)) (node (lf 31338296188951) (lf 981897982156300426) (lf 1080992019110232232) (lf 3441021)) (node (lf 123705863938201) (lf 8855446076609906966672) (lf 8389599349) (lf 131957099724906)) (node (lf 7583703057) (lf 123709622509781) (lf 3482023) (lf 7583703057)))) (node (node (node (lf 10134610055) (lf 16443220149) (lf 12765570287955625001034) (lf 3227941)) (node (lf 82209907429028706310520840) (lf 113812943986823) (lf 123709890896033) (lf 3514795)) (node (lf 7969822190145161576584) (lf 8707854109071898132620) (lf 68726792478765) (lf 123155503644696)) (node (lf 3288670247) (lf 7852433491) (lf 13872528070710125068344) (lf 3288670247))) (node (node (lf 756688309946753158) (lf 136901614280857) (lf 68725987057755) (lf 3522871)) (node (lf 10109185061857406386195) (lf 14027399367) (lf 1612345298024710182) (lf 3178861)) (node (lf 33537319477275) (lf 53331750412365) (lf 139104127393965) (lf 1966192)) (node (lf 368683) (lf 48934106488855) (lf 14020102025498824900668) (lf 368683))) (node (node (lf 13624500363) (lf 11658900734476825231388) (lf 121510733389981) (lf 3260741)) (node (lf 1237015) (lf 12175328513094859710474) (lf 136905372803303) (lf 3252619)) (node (lf 8117288054694580748428) (lf 123709085573265) (lf 132506789224625) (lf 131956025983066)) (node (lf 12684992653) (lf 1777753) (lf 8658034801) (lf 12684992653))) (node (node (lf 1140973575) (lf 630857) (lf 6376087639) (lf 3424599)) (node (lf 84628054252200188107210772) (lf 5436448843) (lf 59930564976683) (lf 3408255)) (node (lf 10805780625) (lf 5839167571) (lf 68727597867093) (lf 138554572243056)) (node (lf 11879686289) (lf 136904298930391) (lf 3211535) (lf 11879686289))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1e0e1a1847d064d 0xcda3c2c2c70515 0xf4a3c3c33b057e 0x1bf43534789851a) (w 0x1e3637386288f17 0x15c047478f8d56 0x1e4e37386e48f23 0x1b9637286e70d95)) (q (w 0x18923cac4050515 0x13442cd46258dfa 0x17f437d85d68f2f 0x1e6e37e86e08f33) (w 0x1bea3cec6fd0d2d 0x175c34b879f8dfa 0x1b823d1c4970f43 0x13443cb84b90f16))) (q (q (w 0x191e37e86468f4b 0x1e9e39f834f0e11 0x12fc3d4c5f70d59 0x1e7e3cf86e08f57) (w 0x1e6c31a47ad8bae 0x1ebe177842c8f37 0xce23d8c1af09f5 0xc2c3c247b3803e)) (q (w 0x1b1a3dbc3390f6b 0x1eee37d87b98dfa 0x1ef61aa835b0515 0x14a432e86df0d81) (w 0x1a7c30245298506 0x1efe0cc81e88c0b 0x175a3e0c6250d8d 0x3b41ed47058e0a)))) (q (q (q (w 0x1ede3db833a8f87 0x1f1639c84790e6d 0xf6a3e3c1c303d5 0x1a9a3e4c2bf058e) (w 0xd4c14546a78f72 0x15823e5c2bf055e 0x9a40b147cd8a5a 0x129c1d187b48f9f)) (q (w 0x1f462198431094a 0x1a623e9c4070b61 0x12a234cc6f30dea 0x17f437847d586ba) (w 0x1f6613487428faf 0x19d234ec69f0d39 0xda425446758d9e 0x19de34f86768fb7))) (q (q (w 0x17d431c47dd8c5a 0x1f7e23f87368beb 0x1a5c344c6fd0d11 0x1f8e2fc864e8fc3) (w 0x1a3a3f2c6f50c91 0x1a2437847e38fc6 0xa0c2f886628d13 0xd5c14547e78c46)) (q (w 0x12a423384630fd3 0xa9419947eb894a 0x1fa622987e88fdb 0x129a380c7010bad) (w 0x102c145846706a2 0xa2a3f7c7eb0822 0x10ca3f8c46708c6 0x1e523f9c45d05c6))))) (q (q (q (q (w 0x11543e8479587f6 0x1fd62fb862a8fa3 0x4de09c800b026d 0x1cd209cc3510515) (w 0x18d23fbc7330906 0x17e431e46358dfa 0x19fe373867e8bf3 0x1c0a33dc6fd0cf5)) (q (w 0x18ae2eb862b0d9e 0x17ec31747f983da 0x1fee22e828a8c5f 0x16b23fec6f50de5) (w 0x1bbc30e47ff880e 0xa0a320c1870c82 0x17c431148018cb2 0x1b542b845f1830e))) (q (q (w 0xbc421946238be6 0x201606484309007 0x18da403c47b0e71 0x2026115824b0fca) (w 0x19c2405c6990931 0xda43f8480d8dfa 0x204637a868a901f 0x17643a1467d8cfa)) (q (w 0x1ce42f087409027 0x205e29c8566902b 0x7b431cc78d0c71 0xec40ad80dc8f1b) (w 0x1640474819843a 0x19ca40dc3390666 0x1f7c39a46738dce 0x2076178842c8fbf)))) (q (q (q (w 0x1cd240fc4d10979 0x12b439e4807900e 0x208e25687669043 0x15a2412c45f02bd) (w 0xe341eb48278f96 0x6bc2b4438d87f6 0xb2427c48298352 0x15a2415c5670ac6)) (q (w 0xdea416c2c7059a 0xce419d82c70616 0x1b362fb86cc905f 0x20c602e85130965) (w 0x1cac3b684430eb1 0x20ce18a85468eb3 0x20d6143828906f5 0x1b84359c6fd0d65))) (q (q (w 0x154437285a0906f 0xaa615483388dcb 0x20e612d81c30499 0x192c41dc6e70dad) (w 0x14402b80ac907b 0x1bf637e86d2907f 0x1702420c38b07a9 0x1bf436348438aee)) (q (w 0x211e1c5828a908b 0x1b54424c6f50c6d 0x1f5e3eb86d29097 0x175412d856f0b82) (w 0x213e37085a0909b 0x175428d84d10dc9 0x16f43fe86e28dcb 0x18e411248518b3a)))))) (q (q (q (q (q (w 0x21560e1885383de 0x186c42bc6ed0bc9 0x167a42cc187000a 0x15dc3a0485b87e6) (w 0x217e37a86d490bb 0x89a430c6fd0dc1 0x89a431c56f1096 0x1b8431b859f077a)) (q (w 0x1b4c36a85fd0be6 0x1e6c2cf43bd8baa 0x15c41e083b7044e 0x159a1dbc5d5077a) (w 0x70c0f743bd83e2 0x17ce16780408783 0x122fec85d0e85 0xac22f2c5e70bca))) (q (q (w 0x9c19c45e7857e 0x21762bb85708da7 0x179e19d85e7066d 0x1924432c6f50c4d) (w 0x219e1ac828a8c93 0x17022fdc5fb0ca1 0x19462ea844b04b6 0x12fa42dc23710b5)) (q (w 0x191c37848698332 0x17de2fb863a90d7 0x21b602d805d0a2d 0x15c2437c2ef0675) (w 0x16428b48719096 0x15dc1db487380ae 0xd3c0fb855690eb 0x168243cc5d510ef)))) (q (q (q (w 0x14b4287487b89a2 0x19c63dc867090fb 0x1ee639c847d0e65 0x172a43fc7c505de) (w 0x9442e748818aea 0x172a442c5751107 0x11643fd48878a5a 0x163a444c42d0ff7)) (q (w 0x3ac1ea488b875a 0x66442a488d8f2a 0x1b5643286d490ab 0x223e2b685191101) (w 0x10e4448c5750b9d 0x1ae636786b89127 0x87c2e546cf8c9a 0x17dc35648958ba2))) (q (q (w 0x1ab625f82250bef 0x1ad244bc1c30a09 0x226e31b88998dea 0x1b3e12686cf0a05) (w 0xce244ec3a70729 0x15742a1489f86b2 0x228628c85d08abb 0x1b5e36b86e70d6d)) (q (w 0x922451c56d0a0e 0x13842b048a58bf6 0x22a63668878914f 0x21e43e0c7c103d5) (w 0x644263487983ee 0x1ad643286b49157 0x19a2432c3af0ba1 0x15dc3a846698dda))))) (q (q (q (q (w 0x1fa622887e8915b 0x10da457c35d0945 0x175443d48b185de 0x22ce28d85c290f7) (w 0xf5c14d83f70515 0xa6c1ed48b587ba 0x146c2aa48b787fa 0x1b9e37386aa9173)) (q (w 0x10ca45dc2a50675 0x15419b48bd88a6 0x2306229828a917f 0xf72461c4530859) (w 0xa2a462c0250052 0x1f241eb88c78756 0xa6c19948c98626 0x233616083d69197))) (q (q (w 0x13e2467c30d0861 0x23462b08567036a 0xa2a469c3ad0515 0xf7246ac3f707fa) (w 0xeac21848d7854e 0x18e40f448d98516 0x236e207828a8c73 0x15c2345c8490d15)) (q (w 0x21262bb859f10c2 0x164246ec3a50515 0x86e2d485b10436 0x167a46fc4511181) (w 0xcbc1e948e187d2 0x223e447850091c7 0x239625e85f70451 0xe5a473c4cf0b61)))) (q (q (q (w 0x6dc27b48e9874a 0x1412475c5a90b5a 0xd5c09c48ed8d72 0x145c0ec88328273) (w 0x215c32c48ef8a1a 0x57232cc283000a 0xa2a42bc06d04ca 0xb2414548f186d2)) (q (w 0x23d60e186ce91e7 0x23de25483130949 0x23e61428289082e 0x61a47dc4cf0b55) (w 0xb1c25247e78fce 0xeb42e548fd894e 0x24061d1842c91ff 0xa2a31cc6390455))) (q (q (w 0xb04156403b8076 0x24161a784969207 0xcca483c7950f85 0x11542e7490985de) (w 0x16a40db85ac9217 0x233646683dc921b 0x129a467c8cf086d 0x167a487c18506ca)) (q (w 0x15dc3cfc5d70f3e 0x244e3d084929223 0x107c48ac8110dfd 0x11e42ee843f0bae) (w 0x10843458226922f 0xb6c32c468b870a 0xafc26542d785ae 0x7842e542db8592))))))) (q (q (q (q (q (q (w 0x10b402e82f89233 0x5ec1ba491b8862 0xa2414384a3094a 0x247e18c8544923b) (w 0x1402490c2050ac5 0x102c14549238a36 0x133c2b449258822 0x236e20488da924f)) (q (w 0x247a478c36311e1 0x24a62b4856103ba 0x2d405880170085 0x24b615283dc9257) (w 0x22fa497c43f0845 0x1f8424948bf80ba 0x14cc28649318842 0x134c1a585509267))) (q (q (w 0x89c2fc8682926b 0x24de1a185508bf3 0x175a49cc341092d 0x112c489493b8dfe) (w 0x24fe21f8912927b 0x175c37986f50dfd 0xa0a37fc5bd0de7 0xc408c46638cc6)) (q (w 0x250e0c187ee9283 0x1bee37d879d0921 0x1a9e2a886a70971 0x1c1a341c69f0d05) (w 0x175c127879d8bf6 0x18fe32b863e928b 0x251e2eb82270e0e 0x15424a4c0e3046e)))) (q (q (q (w 0x9c1eb494b867a 0x8c199494d87a6 0x7c19d494f866e 0x92a4a8c8d7054e) (w 0xd744a7495384b6 0x253415783d292ab 0x25661ef83d292af 0xac6199894f0561)) (q (w 0x128a4adc3ff11d5 0x1eb43cb495d87fe 0xc6418a84a28f5b 0x1eee3dd85d692bf) (w 0x16c24b0c4d10971 0x258e27384c50356 0x133232ec65d0505 0x16a23d8c4c30f62))) (q (q (w 0xb94158496589be 0x230e17488c292cf 0x14a2330c6610505 0xffc4ab452983a2) (w 0x1bee37d85d692d3 0x175a347c69f0d1d 0x17c17b479d8f3a 0x92a17bc50f0a1a)) (q (w 0x19cc355479d8f3a 0x175c48a84208ce7 0x129c1d584a88d57 0x25ae22887ae922b) (w 0xc9a4b6c4cf0ac5 0xa4c3c1496f8526 0x25c615283d28f07 0x1e5a4b9c4df0ac1))))) (q (q (q (q (w 0x3ac1c647978bbe 0x216e2f0885a871b 0x1e92497c479125d 0x178c48247a58bbe) (w 0x2476232891c920b 0x24c249fc479127d 0x17b4002493188f2 0x17be2f780048bdb)) (q (w 0x122f4c5e90009 0x181c05f40058bd6 0x2fe30480be8bd7 0x61a303c61b030d) (w 0x187c0c346098c3a 0x61e31081868c37 0xa0a10ac6330429 0x197c141461d8cb6))) (q (q (w 0x187e38385d68507 0x8522ebc7030bad 0x1a7c30642158dea 0x184e34f86128c1b) (w 0x2fa2f5c69f0bd5 0x1bb435040bf8cae 0x18ce37686648c43 0x17a232bc6ef0cd5)) (q (w 0x1bbc30445e98dde 0x1876377861c8c13 0x186a002c6df0009 0x1b7c32e461b8dbe) (w 0xa0e36282828cb7 0x1842305c6950c15 0x1a5430c46118d2a 0x197634a866c8c33)))) (q (q (q (w 0x19822f6c6950bd9 0x19542f7465f8d2a 0x157618a855c8bdf 0x24fa32ac05b1061) (w 0x11fc34546618bba 0x19ae14683328ccb 0x15a2336c2d912dd 0x15140ee818909f2)) (q (w 0x254a34ac8d10d17 0xc642b3469f8252 0x1b1615d87e68d43 0xac236fc7bb0aa9) (w 0x18fc11346ed85c6 0x1bd629c88d08ddf 0xccc381c05905f5 0x7742a247078672))) (q (q (w 0x150a418c5610ad2 0x25be2e7893f83c2 0x4a42e186890845 0xe4a344c25b0886) (w 0x17bc35243938192 0xd940bd84a692eb 0x644265497788d2 0x1b7a4bdc4cf12f3)) (q (w 0xdf421846df8a36 0x10b24bfc12312fb 0x8dc2ce49818616 0x26160be84a49307) (w 0x151a4c3c3a70b9d 0x143428b854783b2 0x25c419784b11313 0x38c1e2498b87a6)))))) (q (q (q (q (q (w 0x263e2ba856c931b 0xbda358c65f0d61 0x197c36149918a5a 0x12ba0e9c1d30a4e) (w 0x20dc491452792ea 0x1b0e2bb84ad0f2e 0x148e29185210fcd 0x154241bc4b30f61)) (q (w 0x146c2a849758f76 0x25be4b785ca9327 0x9dc2d649958b0a 0x26224ccc3a7132f) (w 0xdf41eb498985de 0x267610f85d09337 0x36a4cfc21f0b1d 0x36e0b281630186))) (q (q (w 0x267e2e5899f0ba1 0xa624d0c30d0a19 0x9a42e849a38026 0x1bea4d3c519134b) (w 0x81c2b346fb8686 0x11bc14549a98a5a 0x26b62e889ab88da 0x23fa4d7c4ab0ae5)) (q (w 0x26c64cf88ff8756 0x16f24d9c7fd0b79 0x3241cb49b58a36 0xa844dbc3db07a6) (w 0xa8427084c29373 0x26e614389b89377 0xf5a4dec4ab0add 0x12bc2b749bf81be)))) (q (q (q (w 0x270e25984c29383 0x158a4e2c2a10985 0xc9a4e3c5670592 0x1f0a4d1c3291346) (w 0x81c2b447c38556 0xc1418083269393 0x11c00785ee9397 0x173a4e6c32b064e)) (q (w 0x1a4c22749cf84c6 0xba4286444f8cb6 0x9840c746938a5e 0xc9c02382e093a3) (w 0xc2429449d38656 0x14a626885510aae 0x275618483010a01 0xf4a4ebc20704f9))) (q (q (w 0x6a40cd49d98542 0x26d62bb89b493b7 0x277626682c30989 0x1f324efc2ab07b5) (w 0xe524f0c2c7059a 0x230c4f1c433019a 0x2796144845305d2 0x20c24f3c8f1094d)) (q (w 0x14842a849e9859a 0x279c1fb84a48a43 0xa1c15f89b693d7 0xa14270883093db) (w 0x27c64f087da93df 0x10ca4f9c539133d 0xe5400580cd05f2 0x30406e42f99236))))) (q (q (q (q (w 0x1252060c11f0242 0x116c14540dd8896 0xc642a349f588be 0x12522a3c50d0a2e) (w 0x19a440047a18f42 0x1a642e149f793a6 0x1a66225825b092a 0x172a014c0290335)) (q (w 0xb5444749f98a72 0x223e218843306fa 0xa626280290985 0x27ee150840307b5) (w 0x8b44fec3df0b59 0x258e4b1802893ff 0xa2a500c37d0859 0xfe41454a0389d6))) (q (q (w 0x16c0e44a058806 0x143428b8537140f 0x282627284c28a6f 0x12424e2c4e51389) (w 0xa2a505c44507c2 0x86a506c415081a 0x137c4b28a0f875e 0xeac18987849423)) (q (w 0xa1c275821a8f0b 0x285629785609427 0xa2a4f1c9e30859 0x16c250bc5d10a66) (w 0xe9c48d4a19848a 0x24ce17489329437 0x287614382c90435 0x15b228ac4b10a29)))) (q (q (q (w 0x164250fc7011076 0x9ac2e84a21843e 0x90c2d8426b8a6a 0x2896258850c9447) (w 0x2572513c52f061a 0x1642514c30b061a 0x2852515c4f70316 0xcf42b34a1591e2)) (q (w 0xc64187842c945b 0x28c6189828a945f 0x2b24c9c3431325 0x14ec2e64a3380e2) (w 0x19ae16a866a946b 0x26242a3828913c5 0x1ebc1d189e2946f 0x28ee15284c29473))) (q (q (w 0x28f619982c10561 0xcca51fc3a30f5d 0xb8c4f14a4185aa 0x29160ec81c89487) (w 0x1ece15387b307b5 0x291e143858511d5 0xa2a524c08b0675 0x19a416f4a4b874e)) (q (w 0x161414546699002 0x293e29a85cc949b 0x29461d783a70f5d 0xa2a4c6c3e71319) (w 0xbbc51b4995932a 0x294e4fa8432946f 0x29561458533133d 0x295e143829b136d)))))))) (q (q (q (q (q (q (q (w 0xbcc28b8057066d 0x28fe1d58a3e94b3 0x66a52dc29d0665 0xcbc2164a5d8042) (w 0x298630e866694bf 0x65626b81950975 0x231a26bc2690b9d 0xb0c1994a63861a)) (q (w 0x299e172833294cb 0x20c2433c35310cd 0x29a6145835909d6 0x259a535c3591195) (w 0x23fc1454967850a 0x15a2536c52d13c2 0x1c0c19c4a6f8362 0x1a2a381c2a50fda))) (q (q (w 0x2482345c8d1061e 0xc3446e4a7189c6 0x29ce267883091bb 0xcdc14682e30972) (w 0x7142834a758672 0x29de1d18396838b 0x3244b84a79925a 0x24b253dc2a507b6)) (q (w 0x1ec253ec0cd018e 0x27ca53fc4c3059a 0xa7450449f38512 0x2a0618a828a9413) (w 0x173c2e58315127d 0x2a0e1c283c4927f 0x290a542c7e30499 0x109c1e94a4388a6)))) (q (q (q (w 0x1e42543c29b0666 0x1fc452a4a89814e 0x2a2e160870694ab 0xa1416089e10e0d) (w 0x129c20787f093c3 0x9dc2d84a8d8952 0x1aee33b86ba951f 0x1582548c63f0451)) (q (w 0x1992549c28b0632 0xd4446d4a9581c6 0x2a6626f8a8e952f 0x16ac54dc3ad0b21) (w 0x16042bf8522953b 0x2a7e18880768b03 0x32550c1290841 0x170a551c0250192))) (q (q (w 0xe8c3db4aa584b6 0x2a9e46b82a707b6 0x136626c84db0a45 0x136e23484650515) (w 0xd9c40b4aa98946 0x2aae23185d0902f 0x24c24edc02113b5 0x12c428b49318882)) (q (w 0x28e61778a38955b 0x10b2460c3ab1181 0x236a557c433019a 0x28b250ac409142a) (w 0xe8c1c94a2d8a32 0x58c06181648727 0x16562ca85bc9563 0x57c0b081df00ed))))) (q (q (q (q (w 0x2ace094883883bf 0x163a55ac29d0515 0x6643564ab7874e 0x4d406383dd051a) (w 0x1ee41788807027a 0x1cf425687c50856 0x146447f46ad90fe 0x17f435c85010f6e)) (q (w 0x7c11388630c76 0x3415388d701be 0xb5435687270262 0x1d0411b842b05e2) (w 0xb8c3ca8719140a 0x12b440387c50f72 0x1bba356c87f0e7a 0x12cc26646ef81be))) (q (q (w 0x29f4152800d118a 0xbc421586ad0e76 0x1f143dc880710fe 0x1cfc0de88788d5b) (w 0x133c1a983150a26 0x132c384828b0966 0x2341c587c9099a 0x344a8801f0042)) (q (w 0xa9419d807b00aa 0x1ee44038a7d0fda 0x1f2454048638f8a 0x1f1a43cc9090a1a) (w 0x1c241a9873f03ee 0x1f2403d808d0516 0x21e439e894f0676 0x235c1c588630962)))) (q (q (q (w 0x201c3dc87c5054e 0x15b44408742918b 0x175436886d91172 0x2ae60b6872694fb) (w 0x21e439e882114f9 0x1cec258862f03ee 0xc5443188c50e7e 0xa2c219870906a6)) (q (w 0xcf43e48785011a 0xdf41c5894f0676 0x201c15388d707b6 0xd4e39c87c50f72) (w 0x17442fd82510499 0x23c19b48c594fa 0xf744648a5e94fb 0x1bc4323883894bf))) (q (q (w 0x262c39e86479166 0x48c3a1872704b6 0x10e41d587fb13ea 0x1cfc2ea842d086e) (w 0x1ee43e2828b0716 0x1ab4218498b900e 0x262c19783d30f0a 0x201c145838b0f72)) (q (w 0xd541ad83610f8a 0x31c006498b8f72 0x1a9a55ec42f1577 0x12b42fe87a5090e) (w 0x121e3a084d10baa 0x23d255fc42d0f89 0x96c32348f584b6 0x151a323c1230baa)))))) (q (q (q (q (q (w 0x191c39e8ac18962 0x10e44fa8727086e 0x1f144448743157e 0x1ee44c5873f0fda) (w 0x1ee440388cb100e 0x20ec4c746479316 0x1d0c12886b70b9e 0x70c47a86cf0a06)) (q (w 0x4cc18f87270a32 0x1b3e1be81230852 0x262c3dc808b066d 0xa9c046833491eb) (w 0x2b0e21b87c4931f 0x12e40f884cf0ac9 0x1fd43d4882103d6 0x13f40e188390c9a))) (q (q (w 0x12c429b45658e76 0xa2c18c85650e7a 0xf5c393842d0756 0x2b0c09180c70262) (w 0xa6c03d88890e86 0x191c1998337051a 0x1ee43f687c50722 0x3229bc8071316)) (q (w 0x201c4c7853711ea 0xce229bc98b0f72 0xf5a2b2c2a7011a 0xe44323c0c70d5a) (w 0x201c4c58565001a 0x1ee43e2853705e2 0x20e63fd84308c9b 0x23d631f81990451)))) (q (q (q (w 0x29d42d686af045a 0xf5c06f898f8d16 0x208421883ab075e 0x1cec43f82e30516) (w 0xa6c3268839054a 0x159400683910672 0x1ee429b82f11316 0x2362326c7c5100e)) (q (w 0x1b8442d48d985c6 0x66411486350bfa 0x236416689c30e76 0x31c06f887f0e72) (w 0xf4c5028741046e 0xf74171888d0e32 0x341c8864d0662 0xbc4403898b0aca))) (q (q (w 0x18d63dc87c50a6e 0x18d441c82071059 0xcc41e983dd018e 0x159400683910c9a) (w 0x14dc178898b100e 0x8a231ac7b90f8a 0x12ac0c885071136 0x1cea326ca7f0996)) (q (w 0x1ec0e1864d10aa 0x1cf416a898b0672 0xf7406f863510fe 0xb8c40383d3140a) (w 0x8dc3e287b90a6e 0x201c1e98a050e82 0x1f143dc853705c6 0xf4c20282cd0e32))))) (q (q (q (q (w 0x193640387b90536 0x215644c885f111d 0x13441698a050e81 0x1594006488f899e) (w 0x201c326839111b3 0x1ee43e282f11316 0x1ab41e9464d8a6e 0x191c00646ad900e)) (q (w 0x191e21886ad054e 0x193414587fb0716 0x14dc17882e3100e 0x121a326c7b90f8a) (w 0x146c06383d7140a 0x21a2243c3910e86 0x208449186b70dce 0x201c14682a50e76))) (q (q (w 0x19343a187b905aa 0x21fc39e86350e7e 0x1b0c3a046b78a6e 0xe441e983df140a) (w 0x1d041f986c29387 0x270c46c4a758e86 0xb8c16a898b100e 0x1cf43dc87c505e2)) (q (w 0x18d439f853710fe 0x193635b864d0e86 0x281446cc4b314fd 0x201c2b2800d14f6) (w 0x193439d49c38f72 0xbc431a86b71386 0x262c29b887f05c6 0x1b9229bc7c50f72)))) (q (q (q (w 0x27a43454635869e 0x201c1e98a050c9b 0x2af235bc7b90666 0x1f143dc880712a2) (w 0x1b9435684308dcb 0x18d439f86b70f0a 0x1c2439c87c5046e 0x12d439e87430a6e)) (q (w 0x28143a083dd07be 0x201c1e987950e32 0x1e1402a842e8c6b 0x1ab617883330676) (w 0xf4c3e287b90c6a 0x1e143724635900e 0x18d417183330d5a 0x1ee440383d307ba))) (q (q (w 0x202c45946358f8a 0x232453e46b7869e 0xa9c29b83cf157e 0x1b963dc88070c6a) (w 0x1b941eb80c7086d 0x18d415387c5001a 0x3ba372c8070f72 0x15d42fe85ad048a)) (q (w 0x1d0c35487fd0ca2 0x202e50785a88ca3 0x133c40585fd1099 0x1d0c1e786510972) (w 0x1c9c21c82a7051a 0x201c3dc829b13ea 0x232441087390f8a 0x1ee431a8ac3117e))))))) (q (q (q (q (q (q (w 0x2074372800b100e 0x19463e287b90dca 0x12d439f88eb14e9 0xf5c41080df131e) (w 0x12d439e83ab075e 0x1c64198832f05aa 0xa6c171828b071a 0x1f1432882f1001a)) (q (w 0x1ee44038635054e 0x2814345438d8e72 0x31c24383d70e7e 0x1cf439c838d0862) (w 0xb8c197828d096a 0x1944178800d0536 0x201c31a82a70f8a 0x28ac475438d8f72))) (q (q (w 0x21142a844878436 0x1d042fe84d10ada 0x18bc3e346358baa 0x133c0f884b90d5e) (w 0x1ec18c89290ace 0xb9c45f83370866 0xa6c00687cb0516 0x1cf425a828d054e)) (q (w 0xe34410838b0722 0x19463dc88070f8a 0x29a4006864d0f65 0x201c19982e305e2) (w 0x194443387b90f8a 0xe2c1c884b50f72 0x193640387c5071a 0x19461458a051439)))) (q (q (q (w 0x1ada372c01f06a5 0x4cc393825b0896 0xd4c38c800d02de 0x121c1ef83cd080e) (w 0xa1417183130866 0x1ce43dc85d50ca2 0xe443a185370e12 0x1cfc40387c50716)) (q (w 0x1ee4171833286a7 0x290449146518f8a 0x17542a886c70d66 0x14dc384834f0f72) (w 0x3235bc51b0e72 0x223c00c833305e2 0xa2c50283db0d6e 0x12d43dc83530ca2))) (q (q (w 0xd3c31a838b0722 0x146c39c85370e12 0x193439f873d0e86 0xdf440387c51042) (w 0xf2c2434353871a 0x146c31a83530536 0x2084326873f069e 0x1cf41c6837d0716)) (q (w 0x1ce43e287b9100e 0x1d0c25a85370e12 0xa2c18a8a5886a7 0x201c153829b001a) (w 0xe3643f87b90a1a 0xc544198a6b0515 0x145c0ec838d1212 0xe441c584b10a1a))))) (q (q (q (q (w 0x21fc3e287b9100e 0x24243c283d283b3 0x16c55646358f5e 0x254452f80c7001a) (w 0x1ee4403887f086e 0x28bc512464d8f8a 0x31c1eb83ab0516 0xa6c32688bf001a)) (q (w 0x1ebc4a884370c6a 0x201c1a9887f03b2 0x76625a87c50f72 0xd4e31a829b1111) (w 0xcec00f80570019 0x12c428b838d10f2 0x21fc1a983910716 0xd4e3e287b9100e))) (q (q (w 0x1f1c313885f0ae5 0xa2c1ac873f03ee 0x1b9400680550fe6 0x1ee4199833b00f6) (w 0xdf439e85370e12 0x1f14410838b0722 0x12d40ec8353100e 0x193628c8554871b)) (q (w 0x19462b6884b0451 0x16a42d88575045a 0x1cfc0fb88c48d6f 0x1b3c19e87cb062a) (w 0x70c027812306fa 0x1cf429b87090866 0x3425a83531042 0x7643fd8391054e)))) (q (q (q (w 0x1ee41c6829b0516 0xe363e288070716 0x172c2ba81c31145 0xd3c0fb85550a32) (w 0x7c43e346cf8baa 0xce43d9807b105a 0x1b24367873f06b2 0x3414d88550c4e)) (q (w 0xbc421584270516 0x20841c682d505c6 0x201c1be83910716 0x14dc38487390f72) (w 0x7641a9873d0f8a 0x2aec1eb4353896a 0x2074323842c871b 0x10ae3e287b9100e))) (q (q (w 0x233419c801f1035 0x10aa323c29b06b2 0x1ee440386470ff6 0xd4c0ec87c50a6e) (w 0x1b261a9842a8c8f 0x126444788a90d35 0x5b41ef8785059e 0x118414d872707a6)) (q (w 0x1b2421c87fb08ba 0x1754323873f069e 0x1ce43e287b9100e 0xd4c0ec85370e12) (w 0xb342598a3a82db 0x25c431a842b0ff6 0x1ee40b6873b054a 0x29fa0ecc7c5100e)))))) (q (q (q (q (q (w 0x12cc502828b1376 0x1cec152887f05c6 0x201c1c587b902da 0x1e1421943538f8a) (w 0x201c1a987ed10c6 0x5b439d87390f72 0x1932215c1d90f8a 0x12cc31285130d8e)) (q (w 0x1cfc51d81f703da 0x29ac16481910933 0x34145805705b6 0x1b9419e807b0fe6) (w 0x17543f6833b10c6 0xa9429b87090e72 0xe443dc816d0e76 0x1f1440381d90716))) (q (q (w 0xa2c55189dc8c4b 0x21fc17182f10966 0xe2c21583db0c4a 0x1cec15287c503b2) (w 0x76640387b902da 0x10ae1e98aa307b5 0x166c37582371521 0x1d042fe871901be)) (q (w 0xd4c5028795125a 0x133c0c8842b07be 0x175425984c3099a 0x201c0b6873b054a) (w 0xbc4171887f03b2 0x10ba1a9c7b90f8a 0x843c2800d0722 0xcec3f687c50856)))) (q (q (q (w 0x218c3dc8807054a 0x1ce40b6873b06a6 0x1b941c8800c8c4b 0x189426684b30c6a) (w 0x1cec3dc82a50676 0x201c3e2835302da 0xc644fa84768c4b 0x18d428984330716)) (q (w 0x76416d84cd0966 0x1f1439c88630fda 0xd4c19d862500ae 0x5b439d8807054a) (w 0xb2424c41d98f72 0x10cc189828b14d6 0xcec03d87ed067a 0x14dc38485d5054a))) (q (q (w 0x15c3e2873910c6 0xa941a9833b0c4a 0x1ee40b6873b100e 0x25c20ecc1d90322) (w 0x18940ec838b0d5a 0x201c0b6873b054a 0x12fa0b6c7c50f72 0x1f020ecc2290bee)) (q (w 0xf6a1a9c8b90386 0xe94518447794ee 0x16fa24cc4370866 0x6bc0cd451f8a3e) (w 0x216229bc4c3099a 0x192412645f7832e 0x235c1d183da8c4b 0x29142864635854e))))) (q (q (q (q (w 0xb3426546478a2e 0x1ab615284cc8c93 0xcec19b82bf0931 0x1b3e150828a8d93) (w 0x15ca372c2a50a6d 0x11dc1ee47b986fa 0x18d4004839688ef 0x12b42b6463591ae)) (q (w 0x1f1641e85708f83 0xdea14bca61052d 0x18bc0f447cb8626 0xb3416183da900f) (w 0x8401184cc908b 0x13ce42284f28043 0x10dc21983a50729 0x212e0cc8764908b))) (q (q (w 0x20e2426c29f113d 0x21561438459130e 0x922431c33d124d 0x119409c487984aa) (w 0x192243fc4a50952 0x2a5c5464649853a 0xa743f8488f8fd6 0x228e54b84a6913f)) (q (w 0x12a2454c16d094a 0x19c42c48b3924a 0x12b42b7406580ca 0x2316275856080cf) (w 0x2326287830f0a2d 0x1ccc46bc0830e11 0x25461a38556924f 0x22f24c3c0730169)))) (q (q (q (w 0x176c2a848bd85d2 0x263e1a183289317 0x187a49bc5e3126d 0x10a447448a5914a) (w 0x15a418a85448853 0x21942c749c38ac6 0x283e01a811a90cb 0x1d322c6c8650b19)) (q (w 0x1cc2432c345069e 0x15a2512c43f0882 0x20341944a2b91e2 0x28c616c8326901b) (w 0x290611e8243031d 0xf5a23bc02308ed 0x112c3b14a45872e 0x11d2394ca250e52))) (q (q (w 0x1e2512c4a511ee 0x297e05680b3062e 0x11d2530c3190a85 0x1d62534c285050e) (w 0x29a447e47298e52 0x29d628d873c8eb3 0x29862e68a610b9d 0x29de1eb894d01dd)) (q (w 0xd961b2836b0515 0xc4c3f887fb08e5 0x1b12548c3af1356 0x73c0d1820f060a) (w 0x154c2df85bd0aa2 0x4cc21941a38bb6 0xa141bc430585ea 0x6c42b1437786ee))))))))) (q (q (q (q (q (q (q (q (w 0x22c046800c8363 0x1b161a1849486f3 0x46a556c4d10aa5 0x258a55ec17f0072) (w 0xf743fb4abf89ca 0xa1c47889ee9587 0x6ac0d4827c93df 0x14b44ce8886958b)) (q (w 0x173454885d0933b 0x2b1e26f85629523 0x16aa564c05d0269 0x6c2565c587047a) (w 0x13b448685b10b8a 0x1e142768a6e8363 0x16ac2e2856094df 0x13b40d8878514de))) (q (q (w 0x29be47884a28363 0x1732566c4ed1445 0x8f42d64acf8a5a 0x2b46566818f0b0e) (w 0x17324e7c5a3139d 0xeac145853904c6 0x13ac2d1818f139e 0x63a4e7cad109da)) (q (w 0x6c64e78acb0362 0x16aa565c2050ad1 0xa2c2c28ad38486 0xb1c10285630a72) (w 0x273c568818f1596 0x173c10b85aa9597 0x273c0d88acb0b0e 0x273e16c87368363)))) (q (q (q (w 0x108a565c8210e75 0xdb41454ad185b2 0x26dc00482ae95ab 0x146c4ba4ad7872e) (w 0x11742e549758bb6 0x2b6e16684fa95b3 0x1cda56ec1c30a05 0xbbc19b4adf887e)) (q (w 0xf942d8874095c3 0x1eac2eb4ae387be 0xb2427d47ab895a 0xf941f4871e95cb) (w 0x1c8c1f3876a8e3f 0xfcc38d471f8e3e 0xfcc38c471b8eaa 0xa1c14483748eab))) (q (q (w 0x1c7c38d875695cf 0x1c7e16c877a8e37 0x1d5e1e982c312ad 0x12a2574c3a7072d) (w 0xd3c06e4aeb8596 0x5fc0ba87090e4e 0x9944e840dd82ce 0xcc076811e95db)) (q (w 0xa1449287da95df 0x814100818e95e3 0xd741b7892695e7 0x2bde11e818e95eb) (w 0x16c257cc4ed1385 0x10257dc3d30586 0x22842aa4afd858a 0x1e6437d86c70872))))) (q (q (q (q (w 0x14cc2e84aff8686 0x2c0e02980789603 0x4e2582c1bd0a25 0x12a2583c4a707ee) (w 0x640204b0991aa 0x23c41b282089617 0x2c3e06b8120961b 0xa2a588c5750445)) (q (w 0xebc2524b138b12 0x234a58ac4090b5a 0x1e1454885cf062a 0xff446048d3858e) (w 0x15760ee855c962f 0x10a21c9c3cd0725 0x14c54f4429819a 0x22e62ed88b880a7))) (q (q (w 0x210a1acc3591189 0x11fc54148438bb2 0x19b6240866c88ff 0x27b2462c47b1415) (w 0xb1c4f049ed858e 0x1b162f186c493c3 0x264a505c40315f5 0x62457c49938bc6)) (q (w 0x1eb62ef87ac9507 0x1bb2488c5d91221 0x178c37d46ed850a 0x3762f180dc8df7) (w 0x24a54fc47d15fd 0x3ca048c091000e 0x24d2049c0f10012 0x177446240f18bc6)))) (q (q (q (w 0x231623d898c81e7 0x263a49ac40314ad 0x11f4362498d88fa 0x263e2ef89b48d8b) (w 0x1a6237dc47d0df5 0x176c1a946998bba 0x14a62ef852886a7 0xcaa4dac5e3153d)) (q (w 0x11ec14983450106 0x2a7e21c843088f7 0x1b2257cc4ad0975 0xa142a24afb85de) (w 0x12f614984bc8a8b 0x13ea2a2c54509f1 0x1c2257fc4c513ba 0xd1c58cc739030a))) (q (q (w 0xdd42514b1b8686 0x2c761438289074a 0x143c286805f0391 0x181c31089c0963f) (w 0x20604080a29383 0x28e38783470e8d 0x19ee34b867b08fd 0x179a590c25b1085)) (q (w 0x141a2f3c00705e6 0xe9c1eb4b2385b2 0x2c9e2c58222964b 0x28d2594c1790e4d) (w 0x2352595c53b0b1a 0xe9c2c84b2d88d2 0x2cbe1d784868b23 0x13de27b82c914c9)))))) (q (q (q (q (q (w 0x192532c4d10b39 0x53c0a680cf01a2 0x53e1d6858a829b 0x173a598c8210add) (w 0xb044634b338b1e 0x11fa1eec3d707ba 0xeac2d64b3587d2 0x2b2c2b74b378b0a)) (q (w 0xb2416385b09597 0x2cee0fb87089673 0x2a7a2a2c5451385 0x1bcc4214a9f86fa) (w 0xa4c39946f38bb2 0xac617782b0967b 0x2a6e2d58a9b0b61 0x2bda59fc24309ce))) (q (q (w 0x173a569c5ab15a6 0x1f1412749199232 0x10cc216812306fa 0x1d260cc87488f8b) (w 0x2bde2d585c70ac5 0x2d062d888d30ad1 0x159a5a1c20509da 0xa2c5a2c5391522)) (q (w 0x2cdc1454b478b0a 0x2d1c2e685cf0a72 0x16aa59bcb4109d6 0x2d0659b85cd0ab6) (w 0x12b456e86d70add 0x2d1e26f80288daf 0x6642b786d503d1 0x2d262c3818e8dab)))) (q (q (q (w 0x2cdc1008b431682 0x98c133818e966f 0x2bda5a1cb371683 0x2cdc5a1820509da) (w 0x2cde3f884a495ef 0x66456e889b0449 0x2d0e29d818e9137 0x2d2e57b823d0486)) (q (w 0x1ac244dc4ad1135 0x69426e8303073e 0x141c2b9856f0572 0x226c0f484bb097e) (w 0x1ea43fa84ad0386 0x18dc42f863b0d72 0x28d225fc199044a 0x80457b85630b4a))) (q (q (w 0x13765a581b104ce 0x1e822d2c19911c9 0x13c03b46b18bc2 0x1e8a3fac16502c2) (w 0x4a439348e58bc2 0x2bde2408732946b 0x1f760f587dd0651 0x2d2e28c82d50a09)) (q (w 0x175a403c8070c3d 0x3b40064b4d8bb6 0x139e2738a22969f 0x27f2511c3850ae1) (w 0x6643b749fd8aea 0x2b723b7c1ed0f8e 0xeb420b4b518a36 0x2d56149832a96a7))))) (q (q (q (q (w 0x197a542ca850845 0xd242904b57888a 0x111c22286628a43 0x24e61f78938888b) (w 0x12425abc44716ad 0x8c42f845958b2a 0x16dc2b74b59846a 0x23604682a88b6f)) (q (w 0x2aba154c43f0929 0xbc45514b5b85de 0x2d7e177894e96bb 0x2d8604582f1066d) (w 0x16aa4aac2ef12a9 0xba42894b6389be 0xbbc3ef4b658a5e 0x1940504b678fee))) (q (q (w 0x170c27f842280cb 0x13fe1a886ec8143 0xaa2521c2891485 0x1292154c5db069e) (w 0xc544924b69924a 0x2db609c84a296d7 0x129a5b7c4411541 0x160a5b8c4a511a6)) (q (w 0x11543ef439f873e 0x13ac5154b7382da 0x279c20484a496eb 0x2de6091824a96ef) (w 0x1294253840b06c9 0x2df612b860696f7 0x1f2e3c387cb066d 0x1e825bfc5df14c9)))) (q (q (q (w 0xc641454b818882 0x8925c1c567105a 0x236a5c2c2350326 0x114c4924b8788a6) (w 0x22960e188a49713 0x12a25c5c8db0fb5 0x1194234813911b6 0x12a423488da971b)) (q (w 0x18842574b8f894e 0xe7c2b94b918c0e 0x188436e84af0ade 0x15ba1cfc6070be2) (w 0x1a8c0c384af0af6 0x1b7629685668c43 0x128a5c1c3ab1705 0x2dac4d84b9387be))) (q (q (w 0x2dae22a84a7094a 0x1b225cac35d0ad1 0x2e5e28b887300b6 0xfd630e868707e9) (w 0x1a1e0ea81dd0a25 0x159c2b4853d1405 0x2b561b38ad49407 0xc9a5ccc1c30491)) (q (w 0x198c17082910682 0xdb445342918cde 0x94421c85ce85c3 0x13841b685688cdf) (w 0x29862c38a6086db 0xa2a170c2e11359 0x2ce425149ad89de 0x2e7616c88969737))))))) (q (q (q (q (q (q (w 0x1fc25cfc8db0949 0x6045bd4ba186d6 0x11944788b8e96f7 0x70c31287c688cb) (w 0x1e0421f87608c4b 0x2e9614684ca9747 0x15c25d3c29310d1 0xb4402049fd93fa)) (q (w 0x1c2c1a187129753 0x38c38c470b90ca 0x161c11f85ac8e27 0x2eae3dd855690cb) (w 0xdca3fcc1990ff1 0x2b7c3a14bad8626 0x2ebe128824a95bf 0x74a5d8c4df0b61))) (q (q (w 0x74e2de85c1060e 0x1e8440882ff0845 0x4ea17fc43d1276 0x16b2183c0070012) (w 0x3640af4bb38b0a 0x4c4006445b88b6 0x35c08e4bb58266 0x2ee60cc873a976f)) (q (w 0x6ea25ec1990979 0x146c3a64bbb833a 0x36408e474b8e96 0xe142b9440d881a) (w 0x158c0f089c2977b 0x4ac09685ec8ac7 0x19063208238977f 0x10d25e0c51912e5)))) (q (q (q (w 0xdfc32c443586fa 0x6d40ea818e8cb3 0x2f160cc8af89787 0x1cfa5e3c2671655) (w 0x18bc0f68b3b9676 0x1cbc55987609793 0x1dda559c7790f02 0x63410447778386)) (q (w 0x2ae43844bcb8316 0x22e645c87429573 0x2f363a183530e7d 0x1c9a5e7c2f50019) (w 0x29c20b5c71902d6 0x7fc0c74bd18a5a 0x1c240b7871897a7 0x1d443a585c297ab))) (q (q (w 0x5e40ff827c8e97 0x2f66177864697af 0x2c7a5e3c18d178d 0x21cc2f34bdb8a5a) (w 0xd0c3d148738c8e 0x2f7e186806097bb 0xf6a5ebc26517ad 0x24443bf4be194fe)) (q (w 0x2f861528be097c7 0x1fb2524c2f31491 0x2b944b889b916ba 0xa9451d8a7f0f62) (w 0x2f8c3be4ae595fe 0x1a5c1a2880c96bb 0x25c41d389b6901b 0xa941ed4be3854a))))) (q (q (q (q (w 0x213e3cc884e97cb 0x213a527c267149d 0xa943db4be789a2 0x163c29f8a1a97d3) (w 0x293a29fc5cf0ba2 0x163613385350b1a 0x163e4458b250b1d 0x62410284e31385)) (q (w 0x9c1e789029387 0x7760ee82089207 0x286e0ba8aed04f9 0x2542592c1f104f9) (w 0x21da3ddc1f70f76 0x13445d5487789a2 0x2c4165804292a3 0x80c5e94043815a))) (q (q (w 0x120e2418b548163 0x2dba518c4811461 0x13745e34b5588f2 0x16360c6858c96df) (w 0x148259fc18b167d 0x11f449c45218bb6 0x2ab62ef8aac9273 0x21da154c4790551)) (q (w 0x63459544798bbe 0x2c761d18b1c90ef 0x1652595c28716e9 0x5a40a645958bc2) (w 0x24e62f08938829b 0x2872240c48115a1 0x176c36f4a1d858e 0xa4623e82908dbf)))) (q (q (q (w 0x2c4a23ec1291261 0x24c63fd85cf13e6 0x1cea568c51b0ecd 0x7dc3884b13967a) (w 0x105a388c1c30eee 0x1cc23bbc4a9122a 0x114447847318252 0x129c3da89e2967b)) (q (w 0x279a5d5c8c116eb 0x1dda5e3c4a50816 0x120a545c4a91516 0x23e45454bd3868e) (w 0xd4e1a3835291f3 0x20aa545c455094d 0x2ae439c45458a8a 0x12ec00a82969573))) (q (q (w 0x2c7658e839697d7 0x2b922bcc579052d 0x28ec3568be1035e 0xd4e0fb8352835f) (w 0x1c2439983471799 0x2b96493873d1676 0x2c825e6c9b90515 0x1f1c39e4b218886)) (q (w 0x2fb63f885d097c3 0x1c6439381690e11 0x2fbe51a873682d3 0x120a592c22d1649) (w 0x22c2f34bf18686 0x2fce0998a528bcf 0xa2a2e9c5190ba5 0x4623f9c29b0fe6)))))) (q (q (q (q (q (w 0x63a5fac0d302e6 0x5cc0ae4bf7806e 0x4742f9811897f3 0x26fe1ef89be8be7) (w 0x21da37ac6f50515 0x21de5ed887d03ae 0xccc142830f11a1 0x75c5ed4bfb8e0e)) (q (w 0xb14157487d90fa 0x2ffe433833297fb 0x300639e84810e65 0x2d8232cc3870cb1) (w 0x257c5484b6186c2 0x5b4537828b090e 0x2bde57b8736890f 0x11da601c1511215))) (q (q (w 0x16419c44778012 0x5b43f884a2980b 0x207444e896e980f 0x5b43fb8a4316e6) (w 0xe5240ec00b0fbe 0xdf44ac4b7388a2 0x25843e0859b051a 0x1bdc3c586fd0f26)) (q (w 0x134425685d50de2 0x238e471842c92b3 0x302639f86c30e75 0xf3446a8a2f1361) (w 0x14fa605c16d08aa 0x267c2a1818d03c2 0x5b422a891b0716 0x25664ac898e8a7f)))) (q (q (q (w 0x10b2606c3d1086d 0x12b44914c0f85d6 0x146c2a886c70d66 0xdf43e04c118baa) (w 0xb54363842d0dfa 0x13442bb8c110aa2 0x304639e851b0baa 0x15dc3e088610f2d)) (q (w 0x5b41ef83ff0e82 0x25662bb895890c3 0x17542de87d70f81 0x30561fe8a569827) (w 0x5b45238139180d 0x28f4366894a980f 0x1b0c3cb82d50dd2 0x134428d85d507be))) (q (q (w 0x19ae33587a49297 0x6340f0888b1215 0x150a3d2c4551362 0x11544d887a51472) (w 0x278a2a1c16d1486 0xdd23d2c289061e 0x2d9c4f4488b943a 0x1f542538a3d1182)) (q (w 0x1f7c0b6835d0dda 0xfdc1fe86f48ddb 0x1a5237ac35d07fe 0x2fec14d88d10632) (w 0x230654485668d2b 0x324f4c2c3055d 0x2b9439f4a3994f6 0x20de1e588369513))))) (q (q (q (q (w 0x10b2572cc0f1235 0x26c2607c91b05ea 0x305e1ff88d5062a 0x93a60cc38b0271) (w 0x159c187842f0246 0x18bc2fd87c703e2 0x70c267859b0dd6 0x6142ea8029124e)) (q (w 0x1d042bb84a307be 0x5b425387f712ba 0x235442e837d1386 0x167c37086fd0e7a) (w 0x1c6411b87430aee 0x25743a085d50802 0x5b425183df0fee 0x257425188d513e6))) (q (q (w 0x270e25987f702da 0x34098825b0e4d 0x20dc15588cf15ca 0x16fc46a83fd0f62) (w 0x8dc2cf86e30ffa 0x1fdc0b684010e32 0x1cfc39e851b07be 0x233e3a085770baa)) (q (w 0x1d0a455c4cf1155 0x20dc51748cf919e 0x12cc4e188cf133e 0x128c46a83fd07ee) (w 0x20de3fb816d12ba 0x15b4255869314fd 0x15dc2cf86e10dfa 0x230c3a1837d0796)))) (q (q (q (w 0xf7c2ea883714aa 0x8dc46a83fd07ee 0x1d0425184010e32 0x20de3fb816d12ba) (w 0x1f041be868b0859 0x15dc2cf86e10dfa 0xf7c2ea89f30e86 0x1c6411b88d507fa)) (q (w 0x25743a084a30802 0x1cec39e87f702da 0xc8c1ce82968d17 0x256443086c3056a) (w 0x235417e83b51822 0x1e2c25d8961002a 0x8dc1ef887b0dc2 0x1fdc0b684010e32))) (q (q (w 0xa5e39e84ad09a2 0x1f0419282b50af1 0x14641be85010aa2 0x1d0c605899f1586) (w 0x12ec1468015052e 0x1acc37e86cd12c2 0x21ec37086e90f16 0x12b4345873f09a2)) (q (w 0xf7c1da85d50e7a 0x8dc46a82fd07ee 0x1d0425184010e32 0x1cec3fb816d12ba) (w 0x1bf442e4015906e 0x1cfc43d86e1052f 0x230c349874306fa 0x1cec258801514aa)))))))) (q (q (q (q (q (q (q (w 0x235438c8237106e 0xf7c20083f707fa 0x5b44ae87410946 0x21243a140158fee) (w 0x8dc21689b106fa 0x1d0438c87b5062a 0xffc20083f711aa 0x1fdc0b685d507be)) (q (w 0xbf64c0891a856b 0xd9447885b31511 0x5b43fb82fd0716 0x267c4af853e8647) (w 0x20f4125432582da 0x48c2ba82510ae2 0x257c2198ad90ba2 0x5b44e2828b0616))) (q (q (w 0x10cc1288b78873b 0xed6142830b090e 0x2ce406f822d044d 0x17ec1da828b0f92) (w 0x12b42b986d90c7e 0x1d0c192839d0e76 0x12cc39e82b50646 0xbf41c588f106fa)) (q (w 0xbf600a816d0fee 0x2aea15ac2b50029 0xf5c191c431181e 0xd8c478838b129a) (w 0xc8a192c7f702da 0x5b44a683d71186 0x2c143e243238fee 0xe760b6830b12be)))) (q (q (q (w 0xed611b81830e31 0x1bbc3e4448782da 0xe7442e828b0db2 0x12943a084870aee) (w 0xad4191838b06fa 0x5b400a87f705fa 0x16c0be81348a7f 0xc2c4af88bd0a26)) (q (w 0xe2c1b2853f1116 0x129419283230722 0x543fb816d056a 0x2e4215ac5b305fa) (w 0x6940fc84d10af6 0x15542a885710ae6 0x18ec31b86cd10be 0x14643e480df044e))) (q (q (w 0x1d044cf8a55090e 0x129427e833d0baa 0xd9438487f7182e 0x22041ce41a582da) (w 0x21c20fcc16d12be 0x16a411682270aea 0x1f241648b3901be 0x1cfc0d281f90516)) (q (w 0xc8c1c5837d064a 0x5415a8743182e 0x563fb82fd02da 0x21d20d2c2e311a9) (w 0x5b20fcc16d076a 0xf2c19941a5834a 0x128c00a81a5085a 0x7e439a41a582da))))) (q (q (q (q (w 0x1d043a184a703f3 0x5b400a8a4311b6 0x1f945d742b5834a 0x89c2ba86370b9e) (w 0x1c4c38c8237076e 0x249421881230e6a 0x290c46d82b50e82 0xbf600a81a502da)) (q (w 0x20b419c80a71035 0xe5420b80090582 0x150c25382fd0746 0x290c49288db056a) (w 0x128c0b68015034a 0x23540b640a782da 0x29c1a888e3034b 0x29c60c801502da))) (q (q (w 0x1d0a15ac01502da 0x252c39d42fd8aee 0xe8c216832f14fe 0x29c09c835d0e7e) (w 0xbf43a1801502da 0xad439e84b30e82 0xc960fc84a48647 0x1d043a1816d0646)) (q (w 0x28fc1924323856a 0xad40b680a70272 0x1d0c3a08323002a 0x1b1c35988968647) (w 0xcbc26184cf0aa2 0xcf42ea842d05aa 0x5b41ae873f0a36 0xe3c44e8996864b)))) (q (q (q (w 0x2a5c3a18139064a 0x1cf425983231152 0x540b680a7056a 0x1c9c2fd8952864b) (w 0x2084491817d0d7a 0x48c16a873d02da 0xd7439f8431085a 0x5445480a70e86)) (q (w 0xc9439d816d0646 0xe3c44e88ea873b 0xd741ab8325073a 0x540538a970272) (w 0xc960b68323056a 0x22a41928a51132d 0x29c09c8323152e 0x5b2191c01502da))) (q (q (w 0x250c38c432582fa 0xecc2ba83b7046e 0x1cd419281350186 0x150c3f587410272) (w 0xad419180a706ba 0xe9c218801502da 0x4e41a8881d12de 0xad419180a706ba)) (q (w 0x15ca061c01502da 0x21b4255824b107a 0x9440a88123026a 0x2abc219837d0b9e) (w 0x2d9c3d78a5102a3 0xd742a187eb0186 0x5405382b50272 0x1eba061c16d0646)))))) (q (q (q (q (q (w 0x26542c28b6702a2 0x4e419180c31152 0xd741ab8351056a 0x560b68015014e) (w 0x1c0c18789db0acd 0x29e3f686ad17d2 0x1bf405380670e75 0x1c6411b859f0dc2)) (q (w 0x22bc1ef840107ee 0x2bdc3ef816d0baa 0x5439e87410aee 0x19ac60440c38966) (w 0x12b439f857715ee 0x30c0d78b930e76 0x1d0457b87df02da 0x30e25980150e7a))) (q (q (w 0x154436386fd00cd 0x6bc28d873b09a2 0x30c19e835d0e7e 0x5b42ea873d0966) (w 0x1d042bb8af70fbe 0xb9446a40c3802a 0x234429788d482a3 0x22bc1fe81510fda)) (q (w 0x5443d98a38856b 0xc8e0b687ed05e6 0xa343c58199103d 0x5443cb83330dc2) (w 0x2bdc3ef816d07be 0x1cfc191873b0946 0x2bdc3ef816d056a 0x1d0c06187410aee)))) (q (q (q (w 0x6943ef4151802a 0x7c0c180ee834b 0xa941ed8a7b02da 0x260a15ac7df15ee) (w 0x241c2658719099e 0xa942ea800d0856 0x6943ef8af714f6 0x22ec15a84a4864b)) (q (w 0x1bf4370832505e6 0x25c4255837d0ada 0x1d043ef816d035e 0xad600a81a515ee) (w 0x1ba43668b3b0aad 0x175425284870b3a 0xad439d84d1034a 0x30c19e835f06a2))) (q (q (w 0x1cfc3a087430aee 0x2bdc0b6815106ba 0x41c07740c3802a 0x1ab41ed85ad004a) (w 0x2bdc1528be314f6 0x41e3ef816d07fe 0x16c4116819903b1 0x37c14686a7099e)) (q (w 0x12b41d388b507a6 0x146c083873b11d6 0x1d0c2ea873d0966 0x1cfc1a8833d143a) (w 0x5b43ef83ff0272 0x2f8c4cb415195ee 0x2bdc3ef816d07fe 0xf4c19788ee834b))))) (q (q (q (q (w 0x69425888eb074e 0x1294457813902a2 0x30c1ff895d143a 0x5457b87df02da) (w 0x12cc05381ae8187 0x54637a816c814f 0x1c1c199830f1361 0x1b843c58961051a)) (q (w 0x12b40a8873f10f6 0xfdc24380a70e76 0x1f7c25184a707be 0x1cf40b680c315ee) (w 0x5b44ae80150e82 0x2582053c0150fbe 0x1674370878b0f12 0x17544b78575074e))) (q (q (w 0x23543f584870272 0x1cf425680c306a2 0x1f7c0d7873b09a2 0xd7439f87410966) (w 0x5457b816d014e 0x5440838c0682a3 0xd5c1a888d50fd6 0x1f7c25980a706ba)) (q (w 0x540b680c315ee 0xfdc1fe8a54814f 0x5b44ae84a3020f 0x76613985ce82a3) (w 0x54460b87eb17c6 0x5b406187df014e 0x92215ac01515ee 0x1e4c2ce85751106)))) (q (q (q (w 0x154436886cb0bf6 0x143428b8519037a 0x1fac243833d0baa 0x1cec26884b1182e) (w 0xd7439f8741056a 0x1f7c06180a702a2 0xad600a8af702da 0xcbc1e983a703b1)) (q (w 0x305c3f58139056a 0x30c3ef80a702a2 0xad600a8af702da 0x1fac15a81a5180d) (w 0x5441ae8357182e 0x1f7c57b80c3014e 0x1cd200ac16d002a 0xb9c51c40a78e26))) (q (q (w 0x28e2061c7ed0e06 0x5463d987ed05e6 0x139428d8c130e75 0x16c439f837d0aea) (w 0x1d045098a0b0b5a 0x10e40b684a9090e 0x6961168743002a 0x1e4c11488ab0b39)) (q (w 0x37c37c86f70c7e 0xa8439f83db131e 0x10e40b685d513de 0x1d0c2bb873d002a) (w 0x11543ab8830856b 0x5b400a845311aa 0x1b84539859c861f 0xc3c1be87c10dfa))))))) (q (q (q (q (q (q (w 0x10e42ea89590e7e 0x11543a1857708a6 0x1cf439d801502da 0x11441458455056a) (w 0x5b400a845311aa 0x304c2ba8996861f 0x1d5c28d873b06fa 0x284c10d873f09ca)) (q (w 0x10e4254830f0e82 0x1cf40d284b30e86 0x114c46a84510516 0x69600a816d08aa) (w 0x16c421384e51581 0x121c3a08a131416 0xa2c46a84550952 0x5b400a845108a6))) (q (q (w 0x66a187c22d034a 0x132c16988290036 0x25ec2ce401b89c2 0x1bf431f86e10452) (w 0x151c255856d0db2 0xdf421380df0036 0x175415083d307b6 0x209a00dc16d08aa)) (q (w 0x25343ab832584f2 0xa5c378438f87a6 0x109c28685190b7a 0x10e42ea838f06fa) (w 0x1d0c2bb801b0952 0x2354228828b08aa 0xa5e00a816d08a6 0x109c1ee80df044d)))) (q (q (q (w 0x5422984550a8e 0x1674375863f02da 0x12c414b873f09a2 0x23542ea801b0e76) (w 0x69422884530516 0x11543a18577061e 0x151a00dc01502da 0x13943ab84b1084e)) (q (w 0x6c3a08a130436 0x114c14588d508aa 0x6940b6801508a2 0x696543828a8037) (w 0xa5e0b68b170029 0xa5c22884530349 0x6e0b680150036 0x63440c8b0d04f9))) (q (q (w 0x1c6406081210316 0x127c22b822d046e 0x114c14582cb0936 0xad20d2c16d08a2) (w 0x12ac32842978966 0xa5c26585470322 0x15dc1e9837d002a 0x151c39e42978e86)) (q (w 0xa5c39d84b112b2 0x1d041c88427034a 0x1f2450e83d301be 0x11543a1849b0872) (w 0xafc16488f10e7e 0x5422884530516 0x1cfa00dc01b02da 0x64428d86490dda))))) (q (q (q (q (w 0x18fc3fe82290b7a 0x1cf42cf86eb0dc6 0x1c640538909046e 0xf7c24e89250582) (w 0x11543a184390baa 0x114c14587f70fd2 0x6c0b6801508a2 0x5b422b8726834b)) (q (w 0x7e43ea4297802a 0xbf40d287430fee 0x6c00a816d08aa 0x1fa424384a883f3) (w 0x5b400d87f7002a 0x1b8c28d89b2856b 0x134451b859d0e7a 0x10e42ea873b0962))) (q (q (w 0x115417e87430fee 0x6c39f801502da 0x146c2678850861f 0x2424259873d0986) (w 0x1cfc15a830f053a 0x175417e81a503f2 0x1fa422a87430872 0x1144229828b0fee)) (q (w 0x69600d816d002a 0x13dc16a88211245 0x284c39f84f10e86 0x242439e84e50e76) (w 0x236c22a821b0586 0x114c14581a50e82 0x1fdc00a87e908a2 0x2a920fcc01b02da)))) (q (q (q (w 0x17540fc86b30de2 0x1cf428d82970872 0x1fa410d82c31212 0x236c509873f0fee) (w 0x114c14581a50e82 0x115400d874308a2 0x1c0a00dc01502da 0xd7434a87ed061a)) (q (w 0x2bdc3ef801502da 0x256439d41a58036 0x12cc0d2873f035e 0x1d0c3a084390e7a) (w 0x1f7c57b8c150fe2 0x69600d816d002a 0xc3418c87ed11a1 0x16f447a86f883f3))) (q (q (w 0x1cec46880df0a32 0x24540a883dd090e 0x7e414588d5074a 0x1f7c21c85d506ba) (w 0x543f887430aee 0x6c57b874102da 0x1fc4186854683f3 0x169214bc16d002a)) (q (w 0xa340b68915090e 0xe941ee83d301be 0x134414b828b11aa 0x54191873b0962) (w 0x6940fc873f0e82 0x5b43ef8af7182a 0xcbc56042978036 0x4e41d283d312e2)))))) (q (q (q (q (q (w 0x6940fc82970936 0x540b68c150fe2 0x69600d8af70fbe 0x12e4354885f00cd) (w 0x15d41d789b7051a 0x133c256822d0b5a 0x1f7c0d283ff1016 0x5b400a801b0fe2)) (q (w 0xc641de81ec80cf 0xe9419b828b00f6 0x8a406f83d711ba 0x12ec357862f0c7e) (w 0xffc57b80150332 0x6c3ef816d034a 0x1cf439d84ad00ce 0x543f8880b099e))) (q (q (w 0x5b41ff87b30186 0x6c3ef8af7034a 0x7e659788ea80cf 0x30c00a87f100ce) (w 0x6940b683ff0f66 0x19e00d87df15ee 0xa2c18683190a19 0x230428840c3875e)) (q (w 0xa5e1868319066e 0xf4c06f828d0b49 0xa5c14583a507ae 0x12a406185ad045a) (w 0x544258873b0f66 0x202c2678af700ce 0x1fc43ef81a507fe 0x7e40b680150036)))) (q (q (q (w 0x543f8806702a2 0x6c3ef83ff15ee 0x2bdc52b816d034a 0x1f7c0b681a507fe) (w 0x25c447540678036 0xd5c09c83a5075e 0x6941ff806706ba 0x5400d87df15ee)) (q (w 0x20c1a9401582da 0x19e28d85048037 0x137c26281a91505 0xd445b44151968e) (w 0x346068821482db 0x1dfa0d2c97d10b9 0x1d8a0fcc5df0bb2 0x7c1ed42158e62))) (q (q (w 0x176c3be40238046 0x2f5439c42978bb2 0x20c4068494856b 0x7ba17ec015068a) (w 0xc3e00a81990c56 0x159c2768531031d 0xc4c35043238ad2 0xd4e53a873e865f)) (q (w 0x1e021c7c17d171d 0x2b443b441f983f2 0xed628d8b9c873b 0x12a21dbc36b0951) (w 0x241a0c0c36b0302 0x3ac08d42a38546 0x14b44e343bd81a6 0x1ccc1a1873e8797))))) (q (q (q (q (w 0x1d842ef875e87bb 0x1d042ef873e882f 0xede0c283b688a3 0x1fc2243ca350495) (w 0xa5c0fc44c387fa 0xa5e1ce876c83f3 0x13c61d283ab12ad 0x1aaa27bc1990ee1)) (q (w 0x273c39e453f802a 0x255c2788ad68a87 0x151e456874e89e3 0x15b6590886b0d3d) (w 0x15c626d8b2d1371 0x125a1e1c0150785 0x542494497802a 0x108e00a84228927))) (q (q (w 0x107a210c0150841 0x5424a441f802a 0x124600a8490892b 0xf221e3c015078d) (w 0x541e243c9802a 0x109600a8424878b 0xcaa194c0150651 0x54193432b802a)) (q (w 0xcb600a832c864f 0x24122bcc0151225 0x5448845a5802a 0x175600a89468b7b) (w 0x1e62315c0151291 0x543cf463b802a 0x187e00a861e8c93 0x24ea328c0150e01)))) (q (q (q (w 0x54382466b802a 0x175e00a85d68d17 0x268a34ac01513a5 0x544e646a1802a) (w 0x1aa600a89448d4f 0x272a344c0150d11 0x5434c46ab802a 0x1abe00a89f68d33)) (q (w 0x2a82359c0150f45 0x544ba46bd802a 0x1b2e00a87aa8d87 0x1e82368c015143d) (w 0x543d646e3802a 0x37600a80dc8dd3 0x1bfa375c0150fb9 0x5437946ed802a))) (q (q (w 0x1bce00a879c8ddf 0x239237cc0151509 0x5435846fd802a 0x1bfe00a8b4c8d63) (w 0x2292050c0150141 0x5436f4701802a 0x165600a85948dbf 0x201a381c0151701)) (q (w 0x543fc4705802a 0xbfe00a82fe8e63 0x2d723b8c01517cd 0x543dd4781802a) (w 0x1e2e00a884e8f13 0x2f723ccc0151279 0x544a8479d802a 0x1e7e46f84f0802b)))))))))) (w 0x13b41218a9d1599 0x3d0c4dd0316 0x0 0x0))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,218254266155014),(10,4722911480553876881456),(13,563012083009576977),(16,127008760782983),(17,118761685377159),(20,127558852821160),(29,954875282531164297),(33,435805674616520401644369838214),(41,111611974123661),(50,370240508544743051130977787889309098033158),(51,13356005721448724906026),(64,673463562802440916150167601159),(70,1040445877024596103),(72,13825605775),(73,14362542231),(80,63145347830456800377835441619514777626),(81,8265069165717538734161),(83,14362542103),(88,12081045649),(95,15975249677297043800083),(96,534854176828936409132123234440),(97,1103511116490449096),(104,126034796609696959603908633),(109,544757697290793403921059741836),(110,12987232991552560046177),(120,13577312604388663763017),(121,12987070831177098764368),(131,9335169523212338536663),(155,14631010459),(156,123709286916303),(166,5760432126539666074735619711574022),(167,138555110105305),(168,9298280541963685781730),(180,85772108693537),(181,85772108308513),(182,8302025740000177684633),(192,1013428676904296593),(195,222104838832168),(202,1612355193965133865),(209,63145794036037720617211347521329856569),(210,13651581526869948735609),(215,9150666051479267893455),(216,139104932995244),(226,1630361895557480459),(233,63140926257732844179407098236942032968),(236,139104597278881),(238,1080994214576455824),(239,544755278406032920444406988938),(252,138555110064257),(266,1135026963334791195),(269,1135044010866049236),(309,1139539913106366621),(321,220457719136328),(328,67797402372312750923445173886997069834),(331,9298240005718076661856),(337,968386083560824967),(340,106390084321065885076029457),(344,71032878391039350506381512),(346,123155504037921),(363,27506161805062804009533446),(365,127007620407462),(368,76473450484245341574242449),(379,8707921672962785788108),(380,70730278001254219290099916),(382,38689205310393034637312017),(383,4722803382066446860314),(386,1058466873409249419),(387,14631002247),(391,70375656734734),(401,9187564045424129376432),(402,72846340956976084891738246),(403,1504246261309063238),(404,1504246261309063182),(405,1504246261309030414),(406,1504245711217672206),(407,132505983885488),(425,131957099831405),(428,1121528814205788361),(434,123709286916241),(438,1085494517279621265),(443,1080987069898670224),(444,113809252556943),(454,7969961829221534875782),(455,136904298856605),(457,119861331779735),(462,8855491120847081283680),(463,916113110199285472259144515624),(474,13356005721448725045327),(475,123709555286161),(478,65289927079803932852248712),(480,166033436753934),(481,1540279456911474758),(482,1540279456911474710),(483,1540279456911376406),(484,1540278906820018198),(485,1139543212648112304),(494,131955220553809),(506,36271058496239748084465688),(518,75263491412736369298186390),(523,1117024663614005338),(527,1558296054712647754),(528,1558296054712647706),(529,1558296054712582170),(530,1558295504352788506),(532,14832787611),(533,972895730300936330),(538,990912328102002771),(546,1837537373954220104),(551,37480131907821365445066780),(552,16644964481),(557,66196547657538609962229900),(562,9187564039927443488925),(571,981902926334255239),(572,13577348635934461796369),(573,12322888965331752706065),(574,38689205305894383349137437),(575,1540281106246066198),(576,12765628834750780792858),(577,12322888959833724805134),(579,172633795289148),(584,12987084341976316444752),(585,12987084341976316444704),(586,12987084341976316379168),(587,12987084341976047943712),(588,986403230916870298),(606,1612345848116207695),(607,540493535117107256),(609,1139534415615697111),(619,139104597278877),(620,37783396483989687744757812),(621,123709890822301),(622,16980582641),(627,136904701575337),(632,69521389070625237620080840),(633,9150666052579047956630),(635,131956831289383),(639,8486515704233438339277),(650,1062978720112394410),(655,114852675792886373519163437),(656,13577366650333038387277),(657,37783101318056363772248104),(659,3911169165215450349574),(660,61147003124512628533347499552801423432),(667,127008761233542),(671,576511335945879578),(673,128657490829387),(674,623996742093032377854448730280),(675,1135043459364593742),(686,130307833077937),(689,9298244509318241558704),(690,968388282986668167),(694,68727597654045),(696,8523409193480637571229),(700,576514084792107040),(704,37783396502006285545832488),(710,139104865837229),(711,1117027412192166038),(712,138554908500148),(714,7708187196958688130282974519984208),(722,12987016787981636993041),(731,1666400588919488573),(734,68727597629496),(745,1139544860908814445),(746,8590393366),(747,3473536),(754,213856219643910),(755,8671005660219421368459),(756,216055242899462),(757,15827675724707367387155),(758,222652312666118),(759,224851335921670),(760,224853617901608),(761,455612715245090992391564951686),(762,3449143),(763,1918659564042247618570),(764,23018799126),(765,3547451),(766,16913465461),(770,3514641),(771,213308745809960),(772,216057524879400),(773,3318039),(774,3514649),(776,3318043),(777,3514653),(780,3318049),(781,218256548134952),(782,216059672625224),(783,3539072),(784,122115158916685927587086376),(785,27985346642),(786,481918148698914830),(789,70376865062937),(791,3547439),(793,3187015),(794,981902930159517831),(796,26391097950230),(797,3383424),(799,3547447),(800,4427475311459307946008),(803,129207784521866),(804,576527280542253112),(806,13577871061738244931632),(808,3440768),(810,129757607059595),(811,3219787),(812,3210107309380807507974),(813,218258695880776),(814,3318091),(815,222656742391880),(816,563003285842886688),(817,224306009833544),(818,3394610784961162330134),(820,32039633624114613744893962),(821,3408000),(822,100949254004974105169363023),(823,139104596238397),(824,3023183),(825,2941263),(826,3481935),(827,3514703),(829,1589820702147141654),(830,2842967),(831,3449175),(833,3514711),(835,129206173704365),(836,4722929492202801938461),(837,3506304),(839,3514715),(841,1085496717980950733),(842,827043686533867342118183862342),(844,4612172460518826835997),(846,3514721),(847,172631714914333),(848,827042477460455760500823244872),(851,123624987840968476690931730),(852,8590278682),(853,1504253408134668358),(854,1040455773166624934),(855,6774587278111916776881606179225670),(856,544988887400448032),(857,576514084523606048),(858,2973999),(859,75264192533092268442435606),(860,3481963),(861,2974031),(862,1558296054712647709),(865,563012083009781840),(866,12987016787981905813536),(868,986402131404865678),(869,576519583088295974),(870,3481969),(871,1040449725651321031),(872,70376529608786),(873,936862532081139847),(874,522474188200869930),(875,63778923044967),(878,1139543212648169648),(879,563012083009585200),(881,576514084792041504),(882,1040455773166624902),(883,3449191),(884,544999334170386520),(885,2951834876849242325006),(886,576529479565672540),(887,68727597662268),(889,8590426138),(890,76473450457220447221768399),(892,3394610777814605316122),(893,508960090381549647),(894,544988887132012576),(895,28455182449),(896,8590811196),(897,4722803382066648186909),(898,70371965747238),(899,8634058125577939419334),(901,1080977169931051089),(904,1080992563093446699),(905,10201260055),(909,1117015867252736089),(911,9298212923638247186507),(916,1135030266030686301),(920,70375656783886),(932,126457662259239),(933,7707939643711617773674649356976188),(938,83571004678233),(939,8597218685024632193230),(940,9298172442926029996188),(951,1360215745761771534),(952,4722911480553876947000),(955,74961702814824861019668632),(960,9298276037806114144312),(961,100949475365906288218857546),(962,14832836817),(963,113813011112078),(964,576522881690361873),(965,576527279736946744),(966,170977279655950),(967,2941231),(968,94017909022854),(969,3449209),(970,119311441690777),(971,13872496542763753201752),(972,4722929486155286315037),(973,3088695),(974,4722875442959758254112),(975,69521536658088626178605256),(976,16712081577),(978,1067474072664457421),(979,131951059804241),(980,3481959),(983,1058466873409683663),(984,9150666051479267770566),(985,972895730972352647),(986,119311240405195),(987,977397681265098894),(988,24832008290),(990,116562259992721),(991,166033168400426),(993,1040450275608043655),(995,166033436835854),(996,118211527385238),(997,72543814313632103021019278),(998,1139543212648366288),(999,9335043381186522202252),(1000,1139534415481012378),(1001,1121523864993988761),(1002,1085491219751624864),(1003,3121523),(1004,12684861564),(1005,1085491219751575712),(1008,2892123),(1009,2842939),(1010,3416379),(1011,3099395317540793450536),(1012,1013431426891784399),(1013,1139534415280070816),(1014,1040449725382910154),(1015,1139534414675706009),(1016,139103322218696),(1017,76472638732920062094139546),(1018,544755279439118145865691332752),(1021,139103053766856),(1022,3416445),(1023,1121530462063755417),(1024,213310893555784),(1025,990912328437547147),(1026,990912324880752787),(1028,32987899183126),(1031,1139543211977187537),(1032,3416411),(1033,16912490617),(1034,16644833409),(1035,1139543210634641553),(1036,121508719665298),(1037,936862535235272838),(1039,13208413754460270542886),(1040,15704318051),(1041,1053965465020031072),(1042,66196252509633430609363084),(1045,9150670557827942449320),(1046,132505715417264),(1047,72543814295617704243101838),(1049,1135039063399211180),(1050,1080987070167130256),(1052,1139531116342476954),(1053,3449203),(1055,6494024117452704669832),(1056,8080646800016091431062),(1057,1711436585998450748),(1058,986405979695562898),(1059,986406530055766216),(1061,126458870366247),(1062,1085481323139809415),(1064,316950433453554850310979813432),(1065,30789144461326),(1066,1139531116543705242),(1067,6383294111765882896523),(1068,1918659564040838266886),(1069,1693419988130209817),(1070,203418040737874),(1071,3416435),(1073,132502963167313),(1074,1139547609419391129),(1075,132505379938511),(1076,196819494387782),(1078,129207784136843),(1079,1058466322848465038),(1081,8671005666816961405130),(1083,1139547061341741282),(1084,172631714603050),(1086,1139543212648317117),(1087,1013428677307007133),(1090,139102985822269),(1091,1139544862318485724),(1092,1139531116342493384),(1093,76171514195249168723312784),(1094,7933045819780329840787),(1095,1139547610023583904),(1096,139102986403957),(1097,139100838338653),(1098,139104060407989),(1100,3416427),(1101,59380809392184),(1102,134704537428114),(1103,9335092956520846581959),(1104,139102986403949),(1105,9187491979584358441120),(1107,1085497268072218825),(1111,1085491220020134095),(1112,1058466323049865370),(1113,1013424279059169433),(1115,1013428127551529110),(1116,13577938607485915627568),(1118,1058469622188712090),(1119,114363102093451),(1121,1058469622188753101),(1122,1540284404713799705),(1123,121510599164104),(1124,129207784546474),(1125,968388282987135177),(1126,118211594494102),(1128,9150670557827942711496),(1129,139102785249468),(1130,123709622509772),(1131,9664323599),(1132,9150666053128870895814),(1133,136904298930380),(1134,121510196502728),(1135,123709890977992),(1136,113643749955257344492765209),(1139,136903694680169),(1140,121510666330258),(1141,9187577558973267247304),(1142,1914089222441615402),(1144,132506252378321),(1145,128107333427404),(1147,123709555318944),(1148,5030617005654120920731282910216344),(1149,136905573728361),(1150,123709823721632),(1151,139104060383445),(1152,990912329109119178),(1153,119310837670039),(1156,1058466322915647686),(1157,1139544861244612796),(1158,136905573990569),(1159,123709823754385),(1162,123709354016928),(1163,563003285842837578),(1164,139104597278893),(1165,8634067138824709456076),(1166,8855450584058294812829),(1167,1135037413930541228),(1168,132506990739625),(1169,13356005721448725102666),(1170,123709622419609),(1171,13825605647),(1172,9298244509318241820880),(1173,515043509127709532471063355532),(1174,1040449725517127830),(1175,12765709902292852490266),(1176,76473708761173775380611253),(1177,1139539913509396685),(1178,1121516168412782793),(1179,13577312604388730871887),(1180,12987052816778052313120),(1183,9335151511563212128465),(1184,55616491349509745386070151),(1185,139103322103961),(1190,118761685926023),(1191,114363102478471),(1194,8892389113150192607367),(1195,8486475169637500305608),(1197,75264635363109005894017224),(1199,130307229155533),(1201,1121523866068074712),(1202,1121530463808970968),(1203,8671005660219488985293),(1204,75264118786712700272099528),(1205,8670983144970466771151),(1206,132506990280809),(1207,9335151511563212128460),(1208,1040450275608510671),(1209,1121528814205984976),(1211,123708816728209),(1212,127558852591655),(1215,120960976576539),(1218,123709823844509),(1219,62871706577752443885592712),(1220,76171182131347190535807180),(1221,13577366650333306880080),(1222,12322934001327489499150),(1224,76473450479738995181469900),(1225,111225787599529900205940815),(1226,76473745650166570851860680),(1227,136905573990561),(1228,1121515068766970017),(1229,118761685434451),(1230,1139543212648267957),(1232,1062978719844114637),(1234,139104060407965),(1235,139102986149997),(1236,1139543212648169617),(1237,139103053611165),(1238,1085495617529675945),(1239,24832139346),(1242,76471494575357100204613680),(1243,981903480452710598),(1244,1040451375187288265),(1245,1085494518957662409),(1246,24832139380),(1247,118211593576471),(1248,111829918436415938360606760),(1251,132506990485680),(1252,132506722107537),(1256,103915392925853),(1258,1630361895557636173),(1259,1085470876638642321),(1260,1040450275608510665),(1261,11879637135),(1262,127008761258150),(1263,1040450275608019079),(1264,9335137988668561154249),(1265,990912328907784394),(1266,1058469622188785869),(1267,1085491220020101280),(1268,1049465170840576134),(1269,1085491220020125856),(1270,119861197545673),(1271,9298244509318174744777),(1272,9335137998014946812064),(1273,1139547061341618381),(1274,121510733349021),(1276,1139544862318362829),(1277,1121523315238314134),(1278,1666468763673501778),(1279,136905572950073),(1280,120960977551443),(1281,9187564032779745624237),(1282,136903762043084),(1283,11544125595),(1284,1121523315976560841),(1286,136903761952921),(1287,65289410570967669760229511),(1288,9298280541963484373208),(1289,1135044011470029001),(1290,9187564045425740357849),(1291,9335110968169972957372),(1292,136904768684185),(1293,828759099734991001),(1294,138555176919241),(1296,138554908508349),(1297,203417436512343),(1298,76170628652458287555674268),(1299,1085496718249402573),(1300,1121520016703463627),(1301,1085495068646342832),(1302,132502963200081),(1303,130306826453197),(1304,12322906976431257542726),(1305,53199119357155448965939336),(1306,10469728283),(1307,76171182131347190535864527),(1309,1044962122311327951),(1310,8486479672687237652682),(1311,1058466323519676623),(1312,16711622828),(1313,1013430327044595917),(1314,8043753311868604825746),(1315,9335174029561080512725),(1316,1058459725174284427),(1317,134704336044232),(1318,1139547611365736648),(1319,139104597401773),(1320,1103511116020621519),(1321,986399382491603098),(1322,9335169523212338495688),(1324,1058470171206344843),(1325,1040445877025063113),(1326,11275657359),(1327,435806883542358030672054009992),(1328,76473745650166568704188588),(1329,121510599155912),(1330,113643749955257346237980728),(1331,1058460275534569670),(1332,1135028616763613340),(1333,1085485721589465289),(1334,1139543212648243404),(1335,1085491220020134100),(1336,132506990731433),(1339,972895731106119826),(1340,69823509840560302735933586),(1342,7674777890846378377350),(1343,9150666051479267909830),(1344,130306356682952),(1349,1139534415481405600),(1350,1139547610023592096),(1351,136904768684193),(1352,1139540462124204220),(1353,8892375600151817486536),(1354,3394610784961162330137),(1355,1121520016837714127),(1356,1121528813870317729),(1357,1135044010865787060),(1359,120406858768467),(1361,116009685147786),(1362,14020102025498287898653),(1363,968387729405624455),(1364,1013428677374443677),(1365,1139540463198052540),(1366,13577348635934797389872),(1367,120960977551507),(1368,8117414157133615882380),(1369,94909975115782904907792504),(1370,1040448076048335047),(1371,136355885244596),(1372,123155772473377),(1374,7969898747490334834833),(1375,1121523315976634569),(1378,103365435777184),(1379,1121528814205984944),(1380,111610900471954),(1381,203425356497012),(1382,136905372663977),(1383,1139544862318485692),(1385,136905574121644),(1386,132505379938449),(1389,1117024664621359272),(1390,199018853261410),(1391,138553095626845),(1392,1058466322915647630),(1393,1044936275129999447),(1395,1080981022584717456),(1396,134704805863570),(1397,1013428676904353929),(1398,12684951709),(1399,65289927187896921448718471),(1400,1085491218744606873),(1401,16174710961),(1402,132506252353551),(1404,1612347497450889254),(1405,1058466322848104590),(1406,896308694488260742),(1407,9150666051479267508390),(1408,1139539913106628796),(1409,918845935957803149),(1411,8302025744398761451680),(1412,1013428127618662560),(1413,900812294585450633),(1414,8301989711201145553064),(1415,65288783476248604570755208),(1416,6936804533563976482933),(1417,126457662332999),(1418,1121520016569073824),(1420,10805313552),(1421,88518270001231),(1422,72543851193611650849718416),(1423,129758144512172),(1425,13355924648408021327914),(1426,103364830896177),(1427,623996741022914030708003848340),(1428,10805714972),(1429,1121528813467541680),(1432,203425355563111),(1433,9335169514965128675508),(1434,12618117932005862875158),(1435,1139534415280013472),(1436,136903225057464),(1437,16107307057),(1438,1085491220087267537),(1439,138555177099433),(1440,16980091048),(1441,1139543212782157992),(1442,9335137981520594567344),(1443,1121528813870399656),(1444,1139547611365474472),(1445,1630433370859986986),(1447,968358042658816138),(1448,1630371792169033826),(1449,9150688561780017922200),(1450,1558298803491717149),(1451,1824026575072108616),(1452,224858248519724),(1453,1058466873409659027),(1455,1058466322915647623),(1456,1085487920612253835),(1457,1121530463808970936),(1458,1085496717511073962),(1461,9335169517714377277593),(1462,1013430876934668495),(1463,16980517037),(1464,1139534415548350624),(1465,8302030249097833373842),(1466,68010194907122953048719520),(1467,1121528813467697312),(1469,123709823328401),(1470,1747430194014388253),(1471,13872496542763753201720),(1473,1085489020795486384),(1474,20804739113),(1475,1121520017106231513),(1476,1013431426891849881),(1477,9187564039926302974112),(1478,9187491980133442781341),(1479,1121520016233332893),(1482,1085495068646301872),(1483,8670987648569691422859),(1484,21073059900),(1485,9187491979584291283128),(1486,1630362445917413455),(1487,1121520017038999712),(1488,1139534415615631505),(1489,9298276025712023183453),(1490,127558852329543),(1491,1612345298024849487),(1492,1049431081818857606),(1493,68010158004625956973117600),(1494,8265136755452319170704),(1496,1121528813870317752),(1497,1139547609419653304),(1498,120407060603014),(1499,65288783476248604570755222),(1500,1884199),(1501,70126183868681498328629382),(1502,203416228552791),(1503,222657211752454),(1504,1121528813870252141),(1505,128105185681579),(1506,196819762872423),(1507,1085491220019675289),(1508,1950190589710745614),(1509,131953543487632),(1510,8523377665534265557196),(1511,1058466322579603590),(1512,1139543212648358057),(1513,100949475365900790123339790),(1515,101166680875153),(1516,1058470171944542346),(1517,1139543212648317100),(1519,66800715464475091397607563),(1520,166041959661582),(1522,1040450275608486038),(1524,8523373161384681005198),(1525,59485062437019035034756677438475403335),(1526,1139540463197946044),(1527,14631010331),(1528,100949475365906288218857486),(1529,986399382491603083),(1530,55616380669045303061651592),(1531,810742501195522185),(1532,56825306493165181198278796),(1533,614091105900292572028834799814),(1534,1035941177348661382),(1535,1085484072322023622),(1536,12766200854575686836250),(1537,76473561115163589048770715),(1538,936862535571259531),(1542,8080642289268698595479),(1547,9335065932174034919633),(1548,8302021239699354034383)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2259379,get4 s2259379 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2259379 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf123d1c683078d 0x80450145f98bf2 0x19d419687328f57 0x2eaa340c3c70d02) (w 0x2c5451085ad07fe 0x137413882731656 0x159c3d2828a8f5b 0x127613e84a1093a)) (q (w 0x103c24e82791755 0x12a224ec40907fe 0x12f2250c2790abe 0x1cec39984830ce6) (w 0x249c19e89690e6a 0x29bc45784a3074e 0x128413e818511be 0x284c2d685b1099e))) (q (q (w 0x128626e87ad093a 0x9d459588df16ed 0x12745d8467384ee 0x127633987ad0942) (w 0x12861b1855905ed 0x1af434885fb0495 0x28d4221825b0ab3 0x1cdc3938743070a)) (q (w 0x19ce24e817d09ba 0x237453e46918e6a 0x29bc004800b09e2 0x137c1d3839711e2) (w 0x284c0c285b10b5a 0xf5c13b83ff09ba 0x13c624e869107fe 0xe4c0648999072d)))) (q (q (q (w 0xaba1c9c4f1093a 0x25341e98a131532 0xabe339873509ba 0xabc348c3ff0e69) (w 0x265a157c3930ce6 0xcdc51482fb0186 0x2534077800b011e 0xe4c27881850306)) (q (w 0x12c424e817d14d2 0xabc1ae88af1422 0x1a44339873509ba 0x7c23b40c38ce6) (w 0xbee22a89ec855f 0x12a21c9c4570ae1 0xc242aa44779706 0xd2434b86c7092a))) (q (q (w 0x16b42758a4a8613 0x10f424a43498b62 0x14c456344eb867e 0x1a2c34e849089e3) (w 0x482298c5e107ca 0x2d22b8c15f0f0a 0x2dc2339c11b0f0a 0x44405a469188d6)) (q (w 0x14cc28947ad82be 0x1f060e186a88f77 0x24223ddc2e50f75 0xf5a163c2c70582) (w 0xe1429f47c591d2 0x14b41e58bec8fbb 0x16b410b85ce8fbf 0x6c43a047f78b0e))))) (q (q (q (q (w 0x137c50a89648363 0x201e44f87068ff3 0x219c145897312cd 0x23fc4f3480b86b2) (w 0xbe622a82f8901b 0x146028805f063d 0x2cda02fc7570b51 0x23c42b047db8fb6)) (q (w 0x209e186894e903b 0xbda414c52d1521 0x175a17bc50d0616 0x176c3a848318d9a) (w 0x188e311866a906f 0x175a41ec3610acd 0x136c5e3484991da 0x10fc249484f95e2))) (q (q (w 0x21ae271856890c3 0x21c603983670169 0x175a43ac4c10b51 0x4074487b8d72) (w 0xb8c55a40018006 0xe3de83370672 0x602074c34f0929 0x22063f881818822)) (q (w 0x161409c488396f6 0x108a44bc4a30b9e 0x634530489f8882 0x118c2708a2a914b) (w 0x5dc42748a98fe2 0x22ae33b868a909f 0x131e26389db0671 0x1d02424c2d91091)))) (q (q (q (w 0xb6421248ad9026 0x1ccc39b873d070a 0x22ee46f84a4916b 0x7ba460c30d0665) (w 0x198a388c1ed0e22 0x19b2467c3e107c6 0x19ec24b466d9156 0x112c371467b87ce)) (q (w 0x4a444f48dd8bba 0xa4c3d1868a913f 0x1bb62bb86ec8f47 0xcdc19c82c114c5) (w 0x10b456484308583 0x5c08a803e91c7 0x132c19c81ab014a 0xa7425485b105a6))) (q (q (w 0x141a00bc40f09ca 0x172448f403f90f6 0x14bc40540a583c2 0x17440eb850e822b) (w 0x141e25888768357 0x23f420782771735 0x21de02680789017 0x2e5a43dc0b3016a)) (q (w 0x31c40248e585de 0xdc648e8370900b 0x1e1a474c4b10c8d 0xa1415148ed85de) (w 0x13a627482d28547 0x46408e82cf118d 0x102c2088a54859f 0x231e0bf80b48817)))))) (q (q (q (q (q (w 0x23be3b6898d0ea1 0x1b7a47ac7851705 0x178c39c46df8686 0x208c3b248ff8e7e) (w 0x1cfc4c987429047 0xf12482c73d0e66 0x194433f8579153e 0x25dc0bd8b9e920f)) (q (w 0xd4c2a9491189b6 0x2c0a489c73f0e86 0x2a5c523491d8622 0xbb4289491f8272) (w 0x24f62048bb29277 0x1da24a2cadf0e71 0x10a051c70b0146 0x1d0a021c00700d6))) (q (q (w 0xd1c195406b8bba 0xf9c07183c68e17 0xcec1858338878f 0x1d3641b874c928f) (w 0x1fc2010c021011d 0x1fac54584a713c2 0x17643a7483786ba 0x252e4d68a2a9293)) (q (w 0x20b6145882d14dd 0x20e24a7c3e50925 0x2dd241cc2870716 0x129454583ad182e) (w 0x80c120827c875b 0x5e1ab801692a3 0x27ca4a8c17f12a1 0x178c074495388ba)))) (q (q (q (w 0x21862ee886081d3 0xc223d2c3190f49 0x62402143098bc6 0x34612980d08087) (w 0x1d2a205c4130815 0x17743cc474b8e9a 0x562ef80148e9b 0xdc23ccc5390ba1)) (q (w 0x177c3b84371850e 0x34611780d08ee3 0x1e72376c5d90dd9 0xffc08345e38bc6) (w 0x12861ae84a0820f 0x63a1b8c28906e1 0x2566120879d8476 0x25763c38a81066d))) (q (q (w 0x246a28fc2590a3d 0x279c1b183a314da 0x17643b143639516 0x176438a43a38ec2) (w 0x2c4c40f47158e2e 0x1cd43a0873f0e76 0x8542ec872e8e2f 0x1d6a10ac3a30252)) (q (w 0x1d4c386875f17a6 0x1cbc2ef872c8e1b 0x10e02a80428e5b 0x1cbe02a80590931) (w 0xbdc2b38bc30ac1 0x59217bc8c90a5e 0x4de09d8137009e 0x1b8a3a9c2370c91))))) (q (q (q (q (w 0x1c7c3b1475f928a 0x1ae03587388e3f 0x1d443bf871f11dd 0x1cec53287408e3f) (w 0xbde17b89908eff 0x2fd235dc6bb0651 0x1e541de481f81d6 0x1d7e3af8738877b)) (q (w 0x582464c43f0ea1 0x23243a24137826e 0x23be14983c29193 0x93a4b0c2f117e5) (w 0x1f8e1c284250fc6 0x28624b2c03d0181 0x1e145494969941a 0x236c2d849738756))) (q (q (w 0xc9c18086ae92eb 0xf0e58983c28603 0x124c24b83410889 0xe364a6838c8683) (w 0xa6c4338c0514d5 0x26ac3cc828a92f7 0x29c1f487a28f33 0xdac488497d8e6a)) (q (w 0x25f438c4911971e 0xd941b7837092fb 0xd964bb8b0911aa 0xd944bb835f1611) (w 0x137c4b98a1086cb 0x187c2fd869e86e3 0x136c39388df0e6e 0x1fc43a1873f0bb6)))) (q (q (q (w 0x199651a866492ef 0xe1412d8a350ab1 0x15b43a045598e6a 0x133c28c88509303) (w 0x2602428c5690ace 0x237c39b897706e2 0x136c39387f10e86 0x237c2b687369303)) (q (w 0x1d0426d87270e86 0x1f543cf49838fe2 0x10e4061855907fe 0x1fc43a188df0e6e) (w 0x260c4c084db0e4e 0x19c42ab455992ee 0x5a2338c4d10906 0x8ec13e47ef8fde))) (q (q (w 0x5a4104818f04c6 0x24944b287f092ef 0x118c235818b0482 0x2bac060496588ce) (w 0x260e4f68b089303 0x26363f8845508ce 0x1cfc22886710e81 0x19c649387330e76)) (q (w 0x19c24c7c33d0951 0x263439a898f1676 0x24943f88981048a 0x1fbc4b28977031a) (w 0x119c231846b02d2 0x199633287368ce3 0x2ca28dc51b1315 0xec43d47ef90ee))))))) (q (q (q (q (q (q (w 0x814435403b8406 0x92c4428a2290ef 0x225a43dc85f0fca 0xfa438c489791b6) (w 0x60c57843e98e82 0x12e65f584b892ef 0xe1423f867d0d79 0x704042830e8cfb)) (q (w 0x262e072822a9303 0x249a0d5c5350355 0x45229ac07b0f6e 0xf9435941158512) (w 0x263e0e187be931b 0xb1e51f82c70515 0x26424c9c18111bd 0x2ea24c8c52d1342))) (q (q (w 0x96c37749978372 0xd140b786b29333 0x20c6418855682df 0x13d427c82cd0fa9) (w 0x267e2fe877e89eb 0x26865c68a970949 0x209a4d1c2e50c8d 0x7c36948278626)) (q (w 0x26b64338bfa8da7 0x26c618983190ad5 0x2bfa0c0c1811175 0x132a0dbc4c5036e) (w 0x5b425348bb854a 0x17e61c285f882db 0x1b0e3a186c30e7d 0x1b9452e8025154d)))) (q (q (q (w 0x1f8420f49b38d5a 0x21d643a83d28fc3 0x16a24e1c265031d 0x16a62528a25075e) (w 0xd92017c02f0101 0x243c46d408182f6 0x1fc0f7417b894a 0x237c5e3407f832e)) (q (w 0x2e2c46f436595e2 0x2f624e2cb7708a6 0x11dc25349cb91ca 0x5ce0b987ac88ef) (w 0x5b23d6c34311b9 0xb0425449cd8306 0x1b741e58828939f 0xd461a88a668797))) (q (q (w 0x15ca414c1831165 0x1b042f2865b0706 0x7442a6852b0d7e 0x1c1415c80470026) (w 0x187c3178af903de 0x19ac42f85d70f52 0xfe256803f0606 0x12920e8c8ab1461)) (q (w 0xe4c25242b988d6 0xe0e1cb8a768607 0xc4c44582fb06e9 0x176c12d86f285f7) (w 0x14ae28c8b9c8727 0x1bbc379841b0c45 0xeec210454d8aee 0x14ac2e644218916))))) (q (q (q (q (w 0x1be434682510d72 0xb660e182d90902 0xb5c04382950655 0x123c1f0848b083e) (w 0x10f4400429587c6 0x2e421042d78876 0xa4c47782950792 0xf2623087ce852b)) (q (w 0x1086354897f0c45 0x122c1f584d90b29 0x15dc2de859d091e 0x18ec37886e10d2e) (w 0x664115443d8bba 0x1d0437e8738891f 0x125e2f084968a57 0x27aa2cac455100d))) (q (q (w 0xd8a261c7db0986 0xd8e41b87db08aa 0x1e7a2eec9490ea1 0x176c39f45e186e2) (w 0x12cc0a845db8e86 0x1ae60e1873c8d1b 0x1afe3df878f1789 0x30c45646c191f6)) (q (w 0x1bf61428b448df3 0x30c13e85a70951 0x176c57a8569115a 0x6ec00e82ac8b4f) (w 0x1d4622a8430855b 0x28842d688f516ed 0x1be413788ad162a 0x17643b9478f80d6)))) (q (q (q (w 0x1be403547738eea 0x2ee435c88528eeb 0x8b445684b302a2 0x1e3c2d3877504fa) (w 0x54439d45a780d6 0xd7419b47758966 0x1f3e0cc87748f1f 0x63c11e8b151039)) (q (w 0x1afc28184cf0a32 0x7a43138899095a 0x8143e7873d0eea 0x1ac0f886f90402) (w 0x1de23bac6b90b4e 0x129a2ecc77b0bb2 0x1de61ae84f51252 0x1cd23bdc4ad1645))) (q (q (w 0x129c4f5833d0906 0x1cd42568ba68f9f 0x1f3c59e84531612 0x1774041877b0746) (w 0x226437386770ef2 0x1efc31386290c5a 0x7c437c82050ee6 0x81c38a86b900d6)) (q (w 0x18a63ba85d90b4e 0x136c1d182150901 0xa210ac43911be 0x854253855f0966) (w 0x20c0f586271022 0x1ae40f886f9040a 0x17642d382070e2a 0x1ac31489ef0eea)))))) (q (q (q (q (q (w 0x1f944098ab2842b 0xb0403d81eb0c4e 0x1f5425388df09b6 0x27bc10a85dd06ba) (w 0x7c437c87750c52 0x85635c806b0b4e 0x165414f82c30649 0x118c22a88370e0e)) (q (w 0xa7e10a84670fe2 0xb0639a80e30cf9 0x854407829f0e65 0x20dc13c8b94853f) (w 0x12ac2624325842a 0xc9619287328747 0x1bd427184b31365 0x2d4c0ec4481915e))) (q (q (w 0x250c45782cd0902 0xa7c1928733106e 0x131a0ecc21509ba 0x138414e85690966) (w 0x85426e8814853f 0x26b20ecc1d9064b 0x120627c82870586 0x131e2b389c71521)) (q (w 0x140a270c6bb0a09 0x66425681ef0d6a 0x169e2ba856e8b2b 0x20b22eccb430429) (w 0x14e419285cf0b12 0xb6439e45dd842a 0xb660ec8215146a 0x1d6c38e82371135)))) (q (q (q (w 0x137416c875d0ec2 0x22a44148519042a 0x118c23585c511e2 0x14e42ee843908aa) (w 0xb662ec8325042a 0x226439e8b9d0e6d 0x1ae449381eb0c4e 0x7c428c81d90642)) (q (w 0xbe22ecc2d9040e 0x242c25188d50b12 0x15740c785d908aa 0x85429d853905b2) (w 0xb6619281d90642 0xb6410a83691521 0xb343f842f9864a 0x159c2b082790952))) (q (q (w 0x28d4600453b8ba2 0xbe429d455d8e6e 0x2d0410a832505b2 0x13bc2b542d9842a) (w 0x118c05287f111e2 0x85416c8205064a 0x150c5898680814b 0xf7c1fb8735014e)) (q (w 0xc8443b88290946 0x1cf42a184e085f3 0x129a17cc2f9067a 0x12140418af51632) (w 0x128c17c882c8947 0x81419281d90d72 0x172c28c89f905b2 0x93217cc215014a))))) (q (q (q (q (w 0x14ee31387e517de 0x128c29d8bb903dd 0x1ae417c85c714e2 0x94416c832503b2) (w 0x296052821504d2 0xc94052827306c5 0x246c2a140a5842a 0xcf42e784e1074e)) (q (w 0x22a451585190a72 0xc842718a7110d6 0x165217cc2050e7a 0x1cec39e84c70a32) (w 0x29410a81d905f2 0x1ae419282d9040a 0x252c23184a285f3 0x8140ec86fd05f2))) (q (q (w 0x85416c80a5064a 0x132a0ecc5db014b 0x7ac0c881f1055a 0x223c2ed41ef83de) (w 0x15d43604215924e 0x152c25f86d5045a 0x1afc31388990a06 0x2cec2c987bf095a)) (q (w 0xab605286b90e76 0xab216cc0a511fd 0x1fc420783b7157e 0xbe64af8994855b) (w 0x2cec26281910c71 0x236c36b890f0e76 0x104c1ff85a3014e 0x202c28c857505f2)))) (q (q (q (w 0x12cc15685d10b9e 0x1cf405286b905b2 0x2a345d0817a855b 0x1f442a142f9830a) (w 0x1ccc31286eb0246 0xcf439e8b3b042a 0x29435c888f151a 0xab2192c2ad04a2)) (q (w 0xbe416c832504e6 0x296052845105b2 0x762156c2690d21 0x2c5447940a5814a) (w 0x91450c88f70952 0x8cc11441d98826 0x29c33242d98326 0xafc11689b70e6a))) (q (q (w 0x11543f8849b1672 0x14ec0f743258872 0x12c44f185a3037a 0x14342e58513031e) (w 0x944133826304de 0xffc46987b50a66 0xc9447e84a50516 0x2a344478ae7042a)) (q (w 0x2942ed82f9055a 0x11d42978b1e83df 0x85626e88f10f56 0x102448a84a10b51) (w 0x1d641b884b1042a 0x137424e8b7708ca 0x2fa0f7c0a503de 0x65c2f680cf070e)))))))) (q (q (q (q (q (q (q (w 0xe7c0c386d91792 0xb6205fc0a509fa 0x2fe05f81930f1a 0x249c00b87bb0515) (w 0x164c0de81c1017e 0x5e05285b3096a 0x64c325883b073d 0x94c00b8639049e)) (q (w 0x12d42c984fd04ae 0x5e05281f70b66 0x53421c880b142d 0x193c0c981970c26) (w 0x1cd400b824b1012 0x202c1454017814a 0x1cdc22a89e5017f 0x61439380170252))) (q (q (w 0x9cc38c80c302fa 0x29c13b893d014a 0x121439f8b1903de 0x285a00bc1ef0186) (w 0xffc54784e50fe2 0x9dc139893d002e 0x30c2ed80a503de 0x1f8c39b401783de)) (q (w 0x171439a850f037a 0x236c14585ad126a 0x191c4d182d5112e 0x247c4e58a5917de) (w 0x12c413b893d02fa 0x30c2ed80a504e6 0x2f22067c01703de 0x27f41e1414d9772)))) (q (q (q (w 0xe140a686850db2 0x27a210ac9270e6a 0x26dc1c18a8f0012 0x1c343a2424f87fe) (w 0x93c0a682150cf2 0x5c2ed8277127a 0x61406789270186 0x24cc05f40cf83de)) (q (w 0x24f425880cf08aa 0x29400b85db04ee 0x22b400bc1ef0186 0x2943ef8450817f) (w 0x229a061c263002e 0x2aac3f884b111e2 0x1c845ed852d133a 0x63400b87230bbe))) (q (q (w 0x27c2067c263014a 0x2944ce87f104f2 0xb020a6c0bf0186 0x1cb41db8b0907be) (w 0x11ac3f88417161a 0x10e4233845508c6 0x61400b80cf031a 0x2fc061814d1796)) (q (w 0x173c46a8b52819f 0x33c252890f11fa 0x2f2c0c28263002e 0x30e05f80c3029a) (w 0x33e103836f08ed 0x63a0a6cba50655 0x5c06181ef8b1a 0x30e00b88ad014a))))) (q (q (q (q (w 0x114210ac43910f5 0x2fc5e8824f802e 0x93a061c0a50186 0x5c05f80c30a0e) (w 0x102c2524017814a 0x8ec0f740bf92ca 0x7e45a0818304fa 0x30c2c682088187)) (q (w 0x2940fc80171106 0x5c0c181f9017e 0x20343ed40bf814a 0x60c2968af10fe2) (w 0x29605280bf002e 0x22b205fc183178d 0x156405f40a5814a 0x60c0ec80a4817f))) (q (q (w 0x12c458f4017802e 0x5c47f40a5831a 0x30c26e806a8187 0x137c10d406b802e) (w 0x59c4eb82b48187 0x5c035881483b3 0x2d042d38ace802f 0xf2c1008b1e80d7)) (q (w 0x11fc39a41ef8a5a 0x22920fcc3df07fe 0x53c111421b89ba 0x6062098180829f) (w 0x78c0b181c70275 0x5c2ea424f9562 0xb6600b88308583 0x85c0b283170fe9)))) (q (q (q (w 0x2c2c08e42178432 0x62c58780d70596 0xdbe0ff8926864b 0x1c9c17c825b0e85) (w 0x12ac58f835286e3 0x15d42c3856f0e86 0x155426785190b56 0x20ec39f83dd1062)) (q (w 0xe0e39c80170ca2 0x18ec363823d1222 0xdc41c14409802e 0x8f431d86c70de6) (w 0x19321b8c0170812 0x161c39c85cd07ba 0x5c39f82f904c6 0x6041a187388707))) (q (q (w 0x8cc0d3871905b2 0x79c0df8225030e 0xe0c3a1825b0492 0xdc45f781250bda) (w 0x214043873f0e4e 0x17d42fd84090e66 0x18ec328861f0d8e 0x1d0a0c0c017041a)) (q (w 0x18ec36387ad0706 0x1cfc0c2873902ce 0x5c0bc87270e66 0xdbc0f882070302) (w 0x224c2bc4181924e 0x69e00b83f30ea6 0x124a0f3c7550e81 0x5c2cf4233802e)))))) (q (q (q (q (q (w 0xdc600b85a086df 0x16721c1c0170b35 0x5c2aa4409802e 0x105e00b8550881f) (w 0x154a228c0170b85 0x5c2df4493802e 0x125600b8494893b 0x1702248c0170921)) (q (w 0x5c2ab44a1802e 0x12fe00b85788947 0x18ea262c0170c55 0x5c32444c7802e) (w 0x140e00b861e89c3 0x19aa283c0170ca1 0x5c3454533802e 0x14ee00b85d68a73))) (q (q (w 0x1aca2a5c0170d11 0x5c3654551802e 0x155600b86d08aa7 0x23822abc0170dc5) (w 0x5c3794579802e 0x28600b80a08b0f 0x1c0a2c4c0170e01 0x5c3824595802e)) (q (w 0x167600b87308b37 0xbfa0e9c01703a5 0x5c3c442ff802e 0x11f600b847c8b3f) (w 0x2a922d0c0170f15 0x5c17e45a3802e 0xc3e00b830e85fb 0x13aa29fc0170a7d)))) (q (q (q (w 0x5c3ee44eb802e 0x16a600b86a88b4f 0x1e8a2d5c0170cf5 0x5c42445bf802e) (w 0x170e00b866c8b83 0x241a2e2c017129d 0x5c48945c7802e 0x175600b86228b9b)) (q (w 0x25f228fc0170a3d 0x5c42845d7802e 0x176e00b87c08bb3 0x1d4a2eec0170efd) (w 0x5c1a045df802e 0x184e00b875e8683 0x267a30fc0171301 0x5c0b74623802e))) (q (q (w 0x189600b898c82df 0x74201fc017007d 0x5c2a641d1802e 0x5e00b84208a9b) (w 0x1c42210c99316f5 0x2841264627924e 0x286094844304b6 0x103a126c1230b0d)) (q (w 0x18a639f87390f4e 0x1cec39e882115b9 0x2ac409d81628c57 0xf6621483d88277) (w 0x2662214c1290b4d 0x24044f1462d8896 0xa2417489e28c73 0xba422e89e28c77))))) (q (q (q (q (w 0x19fc28346498512 0xb6223fc47f0c97 0x2c1c4c2464d899e 0xd5c584464f82fa) (w 0x5f432784db08d2 0x5f44d0838e8c9f 0x194621f8556871f 0x1142332c3450a61)) (q (w 0x25405945258a4a 0x272427782d10902 0xf2c3cc8ad506da 0x13740058009040e) (w 0x9040c7400984d2 0x12064ac82ce812b 0x1dc069815d018e 0x9a45b78009056a))) (q (q (w 0x59c236846108de 0xe446340098016 0x1de1038ad50516 0x19f2063c207102d) (w 0x37c075873507ca 0x35422c84810e6e 0x1ce4393816b00ee 0x2dbc06380790362)) (q (w 0x59c00580091572 0x98c5fb40098872 0xec44ac827d0242 0xe43f740798756) (w 0x1e456a828b00ee 0x31c103873902d6 0x1de5b781671572 0x140c0cc863f0449)))) (q (q (q (w 0xa2c1b680798e76 0x764116846f08da 0x1dc13482b5040e 0xb144db80f4818f) (w 0x8ec58782cf006a 0x3561458af301ae 0x1cca1b6c95904f9 0x10144f087350cca)) (q (w 0xdb410380d50e12 0x9a40638b6f0e82 0x59c39c828b09ba 0x118423680090872) (w 0x1cea004c07708de 0x1de0c8819913ba 0x1dc1128b250b35 0x12cc281863f0386))) (q (q (w 0x11bc145826902ce 0x1dc203bc73d08da 0x31416740c787ca 0x3dc4668719072e) (w 0x894115822d01be 0x59c281863f0332 0x2b140cd40c58516 0x132c399808d01ab)) (q (w 0x101416686fb056a 0x59c4db89ed07be 0x10e4062873b0542 0x5c2046c73f0516) (w 0x18645df81bd00fe 0x13f425786a30a2e 0x21cc399407f8956 0xb5403f84b5052a))))))) (q (q (q (q (q (q (w 0x2ef4462841f0956 0x23439a85a7070a 0x18bc39b813d0872 0x1a3c34186770a06) (w 0x1dc283883b0a72 0x11bc230846d0012 0x1b3c29b407784d2 0x1dc39c407f800e)) (q (w 0x3f433e408d88d6 0x1cd409480e3152a 0x5a4393836b1612 0x119c2ac87190e6e) (w 0x23421c816708aa 0x3f60b58738818b 0x1322046c08d018a 0x8942c681910966))) (q (q (w 0x140c11682450c7e 0xb2415f82cb0182 0x1fc449288290ce2 0x2340b3818d16de) (w 0x31655c846708c6 0x3041318bcb04f9 0x118c4bb82cb0f3a 0x314046816712ca)) (q (w 0x1fc44148ab90936 0x3160468ab908ce 0x4a606288810119 0x144c06087b50075) (w 0x90401b845908ba 0x63c39b81bd0e7a 0x98c24382490b12 0xee12882670b92)))) (q (q (q (w 0xb0411582350bed 0x47c43280df0e82 0xa5610685030c7e 0xf7c16389b50e65) (w 0x1fec22e8039052a 0x49c09281bf0e7a 0x161c12485890e6e 0x140c2fd8727090e)) (q (w 0x1eec1638472857f 0xf7c1d589b50e66 0x65c11542c98e72 0xf5c2f680df0597) (w 0x10a41be83890e6a 0x704281863f0a7e 0x276439a436b8b52 0x6641be83870e76))) (q (q (w 0x47c06f822b0bd6 0x1cdc3fd8039052a 0x1d045c2818706d6 0x6f40e082c910ca) (w 0x51c2ed85a90e7a 0x7c415f8257027e 0x10e4106823b04fa 0x18fc29c87390e4e)) (q (w 0x1cfc28185fb0076 0x23406281290012 0x6dc39d414782ce 0x16340c881990966) (w 0x9f41168245044a 0x25440a3818f03fe 0x140c31f85fb0076 0x2340b381290012))))) (q (q (q (q (w 0x8dc2de403b818a 0x11fc3b18761018b 0x15dc2ea40e381c6 0x1c743928723070a) (w 0x6de41d8506828f 0x1752019c0330231 0x133c2044295870a 0x1bc425042bf8f26)) (q (w 0x169c2dc85d48593 0x14ea1b5c3850b0e 0x29c0fc436d8cea 0xeae414816883f3) (w 0x12521d8c64b0789 0x1ef419a43c58fc2 0x133c25143358116 0x133443784b2883f))) (q (q (w 0x1fa44e64429803e 0x32407a80930da6 0x2834122834888b3 0xe54143837b0126) (w 0x7c4a384590da6 0xdee06480f5004e 0xa1c1bd836111d5 0x28343698395113a)) (q (w 0x9c00f89470126 0x1ce2049c0c901ea 0x37c3a083b107ca 0x24c22c873506fa) (w 0x3d401380250852 0xe940ef40938192 0xb541e241df8512 0x9c369833b067a)))) (q (q (q (w 0x24c1cc4027803e 0x2b7c01340938192 0xad4013c7390e6e 0x221c1be80c901de) (w 0x2ba407787b3106a 0xf444db83a50192 0x57a1bdc093079a 0xcf4328439582ea)) (q (w 0x1d0c00682f30666 0xe521ccc7390e6e 0xbcc19d8055009a 0x206a179cab9001a) (w 0xbcc1cc8887106a 0x324574837b01da 0xf444db83a50752 0x2d3a179c093079a))) (q (q (w 0x3ba1bdc0930192 0xdf4064837b004e 0x1ab428485ca804f 0x79c2a84399948e) (w 0xcec01383990e72 0x159400f833d06c2 0x324574837b01de 0xf341e889b7074a)) (q (w 0x9e55182f30126 0x173c138826914bd 0x3bc00c801f149e 0x1d0a00ccb4f02ce) (w 0xcec39b82d5122e 0x641bd80ef003e 0x32457483a505e6 0xf341e889b7004e)))))) (q (q (q (q (q (w 0x292439c837d0126 0x6604983d105e6 0x1b34013cb3b0c51 0x2ae439c84950d36) (w 0x66c0c4883308c2 0x144c16d84390a32 0x15c39784b10866 0x21bc17788e500aa)) (q (w 0x1ef40068909067a 0xbbc484801f17fe 0x32400c838b10de 0x3200cc09307a2) (w 0xcec02bc0c9003e 0x1ada138c09307a2 0x12b40cc8741099e 0x2cec39d847905b2))) (q (q (w 0x1c2439c873f0f4e 0x1b9426386c70e7a 0x2ffc1388007066a 0xf441e6837d01be) (w 0x6404984b30716 0xd4c4b7874284e3 0x21342aa85010aea 0x14cc00f88211132)) (q (w 0x1ab439e800d0e76 0xb8c178828b1546 0x12cc13882d5084e 0x24c064837d0716) (w 0x16bc3a0401f8032 0x8a42678597045a 0x20842aa8199178a 0x18fc39e837d15d2)))) (q (q (q (w 0x1cec28386e70a06 0x24c1e680c901be 0x1b9200fc01f0032 0x7c25986ad004a) (w 0x1d0200cc0190126 0xb6200acb3b002a 0xd7c19e873f1676 0x7e26584cf06ba)) (q (w 0x256c39f80150e75 0x4e41ae83a7003e 0xce419e835706be 0x24c1e88aa300ae) (w 0xe9409c40158032 0x3bc0c189cd0952 0x640648015000e 0x263a00ac093079a))) (q (q (w 0x1c3c3b2876903ee 0x140c2ab862f0ece 0x7e1a784f68033 0x961e783fb0f6d) (w 0x1cea02bc01507a5 0x24e28385f5091e 0x3d400a897101be 0x1fb40494229800e)) (q (w 0x1bc17381750ae2 0x9c402a802484e3 0x414086810b0f2a 0x3bc07a80df0452) (w 0x274409b4229800e 0x2bc05683130406 0x4cc02a806f17ae 0x9a4132854084e3))))) (q (q (q (q (w 0x1daa16dc137063e 0x1d0c248839d0dda 0x145c16d84391356 0xddc25885390d3a) (w 0x24ec46c42db8146 0x161a173c05b0632 0xb9c09b82f384a2 0x48c03783df05b6)) (q (w 0x9c402d813300ba 0x1014200840702ea 0x2cec0f542718f2a 0x18428181bd0c5e) (w 0x10145318091124e 0xb6e3ca806f072a 0x63c16d8203118d 0x5742b8826104ca))) (q (q (w 0x42c3ca806f04e2 0x3d44818105021a 0x8a400380ef02ea 0x1ccc33b832a820b) (w 0xa34493810b8a72 0x28c138c3d3021b 0x63c1cb8121006e 0x98413284db12b2)) (q (w 0x1bc412815d072a 0xb6e0ba82850512 0x37c1e884cb0125 0x41411480f504e2) (w 0xdd455480a3000e 0xf401b81b9035a 0x3d4114810505b6 0x2c9a0d6c00701de)))) (q (q (q (w 0x8220dcc20b08c2 0x2bb40ae806d00d2 0x5d408481ad1436 0x25620d6c00701de) (w 0x5d40d6812110ae 0x6b6082800701de 0x140a104c9b90125 0x1fc3b782718c5e)) (q (w 0x82417a807f8966 0x249c030830d0516 0x7545eb809102c6 0x5d413e81f100da) (w 0xbac5e7807e83ab 0x564219407f800e 0xddc60682d282b3 0x5640b1845713ea))) (q (q (w 0x7c406c810100fe 0x35c0c781b512a2 0x1fe0ba810304fa 0x5660378bdf02c5) (w 0x6f40ac82090515 0x37c281862f03d6 0x1d240f6415982ea 0x140c33b862f0656)) (q (w 0x1fc0ac42098a72 0x63c4a88091124e 0x37c13e81f103aa 0x414114817501ea) (w 0x6b406c80d70206 0x167203fc00701de 0x249c081c73b1676 0x56415084e882b3))))))))) (q (q (q (q (q (q (q (q (w 0x5d4252837715da 0x19dc194873282b3 0x72c03082d50a72 0x72e05189270122) (w 0xc7c285810d0f61 0x139c0e582ed00c2 0x40c05183770122 0x249c25281590516)) (q (w 0x3d4576826502ea 0x36408081050452 0x55c0ad800701de 0x1d2a030c1ad00fe) (w 0x1bc419587471192 0x14e4263828d0cee 0xcf41348251136e 0x16441984330a26))) (q (q (w 0x2b446384a500f6 0x55c0308203107e 0x9a41328aed02b6 0x6b408080d900fe) (w 0x1c077817501ea 0xbca02cc1050452 0x167439d40618246 0x406195873280ff)) (q (w 0x1fc265828d0215 0x9f40f889270146 0x4840aa84a50207 0x9f40d981b50352) (w 0x42e0ba824112a2 0x37c086c22d0581 0x564181810282b3 0x66c0ba81f100fe)))) (q (q (q (w 0x56413e810b000e 0x41402c806102ea 0x1c07a80ef0452 0xddc18f8bcc8207) (w 0x55406c84a500fe 0x13c08189970242 0x56413e81dd03e2 0x1740858175124e)) (q (w 0x4cc114806101ea 0x1c077810500b2 0x2ac587818e80ff 0x2ae0ba827d17ae) (w 0x40e08482750159 0x7c426386c70b99 0xc6450c8513099e 0x88c1d7828b0b16))) (q (q (w 0xe409b89ab0416 0x2ac0c780af01ae 0x1fc081827d17ae 0x42c027805502ea) (w 0x174099805b00c2 0x3bc114810500b2 0x13b43e94039800e 0xf401b837280b3)) (q (w 0xa2c18289b880bb 0x6ec06c815b033a 0x14bc3ca805d0242 0x1c49085630ad2) (w 0x81413e8269109e 0x1cea02ec1750482 0xbb428981bd061e 0x138c049407f8a5e))))) (q (q (q (q (w 0x19540ae40ab80ba 0x101427c806f0a6e 0x2c3c48184070f2a 0x35c00389970ab6) (w 0x25cc0378164815f 0x1c0208b0f0f2a 0x6e41cb410381ae 0x1fd409082c507a6)) (q (w 0x40c1428287080a 0x63c06b80af0fa6 0x5d450d82070402 0xe4055815915da) (w 0x1c07a80ef0452 0x14bc2a2403981be 0x2ae415853d1056 0x2be38d80e3028d))) (q (q (w 0x36a071c17d11ed 0x99403a827d048a 0xa240528af3031e 0x2965138acd0a5e) (w 0x6341308a0702c5 0x23441858515062e 0x1fa077c52f050a 0x20ac0c481c9124e)) (q (w 0xc2c28a80ef15e6 0x294468886706ce 0x14bc1448285144e 0x14bc538818e80ff) (w 0x5644ef863a814b 0x2ac412781c7001a 0x1d4197827d03c6 0x1fc052820104ca)))) (q (q (q (w 0xd9c10b40a58a5e 0x634197856704fa 0x19540e440ef84c2 0x157c0b180290a26) (w 0x29c418583170626 0x3d6130818d0a5e 0x2d9428983110275 0x24ea081c52f0392)) (q (w 0x634297810300a2 0x2bc39a405184c2 0x3d402840af936e 0x14bc03f80a501de) (w 0x2be14480ae80a3 0x2bc2608a070a21 0x63411d821902ba 0x35c2f9410384c2))) (q (q (w 0x2bc003800b0072 0x2c7c28984c10392 0x117c18d830d0206 0x3d42b0805108de) (w 0x2940c680ef040e 0x14bc03f8a7101c6 0x14426e80c280a3 0x732028c28900fe)) (q (w 0x1fe132816300b6 0x16242f2825316f9 0x65c2ed8127024a 0x29c59a40a58326) (w 0x2be29c86830e32 0x1c6439a80a70b55 0x2be05787348187 0x38e4b8801517c9)))))) (q (q (q (q (q (w 0x4c40b040ef940a 0x1ea429d40f593ea 0x4161ff80e28207 0x1fb2084c35111a9) (w 0x27fa085c0e30f0a 0x1754160847f0aea 0x10cc55781348243 0x21c04285e48263)) (q (w 0x4d61098294810b 0x25d20a3c9911339 0x40c25d4155899e 0x5661f284968207) (w 0x7420adc6250e81 0x67624482d7056e 0x9220a3c14705ed 0xbc03241ad84a2))) (q (q (w 0x21fc20884da80cb 0xdf44d7416d82da 0x5b20e3c6e50373 0x119c253416d82ee) (w 0x3ac1eb41779612 0xe600580388397 0x2dda0e6c2630435 0x29e407141d588ca)) (q (w 0x80617886c883bb 0x84e03d808b0e21 0x85e178800b1089 0x1c2439d84790e81) (w 0x1e9c45c42198e7e 0x86e39f873d1676 0xa5c3b685a30e55 0x1b9418284b28447)))) (q (q (q (w 0x8a617880070216 0x25ec109821b1095 0x18bc363843313ea 0x12c44e58503098e) (w 0x2ae41e4845b0452 0x804026808b056a 0x136178821702ce 0x115c3f484530755)) (q (w 0x10bc60c84a68453 0x59c10b804d0452 0x136100808b05e2 0x10dc0058b731005) (w 0x237c3f488cb05e2 0x1cba10bc2f11006 0xbc400a83330f92 0x7c38440158402))) (q (q (w 0x22c00c82130446 0x18bc10b804d0402 0x239426386f10a06 0x7c419740198962) (w 0x64281862f0ede 0x1fcc14d89610516 0x42c25888e5002a 0x80403d84330872)) (q (w 0x2cea00ac38b05e2 0x5421b40198116 0xbc4005884505e2 0x1c9c46e8742802b) (w 0x176c39e401f8e72 0x2d843c78ab8809b 0x5402a813305e2 0x12ac3dc88888117))))) (q (q (q (q (w 0xe4c41d88e50e86 0x1c9c2ed85070e7a 0x4cc091808b0e7e 0x5402a82f10f0e) (w 0x1d0c34c87388117 0x15cc1be888912d6 0x12ac28c895d036e 0x176c39e88e50a26)) (q (w 0xcf43c3805b0246 0x154178808b066e 0x5600a81330e4e 0x15600a8b5b0019) (w 0x233a02dc36d0e3d 0x3941df86a70d56 0x12943f484a88117 0x80622a899c836f))) (q (q (w 0x1df20e2c2dd0389 0x2d7c02a42138df6 0x10e42e8894480ab 0x103c3ec88a0842f) (w 0x10e422086c70e4e 0x1cfc1ee8557098e 0x69c38c42238b66 0x93e25b856e834f)) (q (w 0x1f6404688910bbd 0x8dc0b585bd0e86 0x299a046c74103ce 0x133407784b306aa) (w 0x6440cc873b054a 0x3dc11540ef856a 0x140c31f80f7844a 0x3be046848501de)))) (q (q (q (w 0xb6433b84cf0299 0x5360f681910a72 0x140c2ce862f0e76 0x7c439f83dd0302) (w 0x2bb40c7827d03b2 0x12140b580ef0e66 0x3be0468a4102ce 0x1cec31f819901ed)) (q (w 0x9f41348b3f0a06 0x5ac52080ef0406 0x59c0468485056a 0xea41fc838c81df) (w 0x58c0b280db0086 0x24ac19e84910872 0x3dc0cc873b13f6 0x1a5c06f80f90c7e))) (q (q (w 0x8b426382c10a06 0x99403881ff17ae 0x5ac077818d0312 0x12140b3808d056a) (w 0x80c121827c8087 0x10e0218718811b 0x36e0df81c110b1 0x298c10287ed09e9)) (q (w 0x11dc1fe83ff12e6 0x3be1ae87d513d6 0x3e650e85e105f5 0x103a0b5c56d0e4d) (w 0x10c39c41818a46 0x156448740438102 0x1562040c3fd11aa 0x20604084a5076e))))))) (q (q (q (q (q (q (w 0x10e02180fd02ce 0x136c23484571305 0x10c15a816902ce 0xa344bc873a8313) (w 0x1ccc385877103da 0x18bc384873f1676 0x14e428184cf0cee 0x1d0411b89270b42)) (q (w 0x12944f583df07fe 0x5a415a864f0312 0x10e0b387190086 0x115c25489ed09b5) (w 0x15620b4c401094a 0x1004252812914d2 0x6260b3804302d2 0x1c9c3a089990e85))) (q (q (w 0x12a40c4822901f2 0x100425281290872 0x2040b3804302d2 0xe400640f982ce) (w 0x1bba0c4c0ed0253 0x20fc49d805b128a 0xc2c24c82af001a 0x2d403d8355062a)) (q (w 0x1e540398871015a 0x1d3a02dc037080a 0x16c3b58ba30426 0x2b5424c840707be) (w 0x10143ca83550616 0x36440c815702e6 0x62408c8153023e 0x9041288269103e)))) (q (q (q (w 0x3e41018951006e 0x8a02dc1670086 0x1c400681650226 0x1ce02d8aec8047) (w 0x9f411d805b031d 0x2b6021816700e6 0xa8c51989f50045 0x2d2011c00d0062)) (q (w 0x5744fa810f0f92 0x8c01c813302c6 0x9f402180ad00e2 0x2af2011c16700e6) (w 0x3ac06980f5080a 0x59c02180730046 0x33408b83d68047 0x1c409d8bf90ce6))) (q (q (w 0x2c07580d3031e 0x1c63e281368063 0x1e5408b8785130d 0x2912038c13700e2) (w 0xc403880d90226 0xc40c4827d0476 0x59c021827d0476 0x16c576802300b6)) (q (w 0xc607689408047 0x57423780cb029d 0x2a420387951562 0x35c075881f023a) (w 0x26ac105814e80e3 0x4740b28407080a 0x1c4006803900d2 0x2c411d80d70062))))) (q (q (q (q (w 0x2bb401181670086 0xf7c2de402380b6 0x16f44df82268073 0x1a624584e080b7) (w 0x112c21e825d0ddd 0x173c06f858e80e3 0x1c43a1803b0582 0x9143a08727045a)) (q (w 0x63c0b381ff04fa 0x1ce4011804312a2 0x18b43a1407181f2 0x1d04038873f16de) (w 0x9f412287390e4e 0x59c4a8818f03fe 0x1c601180f90086 0x1f5c2b7407384de))) (q (q (w 0x2a63a085fd1086 0x1ffc260859107a5 0x12c405484071432 0x162439e850f0956) (w 0x75c0f087430896 0x1c4128804304ce 0x8c39380f90e72 0x13cc5dd40a980e6)) (q (w 0xde43f680eb015b 0x231c2b280b3123a 0xdc101833d07ba 0x20e41ef80c08163) (w 0x48c0a08bef0922 0x2c426385870d2e 0x1ce401b872704a2 0x3e40b3818f04da)))) (q (q (q (w 0x1cc05480710046 0x2f4425840b18086 0x161406040b397b6 0x2cc0588407121a) (w 0xdc13685890e7a 0x59c03980a9031e 0x1c412880230086 0x1d0422586ec806f)) (q (w 0x159c28c87390e4e 0x87c3a187ff15aa 0x9f413180f90046 0x59c021823b040e) (w 0xe2c1d94071806e 0x1d02039c4390e52 0x1c41fd80730dde 0x87c10e87430ffe))) (q (q (w 0x81c13e825104c6 0x8ec07c802302ce 0x1d02038c043006e 0x1ce439380738c5a) (w 0x87c3ff80f90e86 0x8c0b3827d04c6 0x2a602180370476 0x1ffc2ba84c70591)) (q (w 0x8ec12d844b00e6 0x1ce07c87390086 0x1cea058c40710c9 0x15bc55684ab15fe) (w 0x173c2e885750a32 0xc205ac7410076 0x2d42e7819b0442 0x141c363883b0076)))))) (q (q (q (q (q (w 0x1d0c13180b1098e 0x2a40f8872700e6 0xdc11d818b02ce 0x8c038873f0086) (w 0xc65c289c08047 0x2c4201bc0f90e71 0x12bc05b856f0416 0x17c430386a50bca)) (q (w 0x7040df8193032e 0x20ec0f587c703da 0x167428185070c5e 0x3ac0944071841a) (w 0xc9408e87b300e7 0x17ca054c0d70476 0x249c0548025154e 0x8ec0c580d700f6))) (q (q (w 0x9f40f880d700e2 0x3e40118ab904c2 0x960b380430476 0x3b44ac8033031d) (w 0x2ae403980428067 0x9f2038c0f90046 0x1ce12081190366 0x1d41de8afd1119)) (q (w 0x340668073031e 0x594027830700e2 0x2ae4021816702c2 0x13e01280f90046) (w 0x27c10d81f70ed1 0x28c26386030d8e 0x144c19b8709124e 0x14c18b831d0ad6)))) (q (q (q (w 0x9340af406380c6 0x6cc08e879500c6 0x2bb40e4808f0482 0x1c413482510016) (w 0x9940198997005a 0x3e40118ab9009e 0x2e0b38043004a 0x1e54037806102bd)) (q (w 0x2c0068959023a 0x13c132803300e2 0x9407c80231572 0x462005c1670086) (w 0xcc038800b04de 0x10c0b3804f04ca 0x9407c80231572 0xb65da8ab88017))) (q (q (w 0xb41ca805314a5 0x9bc2f98119007a 0x59c132803300e2 0x3e40118ab90086) (w 0xa2a01ec00b004a 0x46c01a801d1082 0x3b401980750f2a 0xf40b08165005a)) (q (w 0x2ae402181670016 0x2e01280f90046 0xb620280ed141d 0x46c01ac2c507b5) (w 0x27d4202802d00e2 0x8c55c804302ce 0xd201ec00b01f2 0x12443b64035880a))))) (q (q (q (q (w 0x13e21c80a31086 0x23c28a80190edd 0x1f2c085807b0f22 0x1a5c378862f009e) (w 0x26c43a084c70a06 0xf7c2038a630632 0x6cc08e82cf04a2 0x1044d5824100e6)) (q (w 0x10c0b38997006a 0x2c07c80231572 0x22fc047401980e2 0x101453187850f96) (w 0x46c3ca831b02ba 0x4641378ab90016 0x3e401180710032 0x1db201ac1670086))) (q (q (w 0x16f43c085470df6 0x10e42b5803509c2 0x26ac3c283df045a 0x9143a08319080a) (w 0x2ae4005811b0f2a 0x59c03880190232 0xd602180f90046 0x90401a856715b5)) (q (w 0xc643c28119048a 0x59c00c811b0f2a 0x9d4005804300e2 0x59c03880190232) (w 0xc1c0ae40198086 0xcc132803d03b6 0x8c55c8167004a 0xd6021801901f2)))) (q (q (q (w 0x1b844ef8b7f0ec9 0x15dc2de84c707be 0x77c1ea404f8ed2 0x209c3ca847107b2) (w 0x26ac0768007054e 0x277c2ee4007805a 0x1bec26383df0dc2 0x10e4027873f0e66)) (q (w 0xf40038577045a 0x2c01689ab0e86 0x9f4122874101da 0x640198265006a) (w 0x10c0b38ab9004a 0x1762027c0f90046 0x1c2bb804f175a 0x9f411682450e82))) (q (q (w 0x9944d58743006a 0xf400c8033005a 0x10c0b3800b0872 0x9407c80231572) (w 0xa8c055828a800f 0x9f4120811313be 0xf7c1b7400b81da 0x63c37b8aef0f26)) (q (w 0x944132826f0942 0x36401281670016 0x8c55c8043000e 0x2e2d9859301f2) (w 0x128402e82bf0ded 0x78a00cc25115da 0x2eb4028853d00fe 0x256403687c90516)))))))) (q (q (q (q (q (q (w 0x3400c827d0226 0x1764433800b00e2 0x1c069816701b2 0x3e40118ab90086) (w 0x2c03487388017 0x15dc07c802515e6 0x14644b683828017 0x15dc250849d0916)) (q (w 0x94426386e10de2 0x2bcc005822d04fa 0x3e439c8167004a 0x2dbc04a827c8017) (w 0x2bcc55c816704d2 0x1644e1827c8033 0x1d0c0058741048a 0x940b38af30032))) (q (q (w 0x3e40118ab90086 0xf6c00e89968017 0x91450c8189023e 0x1c0698167080e) (w 0x3e40118ab90086 0x10c07680708033 0xce1758a52805b 0x6cc13e8153072e)) (q (w 0xf6c162828b0082 0xb408f80d907ae 0x1c069800d02ce 0x3e40118ab90086) (w 0xd400e83da806b 0xb40218167023e 0x1dbc1728686806b 0x64401584cb0122)))) (q (q (q (w 0x14d4281862f03da 0x249c104402b83e2 0xa3415582a70146 0x1e5401680d90056) (w 0xd420284fb0222 0x9f40f880190016 0x1c0c7826502ce 0x3e40118ab9004a)) (q (w 0xbb4343402b8086 0xf410d8738807b 0x342d984c70d8e 0x63c132827d0056) (w 0x1c069802502ce 0xd43ca800b1572 0xae07c80230086 0xf649388bb0431))) (q (q (w 0x12442da83a30add 0x1c241a7873b0c52 0x1ce439f803d0b3a 0x141c34b86c71076) (w 0x7c40da81a9098e 0x19340dd403d87be 0x7b43848191069e 0x1ce439f85030c5e)) (q (w 0xd4088803d1676 0x3e401180070032 0x10600580430056 0x249c5538be90159) (w 0x2c01e804100f6 0x2ae406c8019005a 0xd408880f90046 0xae01580070086))))) (q (q (q (q (w 0xd605189270201 0x19dc01a80e30431 0xa3426385390d8e 0x44c016801907b6) (w 0x10c003802b0016 0x3e439c80f90046 0x36403b8b328017 0xdc01280070032)) (q (w 0x2c3a18ab904d2 0x1e02180f90046 0x1cfa005c1070949 0xf7c07140198c46) (w 0x965f785868047 0xae45b829b00ad 0x181a016c07b0b39 0x73c2284035810a))) (q (q (w 0x105c2498187091a 0x15fc29085810cbe 0x14c42da8416806f 0x8c41c180370696) (w 0x1ff436386e1046a 0xf9429984c70b42 0x9642928282806f 0xf611c86410c86)) (q (w 0xf410782110941 0x154443185a0807b 0x52c1254041846e 0x18343f280ff0286) (w 0x10e113863d0c6e 0x4600880130aa5 0x1a8c32f8bbf05fd 0x14cc42f8bbd095e)))) (q (q (q (w 0x13e11f8bb68027 0x133c1b8879b0449 0x15e1a5855080a7 0x1cd201bc4d1006d) (w 0x230438340238046 0xf7c0c8805280b3 0x14e07186ad1476 0xf7c1f280e30e69)) (q (w 0x38c152810880bb 0xcfc223849480c3 0x4c45288c0280c7 0x11543f58b6d0866) (w 0x296a034c01505de 0xcca036c8df0fd2 0x74a037c29d06b6 0x15dc26385310de2))) (q (q (w 0x1c613f8281088e 0x4cc2188033108d 0x254c423891a8067 0xd02039c4b31376) (w 0x18c49c866307d6 0xeb449f8a8a80eb 0x1cd203fc45506c6 0x15d400b408587ae)) (q (w 0x2563ca899a8123 0x1b1c1f583ef0a51 0x24e41f58528813f 0x28e1a185e30d8a) (w 0x74a054c2e312dd 0x194433083eb07de 0x2ae26386f1087e 0x692056c43b0cb5)))))) (q (q (q (q (q (w 0x2c609186ed0872 0x125411982bb03a5 0x1f3416188d0816b 0xba444440c18a5a) (w 0x10e419e80548197 0x1ac2066c5c502b2 0x27e26385e3013e 0xadc15e851b0d29)) (q (w 0x7ba075c6570c3a 0xfe44ab40ed90fa 0xd243ab40f58716 0x32c50240f98b62) (w 0x15d41be88750806 0x12ac259856f0ae6 0x25bc51785ca8197 0x15bc2b9857506fa))) (q (q (w 0x12941db88de81ff 0xe2c3674101830a 0xd92084c3d707b6 0x5f44f5410f8306) (w 0x213c0be88f88223 0x1374346411386ba 0x10544b9863a822f 0x228a08cca19141a)) (q (w 0xea08dc1b711be 0x36c0f5403b88c2 0x9f206dc5030c5e 0x4a60f881e5035a) (w 0x5ea099c5750ba9 0xdd209bc101170e 0x269209dc4a711fa 0x2d2c219414388c2)))) (q (q (q (w 0x4ca0a1c4610286 0xfbc02b413386fa 0x1c01b873480af 0x52e12a8588806f) (w 0x26220a7c5ef0521 0xbbc286806912be 0xb1c1db808e82a7 0x2b8402a845311be)) (q (w 0x55e1ae801512aa 0x129c0f8802d139d 0x5761ae817d08ee 0x57e0db84ff058d) (w 0xf7c1858a010785 0x58e25284a70276 0x129c3bb82cd1251 0x3bc0db89c506c6))) (q (q (w 0x44a0b2c35d021e 0x44e0be81d50c9e 0x1644e783311479 0xd7407787d5094e) (w 0x5417788e880b3 0x184c2a7845082e7 0x9f413487d9128a 0x7c41238225045a)) (q (w 0x140c31f859d061e 0x6645f784c70de2 0x17a42ff41898e76 0x3e007818b8112) (w 0x14643a1894508a1 0x1cfc1b0883d1352 0xc3c0c481f1048e 0x1cdc096800f0b3a))))) (q (q (q (q (w 0x1bc419080b90e76 0x5cc0498097098e 0x15cc25589ca82e7 0x2ef20c4c8b106fa) (w 0x71a0c6c0e70a4e 0x63439a892d0c6a 0x36a0cdc4b501be 0x12bc044856f0422)) (q (w 0x17bc00286a50c02 0x8b40d081970252 0x4b40cd82270456 0x12d40c487370256) (w 0x17ec31f84fd02e6 0x25c283883b0a06 0x3a06dc1230642 0x8ac007c0450172))) (q (q (w 0x1cec0e18199061e 0xc8404b85030c7e 0x19a0b9c0db0e7a 0x18c42f681fd0092) (w 0x19e43c8609030e 0x1d0c0a180a50e4d 0x65c5cc81cf00ce 0x3c3e383c1033e)) (q (w 0x17ec31783210172 0x25c29988990a06 0x4a2033c1c30246 0x140c2fd82c1045a) (w 0x18bc3e383c10173 0x17fc04441298a06 0x9640c981970c12 0x21e431f8b990456)))) (q (w 0x114044c5fb0386 0x140c0a187430252 0x48c0e185331132 0xf020d2c321012e) (w 0x6a6281862f014a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1252047977019793419),(1,8523382166934332252302),(2,218254266155014),(3,1761313),(4,1139543211910078497),(5,9335110970919289020576),(7,351295615885508623),(8,58830784421895),(9,2150187987074900107450012584378374),(10,14698537099),(11,120960976846890),(12,13873086586891230036024),(13,563012083009576977),(15,1135030261869314080),(16,1040455768401371274),(17,127007485272150),(18,14631010364),(19,1657456619301240940),(20,127558852821160),(21,1013428677844263113),(22,9597411376),(23,673463562802440916150704545799),(24,916169325286836078861839925292),(25,8117553798961519894667),(26,2914819775018672734223),(27,4612231016111619711009),(28,119305401212984),(29,139103053766689),(30,7707625170668625273859073011679256),(31,37480722280203362840690726),(32,72844274430684240669835289),(33,28110772185216274458157078),(38,1916954),(39,75263602079690012673384598),(40,8892389108201450373277),(41,8523413693780991090744),(42,1058466873409667279),(43,544997683828957216),(44,72846414743959527830970528),(45,11437949715076917174328),(46,1040445321497026649),(47,75264635318065312367788238),(48,1058472921126330575),(49,12987070831176561827872),(50,3033010250484760710086934307056586841747759118),(51,8080606229129423183895),(52,9335110970919221919951),(53,13651730157757716037730),(54,8523409193480704614602),(55,1040445326933696657),(56,37783396479484438313099341),(57,5132063720829772914335383287423182),(58,123323420671536547729367072),(59,9335061429120135864353),(60,1884216),(63,1139539363686473888),(64,123709487841425),(66,118761349890134),(68,1072093856900956799864831860746),(69,826973266125254944301039345687),(70,1121499672650973329),(72,134704940146730),(73,1884182),(74,968386080339574867),(79,2515318406498379772376978660384800),(80,114860719424487788259270685),(81,61151627521332319459823603763085172768),(82,7180967965),(83,14362542103),(84,626471413208890030132980998347),(85,309521584107537497796823965728),(86,14647151694822637142088),(87,117657945710683),(88,13651576971591060127771),(89,1139543212647874729),(90,63145469517484062153582065170546065440),(92,87964218875926),(95,132506252279961),(96,76473708761182573487063239),(97,7895891064023469916192),(98,68727597629465),(99,4464621029226963460152),(101,111834973488377811737206999),(102,871580820129416288927610495008),(103,132506251952273),(104,1878064819844915225),(106,103365301502086),(109,71032656976037579420074011),(110,12987232991552560046177),(113,127008090284239),(116,12987016787981905428497),(117,534985032062155697479532943587712833282124),(118,139104396075234),(119,1085491219684516000),(120,13577312604388663763017),(121,12987070831177098764368),(122,75264118759691102709203144),(123,170426852712473),(124,616566985831226327944771764408),(126,123155772538913),(127,111834973447847063888552034),(128,123709756735633),(129,57181517660198),(130,1121523315909517519),(131,1139539913442271447),(132,8523382169133892862102),(133,1040453024387555530),(134,1515542),(135,132506252435609),(136,1085491220020125853),(137,8892384609550498128029),(138,9187564045424532250829),(139,136905372811495),(140,75264524660127664608821401),(141,9187491979033931481248),(144,1121446340833460246),(148,87968111050766),(152,990912328102019210),(153,2007251),(154,50033618034741),(155,1121520016971530385),(156,123709286916303),(157,72543851202616101191286928),(161,109417121713999877736587306),(163,9335137998015014060238),(165,8389484597),(166,91282422285617300163133454),(167,454634856566646314070058218571981205356550),(168,9298280541963685781730),(169,72544220164529619514097871),(170,1121520015965093993),(171,1085496717913841871),(172,12987052816778589241376),(173,1116946039740956704),(174,1085491219147235431),(175,71032878418063697452327072),(177,56829365167630458233721542523000848471),(178,8892384609550565236896),(180,1013428124397052057),(181,85770296565851),(182,123708950945945),(183,436897547668365329),(185,69521499701519292951691291),(187,1139534415212970144),(189,1121520017038639249),(192,7464236253308889878526526742724648),(195,222104838832168),(196,1666461069441884314),(197,2877773149089082458118),(198,916107669368946857531620343818),(202,1612355193965133865),(205,7505063547543362501022881971060746),(206,117269752542751101043810383),(209,63145794036037720617211347521329856569),(210,542280305021826865915935023126),(211,9334899261597983449120),(212,7180886030),(213,1139539913509404845),(215,9150666051479267893455),(216,139104395559032),(219,1013430327178813600),(220,24832139475),(226,1630361895557521419),(229,972895731106128019),(230,139104932937909),(232,481935193277063238),(234,1121528813467205789),(236,8892339553210977157153),(238,8523377664983972364434),(243,136349643186265),(252,103372345069028729326600283),(256,9335137998014946959541),(266,15385724019312889094170),(267,1062972671993020509),(268,13577920662914649423969),(269,13577938677313427341409),(273,76473413455575531544510496),(294,1269820),(295,1666395640848769063),(309,1139539913106366621),(312,303),(321,220457719136328),(330,7785373783),(335,8892384612848361922761),(340,106390084321065885076029457),(342,139103321718941),(344,71032878391039350506381512),(346,123155504037921),(348,1139534415279685789),(352,458774),(355,1058466323519627468),(357,20803928071),(364,62129386946608),(368,76473450484245341574242449),(380,139104932864145),(382,3579082724901046714385),(383,436899196801646618),(384,6774587279018832520536411041497158),(386,1058466873409249419),(388,15200626076826045120544),(401,9187564045424129376432),(403,1504246261309063238),(406,1504245711217672206),(416,123323420671523352985853984),(425,131957099831405),(428,1121528814205788361),(433,1139543211977171104),(437,68725584355354),(444,113809252556943),(455,136904298848413),(457,68727060275226),(463,916113110199285472259144515624),(474,13356005721448725045327),(480,166033436753934),(483,1540284404713701401),(485,1139543212648005808),(494,131955220553809),(500,136349643120727),(506,36271058496239748084465688),(516,1693419988130267192),(517,1139539913442271385),(518,75263491412736369298186390),(519,1657386792527724592),(523,1657386792527921232),(527,1657452763560935472),(528,123709756219537),(529,1558296054712582170),(530,1558295504352788506),(533,972895730300936330),(538,990912328102002771),(546,1837537373954220104),(551,37480131907821365445066780),(552,1711436585126035516),(571,1085491219214500000),(573,12322888965331752706065),(574,3579078226249758539805),(577,12322888959833724805134),(583,20804591638),(584,1585320401323098192),(585,1657386792527921200),(586,1585320401323032608),(592,1711436585662906428),(593,1657386792259289136),(604,7261360160768925175141195976376392),(606,1612345848116207695),(607,53332488683552),(609,1139543211977138336),(610,8120885273),(611,413),(619,139104597278877),(620,37783396483989687744757812),(622,16980582641),(627,136904701575337),(629,12986944727088460570656),(632,9187564045425672847533),(641,432),(643,420),(655,1711436585663029293),(657,37783101318056363772248104),(661,1117015858796429344),(665,416),(668,428),(671,50583642456090),(673,128657490829387),(677,563009333156724765),(678,68727597654076),(683,53332488618016),(684,15101305032),(686,12766200861180407545948),(700,13872496542762007986201),(707,491546),(708,876604),(710,139104865837229),(714,436899197002973213),(718,6912606222),(719,62129386938385),(720,66527433523256),(721,1711436585126035485),(722,12987016787981636993041),(723,50583642497050),(724,344090),(731,1666400588919488573),(734,68727597629496),(735,463919145969901590),(736,486447589735653418),(737,3948067152569081397327),(738,12987052816778924843040),(739,66194370657973198062354454),(742,13577938677313427013680),(745,1139544860908814445),(746,950354),(747,963853891262013519),(749,876570),(751,66528238829593),(753,508960090113040416),(754,213856219643910),(755,8671005660219421368459),(758,222652312666118),(759,224851335921670),(760,224853617901608),(764,409875950441267222),(765,3547451),(766,16913465461),(770,3514641),(773,3318039),(776,3318043),(777,1135030266030063648),(780,3318049),(781,218256548134952),(783,6912860171),(784,122115158916685927587086376),(787,11142914413087824150566),(789,199027309985900),(790,68727597703197),(791,3547439),(793,3187015),(796,990912329109127370),(797,1058466873409716429),(799,3547447),(803,129207784521866),(804,1139539913039593677),(807,123709488226461),(808,563003285842821152),(812,3210107309380807507974),(814,3318091),(815,222656742391880),(816,563003285842886688),(817,224306009833544),(820,32039633624114613744893962),(823,139104596238397),(827,3514703),(831,3449175),(833,3514711),(838,1135044011470176487),(839,3514715),(841,1085496717980950733),(846,3514721),(847,172631714914333),(848,827042477460455760500823244872),(854,1040455773166624934),(855,6774587278111916776881606179225670),(862,1558296054712647709),(865,1135039054674198608),(866,12987016787981905813536),(870,3481969),(878,1139543212648169648),(879,4612194984015663063088),(883,3449191),(884,544999334170386520),(893,508960090381549647),(895,28455182449),(905,10201260055),(907,108208011521560239842902054),(934,563003285641101341),(936,1139534415481421978),(940,9298172442926029996188),(952,544997684231733304),(961,100949475365906288218857546),(971,13872496542763753201752),(975,69521536658088626178605256),(976,16712081577),(978,130306826485965),(979,131951059804241),(983,1058466873409683663),(993,1040450275608043655),(995,166033436835854),(1004,12684861564),(1011,3099395317540793450536),(1013,1139534415280070816),(1019,1139547609688113333),(1020,9187577559523358728417),(1023,1121530462063755417),(1026,120960977133715),(1032,3416411),(1040,15704318051),(1041,1053968771675086944),(1044,123709018439833),(1047,72543814295617704243101838),(1051,1139543211977072800),(1053,3449203),(1061,126458870366247),(1066,1139531116543705242),(1069,1693419988130209817),(1070,203418040737874),(1072,12987070831177367224352),(1075,132505379938511),(1076,196819494387782),(1078,129207784136843),(1079,1058466322848465038),(1083,132506654998697),(1084,172631714603050),(1089,139103321661585),(1090,139102985822269),(1091,1139544862318485724),(1095,1139547610023583904),(1098,139104060407989),(1100,3416427),(1103,1558298803491651613),(1104,139102986403949),(1111,1085491220020134095),(1114,12766200861180406980634),(1118,1058469622188712090),(1121,1058469622188753101),(1122,1540284404713799705),(1130,123709622509772),(1131,9664323599),(1135,123709890977992),(1137,990912328638890130),(1139,136903694680169),(1141,9187577558973267247304),(1142,1058466322848489614),(1150,123709823721632),(1154,111230473644551600941629537),(1156,1058466322915647686),(1160,1121520013012082833),(1162,123709354016928),(1163,563003285842837578),(1164,139104597278893),(1169,13356005721448725102666),(1171,13825605647),(1175,12765709902292852490266),(1176,76473708761173775380611253),(1178,1121516168412782793),(1179,13577312604388730871887),(1180,12987052816778052313120),(1185,139103322103961),(1186,138553499271261),(1190,118761685926023),(1201,1121523866068074712),(1203,8671005660219488985293),(1204,136904768585881),(1207,9335151511563212128460),(1218,123709823844509),(1221,170430141087763),(1226,76473745650166570851860680),(1228,68727597662237),(1235,139102986149997),(1239,24832139346),(1242,76471494575357100204613680),(1243,981903480452710598),(1246,24832139380),(1250,1121528813467689120),(1253,129207784661199),(1254,123709823770777),(1258,1630361895557636173),(1260,1040450275608510665),(1262,127008761258150),(1269,1085491220020125856),(1270,119861197545673),(1271,9298244509318174744777),(1274,121510733349021),(1282,136903762043084),(1284,1121523315976560841),(1286,136903761952921),(1288,9298280541963484373208),(1289,1135044011470029001),(1292,136904768684185),(1294,138555176919241),(1297,203417436512343),(1302,132502963200081),(1303,130306826453197),(1304,12322906976431257542726),(1306,10469728283),(1307,76171182131347190535864527),(1311,1058466323519676623),(1313,1013430327044595917),(1315,9335174029561080512725),(1318,1139547611365736648),(1319,139104597401773),(1322,9335169523212338495688),(1335,1085491220020134100),(1343,9150666051479267909830),(1351,136904768684193),(1354,3394610784961162330137),(1357,1135044010865787060),(1371,136355885244596),(1381,203425356497012),(1385,136905574121644),(1390,199018853261410),(1391,138553095626845),(1393,1044936275129999447),(1395,1080981022584717456),(1398,12684951709),(1401,16174710961),(1405,1058466322848104590),(1408,1139539913106628796),(1412,1013428127618662560),(1417,126457662332999),(1420,10805313552),(1421,88518270001231),(1422,72543851193611650849718416),(1423,129758144512172),(1428,10805714972),(1432,203425355563111),(1437,16107307057),(1439,138555177099433),(1440,16980091048),(1443,1121528813870399656),(1444,1139547611365474472),(1448,1630371792169033826),(1450,1558298803491717149),(1451,1824026575072108616),(1452,224858248519724),(1453,1058466873409659027),(1455,1058466322915647623),(1457,1121530463808970936),(1461,9335169517714377277593),(1462,1013430876934668495),(1463,16980517037),(1467,1121528813467697312),(1474,20804739113),(1476,1013431426891849881),(1479,1121520016233332893),(1484,21073059900),(1486,1630362445917413455),(1502,203416228552791),(1503,222657211752454),(1504,1121528813870252141),(1509,131953543487632),(1512,1139543212648358057),(1515,101166680875153),(1520,166041959661582),(1527,14631010331),(1528,100949475365906288218857486),(1534,1035941177348661382)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2259379 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x22412888550e85 0x1ec00185fb1732 0x69439381270352 0xc8404b850300ce) (w 0x1cd2001c1230e7a 0x61c25981350d5a 0x65c5df8b99039e 0x1f1c1e0819f0322)) (q (w 0x17ec3178321001e 0x62a007c73d0a06 0x4b400781290596 0x5cc00187370256) (w 0x140c31f80db0e7a 0x155a007c321012e 0xde419e8b5b0872 0x25a203dc86f1212))) (q (q (w 0x144c3a087190f4a 0x1cd40de80cd078e 0x1cec15284c10b52 0x1a0c4e584ab10d2) (w 0x141c37385390d3a 0x1ec044c28d05de 0x2b204bc00f0e72 0x1464329842301e2)) (q (w 0x145c287825f05aa 0x6f40df820f0e7e 0x161c2d4822501da 0x16cc39d81990962) (w 0x18fc29c868f027a 0x2b626386c70a06 0x12fc1ef83bb0109 0x1c9c5aa844106fa)))) (q (q (q (w 0xbfc29c868f015a 0x7042d4408581be 0x14fc15d839b0cd2 0x2514309892f10c2) (w 0x1a3c19080850e86 0xbfc27e85390d3a 0x3c04b87370e72 0x18fc39d81990456)) (q (w 0x77439a40858a06 0x37c0cd80b701ca 0x166423e825e815b 0x186c329839f0062) (w 0xb7c1c48917041e 0x83c0c3865d0bda 0x8ac11381970342 0x16a40df81c1015a))) (q (q (w 0xc8404284b50b0e 0x141c41d85030c7e 0x1cdc39c82ff09fa 0xd4a042c00f012e) (w 0x176a04bc7430d1a 0x3e042873d001e 0xcf4042cb5f011d 0x2bec21984390aae)) (q (w 0x1d02047c2ef002a 0x1e9c066852d1422 0x42c16385570e6a 0xdf43d78a2f0872) (w 0x144c25584b10ae6 0x1a742d481bd0a2e 0xbbc283883b0a72 0x23e0478123015b))))) (q (q (q (q (w 0xf040f4809b0aad 0x50c39380a5028a 0x17ec31781c31732 0x1c2429988990a06) (w 0x12b42db409b8246 0x205bc73b0c56 0x141405c85bb0b8a 0x1f402487c70782)) (q (w 0x2f43058611025e 0x2e1442e885b030e 0x14e434e87410bfa 0x131c370863f0c5e) (w 0x14cc44c85071076 0x96412d814b0386 0x1d0c28185fb1732 0x45c04b80268003))) (q (q (w 0x1d0c5cc80b70002 0x1b1c28185fb0136 0x2264283883b098e 0x1c2439c84190a66) (w 0x171401140018e7a 0x12629c869d097e 0x3c39c808f0001 0x1ce4047873d0bb6)) (q (w 0x10e44d34001801e 0x16542ab840f0e4e 0x1b1c3d3873f1676 0x85c024407d898e) (w 0x2cc25887411682 0x14b407684dd16de 0x23e39b873900fa 0xa2c57982d10ad1)))) (q (q (q (w 0x47c08e80d901ae 0x89411680fb0e32 0x1cec049819901be 0x39c009409387be) (w 0x1cd41c2812107c2 0x12d402480e30e82 0xd3439380510126 0x1a7c39f83df067a)) (q (w 0x251415488610ca2 0x14e434e808f0e86 0x1ce428185fb0c7e 0x3c38480010e6e) (w 0xfc434401389fa 0x18ac2568199007f 0x226428386e70e76 0x174a028c1c30a66))) (q (q (w 0x10742ea85050aea 0x14cc44c84390836 0x1e9c26e87408137 0x14404d85570092) (w 0x2e6412881c30b66 0x1d0205ec5030bf6 0x2dc024873f02a2 0x2f43a189450552)) (q (w 0x1a7425985db1732 0x20ec28185fb0a72 0x1ce429988990a0e 0x4c39e87090e6e) (w 0x2aa000c001001e 0xaa43a1400f8aee 0x4e39b87090e7e 0xd0c36282930601)))))) (q (q (q (q (q (w 0x2ff2055c3e307c2 0x1cd408f83db003a 0xf7c07d80ab0e32 0x19dc39d87330bc6) (w 0x8b406f85390d3a 0x217404a8718803b 0x281407c4095846e 0x25611680950e82)) (q (w 0x133c2f78ae30681 0x1cd44c584bd01ce 0x1a4c0768743012a 0x13f420c801d0e7e) (w 0x1a74399861f0962 0x141c41d86e70a72 0x894116822b01be 0x1cec0cc85030c7e))) (q (q (w 0x2c7c28c80f0803b 0x22c0d580a307ea 0x194407d84390876 0xf742f186c50c26) (w 0x19dc39d84fd0e7e 0x1cdc27584c70d8e 0x1ccc39c85390d3a 0x13c5eb818e812b)) (q (w 0x1c9c38487190f42 0xd141ef80fb0e82 0x184c330800f0d3e 0x2542a481470e86) (w 0x37c116801d0e6e 0x18fc2fd822b044a 0x1ccc39d81990a06 0x13f400084b10e72)))) (q (q (q (w 0x761ee815a801f 0x12bc3528b5900b5 0x15bc12c837d0e6a 0x15dc2a6885d052a) (w 0x20ec281863f096a 0xe440e5404f8a0e 0xdf44d7886c812b 0x3417a842d0866)) (q (w 0x7cc11140a3812a 0x13ac32f862115be 0x1cd43e180a30e6e 0x740f38057170a) (w 0x18fc25a84fd0e82 0xf7c283883b0a06 0x1b1421c85e30742 0x1ccc29c869d0e7e))) (q (q (w 0x32c0d5818e817b 0x20141eb40cb8fee 0x26bc26640cd8722 0xaac4a6842b06fa) (w 0x7c18280cd001a 0x32e283883b0196 0x8ac50c80b9083d 0x19dc1f3808b0e32)) (q (w 0x1b1c281863f0a72 0x63a045c3df098e 0x16543fb872704d6 0x1cd4065873715be) (w 0x10e405e84e70116 0xf742f186c507be 0x1a7439c800f0e7e 0x22e00087330a72))))) (q (q (q (q (w 0x2f4407684ab00d5 0x197c1cd84be80d7 0x15bc25786a316ae 0x1d0449c85fd10ba) (w 0x1d0c03185071076 0x13c2031c5390d3a 0x15d45b18ad304ea 0x137c5a384ab0ade)) (q (w 0x22c0358063167e 0x1ce439985071076 0x427e800f096a 0x15ec28e85f0801f) (w 0x15bc1d089370cc6 0x134402b819513aa 0x1d0441085e30d8a 0x1a74399873b0e7e))) (q (q (w 0x1b9c26386c70a72 0x14cc44c85071076 0xf8c008865880c7 0xdf402f873517e2) (w 0x27542b785730aea 0x1b1441083df038a 0x1ccc39d873f0bc6 0x20ec29c869d0cee)) (q (w 0x4629988990a0e 0x70c5a8803f15b9 0x1da43b288231096 0x226428386e70e7a) (w 0x44031403f8a66 0x439e803f0023 0x18cc350403f801e 0x19dc39b8543033a)))) (q (q (q (w 0x2774019405f8a72 0x34c02f80d5001a 0x79c02b87350f86 0x12d42598741003a) (w 0x10e42f183df07ba 0x14e434e873f0d8a 0x228420b400d8e66 0x344b184cf0d86)) (q (w 0x9440a2872702c2 0x92409183df0872 0x70c2ed85e30d8a 0x1cf4399873f07ba) (w 0x17ec29c869d0966 0x426386c70a06 0x3639c803f001e 0x20ec2c480b700a1))) (q (q (w 0xce29988990a0e 0x95c09280350781 0x16242ed80a504a6 0x1c2201ac5030c5e) (w 0x26c17e851905c2 0x50c39b8543173a 0x14cc44c81230386 0x1d201fc58904a2)) (q (w 0x1d0c0a582590be2 0x2e1401a8727007e 0x14e434e85890bb6 0xd601985030c7e) (w 0xd43a087a1168d 0x3439c87330066 0x4007873d0966 0x7cc43c87e68003))))))) (q (q (q (q (q (q (w 0x111c1d082bd03ea 0x155c36186df0bf6 0x1cfc0e185030bc6 0x5e4056400d8e86) (w 0x5421981310246 0x48c044400f85de 0x3a4384807b0312 0x1a7441d800f0872)) (q (w 0x1ce400085390a0e 0xe0433440358e7e 0x16a417f834b0096 0x28d42ca889f16aa) (w 0xfe29c868f0e4e 0xfc0bc808f0025 0xc8400085390d3a 0x1cdc39f873909fa))) (q (q (w 0x134425c4013806a 0x1cd4071873b1042 0x5641d0844907be 0x1e9c39380e90b4a) (w 0xc840bf81750e12 0x141c37385390d3a 0x1cea01ac73f00ae 0x13143b88735035e)) (q (w 0xd438c81e7046e 0xd639f84b30e82 0x26542ba8a091595 0x10e409882e312de) (w 0x5fc0ba870901d2 0x14e434e873f0966 0xfe00a85071076 0x1c9c05280670455)))) (q (q (q (w 0x176c281863f02f2 0x12c010882e8097 0x1cf402880e3054a 0x8600a85b30966) (w 0xf9c2e381230099 0x1c640108735014e 0x4c39c8035007e 0x2fbc02640218002)) (q (w 0x15d4598403f82f2 0x24d407188eb0e76 0x5d406185071076 0x16942ca83df0e4e) (w 0x1cdc01f87090f4e 0x14e434e873f0042 0x40098739006a 0xd622585a28043))) (q (q (w 0xd43938179004d 0x1bc4010874306a6 0x439c84c70d8e 0x1f0c05140138026) (w 0x7404f87350e76 0x1cfc2f183df0e82 0x10e4283883b0e66 0x16cc27e83dd0aae)) (q (w 0x1ffc09988e2803b 0x12bc2b94021812a 0x197c35786a30772 0x8439a80ab07c6) (w 0x112439b801d048a 0xf7c0ba87270b2a 0x20ec29c869d0cee 0x155c1d084390a0e))))) (q (q (q (q (w 0x1ccc39f85e307ba 0x2cec184401d89fa 0x1cfc09e8179089e 0x89c10885828043) (w 0xf6c1be80df0baa 0x1abc36d828d07a6 0x8439384490506 0x14e433b83df098e)) (q (w 0x155c1d085030c7e 0x1f2010c73f0bc6 0x1cd401085951652 0x1c641f383f107e6) (w 0x178c1ee85b3003a 0x7627e87330e7e 0x235c017859d0531 0xfc433386af1676))) (q (q (w 0x1c64075870907ce 0x374328844702f2 0x13f400e8743003e 0x1a7433b86050002) (w 0xe8426386c70a72 0x1cfc2f183dd0aae 0x7600987330e72 0x5d439380a50c4d)) (q (w 0x140c317800102fe 0x86009801d0e7a 0x63c48c81c30121 0xfc40e684e700be) (w 0x8438c81e707ce 0x178c1ef8011096a 0x155c21c87330e7e 0x1cf4009873907ba)))) (q (q (q (w 0x7439e800d003a 0x4c39c873307ba 0x16244428016801b 0x12c407640118386) (w 0x9e413983ca8027 0xd200bc00d0002 0x5e4393801f145a 0x131c3788743040e)) (q (w 0x1d040f380c4803b 0x9dc07c40218e32 0xc8a013c6931396 0x15d42d6827b047a) (w 0x2b7c30980b5067a 0x15241ef83ed004e 0x14e434e874309fa 0x1cca017c4c70de2))) (q (q (w 0x5bc39b8439001e 0x1cd2007c661097e 0x8400783e7005e 0x7438487430e32) (w 0x12c4000800d002e 0xd6401382b0805f 0x146401283df0e66 0x1d3419e83450e82)) (q (w 0x7c316803504b6 0x12c401781750e4e 0x1c2426386f10e86 0x40068017003a) (w 0x137c1ef8a8e804f 0x1d0c38c8021001e 0x3400b801d0e12 0x1d02007c0270002)))))) (q (q (q (q (q (w 0x18b401a833d1782 0x3c0ba8727003e 0x1d0c26386f1004e 0x3e0068001002e) (w 0x69a00bc5b300a1 0x1cf200ec17504d2 0xbe00780278066 0x5d43848345003d)) (q (w 0x740d8401f82fe 0x76006800116de 0x63c131829f1261 0x174295833d10ee) (w 0x137402484410e6e 0x10e403940338362 0x56c24a805f0e6a 0x12d438483450a56))) (q (q (w 0xd639985390d3a 0x5fc38c81e70081 0x24e401a803f840e 0x14e434e80330e66) (w 0xbc007873d0002 0x345b781b109ba 0x8200ec01d0e4e 0x124225872702ea)) (q (w 0x743a180010e82 0x3c0178117005e 0x5bc3844021801a 0x1c643a0803f03ce) (w 0x84399801f0d1a 0x3c017801d0002 0x93c2044001801a 0x1ce2006c577044a)))) (q (q (q (w 0x8dc2d040018002 0x250c3f5871907be 0x220c2cf8708801f 0x763a0873f09a2) (w 0x1c6411b81990449 0x1ccc281863f003a 0x1cfc39d84d1001e 0x19bc35e400f8e82)) (q (w 0x763938737004a 0x1c643a0823700f1 0x2a007c00f0306 0x3c000400b88aa) (w 0x2c0b18734803f 0x8622a82f9111e 0xbe17780150261 0xce59d89270b39))) (q (q (w 0x1154010817d005e 0x1cec29c868305f2 0x1cec44780328043 0x15645b6403585f2) (w 0xae1ff802b148e 0x1cd401fc2150b4d 0x10401580328083 0x1cdc01a817d17de)) (q (w 0x1cec17c85330042 0x115441080fe8043 0x1cd44108bbc806b 0x1cec01a87370056) (w 0xae01085071076 0xf6c1e980c91639 0x28c439a828d07fe 0xac39983470b86))))) (q (q (q (q (w 0xbe438480350e6e 0x19dc39f873b0e7a 0x84283883b0a72 0x7e000801f0043) (w 0x20a429182b306e9 0x230c0d1810102a6 0xdf41cd83df0e32 0x1e5c11a82370462)) (q (w 0x12c42fe801910ba 0x1bfc366874109a2 0x131c37886e10e86 0x1cfc39d85071076) (w 0x1cd40b487188057 0x640be8a23046e 0x1d043a1816b0bfa 0x141c41d84c70dc2))) (q (q (w 0x7c00cc02b0e6e 0x17f42b7402b8002 0x141c41d873b1042 0x1065c489cc806b) (w 0xae00f802b0069 0x12a42528a1d0ab1 0xffc0db40498826 0x1c9c12d802502be)) (q (w 0x4dc019404b871e 0x2444019404d8e76 0x1d0c39d869f0e4e 0x1d0c025804d0e6e) (w 0x23b2026c5030bf6 0xbc2ac849f010a 0x1460c2817d002a 0x15e393825b0049)))) (q (q (q (w 0x61402b80510065 0x1cec3a1804d02fa 0x10e447e811a809b 0x1c9c05085a30e6e) (w 0x10e42ae4051871e 0xcc488817b026e 0x1d0c1a9873d00a2 0x48c16a84348067)) (q (w 0x20842c389230ae6 0x14cc44c85071076 0x168c39b84390e7a 0x5f439380a104b6) (w 0x1d0c39e83530066 0x14e4347873f0e76 0x131c37885030bf6 0x7c0158033809a))) (q (q (w 0x7c4016401f8002 0xd7406086dd0672 0x9343a8402b8e76 0x221c2e88ab704a2) (w 0xb629684550402 0xac01684b1028d 0xac00b873c8057 0x11d200bc001003e)) (q (w 0x2454253896702ba 0x5aa016c35d01de 0x55c39b802d02fa 0x1d0c39d801f0002) (w 0x1cd2026c0170e82 0xda4241855913d6 0x16740f88477067a 0x1ccc39d80cf124e)))))))) (q (q (q (q (q (q (q (w 0x32028c5390cee 0x1440c18719046e 0x141c31f86e11076 0x1d040268503098e) (w 0x7c000873b0e86 0x59402c400d802e 0x5c0068034809b 0x27143ac8558801b)) (q (w 0x15a00bc1d516ee 0x5c0be874302ae 0x1e7c537405989ba 0x13741ff8a1301ea) (w 0x174053848e80bb 0x16428180570c7e 0x1d0c00b818302fa 0x5e01384dd0e76))) (q (q (w 0x36000801f001a 0x7e39a84c50e31 0x2e3a0800b16d6 0x1cd405382370bf1) (w 0x1fac030871907be 0x2b9c52a40599286 0x1760bb808113da 0xfc20582b917dd)) (q (w 0x14cc02e8735015e 0x1d04005873700b2 0x18452182c68017 0x27641ba4059836e) (w 0x1760408b0911aa 0x10e422b89990e4d 0x131438c84210276 0xdf4461805d0e6a)))) (q (q (q (w 0x1cda02cc0590baa 0x1d0c2fe8059009e 0x2e27e87410016 0x41c1398b010211) (w 0x1314160873501be 0x60c38c823708aa 0x2c426c840880b3 0x1b8441d80d1089a)) (q (w 0x141c29989990726 0x1643a185fd098e 0x8dc0be87270e7e 0x1d0400581830e32) (w 0xfa40218a9480b3 0x1c6411b8735014e 0x2e1403240438e82 0x181431f825301c2))) (q (q (w 0xb0458d8b3b124e 0x1ccc29c8503004a 0x1cdc5f7804300c2 0x1c64393823700b2) (w 0x60c0be81851632 0x3400084850016 0x1c62012c7410e7e 0x1d0c1ef8041018a)) (q (w 0x2f82020c07f036e 0x7a021cb3b124e 0x6c38480810842 0x104399807f0e86) (w 0x7e39e87410e7e 0x2bc1fb813902ed 0x2ba020c9430fd6 0x284393816d0c9e))))) (q (q (q (q (w 0x26da020c0410e86 0x74414684b314fe 0x5dc040833d15ce 0x16639987370e7a) (w 0x1a3c45a82ad17dd 0x16402ec7350a72 0x1bc400f87370082 0x1a3c28185fb098e)) (q (w 0x1663a0873d0a72 0x1ccc02c83b50e85 0x1cfc00f87370082 0x14e4347873d0e82) (w 0x131c37885030bf6 0x8a00fc5331132 0x8e11b85df0af2 0x5422a80a90261))) (q (q (w 0x1b8401185750bfa 0x60c38c817d098e 0x18bc0218741003e 0x5600f81850a06) (w 0x1d0405784b3035d 0x12cc53f83d28047 0x1094057828d06fa 0x1ccc2a18b1b064e)) (q (w 0x5439b8bef0046 0x1a3c00f818302fa 0x1d0401285390cee 0x8e00680010e7e) (w 0x1c5a012c0070e69 0x141c37381991396 0x439d80070962 0xde01b874280b3)))) (q (q (q (w 0x7c439387d904f9 0x146416a8493113e 0x12ac0e4850f0c8e 0x86438b81030bce) (w 0x8b42ba8a4f0332 0x1ba436386e71022 0x131c2838533018e 0xdc2d980590e6e)) (q (w 0x1c0b3873f09a2 0x1ce43a083e50e76 0x63a01bc001004a 0x14b400488950166) (w 0x1660008b6f0013 0x2ec1bf80e7029d 0x17542df861f0cee 0x272c399853900e2))) (q (q (w 0x13f439d84b10bfa 0x10642a4874107ca 0x1ce401b80590e86 0xda02cc001004a) (w 0x17f451140138026 0x27404c81ec806f 0x20ec009803680bf 0x9402c87370a0e)) (q (w 0x283447340138002 0x1ccc1168719097a 0x272c11280f700b3 0x9400384b10c92) (w 0x140c31f873b0332 0x4c00085070dce 0x17bc222803c80c7 0x8944c584d509a6)))))) (q (q (q (q (q (w 0x11c0cc84bd010e 0x2fc43c183c701e6 0x28dc3998b1307ba 0x164c39d80070962) (w 0x18fc26386f10d2e 0x141c373867f0a06 0x9439c85390cee 0x403187430e7e)) (q (w 0x1dc2e7403d8026 0xfc2ba8bef0fb2 0x1cdc39c80251446 0x20ec299803f8b66) (w 0xd3c25140478a0e 0x8e40b884d503f6 0x2efc00286450c2e 0x664112822b01ce))) (q (q (w 0x2314096812b0afa 0x941c2836b1446 0x11c3a18057027a 0x1cec39f803d0e6e) (w 0x18fc26386c70b26 0x141c41d867f0a06 0x1600980010e72 0x3dc34989cb00b1)) (q (w 0x140c31f84b1044a 0x66401285070dce 0x1cec0008013000a 0x4544338092807b) (w 0x11ec02f87330922 0x1794206861502e2 0x8b438c80df01ce 0x89407b822b025a)))) (q (q (q (w 0x131c34b800706d6 0x262c29c86770c5e 0x18fc39d81670332 0x4f44a287370a06) (w 0x1d0c39c803d00ae 0x94009800509ba 0x482002c0270002 0x6e43d74013870a)) (q (w 0x7cc31040279396 0x1f640b889b50c32 0x16cc01283e5027a 0x161a01ec5071076) (w 0x26d202cc1490282 0x1c9c3ec803d03ee 0x9c39986fb00b2 0x20ec5c2803f0076))) (q (q (w 0x141c29984c50c7e 0x1427e84b50a06 0x4012873907ca 0x2439f403d8b66) (w 0x1d04000858d007a 0x6fc12c82488013 0x17ec41d82310062 0x140c28385bd0c7e)) (q (w 0xf9400487430bfa 0x12d400080250e82 0x2600284fd0e72 0x9ac0468b490b9d) (w 0x16b2018c5b30fb2 0x25a450684e5149a 0xc407e403d848a 0x192401d803d056a))))) (q (q (q (q (w 0x141c299883b007e 0x27d2018c00702ce 0x9e01382ef00de 0x9f426781f105b1) (w 0x60201ec24512d2 0xa3c0c980b9045e 0x1c4c1e380f70582 0x18fc36381670e32)) (q (w 0x3cc283867f0a06 0x16601284c70d2e 0x16401e845f0c75 0x2bb4013873307ba) (w 0x141c41d800702ce 0xba450640278e7e 0x6f42ba85130b5a 0x91428c82490942))) (q (q (w 0x3f422585a304b6 0x2a6a01ec7390e4e 0x128c13e84cf1796 0xad43d38b3b048a) (w 0x1ce40b3873f004e 0x17ec01e8aed0d8e 0x1d0c26386f10a06 0x240008031167e)) (q (w 0x4340ec4027800a 0x9c26f81190e26 0x1d0c003803d15da 0x1bc40048031167e) (w 0x1428185fb098e 0x632013c001004a 0x4c1b580e5025a 0x141c41d80270e6e)))) (q (q (q (w 0x1d0c27e84b5004a 0x400280090062 0x7c402287c68013 0x8b4307827d025e) (w 0x21742de861b070e 0x1d0c2fe814b0a3e 0x1bc40e184190286 0x20ec281862f098e)) (q (w 0x1d0429988990a0e 0x1c9c2c482510246 0x1cdc01f8036804f 0x16245c2813f004e) (w 0x14cc39e81670bb6 0x141c41d85030c7e 0x9439c874107ca 0x42013c0010012))) (q (q (w 0xc6000873d0076 0xc01484cf1209 0x54436385db167e 0x14cc44c8add0956) (w 0x54410d84c7012e 0xc404b8add0956 0x1b1c39e873902ce 0x242998899098e)) (q (w 0xe00280270002 0xc600180470001 0xa3412283c70e31 0xcf40f8833304fa) (w 0xa426786c30b9a 0xb540a8821b011a 0x141412884ab0e66 0x25c2288add0b82))))))) (q (q (q (q (q (q (w 0x1cdc0188743128a 0x19fc44c80270006 0x141c29986c70de2 0x2439e81c3098e) (w 0x401281670e72 0x18e40344001800a 0x422a82ef00c2 0xc008873c8007)) (q (w 0xe006800108aa 0x4e451f8985005d 0x4177806d00aa 0x1c9c12d8588800b) (w 0x1cf40008015071e 0x177c3a04009800a 0x22bc1ef81170bfa 0x43c4f7871911be))) (q (q (w 0x400287430012 0xe00680030013 0x1a3c00e846b09ad 0xe3c02b40118a72) (w 0x15d40088743006e 0x18439a8a23070a 0x4283883b0e6e 0x4a008c003001a)) (q (w 0x4e0828735014e 0x1d0411b8053015d 0x250c38c84b30026 0x110c37885a28027) (w 0xd4c1c78727098e 0x1cdc00987430046 0x400680110006 0x1a3c2fd80a0802b)))) (q (q (q (w 0x14e428187270de2 0x1d0c00a8113098e 0xc39e87370026 0xe000800d0022) (w 0x223c41b800b001d 0x4600181670002 0x57c39d802d0031 0x1c0b380010096)) (q (w 0x4e00887430006 0x1a7c01b838f0e4d 0x20ec00980050e6e 0x1d0c28185070bf6) (w 0xc01280010022 0x20dc00f800e800b 0xd2008c001111e 0x44000804d0066))) (q (q (w 0x1c9c1c787408027 0x2439b80a10082 0x1cf400887430026 0x1a3c26386f102ce) (w 0x1428185fb0a72 0x3a001c0030002 0x2a002c0010056 0x26000802302ce)) (q (w 0x14283883b00d6 0x640b38050800b 0x1cd2005c001001a 0x1c64262823700b6) (w 0x217439b837d021e 0x20ec0058009009e 0x1d0c28185070c7e 0xc0008741000a))))) (q (q (q (q (w 0x20c0a6400589fa 0x8438481f7068e 0x426e82f90e7e 0x140c31780030e66) (w 0x5c0194009800a 0x2cec1a3814c8017 0x409b87090106 0x4639f85030c5e)) (q (w 0x156425283ff03f1 0x1cdc02b8b8f143a 0xc39980490022 0x2c3a185390d06) (w 0x4600280010012 0x9dc25188bd02a9 0x15c1c981231676 0x5f40c28b1b0e4e))) (q (q (w 0xc399873f0022 0x143a184c70d8e 0x2d1a008c0010012 0x443fc8575137a) (w 0x20ec004800b167e 0x1600080050a0e 0x249a004c00f0001 0x150c2eb832d1106)) (q (w 0x1ccc3a0873b1626 0xc004800106c6 0x59c00285390cee 0x1e0068025000e) (w 0x1e00380050069 0x40118167003d 0x172004c005000e 0x2400084c306c6)))) (q (q (q (w 0x29a005c003000a 0xc22a822700e6 0x2400285030c7e 0x60c38c8237000e) (w 0x363a080010016 0x5f40068bef0bb5 0x4002873d0016 0x244f780be8017)) (q (w 0x1c002800b0002 0x3e01c84a4801b 0x1c9c31f80a50449 0x1c6411b800f02fa) (w 0x140c39e87410e86 0x400489ef11be 0x3400380050016 0x2bc0888726801f))) (q (q (w 0x1d0c2ac87370142 0x131c378873d0e82 0x140c2fd85390d1e 0x244f7800d001e) (w 0x2c0038001000a 0x141388042800f 0x400382f90006 0x2e00d87088013)) (q (w 0x2444005400d826e 0x1cdc2a1854b0e4e 0xd4c39f873d001a 0x6c58c400b8e86) (w 0x1ccc39f87430016 0x1400184850e7a 0xe00380010012 0x140018117002d)))))) (w 0x70002 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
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
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h55 h57 h59 h61 h95 h96 h97 h114
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u93 := (R u127 (R u96 (R u95 Z1583 95) 96) 127)
  have u91 := (R u127 (R u96 (R u95 Z1586 95) 96) 127)
  have u87 := (R u127 (R u96 (R u95 Z1588 95) 96) 127)
  have u79 := (R u127 (R u96 (R u95 Z1589 95) 96) 127)
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u23 := (R (R (R Z3963 u15 15) u79 79) u87 87)
  have u27 := (R (R (R Z3964 u15 15) u79 79) u91 91)
  have u29 := (R (R (R Z3965 u15 15) u79 79) u93 93)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have u25 := (R u57 (R u29 (R u27 Z1248 27) 29) 57)
  have good : Claims4 f s2259379 := ⟨⟨⟨⟨⟨(R u1 Z8 1),(R u96 Z1223 96),Z2256,Z3385⟩,⟨Z307,(R u34 Z1723 34),(R u63 Z2396 63),Z3721⟩,⟨Z593,(R u34 Z1910 34),(R (R Z2721 u55 55) u61 61),Z3883⟩,⟨Z821,(R u57 Z2070 57),Z2978,Z4167⟩⟩,⟨⟨(R u65 Z126 65),(R u82 Z1334 82),(R Z2299 u61 61),Z3495⟩,⟨Z377,Z1780,Z2479,Z3765⟩,⟨Z617,Z1958,Z2767,Z3936⟩,⟨(R u18 Z972 18),(R u34 Z2128 34),(R Z3096 u59 59),(R u18 Z972 18)⟩⟩,⟨⟨(R Z190 u66 66),(R u96 Z1437 96),Z2333,Z3582⟩,⟨(R u65 Z434 65),(R u98 Z1827 98),Z2623,Z3813⟩,⟨Z675,Z2016,(R Z2801 u114 114),(R (R Z3979 u15 15) u79 79)⟩,⟨(R u29 (R u23 Z1037 23) 29),Z2183,(R Z3200 u61 61),(R u29 (R u23 Z1037 23) 29)⟩⟩,⟨⟨Z244,(R u96 Z1538 96),Z2365,Z3639⟩,⟨(R u27 Z515 27),(R Z1877 u33 33),Z2679,Z3858⟩,⟨Z720,Z2047,(R (R Z2906 u119 119) u128 128),Z4131⟩,⟨(R u82 Z1120 82),Z2224,(R u63 Z3270 63),(R u82 Z1120 82)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z1231 u87 87),Z2261,Z3410⟩,⟨(R Z322 u15 15),(R u98 Z1739 98),Z2446,Z3733⟩,⟨Z599,(R u34 Z1922 34),Z2732,(R (R Z3897 u15 15) u79 79)⟩,⟨(R u82 Z906 82),(R u57 Z2083 57),Z3010,(R u82 Z906 82)⟩⟩,⟨⟨(R u65 Z130 65),(R (R (R u27 Z1366 27) u31 31) u59 59),Z2309,Z3539⟩,⟨Z391,Z1791,(R (R Z2486 u111 111) u128 128),Z3786⟩,⟨(R u29 Z628 29),(R Z1982 u55 55),(R Z2778 u50 50),Z3951⟩,⟨(R u82 Z997 82),(R u98 Z2152 98),(R (R Z3118 u123 123) u128 128),(R u82 Z997 82)⟩⟩,⟨⟨(R u1 Z212 1),(R (R (R u29 (R Z1469 u25 25) 29) u31 31) u61 61),Z2344,Z3591⟩,⟨(R u65 Z447 65),(R u98 Z1837 98),(R Z2644 u123 123),Z3827⟩,⟨Z687,Z2025,Z2859,Z4108⟩,⟨(R (R (R Z1070 u81 81) u87 87) u93 93),(R Z2196 u59 59),Z3223,(R (R (R Z1070 u81 81) u87 87) u93 93)⟩⟩,⟨⟨Z275,(R u96 Z1542 96),Z2370,Z3661⟩,⟨(R Z534 u15 15),Z1886,Z2683,Z3862⟩,⟨Z788,Z2054,(R (R Z2910 u119 119) u128 128),Z4137⟩,⟨(R (R (R u23 Z1151 23) u31 31) u55 55),Z2233,Z3319,(R (R (R u23 Z1151 23) u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u18 Z1303 18),Z2267,Z3447⟩,⟨(R (R Z350 u79 79) u87 87),Z1752,Z2456,Z3741⟩,⟨Z606,(R u98 Z1938 98),(R Z2749 u119 119),Z3913⟩,⟨Z917,Z2103,(R (R Z3016 u114 114) u121 121),Z917⟩⟩,⟨⟨Z172,(R u27 Z1398 27),(R (R Z2325 u111 111) u125 125),Z3546⟩,⟨Z403,(R Z1796 u97 97),(R (R (R (R Z2538 u81 81) u97 97) u114 114) u121 121),Z3799⟩,⟨Z651,Z1997,Z2783,Z3960⟩,⟨(R u82 Z1007 82),(R u98 Z2161 98),(R (R Z3122 u123 123) u128 128),(R u82 Z1007 82)⟩⟩,⟨⟨(R u65 Z226 65),Z1500,Z2356,Z3596⟩,⟨Z471,(R u98 Z1841 98),Z2652,Z3832⟩,⟨Z700,Z2039,(R Z2880 u55 55),Z4113⟩,⟨(R u18 Z1089 18),Z2211,(R (R Z3227 u125 125) u128 128),(R u18 Z1089 18)⟩⟩,⟨⟨Z287,(R u96 (R u95 Z1634 95) 96),Z2376,Z3680⟩,⟨(R (R Z561 u79 79) u91 91),Z1893,Z2693,Z3873⟩,⟨(R (R Z798 u15 15) u32 32),Z2058,(R (R (R u57 (R Z2935 u25 25) 57) u59 59) u61 61),Z4154⟩,⟨Z1182,Z2241,Z3328,Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u82 Z1328 82),Z2276,Z3473⟩,⟨Z362,(R Z1770 u33 33),Z2461,Z3759⟩,⟨Z612,(R u98 Z1948 98),Z2753,(R (R Z3919 u15 15) u79 79)⟩,⟨(R u27 (R u23 Z935 23) 27),(R (R Z2116 u97 97) u121 121),Z3087,(R u27 (R u23 Z935 23) 27)⟩⟩,⟨⟨Z185,(R Z1420 u32 32),Z2329,Z3575⟩,⟨(R u1 Z417 1),(R u34 Z1802 34),(R (R Z2615 u55 55) u59 59),Z3806⟩,⟨(R (R Z668 u79 79) u93 93),(R (R Z2009 u111 111) u119 119),Z2793,(R (R Z3972 u15 15) u79 79)⟩,⟨(R u82 Z1012 82),Z2172,Z3196,(R u82 Z1012 82)⟩⟩,⟨⟨(R u65 Z233 65),(R u29 Z1509 29),Z2361,Z3632⟩,⟨Z498,Z1866,Z2664,Z3841⟩,⟨Z715,Z2043,Z2897,Z4124⟩,⟨(R u82 Z1109 82),(R Z2220 u123 123),(R u63 Z3265 63),(R u82 Z1109 82)⟩⟩,⟨⟨(R Z298 u66 66),(R u96 (R u95 Z1640 95) 96),(R u63 Z2385 63),Z3688⟩,⟨Z572,(R Z1901 u97 97),(R Z2697 u114 114),Z3879⟩,⟨(R u96 Z817 96),Z2062,(R u57 Z2968 57),Z4160⟩,⟨Z1198,Z2252,Z3337,Z1198⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u96 Z1225 96),Z2257,Z3392⟩,⟨(R u23 Z310 23),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u63 Z2399 63),Z3722⟩,⟨Z594,(R u34 Z1911 34),(R (R Z2722 u55 55) u61 61),Z3884⟩,⟨(R u96 Z822 96),(R u57 Z2074 57),(R Z2991 u50 50),(R u96 Z822 96)⟩⟩,⟨⟨(R u65 Z127 65),Z1337,(R Z2300 u61 61),Z3496⟩,⟨Z378,Z1781,(R (R Z2482 u111 111) u128 128),Z3773⟩,⟨Z618,Z1959,Z2768,Z3938⟩,⟨(R u18 Z981 18),(R u98 Z2145 98),Z3111,(R u18 Z981 18)⟩⟩,⟨⟨(R Z191 u66 66),(R u96 Z1438 96),Z2339,Z3585⟩,⟨(R u65 Z437 65),(R u98 Z1828 98),(R (R Z2641 u119 119) u123 123),Z3816⟩,⟨Z678,Z2019,(R Z2802 u114 114),(R (R Z3980 u15 15) u79 79)⟩,⟨(R u29 (R u23 Z1038 23) 29),(R Z2191 u59 59),(R Z3201 u61 61),(R u29 (R u23 Z1038 23) 29)⟩⟩,⟨⟨Z247,(R u96 Z1539 96),Z2367,Z3641⟩,⟨(R u27 Z522 27),Z1880,Z2680,Z3859⟩,⟨Z721,Z2051,(R (R Z2907 u119 119) u128 128),Z4132⟩,⟨Z1126,Z2228,(R u63 Z3272 63),Z1126⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R (R Z1287 u81 81) u91 91) u93 93) u121 121),Z2262,Z3428⟩,⟨Z330,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2448,Z3735⟩,⟨Z600,(R u98 Z1932 98),Z2733,Z3906⟩,⟨(R u82 Z907 82),Z2091,(R (R Z3012 u114 114) u121 121),(R u82 Z907 82)⟩⟩,⟨⟨Z139,(R (R (R u27 (R Z1367 u25 25) 27) u31 31) u59 59),Z2320,Z3540⟩,⟨Z398,Z1792,Z2488,Z3787⟩,⟨(R u29 Z637 29),(R Z1983 u55 55),(R Z2779 u50 50),Z3952⟩,⟨(R u82 Z998 82),(R u98 Z2154 98),(R (R Z3119 u123 123) u128 128),(R u82 Z998 82)⟩⟩,⟨⟨(R u1 Z213 1),(R (R (R u29 (R Z1470 u25 25) 29) u31 31) u61 61),Z2345,Z3593⟩,⟨(R u65 Z449 65),(R u98 Z1838 98),(R (R Z2645 u119 119) u123 123),Z3828⟩,⟨Z690,Z2028,Z2870,Z4109⟩,⟨(R (R (R Z1071 u81 81) u87 87) u93 93),Z2198,(R (R Z3224 u125 125) u128 128),(R (R (R Z1071 u81 81) u87 87) u93 93)⟩⟩,⟨⟨Z276,Z1546,Z2371,Z3663⟩,⟨Z542,Z1887,Z2690,Z3864⟩,⟨Z790,Z2055,(R Z2911 u128 128),Z4139⟩,⟨(R (R (R u23 Z1153 23) u31 31) u55 55),Z2235,Z3321,(R (R (R u23 Z1153 23) u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u18 Z1306 18),Z2268,Z3456⟩,⟨(R (R Z351 u79 79) u87 87),Z1763,Z2458,Z3745⟩,⟨Z607,(R u98 Z1942 98),(R (R Z2750 u119 119) u125 125),Z3914⟩,⟨(R u27 (R u23 Z922 23) 27),(R Z2112 u97 97),Z3071,(R u27 (R u23 Z922 23) 27)⟩⟩,⟨⟨Z175,(R u27 Z1402 27),(R (R Z2326 u111 111) u125 125),Z3564⟩,⟨Z404,Z1799,(R (R (R (R Z2539 u81 81) u97 97) u114 114) u121 121),Z3801⟩,⟨Z653,(R (R Z2005 u111 111) u119 119),Z2787,(R (R Z3969 u15 15) u79 79)⟩,⟨(R u82 Z1008 82),Z2166,Z3177,(R u82 Z1008 82)⟩⟩,⟨⟨(R u65 Z227 65),(R u29 Z1506 29),Z2357,Z3601⟩,⟨Z486,Z1850,Z2653,Z3833⟩,⟨Z703,Z2040,(R Z2881 u55 55),Z4114⟩,⟨(R u18 Z1094 18),(R (R Z2217 u111 111) u123 123),(R Z3228 u125 125),(R u18 Z1094 18)⟩⟩,⟨⟨Z288,(R u96 (R u95 Z1635 95) 96),Z2377,Z3683⟩,⟨(R (R Z563 u79 79) u91 91),Z1894,(R Z2694 u114 114),Z3874⟩,⟨Z814,Z2059,(R (R (R u57 (R Z2938 u25 25) 57) u59 59) u61 61),Z4156⟩,⟨(R u23 Z1186 23),Z2242,Z3331,(R u23 Z1186 23)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u82 Z1329 82),Z2283,Z3488⟩,⟨Z363,Z1777,Z2472,Z3761⟩,⟨Z613,(R u98 Z1949 98),Z2755,Z3929⟩,⟨(R (R (R Z964 u81 81) u87 87) u91 91),(R u34 Z2119 34),(R Z3092 u59 59),(R (R (R Z964 u81 81) u87 87) u91 91)⟩⟩,⟨⟨Z186,(R u96 Z1432 96),Z2330,Z3577⟩,⟨(R u1 Z421 1),(R u34 Z1810 34),(R (R Z2616 u55 55) u59 59),Z3808⟩,⟨(R (R Z670 u79 79) u93 93),(R (R Z2010 u111 111) u119 119),Z2794,(R (R Z3975 u15 15) u79 79)⟩,⟨Z1021,Z2174,Z3197,Z1021⟩⟩,⟨⟨(R u65 Z237 65),(R u29 Z1510 29),Z2362,Z3633⟩,⟨(R Z509 u66 66),Z1867,Z2665,Z3847⟩,⟨Z716,Z2044,Z2898,Z4127⟩,⟨(R u82 Z1114 82),(R (R Z2221 u111 111) u123 123),(R u63 Z3266 63),(R u82 Z1114 82)⟩⟩,⟨⟨Z300,(R u96 Z1649 96),(R u63 Z2388 63),Z3716⟩,⟨Z575,(R Z1903 u97 97),(R Z2699 u114 114),Z3880⟩,⟨Z818,Z2063,(R u57 Z2969 57),Z4161⟩,⟨Z1201,Z2253,Z3339,Z1201⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u96 Z1226 96),Z2258,Z3397⟩,⟨(R u23 Z316 23),(R u98 Z1735 98),Z2435,Z3724⟩,⟨Z595,(R u34 Z1916 34),(R (R Z2724 u55 55) u61 61),Z3885⟩,⟨(R u96 Z823 96),(R u57 Z2076 57),Z3003,(R u96 Z823 96)⟩⟩,⟨⟨(R u65 Z128 65),(R (R (R u27 (R Z1363 u25 25) 27) u31 31) u59 59),(R Z2302 u61 61),Z3536⟩,⟨Z384,Z1789,(R (R Z2484 u111 111) u128 128),Z3774⟩,⟨(R u29 Z624 29),Z1969,Z2773,Z3939⟩,⟨(R u18 Z983 18),(R u98 Z2148 98),Z3112,(R u18 Z983 18)⟩⟩,⟨⟨(R u1 Z205 1),(R u96 Z1439 96),Z2341,Z3586⟩,⟨(R u65 Z441 65),(R u98 Z1829 98),(R (R Z2642 u119 119) u123 123),Z3823⟩,⟨Z681,Z2020,(R Z2804 u114 114),Z4104⟩,⟨(R u29 Z1043 29),(R Z2193 u59 59),Z3220,(R u29 Z1043 29)⟩⟩,⟨⟨Z249,(R u96 Z1540 96),Z2368,Z3642⟩,⟨(R u27 Z528 27),Z1881,Z2681,Z3860⟩,⟨Z723,Z2052,(R Z2908 u119 119),Z4135⟩,⟨(R u23 Z1130 23),Z2229,Z3317,(R u23 Z1130 23)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1288,Z2265,Z3437⟩,⟨Z333,Z1746,Z2450,Z3738⟩,⟨Z601,(R u98 Z1936 98),(R (R Z2747 u119 119) u125 125),Z3908⟩,⟨(R u82 Z910 82),Z2094,(R (R Z3013 u114 114) u121 121),(R u82 Z910 82)⟩⟩,⟨⟨Z141,Z1394,(R (R Z2323 u111 111) u125 125),Z3542⟩,⟨Z400,(R Z1794 u97 97),(R u57 Z2499 57),Z3789⟩,⟨(R u29 Z638 29),(R Z1984 u55 55),Z2781,Z3957⟩,⟨(R u82 Z999 82),(R u98 Z2157 98),(R (R Z3120 u123 123) u128 128),(R u82 Z999 82)⟩⟩,⟨⟨(R u65 Z221 65),(R (R (R u29 Z1471 29) u31 31) u61 61),Z2348,Z3594⟩,⟨(R u65 Z450 65),(R u98 Z1839 98),(R (R Z2646 u119 119) u123 123),Z3829⟩,⟨Z694,Z2029,Z2872,Z4110⟩,⟨(R (R (R Z1075 u81 81) u87 87) u93 93),Z2200,(R (R Z3225 u125 125) u128 128),(R (R (R Z1075 u81 81) u87 87) u93 93)⟩⟩,⟨⟨Z281,(R Z1551 u93 93),Z2374,Z3668⟩,⟨Z547,Z1888,Z2691,Z3866⟩,⟨Z792,Z2056,(R (R (R u57 Z2933 57) u59 59) u61 61),Z4140⟩,⟨(R (R (R u23 Z1154 23) u31 31) u55 55),Z2236,Z3325,(R (R (R u23 Z1154 23) u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z1311 u25 25),Z2269,Z3469⟩,⟨(R (R Z352 u79 79) u87 87),Z1764,Z2459,Z3756⟩,⟨Z608,(R u98 Z1943 98),(R Z2751 u125 125),Z3916⟩,⟨(R u27 Z926 27),(R (R Z2114 u97 97) u121 121),Z3085,(R u27 Z926 27)⟩⟩,⟨⟨Z176,(R u27 Z1403 27),(R Z2327 u125 125),Z3572⟩,⟨Z405,(R u34 Z1800 34),Z2594,Z3803⟩,⟨(R (R Z665 u79 79) u93 93),(R Z2006 u111 111),Z2788,(R (R Z3970 u15 15) u79 79)⟩,⟨(R u82 Z1009 82),Z2170,Z3194,(R u82 Z1009 82)⟩⟩,⟨⟨(R u65 Z231 65),(R u29 Z1507 29),Z2358,Z3613⟩,⟨Z489,Z1852,Z2654,Z3835⟩,⟨Z704,Z2041,(R Z2883 u55 55),Z4115⟩,⟨(R u82 Z1103 82),(R Z2218 u111 111),(R u63 Z3235 63),(R u82 Z1103 82)⟩⟩,⟨⟨Z293,(R u96 (R u95 Z1637 95) 96),Z2380,Z3684⟩,⟨(R (R Z564 u79 79) u91 91),Z1898,(R Z2695 u114 114),Z3875⟩,⟨(R u96 Z815 96),Z2060,Z2965,Z4157⟩,⟨(R u23 Z1189 23),Z2247,Z3333,(R u23 Z1189 23)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u82 Z1331 82),Z2285,Z3489⟩,⟨Z373,Z1778,Z2474,Z3762⟩,⟨Z614,(R u98 Z1950 98),Z2757,Z3930⟩,⟨(R (R (R Z969 u81 81) u87 87) u91 91),(R u34 Z2122 34),(R Z3093 u59 59),(R (R (R Z969 u81 81) u87 87) u91 91)⟩⟩,⟨⟨Z187,(R u96 Z1433 96),Z2331,Z3578⟩,⟨(R u1 Z424 1),(R u34 Z1813 34),(R (R Z2619 u55 55) u59 59),Z3809⟩,⟨Z671,Z2011,Z2795,(R (R Z3976 u15 15) u79 79)⟩,⟨Z1023,Z2177,(R Z3198 u61 61),Z1023⟩⟩,⟨⟨(R u65 Z238 65),Z1519,Z2363,Z3635⟩,⟨(R Z510 u66 66),Z1868,(R Z2673 u50 50),Z3849⟩,⟨Z718,Z2045,Z2901,Z4128⟩,⟨(R u82 Z1115 82),(R (R Z2222 u111 111) u123 123),(R u63 Z3267 63),(R u82 Z1115 82)⟩⟩,⟨⟨(R u23 Z303 23),(R (R u96 Z1658 96) u128 128),(R u63 Z2390 63),Z3718⟩,⟨Z584,Z1905,Z2700,Z3881⟩,⟨(R u96 Z819 96),Z2064,(R u57 Z2972 57),Z4163⟩,⟨(R Z1208 u32 32),Z2254,Z3341,(R Z1208 u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u96 Z1228 96),Z2259,Z3408⟩,⟨(R u23 Z319 23),(R u98 Z1736 98),Z2440,Z3726⟩,⟨Z597,(R u34 Z1917 34),(R (R Z2726 u55 55) u61 61),Z3886⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u57 Z2080 57),Z3004,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩⟩,⟨⟨(R u65 Z129 65),(R (R (R u27 (R Z1364 u25 25) 27) u31 31) u59 59),Z2307,Z3538⟩,⟨Z387,Z1790,(R (R Z2485 u111 111) u128 128),Z3784⟩,⟨(R u29 Z626 29),(R Z1979 u55 55),(R Z2776 u50 50),(R (R Z3940 u15 15) u79 79)⟩,⟨(R u18 Z985 18),(R u98 Z2151 98),Z3117,(R u18 Z985 18)⟩⟩,⟨⟨(R u1 Z207 1),(R u29 Z1455 29),Z2343,Z3589⟩,⟨(R u65 Z443 65),(R u98 Z1836 98),(R Z2643 u119 119),Z3826⟩,⟨Z683,Z2021,(R Z2805 u114 114),Z4105⟩,⟨Z1059,(R Z2195 u59 59),Z3221,Z1059⟩⟩,⟨⟨Z261,(R u96 Z1541 96),Z2369,Z3644⟩,⟨(R u27 Z532 27),Z1882,Z2682,Z3861⟩,⟨Z777,Z2053,(R (R Z2909 u119 119) u128 128),Z4136⟩,⟨(R u23 Z1141 23),Z2230,Z3318,(R u23 Z1141 23)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u18 Z1299 18),Z2266,Z3445⟩,⟨(R (R Z347 u79 79) u87 87),Z1751,Z2453,Z3739⟩,⟨Z605,(R u98 Z1937 98),(R (R Z2748 u119 119) u125 125),Z3909⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2097,(R (R Z3015 u114 114) u121 121),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩⟩,⟨⟨Z146,(R u27 Z1397 27),(R Z2324 u111 111),Z3543⟩,⟨Z401,(R Z1795 u97 97),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3792⟩,⟨(R Z640 u15 15),Z1985,Z2782,Z3959⟩,⟨(R u82 Z1000 82),(R u98 Z2160 98),(R Z3121 u123 123),(R u82 Z1000 82)⟩⟩,⟨⟨(R u65 Z225 65),(R (R (R u29 (R Z1473 u25 25) 29) u31 31) u61 61),Z2354,Z3595⟩,⟨Z460,(R u98 Z1840 98),Z2647,Z3830⟩,⟨Z695,Z2031,Z2875,Z4112⟩,⟨(R u18 Z1087 18),Z2205,(R (R Z3226 u125 125) u128 128),(R u18 Z1087 18)⟩⟩,⟨⟨Z282,(R u96 (R u95 Z1633 95) 96),Z2375,Z3670⟩,⟨(R (R Z559 u79 79) u91 91),Z1892,Z2692,Z3868⟩,⟨Z795,Z2057,(R (R (R u57 (R Z2934 u25 25) 57) u59 59) u61 61),Z4153⟩,⟨(R (R (R u23 Z1155 23) u31 31) u55 55),Z2240,Z3327,(R (R (R u23 Z1155 23) u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u82 Z1325 82),Z2273,Z3471⟩,⟨Z353,(R Z1768 u33 33),Z2460,Z3758⟩,⟨Z611,(R u98 Z1944 98),(R (R Z2752 u119 119) u125 125),Z3917⟩,⟨(R u27 (R u23 Z934 23) 27),(R (R Z2115 u97 97) u121 121),Z3086,(R u27 (R u23 Z934 23) 27)⟩⟩,⟨⟨Z184,(R u27 Z1404 27),(R (R Z2328 u111 111) u125 125),Z3574⟩,⟨Z406,(R u34 Z1801 34),Z2598,Z3805⟩,⟨(R (R Z667 u79 79) u93 93),(R (R Z2008 u111 111) u119 119),Z2789,(R (R Z3971 u15 15) u79 79)⟩,⟨(R u82 Z1011 82),Z2171,Z3195,(R u82 Z1011 82)⟩⟩,⟨⟨(R u65 Z232 65),(R u29 Z1508 29),Z2359,Z3620⟩,⟨Z497,Z1854,Z2656,Z3837⟩,⟨Z714,Z2042,(R Z2884 u55 55),Z4122⟩,⟨(R u82 Z1107 82),(R (R Z2219 u111 111) u123 123),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),(R u82 Z1107 82)⟩⟩,⟨⟨(R Z296 u66 66),(R u96 (R u95 Z1638 95) 96),Z2381,Z3686⟩,⟨Z571,(R Z1900 u97 97),(R Z2696 u114 114),Z3876⟩,⟨Z816,Z2061,(R u57 Z2966 57),Z4158⟩,⟨(R u23 Z1192 23),Z2250,Z3335,(R u23 Z1192 23)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u82 Z1332 82),(R Z2297 u61 61),Z3491⟩,⟨Z376,Z1779,Z2476,Z3763⟩,⟨Z616,Z1955,Z2762,Z3931⟩,⟨(R u18 Z971 18),(R u34 Z2125 34),(R Z3094 u59 59),(R u18 Z971 18)⟩⟩,⟨⟨(R Z188 u66 66),Z1436,Z2332,Z3579⟩,⟨(R Z429 u25 25),(R u98 Z1826 98),(R (R Z2620 u55 55) u59 59),Z3810⟩,⟨Z674,Z2013,Z2799,(R (R Z3977 u15 15) u79 79)⟩,⟨(R u29 (R u23 Z1025 23) 29),Z2179,(R Z3199 u61 61),(R u29 (R u23 Z1025 23) 29)⟩⟩,⟨⟨(R u65 Z239 65),(R Z1526 u32 32),Z2364,Z3637⟩,⟨Z512,(R Z1875 u33 33),Z2678,Z3854⟩,⟨Z719,Z2046,Z2904,Z4129⟩,⟨(R u82 Z1119 82),Z2223,(R u63 Z3269 63),(R u82 Z1119 82)⟩⟩,⟨⟨(R u23 Z306 23),(R u34 Z1719 34),(R u63 Z2394 63),Z3719⟩,⟨Z588,(R u34 Z1906 34),Z2710,Z3882⟩,⟨(R u96 Z820 96),(R u57 Z2067 57),Z2977,Z4164⟩,⟨(R u96 Z1222 96),Z2255,Z3384,(R u96 Z1222 96)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
