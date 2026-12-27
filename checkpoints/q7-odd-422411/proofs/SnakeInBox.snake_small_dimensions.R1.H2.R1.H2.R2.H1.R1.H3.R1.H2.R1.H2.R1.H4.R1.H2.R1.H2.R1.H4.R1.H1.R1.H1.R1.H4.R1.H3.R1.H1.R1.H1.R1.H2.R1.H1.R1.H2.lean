import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2521348 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 102816082649227) (lf 8855446076609906933904) (lf 3449251)) (node (lf 87420906365067) (lf 3959840787) (lf 68725987057741) (lf 138550948364346)) (node (lf 10671546503) (lf 68723839311917) (lf 13577380161131920359472) (lf 10671546503)) (node (lf 86441664369572614550798350) (lf 15638077641) (lf 3375385) (lf 86441664369572614550798350))) (node (node (lf 13355835527) (lf 26941189349415) (lf 14832804051) (lf 95667175669776)) (node (lf 7600842263877932630150) (lf 16443220149) (lf 139103322218653) (lf 1835104)) (node (lf 972878684850651272) (lf 139100905971869) (lf 8389566517) (lf 972878684850651272)) (node (lf 53328528793625) (lf 14027432139) (lf 3309867) (lf 53328528793625))) (node (node (lf 5033287691) (lf 35737416622125) (lf 118761350283414) (lf 123155503644696)) (node (lf 5570453523) (lf 4362543145) (lf 123709890961617) (lf 5570453523)) (node (lf 120407060603019) (lf 35737953509409) (lf 139104597409980) (lf 120407060603019)) (node (lf 1482921) (lf 114363102478534) (lf 3522881) (lf 1482921))) (node (node (lf 112710479126669) (lf 106114751783057) (lf 121510733439179) (lf 113260301500446)) (node (lf 954862087250813074) (lf 103366643826858) (lf 1941613) (lf 954862087250813074)) (node (lf 51131384569877) (lf 13893181639) (lf 3162371) (lf 51131384569877)) (node (lf 12416524455) (lf 114912858316945) (lf 3408225) (lf 12416524455)))) (node (node (node (lf 9799024774) (lf 4094009387) (lf 1522266157712302098) (lf 3391869)) (node (lf 96216999387271) (lf 4094074931) (lf 123709890977997) (lf 1572928)) (node (lf 84628054252200188107210772) (lf 106115557187765) (lf 132506990543024) (lf 84628054252200188107210772)) (node (lf 87421510402190) (lf 15638012041) (lf 3440927) (lf 87421510402190))) (node (node (lf 7305658333200028598407) (lf 11142112670088899674126) (lf 16443449557) (lf 119856431841296)) (node (lf 114908697059465) (lf 1396149973103722518) (lf 8265136760400524181660) (lf 2064508)) (node (lf 32437539397643) (lf 4362592315) (lf 7852597337) (lf 32437539397643)) (node (lf 18143888220177) (lf 14832771277) (lf 3359031) (lf 18143888220177))) (node (node (lf 11476770955) (lf 62126769446959) (lf 6510288921) (lf 86871887822876)) (node (lf 10403111059) (lf 105565532881064) (lf 15101264080) (lf 10403111059)) (node (lf 102815008776331) (lf 96718788228421268019740704) (lf 1139544861982818492) (lf 102815008776331)) (node (lf 3154452519) (lf 113813011087502) (lf 3260741) (lf 3154452519))) (node (node (lf 17043571204107) (lf 132504104607917) (lf 990912328639266970) (lf 131951999451166)) (node (lf 1677910035) (lf 102816283967642) (lf 1639378441399271468) (lf 1677910035)) (node (lf 121506572181645) (lf 113263121064070) (lf 3285391) (lf 121506572181645)) (node (lf 11879653513) (lf 132506252353743) (lf 3539297) (lf 11879653513)))) (node (node (node (lf 1543626759) (lf 7315365933) (lf 14698569875) (lf 3408255)) (node (lf 96217938911371) (lf 12416622771) (lf 121510733455517) (lf 123159127523406)) (node (lf 101715094462601) (lf 139100906021045) (lf 203417436569682) (lf 101715094462601)) (node (lf 10671538318) (lf 120410282221707) (lf 3178789) (lf 10671538318))) (node (node (lf 92919001391241) (lf 97318524510351) (lf 16443416725) (lf 138548129792016)) (node (lf 7674638247921714299016) (lf 466997) (lf 6510338079) (lf 7674638247921714299016)) (node (lf 32437673615371) (lf 516155) (lf 2072701) (lf 32437673615371)) (node (lf 53328528777233) (lf 15906480269) (lf 3522871) (lf 53328528777233))) (node (node (lf 11476885643) (lf 62126769446953) (lf 15101272265) (lf 113260167282716)) (node (lf 14161436819) (lf 11584834534455804051498) (lf 196819561267238) (lf 14161436819)) (node (lf 120409073868939) (lf 12953551032) (lf 8658067553) (lf 120409073868939)) (node (lf 96218610196615) (lf 62128917192783) (lf 3490127) (lf 96218610196615))) (node (node (lf 43433863553039) (lf 8855234388183685070992) (lf 1810525) (lf 1425454)) (node (lf 2080563219) (lf 35738222026781) (lf 138554573168844) (lf 2080563219)) (node (lf 990895282651873428) (lf 7047094345) (lf 3449251) (lf 990895282651873428)) (node (lf 15637749897) (lf 123709085556881) (lf 3375473) (lf 15637749897)))) (node (node (node (lf 11208302727) (lf 12685025453) (lf 6241853525) (lf 3539327)) (node (lf 113810124955783) (lf 12685090997) (lf 139103322218709) (lf 123159932829786)) (node (lf 972861642219094152) (lf 139101174472885) (lf 1024117) (lf 972861642219094152)) (node (lf 35736342749213) (lf 5436448843) (lf 3309861) (lf 35736342749213))) (node (node (lf 900812294652502150) (lf 96768768688270) (lf 14564253847) (lf 102264782405656)) (node (lf 1204243) (lf 466985) (lf 106390194929471084095537232) (lf 1204243)) (node (lf 87421711769739) (lf 4228243487) (lf 14020102025498824769596) (lf 87421711769739)) (node (lf 53330676293657) (lf 114912858300615) (lf 3277117) (lf 53330676293657))) (node (node (lf 112709673787531) (lf 132503030849709) (lf 123709622395033) (lf 131951865233436)) (node (lf 99516071190675) (lf 103916399648939) (lf 7584161833) (lf 99516071190675)) (node (lf 8043618171440365453450) (lf 1679561) (lf 1056833) (lf 8043618171440365453450)) (node (lf 7046766631) (lf 53331750395921) (lf 3391835) (lf 7046766631))) (node (node (lf 25840603750407) (lf 3959857203) (lf 53332555816989) (lf 119859250413626)) (node (lf 87421443301511) (lf 68723570860077) (lf 1974385) (lf 87421443301511)) (node (lf 18144022454295) (lf 14564270279) (lf 3383707) (lf 18144022454295)) (node (lf 1342097980676988938) (lf 132505178546321) (lf 3391859) (lf 1342097980676988938))))) (node (node (node (node (lf 1138823) (lf 95669055742090) (lf 8855446076609772716176) (lf 3506553)) (node (lf 96216999387275) (lf 102816485367955) (lf 53332555702301) (lf 113262583201856)) (node (lf 711652314142883974) (lf 68723839311901) (lf 132507057660081) (lf 711652314142883974)) (node (lf 86441664369572614550765582) (lf 14027399305) (lf 3490073) (lf 86441664369572614550765582))) (node (node (lf 11208417415) (lf 26941189349391) (lf 16443416787) (lf 102264245534736)) (node (lf 7600842271574581174410) (lf 16443154581) (lf 139103053717661) (lf 131956428636256)) (node (lf 1269787) (lf 7084401006900703232156) (lf 139104664330421) (lf 1269787)) (node (lf 35736342749201) (lf 14832738507) (lf 3457327) (lf 35736342749201))) (node (node (lf 2885902347) (lf 35737416622121) (lf 1777753) (lf 1245208)) (node (lf 10134659219) (lf 4362543129) (lf 123709823844560) (lf 10134659219)) (node (lf 120409073885339) (lf 96718788228421268288241712) (lf 139104597278908) (lf 120409073885339)) (node (lf 1482925) (lf 936862535504150670) (lf 3547567) (lf 1482925))) (node (node (lf 918828891648401546) (lf 132504104607919) (lf 121510733439131) (lf 119857371365406)) (node (lf 954862087519248530) (lf 103366643826842) (lf 68727060930637) (lf 954862087519248530)) (node (lf 103914386186389) (lf 113812943986823) (lf 3187075) (lf 103914386186389)) (node (lf 11342766217) (lf 123709085573321) (lf 3440993) (lf 11342766217)))) (node (node (node (lf 1105927) (lf 7315234859) (lf 14698586323) (lf 3416479)) (node (lf 96217938927759) (lf 7852171315) (lf 139103322218715) (lf 131954281152576)) (node (lf 84628054252200188107210760) (lf 106115557187757) (lf 132506722107568) (lf 84628054252200188107210760)) (node (lf 87421510402190) (lf 8560262142083443769480) (lf 3473695) (lf 87421510402190))) (node (node (lf 84122371432583) (lf 11142112670088899641358) (lf 14564368533) (lf 123154966773776)) (node (lf 114910844559503) (lf 1396149972701069334) (lf 9298154428528259072156) (lf 138554572243056)) (node (lf 50031738724379) (lf 532543) (lf 1693423836420964408) (lf 50031738724379)) (node (lf 35736342732825) (lf 15906513101) (lf 3408183) (lf 35736342732825))) (node (node (lf 10403045515) (lf 62125695688721) (lf 12691792317210304249880) (lf 95667980976156)) (node (lf 12013723795) (lf 101716906541208) (lf 123709823844560) (lf 12013723795)) (node (lf 120407194820747) (lf 106115557171377) (lf 1056863) (lf 120407194820747)) (node (lf 3154436103) (lf 1712209) (lf 3293509) (lf 3154436103))) (node (node (lf 17043571204103) (lf 106114751733905) (lf 120960977617050) (lf 138549069316126)) (node (lf 17044108140551) (lf 1548349) (lf 139104396091597) (lf 17044108140551)) (node (lf 121508719730837) (lf 1646665) (lf 3293443) (lf 121508719730837)) (node (lf 15637815465) (lf 123709085573265) (lf 3424615) (lf 15637815465)))) (node (node (node (lf 2617368583) (lf 11879686315) (lf 119860996235410) (lf 3441023)) (node (lf 113810124955787) (lf 12685058227) (lf 139103053766861) (lf 1687630)) (node (lf 119307280507017) (lf 139100906021037) (lf 203417436569650) (lf 119307280507017)) (node (lf 87421510402190) (lf 120410416439435) (lf 3195173) (lf 87421510402190))) (node (node (lf 110511187435657) (lf 97318524477583) (lf 14564352199) (lf 85772107743256)) (node (lf 936845489248256140) (lf 4362543145) (lf 6376087631) (lf 936845489248256140)) (node (lf 50029859659787) (lf 4228341791) (lf 68727329366109) (lf 50029859659787)) (node (lf 53330676293661) (lf 8707854109071898132620) (lf 3359035) (lf 53330676293661))) (node (node (lf 13624369291) (lf 62126769446929) (lf 15101272217) (lf 119857237147676)) (node (lf 7748434236364146507923) (lf 11584834534455804051482) (lf 1908841) (lf 7748434236364146507923)) (node (lf 8043492070650799079562) (lf 12953551024) (lf 8658067521) (lf 8043492070650799079562)) (node (lf 11275657350) (lf 53331750412305) (lf 3293523) (lf 11275657350))) (node (node (lf 25840603750411) (lf 1466419) (lf 53332555817045) (lf 131953073193006)) (node (lf 2080563207) (lf 68723839311931) (lf 138554573168812) (lf 2080563207)) (node (lf 990895282651873420) (lf 5436416009) (lf 3482023) (lf 990895282651873420)) (node (lf 1400875) (lf 132505178579089) (lf 3441009) (lf 1400875)))) (node (node (node (lf 13355786375) (lf 15906250925) (lf 6241820693) (lf 83572547584016)) (node (lf 113811198697607) (lf 12416622741) (lf 123709890928797) (lf 1785946)) (node (lf 972878684850667668) (lf 106115557073053) (lf 958549) (lf 972878684850667668)) (node (lf 53328528793629) (lf 6241787981) (lf 3326245) (lf 53328528793629))) (node (node (lf 1138699) (lf 96768768655502) (lf 1728711) (lf 105563317338136)) (node (lf 1812111379) (lf 466969) (lf 106390194929471084095537184) (lf 1812111379)) (node (lf 102815008792731) (lf 1581121) (lf 14020102025498287898684) (lf 102815008792731)) (node (lf 53330676293649) (lf 114912858300559) (lf 3350935) (lf 53330676293649))) (node (node (lf 95118293049483) (lf 106114751783081) (lf 51133398212635) (lf 138548935098396)) (node (lf 117108257235091) (lf 103916399583387) (lf 132506789159081) (lf 117108257235091)) (node (lf 8043618172539877081226) (lf 1745097) (lf 8657969249) (lf 8043618172539877081226)) (node (lf 3825606697) (lf 62128917192777) (lf 3490139) (lf 3825606697))) (node (node (lf 43433863536647) (lf 3959840787) (lf 68725718605853) (lf 123157785346106)) (node (lf 10671562903) (lf 68723570860061) (lf 62129454063665) (lf 10671562903)) (node (lf 18144022421519) (lf 15638012103) (lf 3244303) (lf 18144022421519)) (node (lf 1342104577746755594) (lf 132506252353681) (lf 3252619) (lf 1342104577746755594))))) (node (node (node (node (lf 1204359) (lf 102266125508746) (lf 1728595) (lf 3187075)) (node (lf 113809185431691) (lf 12081062034) (lf 68725987057693) (lf 119859653066816)) (node (lf 1253401) (lf 68723570810909) (lf 132506990739664) (lf 1253401)) (node (lf 86441664369572064459407374) (lf 15638143177) (lf 3522841) (lf 86441664369572064459407374))) (node (node (lf 13355901063) (lf 25841409253391) (lf 14295916693) (lf 105562780467216)) (node (lf 7600842271574581174406) (lf 1396149973103820838) (lf 139103053652125) (lf 138553498501216)) (node (lf 32437673631771) (lf 9298010295745849426076) (lf 16913440948) (lf 32437673631771)) (node (lf 53328528793617) (lf 15906480331) (lf 3522863) (lf 53328528793617))) (node (node (lf 9597722763) (lf 62125695688745) (lf 6510288981) (lf 131951596797976)) (node (lf 10403094675) (lf 106115288703129) (lf 15101296856) (lf 10403094675)) (node (lf 102815008776339) (lf 96718788228421268288241696) (lf 139104060407996) (lf 102815008776339)) (node (lf 12081004712) (lf 114363102478478) (lf 3178821) (lf 12081004712))) (node (node (lf 918828892453707914) (lf 132503030849681) (lf 121510733373595) (lf 123155906297886)) (node (lf 1237015) (lf 103366643761306) (lf 68727060930605) (lf 1237015)) (node (lf 121506572230805) (lf 13490512007) (lf 3219847) (lf 121506572230805)) (node (lf 15637749927) (lf 132505178595529) (lf 3490145) (lf 15637749927)))) (node (node (node (lf 1006706695) (lf 4094042157) (lf 14295916691) (lf 3359103)) (node (lf 113810124972175) (lf 4094107701) (lf 123709890977949) (lf 138551351017536)) (node (lf 101715094462613) (lf 106115557187741) (lf 7852548147) (lf 101715094462613)) (node (lf 10671571094) (lf 1486230763086635018) (lf 3490079) (lf 10671571094))) (node (node (lf 92919001325703) (lf 11142112669538808283150) (lf 16443482325) (lf 1179664)) (node (lf 792713258540826760) (lf 1515577) (lf 6510338139) (lf 792713258540826760)) (node (lf 32437673615379) (lf 4362592303) (lf 1693423836420833336) (lf 32437673615379)) (node (lf 53328528777241) (lf 14027432077) (lf 3424567) (lf 53328528777241))) (node (node (lf 11476787339) (lf 62126769446957) (lf 15101272277) (lf 102265050841116)) (node (lf 12013756563) (lf 1531963) (lf 7047241767) (lf 12013756563)) (node (lf 120409073901723) (lf 106115490054320) (lf 210015311609918) (lf 120409073901723)) (node (lf 385063) (lf 53331750412365) (lf 3342661) (lf 385063))) (node (node (lf 25840603766799) (lf 132504104607913) (lf 120960977551514) (lf 105564793733166)) (node (lf 2080579607) (lf 35738222026805) (lf 139104396091565) (lf 2080579607)) (node (lf 846763051944411276) (lf 5973286983) (lf 3326211) (lf 846763051944411276)) (node (lf 12416524425) (lf 132505178595473) (lf 3244397) (lf 12416524425)))) (node (node (node (lf 4764852231) (lf 12684992683) (lf 1744981) (lf 3473791)) (node (lf 113811198697611) (lf 12148170901) (lf 121510733389981) (lf 131955220676686)) (node (lf 119309428007063) (lf 139100906021021) (lf 203417436438578) (lf 119309428007063)) (node (lf 18144022470681) (lf 113263389532298) (lf 3227941) (lf 18144022470681))) (node (node (lf 110512261243017) (lf 792729753094504590) (lf 1777875) (lf 86871619387416)) (node (lf 936845489248256136) (lf 4362543129) (lf 6376087583) (lf 936845489248256136)) (node (lf 50031738740763) (lf 516143) (lf 14020102025498824900700) (lf 50031738740763)) (node (lf 35736342700049) (lf 12322848423588720623686) (lf 3391803) (lf 35736342700049))) (node (node (lf 13624500363) (lf 91882494582086001678942224) (lf 14564270233) (lf 123155772080156)) (node (lf 10182981059645553156114) (lf 11584834534455803985946) (lf 925801) (lf 10182981059645553156114)) (node (lf 8043618172539944263826) (lf 12953518256) (lf 1056881) (lf 8043618172539944263826)) (node (lf 1384489) (lf 62127843434513) (lf 3342681) (lf 1384489))) (node (node (lf 43432789794827) (lf 3959857203) (lf 53332555817037) (lf 105565599039546)) (node (lf 87421443301523) (lf 33539064504349) (lf 131957301805228) (lf 87421443301523)) (node (lf 990895282651824268) (lf 7047028745) (lf 3514795) (lf 990895282651824268)) (node (lf 32438747504683) (lf 132506252353737) (lf 3457393) (lf 32438747504683)))) (node (node (node (lf 10134610055) (lf 15906349229) (lf 7852433429) (lf 85771570872336)) (node (lf 113811198828687) (lf 16443187381) (lf 139103322218701) (lf 131956025983066)) (node (lf 7969822186296669536392) (lf 139101174472877) (lf 958517) (lf 7969822186296669536392)) (node (lf 18144022437905) (lf 7315529805) (lf 3162411) (lf 18144022437905))) (node (node (lf 1812062219) (lf 96218677297294) (lf 1728663) (lf 113259898847256)) (node (lf 3422724115) (lf 35737953542169) (lf 106390194929471084095471648) (lf 3422724115)) (node (lf 120407194837147) (lf 35738222010417) (lf 139104127525053) (lf 120407194837147)) (node (lf 160532187676712) (lf 114912858267791) (lf 3375425) (lf 160532187676712))) (node (node (lf 112710479093899) (lf 97318524493969) (lf 12765570287955625000986) (lf 102265185058846)) (node (lf 99516339658901) (lf 102816351084699) (lf 16108036264) (lf 99516339658901)) (node (lf 1286173) (lf 1745101) (lf 8657969217) (lf 1286173)) (node (lf 7046832169) (lf 62128917192721) (lf 3318163) (lf 7046832169))) (node (node (lf 43433863667727) (lf 483379) (lf 68725987057749) (lf 1523770)) (node (lf 10268893319) (lf 35738221977629) (lf 13577380161132188991568) (lf 10268893319)) (node (lf 17044242358287) (lf 13490512009) (lf 3178773) (lf 17044242358287)) (node (lf 102816082665643) (lf 8855378520966094717072) (lf 3375481) (lf 102816082665643))))) (node (node (node (node (lf 1204363) (lf 3288703019) (lf 6107586579) (lf 3375485)) (node (lf 87420906365063) (lf 1482805) (lf 123709890978005) (lf 123158187999296)) (node (lf 48930482233367) (lf 95509714816837451367415836) (lf 132506990739632) (lf 48930482233367)) (node (lf 87421577519247) (lf 14564270217) (lf 3359007) (lf 87421577519247))) (node (node (lf 13356032135) (lf 11142112670088899674150) (lf 14832836821) (lf 113259361976336)) (node (lf 97316511015049) (lf 1396149973103820822) (lf 9298167940976811344076) (lf 1966192)) (node (lf 50029859676187) (lf 9298023808193998979228) (lf 16443408564) (lf 50029859676187)) (node (lf 53330676293663) (lf 13758980237) (lf 3211569) (lf 53330676293663))) (node (node (lf 10403029131) (lf 35737416622097) (lf 6510288969) (lf 138548666662936)) (node (lf 12013707411) (lf 106115288604825) (lf 15101296848) (lf 12013707411)) (node (lf 120407194820755) (lf 96718788228421268288176160) (lf 1139544861982818492) (lf 120407194820755)) (node (lf 1368103) (lf 114363102445710) (lf 3227973) (lf 1368103))) (node (node (lf 1171471) (lf 106114751766673) (lf 120960977617098) (lf 1294366)) (node (lf 17044108140563) (lf 846779546229620890) (lf 1639371844329504812) (lf 17044108140563)) (node (lf 121508719730843) (lf 13893165191) (lf 3227907) (lf 121508719730843)) (node (lf 12416589993) (lf 114912858284177) (lf 3514795) (lf 12416589993)))) (node (node (node (lf 2617319431) (lf 7315267629) (lf 120410819158163) (lf 3383707)) (node (lf 113811198713999) (lf 7852236853) (lf 139103053766869) (lf 119860592590926)) (node (lf 119307280507029) (lf 139101174472891) (lf 7852417075) (lf 119307280507029)) (node (lf 10671571086) (lf 120410416455883) (lf 3522847) (lf 10671571086))) (node (node (lf 110511187370119) (lf 97318524510375) (lf 14832803989) (lf 131951059927056)) (node (lf 936828446616682632) (lf 4362543157) (lf 6510338127) (lf 936828446616682632)) (node (lf 50029859659795) (lf 4362592287) (lf 1693423835615526968) (lf 50029859659795)) (node (lf 35736342732817) (lf 15906611405) (lf 3506487) (lf 35736342732817))) (node (node (lf 13624270987) (lf 35737416572945) (lf 14564368537) (lf 105563585773596)) (node (lf 14161240211) (lf 33539064487979) (lf 196819561496614) (lf 14161240211)) (node (lf 120409073868947) (lf 106115490054320) (lf 1056893) (lf 120409073868947)) (node (lf 319495) (lf 53331750412361) (lf 3162443) (lf 319495))) (node (node (lf 43432789811215) (lf 132504104607889) (lf 120410617757850) (lf 123156980039726)) (node (lf 1677910023) (lf 35738222026797) (lf 139104127393965) (lf 1677910023)) (node (lf 990878240020267148) (lf 5973352521) (lf 3350935) (lf 990878240020267148)) (node (lf 15637881001) (lf 132506252353741) (lf 3309933) (lf 15637881001)))) (node (node (node (lf 9597689991) (lf 15906218155) (lf 5973385299) (lf 3506559)) (node (lf 96217938911367) (lf 16443154611) (lf 139103053766813) (lf 138552290541646)) (node (lf 828746454143238280) (lf 106115557138589) (lf 2007157) (lf 828746454143238280)) (node (lf 18144022470673) (lf 119860459298954) (lf 3260709) (lf 18144022470673))) (node (node (lf 900812294115631238) (lf 96768768688294) (lf 1777863) (lf 95667712540696)) (node (lf 936845489248239752) (lf 532537) (lf 6375989279) (lf 936845489248239752)) (node (lf 87421711769747) (lf 516127) (lf 14020102025498824900668) (lf 87421711769747)) (node (lf 53328528744465) (lf 12322848423588720623630) (lf 3522875) (lf 53328528744465))) (node (node (lf 7453250302387237781643) (lf 106114751783085) (lf 123709622493337) (lf 1277980)) (node (lf 86321931657363) (lf 11584834533905444192282) (lf 7584161865) (lf 86321931657363)) (node (lf 8043618172539944263818) (lf 178126521466952) (lf 1056865) (lf 8043618172539944263818)) (node (lf 3288670247) (lf 62128917192781) (lf 3359067) (lf 3288670247))) (node (node (lf 43433863536651) (lf 434227) (lf 68725987057755) (lf 113262180548666)) (node (lf 10268893331) (lf 33539064438813) (lf 138554371571884) (lf 10268893331)) (node (lf 1302559) (lf 14027399367) (lf 3547567) (lf 1302559)) (node (lf 32438747488267) (lf 123709085524113) (lf 3482023) (lf 32438747488267)))) (node (node (node (lf 11208351879) (lf 1433647) (lf 14564368595) (lf 86871082516496)) (node (lf 7600770206283894702214) (lf 12685058197) (lf 123709890863261) (lf 138553095848026)) (node (lf 972878684850667656) (lf 139101174472861) (lf 8389566549) (lf 972878684850667656)) (node (lf 35736342749209) (lf 7315628109) (lf 3244331) (lf 35736342749209))) (node (node (lf 2885804043) (lf 1450033) (lf 1630359) (lf 119856968712216)) (node (lf 3422740499) (lf 4362543157) (lf 106390194929471083827036192) (lf 3422740499)) (node (lf 102814874558603) (lf 35738221944865) (lf 139104597410012) (lf 102814874558603)) (node (lf 1417385) (lf 113813078204559) (lf 3408193) (lf 1417385))) (node (node (lf 95118293082253) (lf 132503030849705) (lf 12765570287955624935450) (lf 105563719991326)) (node (lf 117108525703317) (lf 846779546229620890) (lf 15638003880) (lf 117108525703317)) (node (lf 51129237069845) (lf 14228750536) (lf 8657838145) (lf 51129237069845)) (node (lf 11879653543) (lf 123709085573325) (lf 3375457) (lf 11879653543))) (node (node (lf 81605370723237347941498886) (lf 417811) (lf 53332555767837) (lf 131953878499386)) (node (lf 10671546515) (lf 68723839311925) (lf 13577380161132188794928) (lf 10671546515)) (node (lf 86441664369572614550798358) (lf 14564335817) (lf 3277077) (lf 86441664369572614550798358)) (node (lf 96218878664843) (lf 8855446076609906966672) (lf 3424633) (lf 96218878664843))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x19b612582530cd9 0x19b431082490c49 0x19b61bf835e8c43 0x1ab61e483770789) (w 0x16f22c3c60f0b0d 0x112432246af8c1e 0x15dc2e046b18d46 0x1ace30085fe8b83)) (q (w 0x14042ff86010be5 0x11541af45f38a56 0x17fc30085e28d6b 0x15e4306854c8bc7) (w 0x17fe30785fc8af3 0x183235bc60f0bbd 0x15342ef86b98c1e 0x16ca35ec4bf0d77))) (q (q (w 0x1ae42fe45b38c1e 0x16a62ff85a88d73 0xf1c2ffc3a10cd9 0x183430785f08d7f) (w 0xf841f3835e8d83 0xf9e2bb858e87c3 0x13a42e385fb0bd9 0x73411344e986ae)) (q (w 0x1b0e12483488b8f 0x1b1634e84790cb1 0x186230bc6170a99 0x163e2c7854d0aee) (w 0x162e2d185f70b15 0x642363c2f10cb1 0x4d40c046c981f2 0x1afe35f83c88d97)))) (q (q (q (w 0x1b360d381a30c55 0x60a367c2b70549 0x1b4619b81a101da 0x165e2b485970379) (w 0x1314263841f0bfd 0x7e22ffc46d08d6 0xd5a369c5630b3a 0x1a022b4c5690b92)) (q (w 0x7122e4c68d061a 0x116426446d5858a 0xc7c18a86748daf 0x80400445c98b92) (w 0x1b6e1f484c88db3 0x64236ec31505c5 0x3ec0c646df81f6 0x1b8e04e818e8dc3))) (q (q (w 0x1b9622980fb0231 0xc6c373c2c70389 0x1bae19483468dd3 0x1322376c5e70bc9) (w 0x179c2e846ef87ea 0x1bc618c81c48ba3 0xd541a8821904da 0x15c62b885ac8de7)) (q (w 0x16b6304860b0b7d 0x175a2dfc3310cb9 0x16d22ebc5df0c1e 0x4e400445b58c16) (w 0x1b4c2c8460f826e 0x86419246d3837a 0x173237ac35106aa 0x1bde2cd83570ade))))) (q (q (q (q (w 0x126437cc3e306bd 0x1bee26284c9093a 0x153237cc4890df1 0x12641af46138c26) (w 0x86c1a946fd893a 0x1b5237fc31d0a8a 0xe3c2364701858e 0x113c35a47038926)) (q (w 0x158c2e7838c8d6b 0x168a1c6c3570b8a 0x1c0aa45cf8ae6 0xf7c1af415582ae) (w 0x131c22c845702af 0x52c0044705898a 0x1622384c1470e0f 0x17dc30a45898ae2))) (q (q (w 0x8ac2d1c54d0b46 0x16962bb85a48bef 0xc74385c25706a5 0x1c3e249835e8e1b) (w 0x1632388c60b0c11 0x179425e458d8aea 0x24c0c745758aea 0x1c02389c1490bcb)) (q (w 0x95c0e247158616 0x63c0a480088e2f 0x1c6e2e283568e33 0x15be0de856f0b35) (w 0x166e0a481450011 0x63a38ec39308d9 0x3d40c6471f8122 0x1c5a391c1450e43)))) (q (q (q (w 0x164c0de471784b6 0xc3c17145658aca 0x1c961d183948b27 0xd3a393c09d0325) (w 0x51c0c6472984c6 0x176630585d88e57 0xd4a396c361078d 0x1cc618e872f84d2)) (q (w 0x5ac0714733838a 0xd7a0b5c29f085e 0x1cd626383c10746 0x119a0b5c0c302d5) (w 0xbc432d47378726 0x1abc306473985e6 0xc0c357c54d068e 0x195c18186a88e77))) (q (q (w 0x134626a84d08e7b 0x314217816501c5 0x199c25886a082cb 0x1d0624a816e8e7f) (w 0x1424283838109bd 0x163e2c781828e87 0x1d161bf83850a15 0x1a622b9c5730be9)) (q (w 0x17d632a86a508f6 0x1d1e0df81c30595 0xa123a4c2470691 0x1d2e17082e5019a) (w 0x13da3a6c3a1072d 0x1d3e28585070756 0xeac3a8c4df0a15 0x1d4e3a184f706b2)))))) (q (q (q (q (q (w 0xb223aac367078d 0x11ba3abc1bf0386 0x63a392c46b0e4a 0x3fc0c64759809a) (w 0x16b62d683448eb7 0xc921c5c1ef0715 0x17f429743258532 0x1d7e07f80088ebb)) (q (w 0x40438347618202 0x1c1e0c8818f0192 0x1d8e148829905c5 0x6440c781010b35) (w 0x1cae07f872a8ecb 0x1d9e04980990012 0xb8c17482150405 0x1dae30285608ed3))) (q (q (w 0x1db60de80010b22 0x14b228dc51b0a59 0x1d9c34d476f8892 0x1a8425784ad0d26) (w 0x1d9e35084b10cce 0x1c922fcc60b0bf1 0x27433847718822 0x1dd621580e28ee7)) (q (w 0xd4408b811f0612 0x1de615b86888eef 0x15862b185610001 0x8122b1c025078d) (w 0x1dee11e823b0426 0x1a6a383c7670e0d 0x1cfc38386a1095a 0x15de2bb85b68e0f)))) (q (q (q (w 0x14d22dbc2bb0edd 0xadc1a4473f890a 0x145c17585428ecf 0x1df615b865e8edf) (w 0x11ba387c48f0e1d 0x11023bfc14f0822 0x150a3c0c6b501ee 0x11aa3c1c4710a2e)) (q (w 0x1c3c39b4785829e 0xe4c1e4843b06c2 0x77e0ef82388e6f 0x1e1e3bd80510479) (w 0x151429f82a10a4d 0x1e2613e82d28543 0xf1a3c5c2390ce1 0xa5c142478d87ca))) (q (q (w 0x140e28184f48f1f 0x15123c8c50b0d4d 0x121c37c4793885a 0x1e5626284c90df3) (w 0x223cbc3e90985 0x2643644799812e 0x1e6e18785428d93 0x18ba3cec23f09fd)) (q (w 0x924123c673048e 0x18841234673843e 0x17ae30085ea848f 0xd7a300c48906bd) (w 0xd841e0479f884e 0x14240f584de8f43 0x10a41af47a38a0a 0x1134228835e8f4b))))) (q (q (q (q (w 0x1ea61bc835e8f4f 0x223d5c42106bd 0x121c30047ad809a 0x150c10e84f48f5f) (w 0xf8c0ab47b18a7e 0xf8c1ef87aa82af 0x12ce259869a8f57 0x1ece1aa829906a5)) (q (w 0x1ed60e081c304e2 0x1712259c4b30d25 0x17161ab80010ed6 0x9d613a827b0ed9) (w 0x9ee02d831b02d9 0xb2a3b5c4210989 0x1ede1a9835103ce 0x63a3dcc3f506bd))) (q (q (w 0xea426247bb8102 0x3240c847bd8992 0x6f23e0c18f0f7f 0x8641a846f78dee) (w 0xdfc26247c386aa 0x10a429f47c5898e 0x11bc1d1846a8853 0x1f1e1f884c68a7f)) (q (w 0x1ae62a686b90a59 0x1aec25d47c98a32 0x119c02983948d77 0x16240c147cb88d6) (w 0xc0c1a247cd854e 0xa5c29347cf8aa6 0x1f4e1d784f68fa3 0x1f5622c845706bd)))) (q (q (q (w 0x1f4a3dcc3ef0f71 0x1f5e28585050436 0x1f66199812502fd 0x1f6e30d81970c65) (w 0x12ea0efc1df0479 0xda2ebc45d0bae 0x2040c447dd83da 0x1f7e1e784be8313)) (q (w 0x15323f0c31f06a1 0x121435d47e38c22 0x182430586108fcb 0x17341ab46098a9a) (w 0x183435b84b88b9b 0x18362bb86188c17 0xd5216bc54d05ae 0x170c2d846118e02))) (q (q (w 0x153415386190b63 0x1f9e2d882aa8d6f 0x1fa61d783ab0985 0xd5a360c6c10a99) (w 0x83c27443578b96 0x172e305854c89d3 0x176a305c0870011 0x18342a645db8bce)) (q (w 0x109c264460d85a6 0xc3417147eb898e 0x1fbe03781808fdb 0x1b42123c33b048d) (w 0x155c2db46d18962 0x1b3e19586ce8b6f 0x175a3e6c3370f99 0x154c39d45d7895a))))))) (q (q (q (q (q (q (w 0x15ae2b580008e77 0x22b6c56d0001 0x16440de40018ace 0x16462ca81bc8acf) (w 0x15320dec5990379 0x18542a645958c32 0x160e2f385828a9b 0x16722c2c5c30b09)) (q (w 0x17ec00045998c0a 0x16462fd85908003 0x15aa2cec5dd0ba5 0x17741ab456b8bba) (w 0x15b62dd856c86af 0x140a2ddc4230fa1 0x6fc3a845038756 0x1e8c2e1c4f70436))) (q (q (w 0x177617883448ba7 0x80a2f3c3af0a11 0x33c3b445fb80a2 0x15e42de4605800e) (w 0x186627587a28c2b 0xf1c1e0804f072d 0x142c10d84f68ea3 0xc042b747d18a0a)) (q (w 0x63c022816e8fe3 0xc6c1a947f38272 0x30c14f80e08feb 0x1fde0c6816f02e6) (w 0x80a3fcc49f0f8d 0x18541a447fb809a 0x1ffe13481c48ffb 0x1512400c00502b1)))) (q (q (q (w 0xe842334803861e 0x185c2c6817e900b 0x20262e08344900f 0x1e72405c2ad06a1) (w 0x108c2a1479d89c2 0x203e00f8008901b 0x17ba408c26d0389 0x8442f7c4e706ae)) (q (w 0x205604381909027 0x1bda40bc3170389 0xd4a271c4e509c6 0x172a40cc2690616) (w 0x12941af45cb87a2 0x1b9c1aa44a58946 0xa8421384288dcf 0x139e2f684e68853))) (q (q (w 0x141a2f6c26f06a5 0xe521c0c5090702 0x3042044507874a 0x13a2060c5130a22) (w 0x135427e8501073e 0x13a618782e48813 0xa12288c14305c5 0xba4172881b8526)) (q (w 0x207e2de8348903b 0x208607e80f70011 0x1baa411c7b9098d 0x1812375c2f30c2a) (w 0x9441a1460581a2 0x148428f84e30582 0x482412c53b0a72 0x5ae1a8811f02d6))))) (q (q (q (q (w 0x209e411844d0989 0x47c09080c301c5 0x1ae43b783448187 0x1254248835e8edf) (w 0x12562cf81f88923 0x19b22bac5750c2d 0xd122cfc4270752 0xf2c285466d85e6)) (q (w 0x16b62d685389053 0xd7a415c0ed02fd 0x13b42a0482d8752 0x20c6185834e905f) (w 0x95612a85650b4d 0xf122b2c0cb05c5 0x16ec2a345a7809a 0x20ce28c85388a8f))) (q (q (w 0x1bc22f1c5e30975 0x9442b746f1863a 0xe8c3cf424d849a 0xd4c133870084a3) (w 0x170a41ac30f06a2 0x12522e1c7a3074a 0x99c36a44958002 0x29e0538036906f)) (q (w 0xa82207c40f08d5 0x13d241cc35d09d6 0x13ec1a4483b86ba 0x1acc2de84bf0a5e) (w 0x185c30985790dda 0x20fe18d81c4907b 0x21061ac83790ea1 0x20423e6c0ed0f99)))) (q (q (q (w 0x15dc16a484384d2 0xd7c1d78504908b 0x21262458796908f 0x642425c21b0a81) (w 0x4ac22e484d811a 0x21460408008909f 0x138a429c2fb0a75 0xd1226bc4d709b2)) (q (w 0x159a26cc2bf05fe 0xd7a42ac2410486 0xd1242bc49f0936 0x6f215ec2ed057a) (w 0xba242cc2410486 0xb9242dc2e50526 0x22411d485d8286 0x77c0e9823c90bf))) (q (q (w 0x218e149854290c3 0x63a300c4270c01 0x743d648658276 0x63c17182e50196) (w 0xfac26347ad831a 0x21a6163835490cf 0xc6c40b486b84d6 0xd4441b835290db)) (q (w 0x21be1628350906f 0x99c3fa4871862e 0xf1c1d187a88feb 0x7940e947a9878a) (w 0xb9406682e090e7 0x49c25a8180819b 0x21de0d8864890eb 0x2243cc70f08d5)))))) (q (q (q (q (q (w 0x1084416487b8196 0x812416c46f08da 0x1dec43081d3037e 0xf1a43ec86100a2) (w 0x85c0e2474d8e9a 0x2206100881c90ff 0xf241e283771059 0x220e0a5818e905b)) (q (w 0x100a442c24b0c45 0x17e428a48878752 0x22262d282268a2b 0xd7a445c27d0549) (w 0x7dc3b6488d8e06 0x1e32447c1f50edb 0xdec1e3436386c6 0x21e21bdc3e50fa2))) (q (q (w 0xf961ad848f101a 0x1314264849b02ad 0x1c403e861e891f 0x198403686268f1b) (w 0x1f42c7478d8f1a 0x197c0d286248fa3 0x494328480d8d0e 0x197a448c6770cc2)) (q (w 0x1682449c68300fa 0x25c0c848958ad6 0x51c390489781f2 0x2266198867c8e43) (w 0x8e411b804b101d 0x2460488798901f 0x16fa3ccc3350ce1 0x33440745bf866e)))) (q (q (q (w 0x1084209489b85ca 0xcbc344446388c6 0x1044220432f8cce 0x14b62f1852c913b) (w 0xb822f1c0d108dd 0x78411b489f8532 0xc4c3a548a183ce 0x1e4e3c985269147)) (q (w 0x227a452c02f0231 0x1e4c292489f8522 0xf4c1ee86948a4b 0x11dc23c865a8f27) (w 0x22a60fe8670914f 0x18de32581ad0c6d 0x18fa325c4490c65 0x1ee428548ab8892))) (q (q (w 0x22be0f081d2915b 0x5d209bc1370eb5 0x22c624f84c7075a 0x1d923adc1450eb5) (w 0x182a459c75b0122 0xcb4344460b8102 0x1d8c14282e2916b 0x194c242869e916f)) (q (w 0x146431848a7914e 0x13143de84aa9173 0x22f614882de9177 0x84e0f382130389) (w 0x2b405a83ad00c9 0x47c3ba8116917f 0x13d2016c0f9005a 0x1dd62a18541075e))))) (q (q (q (q (w 0xcdc33348c1853a 0x23160f481169187 0x1e62463c59b031d 0xa0c16f40918122) (w 0x95c12d81c50612 0x2440c742df8462 0x232608081908123 0x1e64465c009012e)) (q (w 0x12aa048c0910292 0xd4a3ccc35906b6 0x229c2fa48cd8462 0x1e663cc87c48beb) (w 0x246461875b0121 0x229e18488c106a1 0xd7a42fc1d110bd 0x8ea467c3f107ee))) (q (q (w 0x712468c01d0046 0x12a2469c25f04b2 0x12941d486fd0e1e 0xd64200442d885a) (w 0xf4425e43ff87fe 0x8ec02682048803 0x7840df88a1040b 0xcc08c44a983ce)) (q (w 0x217618a885c91ab 0x151246bc30f069d 0x130a216c541085a 0xfe41af48d98f72) (w 0x236e23b866287f3 0xff246ec3a30ea1 0x11a246fc35b06ba 0x8da1c8c4890722)))) (q (q (q (w 0x13d42a448e1809a 0xda471c35d0932 0x135c27f48e58706 0x2386470823a89ff) (w 0x239e1ac87d50ddd 0x7ae0f581e50475 0x1ab21bdc35906f5 0x20aa474c359072e)) (q (w 0x6ec332482b832a 0x17fa366c6cd0c3e 0x11340ab48eb891a 0x1e9c26448ed898e) (w 0x13fe27f850091df 0x15b2478c0dd0241 0xd7a479c5cd00e6 0x114430048f58a46))) (q (q (w 0x140e10d85028c03 0x2032231c0cf08c5 0x153c41946cd8d9a 0x20ce07c8814901b) (w 0x1b2a3f7c4b70fdd 0xdfc42046cb896a 0x13662a784d89083 0x100215ec3290579)) (q (w 0x109c3d444018ab6 0x229e0e188a68f53 0x1f22016c1c10059 0x156c2e547c98a9e) (w 0x16b62a985ac8b97 0x292194c3290dd5 0x1b2a051c0a30006 0x12bc20040a58666)))))))) (q (q (q (q (q (q (q (w 0x10062cf87a88667 0xb2365c0071101 0x12bc2e5402d800a 0xca62a983288b97) (w 0x13d2204c5550811 0x15ec03f46eb842e 0x1d1c41840018002 0x14c232839680ff)) (q (w 0x15ee18185ac872f 0x2002418c0230321 0x9c43948018006 0x1a5c1e986309103) (w 0x18741e986508d2f 0x816102823691ef 0x63a47cc1ad0c9d 0xff426148fb8272))) (q (q (w 0x23f61ad835d0842 0x1a4247fc08b0321 0x221eac62b07aa 0xd6c1b44691812a) (w 0x34c20f811c9203 0x210c1a740db81b6 0x240e19c86669087 0x20be2768525105d)) (q (w 0x16e2482c49f0f4d 0x135429545978b2e 0x53c2f182e28b73 0x241e0a1846c8bc7) (w 0x2302484c24d0b99 0x14942a048c18386 0x16ec23185428a4b 0x149441d85269217)))) (q (q (q (w 0x243614e883b8eea 0x2032487c24b0c3d 0x203a304c54f0c12 0x7a40b5480f829e) (w 0xa9a488c355098a 0xc44171491384fa 0x245e0fe80cc922b 0x294329c1250ca5)) (q (w 0x4d432940a58302 0x246618782e08ca7 0x186a48dc5570ae9 0x247632b81b1035a) (w 0x222a48fc5570d79 0x4d4324488b8662 0x68431549218256 0x22242ca4923833a))) (q (q (w 0x1836198860c9113 0xd1a492c01d0319 0x3f400449278492 0xe0c05480369253) (w 0x19cc310868a8153 0x24ae24f87d48c43 0xd4a3fec2b70ff9 0x99c1a9492d84c2)) (q (w 0x77e0ef8670925f 0x1fc20e8c1d10475 0x11f42e642ff85fe 0x111c3ef447d8902) (w 0xae4158856e8903 0x1f7e09c87ba8563 0x4c42b047f18012 0x139e2c884e68263))))) (q (q (q (q (w 0x13222c8c8450b29 0x126c467484587d6 0x1f542648931898a 0x1ba41aa49338ff2) (w 0x19c11d46e986a6 0x1ba643886e8926b 0x1ca249bc0f30ac1 0x2422149c2930522)) (q (w 0xe0438743d787ae 0x21ce00f88729213 0x213a49cc1570985 0x81c369484f88f2) (w 0x10ae21581748da7 0x233a3c4c3310f11 0x24ee26284c708ae 0x16ce2de85b30f11))) (q (q (w 0x221e35688870789 0xb2a49ec5550b71 0xebc1af44a98952 0xa921d7c5090e8a) (w 0x4c249fc2b90392 0x4c62b3812d825a 0x131a49bc0f1126d 0x250613787eb075e)) (q (w 0x7dc0e581c904e9 0x12243ea494383ea 0x1e4039856a928b 0x252621383ae928f) (w 0x8a24a5c6fd0989 0xfcc1fc458b8b16 0xa7414c854087e7 0x1fac1d784c887f3)))) (q (q (q (w 0x136e26d835e875f 0x8ea211c4230f95 0x8ec338494d8136 0xacc1278348929f) (w 0xc1e2cb830692a3 0x19c22cbc4430239 0x26c11e46d98db2 0x15ac2d081fa92a7)) (q (w 0x1ca6394867092ab 0x18b24abc06d0c39 0xe2401b47938f26 0x256e38b867092b3) (w 0x11dc4aec3d30d1d 0x18ea4afc4bb097e 0x1aba4b0c2b70576 0x1b0428049638492))) (q (q (w 0x17de0e685f68d83 0x105c1cc807911e5 0x117422f8875080e 0x1aec2ec836f07ce) (w 0x11e43f185750b2a 0xadc1a24407824e 0x20a6269882888bb 0x18a2283c0550a0d)) (q (w 0x19aa479c63108ee 0x11fc2e648db91b6 0x111438d44838906 0x259609a88068b9b) (w 0x21d24b3c2f10cad 0xe7440949698b1a 0x117a1cec5350a72 0x1f8c2ba85d90732)))))) (q (q (q (q (q (w 0xc40e2439988ea 0xc00281528a6b 0xbfe17f847c82a7 0x14e62ac82490ff9) (w 0x258a13ac1f504e9 0x9f430645d98aba 0x6cc0dd861c9027 0x109c217811892c7)) (q (w 0x1aa423b869a92d7 0x17262e4864e92db 0x193a4b7c19b0c9d 0x1ffc1a9497188f2) (w 0xb1c16287328fff 0x16e435346f38de6 0x16e62dc867e8e67 0x25ce0cd81a50c39))) (q (q (w 0x1bc643586f1106d 0x20de353824b0c59 0x18b2487c90f0cd1 0x204437349758362) (w 0x2046184886e8dcf 0x1c561a9871506a9 0x187a4bbc31910dd 0x197243bc97310ee)) (q (w 0x19fa4b9c67700fa 0x66c3ec4885910a 0x25ee0cb865492f3 0xd424bec30b125d) (w 0x68431d497f90da 0x6e431a4981834e 0x66c3194983834e 0x6b432449858342)))) (q (q (q (w 0x18f24c2c9850c6a 0x112430d49878892 0x12ec25e898707a6 0x24be18e892e930f) (w 0x191a4c4c06d0c45 0x11dc34b46478892 0x191a4c5c4bf0976 0x11de4c5898708ee)) (q (w 0x262e0d281b70c69 0x262c30f81a10c35 0x1ffe43687fe9317 0x263634780710c51) (w 0x18a44c6824b0455 0x6b4328498d8d3a 0x6b432c463d8c7a 0x172e31e85cb0c8a))) (q (q (w 0x5b40b9842f01c1 0x18f60d0866681c3 0x240c3e88891100d 0x22461e886bc8fa3) (w 0x23cc34f88ab12bd 0xd3223bc98708ee 0x50423448ab90da 0x257e3e486aa91e7)) (q (w 0x1dd23aec5790eb9 0x13543ae498f9096 0x149c27784229323 0x20fa211c5430a8a) (w 0x21c40e244ef90e2 0x86e10d8270907f 0x264e32681270cf1 0x23da360c4d50d81))))) (q (q (q (q (w 0x179234bc697090a 0x20444145e58272 0x172e2e586ba9107 0x1cba4cac04b02b1) (w 0xe8c1cb472f8636 0x2a600b80a8872f 0xb4a1d1c21f0c41 0xcc416a42d38662)) (q (w 0xb4619882d085ab 0x213a310c2991181 0x12c44bc484f895a 0xcde19b882a8963) (w 0x1b0a415c2c71221 0x12bc24046c38aba 0x12be2a8873e8903 0x254239fc32d0e91))) (q (q (w 0x70c41747498656 0x230620f88fc905f 0x17da052c3310149 0xcd429c45f7866a) (w 0xb5e19882d68a73 0x1642195c32b0ff9 0x153c27f45918662 0x1ff62ae882489ff)) (q (w 0x244a203c4ad080d 0xcb436144ad8662 0x12062ab84808d87 0xcaa412c335127d) (w 0x66c203432b8ab2 0x14041ee862c880f 0x2446175835091fb 0x1c3c2a1883911e9)))) (q (q (q (w 0x23d628c86a88e1f 0x1312489c1230319 0x1872215c49b0856 0x17d4304493f833a) (w 0x65c43a49518d4a 0x18c434f865b00da 0x18d234fc9030cd6 0x65432d47db8fb6)) (q (w 0x1f5426449798cd6 0x121c24488cf132f 0x65449f49999276 0x115c411493f8fb6) (w 0x263a4cec4c51337 0x122c263499f8a4e 0x268e12d86709343 0x19924d2c91d0d41))) (q (q (w 0x21de43b862b12f6 0x25ee26488e50241 0x23f24afc99112bd 0xc6c38548fd89aa) (w 0x269e0ca86548e17 0xb4a4d4c64b0ca9 0x26b617d89ab824a 0x13224d7c1950c85)) (q (w 0x6a430f49419282 0x1f6e49f87db0c92 0x197a49fc25b06a9 0x18924c1c9811306) (w 0x6e431c49b1836e 0x66c33346398cea 0x22361b0888c9367 0x1eb618a813b0f59))))))) (q (q (q (q (q (q (w 0x26d633b89650d1d 0x197a4d8c9b10c75 0x25c4342496f92de 0x6cc0d3864892e3) (w 0x69c344464992de 0x26de24b846a92df 0x1cfa4dcc1a70ccd 0x169a30ac32d0c2a)) (q (w 0x103400445a780aa 0xd641d287a28e7f 0x1dba4ddc7510782 0x24223b7c5790b7a) (w 0xa5c431453d8a7a 0xde41be811c90c7 0x242612f850a86f3 0x26f634684850c9d))) (q (q (w 0x186a4aec95d0c51 0x18924dfc1bb0372 0x6c64b1864f0362 0x1a4a4b1c7a70e0d) (w 0x68c31644b7896e 0x12de25b86669383 0x12d633384b50d35 0x108a191c3230ee9)) (q (w 0xa8427a81c3043a 0x1c1c24587cb0816 0x51e0a3840e8847 0x1e12207c14b0e39) (w 0xeac21449c38822 0x102c0ab49c58f4e 0x201640287ca938f 0x1c1c15087e90845)))) (q (q (q (w 0xe3c3d344238f72 0x272e07686429393 0x1c1c22681570e0d 0x273e4e48706939b) (w 0x273c23384330781 0x10ce38384c3096e 0x10cc1ef89630989 0x10ce25a8707096e)) (q (w 0x1c1c26487070c02 0x190c0b5868888cf 0x130415682bb056e 0x121c244835f0706) (w 0x1be438349638e0e 0x119c21984b7139f 0x119e15d86428867 0x12d21e1c4610785))) (q (q (w 0x16a425644338866 0x12d61b086fc88c3 0x205225bc1af0c35 0x131c38345a98202) (w 0x12cc3008706902b 0x9dc3674601902a 0x18042618706902b 0x180625987070f5e)) (q (w 0x63247fc0fb11fd 0x6d430e49d188c6 0x10dc4dd49d38356 0x275e3ad800893ab) (w 0x13243f584370e69 0x18ca300c6010e0e 0x40422044b7896e 0x110239ac43306ce))))) (q (q (q (q (w 0x114426447eb86ca 0x22300c6010e0e 0x7841aa49d98d92 0x46c0f680a893b7) (w 0x10cc07d86df0dca 0x2a630087070982 0x130421989d10881 0x18024e8c6010e0e)) (q (w 0x131438349cd939a 0x277e1f486a693bb 0x18024f0c8570989 0x63a4efc70713be) (w 0x231c219809d10fa 0x17ca463c433013a 0x1aa415d824b0a32 0x277c1f584d50c5a))) (q (q (w 0x19c421780a90c86 0x152c2108735118e 0xf2c4e689dd02ae 0x2a630087070966) (w 0xf7c05487a70df5 0x2a630087070966 0x209a259c20110c1 0x180438383f50f5e)) (q (w 0x17ce21a880487eb 0xfd605483f50d4d 0xc922f9c5f313b9 0x231e1aa83530e8e) (w 0x152c33e84610e65 0x1c92230c51909f2 0x5343b2846f009e 0x1182027c0a90866)))) (q (q (q (w 0x13c054860112c6 0xddc4e880e5087a 0x1c1c1fa86010f5e 0x2a430085f30152) (w 0x2714211404f8d52 0x13c24588050816 0x13e05486010e0e 0x221fac9cf0c01)) (q (w 0x102c20789cd0e6a 0xf8c1ef835f028e 0x13c1fa86010e0e 0x9d2027c4330152) (w 0xa6c07140a983ee 0x12da0a3c119023e 0x153c355427593a6 0x66430e43df8aaa))) (q (q (w 0x26bc33343f58346 0x1bc314440f8cae 0x26d402789650b1e 0x248c3324423809e) (w 0x1a82219c98b0c82 0x69c342446192de 0x152e2308666896f 0x18b22f9c1ef0389)) (q (w 0x180635086890376 0x198a336c3310cd9 0x6ac32b44b7896e 0x65432f46ab8c86) (w 0x195a0cac64f0c76 0x6540ccc6670332 0xca60278328832b 0x129e1ac835b094d)))))) (q (q (q (q (q (w 0x26fc32081b50c55 0x7342d1822c8e0f 0x12dc34c45a3809e 0x179e1d485e6896f) (w 0x24fa0c5c8510315 0xa441a84735858e 0x1d961fb84c88523 0x1a0c33081a30c4d)) (q (w 0x20162ac86888c4f 0x462324c6490d41 0x19a2428c0d701ee 0xd0a491c66107a2) (w 0x26c434343438492 0x1554353493f8e0e 0x1c3443581c492c7 0x24b4219496592ee))) (q (q (w 0x262e22886fc92df 0x10ca363c6c70d15 0x13c35749af8bda 0x26c607686328d5f) (w 0x249a0ccc1990d11 0x224c2d14927865a 0x97c0e848939206 0x26d622984c89207)) (q (w 0xd1411f82eb1135 0x27363c68228937f 0x6ce32b81b30d11 0x1fa4dfc9bf0691) (w 0x1fe1878775131e 0x14b23dac7b50f6d 0x13c0bf452d809e 0x60e027818282ff)))) (q (q (q (w 0x12ea25fc04f097d 0x13c0c044bb809e 0x61602781848303 0x12f222fc04f08bd) (w 0x13c25c44bd809e 0xede02783b68973 0x163a1dac04f0769 0x13c39d458f809e)) (q (w 0x1aee02786ba8e77 0x1f623e4c04f0f91 0x13c35b47d9809e 0x15e602785788d6f) (w 0x165235cc04f0d71 0x13c3094595809e 0x1f8e02787e28c27 0x153230bc04f0c2d))) (q (q (w 0x13c16b454d809e 0x201e027880685af 0x15d235ec04f0d79 0x13c19b4575809e) (w 0x29602780a4866f 0x1832304c04f0c11 0x13c195460d809e 0x247e027891e8657)) (q (w 0x222248dc04f1235 0x13c2fb4889809e 0xe6602783988bef 0x261a2c8c04f0b21) (w 0x13c29c4987809e 0x1f3602787cc8a73 0x204a2ecc04f0bb1 0x13c4af4813809e))))) (q (q (q (q (w 0x2646027899092bf 0x11da4a8c04f12a1 0x13c3ae4477809e 0x1f4602787d08ebb) (w 0x172a3f2c04f0fc9 0x13c30a45cb809e 0x224602788908c2b 0x1b0241ec04f1079)) (q (w 0x13c3b746c1809e 0x1dbe4b48616809f 0x74a4b4c2630ce1 0x21cc11c401f803e) (w 0x1bc0c14873846e 0x27460928180939f 0x162e036858b0305 0x2ee20d80bb0b89))) (q (q (w 0x106e0b7859f0241 0x6144e9c3e70b29 0x13140b2811893bb 0x170430387fc82cb) (w 0xcc417985950af2 0xcb42ec47fd8aa6 0x277e1b484408bb3 0xf22348c9530d21)) (q (w 0x49c2e4474d8e9a 0xa642a145c9826a 0x97e12f867092a7 0xb5244fc89f0e95) (w 0x20e2105c2110416 0x12842624211893a 0x279613e82aa93c7 0x4624f3c7651295)))) (q (q (q (w 0x1bbc4a549e981c6 0x234e46986709297 0x60240fc579103d 0x177432a406d80da) (w 0x27ae40286870cf6 0x1f8a4f6c2b70d05 0x49c19b45158a2a 0x20264048594866f)) (q (w 0x249609d892510c9 0x26724f7c8df0fed 0x19c24f8c8e710ae 0xa7416449f383a2) (w 0x1fd63fa883e93eb 0x27a241fc42f01c5 0xb921bfc35b06fe 0x95c44d49e9861a))) (q (q (w 0x8da4fbc1fd0616 0x1c6200fc239003e 0x34414247199066 0x27ee1ee84bc93f3) (w 0x1bf44fec4590ec9 0x117a500c93b13ff 0xa5c41d4a0388f2 0x1492502c1fd0eea)) (q (w 0x17ec17043f987f2 0x107c3e545fb85c6 0x20de41b822a8f97 0x84e1a9821306a1) (w 0x15d2503c7a70f2d 0x280a2bac551090a 0x1ea44224a038256 0xfac26383eb011e))))))))) (q (q (q (q (q (q (q (q (w 0x282e23d86569413 0x712506c2b70ce9 0x260434348119022 0x1f9e3f385949303) (w 0x13b60df84ed0e85 0x89a16bc27d05ad 0xaec30d42278492 0x227c0f3887e941f)) (q (w 0xd4c1a888a707f2 0x23436f43f9861e 0x21fe0228064811b 0x472064c0c90ac9) (w 0x8f4338402f805e 0x1f843b182128acb 0x229e09d831505ca 0x1e7a508c70106a1))) (q (q (w 0xe1e08b811b070e 0x27323cfc59f1291 0x2602197c32f0746 0x260c3208665033e) (w 0x26062e486849293 0x260e40288b50c2d 0x1a8a46dc8db0cc9 0x18721eac79307aa)) (q (w 0x18dc33747938606 0x14b62ab852c8c6f 0x15342b988fd0d4d 0x2736130835491fb) (w 0x27760bb88c313b9 0x1b8a048c0911131 0x1d323dfc09d0f7e 0x140c2164899804e)))) (q (q (q (w 0x1baa216c6ad078a 0x10b41cb8803074a 0x8ec38b829705c6 0xa5e18789f70eea) (w 0xe5e1e483a1078d 0x268426388410df9 0xf1a1d0c3e90df6 0xfd434443a5811e)) (q (w 0x70c45143f58cce 0x136e26d88ac885b 0x140e375842d09e9 0x26c1b3838f0791) (w 0x1bee04c81928dd7 0x1c5e1ad840b10f1 0x268201ac0350185 0x64a401c4c5138a))) (q (q (w 0x220c00441938192 0xd32420c7211066 0x144243cc26b058e 0x66c3504511862a) (w 0x124e24988389147 0x249a2a9c5530cd9 0xcd42e3455d8aba 0x19b62ad89fa8b8f)) (q (w 0x177241cc33113a1 0xcb411345dd8662 0x162e19c858a844f 0x13c21bfc38306fd) (w 0x15443f244f18a06 0x15462aa86c08a07 0x1172360c0fb13bd 0x157c41e432d865a))))) (q (q (q (q (w 0xce619c840688bb 0x13a1efc3df12bd 0x155c47e404f8ab2 0xcec4028346880f) (w 0x15562aa8990868f 0x1cca2acc3350b45 0x156c448455f92c6 0x168e40288928ab7)) (q (w 0x74219cc5570671 0x1fec0c741d18136 0x1f9609e818c8e67 0x84a3fdc23f1269) (w 0xfbc3e5480590e2 0x3821f7c9a11046 0x267c1a940e1808a 0x1f2e37f831d0932))) (q (q (w 0x1a5e35e86970d75 0x190231cc6390cf5 0x712320c985134e 0x3b431f483d90c6) (w 0x55402381748c7f 0xaec35c415582b6 0x1a3c09a867682b7 0x1ce434446618cc2)) (q (w 0x264c0c046778cfa 0x1c04f40a5814a 0x274c0c0409f800a 0x1ce615b868a8d1f) (w 0x1e762a2879d069d 0x5c2448c2b70aa5 0x1a4411e415582aa 0x224e1b3874c8d23)))) (q (q (q (w 0x211e213859f108d 0x195434381af0c55 0x5c0c841af8362 0x10c36941b181f2) (w 0x1e92315c2d305a2 0x1b4e25089e30f8a 0x1fe447787a71261 0x2dc04180648f4b)) (q (w 0x71446781ed016a 0x9844e6870d0632 0x127424c84a1125a 0x20c50081948107) (w 0x25dc0e240838942 0xfd43868735115b 0x20e25080830fb6 0x71418c82c50699))) (q (q (w 0x9c61fa87db04e2 0xb1c3ea80350df9 0x127424c84a10382 0x9c40e187ca806b) (w 0x12843ed83f5006a 0xc3a640838106 0x1f2e3b3868884e3 0x4622a0c5270a81)) (q (w 0x193247ec11f0536 0x194c33c81271242 0x18b40cb8656824f 0x2d643f80b4832f) (w 0x1a22329c31f0f6d 0x7ac3384679833e 0x21fe14e895283d7 0x1af447b847912b9)))))) (q (q (q (q (q (w 0x6ac32a49218d76 0x218401382708cab 0x2ea013c09d047a 0x215c263427186e6) (w 0x18344a18590924f 0x7c60f889589263 0x1a2c31781a30cd1 0xf4c0db86bc926b)) (q (w 0x107e20f81188d7b 0x137426f83850db5 0x74012874c870b 0x91e123881e89bb) (w 0x1a8a26fc2490aa1 0x137e26f8669034e 0x107a2b1c01d0ac5 0x254259441f884a))) (q (q (w 0x23741e044258006 0x22604486708967 0x207a468c8d10ce1 0x4e40c448dd8492) (w 0x18b412986888313 0x1ecc40c85f292a7 0x1ac09645f386aa 0x1ae198818302fe)) (q (w 0x1b4c215805f11c5 0x128426387f9119e 0x10ae09b8008825b 0x4c2369c5a90fbe) (w 0x182c38c4131857a 0x92c2c542bd8e46 0x162e14d816c8497 0x202a305c1430fd9)))) (q (q (q (w 0x24c435b871985d6 0x1694114822b1286 0x24c415447f98b2a 0xd4c1aa82eb055a) (w 0x16542d887f9047e 0x202e04c88c88ff3 0x238e47387af1339 0x131a483c497120d)) (q (w 0x4e438f43af875e 0x1ea63d484c89287 0x139a4acc215003d 0x1543a6420f841e) (w 0xa3c37b44e78792 0x14ac106836f088a 0x184c35983450eba 0xf1a359c5790b7a))) (q (q (w 0x8ee285823b1102 0x1862285c6ef10ad 0x6744e7461986b2 0x61609a81848def) (w 0x1822070c0e1031d 0xd0428042fb85f6 0xc8425348818a56 0x11cc23a871a894f)) (q (w 0x1c6e486877488e7 0x198c34e824b0c51 0x70c18787b68497 0xdfe07c837e8c53) (w 0x262225fc557097d 0x255c403858f024a 0x262c413469d8b1e 0x155c350890d9296))))) (q (q (q (q (w 0x252c24583ee8aaf 0x1bf44cd43a18742 0x1aa21f7c8e71296 0x153e353854f0aae) (w 0x153e2a784f912c5 0x4741bc801b006d 0x122c23543798882 0x255e1f483c48aaf)) (q (w 0x1ea61f587a910cd 0x1f063e08159031d 0x9e617a827905a5 0x1c7a433c26d10d1) (w 0x1f4347471f8296 0x153c1a1468f8a9e 0x185e2a786168687 0x67e30f819f0c35))) (q (q (w 0x67c0da81a30c69 0x98c2f9874e833f 0x135435345f39032 0x9f4157862a8c3f) (w 0x124447942af83b6 0x1c4311462b8726 0x153c07286b680e3 0x9f411287e68c6b)) (q (w 0xcd62a7833505ae 0x11240ad87830d75 0x153c1a447838a9e 0x12ee2a784ba8693) (w 0x14aa297c54f0a5d 0x153c27e452b8a9e 0x14ee2a7853a89fb 0x12f229bc54f0a6d)))) (q (q (q (w 0x153c25c44bd8a9e 0xd162a783448973 0x163a280c54f0a01 0x153c28d458f8a9e) (w 0x1aee2a786ba8a37 0x175a35bc54f0d6d 0x153c2bc45d78a9e 0x1ae62a786b88af3)) (q (w 0x184a2cac54f0b29 0x153c3f146138a9e 0x15362a7854c8fc7 0x18323f3c54f100d) (w 0x153c357460d8a9e 0x201e2a788888d5f 0xe722fbc54f0bed 0x153c1cc439d8a9e))) (q (q (w 0x16462a785908733 0x261a3a4c54f0e91 0x153c2dc48898a9e 0x204e2a788128b73) (w 0x1d7223bc54f08ed 0x153c429475d8a9e 0x1f462a787d090a7 0x18522e5c54f0b95)) (q (w 0x153c2ac46158a9e 0x1d9e2a787668ab3 0x108a479c54f137d 0x153c40f44238a9e) (w 0xb5e2a782d6903f 0xcb22eec54f0bb9 0x153c3b7432d8a9e 0x25762a789dc8edf))))))) (q (q (q (q (q (q (w 0x145234bc54f0d2d 0x153c49045158a9e 0x20262a788089243 0x1e720adc54f02b5) (w 0x153c3e5479d8a9e 0x24c62a789308f97 0x91a46ec54f11b9 0x153c09842478a9e)) (q (w 0x1fe62a787f88263 0x1aca35ec54f0d79 0x153c44046b38a9e 0x153e2a7869c9103) (w 0x19fa34ec2b70c49 0x1e3441b46c78d8e 0x2306460841292bf 0x25424b1c91b0d41))) (q (q (w 0x203435449518122 0x1a922f0c5e10e22 0x146429547118c8e 0xf5e1ed83d6930f) (w 0x11021edc9b30cad 0xeb43fb498988c6 0x131c22683ad86be 0x264609e848d0f8a)) (q (w 0xe1e1ae842f070d 0x23aa14cc2990591 0x23b42624993827a 0x127c1f188ee91db) (w 0x246a476c8ed10ae 0x48c40945338a66 0x20bc10c84ec9337 0x20be13a868889db)))) (q (q (q (w 0x6324cec49d06bd 0xbc42d9499f8272 0x1a2433e812b0bba 0x7a2d9c69b0cae) (w 0x25aa0fec1bf03fa 0x1f76217811b0fba 0x246c2b984710f39 0xcc05b45738a9a)) (q (w 0x1e7613783f306be 0x9bc27583a90a11 0x48418c853489d7 0x109c2178701069a) (w 0x1e7401980b4884f 0x261421383f306be 0x21dc275826f0cca 0x190205ac64909da))) (q (q (w 0x9bc27680b50c22 0x284205ac64910ee 0xfce27680b5063e 0xfcc05a831f135d) (w 0x257205ac66708c2 0x25bc3388335866a 0x1a6433d831f026a 0x5dc25084971292)) (q (w 0x127446788ee87e7 0x1f6c32084278932 0xa7403f446182ee 0xd4c1a881e7038a) (w 0x3b40d083f30c52 0x12844a4831f016a 0x1fe321817708c2 0x18821f9c5f70ce1))))) (q (q (q (q (w 0x8fc03383f304c6 0x232400444618f6e 0x13ac18f846089d7 0x1f8409b831f06a6) (w 0x1142c580e088c3 0x1f84230813911f6 0x1fc333831f026e 0x62631a818888c3)) (q (w 0x62409b85a90011 0x18e419882b504fa 0x190c34487070f5a 0x62625084611292) (w 0x1a1a0dcc1b90ca9 0x6e632181b911f2 0x1a2413a87a713cd 0x9d60c481b9093a))) (q (q (w 0x9f42aa81070d6d 0xfe431182b58662 0x6a4486862f141e 0xad4326446184ea) (w 0x243432c83f90576 0x109c230818904ea 0x261433242b58c86 0xd4415686b687f3)) (q (w 0x17b42e543198632 0x18343fc82eb020e 0x48c033808b0c6e 0x6340c8833104fa) (w 0x1d6c07f864d109a 0x7b41aa4107835a 0xc640e2826b015a 0x394326833104fa)))) (q (q (q (w 0x63c0c88149008e 0x16a408380090102 0xfe423881ad125e 0x9d403f8189056a) (w 0x269432182b50d42 0x19f2023c189056a 0x25d432b407f9026 0x263c1a941078d42)) (q (w 0x11a0c4c731063a 0x149c0c481c5006a 0x11c083849912ee 0x1b2c399881c8313) (w 0xdfc00442758292 0x9d424c899d0dae 0x9d608380470e46 0x239c13a85270645))) (q (q (w 0x41c24c8047133a 0xa643ba42758312 0xa7c3ba42998382 0xa660e0829912f6) (w 0x70414e82a312f5 0xad44738298856b 0x1b5c1c188fd01f2 0x12640c4899d08b2)) (q (w 0x9d6023810704ea 0x1b5c1c187570185 0x9d40e1899d08b2 0x41c24c80470312) (w 0x41c39880828187 0x5aa041c0c307ea 0x11c01a83830daa 0x130404180c307ea)))))) (q (q (q (q (q (w 0x127437e8997020e 0x11a01ac047020e 0x8aa041c03513fe 0x24dc2b381c9048a) (w 0x7dc19a80c382f6 0xb5c2d282f705ea 0x259433785951026 0x66c351867b024a)) (q (w 0x7341554107906a 0x5ae2ca85b104fa 0x30c14681cd1115 0x204c16b81f503ee) (w 0x16942d8816b02f2 0x259433840c38b2a 0x41c32686590186 0x2d44618667106a))) (q (q (w 0x11c01a80830c92 0xa540638284816b 0xda061c2e302e2 0x23c40b6816f094e) (w 0x1240ff81c501ba 0x31e1958688806f 0xd42083c2b70689 0xf2c27e416b913e)) (q (w 0x5e61eb891a82e3 0x25220bdc9970fb5 0xf0c26141898992 0x18b40d286a08337) (w 0x61444241a58cce 0x4341a84185921e 0x55c0cd41f582da 0x1eac264419b8816)))) (q (q (q (w 0x1df446e42458e0a 0x20b213ac6690cbe 0x2184338428d8726 0x7344f2867c8533) (w 0xb9215ac6130ae2 0x4fc081830d100a 0x23a420142f58006 0x9400e8563072e)) (q (w 0xbd415a401d8012 0x7604880e5003a 0x7408085e50011 0x4044a18008803b) (w 0xc6626e8008804b 0xbac33e827d05a1 0x12402a888702e6 0xbd4430887d03e6))) (q (q (w 0x9418c8003012a 0x16542bb801d0ce2 0x78c455401d8122 0x12413088e1015a) (w 0xda012c1ff0e02 0x7fc38080250e6a 0x23b4001886100a2 0x113c35f4025812a)) (q (w 0x1c0445540378872 0x12639782630e6a 0x154356862b0049 0xc04a803710c2) (w 0x5042374025887a 0xc6c37340378726 0x11404281f5003a 0x23b443883c90096))))) (q (q (q (q (w 0x40c21f843d006e 0x21ac3fa401d8006 0x3944f482b4806f 0x94338805500a6) (w 0xc00e80910206 0x9ac40b8154803b 0x1f0c05780ad0752 0x4fc0a0804b00ba)) (q (w 0xc7c18d84f2804b 0xd440b381550766 0x50409f802507fe 0x1ad402e845300a6) (w 0x12e40c28698804b 0x163437685a50452 0x15c30b859503e6 0x16fc33880a30f1a))) (q (q (w 0x114c221873507aa 0x5bc22a825108e2 0xc6c0e2830d0e82 0x1ad402e816d062e) (w 0x14c13580b680a7 0x106c18b831b038a 0x1ad402e802502da 0x39408781150226)) (q (w 0x9600e80030206 0x484029c1e906a9 0x40c088805280ab 0x40c088897f0006) (w 0x9ec38040538006 0xc08180530242 0x1e342fb4053804a 0x71443c825b0ce2)))) (q (q (q (w 0x741a6823f0f86 0x40c02980dd021a 0x7344af40538006 0x19c42df85950b4a) (w 0x21b400e8735061a 0x21ac02980030206 0xc081805310da 0x58c380805480a7)) (q (w 0xd4202ac31b10da 0x9f432e4057858e 0x394156895d0d6e 0x48c1a880a38b7e) (w 0x94029813f00aa 0x2842087c0030206 0x43a089c23904ae 0x15408986710f1a))) (q (q (w 0x14c0258051003a 0x1fd40018103004a 0x94029805500ae 0x28a012c0030206) (w 0x48c02580ad0f1a 0x9a440c805b02da 0x25fc08681110e02 0x124338886710da)) (q (w 0xc081801d004a 0x734403401d9252 0xd6442b8822804b 0xc3c2f9404986ba) (w 0x42a029c26306a6 0x1561cd810904e2 0x60a02bc2f11355 0x17041f383490ff6)))))))) (q (q (q (q (q (q (q (w 0x1d4099818080b7 0x94c0d1881e80eb 0x2b61e684bc8147 0x67a081c8630509) (w 0x4364a481950f4a 0x1aea087c1010df5 0x67432f41118892 0x44e0cf863b0c4a)) (q (w 0x5e208ac2050ce1 0x1f1c3d34155867e 0x1a943d2863082c7 0x19ac4bc81a1033a) (w 0x157439c880882cf 0x5b645a85790b7a 0x5be34a89ed11b9 0x1de03d80770ac1))) (q (q (w 0xb3c33f82eb05c1 0x215403b822d03e6 0xcac13980bf0512 0x73439c82a9054a) (w 0x184c2b8816f0a72 0xcec0b6854d0b9e 0x1ecc254835480ef 0x22cc338407b84c6)) (q (w 0x5ce28382a082df 0x16520bcc0910c2d 0x24dc23941858122 0x1aec2c683cf00ea) (w 0x67e0488617123e 0x244153858902fd 0x21440f6811a8347 0x110206bc0d708a6)))) (q (q (q (w 0x114c37286c106fa 0x123c495870483c7 0x23bc24e84c683db 0x7fe048822a83eb) (w 0xd1a114c0910451 0x2440bf422b8122 0x60e048818282ff 0xa9a0c0c0910301)) (q (w 0x244154422d8122 0x9c6048834484a3 0xaaa13dc0910549 0x2442c742898122) (w 0xa9e048873a854b 0x1f3a154c0910d75 0x2443e442ab8122 0xb3e04886b6856b))) (q (q (w 0x1ae2170c0910af1 0x24430942f58122 0xc6e04887e28633 0x1f9a191c0910a99) (w 0x2443f743318122 0xd1604885ac8677 0x21d21a3c09109b1 0x24448f43498122)) (q (w 0xd66048891a869b 0x1aba1bec0910c11 0x2441cc437f8122 0xe66048898c872f) (w 0x15521cdc09107bd 0x2443ae43a98122 0xf0e04885028767 0x11721e6c0910ab5))))) (q (q (q (q (w 0x2442a843cf8122 0x13e048804e87af 0x23ca1efc0910ecd 0x2442bd43f98122) (w 0x100e048842287ff 0x207a20dc091139d 0x2444f544238122 0x10e60488836884f)) (q (w 0x15d2227c0910edd 0x24434b44598122 0x1186048851488bb 0x2482203c091080d) (w 0x244404448f8122 0x56e048815a893b 0x1f2a052c0910149 0x24426f44a78122))) (q (q (w 0x91e04882468953 0x1af2036c09100d9 0x2442a744b98122 0x136604886b28983) (w 0x1bda26ec0910d1d 0x2441a144df8122 0x13ae04887828687 0x9213ac09104e9)) (q (w 0x24408340258122 0xbee04882fa820f 0x15ca279c09112c5 0x24429945038122) (w 0x16e048805a8a2b 0x28a03ac09100e9 0x24408840a38122 0x55604881548223)))) (q (q (q (w 0x49a03bc09100ed 0xc3c502409182ee 0x149e0bb87d0824f 0x382201c2cd0805) (w 0x4942c840e1800e 0x19c04284388a67 0x109443e882c8a6b 0x25604a83930006)) (q (w 0x1aa434488910cf9 0x24c04281a48a9b 0x12240bd454f851a 0x131a0bdc48d0df2) (w 0x153c0bd8469138e 0xa3404980850726 0x1ebc37c87a0810b 0x13ca049c3930e3a))) (q (q (w 0x11b423883c10796 0x21604280930726 0x169414681cd0a69 0x24e04a8671030a) (w 0x24c2fb823f0bcd 0x11b4042836106be 0xa3403380950ce2 0xe4c237840b0726)) (q (w 0x1634036862c810b 0x1aa2049c67102f2 0x195c13e89ad0e6e 0x5040c285770cfa) (w 0x199c04281510096 0x1712042c0850296 0x256116851b04fe 0x5063ca84010bfd)))))) (q (q (q (q (q (w 0x159a0a5c77b0ce1 0xdfc21183010582 0x54617085bd068e 0x5ee17c820b0a75) (w 0xdcc00684750175 0x42c08484bb097e 0xf42d785830dda 0x6843e6822d0346)) (q (w 0x4cc02a403d81da 0x1b4425d84bf001a 0x1634376810b02fe 0x3607681a10b06) (w 0x4cc23a850f0bad 0x15f42bf85610ad2 0x3c05e841d01aa 0x684085810906ea))) (q (q (w 0xdc404a400f8516 0x12fc099801308ea 0x17a40bf86d10976 0x3c2c085850b0e) (w 0x16bc2db852f04a2 0x3b401e800d0c06 0x22006c4490342 0x69c32e400f9062)) (q (w 0xbac46640138cea 0x9f409182d1031e 0x1a2201ec1f305ae 0x11c40274055820e) (w 0x1a1409a8674812b 0xdb42b084728177 0x116c1da83b7002a 0x67a05ec075025e)))) (q (q (q (w 0x163403a89370b9a 0xac47e407582f2 0x9bc46340d581fa 0x283c22483b28217) (w 0x18c2f684f4825f 0x1fcc0ba85490762 0x194c3a3829b053a 0x18e02387e1063e)) (q (w 0x1b4c45c844902b5 0x18e31e81b700c6 0x204c16b82090ed9 0x63404581230ce2) (w 0x3bc07481d90322 0x1934256888b01ca 0x145c28e80470f36 0xbd41d9865b0b62))) (q (q (w 0x192c15d82b5030a 0x6b431e8063123a 0x204c38c82ce808f 0x11c321406384fa) (w 0x4ce072895c808f 0x58a0cfc0470d41 0xad20d0c9e71316 0x72444786810576)) (q (w 0x169411481ff0396 0x13240c282870886 0x9ac13380ab038a 0x2e40d088c7047e) (w 0x1e943e0815900ce 0x16a40cf86430e12 0x2ac3af818c8157 0x16a44eb40ab8b52))))) (q (q (q (q (w 0x18c33e40ab8156 0x644091814901ca 0x2ae05580810f76 0x2e631181a90c99) (w 0x12c0c880e500c6 0x2ac32181230272 0x68e50782ce80c7 0x69e13e82bb059d)) (q (w 0x24143fb40b98172 0x73421c41ad889a 0x1314264849b0f72 0x2e40c285a5035a) (w 0x63407280ab0c86 0x63c0228067033e 0x9b41c2406380c6 0x209c1d78451108e))) (q (q (w 0x18b205cc3e90db6 0x2ac0dbc6570352 0x147c27f41c98c86 0x1a040e5c67f0a42) (w 0x232403381ff1262 0x17c41aa823f0012 0x7660c285a505c2 0x15dc16980a90b21)) (q (w 0x22140e540a9830a 0x2400580a90d02 0x56c0ec82cb03aa 0x17c410f87b505d6) (w 0x48c18f831705c2 0x1241e583ad0f6a 0x11443d38905124e 0x4dc10f8443089a)))) (q (q (q (w 0xddc3b084408017 0x126c42b848d0826 0x4dc00584c50992 0x67c32180630392) (w 0x282c1be400b8156 0x110422182b48093 0x87c05081870042 0x13445e80e080c7)) (q (w 0x249447683510142 0x724432813b061a 0x2c055821f033e 0x250c09b88ca8017) (w 0x19c432181b70153 0x85411c40ab8016 0x22c3d281a1064a 0x2ac4e6892d04c2))) (q (q (w 0x67c00586711166 0x1e9413088c68017 0x2ae005840e8117 0x1c2c10240e18f4a) (w 0x96c1aa81e1061a 0xf2c1eb418790da 0x18bc14d88b111de 0x8fc12d8263038a)) (q (w 0x6740c3835306a2 0x3843ed86430e16 0x1a8400586670016 0x1e940cf4047808e) (w 0x11443b240ab8156 0x58e0b184c481c3 0x59c3da82eb06f9 0x215c48284a10dde))))))) (q (q (q (q (q (q (w 0x10cc3ed864308e2 0x11e00580470156 0xaec0ce83a90c5d 0x131441384430cce) (w 0x2c0558433008e 0x74220400b8c86 0xddc1c188511182 0x132447689f110ae)) (q (w 0x7622984c5091a 0x2c00e81970ccd 0x2ae4be8810808f 0x59e19a897312b9) (w 0xbec08d82ad0b71 0x195c0b380e50a32 0x24435482e10bfa 0x9844ac832482cf))) (q (q (w 0x59c33889cd125a 0x10bc43580ab108a 0x13142388999119e 0x114c26483fb0cce) (w 0x11c26280830157 0x11c499800b08a6 0xdc00540478016 0x20e02388a2806f)) (q (w 0x20e04180370cad 0x19920b3c30506f9 0x11c01b808307b6 0x229201bc047034a) (w 0x2312023c45501fa 0x3140e28869058e 0x1b7c02589d88107 0x1f8401641878dc2)))) (q (q (q (w 0x61c0508701038a 0x1b7c02580fb0106 0x28637f802d8dc2 0x128c1a9821b0a81) (w 0xd40df831d0e62 0xdc4bb80a1005a 0x20c004402d8016 0xb438688970107)) (q (w 0x1b8436f804b01f6 0xb6005803712ee 0xb42d4892f0105 0x1b7c02580fb12ee) (w 0xb600580370dc2 0xe62041c04b0105 0x20c36f40a1839a 0x11540d880a68107))) (q (q (w 0xd4414f811b022e 0xdc07d86df0f66 0x29e00582c50382 0xd441aa82190105) (w 0xfca041c6e101f6 0x61e1a9823f04ae 0x7140c382eb00fd 0x12c03380090eb6)) (q (w 0xb1c37081230dbe 0x2c01b80a70106 0x1d0c40985b880ff 0xab4175834b043a) (w 0x146417085fd030e 0x20e37a812300ce 0x1aa20c3c45302c9 0x8fc3744197805a))))) (q (q (q (q (w 0x25c33880670bee 0x84c0b540978dbe 0x20043bb87010616 0x1407d86e1012e) (w 0x1c0204bc6df002e 0x4f437a82c70106 0x25c36f86e1029a 0xb4053807f032e)) (q (w 0x104a005c00b006e 0x6ec352402d883e 0xadc01680630c62 0x14001800b0d12) (w 0x21c44b86710202 0x1f940c68099002e 0x2c04381af0202 0x61c0058600806f))) (q (q (w 0x4040c68017010e 0x5d41d8854880c7 0xc84252811713ea 0x114c0d7803701ba) (w 0x70447e84550d6a 0x21c080800b00c6 0xde0808191002e 0x190c34481b50c59)) (q (w 0xde01b800b0b52 0xe2a031c7a50225 0x17c1af81c506ca 0x79c164405f80c2) (w 0xac06a811f016e 0x1b32030c0fd0016 0xdc00580610992 0x18601b800b0312)))) (q (q (q (w 0x1fe01b800b0311 0x132c42b8169008d 0x46406f805e808f 0x1b3401580d5023e) (w 0x18403f80fd008e 0x1922023c0370016 0xdc00580470992 0x4e009867a808f)) (q (w 0x114c02fc00b0a95 0x11e01b804700c3 0x1fe4a480630329 0x11e01b800b008e) (w 0x1b341fa845313c1 0xe0c01b800b0226 0x1e940ca4047808e 0x11c01580839292))) (q (q (w 0x199a015c0370016 0x190c01b800b0cf2 0x215c20987ea808f 0x1406f84c5091a) (w 0x11c22980fd0232 0x20fc26240878056 0x114c47e8119010e 0xac002804701fa)) (q (w 0x24015c03700be 0x11e22984c4806f 0x2c031805f091a 0x2c0cc406380be) (w 0x1312031c063010f 0x20ba04bc48d1322 0x13142648487119e 0xe4400440a78016)))))) (q (q (q (q (q (w 0x1cac01580a70f4e 0x1c240c680fb012e 0xac38440a78056 0xde3958036816f) (w 0x189206ac6e10d55 0x1b8432181a91106 0x2c06a864f0012 0x249a06ac72b0056)) (q (w 0x1b8424687c5075a 0x29c20580b701aa 0xde01b8062814f 0x24fa05bc0fb0fc9) (w 0x2c01b80b71106 0x62a01bc063014e 0xdc0dc81af01f6 0x29c395802b0016))) (q (q (w 0xac031870900c6 0x1a8400581b2806f 0x29e1f083c480c7 0x1a2205bc6d300c5) (w 0x7a401c40d58016 0x10aa01cc0af0166 0x3ec4cf80af8056 0x18c05b800b127e)) (q (w 0x8fc28483a280c7 0x188c0da8674816f 0x18c4179837c81bb 0x2c06e8471036a) (w 0x4e402e81ac81bb 0x4dc265800908a6 0x20ba02ec02b093e 0x20ba06fc00b08a6)))) (q (q (q (w 0x37c26440fd8016 0x46402e88ee8233 0x1b8441389ee80bb 0x46406e86888233) (w 0x11432181ad13c6 0x4e42f288fb0dc2 0x11602e800b015e 0x31422083bd03c5)) (q (w 0x6340258159019e 0x37c07e80fb0dbe 0xdc015805d008a 0x1cfc360404580c6) (w 0xac1f583f7119e 0x12e22984c908a6 0x17632b81ab0d11 0x6ac34280490d19))) (q (q (w 0x2c09b86770cae 0x190c015800903ea 0x10344ef404b8096 0xac467800901fe) (w 0xfc43d383f707d6 0x11403180370096 0x190c005805c8097 0x176022804b0fbe)) (q (w 0x1e9c02e876b0d81 0xac1f883f7119e 0xe202ec04500c6 0x132422887a700b2) (w 0xe6040802b136a 0x12c01c83eb00b9 0x66201cc063008a 0x11601c800b0f4a))))) (q (q (q (q (w 0x3dc42880d711c9 0x2702025c4530056 0x1ff43354059808a 0xff423884a106d6) (w 0x16432e87bd098a 0xfd44f8893508a6 0x2c01c80450226 0xddc099844080b3)) (q (w 0x237c3de83fd0826 0x197c05d862500de 0x27c4229803700b2 0x189c08983f50096) (w 0x152c0058039008a 0x1342022c00b0072 0x17540e3844b06da 0xa2c0f9824d046a))) (q (q (w 0xd0430685910766 0x2204047823f067e 0x12a426a86710a02 0xc642f885fd0bd6) (w 0x1994351813505c2 0xf8420a80d51372 0x4c25b810507da 0xdc00589490d9a)) (q (w 0x4e02283cb0072 0x4c02283eb1381 0x2c34480390cce 0x44c4da86cc8027) (w 0x4c26440378016 0x11600580390a96 0x11202cc08f0ce1 0xdc041803900c2)))) (q (q (q (w 0x4e00980390016 0xb3a01bc2650ce1 0xda44c4403984e6 0x1d8c42284c5008b) (w 0x46c01980130056 0x2407b80d911fa 0xce02f84530056 0x2407b8387119d)) (q (w 0x2c26284c90592 0xcc02f84530056 0x3dc4b588ce8067 0xac26284c90012) (w 0x17c22980330062 0x2402584c88067 0x2c229803307ea 0x2c03f805f0056))) (q (q (w 0x114c42283f48067 0x17c005810d03da 0xcbc338404b81aa 0x207436585a503e6) (w 0x4fc4f887a5030a 0x4c005810d010e 0x354019800700be 0x4c4eb800b8096)) (q (w 0x13440e402b8056 0x1d6c0158149031e 0x1fc2005c0130016 0x20cc307818d01ea) (w 0x11e400583588027 0x17bc429402b8d36 0xe3435483d102f6 0x4ac23c803b0de2)))))))))) (q (q (q (q (q (q (w 0x210434d82bd0cfa 0x31446a86c08067 0x2407a884d031a 0xe5c20284170066) (w 0x176c2da8a03109e 0xb840bc831b0c0e 0x20cc005802b06de 0xaf433e812b0886)) (q (w 0x4c32b88410d36 0x4c32b84790552 0x4e00588410d36 0x25b439080850011) (w 0x1a4c35386c90de6 0xd3415483d307ba 0xce009862d0016 0x195c28483cb08b1))) (q (q (w 0xd4c0e284ef043a 0x1aa4433800b0f66 0x7c4282403b8de6 0x4841e584e101f2) (w 0x116424288530236 0x21c41a88657053e 0xec13481c5058a 0x1aa443380130016)) (q (w 0xee17086070de6 0x11f427282b10a55 0x111c20484fd0a2a 0x1064353800b0c3e) (w 0xec35383dd0cda 0x177c2f885fd0886 0x18b400582e10066 0xb422040338026)))) (q (q (q (w 0x5340048021002e 0x1b7c07d86e10292 0x195a016c4430e46 0x63409d814d0056) (w 0xf4c07c80330cfa 0x4c31686c90d26 0x1a4c1e9834c8057 0xac39180090e26)) (q (w 0x2c019867d005a 0x7e2009c0130c5a 0x15ac2b385a1104a 0x9e401f82f7126e) (w 0x3cc07882d71026 0x9f42588839024a 0x135c15c852a8057 0x111c222839d09c6))) (q (q (w 0xf0c22c84af090a 0x181c2fe800b0a32 0xb6242816705c2 0xab416387ff0abd) (w 0x21ac43384068067 0xd541a8823f09de 0xb432b88710066 0xb842fe86a90a32)) (q (w 0x71428b884a805b 0xd441a982c70066 0x20ea019c871063e 0x1d2c10b87011086) (w 0x19f44bb830f0a4a 0x2c01986570056 0x16c41f380130cce 0xb842fe81850aee))))) (q (q (q (q (w 0x1d41984013805a 0x16342e88475017a 0xf440bc844706b2 0x1a9c0058693079a) (w 0x4c22486428057 0x18b41ee834c805b 0x2c13182610d4e 0xd3441483b28067)) (q (w 0xcc1d486a70077 0x4c32182bb0016 0x69c321402d805a 0x146429640338026) (w 0x199c45386a912da 0xaec005869b001a 0x195c00986430892 0xe4305400d8cfa))) (q (q (w 0xaec019867d001a 0x3632b80130c86 0x2440584b90d25 0x1b4c0c6862d0272) (w 0x3940768667026e 0x190c2248657001a 0x7dc16a400d8026 0x13ac33e82eb0252)) (q (w 0x1aa42da856d0f36 0xdc428b84710906 0xecc15483c30636 0x19c4005834d02b6) (w 0x3422482bb005a 0x4c32180e901de 0x4c0888642805b 0x5843c440338016)))) (q (q (q (w 0x160c2da810902be 0xe625685af0b56 0xe433e830f09d5 0xb401984850d52) (w 0x190c15d8449001a 0x1aa2006c00b0026 0x11c428b85190a86 0x304266888a8027)) (q (w 0xd5c2418475060e 0xb60de856f0b3a 0x9dc36784cd0a25 0x14ac0ee82ff005a) (w 0x17e417085fd0026 0x111c0c285b10636 0xbac0068689088a 0x13ec3c84013841a))) (q (q (w 0xf2c11f852b09a6 0x1b3c28684ce805b 0xc642f581850b62 0xce294800d0d12) (w 0x13641ec81cd04a9 0x14740aa803303ae 0x4c1ac802d0a52 0x1a24253849d041a)) (q (w 0x17f42de800d088a 0x254154401385c2 0xce1fc8670805b 0x266a01cc33d055d) (w 0x106c311404b85d6 0x17612c81fc809b 0x16f419480390aa5 0xe618d85b505c2)))))) (q (q (q (q (w 0x8ac13882530d39 0x186245880280bf 0x2b2031c2f10a65 0x6f42b783570906) (w 0x4c01d407585fa 0xadc195823f0077 0x4c016407f8d42 0x12042228408805b)) (q (w 0x2061e883cd0666 0x1a9c15b8013079d 0x602009c6a100fe 0x39c098856b00d2) (w 0x159c12a806b01d6 0x272c2564069837a 0xf943ea88d880d7 0x29409184930916))) (q (q (w 0x1be4f8806f0676 0x212437e83610965 0xfa430c87d50f2e 0x280430e806f0ca2) (w 0x1634321806f93e2 0x280430e407f82f2 0x4c161807e8107 0x1aa03fc2f105d6)) (q (w 0x163403783190ae2 0xbac178807f02f2 0x16f4083867d0026 0x20a035c6a905c2) (w 0x5c2037c6c70146 0x94c041407f89c2 0xa0424a40838cb2 0x88c103803f0022)))) (q (q (q (w 0x18c3ec883900ae 0x6142bb81790b1a 0x11e250804680af 0xbc416186430cae) (w 0x18bc127806880c7 0x1a6322812d0ce6 0x145c261807f0a91 0x13541d4893d0886)) (q (w 0x16f432b84a100d2 0x163417085fd0be2 0xbb417882eb02f2 0x1a6031842305de) (w 0x18c034804700dd 0x15c041406385e2 0xb0c321804706fe 0x4c33e8063093a))) (q (w 0x83a009c6a900d6 0x76c15f8537073e 0xca424e837d0c0e 0xbcc28c84f905c2) (w 0x14aa023c0130cfa 0xb8426a85fd141a 0x2bc5190cfe 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,23575750664013640577925126),(5,33),(6,1581153),(7,752188558744338570),(9,7084387462009241993247),(14,8301904114769336672400),(15,96768768688296),(18,3221610538),(19,981898529965686943),(21,1080977166776885279),(22,1139464036401217568),(23,65289410679054060817121415),(25,96720965417101575888158752),(26,1139532212229767201),(27,132503030603822),(28,562985691509014560),(29,1085464273729552416),(30,11585424569236425269307),(34,66801121454999589233016966),(35,8892195436915402735647),(36,85770296320060),(37,12684845115),(38,708157922834867706985820971030),(39,9335043341597928783904),(41,132504104689839),(42,175934745837600),(43,1080969476168458298),(44,113809185431598),(45,1072108970650359255324858507286),(46,132503701938349),(47,96721149767475111555203104),(48,16980386011),(54,10551749296938616569873),(56,6862837357200896548879),(58,479133691218048271657400916156215307010077),(59,1080977164629041184),(61,1085473625552052376),(64,111234162470882258308423712),(66,14698537099),(68,79724190687278),(69,76170628539851801713901713),(70,113810125037713),(72,981886983817388059),(73,783705502147403802),(75,1013430323353198744),(79,927828394523099279),(80,91282754799957861403934767),(83,954876934013198478),(84,11745353885),(85,76170628539836407276052625),(90,1139532212364083233),(91,8707800057076181770287),(92,132506252337345),(97,990895284665163930),(99,12885295136),(100,103366643605651),(102,103366643761299),(109,527418073891008798754985894024),(112,15101141137),(129,139102986330258),(131,175926223011872),(133,76171218835662159144485009),(135,113810125045895),(136,53332488224793),(138,837766299258241070),(147,76473413397078220318564523),(150,9335133488915277914257),(151,5608458773935159451664),(160,1013430326574399630),(163,65289816381322892860866696),(165,837760799686606894),(168,1747465379258957856),(169,981871590655615111),(171,123709286916303),(177,15101296785),(178,68010047157495888950247560),(181,106115490078890),(182,8855301882247194730528),(183,12550660142),(185,9335043409777113260203),(188,428),(191,1288047087694594070),(192,1288047087694594062),(193,1288047087694561294),(194,432),(201,6936818032266620067982),(202,864778000343957537),(205,68010158000120707742744718),(208,16980385937),(209,684626311553138704),(232,932341891634372743),(239,93469830922286),(245,128104447197230),(250,16980386000),(264,139104395993293),(265,106115490021547),(275,11142342363015744405542),(276,1360113478899417102),(285,8892267506061763010702),(290,1013428677575827609),(291,8855220860884946976800),(293,4868318094491412269968084883996694),(296,170428060712982),(303,132503030800430),(312,1441187618913452064),(314,8855301933373612883998),(317,170428060811302),(324,170427658059798),(328,106115490029747),(329,1085473625216540847),(331,5132043903511762050329466895646862),(332,93468018917422),(336,139104060408020),(338,17594266599438),(339,562985690770702365),(340,53332488683552),(341,11806479192865420607517),(360,1414163272303001642),(363,3959767066),(367,58337570675922776699854991),(368,413),(387,37478951172067865624117276),(396,420),(401,424),(405,4362469408),(406,1441187618913378336),(408,17594266632214),(409,12987016787981905813536),(411,1288079523287638041),(412,436899194788372509),(413,10551893412126692425745),(417,11806425149670160793647),(418,37783211921949166198521888),(419,1441220604597805088),(420,10551947455322220896270),(428,53332488618016),(433,1085481323139809415),(444,534853572365972554773314044048),(445,1135039611141693582),(446,8389361724),(448,132506990485680),(461,138554571948088),(464,139104395993307),(465,1080969473349263407),(466,936862535235526801),(471,132506252345520),(473,6980042808),(490,1080987069696835665),(495,175926222913568),(496,116562259992721),(499,3547423),(503,139104395993241),(506,864778000343892001),(511,37783211921949165929889821),(513,65894057876106442438860822),(525,10551893412126692392977),(530,113812004266123),(531,792349332072929274772731658272),(532,139104060408025),(534,139100771688618),(551,409845160357371918),(558,76169927396920719559032864),(559,1558296054712582170),(560,7785300018),(561,14832787611),(563,1245241),(571,871585958027251676400140951584),(583,65894057930196371574030368),(584,121510733349021),(585,139104395944141),(590,35738154893344),(594,139103053611165),(595,175934745739296),(598,170428262187030),(602,1139534415615615175),(604,436897547668365329),(606,1585320401323032608),(608,56220806644775441016283158),(616,196820165247014),(621,8892344070006086434985),(622,355810211233259546),(623,10551893411576533925905),(627,981898531509198990),(628,1139516821147566234),(629,1139514066327568409),(630,16980517037),(632,131957301805243),(640,1657386792259289136),(641,626455997486003321131781193760),(643,130305953980587),(645,1085491220087242909),(648,1139531114798792861),(658,139104060145844),(659,62266542601536204991356950),(661,206715971502136),(668,62126769430560),(669,1711436585126035516),(670,9335137990317962666160),(671,120410617782426),(675,9335115471769533120691),(678,1441290432110084128),(683,1139534415481421978),(684,3154460686),(688,213856219643910),(690,93469629595694),(691,213308745809960),(696,3449143),(699,3547451),(710,3514655),(713,1139516821147631770),(715,6789090952341407989849),(716,3186987),(717,102815008776326),(719,14832836817),(721,7600923336362504347690),(722,3547439),(723,114363102224523),(724,10671497351),(728,3547447),(729,8043645209530870464544),(733,16443400371),(736,3547457),(737,1135039611208818888),(739,166029477404714),(740,58035412769258448464633883),(743,3481903),(745,1135039611208827080),(748,508942496047685664),(749,3514715),(750,11806208973589243494429),(752,194080714489916),(753,986399381686542483),(755,132505983885488),(757,3449191),(762,1135030266030686301),(763,3221610510),(765,846779546229653676),(770,116011027513491),(778,292764765259038737),(783,1966185),(799,981868287690530839),(803,1134990677303369817),(804,1008911880251736097),(816,8043708259925788049435),(822,12987016787981905428497),(840,932341341542989970),(847,708177872841365309530366246959),(856,1080987066072694873),(864,65289742819552418518474886),(865,11806425149669892284448),(866,8855419025868775497821),(869,102816082509963),(871,170428664791078),(873,10671595665),(876,842267148361449518),(878,1139513522008596634),(879,10671562894),(880,10671571097),(881,113811198828698),(885,986402131606364295),(886,3514721),(887,132506252411081),(888,139101174177937),(892,1013431426891784399),(894,139103322218696),(896,106115288629401),(897,1139531116141191322),(898,123709823770777),(902,139101174358189),(903,9335137989217175961781),(904,1135030261601239129),(905,113812004135051),(906,106115422879897),(907,139102919499930),(909,1139542659738050732),(911,120408268595339),(914,986403780940742794),(915,932341340804694166),(916,1085473625686343726),(917,14698143891),(918,114363102470286),(920,139104395731117),(922,106114617516185),(924,131954281152569),(926,138548934615101),(930,132505715417264),(932,1441187617638187025),(933,103366643843242),(934,981898531508961418),(935,1135039612819210412),(936,981899081869263046),(937,1135039609061081256),(938,114363101986951),(940,94018915745931),(941,12550660243),(945,102816753819802),(946,123709555286161),(948,842270998531358858),(952,986401578427768970),(953,113810124955694),(954,1139544862250991788),(956,1572921),(958,105563719933982),(959,120410080764051),(960,945868085222645907),(962,990912328639144083),(963,837765749099683982),(965,96768432914478),(967,16443138194),(969,5756032738067560767504),(970,123709756735695),(971,1085491220020134095),(972,1135030815786868892),(975,132505983983792),(977,132506990543048),(978,15100780689),(979,15101272268),(980,123708950847630),(983,123709890977992),(984,1139544862251253964),(985,12953493680),(986,8855306453474438480016),(988,132506252378321),(990,15101264077),(991,113811198828691),(994,15101296841),(1001,138554371711148),(1003,1135039612819579088),(1005,711654513233231905),(1006,547234787217611050929297162374),(1012,130307229155533),(1014,869297544366366874),(1030,208915598639164),(1031,8080516174183870578843),(1033,4027015194),(1034,170428664815654),(1036,132504104689837),(1037,12685041810),(1038,102815746965650),(1040,10268893322),(1043,16175079644),(1045,1013428676367556761),(1046,986402131404865678),(1047,864776900563828769),(1049,87421443252359),(1053,1139542659738009772),(1054,1139531664017686696),(1058,123709555335313),(1068,1819489987075645487),(1069,102816485294234),(1070,1139531114798727325),(1071,792729753027223687),(1076,106114684625049),(1079,106115490029721),(1081,128104917229738),(1085,98416425255046),(1087,139102986379445),(1092,106393072869272050417238048),(1093,170428262187046),(1094,9335038906177552965786),(1097,981898527750832263),(1098,164378196393990),(1100,8043712753078981705863),(1101,846779546095444138),(1102,986407078938722451),(1103,103366643884202),(1104,101716571013289),(1108,102815948431406),(1110,1139516820140916889),(1111,12416508038),(1115,846779546699251858),(1117,9298172442927037055132),(1119,53199082445646305766228104),(1123,9298028310144090341528),(1125,96217938935946),(1128,96767157788718),(1129,132503232192558),(1131,1139516821147680944),(1132,1085491220020134100),(1133,9298167939323516395550),(1135,1080981022584717456),(1137,132506252435609),(1139,132506252288153),(1140,981898531710288010),(1141,123709756252314),(1142,15101190301),(1146,2064501),(1147,7600761199081552486428),(1151,96217938993297),(1152,117111814414470),(1153,1085463728806281351),(1154,123709890961565),(1155,1139531115805499549),(1156,1085495067505189033),(1157,1139526716819398811),(1158,16980517089),(1160,12953518141),(1161,10671538203),(1162,1139513522210095258),(1163,846779546028318867),(1164,1139516821147631786),(1169,8855364983771751915550),(1180,1013430876934668495),(1181,123709823328401),(1182,206715971575864),(1184,1085491219214639249),(1186,1013431426891849881),(1187,1823983689688825871),(1189,139104395993304),(1190,932341891634348167),(1191,96768164479022),(1192,9298167939323382202428),(1193,105562780868657),(1194,2140020494574620327942),(1195,1085491219147604110),(1197,106114953125934),(1200,12886147129),(1203,85766269542459),(1204,132504104607790),(1205,995412625906122888),(1208,8043645193034236928064),(1216,65893541569970098078474267),(1217,28724166703),(1219,206716575481912),(1220,995414278193504406),(1225,123709756268701),(1226,8043618171440365453455),(1227,123709018439833),(1228,123709756219537),(1233,106114751733806),(1236,1008892088639234076),(1240,702645106834112535),(1243,1139531116342124698),(1245,1085487370924056774),(1246,9298023790046486437952),(1249,120960977428627),(1252,1013430327245922507),(1253,10200801303),(1258,1085487371528044751),(1261,106114684625063),(1265,139103322177693),(1268,869297543829495962),(1272,132506251927705),(1273,792726452680319022),(1276,14161445043),(1278,123708548259985),(1280,139103321661585),(1283,1085491220020060364),(1284,123708951093393)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2521348,get4 s2521348 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2521348 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0xbcc031c2b70939 0x1a24009804700ae 0xf84396835e8027 0x13e221804e808f) (w 0x24e202bca0112c1 0x170c4ab40698dfa 0x542035c3e906f6 0x1cc4a3856110b2)) (q (w 0x1be17085bd068e 0x1aa2009c00b0025 0x1d943d740398072 0x48c475407f898a) (w 0x1a82041c3310a4e 0x1f141fe400d801a 0x542684087898e 0x17ac07981cf054a))) (q (q (w 0x81c4aa40158632 0x5f42ac85f70086 0x1f72021c0f101e6 0xf8c0ab844106ce) (w 0x114c26484c5048a 0x39400689cb1412 0x272c2298794811f 0x22740a34095801a)) (q (w 0x237c1fe838306ee 0x114c00e84c90f7a 0x340bb89cb1332 0x244416840a381ca) (w 0xab40e3823d03e6 0x15c413e84ad0512 0x19c0c285770632 0xfec4a040a5854a)))) (q (q (q (w 0x48c0338140815b 0x340478331054a 0x19f405180a4815f 0x32052c00b015e) (w 0x19c3d440af91da 0x25400682a50982 0x2c0528671015e 0x340518082812b)) (q (w 0x2c04a80a50ce2 0x25600680b90107 0x34041848d104d 0x29613188c68147) (w 0x29433889cb0a4d 0x25404188e30742 0x42a04ac0a3001a 0x28c04a87db0742))) (q (q (w 0x340bb808311c6 0x25622989ca8107 0x24400688450662 0xcc404780928147) (w 0x2bc04180a30122 0x1e94006408f8016 0x5dc00e89ca8147 0x134330401d801a)) (q (w 0x28c00e817f0806 0x1634047808302ee 0x2aa00ec00b02f2 0x5dc19889cb1402) (w 0x20c00e8091001a 0x12ac38688ac809b 0x13243de873511be 0x272c04a8093098a))))) (q (q (q (q (w 0x244047800d0662 0x2c0268083003a 0x134056800c809b 0x1f7400d8440811f) (w 0x252c45d842112d6 0x2544e584c50dde 0x74048833101ca 0x23c0068083009a)) (q (w 0x3c3c3401b8016 0x3e371809d0f7e 0x3941a8804b0319 0x9f44458289055a) (w 0x9c028800e803b 0x6c333400f8dc6 0x248c46d83588097 0x1b844ca86de809b))) (q (q (w 0x26a425c865080a3 0x2222041c6330c3a 0x11740418647090a 0x16c40e6801c811f) (w 0x13542804091830a 0xf40e38237047e 0x15dc2d8867d003a 0x1a9c17085f1030a)) (q (w 0x7602581f50796 0x19c201ec0910cf9 0x34025803d003a 0x22e47f808a803b) (w 0x13244c4837707f9 0x114c37084c50f7a 0x110c264409381f6 0xaec28083b30796)))) (q (q (q (w 0x25617085f109aa 0x190a04ec9450e09 0x231c11f86a7012a 0x12c4c98795013a) (w 0x3c01e8670812b 0x232a007c0950096 0x1cac01e86710e3e 0x19c204ac01b0cce)) (q (w 0x118c360409d84c2 0x1b840b180e10b52 0x6c333809308a6 0xff42644093801e) (w 0xaec1cd84430f7a 0x190c04580a90f32 0x3c333803d0ce2 0x3404980950036))) (q (q (w 0x2434006400f803a 0x119c128401b801e 0x19c112819101ca 0x231c11f80250bee) (w 0x238c03d80970ce2 0x7602581850b62 0x114c00280cf0d81 0x27c447380510dc2)) (q (w 0x7600e804b0172 0xf641389050a15 0x8fc04880710bed 0x294463810b0ce2) (w 0x12c05c803d0d26 0x6c007800d003a 0x6e04d8670801f 0x19c200ec21f0405)))))) (q (q (q (q (q (w 0x8cc338403d8402 0x14611886708097 0x19c2038c25d0ce1 0x87c302407b845e) (w 0x24636586708117 0x19c2049c89b0ce1 0xb7c33840959142 0x26e3938670812f)) (q (w 0x19c2051c9170ce1 0xa4c33840a5901e 0x2b610f87688153 0x17ea057c8730ce1) (w 0x7c33840b9843e 0x2ee0938670803f 0x19c205ec9030ce1 0x1bac33840c1852e))) (q (q (w 0x33e0e88670818b 0x19c206ac6910ce1 0x87c12340d790be 0x9e013867081b3) (w 0x19c206ec4250ce1 0x87c3da40df929a 0x39e11d867081c3 0x19c202ec05d0ce1)) (q (w 0x16c338405380a6 0x3a6484867080b7 0x13a075c3a50ce1 0x2252027c9e30942) (w 0x4410481fb017e 0x222c13d8251007e 0xd0c0e685f70b8e 0x3c34440118492)))) (q (q (q (w 0x3c0098666807f 0xe601c803e8027 0x48c09e89671025 0x71c14480e50136) (w 0x3c34480850296 0x1dcc13e81850b62 0x48c21f809a817f 0x9c0f984e705ae)) (q (w 0x1a4a013c773017e 0x177c35086a70102 0x14c4040c2e10be2 0x4c33e80270137) (w 0x9e005867d0072 0x18633e803900c2 0x16cc4a982eb0259 0x3c3bc84a7093a))) (q (q (w 0x3c34482e10b7a 0xe4353802700c2 0x42013c00b0cfa 0xb842de86a7056e) (w 0x9c0c285b10b4a 0x3c2a64011807e 0x129a013c2e10b7a 0x45201cc6a70492)) (q (w 0x1b3c19581c7047e 0x6142d8803f09da 0x2c008867d04fa 0xc1c0e6881480c3) (w 0x88448982d6817f 0x2fc256888b01ca 0xadc24e80130a62 0x90c12081850b62))))) (q (q (q (q (w 0x57401f80610656 0x4c01d84268027 0xb842de800f056e 0xfc195823f0022) (w 0x684311400f8016 0x13c32b4011801e 0xadc30a80110bba 0x18400782e10b7a)) (q (w 0x2c013800b007e 0xfec01b83ae801f 0x17d41ac89508023 0x199c20d862c8027) (w 0xde166800e804f 0x140c34a833b0c5d 0x1ec060866707aa 0x235c0918051013a))) (q (q (w 0x22a405d871b0b26 0x3c005830f0d42 0xfe3c787748077 0xec2168919019a) (w 0x18b201dc00f061e 0xd6433683cb01d6 0x13c444682a108e2 0xb842ef87030e2e)) (q (w 0x1194150404f801e 0x6c06283c909e2 0x20ec004852306ce 0x22a416d814f0eea) (w 0x1a82030c00f007a 0x13e03086a7009e 0x1c0c2dd84f10a91 0xc542888497136e)))) (q (q (q (w 0x151a030c00f0286 0x144424b89b70a0e 0x3c0a18315120e 0x14c40278080817f) (w 0x192403080be809f 0x6141f3803b009e 0x1a2415b8032809f 0xec32482e10b7a)) (q (w 0x186007818507ce 0x13e007804f10ba 0x1aa430f8779130d 0x34040c2e10bfa) (w 0x1c92027c04f0183 0x216c174809113f2 0xa0c00740c5801e 0x3be184800e81d7))) (q (q (w 0x3a079c311001d 0x50c00740f5829e 0x3ee0a6800e81ef 0x3a07ec149001d) (w 0x4ec00740ff85ba 0x4260a2800e820b 0x3a085c30d001d 0xb9c007410d85ca)) (q (w 0x456171800e8227 0x3a08cc315001d 0xdc0fd411b85d2 0x486454800e823f) (w 0x3a01ec03d001d 0xc2c0074125861e 0x4a616c800e824f 0x3a095c313001d))))))) (q (q (q (q (q (q (w 0x166c007412d85b6 0x4ce3b1800e8263 0x3a09ac819001d 0x1e14007408b8116) (w 0x336066800e826f 0x3a048c091001d 0x24c007413989d2 0x4ee45b800e8127)) (q (w 0x3a09ec75b001d 0x178c0074097812e 0x50648a800e827f 0x3a051c0a3001d) (w 0xdc18340a5814a 0xce019800e8287 0x3a056c0ad001d 0x1d2c0074145913e))) (q (q (w 0x5264f4800e828f 0x3a0a5c7ed001d 0x32400740b98172 0x2ee05d800e8193) (w 0x3a0a6c4f1001d 0x64c007414f9386 0x55640e800e82a3 0x3a0abc715001d)) (q (w 0x37400741598b26 0x56e42d800e81bb 0x3a0aec6d9001d 0x17400740c38186) (w 0x57e0b7800e80bb 0x3a0b0c713001d 0x14c007416382d6 0x59e3bf800e80a7)))) (q (q (q (w 0x10a007c6dd001d 0x77c0e24037806e 0x1c603880d68087 0x7140a7825f0a79) (w 0x53a06bc05d01e6 0xadc28c834508e2 0x14c06b86890d52 0x454175804f02ba)) (q (w 0x11c42f084bc81af 0x102c1e3846b0796 0x97c067416986ce 0xd7c38b8168819f) (w 0x6c1b1882d071e 0x454175804f01ae 0x97c29e846c81af 0x3cc24981c5072a))) (q (q (w 0x52c02a416b807a 0x45417085bd05d6 0x1a344de837c8297 0xbac0e280ef020e) (w 0x165a0b7c2e10b7a 0x11740478701002e 0xc9c07189f311a2 0x5bc0e0825f00e2)) (q (w 0x102c004816b0296 0x1c9417085df0822 0x17408a86a101ae 0x1d4a038c03d009e) (w 0xadc1ff408f92d2 0x195c3448519090a 0x174067808f0d52 0x71438786a1009e))))) (q (q (q (q (w 0x17400d80cf06c6 0x262443f40cf809e 0x25a439488d10e8a 0x4bc30d40d786ca) (w 0x11fc03a874903ba 0x22fc10680831112 0x21fc151811d07be 0x262400c86930a86)) (q (w 0x16f44688745129e 0xd941b582e10bbe 0x1c3c06b868900c6 0x2409680cf00ba) (w 0x13c07b803d01ea 0x18e11f832a8033 0x1d603381810ccd 0x35c34480630032))) (q (q (w 0x240c283e70e1e 0x48c096803d01ea 0x1d405e4019809e 0x17400c81c50107) (w 0x240c283e7009e 0x66091803d01ea 0x20e0c283e70105 0x23c34480630ea5)) (q (w 0x13c02e80190106 0x48c01e80f50012 0x39a00cc0710d42 0x1e7c22083bf0772) (w 0x4fc09b872511a6 0x57443d80d101d6 0x4a407f803d009e 0x124439e40718032)))) (q (q (q (w 0xd7c205816908d6 0x2a4344882d071e 0xa1409483630e1e 0x3fc038801b000a) (w 0x2ca041c04f0032 0xd6444483cb0112 0x1942388063005e 0x124c3878435087a)) (q (w 0x4a409d80bf107a 0x1c9414282950382 0x177c07f803d000a 0x118434488f505c2) (w 0x1a840418725080a 0x1c400282850152 0x9cc01e804f00ba 0x3a200cc01901fe))) (q (q (w 0x10c23780af0776 0x46c06888d3038a 0x1740aa80c502b6 0x10e0318688805f) (w 0x13c01780a512d2 0x2c200cc00b0032 0x29c02383e1074e 0x164410803101b6)) (q (w 0x9c402f82ad12c2 0x50417586a7038a 0x6142e08091022a 0x3ac41d402f8242) (w 0x48401780318252 0x6141f3803b0d12 0x226406f404782ba 0x2c023404f8036)))))) (q (q (q (q (q (w 0x11e00c8091009e 0x6141f3803b018d 0x30a027c047047e 0x13c3248119094a) (w 0x244023805111d2 0x640c283e70076 0x43408c8060808f 0x304005809b008e)) (q (w 0x1040788000808f 0x19b41a4845f0662 0x25c432780150b92 0x6141f386850cbe) (w 0x5e42ed82e10bbe 0x14c41758119020e 0x25c2000c1850b82 0x4640008333020e))) (q (q (w 0x177c0c285c105d6 0x41c345400185c2 0xbac0c280010b82 0x1dd428b893c8003) (w 0x17f40968121056e 0xec34486a705c2 0x304023818507ce 0x240258898802b)) (q (w 0x4066809301aa 0x64006808101ba 0x26c000c00b002a 0x134015869a802b) (w 0x2c0008019002a 0x113c0a140018d42 0x14ac0338519051e 0x1d4c26981eb03aa)))) (q (q (q (w 0x2bc3a740158e9e 0x1de4016402b80ba 0x52016c00d0d12 0xcac083823f041a) (w 0x6142e0805d056e 0x1a2434d82e10bfa 0xb40008667001a 0x600586a10032)) (q (w 0x560e2812b0145 0x19aa000c15f0001 0x324175837d054a 0xf1c220806701ca) (w 0x11c437c87af06c2 0x59c0a785571392 0x660ae80010822 0x19ac016c9cb0549))) (q (q (w 0xeec238880d132e 0x11ac29f85570c0e 0x19c4fc82e108de 0x51c14c811b05d6) (w 0x66000801902b6 0xf1c0cd86f908d5 0x6c41689c906ce 0x57200cc0010032)) (q (w 0x6404880c50ee2 0x122c0b9846c8077 0x7144ad89f28083 0x9cc26f81a2808f) (w 0x21bc08a86431396 0x12e0bc858d01de 0x11c41580670059 0x199c03f804b038a))))) (q (q (q (q (w 0x48434980810002 0x10d4000840b0082 0x6404881550e4a 0xa2016c03b000a) (w 0xe041c4805100f6 0x23643d787d30fae 0x10d421d802d0f72 0x102c0208121087a)) (q (w 0x140aa80910e4a 0x6600080190076 0x3a2014c23f094d 0x7141f4872903de) (w 0x4940ac80eb0176 0x4a4069402d8242 0x5343d885450862 0x10fc21b893906ba))) (q (q (w 0x23a427386fd0876 0xbc4c0403b807a 0x6040288531022a 0xec033802d0cce) (w 0x6400081790b1a 0x1d42016c1210062 0xfa41088a07096a 0x6c1b384e6805f)) (q (w 0xbc016815d0077 0x9c2016c0010032 0x1a24020c05f00ae 0x16f408a815905d6) (w 0x1a9c018804d85c2 0x25841b487808063 0x136c138835b081a 0xbac0e2868904be)))) (q (q (q (w 0x16f408a814102b2 0x574018821105c2 0x136a027c0010242 0x234c02bc4411202) (w 0x3ac068887b038a 0xc410887a7009e 0xf4090800102ba 0x13602686a68063)) (q (w 0xfe026881b007d 0x4540ac82eb00a9 0x16a026c2e10b7a 0x199c07280230ef2) (w 0x1a241b284130882 0x40c05486fd0932 0x8443d3804d050a 0x6140188005007e))) (q (q (w 0x4840008019005a 0x268c4ed894e8047 0x60c227863e805b 0xb2018c1790b1a) (w 0x268c434803100ce 0x3bc08581c50cae 0x45404086670242 0xd3c457894e805b)) (q (w 0xc4033844e8063 0x447689a30cae 0x3ac09481c50102 0x574333869b005a) (w 0xb600c80230242 0x256c01fc0ef10dd 0x6401d802c809b 0x13dc4ea87e8805b)))))))) (q (q (q (q (q (q (w 0xfa403580510a12 0x4840008019005a 0xcdc32b402d8046 0xc40ab810b0c86) (w 0x1a6c33381790b1a 0x27402540318032 0xb4349803112b6 0x55c4d840318cce)) (q (w 0x1440c1844f0f4a 0x16340188067013e 0x1a6c333802d02f2 0x20400c800102ba) (w 0x7944a740318046 0x27a01dc74f0ea6 0xa4000803b0022 0x4840ae803100a6))) (q (q (w 0xb417085bd0046 0x3bc099834e8023 0xc609080470053 0x27402689cb004d) (w 0x1a4c0bc858d0062 0x55c4e540278cce 0x9c03380510306 0x2040bc858d0cce)) (q (w 0x4541758106804f 0x8fc3a981c1050a 0x9c0298689018e 0xb842de8011000a) (w 0x460908023005a 0x1e2c4d181d30ac9 0x7c04a83548047 0x7c04b8154803f)))) (q (q (q (w 0x140aa401f8046 0x10200fc011003e 0xbac34482e10b7a 0x4008810d0d4e) (w 0x7e00f8081003e 0x8e09c89690055 0x54469802f00ad 0x1e9c00280d10196)) (q (w 0x8440aa815b0236 0x10c01540158002 0x4400f8023002a 0x66c22040118032) (w 0x3944e5845306ce 0x57400d86670662 0x44091800101ea 0x23a421b8068802b))) (q (q (w 0x148c03a803d0e9a 0x48c00087751076 0x1634008812d0242 0x84a00ac01502f2) (w 0xcc44e5808110de 0x54333812d0246 0x6c3aa40158022 0x1442f385d28033)) (q (w 0x275403583610f2e 0x57407a802f1376 0x400a83e90032 0x266431640158022) (w 0x1634198833b1396 0x4349866702f2 0x6600a80110246 0x24ec4fe81530089))))) (q (q (q (q (w 0xcec31684530f4a 0x3940bc858d0d26 0x199c09183311396 0x4400080150032) (w 0x20ac07781c4802b 0x6617581070d12 0x6408381270d11 0x21bc0a3401985d6)) (q (w 0xadc019401b9396 0x114c00c801b0d12 0x48c00083311396 0xb842de80150022) (w 0x60af800b0cce 0xfd2008c2eb0219 0x3c05a81951276 0x149410b801c801f))) (q (q (w 0xa1400381250002 0x18fc125401582b2 0x66406847b0cc6 0x6600c84531055) (w 0x2c1e583eb0025 0x42c05685a7010a 0x4a00dc21305d6 0x2c1e5869f0032)) (q (w 0x195c0e285a7010a 0xbac0858127015a 0x181c0bc858d03e6 0xa1408a801b05c2) (w 0x84a009c0150002 0x4c003801d042a 0x1f42ac40138002 0x7cc00086670d26)))) (q (q (q (w 0x12434d40138026 0xdf42388136802b 0xbac04586a9002a 0x4e40a4814702aa) (w 0x1922009c0010026 0x280431d400f801e 0x193c19c83370d0e 0x3c13a816d0d0a)) (q (w 0x163417581290232 0x168a007c0011306 0x4ac0b6801d010a 0x20ea00ac1f305d6) (w 0x5400cc525042e 0x3c00c40158016 0x3e0098001002a 0x3c00083a30049))) (q (q (w 0x202007c1f30026 0x602007c00f0026 0x5b200ac2a5006e 0x4c00086890022) (w 0x47a007c00b001e 0x1c00e40118b32 0x4e40ac8731050a 0x4e0e68000800f)) (q (w 0x2164367827f128d 0xc8c2e785590b8e 0x6618c8571102a 0x560bc858d0029) (w 0x6400a82230655 0x199c00080130033 0x400780070d12 0x1a4c035800c800f)))))) (q (q (q (q (q (w 0x400a806700fa 0x3c403786888027 0x1de4128801500f2 0x73418c85710d52) (w 0x199c00080130037 0x2c003800f0027 0x3e0088566800f 0x462e3823f0f65)) (q (w 0x440f982910225 0x4607783230b9e 0x541048073001d 0x176436182b3044e) (w 0x173c17085bd0d12 0xa1c35381cd0646 0x1c00086670022 0xc8c2e78228801f))) (q (q (w 0x3e009800e8023 0x1df4009c0190d11 0x4e4089827304f6 0xc642b8802503e6) (w 0x199a00ac0f3039a 0x8fc01486890032 0x1c0e6800f002a 0x2aa003c00b0002)) (q (w 0x18b4321800d11da 0x163419880ed00da 0x4003812302f2 0x1c09184dd0d26) (w 0x199c000801b0002 0x18b43788642801f 0x734009401581da 0x48c198806d002a)))) (q (q (q (w 0x199c000818507ce 0x1e0058007001e 0x1a0c34389710665 0x7cc0338010801f) (w 0x1a2a008c10d02a2 0x70c00e400f801e 0x4e0568155050a 0x5600080770d11)) (q (w 0x2435382490021 0x1a240b682eb02c2 0x43c00a80070002 0x3a008c007002a) (w 0x3e0bc86ed00ee 0x364154808d0d61 0x14e435187390d8a 0x3ec082800f0d12))) (q (q (w 0x2c00380010022 0x14ec27080b6801f 0xf2c47b8303054e 0xb8430385f506b2) (w 0xaac088863a8023 0x17d415487111352 0x1bb44b084770da6 0x560c285c102f2)) (q (w 0x1c0aa87590011 0x2004c007027a 0x2400280030026 0x127417584ea8007) (w 0xde2002c9610c86 0x51448581c1052a 0xbac22180b9028e 0x14419832d091e))))) (q (q (q (q (w 0x3ec0c285c1020a 0x1a8407e801d0202 0x16344813109da 0x1a8400888330029) (w 0x1a2409880050d52 0x3c00080fb020a 0x1272002c0070006 0x4c400140098e7a)) (q (w 0x264449400f800e 0x3ec007c0fd001e 0x2c00280070006 0x1e4c3184005801a) (w 0x12006c615093a 0x2c00440118342 0x4408289610d12 0x18b2004c0070006))) (q (q (w 0x44b086890c2a 0xc0828009105e 0x170401c4009800e 0xfbc0024011830a) (w 0x10a41d580868027 0x4401a84c5098e 0x1c00181050d12 0x4c0028a010002)) (q (w 0xadc00640118012 0x1a2409888330016 0x40048011020a 0x382004c0070006) (w 0x409281a1121a 0xdf2005c0050012 0xbac05086a908f6 0x6142d280e10cae)))) (q (q (w 0x26242cf87a2801b 0x3409a88270fa6 0x16a408081910042 0x400587990262) (w 0x2400280fb020a 0x58a000c0070006 0x45c38081270426 0x5c0b2845701c6)) (q (w 0xfc09880f90322 0x41400280090002 0x3c00380030212 0x3800301f6) (w 0x0 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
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
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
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
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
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
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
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
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  intro h53 h55 h59 h61 h80 h95 h107 h117 h123 h128
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z4007 u53 53) u117 117)
  have u81 := (R (R Z4008 u53 53) u117 117)
  have u33 := (R (R Z4093 u53 53) u117 117)
  have u97 := (R (R Z4094 u53 53) u117 117)
  have u50 := (R (R Z4143 u53 53) u117 117)
  have u114 := (R (R Z4144 u53 53) u117 117)
  have u124 := (R u127 (R u123 (R u107 Z3050 107) 123) 127)
  have u121 := (R u127 (R u123 (R u107 Z3056 107) 123) 127)
  have u115 := (R u127 (R u123 (R u107 Z3061 107) 123) 127)
  have u91 := (R u127 (R u123 (R u107 Z3063 107) 123) 127)
  have u27 := (R (R (R Z4045 u53 53) u91 91) u117 117)
  have u51 := (R (R (R Z4153 u53 53) u115 115) u117 117)
  have u57 := (R (R (R Z4159 u53 53) u117 117) u121 121)
  have u60 := (R (R (R Z4160 u53 53) u117 117) u124 124)
  have good : Claims4 f s2521348 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1063,Z2062,Z3861⟩,⟨Z328,(R u57 Z1254 57),Z2343,Z4064⟩,⟨(R u107 Z556 107),Z1515,(R Z2884 u55 55),(R u107 Z556 107)⟩,⟨Z748,(R u98 Z1837 98),Z3432,Z748⟩⟩,⟨⟨(R u65 Z127 65),Z1130,(R u98 Z2148 98),Z3900⟩,⟨Z349,(R u82 Z1332 82),Z2371,(R (R Z4136 u53 53) u117 117)⟩,⟨(R Z617 u80 80),Z1545,(R u60 Z2978 60),(R Z617 u80 80)⟩,⟨Z784,(R u98 Z1932 98),Z3524,Z784⟩⟩,⟨⟨(R u1 Z207 1),Z1184,(R (R u107 Z2218 107) u111 111),Z3931⟩,⟨(R u1 Z426 1),(R u60 Z1412 60),Z2472,(R u1 Z426 1)⟩,⟨Z653,Z1623,(R (R Z3225 u125 125) u128 128),Z653⟩,⟨(R u82 Z907 82),(R (R Z2005 u111 111) u119 119),Z3619,(R u82 Z907 82)⟩⟩,⟨⟨Z288,Z1216,Z2307,Z3969⟩,⟨(R Z509 u66 66),(R (R Z1495 u95 95) u125 125),Z2753,(R Z509 u66 66)⟩,⟨Z690,(R u107 Z1777 107),Z3317,Z690⟩,⟨(R u82 Z998 82),Z2041,Z3759,(R u82 Z998 82)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u18 Z1081 18),(R (R Z2086 u33 33) u43 43),Z3874⟩,⟨Z332,(R u18 Z1293 18),Z2357,(R (R Z4074 u53 53) u117 117)⟩,⟨Z588,Z1527,(R (R Z2909 u119 119) u128 128),Z588⟩,⟨(R (R Z771 u80 80) u95 95),(R u98 Z1841 98),Z3463,(R (R Z771 u80 80) u95 95)⟩⟩,⟨⟨Z139,(R Z1153 u55 55),(R u98 Z2157 98),Z3908⟩,⟨Z386,(R (R u27 Z1366 27) u59 59),Z2377,(R (R Z4161 u53 53) u117 117)⟩,⟨Z626,(R u63 Z1557 63),(R u60 Z3085 60),Z626⟩,⟨Z788,(R u98 Z1942 98),Z3572,Z788⟩⟩,⟨⟨(R u65 Z226 65),Z1191,(R u60 Z2242 60),Z3940⟩,⟨(R u65 Z443 65),(R (R Z1442 u91 91) u124 124),(R (R (R Z2486 u80 80) u111 111) u128 128),(R u65 Z443 65)⟩,⟨Z658,Z1631,(R Z3229 u128 128),Z658⟩,⟨(R u27 Z922 27),(R (R Z2010 u111 111) u119 119),Z3637,(R u27 Z922 27)⟩⟩,⟨⟨Z302,Z1223,(R Z2324 u111 111),Z3977⟩,⟨(R u27 Z515 27),(R (R Z1499 u95 95) u125 125),(R (R Z2778 u50 50) u53 53),(R u27 Z515 27)⟩,⟨Z715,(R (R Z1795 u97 97) u115 115),Z3324,Z715⟩,⟨(R u82 Z1008 82),Z2045,Z3764,(R u82 Z1008 82)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u18 Z1094 18),(R u107 Z2103 107),Z3882⟩,⟨Z340,(R u82 Z1316 82),Z2362,Z4105⟩,⟨Z599,Z1533,(R (R (R u57 Z2933 57) u59 59) u61 61),Z599⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),Z1887,Z3488,(R (R (R Z775 u80 80) u95 95) u111 111)⟩⟩,⟨⟨Z184,Z1158,(R u98 Z2163 98),Z3917⟩,⟨Z402,(R u60 (R u27 Z1398 27) 60),(R u63 Z2392 63),Z402⟩,⟨Z632,(R u63 (R u27 Z1566 27) 63),Z3177,Z632⟩,⟨Z792,(R u98 Z1950 98),Z3579,Z792⟩⟩,⟨⟨(R u65 Z237 65),Z1200,(R u107 Z2254 107),Z3949⟩,⟨(R u65 Z452 65),(R Z1469 u61 61),(R (R (R u51 Z2619 51) u55 55) u59 59),(R u65 Z452 65)⟩,⟨Z664,(R (R (R Z1655 u80 80) u95 95) u128 128),(R u63 Z3267 63),Z664⟩,⟨Z949,Z2019,Z3686,Z949⟩⟩,⟨⟨Z310,Z1231,Z2329,(R (R Z4029 u53 53) u117 117)⟩,⟨(R u27 Z524 27),Z1503,(R (R Z2800 u114 114) u117 117),(R u27 Z524 27)⟩,⟨(R Z720 u80 80),(R u34 Z1811 34),Z3333,(R Z720 u80 80)⟩,⟨(R u82 Z1012 82),Z2052,Z3826,(R u82 Z1012 82)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u82 Z1113 82),(R u34 Z2128 34),Z3886⟩,⟨Z344,(R u82 Z1325 82),Z2367,Z4124⟩,⟨(R Z613 u80 80),Z1539,(R u60 (R u57 Z2966 57) 60),(R Z613 u80 80)⟩,⟨Z780,(R u34 Z1906 34),Z3495,Z780⟩⟩,⟨⟨(R Z191 u66 66),(R (R Z1179 u95 95) u119 119),(R u107 Z2205 107),Z3924⟩,⟨Z406,(R u60 (R u27 Z1403 27) 60),Z2456,Z406⟩,⟨Z646,(R u63 Z1573 63),(R Z3200 u61 61),Z646⟩,⟨Z796,Z1985,Z3602,Z796⟩⟩,⟨⟨Z277,Z1212,Z2267,Z3957⟩,⟨Z488,Z1478,(R u60 Z2665 60),Z488⟩,⟨Z669,(R u98 Z1735 98),(R u63 (R u60 Z3271 60) 63),Z669⟩,⟨(R u18 Z974 18),Z2026,Z3735,(R u18 Z974 18)⟩⟩,⟨⟨Z317,(R u57 Z1242 57),Z2333,Z4055⟩,⟨Z543,Z1509,Z2859,Z543⟩,⟨Z725,(R u98 Z1827 98),Z3341,Z725⟩,⟨(R (R Z1046 u17 17) u53 53),Z2056,Z3835,(R (R Z1046 u17 17) u53 53)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z1072 u81 81) u117 117),Z2063,Z3863⟩,⟨Z329,Z1267,Z2344,Z4067⟩,⟨(R Z559 u91 91),Z1516,Z2901,(R Z559 u91 91)⟩,⟨Z749,(R u98 Z1838 98),Z3437,Z749⟩⟩,⟨⟨(R u65 Z128 65),Z1132,(R u98 Z2151 98),Z3902⟩,⟨Z350,(R u82 Z1334 82),Z2374,Z4137⟩,⟨Z618,Z1547,Z3010,Z618⟩,⟨Z785,(R u98 Z1936 98),Z3540,Z785⟩⟩,⟨⟨(R u1 Z211 1),Z1187,Z2223,(R (R Z3935 u53 53) u117 117)⟩,⟨(R u65 Z434 65),(R u60 Z1413 60),(R (R Z2482 u111 111) u128 128),(R u65 Z434 65)⟩,⟨Z654,Z1628,(R (R Z3226 u125 125) u128 128),Z654⟩,⟨(R u82 Z910 82),(R Z2006 u111 111),Z3620,(R u82 Z910 82)⟩⟩,⟨⟨(R Z296 u66 66),Z1217,Z2309,Z3971⟩,⟨(R Z510 u66 66),(R (R Z1496 u95 95) u125 125),Z2767,(R Z510 u66 66)⟩,⟨Z703,Z1779,Z3318,Z703⟩,⟨(R u82 Z999 82),Z2042,Z3760,(R u82 Z999 82)⟩⟩⟩,⟨⟨⟨Z88,(R u18 Z1083 18),(R u107 Z2091 107),Z3875⟩,⟨Z334,(R u18 Z1297 18),Z2358,Z4075⟩,⟨Z590,Z1528,(R (R Z2910 u119 119) u128 128),Z590⟩,⟨(R (R Z772 u80 80) u111 111),Z1850,Z3464,(R (R Z772 u80 80) u111 111)⟩⟩,⟨⟨Z172,(R Z1154 u55 55),(R u98 Z2158 98),Z3909⟩,⟨Z389,(R (R u27 Z1367 27) u59 59),Z2380,Z4164⟩,⟨Z628,(R u63 (R u27 Z1560 27) 63),(R u60 (R Z3093 u59 59) 60),Z628⟩,⟨Z789,(R u98 Z1943 98),Z3574,Z789⟩⟩,⟨⟨(R u65 Z231 65),Z1192,(R Z2245 u43 43),Z3943⟩,⟨(R u65 Z446 65),(R (R Z1444 u91 91) u124 124),(R (R Z2487 u80 80) u128 128),(R u65 Z446 65)⟩,⟨Z659,Z1643,(R u63 Z3235 63),Z659⟩,⟨(R u27 Z934 27),Z2011,Z3639,(R u27 Z934 27)⟩⟩,⟨⟨Z305,Z1225,(R (R Z2325 u111 111) u125 125),Z3980⟩,⟨Z517,Z1500,Z2793,Z517⟩,⟨Z716,Z1799,Z3325,Z716⟩,⟨(R u82 Z1009 82),Z2046,Z3787,(R u82 Z1009 82)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u82 Z1103 82),(R (R Z2115 u97 97) u121 121),Z3883⟩,⟨Z341,(R u82 Z1319 82),Z2363,(R (R Z4109 u53 53) u117 117)⟩,⟨Z600,Z1535,(R (R (R u57 Z2934 57) u59 59) u61 61),Z600⟩,⟨(R (R Z776 u95 95) u111 111),Z1893,Z3489,(R (R Z776 u95 95) u111 111)⟩⟩,⟨⟨Z185,Z1161,(R u107 Z2198 107),Z3918⟩,⟨(R Z403 u80 80),(R u27 Z1399 27),(R u63 Z2396 63),(R Z403 u80 80)⟩,⟨Z633,(R u63 Z1569 63),Z3194,Z633⟩,⟨Z793,Z1955,Z3589,Z793⟩⟩,⟨⟨(R u65 Z238 65),Z1202,(R u107 Z2256 107),Z3951⟩,⟨Z455,(R Z1470 u61 61),Z2647,Z455⟩,⟨Z666,(R (R (R Z1656 u80 80) u95 95) u128 128),(R u63 Z3268 63),Z666⟩,⟨(R (R (R Z967 u81 81) u91 91) u115 115),Z2020,Z3704,(R (R (R Z967 u81 81) u91 91) u115 115)⟩⟩,⟨⟨Z314,Z1235,Z2330,Z4030⟩,⟨(R u27 Z529 27),Z1504,(R (R Z2801 u114 114) u117 117),(R u27 Z529 27)⟩,⟨(R Z721 u80 80),(R u34 Z1812 34),Z3335,(R Z721 u80 80)⟩,⟨Z1023,Z2053,Z3828,Z1023⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u82 Z1115 82),(R u34 Z2135 34),Z3895⟩,⟨Z345,(R u82 Z1328 82),Z2368,(R (R Z4128 u53 53) u117 117)⟩,⟨(R Z614 u80 80),Z1540,(R u60 (R u57 Z2968 57) 60),(R Z614 u80 80)⟩,⟨Z781,(R u34 Z1916 34),Z3496,Z781⟩⟩,⟨⟨Z194,(R (R Z1180 u95 95) u119 119),(R u123 (R u107 Z2210 107) 123),Z3925⟩,⟨(R u1 Z411 1),(R u60 (R u27 Z1404 27) 60),Z2458,(R u1 Z411 1)⟩,⟨Z647,Z1606,(R Z3201 u61 61),Z647⟩,⟨Z797,Z1988,Z3613,Z797⟩⟩,⟨⟨Z281,Z1213,Z2285,Z3960⟩,⟨Z489,Z1481,Z2692,Z489⟩,⟨Z670,(R u98 Z1736 98),(R u63 Z3272 63),Z670⟩,⟨(R u18 Z981 18),Z2028,Z3739,(R u18 Z981 18)⟩⟩,⟨⟨Z319,(R u27 Z1247 27),Z2339,Z4056⟩,⟨(R u107 Z545 107),Z1510,Z2878,(R u107 Z545 107)⟩,⟨Z729,(R u98 Z1828 98),Z3385,Z729⟩,⟨(R (R Z1048 u17 17) u53 53),Z2057,Z3854,(R (R Z1048 u17 17) u53 53)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z1074 u81 81) u117 117),Z2064,Z3866⟩,⟨Z330,(R (R (R Z1285 u81 81) u91 91) u121 121),Z2345,Z4069⟩,⟨Z565,Z1519,(R (R Z2906 u119 119) u128 128),Z565⟩,⟨Z750,(R u98 Z1839 98),Z3439,Z750⟩⟩,⟨⟨(R u65 Z129 65),Z1141,(R u98 Z2152 98),Z3903⟩,⟨Z351,(R (R u27 Z1363 27) u59 59),Z2375,Z4140⟩,⟨Z621,Z1551,(R (R (R Z3013 u114 114) u121 121) u124 124),Z621⟩,⟨Z786,(R u98 Z1937 98),Z3543,Z786⟩⟩,⟨⟨(R u65 Z221 65),Z1189,(R u60 Z2235 60),Z3936⟩,⟨(R u65 Z437 65),Z1432,(R (R (R Z2484 u80 80) u111 111) u128 128),(R u65 Z437 65)⟩,⟨Z656,Z1629,(R (R Z3227 u125 125) u128 128),Z656⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R Z2008 u111 111) u119 119),Z3632,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩⟩,⟨⟨(R Z298 u66 66),Z1218,Z2311,Z3972⟩,⟨Z512,(R (R Z1497 u95 95) u125 125),Z2768,Z512⟩,⟨Z704,(R u107 Z1781 107),Z3320,Z704⟩,⟨(R u82 Z1000 82),Z2043,Z3762,(R u82 Z1000 82)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u18 Z1087 18),(R u107 Z2094 107),Z3880⟩,⟨Z335,(R u18 Z1299 18),Z2359,Z4078⟩,⟨Z594,Z1529,(R u57 Z2921 57),Z594⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),(R (R Z1875 u33 33) u53 53),Z3465,(R (R (R Z773 u80 80) u95 95) u111 111)⟩⟩,⟨⟨Z175,(R Z1155 u55 55),(R u98 Z2160 98),(R (R Z3913 u53 53) u117 117)⟩,⟨(R Z400 u80 80),Z1394,(R u63 Z2385 63),(R Z400 u80 80)⟩,⟨Z630,(R u63 Z1562 63),(R u60 (R Z3094 u59 59) 60),Z630⟩,⟨Z790,(R u98 Z1944 98),Z3575,Z790⟩⟩,⟨⟨(R u65 Z232 65),Z1197,(R u107 Z2250 107),Z3945⟩,⟨(R u65 Z449 65),Z1447,(R u51 Z2598 51),(R u65 Z449 65)⟩,⟨Z660,(R (R Z1653 u80 80) u95 95),(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),Z660⟩,⟨(R u51 (R u27 Z935 27) 51),Z2013,Z3641,(R u51 (R u27 Z935 27) 51)⟩⟩,⟨⟨Z308,Z1226,(R (R Z2326 u111 111) u125 125),Z4019⟩,⟨(R u27 Z518 27),Z1501,Z2794,(R u27 Z518 27)⟩,⟨(R Z718 u80 80),(R u34 Z1801 34),Z3327,(R Z718 u80 80)⟩,⟨(R u82 Z1010 82),Z2047,Z3813,(R u82 Z1010 82)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u82 Z1107 82),Z2117,Z3884⟩,⟨Z342,(R u82 Z1322 82),Z2364,Z4110⟩,⟨Z601,Z1536,(R (R (R u57 Z2935 57) u59 59) u61 61),Z601⟩,⟨Z778,(R (R Z1901 u97 97) u117 117),Z3491,Z778⟩⟩,⟨⟨Z187,(R Z1176 u95 95),(R u123 (R u107 Z2199 107) 123),Z3919⟩,⟨(R Z404 u80 80),(R u27 Z1400 27),(R u63 Z2398 63),(R Z404 u80 80)⟩,⟨Z634,(R u63 (R u27 Z1571 27) 63),(R Z3198 u61 61),Z634⟩,⟨Z794,(R Z1979 u55 55),Z3591,Z794⟩⟩,⟨⟨(R u65 Z239 65),Z1205,(R u107 Z2258 107),Z3952⟩,⟨(R Z484 u2 2),(R Z1471 u61 61),(R u60 (R u51 Z2652 51) 60),(R Z484 u2 2)⟩,⟨Z667,(R (R (R Z1657 u80 80) u95 95) u128 128),(R u63 (R u60 Z3269 60) 63),Z667⟩,⟨Z970,Z2021,Z3732,Z970⟩⟩,⟨⟨Z315,(R u27 Z1236 27),Z2331,Z4050⟩,⟨Z539,Z1506,(R (R Z2802 u114 114) u117 117),Z539⟩,⟨(R Z723 u80 80),(R u34 Z1815 34),Z3337,(R Z723 u80 80)⟩,⟨Z1025,Z2054,Z3829,Z1025⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u82 Z1120 82),(R u34 Z2137 34),Z3896⟩,⟨Z346,(R u82 Z1329 82),Z2369,Z4129⟩,⟨Z615,Z1541,(R u60 (R u57 Z2969 57) 60),Z615⟩,⟨Z782,(R u34 Z1917 34),Z3517,Z782⟩⟩,⟨⟨(R u1 Z205 1),(R (R Z1181 u95 95) u119 119),(R u123 (R u107 Z2212 107) 123),Z3928⟩,⟨(R u1 Z414 1),Z1406,Z2459,(R u1 Z414 1)⟩,⟨Z648,Z1617,Z3223,Z648⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1991,Z3614,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩⟩,⟨⟨Z282,Z1214,(R Z2299 u61 61),Z3965⟩,⟨Z497,Z1490,(R (R (R Z2695 u114 114) u115 115) u124 124),Z497⟩,⟨Z671,(R u98 Z1739 98),(R u63 Z3273 63),Z671⟩,⟨(R u18 Z983 18),Z2031,Z3756,(R u18 Z983 18)⟩⟩,⟨⟨Z320,(R u57 (R u27 Z1248 27) 57),Z2341,(R (R Z4060 u53 53) u117 117)⟩,⟨(R u107 Z547 107),Z1512,(R Z2880 u55 55),(R u107 Z547 107)⟩,⟨Z735,(R u98 Z1829 98),Z3412,Z735⟩,⟨Z1051,Z2060,Z3858,Z1051⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u18 Z1077 18),(R u57 Z2083 57),Z3873⟩,⟨Z331,Z1288,Z2356,Z4070⟩,⟨Z572,Z1525,(R (R Z2907 u119 119) u128 128),Z572⟩,⟨Z761,(R u98 Z1840 98),Z3460,Z761⟩⟩,⟨⟨(R u65 Z130 65),(R Z1151 u55 55),(R u98 Z2154 98),Z3906⟩,⟨Z385,(R (R u27 Z1364 27) u59 59),Z2376,(R (R Z4158 u53 53) u117 117)⟩,⟨Z622,Z1552,(R (R (R Z3015 u114 114) u121 121) u124 124),Z622⟩,⟨Z787,(R u98 Z1938 98),Z3546,Z787⟩⟩,⟨⟨(R u65 Z225 65),Z1190,(R u60 Z2240 60),Z3939⟩,⟨(R u65 Z440 65),Z1437,(R (R (R Z2485 u80 80) u111 111) u128 128),(R u65 Z440 65)⟩,⟨Z657,Z1630,(R Z3228 u125 125),Z657⟩,⟨Z917,(R (R Z2009 u111 111) u119 119),Z3635,Z917⟩⟩,⟨⟨Z300,Z1222,(R (R Z2323 u111 111) u125 125),(R (R Z3976 u53 53) u117 117)⟩,⟨Z513,(R Z1498 u125 125),(R (R Z2776 u50 50) u53 53),Z513⟩,⟨Z707,(R u107 Z1790 107),Z3321,Z707⟩,⟨(R u82 Z1007 82),Z2044,Z3763,(R u82 Z1007 82)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u18 Z1089 18),Z2097,Z3881⟩,⟨Z336,(R u18 Z1306 18),Z2361,Z4104⟩,⟨Z595,Z1530,(R u57 Z2922 57),Z595⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),Z1880,Z3467,(R (R (R Z774 u80 80) u95 95) u111 111)⟩⟩,⟨⟨Z176,Z1156,(R u98 Z2161 98),Z3914⟩,⟨(R Z401 u80 80),(R u27 Z1395 27),(R u63 Z2390 63),(R Z401 u80 80)⟩,⟨Z631,(R u63 Z1563 63),(R u60 (R Z3096 u59 59) 60),Z631⟩,⟨Z791,(R u98 Z1948 98),Z3578,Z791⟩⟩,⟨⟨(R u65 Z233 65),Z1199,(R u107 Z2253 107),Z3946⟩,⟨(R u65 Z450 65),Z1452,(R (R (R u51 Z2616 51) u55 55) u59 59),(R u65 Z450 65)⟩,⟨Z663,(R (R Z1654 u95 95) u128 128),(R u63 (R u60 Z3265 60) 63),Z663⟩,⟨(R u51 (R u27 Z937 27) 51),Z2016,Z3661,(R u51 (R u27 Z937 27) 51)⟩⟩,⟨⟨Z309,Z1228,(R (R Z2328 u111 111) u125 125),Z4025⟩,⟨(R u27 Z520 27),Z1502,Z2799,(R u27 Z520 27)⟩,⟨(R Z719 u80 80),(R u34 Z1810 34),Z3328,(R Z719 u80 80)⟩,⟨(R u82 Z1011 82),Z2051,Z3816,(R u82 Z1011 82)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u82 Z1109 82),(R u34 Z2119 34),Z3885⟩,⟨Z343,(R u82 Z1323 82),Z2365,Z4113⟩,⟨(R Z612 u80 80),Z1538,Z2965,(R Z612 u80 80)⟩,⟨Z779,(R (R Z1903 u97 97) u117 117),Z3493,Z779⟩⟩,⟨⟨(R Z190 u66 66),(R (R Z1177 u95 95) u119 119),(R u123 (R u107 Z2204 107) 123),Z3922⟩,⟨(R Z405 u80 80),(R u60 (R u27 Z1401 27) 60),(R u63 Z2402 63),(R Z405 u80 80)⟩,⟨Z645,(R u63 (R u27 Z1572 27) 63),(R Z3199 u61 61),Z645⟩,⟨Z795,(R Z1982 u55 55),Z3596,Z795⟩⟩,⟨⟨Z244,Z1210,Z2262,(R (R Z3956 u53 53) u117 117)⟩,⟨Z486,(R Z1473 u61 61),(R u60 Z2664 60),Z486⟩,⟨Z668,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u63 (R u60 Z3270 60) 63),Z668⟩,⟨(R u18 Z971 18),Z2025,Z3733,(R u18 Z971 18)⟩⟩,⟨⟨Z316,(R u57 (R u27 Z1239 27) 57),Z2332,Z4053⟩,⟨(R u107 Z542 107),Z1508,(R (R Z2804 u114 114) u117 117),(R u107 Z542 107)⟩,⟨Z724,(R u98 Z1826 98),Z3339,Z724⟩,⟨Z1037,Z2055,Z3830,Z1037⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1129,(R u98 Z2145 98),Z3897⟩,⟨Z348,(R u82 Z1331 82),Z2370,Z4132⟩,⟨(R Z616 u80 80),Z1542,(R u60 Z2977 60),(R Z616 u80 80)⟩,⟨Z783,(R u34 Z1922 34),Z3521,Z783⟩⟩,⟨⟨(R u1 Z206 1),Z1182,(R u123 (R u107 Z2216 107) 123),Z3930⟩,⟨(R u1 Z420 1),(R u60 Z1407 60),Z2460,(R u1 Z420 1)⟩,⟨Z652,Z1620,(R (R Z3224 u125 125) u128 128),Z652⟩,⟨(R u82 Z906 82),Z1997,Z3615,(R u82 Z906 82)⟩⟩,⟨⟨Z287,Z1215,(R Z2300 u61 61),Z3966⟩,⟨Z498,(R Z1494 u95 95),(R (R (R Z2697 u114 114) u115 115) u124 124),Z498⟩,⟨Z678,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u63 Z3274 63),Z678⟩,⟨(R u82 Z997 82),Z2039,Z3758,(R u82 Z997 82)⟩⟩,⟨⟨Z323,(R u57 (R u27 Z1251 27) 57),Z2342,Z4061⟩,⟨(R u107 Z551 107),Z1513,(R Z2883 u55 55),(R u107 Z551 107)⟩,⟨Z747,(R u98 Z1836 98),Z3417,Z747⟩,⟨Z1052,Z2061,Z3860,Z1052⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
