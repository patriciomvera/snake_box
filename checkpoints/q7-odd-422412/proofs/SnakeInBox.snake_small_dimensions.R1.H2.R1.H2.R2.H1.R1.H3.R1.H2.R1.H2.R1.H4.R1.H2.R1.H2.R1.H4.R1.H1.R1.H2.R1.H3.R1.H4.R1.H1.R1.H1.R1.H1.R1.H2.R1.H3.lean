import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s1238465 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 15906513101) (lf 11677491246) (lf 9518817198302440800262)) (node (lf 12953329821) (lf 132506789404841) (lf 14630559834) (lf 12953329821)) (node (lf 96218677297294) (lf 3211569) (lf 96218677297294) (lf 96218677297294)) (node (lf 1531963) (lf 102264782405656) (lf 1531963) (lf 1531963))) (node (node (lf 11476787339) (lf 1540279456911474758) (lf 117659958689846) (lf 11476787339)) (node (lf 1026919682631073954) (lf 68727060930637) (lf 16242221170) (lf 1026919682631073954)) (node (lf 132504104607913) (lf 3359067) (lf 132504104607913) (lf 132504104607913)) (node (lf 106115557187757) (lf 119857237147676) (lf 106115557187757) (lf 106115557187757))) (node (node (lf 14161207443) (lf 1810525) (lf 15369453626) (lf 14161207443)) (node (lf 15637749927) (lf 1666395641519816754) (lf 15637749927) (lf 15637749927)) (node (lf 16443187381) (lf 3359083) (lf 16443187381) (lf 16443187381)) (node (lf 450591) (lf 639006) (lf 450591) (lf 450591))) (node (node (lf 50029859676187) (lf 860261) (lf 12885917760) (lf 50029859676187)) (node (lf 11879686315) (lf 1693419988130267224) (lf 11879686315) (lf 11879686315)) (node (lf 66524816023593) (lf 3424633) (lf 66524816023593) (lf 66524816023593)) (node (lf 1679561) (lf 12482723875) (lf 1679561) (lf 1679561)))) (node (node (node (lf 1204363) (lf 1712209) (lf 11677769774) (lf 1204363)) (node (lf 811043) (lf 9150634525732254580904) (lf 136354072559706) (lf 811043)) (node (lf 11879702701) (lf 3178821) (lf 11879702701) (lf 11879702701)) (node (lf 102816351084699) (lf 10201333784) (lf 102816351084699) (lf 102816351084699))) (node (node (lf 11611119757) (lf 66526963769431) (lf 15369420854) (lf 11611119757)) (node (lf 96218610196615) (lf 1080994217999302828) (lf 133056342933606) (lf 96218610196615)) (node (lf 92484965266054652776169490) (lf 3375457) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 106115557138589) (lf 128653330300956) (lf 106115557138589) (lf 106115557138589))) (node (node (lf 47830836387863) (lf 68725987057693) (lf 133053390143546) (lf 47830836387863)) (node (lf 8560118009301034123400) (lf 2007157) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 31339772796951) (lf 3285391) (lf 31339772796951) (lf 31339772796951)) (node (lf 106115557171361) (lf 827422) (lf 106115557171361) (lf 106115557171361))) (node (node (lf 120409073868947) (lf 1941733) (lf 786510) (lf 120409073868947)) (node (lf 15906250925) (lf 1711436585663037532) (lf 15906250925) (lf 15906250925)) (node (lf 136901614297269) (lf 3187075) (lf 136901614297269) (lf 136901614297269)) (node (lf 56630687948871) (lf 14362632278) (lf 56630687948871) (lf 56630687948871)))) (node (node (node (lf 4765048839) (lf 1728595) (lf 131953073193006) (lf 4765048839)) (node (lf 1859747) (lf 1630361895557480490) (lf 15704342624) (lf 1859747)) (node (lf 132503030849705) (lf 3408207) (lf 132503030849705) (lf 132503030849705)) (node (lf 103366643761306) (lf 10469228572) (lf 103366643761306) (lf 103366643761306))) (node (node (lf 11745222791) (lf 1794139) (lf 136351656640566) (lf 11745222791)) (node (lf 100617059360903) (lf 1657386792527724592) (lf 133057014022256) (lf 100617059360903)) (node (lf 133603213598867) (lf 3490145) (lf 133603213598867) (lf 133603213598867)) (node (lf 532539) (lf 10469998620) (lf 532539) (lf 532539))) (node (node (lf 118207768879251) (lf 1585320401054597152) (lf 117660629778496) (lf 118207768879251)) (node (lf 129205167038635) (lf 2039991) (lf 129205167038635) (lf 129205167038635)) (node (lf 12416639143) (lf 3482023) (lf 12416639143) (lf 12416639143)) (node (lf 106115490054320) (lf 16107044894) (lf 106115490054320) (lf 106115490054320))) (node (node (lf 2080595983) (lf 1612345848116068390) (lf 1015886) (lf 2080595983)) (node (lf 3154468903) (lf 3293443) (lf 3154468903) (lf 3154468903)) (node (lf 101717107875993) (lf 3416479) (lf 101717107875993) (lf 101717107875993)) (node (lf 1663051) (lf 15704809578) (lf 1663051) (lf 1663051)))) (node (node (node (lf 11208351879) (lf 133605361344659) (lf 102266795671606) (lf 11208351879)) (node (lf 1417385) (lf 1941613) (lf 1015904) (lf 1417385)) (node (lf 12953460909) (lf 3359063) (lf 12953460909) (lf 12953460909)) (node (lf 68723839311901) (lf 102265050841116) (lf 68723839311901) (lf 68723839311901))) (node (node (lf 5570453523) (lf 1558295504352788506) (lf 12482887738) (lf 5570453523)) (node (lf 1384489) (lf 132506990739632) (lf 16644014200) (lf 1384489)) (node (lf 7852204085) (lf 3359079) (lf 7852204085) (lf 7852204085)) (node (lf 483383) (lf 12214255646) (lf 483383) (lf 483383))) (node (node (lf 963853893275631750) (lf 106994141370980030466244642) (lf 128655746220096) (lf 963853893275631750)) (node (lf 129205167022219) (lf 1892567) (lf 129205167022219) (lf 129205167022219)) (node (lf 1515577) (lf 3424627) (lf 1515577) (lf 1515577)) (node (lf 581699) (lf 11677319203) (lf 581699) (lf 581699))) (node (node (lf 53328528793625) (lf 66527500754985) (lf 133055269191766) (lf 53328528793625)) (node (lf 792729753094504590) (lf 3178789) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 106115288604825) (lf 10200793112) (lf 106115288604825) (lf 106115288604825)) (node (lf 7315497035) (lf 1335420) (lf 7315497035) (lf 7315497035))))) (node (node (node (node (lf 1138823) (lf 1504246261309063182) (lf 11677581358) (lf 1138823)) (node (lf 12953329817) (lf 136905372803241) (lf 126458467762266) (lf 12953329817)) (node (lf 1450033) (lf 3162419) (lf 1450033) (lf 1450033)) (node (lf 103916399648939) (lf 105563317338136) (lf 103916399648939) (lf 103916399648939))) (node (node (lf 13624270987) (lf 1540279456911474710) (lf 119858981978166) (lf 13624270987)) (node (lf 1368103) (lf 68727060930605) (lf 16644874360) (lf 1368103)) (node (lf 16174686377) (lf 3391835) (lf 16174686377) (lf 16174686377)) (node (lf 106115557187741) (lf 10469769244) (lf 106115557187741) (lf 106115557187741))) (node (node (lf 12013756563) (lf 68725987057755) (lf 126456320278586) (lf 12013756563)) (node (lf 12416589993) (lf 1666395641519685682) (lf 12416589993) (lf 12416589993)) (node (lf 9002857885867424759956) (lf 3391851) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 385055) (lf 14362001438) (lf 385055) (lf 385055))) (node (node (lf 102814874558611) (lf 893029) (lf 14630469699) (lf 102814874558611)) (node (lf 12684992683) (lf 1693419988130267192) (lf 12684992683) (lf 12684992683)) (node (lf 66524816023577) (lf 3449251) (lf 66524816023577) (lf 66524816023577)) (node (lf 1745101) (lf 12483584058) (lf 1745101) (lf 1745101)))) (node (node (node (lf 1335435) (lf 62128917192783) (lf 15369355310) (lf 1335435)) (node (lf 1368227) (lf 1925227) (lf 14630748250) (lf 1368227)) (node (lf 132503030849709) (lf 3260741) (lf 132503030849709) (lf 132503030849709)) (node (lf 846779546229620890) (lf 15369175064) (lf 846779546229620890) (lf 846779546229620890))) (node (node (lf 918828892453707914) (lf 53332287348761) (lf 128655075131446) (lf 918828892453707914)) (node (lf 127005338443943) (lf 62129722695729) (lf 15436054630) (lf 127005338443943)) (node (lf 102816619602099) (lf 3408225) (lf 102816619602099) (lf 102816619602099)) (node (lf 106115557073053) (lf 131951865233436) (lf 106115557073053) (lf 106115557073053))) (node (node (lf 47830433718279) (lf 1585320401323098192) (lf 136351925076026) (lf 47830433718279)) (node (lf 1400875) (lf 68727597867123) (lf 1400875) (lf 1400875)) (node (lf 101717107957927) (lf 3375473) (lf 101717107957927) (lf 101717107957927)) (node (lf 106115557105825) (lf 1875998) (lf 106115557105825) (lf 106115557105825))) (node (node (lf 120409073868939) (lf 1892455) (lf 15704342606) (lf 120409073868939)) (node (lf 15906349229) (lf 1711436585663037500) (lf 15906349229) (lf 15906349229)) (node (lf 106115288719529) (lf 3219847) (lf 106115288719529) (lf 106115288719529)) (node (lf 5436416071) (lf 14630469667) (lf 5436416071) (lf 5436416071)))) (node (node (node (lf 9597689991) (lf 63227757764691) (lf 133052584837166) (lf 9597689991)) (node (lf 10773348927599370633250) (lf 129758144512170) (lf 16107044960) (lf 10773348927599370633250)) (node (lf 12953460911) (lf 3440975) (lf 12953460911) (lf 12953460911)) (node (lf 102816283967642) (lf 10940022812) (lf 102816283967642) (lf 102816283967642))) (node (node (lf 14027071631) (lf 1558296054712647754) (lf 12214829110) (lf 14027071631)) (node (lf 127005875364007) (lf 1657386792259289136) (lf 136355548954736) (lf 127005875364007)) (node (lf 1482805) (lf 3514795) (lf 1482805) (lf 1482805)) (node (lf 532535) (lf 286750) (lf 532535) (lf 532535))) (node (node (lf 100615582834823) (lf 1859683) (lf 119859653066816) (lf 100615582834823)) (node (lf 102816082649227) (lf 1990887) (lf 102816082649227) (lf 102816082649227)) (node (lf 12282388647) (lf 3506545) (lf 12282388647) (lf 12282388647)) (node (lf 106115490054304) (lf 16241279006) (lf 106115490054304) (lf 106115490054304))) (node (node (lf 2080563215) (lf 1908841) (lf 14362083414) (lf 2080563215)) (node (lf 97318524510375) (lf 3350935) (lf 97318524510375) (lf 97318524510375)) (node (lf 136901614297257) (lf 3441021) (lf 136901614297257) (lf 136901614297257)) (node (lf 58829979639883) (lf 16107462768) (lf 58829979639883) (lf 58829979639883)))) (node (node (node (lf 11208417415) (lf 1089988771796639890) (lf 105565330604086) (lf 11208417415)) (node (lf 1482921) (lf 68727060930667) (lf 15436914790) (lf 1482921)) (node (lf 132504104607917) (lf 3408215) (lf 132504104607917) (lf 132504104607917)) (node (lf 68723570810909) (lf 105563585773596) (lf 68723570810909) (lf 68723570810909))) (node (node (lf 10403094675) (lf 120960977617050) (lf 117660227125306) (lf 10403094675)) (node (lf 3825606697) (lf 132506990543024) (lf 3825606697) (lf 3825606697)) (node (lf 12416622771) (lf 3408231) (lf 12416622771) (lf 12416622771)) (node (lf 483375) (lf 12482723870) (lf 483375) (lf 483375))) (node (node (lf 963870386017198226) (lf 1053968771944571042) (lf 131954281152576) (lf 963870386017198226)) (node (lf 8633859947400709554314) (lf 1892535) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 66524279136281) (lf 3473779) (lf 66524279136281) (lf 66524279136281)) (node (lf 680003) (lf 11678277678) (lf 680003) (lf 680003))) (node (node (lf 53328528777241) (lf 66528037642313) (lf 136353804124246) (lf 53328528777241)) (node (lf 96768768688294) (lf 3195173) (lf 96768768688294) (lf 96768768688294)) (node (lf 136902151184553) (lf 10939990040) (lf 136902151184553) (lf 136902151184553)) (node (lf 6241787981) (lf 100067235512366) (lf 6241787981) (lf 6241787981))))) (node (node (node (node (lf 1204359) (lf 1504246261309030414) (lf 117659421818926) (lf 1204359)) (node (lf 319523) (lf 132506789159081) (lf 131956025983066) (lf 319523)) (node (lf 11215908654132681343016) (lf 3277107) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 103916399648923) (lf 10201186328) (lf 103916399648923) (lf 103916399648923))) (node (node (lf 11476885643) (lf 1540279456911376406) (lf 12214599734) (lf 11476885643)) (node (lf 88858040197222780681601030) (lf 132507057873069) (lf 1876092) (lf 88858040197222780681601030)) (node (lf 16174817457) (lf 3440987) (lf 16174817457) (lf 16174817457)) (node (lf 103916399665309) (lf 15369207836) (lf 103916399665309) (lf 103916399665309))) (node (node (lf 14161240211) (lf 53332555816989) (lf 128655343566906) (lf 14161240211)) (node (lf 15637815465) (lf 1666395090623021106) (lf 15637815465) (lf 15637815465)) (node (lf 1499191) (lf 3441003) (lf 1499191) (lf 1499191)) (node (lf 1581121) (lf 14630469662) (lf 1581121) (lf 1581121))) (node (node (lf 102814874558603) (lf 1876195) (lf 14362001486) (lf 102814874558603)) (node (lf 15906218155) (lf 1693419988130136120) (lf 15906218155) (lf 15906218155)) (node (lf 106115288719541) (lf 3473785) (lf 106115288719541) (lf 106115288719541)) (node (lf 56630151028807) (lf 12886237248) (lf 56630151028807) (lf 56630151028807)))) (node (node (node (lf 1335443) (lf 62128917192777) (lf 126455514972206) (lf 1335443)) (node (lf 1400995) (lf 1630362445917470794) (lf 1876064) (lf 1400995)) (node (lf 106114751783081) (lf 3342661) (lf 106114751783081) (lf 106114751783081)) (node (lf 103366643826858) (lf 131951596797976) (lf 103366643826858) (lf 103366643826858))) (node (node (lf 1171471) (lf 66526426882073) (lf 131953610063926) (lf 1171471)) (node (lf 100616656707719) (lf 1657386792527921232) (lf 136355146301546) (lf 100616656707719)) (node (lf 102816619585683) (lf 3440993) (lf 102816619585683) (lf 102816619585683)) (node (lf 851282596235411612) (lf 133051376877596) (lf 851282596235411612) (lf 851282596235411612))) (node (node (lf 47832447000599) (lf 1585320401323098144) (lf 12483264570) (lf 47832447000599)) (node (lf 102816082665643) (lf 68727597867093) (lf 102816082665643) (lf 102816082665643)) (node (lf 12416639155) (lf 3441009) (lf 12416639155) (lf 12416639155)) (node (lf 106115288670369) (lf 15435874334) (lf 106115288670369) (lf 106115288670369))) (node (node (lf 981870491076804746) (lf 1612345848116297798) (lf 16241279054) (lf 981870491076804746)) (node (lf 8707709976289488486540) (lf 1711436585662906428) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 106115288719513) (lf 3375485) (lf 106115288719513) (lf 106115288719513)) (node (lf 5973352521) (lf 1335392) (lf 5973352521) (lf 5973352521)))) (node (node (node (lf 11208302727) (lf 63227623530515) (lf 136351119769646) (lf 11208302727)) (node (lf 1384611) (lf 129758144315562) (lf 16241279072) (lf 1384611)) (node (lf 132504104607919) (lf 3457359) (lf 132504104607919) (lf 132504104607919)) (node (lf 1548349) (lf 95667980976156) (lf 1548349) (lf 1548349))) (node (node (lf 936845489046913160) (lf 1558296054712647706) (lf 105565599039546) (lf 936845489046913160)) (node (lf 127005338427527) (lf 132507057856721) (lf 136355683172466) (lf 127005338427527)) (node (lf 7852171315) (lf 3162467) (lf 7852171315) (lf 7852171315)) (node (lf 532527) (lf 1335326) (lf 532527) (lf 532527))) (node (node (lf 118209782145171) (lf 63229100089443) (lf 15369502784) (lf 118209782145171)) (node (lf 129205167055019) (lf 1990871) (lf 129205167055019) (lf 129205167055019)) (node (lf 12282290327) (lf 3359091) (lf 12282290327) (lf 12282290327)) (node (lf 106115489988768) (lf 16643981342) (lf 106115489988768) (lf 106115489988768))) (node (node (lf 1318945) (lf 66528037642343) (lf 15369683030) (lf 1318945)) (node (lf 97318524510351) (lf 3449251) (lf 97318524510351) (lf 97318524510351)) (node (lf 106115288703129) (lf 3506557) (lf 106115288703129) (lf 106115288703129)) (node (lf 119860459298954) (lf 16241680498) (lf 119860459298954) (lf 119860459298954)))) (node (node (node (lf 5033385995) (lf 5973385299) (lf 12214362166) (lf 5033385995)) (node (lf 1482925) (lf 62129722712109) (lf 15705350250) (lf 1482925)) (node (lf 16174686381) (lf 3424599) (lf 16174686381) (lf 16174686381)) (node (lf 68723570745373) (lf 10469621788) (lf 68723570745373) (lf 68723570745373))) (node (node (lf 10403111059) (lf 120960977551514) (lf 119859250413626) (lf 10403111059)) (node (lf 7046832169) (lf 132506722107568) (lf 7046832169) (lf 7046832169)) (node (lf 12685058227) (lf 3457383) (lf 12685058227) (lf 12685058227)) (node (lf 483359) (lf 12885426206) (lf 483359) (lf 483359))) (node (node (lf 963870386017198214) (lf 1089997568963535010) (lf 133053792796736) (lf 963870386017198214)) (node (lf 8633913990596238000266) (lf 1761463) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 66524816023605) (lf 3375481) (lf 66524816023605) (lf 66524816023605)) (node (lf 811075) (lf 12214255651) (lf 811075) (lf 811075))) (node (node (lf 53330676293661) (lf 66528037642281) (lf 14362312790) (lf 53330676293661)) (node (lf 96768768688270) (lf 3326245) (lf 96768768688270) (lf 96768768688270)) (node (lf 9150418326558640242840) (lf 95667712540696) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 14832738507) (lf 102266258800686) (lf 14832738507) (lf 14832738507))))) (node (node (node (node (lf 1335431) (lf 1504245711217672206) (lf 11677728814) (lf 1335431)) (node (lf 417827) (lf 9150666052579048063144) (lf 133055537627226) (lf 417827)) (node (lf 106114751783085) (lf 3309875) (lf 106114751783085) (lf 106114751783085)) (node (lf 103916399583387) (lf 117657945423896) (lf 103916399583387) (lf 103916399583387))) (node (node (lf 13624369291) (lf 1540278906820018198) (lf 12214640694) (lf 13624369291)) (node (lf 100617059377319) (lf 1067481769849749676) (lf 128658296356966) (lf 100617059377319)) (node (lf 1466419) (lf 3318163) (lf 1466419) (lf 1466419)) (node (lf 103916399599773) (lf 126454307012636) (lf 103916399599773) (lf 103916399599773))) (node (node (lf 1237015) (lf 68725718605853) (lf 131953878499386) (lf 1237015)) (node (lf 15637881001) (lf 1099011914909499570) (lf 15637881001) (lf 15637881001)) (node (lf 3825655859) (lf 3457387) (lf 3825655859) (lf 3825655859)) (node (lf 4362543153) (lf 786462) (lf 4362543153) (lf 4362543153))) (node (node (lf 120409073885339) (lf 1908965) (lf 14630469710) (lf 120409073885339)) (node (lf 12685025453) (lf 1693419987324829752) (lf 12685025453) (lf 12685025453)) (node (lf 101717107974297) (lf 3506553) (lf 101717107974297) (lf 101717107974297)) (node (lf 56630687899719) (lf 639011) (lf 56630687899719) (lf 56630687899719)))) (node (node (node (lf 89070240874630) (lf 16174948557) (lf 128654538260526) (lf 89070240874630)) (node (lf 1466531) (lf 1630362445917470762) (lf 15435874400) (lf 1466531)) (node (lf 11879702697) (lf 3359055) (lf 11879702697) (lf 11879702697)) (node (lf 103366643826842) (lf 136349643374616) (lf 103366643826842) (lf 103366643826842))) (node (node (lf 11745222795) (lf 66526963769369) (lf 133053121708086) (lf 11745222795)) (node (lf 127005875314855) (lf 1657386792527921200) (lf 15704490090) (lf 127005875314855)) (node (lf 133603213631667) (lf 3473761) (lf 133603213631667) (lf 133603213631667)) (node (lf 864795044384964764) (lf 136349911810076) (lf 864795044384964764) (lf 864795044384964764))) (node (node (lf 100615582834835) (lf 1585320401323032608) (lf 12885540928) (lf 100615582834835)) (node (lf 129204361732267) (lf 68727597867061) (lf 129204361732267) (lf 129204361732267)) (node (lf 101717107859607) (lf 3457393) (lf 101717107859607) (lf 101717107859607)) (node (lf 869298094524989600) (lf 15704342558) (lf 869298094524989600) (lf 869298094524989600))) (node (node (lf 2080595991) (lf 1612345848116297766) (lf 16643981390) (lf 2080595991)) (node (lf 1433647) (lf 1711436585126035516) (lf 1433647) (lf 1433647)) (node (lf 136902151184567) (lf 3391869) (lf 136902151184567) (lf 136902151184567)) (node (lf 15638077641) (lf 15436374118) (lf 15638077641) (lf 15638077641)))) (node (node (node (lf 10134610055) (lf 63228026216531) (lf 11677958190) (lf 10134610055)) (node (lf 1417379) (lf 129207784521898) (lf 16643981408) (lf 1417379)) (node (lf 16174686383) (lf 3490127) (lf 16174686383) (lf 16174686383)) (node (lf 68723570860061) (lf 100066027552796) (lf 68723570860061) (lf 68723570860061))) (node (node (lf 1812127763) (lf 1558296054712582170) (lf 12482797626) (lf 1812127763)) (node (lf 8486322021408760414342) (lf 132506990739664) (lf 16241361010) (lf 8486322021408760414342)) (node (lf 4094107701) (lf 3342691) (lf 4094107701) (lf 4094107701)) (node (lf 532511) (lf 11677319198) (lf 532511) (lf 532511))) (node (node (lf 819738705199775878) (lf 106993846205060452603936802) (lf 126456722931776) (lf 819738705199775878)) (node (lf 129204361715851) (lf 1990839) (lf 129204361715851) (lf 129204361715851)) (node (lf 828762948696850582) (lf 3391859) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 106115221553312) (lf 1015838) (lf 106115221553312) (lf 106115221553312))) (node (node (lf 18144022470681) (lf 66527500755017) (lf 131955757547606) (lf 18144022470681)) (node (lf 96218744414351) (lf 3482023) (lf 96218744414351) (lf 96218744414351)) (node (lf 136902151184565) (lf 3383707) (lf 136902151184565) (lf 136902151184565)) (node (lf 128656552321162) (lf 16644333688) (lf 128656552321162) (lf 128656552321162)))) (node (node (node (lf 10403045515) (lf 14832804051) (lf 12214452278) (lf 10403045515)) (node (lf 1876141) (lf 68726792478765) (lf 16108003440) (lf 1876141)) (node (lf 12953460905) (lf 3473751) (lf 12953460905) (lf 12953460905)) (node (lf 106115557187765) (lf 117658213859356) (lf 106115557187765) (lf 106115557187765))) (node (node (lf 12013723795) (lf 120410617757850) (lf 12483035194) (lf 12013723795)) (node (lf 12416524455) (lf 1666395641519816786) (lf 12416524455) (lf 12416524455)) (node (lf 12685090997) (lf 3506535) (lf 12685090997) (lf 12685090997)) (node (lf 450607) (lf 548894) (lf 450607) (lf 450607))) (node (node (lf 1269787) (lf 827491) (lf 136352327729216) (lf 1269787)) (node (lf 4094042157) (lf 2039929) (lf 4094042157) (lf 4094042157)) (node (lf 66524279119897) (lf 3408249) (lf 66524279119897) (lf 66524279119897)) (node (lf 11953940565911115726914) (lf 12215148598) (lf 11953940565911115726914) (lf 11953940565911115726914))) (node (node (lf 106113677893785) (lf 136905372803303) (lf 14630518874) (lf 106113677893785)) (node (lf 96768768655502) (lf 3211559) (lf 96768768655502) (lf 96768768655502)) (node (lf 9150449853405299277976) (lf 100065759117336) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 15906480331) (lf 105564793733166) (lf 15906480331) (lf 15906480331))))))
set_option maxRecDepth 65536 in
private def p1238465 : Prog := (q (q (q (q (q (q (q (q (q (w 0x125a25dc3770671 0xe3225ec48f04ea 0xe362598493045e 0xd3225fc36306c1) (w 0xcb21a6c36106c6 0x130e1b084c186c6 0xcf2262c27505c1 0xddc1a5433d85ee)) (q (w 0x132606a8100898f 0x106e20d81c10779 0x132e0da81b107f9 0x13360478131001d) (w 0xce2181c3690605 0xd341574339898e 0x131e14d827505ce 0x133e07e80230529))) (q (q (w 0x13461b783710655 0xc52269c3330661 0x4840eb431586a2 0xc5e199831689ab) (w 0xc8226bc1b90775 0x1366194832186ee 0x3a26dc32106d9 0xf9400744dd87f2)) (q (w 0xfb61f6800e87cb 0xc321f1c3e3001d 0xc3617e81df05e6 0xc7226fc0b301f5) (w 0xddc18c44e186c6 0xef2271c35d0633 0x3a272c1b1037a 0x138418944e787be)))) (q (q (q (w 0x13ae102822509d3 0x109421082290861 0x13b618c83288843 0x2821b7c37106dd) (w 0xfec277c19f021a 0x39c20c842907be 0xfa4277840487bf 0x13be073843b08ea)) (q (w 0xfe420b81070141 0x43420b44f1894a 0xfa405044f189e2 0xfe405043e988ea) (w 0x7041db43f9894a 0x6fc1dc447587f6 0x13ce23a81bf8386 0xbce04982f305f9))) (q (q (w 0x63217ec1b30771 0x13d60d081d101c2 0xa5227bc0d501f5 0x4540e8429581aa) (w 0xc3e1bb830e89f3 0xc8a27dc2050652 0x6f41fe432386e2 0x6ec1dd44fd876e)) (q (w 0x40227fc4fd0386 0x85c24145018166 0x6d41db44838952 0x70c1ff44a9877a) (w 0x9c2254c4a9036e 0xf341e8850384ea 0x141419c82b28a0b 0xce61e683d104ea))))) (q (q (q (q (w 0x113a1edc3db001d 0xf3a275c45109d6 0xf52282c3d304aa 0x7bc14443398672) (w 0x3fa0f7c2bb0572 0x632283c0a7021a 0x142e0cf85098256 0x105217bc2f7069d)) (q (w 0x11fa1a7c4050452 0xe8e1d18499048e 0x5f21a0c3770681 0xd620bec099013a) (w 0xddc1aa435986c6 0xb9a1b1c34b06ab 0xbd41b9437786ba 0xa9a17ac36105da))) (q (q (w 0x4fc0c742a784d2 0xdbc1af43618276 0x143e16583d48a1b 0xd721abc37106ad) (w 0xf5a288c2c106aa 0x99412e450f8a1e 0x92417445138122 0x8401182968a2b)) (q (w 0xb5c16d825c8a2f 0x1466034823a84bb 0x3f21a3c351068d 0xd0a1a8c0e301ce) (w 0xa6c177434386e2 0xaec062828886e3 0xdec00742b7856e 0x75c09f81d486f7)))) (q (q (q (w 0x25604a800e8a37 0x96a186c30d0125 0xccc1a9425b84ca 0x8fc0fe823a86a7) (w 0x894276825083fb 0x1fe03f81d289db 0x14760f98061046d 0x147e11a84d90499)) (q (w 0x100a1a9c3530661 0x932201c2b10416 0xab218ec31d0982 0x8bc12644c18416) (w 0x148e0d1807e8a43 0xbba1a7c34f080d 0xcc6198833306ea 0xd4c1254333849a))) (q (q (w 0x13641274525855a 0xcd41b4830889b3 0x9d4136430983be 0xcb427082228a4f) (w 0x14ae26182e08a53 0x8fa27dc4fb04a1 0x9cc136452d80d6 0x14c60d1818e8a5f)) (q (w 0x37212dc09104b5 0x23406d40dd811a 0x2de04580b681b7 0xaa2143c267050d) (w 0x99c14442a984d2 0x246048825c8513 0x292043c0870251 0x22412b4085810a)))))) (q (q (q (q (q (w 0x2260448258814b 0x24a000c2f10001 0xbec049412985f2 0x77e18581de8127) (w 0x24a12bc3690669 0xd240ef409386d6 0x6193800083bf 0x3a045c08b001d)) (q (w 0x23c007408d811a 0x25e04b800e811f 0x3a12cc3b5001d 0xfd4007425d87de) (w 0xbe61f9800e85e3 0x3a17dc393001d 0xfc4007430b87ee 0x1e00380a0801f))) (q (q (w 0x282005c00b0141 0x774052400d801a 0x2260ee80888143 0x222050c25f0141) (w 0xc8c188408984be 0xffc0b783fa814b 0x1c04741b98372 0x7b418641dd8016)) (q (w 0x9dc13c830c83db 0x9601280da84bf 0x88a000c001060d 0x13a410340db89c6) (w 0x9e6123851c84ef 0x2c006800707b5 0xc9e0b6837c860f 0xba219ac36f0675)))) (q (q (q (w 0x136c11a43498532 0x5dc0bd830686d3 0x132c0dc436b8816 0x6404541b987fa) (w 0xbd617a82e48727 0x8841468347063d 0x85c0f981e904aa 0xa8c150830c851b)) (q (w 0x46c0d081d4861b 0xed60f4826c868f 0xf6e03082470469 0x1fa192c3590649) (w 0x102c183407f82da 0xfbe14d82e8860f 0xb0c0a482db07f5 0x134412641498446))) (q (q (w 0xb2c1f742c385da 0xfc6294824c87df 0x8f2110c1e90441 0x5bc0e843f383ee) (w 0x924198824e87eb 0xae01580348663 0x74201ac2170441 0x95c09442218342)) (q (w 0xfde16582ec84af 0x64a1fec4c30499 0xd4c12843ff8262 0x14ac1284353855a) (w 0x836106827b0817 0x88a265c2d107f5 0x67c27f44db842e 0x2041ca44e3860e))))) (q (q (q (q (w 0x24c180810489d3 0xc060d184fe820b 0x132a199c2490665 0xb0a265c3b70382) (w 0x5bc23a42c38492 0x101410981488a53 0x9f4206830d05b2 0xb8426282e50336)) (q (w 0xd541b784bf05da 0xca4195832d0632 0x2041ca8249049a 0x100420482cb041a) (w 0x138a0a4c07507b2 0xc041ca420d823e 0x51c04344058492 0x28415f82c1042a))) (q (q (w 0xbcc09483370606 0x20c1be40a1861a 0x59408c83068253 0xedc06181c107f6) (w 0xb2c17a414783aa 0xb341868402842b 0xb9413e827b059e 0xcb417b84bf05ce)) (q (w 0xf642008409065e 0xbbc15582e685e7 0xcb41b784bf05e6 0xb3418642ab8656) (w 0x9ec0504303859e 0x6740cd819704fa 0xba417282e1098a 0xd5416582ed07de)))) (q (q (q (w 0x12fc195836f0652 0x52417440a1865a 0x92427441498596 0x1e419383fa866f) (w 0x39c10640798382 0x104a106c1d303ae 0xb4420a814905ae 0xdbc1db81c107f6)) (q (w 0x104403a824d0656 0x52620b8407041a 0x132c20a822f0251 0xcdc203820d0292) (w 0x4a62038417041a 0xdaa0a4c11906d5 0xeda0dcc1b90342 0x1054155824d00f2))) (q (q (w 0x5640a381950372 0x1e4202814680f3 0x5b423a40798822 0x1054117837d028f) (w 0x6e40a481d4841b 0x41203cc079041a 0x66c17380bd817a 0xbcc1ca84bf01be)) (q (w 0x9341558081065a 0x105c20883d90812 0x105403a8159038a 0x101c09480790a52) (w 0x4a403c8337082e 0x105203cc417080e 0xdf403c822f0a52 0x1e62038129028e))))))) (q (q (q (q (q (q (w 0x1092082c0d30321 0x8bc2184129848a 0x9ec13e830c828f 0x3400584e68293) (w 0x91428f41b98852 0x6e600381b8841b 0xb9a13dc03101fd 0xc641bb40db81b6)) (q (w 0x7a413b803484fb 0xa4c0ff81f4806b 0x10a40dc41f5852e 0x9de098818e8373) (w 0x131205bc0c1016d 0x2ac07d42ab897e 0x6840cf81b88157 0x644021818c85e7))) (q (q (w 0x26408581ee8087 0x39c09e81ae864f 0x6be07582a8827b 0x14b410d821f0479) (w 0xdae28682ea847b 0x7fe14981ff052d 0x6421a9c20b06a5 0x6be0ff8293035e)) (q (w 0x8de12284d9046d 0xdde21982d7096d 0x1284005800705e1 0x434083800685e3) (w 0x2c00383e287b3 0x135c1dc43ef8882 0x23404580fa87f7 0x2a200c00b000e)))) (q (q (q (w 0xf2c00344038796 0x10142018258880b 0x10160dc81c10807 0x70420283cb0019) (w 0x7c1c944058372 0x7521c9c0fd01f6 0x5b420281a10106 0x1062204c17902ea)) (q (w 0xfba20cc1c1037a 0x10641fd43ef801a 0x10260b6840907f7 0x962214c1f3046d) (w 0xf2c1ec800b001a 0x5b408381b90382 0x13cc204817902ea 0x10c1c9417582da))) (q (q (w 0x6e6006840082f3 0x3340bcc1790321 0x10261e581b90803 0xbf620d81b705f9) (w 0x100e1e5800d0805 0x54407d441b8212 0x100c066841b08eb 0x1444171441b8776)) (q (w 0xdae1b582e2896f 0x59c25484e50835 0x106e0ba82fd02e2 0x1c265c00d07c9) (w 0x135e22a80cd01a6 0x1154003800b0995 0x136608583928997 0x135c0c881090725))))) (q (q (q (q (w 0x132c25484e5086a 0x5d417e816702e2 0x62a271c41b036e 0x138a0a5c0fb0296) (w 0x139421a84d70086 0xbf40b381710952 0x138e20d81b702ea 0xdae14d827506d5)) (q (w 0x132c27180e708e9 0x106c0db843509ae 0x12a417e816702e2 0xa9a0b3c17509ca) (w 0x5c615c82bd0402 0x6320bac3fd05c9 0x2440a6829301d6 0x7a4228420181a2))) (q (q (w 0x4fc0c643fd88ae 0x30c05f80fa827f 0x4ee09d813e817f 0x4fe12182450761) (w 0xec61c0807b0731 0x91621f82450731 0x7da11bc20b046d 0x1a0fec23f03fa)) (q (w 0x122a20dc17702f6 0x4fe09f83a10492 0x75a18ec31d09b5 0x3bc1efc1d307be) (w 0xdfc0b3818109e6 0x44c0eb447585fa 0x7041bc84e382ce 0x11d627982fd08ea)))) (q (q (q (w 0x139e27381c104b1 0xe8a0fac0d503e9 0x704212413f827e 0x7041e843a3878e) (w 0x70420f44e9885a 0x143c0ba450d8782 0xe441e9822f00f6 0x75417e451187aa)) (q (w 0x8641ed84228a3f 0x2fa10cc1c10422 0xb4c0eb825b01aa 0xb242668219058e) (w 0xdbc1fb82ed085e 0x934194832b0642 0x2400284f3045e 0x6840cf8405032a))) (q (q (w 0x10cc124847500ee 0x147c0d181c1072e 0x5ec0eb421985fa 0x10c410c842487b7) (w 0x67c20283db0382 0x86617e851f0342 0xb64172822d0785 0xbac1e68373097e)) (q (w 0x5c4274829b06d6 0x143c05f80d5079e 0xf540ad83d707a6 0xf3216cc0c70772) (w 0x36a1b5c36b05a6 0x8441e1804d045a 0xf34163827505aa 0xdac16482d304b6)))))) (q (q (q (q (q (w 0x3541e7817109d2 0xf540ad83d7017e 0xb6426680c70772 0x67c20283db0432) (w 0x147c0ca82fd0342 0x2400284f308ea 0x96a026c2fd03ae 0x10c16380d505a6)) (q (w 0x132022c277008a 0x13617e84f30226 0x36e17e811309e5 0x86617e819f03aa) (w 0xa640a482b90859 0xdbc25f82ef05ce 0xb34167832b065a 0x8bc1248175049a))) (q (q (w 0x52621383dd083a 0x9de07d80d502e1 0x1dc21881490849 0xbcc1cb83db018e) (w 0x5640ea81950346 0xf7c0e082fd08ea 0xbf427980ef0302 0x1de0e084330382)) (q (w 0x1dc083810d0809 0x1de17e84f30432 0x100c0a4c0a904f5 0x86606680d3011a) (w 0x3ec018802f0115 0x67c045c21901fa 0x1dc06d81d50433 0x13627982fd009a)))) (q (q (q (w 0x43c054803101f1 0x43c04d808a859f 0x5c00d80fe85a7 0x44408584028037) (w 0x26404e84088217 0x242074c0eb01d2 0x7ec0f641118796 0xab406f80bb026e)) (q (w 0x37e15782eb05d2 0xaba09bc20b049d 0x48c20141ed84ea 0xb1c1e9411d823a) (w 0x7ee11483c68247 0xb1e225822d0701 0xb661fd82dd0785 0xb64115822d092d))) (q (q (w 0x6f41bc8181037a 0xb6416883fa85b3 0x6041fd42d98302 0x8a4116838885d3) (w 0xe3c115849686d7 0x8bc1c3436b86d6 0x8bc1bc438788e6 0xe1c23d4389878e)) (q (w 0xcd4137438786d6 0xf6e08981d0866b 0x100a010c02101f5 0x8a41e143df814e) (w 0x107616882dd07aa 0xef416c808309c5 0x60427f81b1037a 0x6ac0d484028363))))) (q (q (q (q (w 0x35e06b84ce85b3 0x100a010c02101fd 0x100a216c1210236 0x3fa0bdc17b02ee) (w 0x5c2062c0c50182 0x3340a5442f8506 0x7440b581650372 0x11d60f484ec8297)) (q (w 0x1336120823b027d 0x1062048c2650121 0x340ee407780ee 0x80604f820083bb) (w 0xc32132c099085d 0x98c181430d84c6 0x97e130825e84c7 0x16e02d800500b9))) (q (q (w 0xc9a022c1310089 0x74000405d813e 0xdc0258135010e 0xb1415f82350466) (w 0x612a821709b6 0xfba00ec17d0441 0x85c10640378882 0x4c6120823a8097)) (q (w 0x99c07581b9060d 0x5ac09ac2bd0576 0x6ec0eb81d50a36 0xcca0bec20905d2) (w 0x39406e4197832e 0x65e0d881968377 0x6ee07d80210375 0x29c16c815103a1)))) (q (q (q (w 0x60427f82e90376 0xa641eb81970722 0x5940e8420d837a 0x8d604083908467) (w 0xa640be8075032e 0x6f41eb82090576 0x5ac0b281b882fb 0x8ee0f082a6832f)) (q (w 0x13940de817d078d 0xd441fa81ee82fb 0x141c07e809f01ca 0xc1a130c0ff0166) (w 0xae2153c16b02ca 0xaea133c26704d2 0x3940ea83038066 0xc9e05980fb01c6))) (q (q (w 0x13940de820d078d 0xa9407581d500ea 0x5ac1e5819703de 0x6f417484e509fe) (w 0x65c13083270302 0x60427f81bd0796 0xf1a106c2e909ca 0x172152c4d304a2)) (q (w 0x17607580e309be 0xc9e05980a703dd 0xaec193803301fd 0xa941ba43ef8796) (w 0xb5c1e9850f05d6 0x1d40be81b107ae 0x7441f78299032a 0x139427f820d03ae)))))))) (q (q (q (q (q (q (q (w 0x5f60c081bd05d2 0x5f2106c23b0511 0xf1a0bec2e905a2 0xb44174423b8586) (w 0xfbe0c084fe854b 0xd04147829b07ad 0xb6c17443f586ba 0x7a410584fa8833)) (q (w 0xf341e183c1078e 0x6f40eb807507a2 0x1064272817d0362 0xba416e80ff005a) (w 0x14141fa83ce885f 0x100c13a80cf05ce 0x6f41e883d5079a 0x32c152817d0362))) (q (q (w 0x10bc0ac816b02ca 0x139417480fb05ae 0x9f411243f58832 0xf1a13ec1e904ea) (w 0x33c07644198416 0xa6c16c8029079e 0x94403d83d70722 0x10641568299078e)) (q (w 0x134c1b282f70362 0xa941ea827506ce 0x2cc1e6817d07a2 0x594201816706f2) (w 0xba41fa80a709ca 0x6c417383c1037a 0xf4415283d504ea 0xfd405983cd02fa)))) (q (q (q (w 0xc22156c1bd05d2 0xdc4166808903d6 0xa8417a82150496 0xf5c1c8824905de) (w 0x73c0ca82d9078e 0x134c1378271055a 0xd7c1b384bb06de 0x13940d882e706ba)) (q (w 0xf241df80a70146 0xf4415283d504ea 0xfd405983cd02fa 0xf020f5c1bd05d2) (w 0x95a10ac3c70416 0xbb404480bb0272 0xbdc1b7826f0566 0x28414d82a30976))) (q (q (w 0x1494194832f0656 0xe4412482150496 0x65416c83c707ae 0x9d40f58159039e) (w 0xf241e883d5079a 0x6c40de83bf0766 0x28c27282a502fa 0xba41fa80b3014e)) (q (w 0x2ec13183d68113 0x140c15982e703ca 0xcb425d82f7097e 0x102c1a98329065e) (w 0x1d405181b104a2 0xf5413a83b3077e 0xfd405983cd054a 0xf44044841905d2))))) (q (q (q (q (w 0xf041e381bd02fa 0xbfc0424089837a 0x60404484fe810b 0x2ee15381d28113) (w 0xfbc044811309c9 0xa4c0ff82a88113 0x2c006825c8273 0x5f6086810707b2)) (q (w 0x6c624d845702ca 0x1c005800d0615 0x5940b781bd8946 0x11ca0f2c0c3020e) (w 0x7ae24a847f09b6 0x11f20ffc1f30471 0x102210ac4790596 0x4540b281c902d6))) (q (q (w 0x55a125c0890776 0x6e405380fb0306 0x92c27c8221033e 0x2241dd811504ce) (w 0x8bc14c833284a3 0x20c01983790576 0x65412880750746 0x3fc0d1839107ae)) (q (w 0x6e413b828307aa 0xeec27c819f0442 0x95e08a82670112 0xa6410483310745) (w 0x95c06082b9057a 0x68c0dc83d70722 0x13e41108195033e 0x2241dd811504ce)))) (q (q (q (w 0x5e212bc25100ea 0x4fc288426381aa 0xd84022806300d2 0x5c406384090282) (w 0x56402180cd02f6 0xeec131816706f2 0x5e2022c1150112 0x454022825901a6)) (q (w 0x5d2022c0890776 0x7240224141845e 0x13640c840458746 0xf12002c005019a) (w 0x924121839100ce 0xd841b384d3049a 0x31c117840905ce 0x5ec0b883d504e6))) (q (q (w 0x1d41eb8045000a 0x98c0b3837902b2 0x45404483bb0392 0x94412b80458746) (w 0x75c1a3819680cf 0x5ee08a8267009a 0xeec0bd824b0089 0xb5428840458112)) (q (w 0xf540ad83a30492 0xfc0c980d504ca 0x67c20183d7007a 0x68c1c881150442) (w 0xde41dc804509f2 0xeec0bd806700b6 0x86427c405b8112 0x45404483bb008a)))))) (q (q (q (q (q (w 0xb24287812282b7 0xf5412d82290586 0xf0c0b882650502 0x64c02880d50746) (w 0xf401f804100b6 0x5ec033807502b6 0x67c20183d7032a 0x68c1c881150442)) (q (w 0x2241dd804509f2 0xf4c28782c280b7 0x13c16b8387078e 0x9dc12c828300aa) (w 0x6c02d80a70042 0x68c1eb84030722 0x13e41108195033e 0x5ec03a8067008a))) (q (q (w 0x11608a80890776 0xccc1b6831903d5 0xa34245405b85de 0x12ac23e84af08e2) (w 0xa341d0406786ee 0xe741cf83ad0752 0xa64033805b074e 0x133401981fd0576)) (q (w 0x99414082d7070e 0x141c05380d504ee 0x67c0d1800d0326 0x99c0a581950342) (w 0x2402281c1022a 0x33c07d405b80ea 0x4541338197029e 0x33e199844c80cf)))) (q (q (q (w 0x110a091c0890532 0x3fc21c80b308ea 0x1d404482090066 0x13e40ca80ce8297) (w 0xaec14c8089029e 0x65427c40cf822a 0x33c0dd80670246 0x2041cc814b0576)) (q (w 0x1d408a843f0456 0x15402d83810876 0x11c01e803f0082 0x10a202ac089009e) (w 0x8fc211405b80c2 0x35421581f700b6 0x83c01980fd083e 0x1d4020803d0012))) (q (q (w 0x704212839707f6 0x11402a81150412 0xa0c210833280b7 0x13e40ca82f30866) (w 0x146212816700a2 0x10cc14181470665 0x18627c819505e6 0xdfc03081c9031d)) (q (w 0xaf415d829900a2 0x7041cb842500b6 0xfc01e8115008a 0x14c402a83fb00ea) (w 0xfc01e805507f6 0x65c0b7805c807f 0x99c0eb81d500ee 0x3341f14051822a))))) (q (q (q (q (w 0x65c0a780fb0042 0x45400d82670112 0x984019813480ab 0x3bc04e809900b7) (w 0xfc02a84f9022a 0x8202ec04500a2 0x6c04483e302aa 0x114028803f022a)) (q (w 0x29c010809480cf 0x174033819f0372 0x6c133805509f2 0x114028803f022a) (w 0x154041805680ab 0x14408a801b007e 0x20c028403f808a 0x4540a44055808a))) (q (q (w 0x17608a827a80af 0xa2415a81e10055 0x20413381ef02e2 0x6400a80fd01aa) (w 0xc028805d016a 0x45413380050836 0xfec02b82f309f2 0x1472002c0450382)) (q (w 0x1a419084230252 0x8bc173836106ba 0x31c00681770862 0x5613981c102b2) (w 0xbcc14c83030189 0x109400a84f900c2 0x14403a811504ce 0x139c02a837f07f6)))) (q (q (q (w 0x7041cb841f000a 0x4540b88015808a 0xfec06980cd0856 0x14404080450382) (w 0x7c0c84019808a 0x204028402b87f6 0x3040b84057808a 0x70401582f30342)) (q (w 0x3f407d83fb008a 0x72015c1150032 0xaf400a80b704fe 0x3f402b802b0066) (w 0x454215801901f6 0xfec02280510382 0xbca00ac00500aa 0x139c15e80430182))) (q (q (w 0x1440e0802f0066 0x3f407d8005008a 0x4541fd801501aa 0x6840cf81b8800b) (w 0x540a884f8802b 0x45413380fb014e 0x29c0ab4019800a 0x65c27c8183002a)) (q (w 0x4541338019019a 0xcca00ac005007e 0x10ec14c843f0452 0xe64226844b064e) (w 0xdc0d482d105ba 0x14403a811504ce 0x22400280a7008a 0x16a00cc195002a))))))) (q (q (q (q (q (q (w 0x3bc27c8019013a 0x29c0228051022a 0x660028151000a 0xe6421f81230575) (w 0x20c0408033058e 0x13e40ca82dd0876 0x45407f80750112 0x14400280150032)) (q (w 0x3941814015808a 0x1441338015032e 0x3fc07d8005008a 0x1416881150032) (w 0x10b40e18306800b 0x1416884f2802b 0x142c012818e8033 0x74200ec19f013a))) (q (q (w 0x67c2798165024a 0x52012c00509fe 0x94002811b0242 0xa9c0e18402802b) (w 0x13fc0eb834702d6 0x54012800509e6 0xae10b82be804b 0x101a019c249078d)) (q (w 0x105a01fc34f0586 0x8ea022c3d70386 0xf4c1e1850f03f6 0x640e183d50722) (w 0x744180819500ea 0xb7400a8045004a 0xfa028c00509e6 0x10541ca84130596)))) (q (q (q (w 0x6427982dd00a2 0x744180819500ea 0x1400a8045004a 0x5600284f305ae) (w 0x143c0ba82490469 0xf541178159008a 0xb5c1e9816706f2 0x640128075002a)) (q (w 0x70c1e3800509e6 0xb2c19b8174807f 0x1d402282d70826 0x8bc279802502b2) (w 0xdf400c8415080e 0x540b38005007e 0x8bc1248174800b 0x95419a82ea802b))) (q (q (w 0xb2c25240198536 0xbc2012c4a30942 0x3418584dd0596 0x9601280070016) (w 0x88201fc12b03b9 0xd8c1574045820e 0x14612a82750582 0x1561c881c1072d)) (q (w 0x1340ce80578102 0xbf202dc2fd07f6 0x1761fd804d00ae 0x1861e281c10845) (w 0x19e02e82490745 0x1b203bc50f07a5 0x63c0a180d30076 0x14141da403b831a))))) (q (q (q (q (w 0xac2036c3c3079a 0x25610584c1017a 0x25414d82630855 0x7041ee84270226) (w 0x6540e281bf09e6 0xbdc02e819b00b6 0x13403a8137065e 0x14274806707f6)) (q (w 0xf3a04ec3a305fa 0x254089829b04c6 0x6540e281bf09e6 0xbdc02e819b00b6) (w 0x13403a8137065e 0x14274806707f6 0xf241d983a305fa 0x704215405b813a))) (q (q (w 0x16c286405d879e 0xe8c11b806080b7 0x139c1ff805f00d2 0x35c05580a90a26) (w 0x72c202805501f6 0x1d40d0819f0346 0xbf400284e9009a 0xa540f880d50526)) (q (w 0x18628684f307f6 0x354030811302f1 0x13cc14c829b00ba 0xbf400284e907f6) (w 0xbbc268813680c3 0x68c02a83a30492 0x13a4026807502f2 0x14279806100b6)))) (q (q (q (w 0x36c28683fb05fa 0x134c09b850c80ab 0x13403a837106ea 0x16c17e800509d2) (w 0xfec02a80d500ba 0x92402b405589e6 0xfec17e804d00aa 0x20c0e9404d8746)) (q (w 0x1560ca8199077a 0x6840cf811f0805 0x13202bc1d303ae 0xef202dc3c7083a) (w 0xb0c03a807d00ae 0x15202bc0890776 0xb4403b405582ce 0x15402b805d85ae))) (q (q (w 0x156026837902ce 0x15202bc2d107a9 0xf0202ac3c700b6 0x174161405b83d2) (w 0xeea030c04d083a 0x19e0b380890a46 0x64c0c881a7007d 0x241e582d300ef)) (q (w 0x62a03ec0d300ca 0x12a204ac1a50256 0xeec026806700fa 0x1541c883790112) (w 0x4b4087808a80cf 0xf2c0c9809500ee 0x22e018810080fb 0x1f403182590162)))))) (q (q (q (q (q (w 0x14c058815680fb 0x276031818904b2 0x55c07f810f007d 0x2a602980b10062) (w 0x63c0ab81a507bd 0x2a412c812d009e 0xf2c03e80cd013a 0x59c04483bb009a)) (q (w 0x19c02a839106f2 0x19c29184a880cf 0xde40b380550722 0xfa02ac0890776) (w 0x73c033c119023e 0x12a41e581a30102 0x1f604483bb009a 0x744030c19500c1))) (q (q (w 0xeec02683cb00ce 0xf1c1c8807b0112 0x1f6254807d00aa 0xa41b7834901d9) (w 0x8bc172835f00ce 0xf5428782d9007e 0x5640b7816b0a22 0x13409783d300fa)) (q (w 0xf1c1e580890776 0x632014c4a900aa 0x12a404483bb0346 0x1ec030818c80fb) (w 0x1f404483bb0722 0xa602a83c70052 0x752030c12f0319 0x5940b5840301c2)))) (q (q (q (w 0xe440d18075009a 0x74c04483bb00f6 0x1d403d83910346 0x1f625480890776) (w 0xf5412684c30989 0xb4420e805d079a 0xa403e804d05b6 0xf1c254800507a2)) (q (w 0x2c412c402980aa 0x3a4088829280ab 0x1f604483bb01aa 0x100a04ec10f01f5) (w 0x2241dd801d09ea 0x7e00f8258803b 0x37a054c017007a 0xb8417182bf043a))) (q (q (w 0x12fc1ac834b06da 0x9d414783450682 0xf241d983bf0a0a 0x2ae1e983cf0536) (w 0xf5c168805d07aa 0x2de28782e4816b 0x56405b40bd86ba 0x2d41e840b787aa)) (q (w 0x33e03683c08183 0xc1413681e703bd 0xe4109808704be 0x143c14f82bf0582) (w 0xa4414781f907ae 0xd7425d834106aa 0xefc2018133016e 0xef40d983c90766))))) (q (q (q (q (w 0xf4c1e780cd0196 0x35416d83cd0a0a 0xb5c25480890776 0xde416883d5045a) (w 0xbf416e83c302ce 0xf4413a80ce8073 0xd0414782990572 0x13dc28283cf0976)) (q (w 0x21e1e680890776 0x21c1ae805d05c9 0x5ac06380c30952 0xb5c16d815102b2) (w 0xde416e83c3045a 0x2d2043c3d502ce 0x5941e8840301a2 0xf340438039000a))) (q (q (w 0x2241dd82db05ae 0x1341eb40398196 0x5ac05f84a8810f 0x100c0d0817e816f) (w 0xe40c6813b016e 0xeec04382d1029a 0xf5a01cc1670112 0xcc1c840298052)) (q (w 0x136a014c0290102 0x42c07d40b7845a 0x2560328094818f 0xfda067c2d1010d) (w 0xf5c068c24706d2 0xb5c1e183d3042e 0x1a416e8391078a 0x64c0ca805f00c6)))) (q (q (q (w 0x4b406783d50086 0x36e04483bb010e 0x12a2068c21701a1 0xeec0d1806500aa) (w 0x4e202ac0870112 0x12a400e80050342 0x1ac12c80b1015a 0xe41eb80d1078a)) (q (w 0x17c0ca80cf07aa 0xf0c16b83d30122 0x1541c8808705ba 0x36c04483bb0326) (w 0x7e00b801e803b 0x2d41e780f10031 0x6841e8813904ea 0x40425483b7000a))) (q (q (w 0x55c1eb805d003e 0xb5c1e683d3003a 0x21c01c82db0122 0x65406d80cf07aa) (w 0x7604483bb0326 0x96200fc5170991 0x15606d802f059e 0x15401f80e701f5)) (q (w 0xeec043801d0796 0xa6c02840558112 0x13241e68103079e 0xf4402a850101f2) (w 0x4ac09383d5018e 0x4bc1e9850f07ae 0x2241dd8087003a 0xcc1fb4055819e))))))))) (q (q (q (q (q (q (q (w 0xce160835506da 0xf3403e83910a0a 0x29c059803f00ee 0xf2c1eb850f00aa) (w 0x49c0ca80cf07aa 0x7409783d3030a 0x15604483bb010e 0xeec0d782530065)) (q (w 0x12a400283d50112 0x33c1e9850f07ae 0xb6c04340338722 0xd541608505079a) (w 0xf3c14d82eb06da 0xf5c28783d10066 0x15425480050346 0x49c097818507a6))) (q (q (w 0x21c04483bb003a 0x6200ec195019e 0x5e200cc2cb04ea 0x7404483bb0216) (w 0xeea019c0050952 0x7404380890a12 0x9d41e880338066 0x63202ac0cf07aa)) (q (w 0x2b604483bb003a 0x74063c03903a1 0x21c1e583bd00ce 0x37e05680890776) (w 0x1f401f810f0725 0x64406d80870796 0x12a400e80890776 0x44049808480fb)))) (q (q (q (w 0x1441378527053a 0x71c0ae8161067a 0x141416084b706b6 0x7140da807d079e) (w 0xf44056812701be 0xf241d980550066 0xf4c06783d5028a 0xeec043801d00c2)) (q (w 0xb6c1e640118112 0x143c04380110067 0x33c00e806107a6 0x4604380890776) (w 0xeec06a80cb0181 0xb6c1e680110112 0x4c064401d810e 0x96400e811d01fe))) (q (q (w 0x4ac096803f02a6 0x33404380390796 0x2241dd801101a6 0x3dc05481568027) (w 0x14600880870072 0x15618c805b0449 0x2c4030c11701fd 0x5c203ec4a9010e)) (q (w 0x96401e815701e6 0x334043803900fa 0x14400880d501a6 0x12a404483bb031e) (w 0xd5c01583c4810b 0x9bc12c833b00d2 0x34c04380a30162 0xae04483bb0022))))) (q (q (q (q (w 0x12a400980850039 0xec164802a8027 0xf4031806902ae 0xa1c201807d04b2) (w 0xe40c78051018a 0x12a406980cd010e 0xf3404483bb0022 0xa6415b402b84e6)) (q (w 0xd0c102828f0412 0x7a419f833b062e 0xa1401683c100da 0xac01f801d018a) (w 0xf0c282801304e6 0xb6c16882dd079a 0x33406580870796 0xeec25480d5079e))) (q (q (w 0x4e1e980110112 0x58c11680550179 0x14c1e683d506f2 0xf0c16d82d1008e) (w 0xe405882dd02ae 0xf4c25483bd010e 0xeec00880130306 0x2dc1e2401d8112)) (q (w 0x9041ae85190632 0xf5c02e82f505ca 0xde40b1822d0057 0xef40238041009e) (w 0x964009819507a6 0xeec25480d3003a 0xb441ea80110112 0x8340b8401d810e)))) (q (q (q (w 0x2d41e883270077 0x32c1e580a701e6 0x2241dd80d5019a 0x21c168826b0022) (w 0x22401583ba80a3 0x21c16883d5045a 0x14400e81568057 0x4c0c180870072)) (q (w 0x4404483bb0952 0x21c16e83c30066 0x21a009c08705ae 0x106419c401d85ae) (w 0xf341e183c103d2 0x74408182db05ba 0x141e880870072 0x14606780a30026))) (q (q (w 0xd7425d805b0a05 0xb741e181fb098a 0x143c20180af079a 0xf5402880e3033e) (w 0x2241dd80a3019e 0x141e88011010e 0x14600e83d30026 0xbac0f382130619)) (q (w 0xc641b782250446 0x13140af835d06be 0x13c1bc83890056 0xf441d983bf0082) (w 0xf340238013000a 0xb741e183d505b6 0x21c168850f07ae 0xf1410881308057)))))) (q (q (q (q (q (w 0xdbc05b822307ee 0x13141ae835f0632 0x96402983790712 0x143c20180b90056) (w 0x6540c3819f07ae 0xf4c00283d10022 0x13d40ab8047003a 0xf3400980890776)) (q (w 0xf0c16883d505b6 0x21c01c805105ba 0x2d406a80288057 0x32c04483bb07ae) (w 0x4c00283d10022 0x74c04382db079a 0x4c01c801d0056 0x60c0638012803b))) (q (q (w 0x4404483bb003a 0xeec1e5801d00ce 0x7600980870112 0xf4c28780ab0065) (w 0x32c04383d705ae 0x364009800507a2 0x4404483bb003a 0x46043805705be)) (q (w 0xe2c005800d06f5 0x3a009c38b000e 0x1274006800b000e 0x760668042801f) (w 0xa600680070119 0xae23481f308fd 0xb12019c2670371 0x1c1f64039864a)))) (q (q (q (w 0x10e246800b001a 0x2c006800704b9 0x6dc008404f8936 0x460e1801080a3) (w 0x80c0f481f3094d 0x4ec0bf4055840a 0xc9c07d4057817e 0x7640ed822680b7)) (q (w 0x21c0e0843280bb 0x29c07f404d809a 0x2c0144063821e 0x1c00682fa8053) (w 0x3417c40678016 0x1e24f800b000e 0x2e1c2822f08dd 0x93c005820b0719))) (q (q (w 0x5ac26a400b849a 0x119c025846c801b 0x121a036c465073a 0x122c1f584850142) (w 0x1f623184890742 0x11f423d821505d9 0x21e122843c810b 0x52033c3a500cd)) (q (w 0x112422583990596 0xec40448381089a 0x940a040938112 0x119a050c013037a) (w 0x11b41c283e70002 0x17424181e908d6 0x5f202ec3f1044a 0x99c0f740a98936))))) (q (q (q (q (w 0x5603d80148157 0x203dc48100f9 0x8c11e40018112 0x63413481dc8047) (w 0x145203ec50b0526 0xfe401280670536 0xfca056c00f000e 0x7f410d821f03c6)) (q (w 0x11dc02583aa815f 0xda025c4b1090a 0xd5400040378112 0x148419483190642) (w 0x112c1c0843d010e 0x10dc221844907c2 0xe1c04484450876 0x11fc01580348003))) (q (q (w 0x5ac01b402b88d2 0x6a40d581bc806b 0x6840cf81bc810f 0x7b41a684c4816b) (w 0x1034165829b069e 0x104c2088415081e 0x26c081810d09e2 0xdbc02e8084816f)) (q (w 0xcac18c832106aa 0x123a005c00b0652 0x11cc24a84910056 0x7f4266800b0057) (w 0x1d41c380590082 0x6c0418047005a 0x6040d1818702ae 0x8407d80dd0306)))) (q (q (q (w 0x26403c80a70a0e 0xb6c05b81d1032a 0x2e0b581450022 0x3ec06a80810359) (w 0x26404d8079014e 0x13da010c16b03a2 0x440104059814e 0x10fa005c11f0016)) (q (w 0x28402140018002 0x224000402182b2 0x85418780548003 0x12c105832900f6) (w 0xac036824d02ea 0x25c096818b00be 0x3f4016802f0062 0x4fc0ac8075019a))) (q (q (w 0xe1c03a81450002 0x1224024831c8003 0x125c23d83d5071e 0x4fc0108001096a) (w 0x2040b6838700ea 0x2c089823303a2 0x1e2000c01100f2 0x19a010c01107b6)) (q (w 0x941fc8013002a 0xae0188096802b 0x56404984010029 0x734040816d02ca) (w 0x49c066818c805f 0x95404484b7087e 0x124424782cb097a 0x10c24c84950926))))))) (q (q (q (q (q (q (w 0xbe0b28159005e 0x3f40c8806b0055 0x112a00ec0cd003a 0x6f400e802b8112) (w 0x840b281cd005e 0x4403c800b0002 0x35403e400185b6 0x10c100843e803b)) (q (w 0x5410080928043 0x56404480210102 0x2c1ed816d02ca 0xac00880790002) (w 0x1e41ed81cd04c6 0x98a000c0010022 0xcca00ec01d020e 0x8a416140218536))) (q (q (w 0x19c1f4802507f2 0x68c0cf81a10086 0x8a4010402f832a 0x1134223843f0732) (w 0x1d404484450876 0x6a40d580368043 0x65403a802f0042 0xccc041836a8043)) (q (w 0x12e424b8075075e 0x12cc256829b010e 0x654010847b0972 0x8a416582c28043) (w 0x1134224843f0732 0x654044802f0876 0x68406a8138805f 0x20403a802e8063)))) (q (q (q (w 0x144c01080310056 0x2c008807905b6 0x131402740018002 0x8b41758373097e) (w 0xfe400380130536 0x68400783e9004a 0xc1a005c195033e 0x4e27e819f0342)) (q (w 0x860448093087d 0x2aa000c0050001 0x5402140058076 0x74c0ac816503ca) (w 0x2d2015c107021a 0x43401580310016 0x540de400b8a26 0x6840ac816b0086))) (q (q (w 0x2c28d81d503ae 0xdcc11482aa8017 0x2b40de80250152 0xc427780070086) (w 0x74c022810d033e 0x144c005816d03ae 0x3a005c18100f2 0x13c400e8007098e)) (q (w 0x40c08381b1070e 0x5640b280c303ca 0x68c0e981d500fe 0x71416d85130016) (w 0x1e00880790002 0x41c0868165006d 0x5640b680208017 0xda007c11303ae))))) (q (q (q (q (w 0x3c00581d30352 0xd2005c107021a 0x146c0ea81d70356 0x1e4003800f0016) (w 0x2ea003c0010022 0x146c019400b8026 0x2e006800b022a 0x13f407580e300b5)) (q (w 0x27c08d834703aa 0x4400080070016 0xa2000c2dd05ae 0x69c0c54007819a) (w 0x361fe844e8017 0x232007c2dd08a1 0x460c8818f025a 0x4e06a812d0325))) (q (q (w 0x116422981ff089d 0x3540478192802b 0x414008401d8026 0x40406180068023) (w 0x294103400781fe 0x860378073002a 0xc8c10380710029 0x89c18f831b062a)) (q (w 0x7cc1de80218042 0x9611881e90516 0x56422d827d089d 0xef40b383830092) (w 0xbf40b4845f00c2 0x3e2014c4a908ae 0x5cc26584d70212 0x115401480068057)))) (q (q (q (w 0x1e2548089086a 0x8b422f81690055 0x12a40448435000e 0x1e0b3838305fa) (w 0x162014c2db07f9 0x7cc22c802b821e 0x12a40448435040e 0x7c0fa402f85fa)) (q (w 0x89c03780150122 0xc44189832309c2 0x85c11883bd005e 0x12a405382d708ba) (w 0x56044843505fa 0x132422c81f30041 0xef40148015005a 0x117422882170462))) (q (q (w 0xbf425480a705ae 0x562278089086a 0x7e0968189015d 0xbf4254801700c5) (w 0x1a402081fc8043 0xa401083e48053 0xb5c069801f02ae 0x10d417e84a9014e)) (q (w 0x27400a84530112 0xac17e84a9014e 0xbf42548089086a 0x132a00ac2fd05ba) (w 0x10d404a80650016 0x344229400b8112 0x117c0ca805f00d6 0xe6c230818d0326)))))) (q (q (q (q (q (w 0xb74005845105a2 0x3a005c089086a 0xc9411c400f842e 0x9540f9800f058a) (w 0x9c229829708b2 0x144c22b805f00d6 0x1174005812705b6 0x12a4044843501a6)) (q (w 0x9e200fc2fd002a 0x9541de800f0072 0x3e17e82db08ae 0x114c16e802306a1) (w 0x3ac06b8459001e 0x44230839b027a 0x24001801f00ee 0x1174005803f024e))) (q (q (w 0x115417e84a901a6 0xb5c0448435002a 0x85c012400385fa 0x7d422884590013) (w 0x115c005c51305ba 0x12a404484350166 0x1174118800305fa 0x2416d8456801f)) (q (w 0x10d400b84c908b2 0x117417e84a90112 0x2400e8458803f 0xf9401e82db08ae) (w 0x3c16e8451003e 0x22421a82d708ba 0x2600182fd0952 0xbf40ab82d7001d)))) (q (q (q (w 0x2c22e40098012 0xb6c22b8009025e 0x12a404484350462 0x22a004c00305fa) (w 0x4ac096808f09ae 0x10d4001801502ae 0x2e17e84a90112 0x117c002801908b5)) (q (w 0x334079819508b2 0x4400982d108c2 0xf9409680690326 0x117400580a30162) (w 0x242298003002a 0xb6c22b8089086a 0xbf416b82fd0952 0x1a40098028800b))) (q (q (w 0x149c08b845a8017 0x8b4112831f067a 0x115c006845f04aa 0x116416d82d10036) (w 0x5c02984c90706 0x114400583e50162 0x11c16b82dd08ba 0xc0048453000a)) (q (w 0xbf42548089086a 0x14bc15e4003889e 0x116c18f8209067a 0x3413e822509d6) (w 0x3d422c8255089e 0x8b4016805701aa 0x117c22e8049000e 0xb5c0a8845708a2))))) (q (w 0x10d416d82dd05a2 0xbf425483bd0112 0xc0b3838302b2 0xb44000400380a2) (w 0x3009a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1238465 : (runProg 5 (evenMask 217) (s1238465,get4 s1238465 0) p1238465).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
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
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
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
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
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
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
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
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h31 h55 h59 h61 h72 h79 h95 h97 h103 h112 h123 h126
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u47 := (R u63 (R u31 Z3246 31) 63)
  have u128 := (R u127 (R u123 Z3249 123) 127)
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s1238465 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u98 Z1943 98),Z4020,(R (R u1 Z18 1) u2 2)⟩,⟨(R u72 Z817 72),Z2680,Z4125,(R u72 Z817 72)⟩,⟨(R (R Z1181 u95 95) u119 119),Z3546,(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,⟨Z1447,Z3924,Z1447,Z1447⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z2191 u47 47) u59 59),Z4039,(R u65 Z232 65)⟩,⟨(R u82 (R Z916 u66 66) 82),Z2767,Z4148,(R u82 (R Z916 u66 66) 82)⟩,⟨Z1226,Z3733,Z1226,Z1226⟩,⟨Z1528,Z3951,Z1528,Z1528⟩⟩,⟨⟨(R u65 Z447 65),Z2329,Z4058,(R u65 Z447 65)⟩,⟨(R u82 Z1000 82),(R (R Z2934 u59 59) u61 61),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R u82 Z1329 82),Z3801,(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨(R u63 (R u31 Z1572 31) 63),(R (R Z3969 u79 79) u103 103),(R u63 (R u31 Z1572 31) 63),(R u63 (R u31 Z1572 31) 63)⟩⟩,⟨⟨Z622,(R u34 (R u18 Z2557 18) 34),(R Z4078 u126 126),Z622⟩,⟨(R u82 Z1103 82),(R (R Z3092 u59 59) u64 64),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z1412,Z3860,Z1412,Z1412⟩,⟨(R u98 Z1735 98),Z3985,(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z2011,Z4026,(R u65 Z28 65)⟩,⟨(R u18 (R u1 Z840 1) 18),Z2697,Z4131,(R u18 (R u1 Z840 1) 18)⟩,⟨(R u72 Z1211 72),Z3632,(R u72 Z1211 72),(R u72 Z1211 72)⟩,⟨Z1490,(R Z3931 u112 112),Z1490,Z1490⟩⟩,⟨⟨(R u72 Z287 72),Z2229,Z4043,(R u72 Z287 72)⟩,⟨Z949,(R Z2805 u126 126),Z4155,Z949⟩,⟨Z1256,Z3758,Z1256,Z1256⟩,⟨Z1538,Z3956,Z1538,Z1538⟩⟩,⟨⟨Z519,Z2345,Z4062,Z519⟩,⟨Z1021,Z2965,Z1021,Z1021⟩,⟨Z1344,Z3823,Z1344,Z1344⟩,⟨Z1644,(R Z3973 u79 79),Z1644,Z1644⟩⟩,⟨⟨Z663,(R u98 (R u82 Z2586 82) 98),(R (R Z4105 u103 103) u112 112),Z663⟩,⟨(R u82 Z1115 82),(R (R Z3198 u61 61) u64 64),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨Z1424,Z3866,Z1424,Z1424⟩,⟨Z1763,Z3996,Z1763,Z1763⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z2064,Z4030,(R u1 Z104 1)⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R Z2726 u55 55) u61 61),(R Z4136 u112 112),(R u82 (R u65 Z866 65) 82)⟩,⟨Z1215,Z3682,Z1215,Z1215⟩,⟨(R (R Z1497 u95 95) u125 125),(R Z3940 u79 79),(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩,⟨⟨(R u72 Z332 72),Z2276,Z4048,(R u72 Z332 72)⟩,⟨Z960,(R (R Z2883 u55 55) u64 64),Z4162,Z960⟩,⟨Z1280,Z3762,Z1280,Z1280⟩,⟨(R u63 (R u31 Z1557 31) 63),(R Z3960 u126 126),(R u63 (R u31 Z1557 31) 63),(R u63 (R u31 Z1557 31) 63)⟩⟩,⟨⟨Z542,(R (R Z2460 u47 47) u64 64),Z4068,Z542⟩,⟨Z1058,(R u127 (R u123 Z3051 123) 127),Z1058,Z1058⟩,⟨(R u123 Z1376 123),Z3830,(R u123 Z1376 123),(R u123 Z1376 123)⟩,⟨(R (R Z1654 u95 95) u128 128),(R Z3977 u79 79),(R (R Z1654 u95 95) u128 128),(R (R Z1654 u95 95) u128 128)⟩⟩,⟨⟨(R u31 Z738 31),(R (R Z2619 u55 55) u59 59),(R (R Z4113 u103 103) u126 126),(R u31 Z738 31)⟩,⟨(R u31 Z1140 31),Z3325,(R u31 Z1140 31),(R u31 Z1140 31)⟩,⟨Z1428,Z3875,Z1428,Z1428⟩,⟨Z1852,Z4008,Z1852,Z1852⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z2109,Z4034,(R u65 Z126 65)⟩,⟨(R u82 Z906 82),Z2753,(R (R Z4140 u112 112) u126 126),(R u82 Z906 82)⟩,⟨(R u72 Z1222 72),Z3716,(R u72 Z1222 72),(R u72 Z1222 72)⟩,⟨Z1516,Z3945,Z1516,Z1516⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z2302 u47 47) u61 61),(R Z4053 u103 103),(R u1 Z426 1)⟩,⟨Z970,(R (R Z2907 u119 119) u128 128),(R Z4167 u126 126),Z970⟩,⟨(R u18 Z1303 18),Z3784,(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨(R u63 (R u31 Z1566 31) 63),(R Z3964 u79 79),(R u63 (R u31 Z1566 31) 63),(R u63 (R u31 Z1566 31) 63)⟩⟩,⟨⟨(R Z560 u79 79),Z2513,Z4074,(R Z560 u79 79)⟩,⟨Z1069,(R u127 (R u123 Z3061 123) 127),Z1069,Z1069⟩,⟨Z1394,Z3837,Z1394,Z1394⟩,⟨(R u34 (R u1 Z1663 1) 34),Z3981,(R u34 (R u1 Z1663 1) 34),(R u34 (R u1 Z1663 1) 34)⟩⟩,⟨⟨Z784,Z2656,Z4121,Z784⟩,⟨(R Z1176 u95 95),Z3488,(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨Z1437,(R Z3919 u79 79),Z1437,Z1437⟩,⟨(R u34 Z1911 34),(R Z4016 u126 126),(R u34 Z1911 34),(R u34 Z1911 34)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z1982 u47 47) u55 55),(R Z4022 u103 103),(R u65 Z24 65)⟩,⟨(R u72 Z820 72),Z2691,Z4127,(R u72 Z820 72)⟩,⟨Z1182,Z3553,Z1182,Z1182⟩,⟨Z1478,Z3925,Z1478,Z1478⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z2193 u47 47) u59 59),Z4040,(R u65 Z233 65)⟩,⟨Z917,Z2768,Z4150,Z917⟩,⟨(R u72 Z1227 72),Z3735,(R u72 Z1227 72),(R u72 Z1227 72)⟩,⟨Z1529,(R Z3952 u112 112),Z1529,Z1529⟩⟩,⟨⟨(R u65 Z449 65),Z2332,Z4059,(R u65 Z449 65)⟩,⟨(R u82 Z1007 82),(R (R Z2935 u59 59) u61 61),(R u82 Z1007 82),(R u82 Z1007 82)⟩,⟨Z1337,Z3803,Z1337,Z1337⟩,⟨(R u63 (R u31 Z1573 31) 63),(R Z3970 u79 79),(R u63 (R u31 Z1573 31) 63),(R u63 (R u31 Z1573 31) 63)⟩⟩,⟨⟨Z650,(R u34 (R u18 Z2560 18) 34),Z4083,Z650⟩,⟨(R u82 Z1107 82),(R (R Z3093 u59 59) u64 64),(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨Z1413,Z3861,Z1413,Z1413⟩,⟨(R u98 Z1739 98),Z3986,(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z2019,Z4027,(R u65 Z29 65)⟩,⟨(R u82 (R u65 Z859 65) 82),Z2700,(R Z4132 u126 126),(R u82 (R u65 Z859 65) 82)⟩,⟨Z1212,Z3637,Z1212,Z1212⟩,⟨(R Z1494 u95 95),Z3933,(R Z1494 u95 95),(R Z1494 u95 95)⟩⟩,⟨⟨(R Z298 u66 66),Z2230,Z4045,(R Z298 u66 66)⟩,⟨Z950,Z2872,(R Z4157 u126 126),Z950⟩,⟨Z1262,Z3759,Z1262,Z1262⟩,⟨Z1540,Z3957,Z1540,Z1540⟩⟩,⟨⟨Z521,(R (R Z2456 u47 47) u64 64),Z4063,Z521⟩,⟨Z1023,Z2966,Z1023,Z1023⟩,⟨Z1369,Z3826,Z1369,Z1369⟩,⟨Z1646,(R Z3974 u79 79),Z1646,Z1646⟩⟩,⟨⟨Z664,Z2594,(R Z4109 u103 103),Z664⟩,⟨(R u82 Z1120 82),(R (R Z3199 u61 61) u64 64),(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨Z1425,Z3868,Z1425,Z1425⟩,⟨(R u34 Z1800 34),Z3997,(R u34 Z1800 34),(R u34 Z1800 34)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z2067,Z4031,(R u65 Z115 65)⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z2748 u119 119) u125 125),(R Z4137 u112 112),(R u18 (R Z900 u2 2) 18)⟩,⟨(R u72 Z1216 72),Z3683,(R u72 Z1216 72),(R u72 Z1216 72)⟩,⟨(R (R Z1499 u95 95) u125 125),Z3942,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩,⟨⟨(R u72 Z388 72),(R (R Z2297 u47 47) u61 61),(R Z4049 u126 126),(R u72 Z388 72)⟩,⟨Z961,(R (R Z2884 u55 55) u64 64),Z4163,Z961⟩,⟨Z1288,Z3763,Z1288,Z1288⟩,⟨(R u63 (R u31 Z1560 31) 63),(R Z3961 u79 79),(R u63 (R u31 Z1560 31) 63),(R u63 (R u31 Z1560 31) 63)⟩⟩,⟨⟨Z546,Z2488,Z4069,Z546⟩,⟨Z1063,(R u127 (R u123 Z3055 123) 127),Z1063,Z1063⟩,⟨(R u123 Z1382 123),Z3831,(R u123 Z1382 123),(R u123 Z1382 123)⟩,⟨(R (R Z1655 u95 95) u128 128),(R Z3978 u79 79),(R (R Z1655 u95 95) u128 128),(R (R Z1655 u95 95) u128 128)⟩⟩,⟨⟨(R u31 Z741 31),Z2647,(R Z4115 u112 112),(R u31 Z741 31)⟩,⟨Z1156,Z3328,Z1156,Z1156⟩,⟨Z1429,Z3876,Z1429,Z1429⟩,⟨Z1866,Z4010,Z1866,Z1866⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z2114 u97 97),Z4035,(R u65 Z128 65)⟩,⟨(R u82 Z907 82),Z2755,Z4142,(R u82 Z907 82)⟩,⟨Z1223,Z3718,Z1223,Z1223⟩,⟨Z1519,Z3946,Z1519,Z1519⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z2325 u111 111) u125 125),Z4054,(R u65 Z437 65)⟩,⟨(R u18 Z981 18),(R (R Z2909 u119 119) u128 128),(R u18 Z981 18),(R u18 Z981 18)⟩,⟨(R u82 Z1316 82),Z3786,(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨(R u63 (R u31 Z1568 31) 63),(R Z3965 u79 79),(R u63 (R u31 Z1568 31) 63),(R u63 (R u31 Z1568 31) 63)⟩⟩,⟨⟨(R Z561 u79 79),(R Z2537 u97 97),Z4075,(R Z561 u79 79)⟩,⟨Z1072,(R u127 (R u123 Z3062 123) 127),Z1072,Z1072⟩,⟨Z1404,Z3839,Z1404,Z1404⟩,⟨(R u34 (R u1 Z1668 1) 34),Z3982,(R u34 (R u1 Z1668 1) 34),(R u34 (R u1 Z1668 1) 34)⟩⟩,⟨⟨Z790,Z2664,Z4122,Z790⟩,⟨(R (R Z1177 u95 95) u119 119),Z3489,(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,⟨Z1438,Z3921,Z1438,Z1438⟩,⟨(R u34 Z1916 34),Z4017,(R u34 Z1916 34),(R u34 Z1916 34)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z1983 u47 47) u55 55),Z4023,(R u65 Z25 65)⟩,⟨(R u18 (R u1 Z833 1) 18),Z2692,Z4129,(R u18 (R u1 Z833 1) 18)⟩,⟨(R Z1203 u8 8),Z3559,(R Z1203 u8 8),(R Z1203 u8 8)⟩,⟨Z1479,(R Z3928 u103 103),Z1479,Z1479⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z2195 u47 47) u59 59),(R Z4041 u112 112),(R u65 Z237 65)⟩,⟨Z938,Z2783,(R Z4152 u126 126),Z938⟩,⟨(R u72 Z1228 72),Z3737,(R u72 Z1228 72),(R u72 Z1228 72)⟩,⟨Z1532,Z3954,Z1532,Z1532⟩⟩,⟨⟨(R u65 Z450 65),Z2333,Z4060,(R u65 Z450 65)⟩,⟨(R u82 Z1009 82),(R (R Z2938 u59 59) u61 61),(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨Z1341,Z3805,Z1341,Z1341⟩,⟨Z1606,(R Z3971 u79 79),Z1606,Z1606⟩⟩,⟨⟨Z652,(R u98 (R u82 Z2577 82) 98),(R Z4103 u103 103),Z652⟩,⟨(R u82 Z1109 82),(R (R Z3094 u59 59) u64 64),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z1421,Z3862,Z1421,Z1421⟩,⟨Z1752,Z3988,Z1752,Z1752⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z2028,Z4028,(R u65 Z31 65)⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R Z2721 u55 55) u61 61),(R Z4134 u112 112),(R u82 (R u65 Z862 65) 82)⟩,⟨Z1213,Z3641,Z1213,Z1213⟩,⟨(R (R Z1495 u95 95) u125 125),Z3936,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩⟩,⟨⟨Z300,Z2233,Z4046,Z300⟩,⟨Z951,(R (R Z2880 u55 55) u64 64),Z4160,Z951⟩,⟨Z1273,Z3760,Z1273,Z1273⟩,⟨(R Z1551 u126 126),Z3958,(R Z1551 u126 126),(R Z1551 u126 126)⟩⟩,⟨⟨Z522,(R (R Z2458 u47 47) u64 64),(R Z4064 u126 126),Z522⟩,⟨Z1051,Z2977,Z1051,Z1051⟩,⟨(R u123 Z1371 123),Z3828,(R u123 Z1371 123),(R u123 Z1371 123)⟩,⟨Z1649,(R Z3975 u79 79),Z1649,Z1649⟩⟩,⟨⟨(R Z666 u79 79),(R (R Z2615 u55 55) u59 59),(R Z4111 u103 103),(R Z666 u79 79)⟩,⟨Z1126,(R (R Z3200 u61 61) u64 64),Z1126,Z1126⟩,⟨Z1426,Z3873,Z1426,Z1426⟩,⟨(R u34 Z1810 34),(R Z4000 u112 112),(R u34 Z1810 34),(R u34 Z1810 34)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z2074,Z4032,(R u65 Z117 65)⟩,⟨(R u82 Z901 82),(R (R Z2750 u119 119) u125 125),(R Z4138 u112 112),(R u82 Z901 82)⟩,⟨Z1217,Z3684,Z1217,Z1217⟩,⟨Z1500,Z3943,Z1500,Z1500⟩⟩,⟨⟨(R u72 Z402 72),(R (R Z2299 u47 47) u61 61),Z4050,(R u72 Z402 72)⟩,⟨Z962,Z2897,Z4165,Z962⟩,⟨(R u18 Z1297 18),Z3765,(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨(R u63 (R u31 Z1562 31) 63),(R Z3962 u79 79),(R u63 (R u31 Z1562 31) 63),(R u63 (R u31 Z1562 31) 63)⟩⟩,⟨⟨Z554,Z2499,Z4072,Z554⟩,⟨Z1064,(R u127 (R u123 Z3056 123) 127),Z1064,Z1064⟩,⟨(R u123 Z1387 123),Z3833,(R u123 Z1387 123),(R u123 Z1387 123)⟩,⟨(R (R Z1656 u95 95) u128 128),(R Z3979 u79 79),(R (R Z1656 u95 95) u128 128),(R (R Z1656 u95 95) u128 128)⟩⟩,⟨⟨Z777,Z2652,Z4117,Z777⟩,⟨Z1158,Z3333,Z1158,Z1158⟩,⟨Z1432,Z3878,Z1432,Z1432⟩,⟨(R (R Z1900 u97 97) u103 103),Z4012,(R (R Z1900 u97 97) u103 103),(R (R Z1900 u97 97) u103 103)⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),(R u34 Z2119 34),Z4036,(R u1 Z212 1)⟩,⟨(R u82 Z910 82),Z2757,Z4144,(R u82 Z910 82)⟩,⟨(R u72 Z1224 72),Z3719,(R u72 Z1224 72),(R u72 Z1224 72)⟩,⟨Z1520,(R Z3949 u103 103),Z1520,Z1520⟩⟩,⟨⟨(R u65 Z443 65),(R (R Z2326 u111 111) u125 125),Z4055,(R u65 Z443 65)⟩,⟨(R u18 Z983 18),(R (R Z2910 u119 119) u128 128),(R u18 Z983 18),(R u18 Z983 18)⟩,⟨(R u82 Z1319 82),Z3789,(R u82 Z1319 82),(R u82 Z1319 82)⟩,⟨(R u63 (R u31 Z1569 31) 63),(R Z3966 u79 79),(R u63 (R u31 Z1569 31) 63),(R u63 (R u31 Z1569 31) 63)⟩⟩,⟨⟨(R Z563 u79 79),(R Z2538 u97 97),Z4076,(R Z563 u79 79)⟩,⟨Z1074,(R u127 (R u123 Z3063 123) 127),Z1074,Z1074⟩,⟨Z1407,Z3858,Z1407,Z1407⟩,⟨(R u34 (R u1 Z1669 1) 34),Z3983,(R u34 (R u1 Z1669 1) 34),(R u34 (R u1 Z1669 1) 34)⟩⟩,⟨⟨Z793,Z2665,(R Z4123 u126 126),Z793⟩,⟨(R (R Z1179 u95 95) u119 119),Z3496,(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩,⟨Z1444,Z3922,Z1444,Z1444⟩,⟨(R u98 Z1936 98),Z4018,(R u98 Z1936 98),(R u98 Z1936 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z1984 u47 47) u55 55),(R Z4025 u112 112),(R u65 Z26 65)⟩,⟨(R u18 (R u1 Z838 1) 18),Z2695,Z4130,(R u18 (R u1 Z838 1) 18)⟩,⟨Z1210,Z3560,Z1210,Z1210⟩,⟨Z1481,Z3929,Z1481,Z1481⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z2196 u47 47) u59 59),Z4042,(R u65 Z238 65)⟩,⟨Z948,(R Z2804 u126 126),Z4153,Z948⟩,⟨Z1235,Z3756,Z1235,Z1235⟩,⟨Z1534,Z3955,Z1534,Z1534⟩⟩,⟨⟨Z512,Z2339,Z4061,Z512⟩,⟨(R u82 Z1011 82),(R Z2963 u125 125),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨(R u31 Z1342 31),Z3806,(R u31 Z1342 31),(R u31 Z1342 31)⟩,⟨(R u31 Z1611 31),(R (R Z3972 u79 79) u112 112),(R u31 Z1611 31),(R u31 Z1611 31)⟩⟩,⟨⟨Z654,(R u98 (R u82 Z2583 82) 98),(R Z4104 u103 103),Z654⟩,⟨(R u82 Z1113 82),(R (R Z3096 u59 59) u64 64),(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨Z1423,Z3863,Z1423,Z1423⟩,⟨Z1754,(R Z3993 u103 103),Z1754,Z1754⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u72 Z2053 72),Z4029,(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R Z2722 u55 55) u61 61),(R Z4135 u112 112),(R u82 (R u65 Z864 65) 82)⟩,⟨(R u72 Z1214 72),Z3680,(R u72 Z1214 72),(R u72 Z1214 72)⟩,⟨(R (R Z1496 u95 95) u125 125),Z3938,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩⟩,⟨⟨(R u72 Z329 72),Z2242,Z4047,(R u72 Z329 72)⟩,⟨Z952,(R (R Z2881 u55 55) u64 64),(R Z4161 u126 126),Z952⟩,⟨Z1274,Z3761,Z1274,Z1274⟩,⟨(R Z1552 u126 126),Z3959,(R Z1552 u126 126),(R Z1552 u126 126)⟩⟩,⟨⟨Z541,(R (R Z2459 u47 47) u64 64),(R Z4067 u103 103),Z541⟩,⟨Z1053,Z2978,Z1053,Z1053⟩,⟨Z1375,Z3829,Z1375,Z1375⟩,⟨(R Z1653 u95 95),(R Z3976 u79 79),(R Z1653 u95 95),(R Z1653 u95 95)⟩⟩,⟨⟨(R u31 Z736 31),(R (R Z2616 u55 55) u59 59),(R Z4112 u103 103),(R u31 Z736 31)⟩,⟨Z1129,(R (R Z3201 u61 61) u64 64),Z1129,Z1129⟩,⟨Z1427,Z3874,Z1427,Z1427⟩,⟨(R u98 Z1837 98),Z4006,(R u98 Z1837 98),(R u98 Z1837 98)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z2076,(R Z4033 u126 126),(R u65 Z125 65)⟩,⟨(R u82 Z902 82),(R (R Z2752 u119 119) u125 125),(R Z4139 u112 112),(R u82 Z902 82)⟩,⟨(R u72 Z1218 72),Z3686,(R u72 Z1218 72),(R u72 Z1218 72)⟩,⟨Z1510,Z3944,Z1510,Z1510⟩⟩,⟨⟨(R u1 Z417 1),(R (R Z2300 u47 47) u61 61),Z4051,(R u1 Z417 1)⟩,⟨Z967,(R (R Z2906 u119 119) u128 128),(R Z4166 u126 126),Z967⟩,⟨(R u18 Z1299 18),Z3774,(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨(R u63 (R u31 Z1563 31) 63),(R Z3963 u79 79),(R u63 (R u31 Z1563 31) 63),(R u63 (R u31 Z1563 31) 63)⟩⟩,⟨⟨(R Z559 u79 79),Z2511,Z4073,(R Z559 u79 79)⟩,⟨Z1065,(R u127 (R u123 Z3057 123) 127),Z1065,Z1065⟩,⟨(R Z1388 u95 95),Z3835,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R (R Z1657 u95 95) u128 128),(R (R Z3980 u79 79) u126 126),(R (R Z1657 u95 95) u128 128),(R (R Z1657 u95 95) u128 128)⟩⟩,⟨⟨Z778,Z2655,Z4120,Z778⟩,⟨Z1167,Z3335,Z1167,Z1167⟩,⟨Z1433,Z3881,Z1433,Z1433⟩,⟨(R (R Z1901 u97 97) u103 103),Z4014,(R (R Z1901 u97 97) u103 103),(R (R Z1901 u97 97) u103 103)⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),(R u98 Z2148 98),(R Z4038 u103 103),(R u65 Z231 65)⟩,⟨(R u82 Z912 82),Z2762,Z4146,(R u82 Z912 82)⟩,⟨(R u72 Z1225 72),Z3721,(R u72 Z1225 72),(R u72 Z1225 72)⟩,⟨Z1527,Z3950,Z1527,Z1527⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z2328 u111 111) u125 125),(R Z4056 u112 112),(R u65 Z446 65)⟩,⟨(R u82 Z998 82),(R (R Z2933 u59 59) u61 61),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R u82 Z1325 82),Z3791,(R u82 Z1325 82),(R u82 Z1325 82)⟩,⟨(R u63 (R u31 Z1571 31) 63),(R Z3967 u79 79),(R u63 (R u31 Z1571 31) 63),(R u63 (R u31 Z1571 31) 63)⟩⟩,⟨⟨Z618,(R u34 (R u18 Z2551 18) 34),Z4077,Z618⟩,⟨(R u18 Z1087 18),Z3071,(R u18 Z1087 18),(R u18 Z1087 18)⟩,⟨Z1410,Z3859,Z1410,Z1410⟩,⟨(R u34 (R Z1729 u2 2) 34),Z3984,(R u34 (R Z1729 u2 2) 34),(R u34 (R Z1729 u2 2) 34)⟩⟩,⟨⟨Z815,Z2678,(R Z4124 u112 112),Z815⟩,⟨(R (R Z1180 u95 95) u119 119),Z3500,(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩,⟨Z1446,Z3923,Z1446,Z1446⟩,⟨(R u98 Z1937 98),Z4019,(R u98 Z1937 98),(R u98 Z1937 98)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1238465 ok1238465)
