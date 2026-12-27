import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s1337619 : Store4 := (node (node (node (node (node (lf 1138823) (lf 132505178579089) (lf 11677319198) (lf 1138823)) (node (lf 121508719763613) (lf 1612345848116297798) (lf 16108003440) (lf 121508719763613)) (node (lf 1433647) (lf 1108019114164240562) (lf 1433647) (lf 1433647)) (node (lf 136902151184565) (lf 3359055) (lf 136902151184565) (lf 136902151184565))) (node (node (lf 1138699) (lf 1540279456911376406) (lf 11678277678) (lf 1138699)) (node (lf 319523) (lf 9150666052578913616040) (lf 319523) (lf 319523)) (node (lf 97318524526737) (lf 16712130743) (lf 97318524526737) (lf 97318524526737)) (node (lf 450591) (lf 3441009) (lf 450591) (lf 450591))) (node (node (lf 1187857) (lf 119311441666201) (lf 136351119769646) (lf 1187857)) (node (lf 88858040197222780681601030) (lf 139104396091627) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12416622771) (lf 1121531563521802424) (lf 12416622771) (lf 12416622771)) (node (lf 56630687948871) (lf 3416479) (lf 56630687948871) (lf 56630687948871))) (node (node (lf 100615582834823) (lf 1585320401323098192) (lf 15704342606) (lf 100615582834823)) (node (lf 1400875) (lf 1657386792527724592) (lf 1400875) (lf 1400875)) (node (lf 1107986675685277862) (lf 16510730462) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 128656552321162) (lf 85772107743256) (lf 128656552321162) (lf 128656552321162)))) (node (node (node (lf 1335435) (lf 63227757764691) (lf 548894) (lf 1335435)) (node (lf 1318945) (lf 9076870068535266394278) (lf 133057014022256) (lf 1318945)) (node (lf 131403519221927) (lf 68727597867061) (lf 131403519221927) (lf 131403519221927)) (node (lf 106115557138589) (lf 3375457) (lf 106115557138589) (lf 106115557138589))) (node (node (lf 11476787339) (lf 9076798002144061571270) (lf 15704809578) (lf 11476787339)) (node (lf 1466531) (lf 130307900334251) (lf 1466531) (lf 1466531)) (node (lf 132504104607919) (lf 16577781943) (lf 132504104607919) (lf 132504104607919)) (node (lf 106115557105825) (lf 3473779) (lf 106115557105825) (lf 106115557105825))) (node (node (lf 7674638256168252833928) (lf 977398781112287384) (lf 12885426234) (lf 7674638256168252833928)) (node (lf 127005875364007) (lf 9298240007368016167084) (lf 127005875364007) (lf 127005875364007)) (node (lf 12685090997) (lf 1711436585663037532) (lf 12685090997) (lf 12685090997)) (node (lf 14564270279) (lf 9663922192) (lf 14564270279) (lf 14564270279))) (node (node (lf 963853893275631750) (lf 12986944727638820388896) (lf 126458199326806) (lf 963853893275631750)) (node (lf 129204361715851) (lf 1085498367919587504) (lf 129204361715851) (lf 129204361715851)) (node (lf 1515577) (lf 3383707) (lf 1515577) (lf 1515577)) (node (lf 14832771277) (lf 117657945423896) (lf 14832771277) (lf 14832771277)))) (node (node (node (lf 9597689991) (lf 1089988771796639890) (lf 827422) (lf 9597689991)) (node (lf 53328528793617) (lf 66528037642343) (lf 53328528793617) (lf 53328528793617)) (node (lf 1071953480082866342) (lf 139104664576181) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 139101174472861) (lf 3490145) (lf 139101174472861) (lf 139101174472861))) (node (node (lf 95117487743115) (lf 1777753) (lf 11677581358) (lf 95117487743115)) (node (lf 1482915) (lf 1071986469458493610) (lf 1482915) (lf 1482915)) (node (lf 132504104607889) (lf 1693419988130267224) (lf 132504104607889) (lf 132504104607889)) (node (lf 106115489988768) (lf 3449251) (lf 106115489988768) (lf 106115489988768))) (node (node (lf 12013723795) (lf 120960373571738) (lf 827450) (lf 12013723795)) (node (lf 2751782921) (lf 16175194347) (lf 2751782921) (lf 2751782921)) (node (lf 9002857885867424759956) (lf 139104664527069) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 15638077641) (lf 9664315408) (lf 15638077641) (lf 15638077641))) (node (node (lf 88520954929289) (lf 1089997568963535010) (lf 136353804124246) (lf 88520954929289)) (node (lf 12684992683) (lf 1666395641519816786) (lf 12684992683) (lf 12684992683)) (node (lf 106115288719541) (lf 3326245) (lf 106115288719541) (lf 106115288719541)) (node (lf 8707854109071898132620) (lf 10469228572) (lf 8707854109071898132620) (lf 8707854109071898132620)))) (node (node (node (lf 11208417415) (lf 16443449557) (lf 16107044894) (lf 11208417415)) (node (lf 106113677893785) (lf 136905372803273) (lf 106113677893785) (lf 106113677893785)) (node (lf 1450033) (lf 9298262528114529304756) (lf 1450033) (lf 1450033)) (node (lf 532511) (lf 3457383) (lf 532511) (lf 532511))) (node (node (lf 43432789811215) (lf 66526963769369) (lf 126455514972206) (lf 43432789811215)) (node (lf 1876141) (lf 68727060930667) (lf 1876141) (lf 1876141)) (node (lf 133602945163411) (lf 136905641238713) (lf 133602945163411) (lf 133602945163411)) (node (lf 1745101) (lf 3187075) (lf 1745101) (lf 1745101))) (node (node (lf 954862087519248530) (lf 16980353237) (lf 16107044922) (lf 954862087519248530)) (node (lf 12416589993) (lf 16040911023) (lf 12416589993) (lf 12416589993)) (node (lf 135802102669479) (lf 139104060407996) (lf 135802102669479) (lf 135802102669479)) (node (lf 1663051) (lf 131951059927056) (lf 1663051) (lf 1663051))) (node (node (lf 7969822190145161560200) (lf 1908965) (lf 16107044960) (lf 7969822190145161560200)) (node (lf 15906250925) (lf 1108019665061036242) (lf 15906250925) (lf 15906250925)) (node (lf 106115288719513) (lf 3211577) (lf 106115288719513) (lf 106115288719513)) (node (lf 62128917192783) (lf 10469769244) (lf 62128917192783) (lf 62128917192783))))) (node (node (node (node (lf 1204359) (lf 114912656949392) (lf 12214255646) (lf 1204359)) (node (lf 8117414157133615939732) (lf 1612345848116297766) (lf 16644874360) (lf 8117414157133615939732)) (node (lf 97318524510375) (lf 2007157) (lf 97318524510375) (lf 97318524510375)) (node (lf 106115288604825) (lf 3359063) (lf 106115288604825) (lf 106115288604825))) (node (node (lf 5033517067) (lf 119311441748119) (lf 475171) (lf 5033517067)) (node (lf 352291) (lf 1630362445917470794) (lf 352291) (lf 352291)) (node (lf 132503030849709) (lf 16577880295) (lf 132503030849709) (lf 132503030849709)) (node (lf 385055) (lf 3457393) (lf 385055) (lf 385055))) (node (node (lf 114909770817679) (lf 136903762043033) (lf 138550143057966) (lf 114909770817679)) (node (lf 100617059377319) (lf 132507057873069) (lf 100617059377319) (lf 100617059377319)) (node (lf 12685058227) (lf 1121531562716496056) (lf 12685058227) (lf 12685058227)) (node (lf 117661167575174) (lf 3506557) (lf 117661167575174) (lf 117661167575174))) (node (node (lf 118209782161559) (lf 1585320401323098144) (lf 16107044942) (lf 118209782161559)) (node (lf 90067113590792198824411146) (lf 1657386792259289136) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1107986675685277846) (lf 3350935) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 7315497035) (lf 10200793112) (lf 7315497035) (lf 7315497035)))) (node (node (node (lf 1335443) (lf 16309215443) (lf 639006) (lf 1335443)) (node (lf 18144022470673) (lf 9076870068535266164902) (lf 136355548954736) (lf 18144022470673)) (node (lf 131403384971431) (lf 139104933028083) (lf 131403384971431) (lf 131403384971431)) (node (lf 139101174472885) (lf 3408225) (lf 139101174472885) (lf 139101174472885))) (node (node (lf 13624270987) (lf 9076798002144061571222) (lf 16107462768) (lf 13624270987)) (node (lf 1859747) (lf 1071986469458690250) (lf 1859747) (lf 1859747)) (node (lf 106114751766673) (lf 16577650871) (lf 106114751766673) (lf 106114751766673)) (node (lf 869298094524989600) (lf 3375481) (lf 869298094524989600) (lf 869298094524989600))) (node (node (lf 10134659219) (lf 122060556353738) (lf 639034) (lf 10134659219)) (node (lf 127005338427527) (lf 8855504637150434525356) (lf 127005338427527) (lf 127005338427527)) (node (lf 16443187381) (lf 1711436585663037500) (lf 16443187381) (lf 16443187381)) (node (lf 15638012103) (lf 10939924496) (lf 15638012103) (lf 15638012103))) (node (node (lf 1253401) (lf 1859683) (lf 128657222615126) (lf 1253401)) (node (lf 1053936882281627786) (lf 1085498367919390896) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 66524279119897) (lf 3522841) (lf 66524279119897) (lf 66524279119897)) (node (lf 15906513101) (lf 10201333784) (lf 15906513101) (lf 15906513101)))) (node (node (node (lf 10134610055) (lf 14564368595) (lf 1875998) (lf 10134610055)) (node (lf 53328528777241) (lf 66527500754985) (lf 53328528777241) (lf 53328528777241)) (node (lf 1071953480082866318) (lf 139104933028021) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 1135011022027194524) (lf 3514795) (lf 1135011022027194524) (lf 1135011022027194524))) (node (node (lf 95118293082253) (lf 66526963769431) (lf 117659421818926) (lf 95118293082253)) (node (lf 1417385) (lf 1062978719843958954) (lf 1417385) (lf 1417385)) (node (lf 1466419) (lf 1693419988130267192) (lf 1466419) (lf 1466419)) (node (lf 106115221553312) (lf 3473785) (lf 106115221553312) (lf 106115221553312))) (node (node (lf 14161207443) (lf 122059885199514) (lf 1876026) (lf 14161207443)) (node (lf 3825606697) (lf 16175194287) (lf 3825606697) (lf 3825606697)) (node (lf 101717107957927) (lf 139104597410012) (lf 101717107957927) (lf 101717107957927)) (node (lf 15638143177) (lf 117657408552976) (lf 15638143177) (lf 15638143177))) (node (node (lf 119307817394327) (lf 1089999767986790562) (lf 138552827412566) (lf 119307817394327)) (node (lf 11611234445) (lf 1666395641519816754) (lf 11611234445) (lf 11611234445)) (node (lf 101717107974297) (lf 3211559) (lf 101717107974297) (lf 101717107974297)) (node (lf 1504246261309063182) (lf 10940022812) (lf 1504246261309063182) (lf 1504246261309063182)))) (node (node (node (lf 13355901063) (lf 16443482325) (lf 16241279006) (lf 13355901063)) (node (lf 106113677893777) (lf 136905372803241) (lf 106113677893777) (lf 106113677893777)) (node (lf 62125695639569) (lf 9298276040562678857908) (lf 62125695639569) (lf 62125695639569)) (node (lf 483383) (lf 3359083) (lf 483383) (lf 483383))) (node (node (lf 96216999387275) (lf 136903762043093) (lf 128654538260526) (lf 96216999387275)) (node (lf 1876149) (lf 62129722712109) (lf 1876149) (lf 1876149)) (node (lf 1089970077883973778) (lf 136904835801273) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 125358554317000) (lf 3219847) (lf 125358554317000) (lf 125358554317000))) (node (node (lf 1237015) (lf 16980353229) (lf 16241279034) (lf 1237015)) (node (lf 15637815465) (lf 1974385) (lf 15637815465) (lf 15637815465)) (node (lf 100617327796375) (lf 2023663) (lf 100617327796375) (lf 100617327796375)) (node (lf 15772262603) (lf 133050571571216) (lf 15772262603) (lf 15772262603))) (node (node (lf 10537361555) (lf 1941733) (lf 16241279072) (lf 10537361555)) (node (lf 12684992653) (lf 1108019665061036210) (lf 12684992653) (lf 12684992653)) (node (lf 136902151184567) (lf 3547567) (lf 136902151184567) (lf 136902151184567)) (node (lf 53331750412305) (lf 136349911810076) (lf 53331750412305) (lf 53331750412305))))) (node (node (node (node (lf 1335431) (lf 131955422724240) (lf 475166) (lf 1335431)) (node (lf 8117414155484147122316) (lf 1612345848116068390) (lf 16913309820) (lf 8117414155484147122316)) (node (lf 97318524510351) (lf 68727597867123) (lf 97318524510351) (lf 97318524510351)) (node (lf 1548349) (lf 3408215) (lf 1548349) (lf 1548349))) (node (node (lf 11476770955) (lf 122610110881943) (lf 1335354) (lf 11476770955)) (node (lf 1368227) (lf 1630362445917470762) (lf 1368227) (lf 1368227)) (node (lf 106114751783081) (lf 16577880279) (lf 106114751783081) (lf 106114751783081)) (node (lf 106115557171377) (lf 3506545) (lf 106115557171377) (lf 106115557171377))) (node (node (lf 7674638247921714299016) (lf 136903762026649) (lf 12214288438) (lf 7674638247921714299016)) (node (lf 127005875314855) (lf 139104396091597) (lf 127005875314855) (lf 127005875314855)) (node (lf 12148170901) (lf 1121530463204868280) (lf 12148170901) (lf 12148170901)) (node (lf 126457260597382) (lf 3383707) (lf 126457260597382) (lf 126457260597382))) (node (node (lf 118209782145171) (lf 1585320401323032608) (lf 16912449614) (lf 118209782145171)) (node (lf 96218878664843) (lf 132507057856721) (lf 96218878664843) (lf 96218878664843)) (node (lf 1107986675685179542) (lf 3482023) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 14027432139) (lf 10939990040) (lf 14027432139) (lf 14027432139)))) (node (node (node (lf 89070240874630) (lf 133605092909203) (lf 14362001438) (lf 89070240874630)) (node (lf 53328528793629) (lf 9076870067985174806694) (lf 138554572243056) (lf 53328528793629)) (node (lf 131403384938639) (lf 136905641320661) (lf 131403384938639) (lf 131403384938639)) (node (lf 106115557073053) (lf 3440993) (lf 106115557073053) (lf 106115557073053))) (node (node (lf 13624369291) (lf 9076770979996205891734) (lf 16912769148) (lf 13624369291)) (node (lf 10773348927599370633250) (lf 1071986469458690218) (lf 10773348927599370633250) (lf 10773348927599370633250)) (node (lf 132504104607917) (lf 9150697582724241866934) (lf 132504104607917) (lf 132504104607917)) (node (lf 106115490054320) (lf 3408249) (lf 106115490054320) (lf 106115490054320))) (node (node (lf 12013707411) (lf 122060556353690) (lf 14362001466) (lf 12013707411)) (node (lf 8486285992611741450374) (lf 9298226494919463764140) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12685058197) (lf 1711436585662906428) (lf 12685058197) (lf 12685058197)) (node (lf 13490512009) (lf 95667175669776) (lf 13490512009) (lf 13490512009))) (node (node (lf 84628054252200188107210760) (lf 63229100089443) (lf 131955757547606) (lf 84628054252200188107210760)) (node (lf 1417261) (lf 1085498367650955440) (lf 1417261) (lf 1417261)) (node (lf 66524279021593) (lf 3178789) (lf 66524279021593) (lf 66524279021593)) (node (lf 15906611405) (lf 15369175064) (lf 15906611405) (lf 15906611405)))) (node (node (node (lf 11208351879) (lf 14295916693) (lf 15435874334) (lf 11208351879)) (node (lf 53328528777233) (lf 136905372803303) (lf 53328528777233) (lf 53328528777233)) (node (lf 1071953480082833550) (lf 9298276040563618513076) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 532539) (lf 3359079) (lf 532539) (lf 532539))) (node (node (lf 918828891648401546) (lf 53332287348761) (lf 11677728814) (lf 918828891648401546)) (node (lf 1482921) (lf 1071985919098699946) (lf 1482921) (lf 1482921)) (node (lf 100617462112403) (lf 1693419988130136120) (lf 100617462112403) (lf 100617462112403)) (node (lf 11953940565911115726914) (lf 3506553) (lf 11953940565911115726914) (lf 11953940565911115726914))) (node (node (lf 14161436819) (lf 1810525) (lf 15435874362) (lf 14161436819)) (node (lf 11879653543) (lf 16040943847) (lf 11879653543) (lf 11879653543)) (node (lf 101717107957911) (lf 139104597409980) (lf 101717107957911) (lf 101717107957911)) (node (lf 14564270217) (lf 9664462864) (lf 14564270217) (lf 14564270217))) (node (node (lf 7969822190145161576596) (lf 893029) (lf 15435874400) (lf 7969822190145161576596)) (node (lf 15906218155) (lf 1666395090623021106) (lf 15906218155) (lf 15906218155)) (node (lf 136901614297269) (lf 3162411) (lf 136901614297269) (lf 136901614297269)) (node (lf 1504246261309030414) (lf 10469457948) (lf 1504246261309030414) (lf 1504246261309030414)))) (node (node (node (lf 900812294115631238) (lf 16443416725) (lf 16643981342) (lf 900812294115631238)) (node (lf 106113677861009) (lf 8855486620552901755048) (lf 106113677861009) (lf 106113677861009)) (node (lf 91880723694654925561987088) (lf 16712130803) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 483375) (lf 3375473) (lf 483375) (lf 483375))) (node (node (lf 96216999387271) (lf 119311441764505) (lf 131953073193006) (lf 96216999387271)) (node (lf 1026919682631073954) (lf 68727060930637) (lf 1026919682631073954) (lf 1026919682631073954)) (node (lf 4094074931) (lf 1121531563521933528) (lf 4094074931) (lf 4094074931)) (node (lf 1630279) (lf 3375485) (lf 1630279) (lf 1630279))) (node (node (lf 47830836387863) (lf 16980353181) (lf 16643981370) (lf 47830836387863)) (node (lf 15637749897) (lf 1657386792527921232) (lf 15637749897) (lf 15637749897)) (node (lf 135801968320663) (lf 2023647) (lf 135801968320663) (lf 135801968320663)) (node (lf 129206375243915) (lf 136349106503696) (lf 129206375243915) (lf 129206375243915))) (node (node (lf 10537361547) (lf 2007269) (lf 16643981408) (lf 10537361547)) (node (lf 15906349229) (lf 1108019665060905138) (lf 15906349229) (lf 15906349229)) (node (lf 136901614297257) (lf 3195205) (lf 136901614297257) (lf 136901614297257)) (node (lf 62127843434513) (lf 286750) (lf 62127843434513) (lf 62127843434513))))) (node (node (node (node (lf 1204363) (lf 1728595) (lf 12885426206) (lf 1204363)) (node (lf 2080563215) (lf 1612345298024710182) (lf 136355146301546) (lf 2080563215)) (node (lf 97318524477583) (lf 68727597867093) (lf 97318524477583) (lf 97318524477583)) (node (lf 68723570860061) (lf 3473751) (lf 68723570860061) (lf 68723570860061))) (node (node (lf 10403045515) (lf 119311441649815) (lf 1335392) (lf 10403045515)) (node (lf 1400995) (lf 1630361895557480490) (lf 1400995) (lf 1400995)) (node (lf 106114751783057) (lf 16577880247) (lf 106114751783057) (lf 106114751783057)) (node (lf 106115557171361) (lf 3359091) (lf 106115557171361) (lf 106115557171361))) (node (node (lf 7674638256168252850316) (lf 136903761928345) (lf 105565330604086) (lf 7674638256168252850316)) (node (lf 100617059360903) (lf 139104396091565) (lf 100617059360903) (lf 100617059360903)) (node (lf 16443154611) (lf 2072701) (lf 16443154611) (lf 16443154611)) (node (lf 4899528713) (lf 85771570872336) (lf 4899528713) (lf 4899528713))) (node (node (lf 118209782145159) (lf 1585320401054597152) (lf 14362083414) (lf 118209782145159)) (node (lf 129204361732267) (lf 132506789224625) (lf 129204361732267) (lf 129204361732267)) (node (lf 1107986125593821334) (lf 3514795) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 15906480331) (lf 10201022488) (lf 15906480331) (lf 15906480331)))) (node (node (node (lf 4765048839) (lf 16309182611) (lf 786462) (lf 4765048839)) (node (lf 53328528793625) (lf 1908841) (lf 138555109113976) (lf 53328528793625)) (node (lf 792729753094504590) (lf 136905641320629) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 139101174472877) (lf 3473761) (lf 139101174472877) (lf 139101174472877))) (node (node (lf 13624500363) (lf 9076798002144061472918) (lf 11677417518) (lf 13624500363)) (node (lf 1417379) (lf 8781713157805590528170) (lf 1417379) (lf 1417379)) (node (lf 132504104607913) (lf 2039929) (lf 132504104607913) (lf 132504104607913)) (node (lf 106115490054304) (lf 3424633) (lf 106115490054304) (lf 106115490054304))) (node (node (lf 10403111059) (lf 122060556288154) (lf 786490) (lf 10403111059)) (node (lf 3288670247) (lf 9298240007367613317292) (lf 3288670247) (lf 3288670247)) (node (lf 16443220149) (lf 1711436585126035516) (lf 16443220149) (lf 16443220149)) (node (lf 14564335817) (lf 9664151568) (lf 14564335817) (lf 14564335817))) (node (node (lf 88520954929301) (lf 1053968771944571042) (lf 133055269191766) (lf 88520954929301)) (node (lf 11879686315) (lf 1085497268139327664) (lf 11879686315) (lf 11879686315)) (node (lf 94298575369917379513745432) (lf 3195173) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 15906480269) (lf 136349643374616) (lf 15906480269) (lf 15906480269)))) (node (node (node (lf 13355835527) (lf 14832836821) (lf 15704342558) (lf 13355835527)) (node (lf 53328528744465) (lf 136904835915945) (lf 53328528744465) (lf 53328528744465)) (node (lf 1071952929991475342) (lf 9150688575524852891828) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 532535) (lf 3408231) (lf 532535) (lf 532535))) (node (node (lf 1171471) (lf 66526426882073) (lf 15369355310) (lf 1171471)) (node (lf 1482925) (lf 1941613) (lf 1482925) (lf 1482925)) (node (lf 133602945179827) (lf 1693419987324829752) (lf 133602945179827) (lf 133602945179827)) (node (lf 1745097) (lf 3539321) (lf 1745097) (lf 1745097))) (node (node (lf 99516339658901) (lf 68725987057693) (lf 15704342586) (lf 99516339658901)) (node (lf 15637749927) (lf 16040943791) (lf 15637749927) (lf 15637749927)) (node (lf 101717107859607) (lf 139104597278908) (lf 101717107859607) (lf 101717107859607)) (node (lf 15638012041) (lf 15369109520) (lf 15638012041) (lf 15638012041))) (node (node (lf 7969822186296669536392) (lf 1876195) (lf 15704342624) (lf 7969822186296669536392)) (node (lf 12685025453) (lf 134706483585203) (lf 12685025453) (lf 12685025453)) (node (lf 106115288719529) (lf 3211569) (lf 106115288719529) (lf 106115288719529)) (node (lf 1712209) (lf 117658213859356) (lf 1712209) (lf 1712209)))) (node (node (node (lf 900812294652502150) (lf 1540279456911474710) (lf 16912449566) (lf 900812294652502150)) (node (lf 88521156264080) (lf 9150634525732254580904) (lf 88521156264080) (lf 88521156264080)) (node (lf 106114751783085) (lf 16712130775) (lf 106114751783085) (lf 106114751783085)) (node (lf 483359) (lf 3408241) (lf 483359) (lf 483359))) (node (node (lf 79174434898054) (lf 136903762043081) (lf 133052584837166) (lf 79174434898054)) (node (lf 1368103) (lf 68727060930605) (lf 1368103) (lf 1368103)) (node (lf 7852204085) (lf 1121531563521933496) (lf 7852204085) (lf 7852204085)) (node (lf 56630151028807) (lf 3391869) (lf 56630151028807) (lf 56630151028807))) (node (node (lf 100615582834835) (lf 1827031) (lf 16912449594) (lf 100615582834835)) (node (lf 8560118009301034123400) (lf 1657386792527921200) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 828762948696850582) (lf 1958111) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 15772246155) (lf 138548129792016) (lf 15772246155) (lf 15772246155))) (node (node (lf 121506840682645) (lf 57731273482311) (lf 16912449632) (lf 121506840682645)) (node (lf 8707709976289488486540) (lf 1099011914909499570) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 106115288703129) (lf 3342661) (lf 106115288703129) (lf 106115288703129)) (node (lf 62128917192721) (lf 1335326) (lf 62128917192721) (lf 62128917192721))))))
set_option maxRecDepth 65536 in
private def p1337619 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe52248c1cf0375 0xec41d74493878a 0xebc1d883a0892b 0x90612081ba8743) (w 0xebe1d783b10719 0x125e19a83b184ce 0xeaa24cc2910661 0xd941cc449b8926)) (q (w 0x12760f284908733 0x6ea24fc3c50739 0x31c0b241f183e2 0x25c13344a180c2) (w 0x68420344a383fe 0x52c18d4447888e 0xe5624f83948637 0x127e07880f506a9))) (q (q (w 0x12961df83c10715 0xda41de44a784ca 0x101c0c8841e877b 0x12a61c983908323) (w 0x1012097c12f0365 0x1f400644ab8336 0x3203dc42500f6 0x109c00644ad885a)) (q (w 0x1096212800c884f 0x6bc0d980f70325 0x6d41b1837e895f 0x8f4120436386e2) (w 0x9060648110847b 0xdc610583250451 0xe0a1bfc32b02c5 0x67c2034383878a)))) (q (q (q (w 0x39408944b1832a 0x12d608f81b08967 0x96c0dd44b7831e 0x12ee1c183888973) (w 0x9921dfc3c1077d 0x2f21b3c3670722 0x10b422183c1823e 0x494221442d890a)) (q (w 0xc9c1b0442d885a 0x12160cb84028887 0xf0225ec30b0681 0x4a40d643c1824a) (w 0xe061e28380897f 0x130e0fa84c18712 0x8841428399070d 0x2940548160898b))) (q (q (w 0x13260a18160898f 0x132e26383c10212 0x1006200819f085d 0x68e0d1819d0809) (w 0x13241e0442f8802 0xa2a1e0c4c70192 0xa12263c0c905b2 0x105420c84c98522)) (q (w 0x13341ca82e2899b 0xe5620a84190522 0x105a210c4210019 0x162266c41b04da) (w 0xe5420e4059828a 0x9dc13e82f8872b 0x33605280cc899f 0xbac17481d1053d))))) (q (q (q (q (w 0x30c092811489a3 0x9e413e833e89a7 0xd961b283a289ab 0xe8e21982330881) (w 0xe9a219c3c50735 0x135e1ce83c5878a 0xb321d3c3bd074d 0xefc1d642cd84f6)) (q (w 0xef6182841c875b 0x136617983c50755 0xa921dec3bd083d 0xe7a1b4c3690736) (w 0x3bc075439b877e 0x2ac13b827081df 0x9a41d78336873f 0xc9c194827084d3))) (q (q (w 0x96612c84b884e3 0x44a25cc1290831 0xd5207bc0f101ee 0x86c1ac44db8606) (w 0x137e15c82e089bb 0x43a016c02d03c1 0xf9400644e181e2 0x6cc0a481b087cb)) (q (w 0xb6416b826e89c7 0xd8e1b180ac89cb 0x70a137c27704dd 0x7fc13341c98392) (w 0xe4e1c983a489cf 0x58a25ec31d0979 0xb412544e9826a 0x12ec133402d849a)))) (q (q (q (w 0x2640d7424d8442 0x8e41d8833689d7 0x7a276c2910763 0x4602480470022) (w 0xad2023c3930721 0x35406641df83be 0x8b60e2822c856b 0xa44140849b066d)) (q (w 0xe460e282288503 0x8aa1c9c3a30869 0xe441d1c2290036 0x58c00c80cc8723) (w 0x14c0b1449b82c2 0xb741cd834889df 0x13c604482668737 0xd4a279c17b02c9))) (q (q (w 0x35c14e43538616 0xd26181834881af 0x98611084bb04c1 0x99a198c3af0661) (w 0xc8c1b044c38986 0x13de05f828289eb 0x16227cc17b0681 0x2ac137404d809a)) (q (w 0x4ee054813a80b3 0xc62137c27d062d 0x2ac139431784fa 0x3ae05380ea84e7) (w 0xc6a18ac27d0629 0x9ec165427d84fa 0xa7613c829c8597 0xb3a150c2790541)))))) (q (q (q (q (q (w 0x9ec16442cf84f6 0xa7e13c829e8593 0x3ba18cc329098d 0x2ac13840ef814e) (w 0xc6e05584e484e3 0x38a050c0a10181 0x6941e040c18146 0xf061ad84ca81c7)) (q (w 0x2b21b6c36d0159 0xdf40da40ad86de 0xdae1bd836a836b 0x2b21b7c3b906e9) (w 0xeec0da40ad8776 0x296052800c836b 0x32058c0b10019 0x29c00640ab8156))) (q (q (w 0x2a6054800c814f 0x32057c0af0019 0x10ac006437587fe 0xdf61f9800c86f7) (w 0x321dcc4290019 0x1405e400d8796 0x2600480bc800b 0x9ca005c00b0179)) (q (w 0x9dc18d40bd84ee 0x38e19480e284e7 0x2a218dc1a50781 0x6c21ddc009000a) (w 0x1421043c1831a 0xe5a1e5c0090016 0xca41b04397877e 0xafc15e836287e7)))) (q (q (q (w 0xafe15c82dc857b 0xba21b1c4370795 0xbb21e5c2eb03a2 0xc4417d41318262) (w 0x10860c4800887ff 0x10a61a684a504c5 0xa2216ac2d506c1 0x6b2215c28d0396)) (q (w 0x12941a7443782f6 0x95c0c38265069f 0x8fc11d81ba894b 0x91c12281ba898f) (w 0x85c0f48490848f 0xc4c0ba833e83d3 0xdb41b780c08923 0xf0c0fb83668997))) (q (q (w 0x13ee023826489cb 0x79e0f681e70495 0x131a12dc25b06a5 0x79e105825f03ce) (w 0x96a15fc1f9057d 0xa720f3c4c703ce 0x11c170425b81b6 0x98a1a9c26505c3)) (q (w 0x5ec0d743af875e 0x834032822a89fb 0xd261df8348841b 0x13fe16e804704cd) (w 0xb8a198c33104cd 0x7fc2738501808e 0x141609981608a07 0x98a283c3130681))))) (q (q (q (q (w 0x139a1a7c257069e 0x10a2170c1ff05c2 0x9ac141442984ae 0xaf2284c2fb017e) (w 0xd0a15ec309060e 0xe040fa43078642 0x86410982f883eb 0x142e01e81148427)) (q (w 0x45a286c14306ad 0xcb2077c11501de 0x7ca196c05905fe 0x5fc0d744c18982) (w 0x4ac1e0417f8312 0xf060c481ae8257 0x12406e81d70021 0x12604a83f08023))) (q (q (w 0x143e02880130151 0x48e059812309a1 0x2a20f2c1e50405 0x82c180420380a2) (w 0xbe40a383008a23 0xb4c08945138416 0x145e06481648a2b 0x146605380a5022d)) (q (w 0xdb2241c4d50905 0x72c117436d86de 0x7b4159436f83a6 0xa320edc1db049e) (w 0xd2a159c015002e 0xae41a543ad875a 0x14760a1813a8a37 0xb8a28fc1f907a1)))) (q (q (q (w 0x7e427f41fd83fa 0x7e4260826689ff 0xb4416182ac8983 0x148610582f8855b) (w 0x45a0f9c1f903e5 0x12291c2d701d2 0xeea292c125023e 0x3aa293c125023e)) (q (w 0x6b4088852981e2 0x1092295c16106b6 0x14b62298009000a 0x442255c4ab0805) (w 0x2400280a7014a 0x14c620980088a5f 0xdd2299c4130009 0x1112298c5330a62))) (q (q (w 0x14b20d0c1a1033e 0x68425544458016 0x14ba299c1790a5b 0x664242452f8016) (w 0x2c2984447888e 0x136419944858826 0xeb61d6833289b3 0xc0c1de82fb0835)) (q (w 0x14cc258840485f7 0xae414883ac8a63 0x14c40cc8448875b 0x442298c5330962) (w 0x7ac166453385a6 0xcd20f5c2e905da 0x10ac0e142cd875e 0x9be26e826e875f))))))) (q (q (q (q (q (q (w 0xb1c091c2d30245 0x9be137831489bb 0xc560fd81ff08c5 0x99a27dc4fb05c5) (w 0xfd2273c4e70a3e 0xa7a28fc3e70126 0x7ec261436f86de 0x25c0ff84ec8a6b)) (q (w 0x7c610281f08a6f 0xf6a102c3690711 0xcb21b4c3df060a 0x25c17043238646) (w 0x6408a432d8472 0x80c1af83db8026 0xf7e1ae816502c2 0x35a156c0e70559))) (q (q (w 0x14e619f834103a6 0x8640db80d70685 0x44210cc539062e 0x3e61af80f501f2) (w 0xb7a18bc1f904c9 0x97404f453b8522 0x111e0c0844684bb 0x7a419e83450642)) (q (w 0x972172c41305ca 0x65c20381af0262 0x100c2238345048e 0x4c618984130642) (w 0xa6c255817d060d 0xb14172813082fb 0xd6c0a4835506ae 0x4c6189833d068a)))) (q (q (q (w 0x104c0a4825906ad 0x12aa0cbc2990626 0x4c40cb83410642 0x4c60be84850626) (w 0x10bc258818b097d 0xa6c19d848502fb 0x5f2098c131080a 0x5f620284ab02e2)) (q (w 0xfc40c1809307c5 0x5240c8818f090a 0x101c1a381b30362 0x8cc1a1841c8307) (w 0x129c1a641978462 0x14c403a424784ae 0x117411b83e680eb 0x14b4195840c84b3))) (q (q (w 0x8d411b847c84bb 0x67c1f1819f04ba 0x974190852c84bb 0xa660bd830684bb) (w 0xb16119823707d5 0xb141f7823508f9 0x119c11c83e8858b 0x103c11c83e285cb)) (q (w 0x5dc0d9433b883a 0x15409d433d824a 0x145202ac14705ee 0xb9e0e8829d05ce) (w 0xb9616282e508e1 0xd2a17bc14702c1 0x67c19d4345874e 0x14c06380688677))))) (q (q (q (q (w 0xd1e02a816302c2 0xe4611481cb0721 0xe9e1d483990505 0x13340b082f1017e) (w 0x81c10580550836 0xb5c16c84150722 0xd8412f828f0606 0x103c11a840d04be)) (q (w 0xcec0bd84f90532 0x9740cf823107c6 0xa0a12ec4b10a5a 0x13840c942f1872e) (w 0x149c0d6433b8352 0x51c09d830b0676 0x63c0d6433b82b6 0x4ec0058391823e))) (q (q (w 0x13ea1cbc1470616 0x46409383c903fe 0xea625f81ad0832 0x12fa014c0290221) (w 0x4ea098c131031e 0xfa60b2816100a2 0xfae1f480c30909 0x10ba1f7c2d706c1)) (q (w 0xa6420e425d84ba 0x7420681d70466 0x1d403c806100c6 0x47c0938485029a) (w 0x14c40d781b3024a 0x8ba03cc231081e 0x8cc206832b04be 0x75c0e68299083a)))) (q (q (q (w 0x1e40388231081e 0x12ac0ca8407085e 0x10320a6c25d033e 0xc84195841d0466) (w 0x30c063801c845f 0x14c4038814d02ca 0x103c1178079013a 0x9740ca8407085e)) (q (w 0x103200ec19f0956 0x13e420e8233045a 0x1340db8215043a 0x58c03b80c9018e) (w 0x136117823102ca 0x3f41a684e505d5 0x53c20f819304ae 0xb4c25f8131030a))) (q (q (w 0x1c618183f10252 0x12141c88247083d 0x1de1818185029e 0x95c2428313083d) (w 0x1dc0d683a9023e 0x6b41858192829b 0x2d4059812507d6 0x1c420c81ff029a)) (q (w 0x65c20e828f09f2 0x134031840d0466 0xf241f8822f003a 0x1e4044809d0132) (w 0x9742988231081e 0x6540cf84070956 0x624242401d885e 0xa408a404d831a)))))) (q (q (q (q (q (w 0xd60f780348053 0x144203cc31d0601 0x72c1a1414d864a 0x9320cbc31f0452) (w 0xb6427a41b78382 0x85613b827083df 0xdc206bc27901ad 0xc84248421d84be)) (q (w 0x5fe04c817e8453 0x144a106c32b0419 0x2c1dd422d864a 0x91e19084f8845f) (w 0x65a12ec0b909b9 0x135429c4197847e 0x9c613a82bc847f 0x48a038c33900e1))) (q (q (w 0x114c22241238172 0xaf6294810e84eb 0x9e407e852f06c5 0x10d218fc2ed05d6) (w 0xbbc00883cd03f6 0xd8c21880fb01fa 0x14c40bb831f05a6 0x6740d981b109c6)) (q (w 0x98a008c1f70a5a 0x3ee1da82570952 0x3aa0c3c187069d 0x740c342ef81ea) (w 0x44401482ee830f 0xce60b881ac85df 0xd0e209804d0a5e 0x26c1e481fb0815)))) (q (q (q (w 0x44044818707e2 0x10bc16982eb056e 0x460cf841f03ee 0xd8e0bb81710a5d) (w 0x460cf8011081d 0x5f417780c30a5d 0xbac00882c70582 0x67c217841305a6)) (q (w 0x4625881f70a5a 0x14bc0d6814302c5 0x10dc268437186c6 0x44c05c80f501ee) (w 0xb4c08a80c909a6 0x4ec00180cc8753 0x9e413d82e8819b 0x6c402182ea84f3))) (q (q (w 0xa407880f5007e 0x125a1ddc0c90222 0x54c044840f05f6 0x3f402c82ef0362) (w 0x74268825d0586 0xd8c0b4841d0022 0x10bc0bb841305a6 0xeec0cf852d0962)) (q (w 0x104c16983630752 0x14b4258842f033e 0xab417784d082a7 0xb4c194821502b2) (w 0x12a4133840e855b 0xa3c19b83b505f7 0x3d40d882e90112 0x54c063811101e2))))) (q (q (q (q (w 0x5a420e8011003a 0x5dc1698363055a 0x12c4217819f0826 0x90409141538a5a) (w 0x90616980fd01e2 0xb4c06480c309a1 0xa401f8114855b 0x57c193851c8777)) (q (w 0xe001801302ca 0xab408a80430776 0xeee169841305d6 0xef41a582fb0785) (w 0xf7c1b083270836 0xa417782c1083e 0x2241698011003a 0x6b41dd82b7030a))) (q (q (w 0x12c421781530366 0x103a17dc19f0a5a 0xfc40be841f094a 0xbec06183430a5e) (w 0x22412083bb056e 0x14b40a981b3035a 0x67c20984b10022 0xaba0a9c42f05a6)) (q (w 0xa0c12284cd093a 0xe7c03b828f048e 0xfc404f82e9082a 0x3c405f80c90086) (w 0x2cc1d4818d01fa 0xb4c20983eb07d2 0x124c0d68321085e 0x67c20782670712)))) (q (q (q (w 0x6cc0448011003a 0x12c4296815302f6 0xdd4032840c80ef 0x102c26680e90382) (w 0x10c14282830226 0xa5405f809f082a 0x58400c8073051e 0x6241b88247067e)) (q (w 0x2d405b814f0286 0x99c1c4849300ee 0x104c008801d081e 0xc8421782d3033e) (w 0x5ec0d98089035a 0x66258852d02a6 0x107c1f88187081d 0x4c415b80fd0686))) (q (q (w 0x67c17682eb0536 0x2240d6842f05a6 0x14b40a9817b0366 0x70420540778962) (w 0x2fc1218285081a 0x91c0218111013e 0x105403883a901e2 0xa6c14a804d090a)) (q (w 0xe2424982d3051e 0x6b403b840f04ce 0x4400e819f085e 0x54c0bd81b30112) (w 0x107a038c4b10a5a 0xadc181830b0696 0x582098c2e9067e 0x10540a781430a12)))))))) (q (q (q (q (q (q (q (w 0x4c4147829500e2 0xe241c58493077e 0x1dc00c840f04ce 0x6cc0d68089030a) (w 0xb4c0a9817b0642 0x67c00884b1085e 0xdd2008c52d003a 0x584001801980a2)) (q (w 0x1c608a802902ca 0xfc403bc429081d 0x8fc18180c3009a 0xc8421780710192) (w 0x2240d681850022 0x12c4296817b0366 0xc2c20f819f003a 0x6b403880c9047e))) (q (q (w 0x67c21784b102f6 0x4c629683210022 0x54e19080c9047d 0x12120bec2b90549) (w 0x30c0a78219031e 0x10bc03881530192 0x12c40bd84370906 0xcbc008819f0262)) (q (w 0x94a038c52d0642 0x88c034413180aa 0x91c17c8073030f 0xdd4013802b0262) (w 0xc02881430276 0x9cc086816502c2 0x5ec1af8321033e 0xf62086c42f0a5a)))) (q (q (q (w 0x4c613384e7062a 0x4ec000818705f1 0x1440a180f101d6 0x54c0398161021e) (w 0x6cc21b8321048e 0xb240f8413b82f6 0xc3404d8081032e 0x3c4012802f0616)) (q (w 0x43c1f4833b00aa 0x5ec24181b302c2 0x10dc0a7832f0642 0x53410c402f80ca) (w 0x30c0ad84850722 0x1940338375005e 0xcbc190848306be 0x4ec0a7819f05b2))) (q (q (w 0x43421782d704e6 0x44038817b0366 0xd1a017c52d086e 0x133414c807900e6) (w 0x56c1428287051e 0x14b40bd8321017e 0x8841c38399085e 0x740cf840d00b6)) (q (w 0xcec28d819080ab 0xefc02a816100a2 0x10340e08221070a 0x16c09d8303005e) (w 0xc842418195003a 0x10640868185065e 0x105c16c841504e6 0x67c217840b05ae))))) (q (q (q (q (w 0x14b421b817b0366 0x107a017c01100e2 0x1341cb83f100ee 0x58c0a980c30606) (w 0x224217802f02ca 0x10dc0d98483030a 0x4400e819f02f6 0xbe2968321065e)) (q (w 0x156190815302c9 0xa82017c02f0961 0x103a038c2890856 0xcdc1da84a90946) (w 0x106420e83e3051e 0x5c01e83190792 0x39c05e8139014e 0x5dc038827706c6))) (q (q (w 0x5940b381690a62 0xbc008801d033e 0x44429683290962 0x1de16c81150052) (w 0x95404482cd081d 0xae420f83590362 0xcd41d58433054a 0x12c400e82fd0606)) (q (w 0x67c20e80110832 0x9ac05e8417005e 0x1c407380f101ea 0x5a40bb8171090a) (w 0x80c053816100a6 0xa407080770026 0xca416c81150222 0xbc008852d033e)))) (q (q (q (w 0x143c0b040778962 0x39c1b1808182ca 0x44408a827700b2 0x20408a410d8052) (w 0x14dc20740818052 0x106420e83e3082a 0x440cf803d0792 0x14c40b480a7005e)) (q (w 0x59c0298300814f 0x45404080a70272 0x1dc08680290222 0x6d2029c52d0962) (w 0x10341b9821f0412 0x3440e380650142 0x16c009806d06ea 0x14b40cd801d033a))) (q (q (w 0x3c0cf84110812 0x4cc26d82f2801f 0x6c4044800f02ce 0xa940f182b9083e) (w 0x10cc1e28283054e 0xeac1b583830926 0xa441408337076e 0x105420d84cd082e)) (q (w 0x67c20c841d07c6 0xbc008852d003a 0x3d429881690962 0xa403b80e701e2) (w 0x14c08880e1022a 0x67c0bb8171090a 0x62007c4b10a5a 0x3c0b281610026)))))) (q (q (q (q (q (w 0xa408a852d033e 0x660fc84c2801f 0x102c20780538382 0x22420c8415081a) (w 0x4400e819f0366 0x45401b80770962 0x1b6296800f0656 0x127c219817d083d)) (q (w 0x133420b826f0756 0x39c07880f5066e 0x107420a84850522 0x4400e819f0832) (w 0x5dc0b880e1005e 0x3c193806d02d2 0x1dc258852d0222 0x1b60fc81b6801f))) (q (q (w 0x27c27f82b90321 0x103a040c089081e 0x47417140a183f2 0xe3c056836506ee) (w 0x99c0b6816b0576 0x103c1f184ed09fe 0x740ce83c9013a 0xa4420883fd032a)) (q (w 0x29e0cf80a10112 0x1ac056837902dd 0xcdc040811b027e 0x125420f835503fa) (w 0xaec15c830306ca 0xcc41c7838d056e 0x74207813109fe 0x10441fe819b032a)))) (q (q (q (w 0x2240cf840b0832 0x12c405080a70082 0x3c20582d7082e 0x1064017841d0522) (w 0x67c03b84150022 0x107c15f840e8083 0x12141d9818f06ca 0x138c0b48177066e)) (q (w 0xa4402081b30362 0x107420a84170816 0x1dc00782d70832 0x44296801d033e) (w 0x3fa007c4b1005e 0x134019841701ce 0x24c20f83f10572 0x128c13383c90306))) (q (q (w 0x28416e82b7081e 0xecc1b28195003a 0x107414883b50952 0x10540088419005e) (w 0x121429883e30192 0x3c06184b102e2 0xcdc205819f0a5a 0xbc20e8291003a)) (q (w 0x32420a80110832 0x6cc0cf852d001e 0x5a40d940338962 0x1212019c4b10066) (w 0x107c1c881ad0316 0x6fc069816904e2 0x125426482e3066e 0xe3c1c6849306ca))))) (q (q (q (q (w 0x99c19884ff0712 0x22406180bf003a 0x107414883fd0812 0x3c0648415005e) (w 0x106401980a10a5a 0x103c0cf84b10022 0x3e217819f0816 0x7fc25881270791)) (q (w 0x103c217800f033e 0xca428b4011833e 0x51c11f8394805f 0x4640b28163017e) (w 0x5c4017801105b6 0x3c092811f090a 0x14b421784b1033e 0x70418c84148067))) (q (q (w 0x13c40d74041837a 0xe940a1806b8952 0xa4405f82e302be 0xcc190841d072a) (w 0x7401784150382 0x5c400882db0232 0x10bc092811f090a 0x12c4296819f001e)) (q (w 0x18403e83748067 0x13402b808300be 0x25c12a83f107c6 0x9341308089012a) (w 0x49c1e4852d003a 0x12c4092811f090a 0x16c0cf800f085e 0xb8c03583a4809b)))) (q (q (q (w 0x10420a828f01c6 0x74019804d0382 0x5c420980110232 0x10bc092811f090a) (w 0x12c4296819f001e 0x4240ee82ae8067 0xe7c0b084170206 0xc3c0a384c70572)) (q (w 0x8a419f8299083e 0xc6420a8291083a 0xd9415b82e3051e 0x128c04b838f05c2) (w 0x194031837507c6 0x4408c801d00ce 0x5c409383c90826 0x10bc092811f090a))) (q (q (w 0xcac258819f001e 0xcfc20e40418a5a 0x76a026c28f0522 0x1d411e825f00fa) (w 0x22404a83e307e2 0xa0c13384a3099a 0xe741d284930952 0xe7c1ba804d05c6)) (q (w 0x51405f80c70206 0x105409b8147026a 0x74017837f02ca 0xf2420980110232) (w 0x47c2428171024e 0x67c007842f024a 0x136296832b0962 0x58429181370179))))))) (q (q (q (q (q (q (w 0x105416c80c90512 0xa3c14c841d0522 0x14d41b2803705c6 0x89c2518097071e) (w 0x1041ba83e3037a 0x134033806500c6 0x74019840d0656 0x49c1e480110232)) (q (w 0x49408f848502e2 0x14b40cf800f085e 0x67c205840f0962 0x2400585188023) (w 0x7608f81250a4a 0x11ca019c3af0519 0x12c2020c46f060a 0x3c21780110972))) (q (q (w 0xadc1a7400f833e 0x13600784048023 0x63429580c304e9 0x15e00781a70312) (w 0xa3c0fb825504d1 0x3cc17482eb010a 0xd8c0ab853305de 0x10dc25f845d02d2)) (q (w 0xb4c094827900ae 0x12c028804f000e 0x19422682350112 0x15e007805f07ce) (w 0xd8c0ab80e70a65 0x186169812904f2 0x63413a803f09a5 0x15c03084bf0312)))) (q (q (q (w 0x4a416983db0136 0x117a02bc00f000e 0x3c15b82c1069e 0x3240db845480cf) (w 0x7dc02181150896 0x1ae04482d3001e 0xc7c1a7818b08bd 0x30c0ab84bf030a)) (q (w 0xbac15b8101001e 0x12fa03ac2d30252 0xbbc0308067030a 0x27c03582eb00ea) (w 0x113c11a805707ea 0x113404482d30252 0x17c02d806507ce 0x90202bc52d001e))) (q (q (w 0x6c40d0836302f6 0xb4c09482790366 0x55c014842480c3 0x4a416983db001e) (w 0xe240e081f480cb 0x95c0318265089a 0xfd4044844f013e 0x3242258455001e)) (q (w 0x117c29981f70086 0x3c40c6831f006e 0x2dc05983a90722 0x4a41698101001e) (w 0x18402b8065097e 0x75c00f406b809a 0x6ec11d824680eb 0x1140e88201053e))))) (q (q (q (q (w 0x3a401281eb00ea 0x1a404f803b0226 0x32406183db04f2 0x9609482d30052) (w 0x117415682330021 0x18c039844d0682 0xfd422f844f004a 0x9d40a781890316)) (q (w 0x109401480c302ba 0xf6c0448279001e 0x12fc0c2812905a6 0x134030805700ca) (w 0xec2008c52d00d6 0x9fc102402583f6 0x15e0fd853504ce 0x884032c1c10895))) (q (q (w 0x113c119834e80d7 0x1174156844d056e 0xc8419583f508be 0x9d41b881890316) (w 0x224169812904f2 0x30c008804d00c2 0x1de0c2800f0a5a 0x91c12180650899)) (q (w 0xefc142834d0606 0x9941c4838b0926 0x115405f844f04ae 0x27c0fb800f0192) (w 0xba41fa8043051e 0x3f40c6831f08be 0x2dc1d483910482 0x3c25f818500ee)))) (q (q (q (w 0x22416981290202 0x14b4061804d00c2 0x96402e84c480cb 0x1de00783e70382) (w 0x1dc226825f06dd 0x1de0078455051e 0x1dc1768043013d 0x2fc169800f0896)) (q (w 0xc241b640778a62 0xa4c02b84970182 0xfc01281fb0042 0xdc22884230896) (w 0x113c11c800f079e 0xb0c22b80770136 0x48c22e845f056e 0xf9c07683a904ba))) (q (q (w 0x14c41b1817b02b2 0x32422a806502d2 0x40400780c3018e 0x224169812904f2) (w 0x14b4008804d00c2 0x113c03382ea8043 0x26c021825907ea 0x3ac01f844d013a)) (q (w 0x61407880030656 0x22400784bf02ca 0xb4c01481150a66 0x4429680210252) (w 0x113a02bc04d00c2 0xa3c02183cf004a 0xf9c07a82e905d6 0x15c0b4853106c6)))))) (q (q (q (q (q (w 0x9e4007845d0896 0x14b402680610112 0xb4c01081150a66 0xc8427940258252) (w 0x442968021004a 0x86031837e8023 0x9611c82570599 0xd2a008c011085d)) (q (w 0x15e15c826d05e2 0x14004800b0155 0x2c052406184ee 0x1234182848880cb) (w 0xbcc26b82de80cf 0x78203bc26d0522 0x4940d6407d8372 0x20e14883328103))) (q (q (w 0xe8a04ac3250a41 0x137a04bc3250416 0x4c0b24047808e 0x31c08b40a1802a) (w 0xc141488056814f 0x2ae064816080af 0xf92056c34505e5 0x141f680090016)) (q (w 0x4d40b040c187da 0x34e007827481a3 0x3ce18e830b067d 0x113207ac2790a5d) (w 0x1761f3840500ba 0x6ba006c0090019 0x74c10e40ff8316 0x5ec0b041038396)))) (q (q (q (w 0x2ae1ae80aa821b 0x3e2089c1990099 0xacc0e140f98192 0x1e208bc42b051a) (w 0xd8203cc13909de 0x6041a0411b85a6 0x50425f411d861e 0xb4417541238286)) (q (w 0xf6c10141318582 0x32401781610052 0x4fe0a483548277 0x4fa0a0c2ad0a65) (w 0xa41ef413f8296 0x3cc0e9825a828b 0x74c1a0414b897a 0xc841148313053a))) (q (q (w 0xc9c09b83fe82af 0x50c0a4816082b3 0x57606183e88293 0x128201ac0350109) (w 0x844128408586ba 0xf440fc83d882bf 0x8cc245416b862a 0x5b6132826303fe)) (q (w 0xcfc10b81d30491 0x2940b0416f8682 0x5f60028009014b 0x60e0fc8501062d) (w 0x320c3c0c507d1 0x5f2006c0050016 0x2920bec35d045e 0x4dc01040a58152))))) (q (q (q (q (w 0xd7408b417382e6 0xae4231411786be 0x2c1bd419188c2 0xcfa0cac009000a) (w 0x20c22e4197861e 0xf1a041c45508b2 0x5f2048c08d0122 0x1241e4400b8016)) (q (w 0x7f422c40498122 0x22e04583f88123 0xf820b7c16f06ad 0xfc2046c08f011a) (w 0x23604683e30126 0x1172049c4810329 0x5d4283417d8472 0x361eb800c832b))) (q (q (w 0xb920bec17d07cd 0x95c1fd419984be 0x5dc097419b891e 0x676241822e825f) (w 0xb20cfc32905a9 0xb613e81b90436 0x1082095c09b0255 0x3c22e41a1831a)) (q (w 0x2d41948186834f 0x240028064830f 0x116429b83ce800b 0x722032c45d08aa) (w 0x6aa0dac01b044e 0x13a20d0c0990342 0x8641f4405f80be 0xfa20d5c32109aa)))) (q (q (q (w 0xa22066c49b019a 0x31619480c501b6 0x36e1f382350899 0x252032c06507cd) (w 0x92016c20b005a 0x116c22e83f5060a 0x147c00783e708be 0x37403a4025801e)) (q (w 0x25e12f809680eb 0xa06ec3210219 0xb6409d4003802a 0x4361af8144802b) (w 0x132a09dc27909a1 0x135410c40a38146 0x561948014828b 0x6ee22c82e1079d))) (q (q (w 0x3fa0dfc2910a05 0x3c22740ff82e2 0x71e12c844c8387 0x11620e4c17701a5) (w 0x49421741cb801e 0x2d40ae842e83a3 0x141405641d782ee 0xc1415c826d017e)) (q (w 0xe8424c405780ae 0xae41c980ad8a76 0x110421d8439060a 0x494216843f087a) (w 0x4420edc0b50232 0x30c075c02901d6 0x76c1ad80b3085e 0x75e0d181d70652))))))))) (q (q (q (q (q (q (q (w 0x64c001809b007d 0x30c16b81150052 0x6b405980b5085e 0xe0e881d702ee) (w 0xf740b681ff008d 0x11c4247848b090e 0xc14056404788fa 0x11e423b84750572)) (q (w 0x1162056c47f08f6 0x6ec22b845f0572 0xb94056800f0167 0x2b609381190112) (w 0x6b409381190165 0x95c0ff839a8167 0xfdc1e982b90522 0x11cc236846b08d2))) (q (q (w 0x49c05982330082 0x10bc22784eb035a 0x6b404480ad001e 0x2641624041885e) (w 0x11c15c819b05c2 0x123c245848707ba 0x49c020847d08e2 0x10bc04481ad0232)) (q (w 0x5a400780648083 0x5e40b48024808f 0x70c0bc80470136 0x1c2020c041008f) (w 0x1c619480c905b2 0x10bc00180bd0082 0xf3c0df844e8007 0x106007845908aa)))) (q (q (q (w 0x2b62268233089d 0x224059c00f0082 0x49c0d381ad0232 0xfcc2178047035a) (w 0xe217800305ae 0x12641d5838300d5 0x115402e8237060a 0x113422f845b08b2)) (q (w 0xd3a023c45d07ce 0x113c1fa82330572 0x115c226845f08b2 0xc14214406b801e) (w 0x116c22783f50466 0x614007844d08be 0x3c023416d8112 0x11e0d3816d0132))) (q (q (w 0xca40b6c2d906c1 0xe001842f008e 0x960078025089d 0x34a001c0110005) (w 0x11e08f812502e2 0x1840718171035d 0x47c092807104ee 0xf54045840e80c3)) (q (w 0x1840d380b30092 0x92045c119024e 0x22c0d9816902f2 0x6bc0c480d2804b) (w 0x47c0928025008e 0x6cc0c681c8808f 0x9402384e30362 0x3d2012c003085e))))) (q (q (q (q (w 0x100409482d309c6 0x3c40a04047825e 0x4b40d8840101fa 0xc01280470172) (w 0x49c02040038346 0x100409380b2804b 0x69c0d180890232 0x68c001840103de)) (q (w 0xcdc07d83f48083 0x115403282910136 0x22422f8459089e 0x196172800f08ba) (w 0x192045c2d70885 0x1040d6816902f2 0x19627f844a8083 0x116422f82b9089e))) (q (q (w 0x71c148800f08ae 0x3c22e845908aa 0x68c200808b0112 0x1ac22e40b38006) (w 0x6140598099001e 0x68c200808b0082 0x10040f780890006 0x192020c0030346)) (q (w 0x1ae04584570572 0x113c035808f0099 0x117420084550522 0x71c1f3845908be) (w 0x1ae0d18003001e 0x4440bb80f104e9 0xb6400a84e30362 0x3c03580610192)))) (q (q (q (w 0x18602081a30802 0x110a035c18d0969 0x6cc0d780bb0636 0x49408f80d302f2) (w 0x10403081790366 0x10600181a30802 0x68c20082d30885 0x582001c0030082)) (q (w 0xe74099849309ee 0x9b415c82df00ee 0x34a020c291060a 0x1152030c11f024a) (w 0x116c22c84570082 0x464195800f08be 0x1152020c1a70006 0x116c22c845700ae))) (q (q (w 0x15e0c2832b001e 0x69a03bc00f08bd 0xc0d6807700ae 0x8c05140418082) (w 0xa8c152853b019e 0x124c21983650506 0x13641d583b3027a 0x9b41d680ed0106)) (q (w 0x9d418282910572 0x1164228845708aa 0x404007845f08b6 0x5dc0b88169085e) (w 0x192011c1a70082 0x106044844f02fa 0xd2c02bc3030129 0x18402081b280cb)))))) (q (q (q (q (q (w 0x117c22b82b90522 0x164116842f001e 0xd9a020c0030046 0x113c1e1825703fe) (w 0x6141fa8065079e 0x6b40d08089013a 0x31c06180a90366 0x5cc0b2813900c2)) (q (w 0x10bc02080630042 0x114c22f84570572 0x164001832b001e 0x3c22a40418046) (w 0xb40e5804100c3 0x69c01180590006 0x68c1f784008047 0xe01180030656))) (q (q (w 0x6b2011c0b502b9 0x52016c18d023e 0x1c416c8177018a 0xc0cf80bd085e) (w 0x1960bb81868083 0x10ba03bc20b0495 0xe001804103de 0x1060bb81250029)) (q (w 0xf02001c0110005 0x5dc011408382e2 0x25614884fe8117 0x3aa04cc18b0671) (w 0x494061802306b6 0x27429a83ce8047 0x704036805d010e 0x113422a844f0896)))) (q (q (q (w 0x72c044800f009a 0x21e056845c809b 0x8a026c04d001e 0xcf4069402382ee) (w 0x3fc21780a3896e 0x92026c003009a 0x7e422540258232 0x9d41c8816909da)) (q (w 0xf9c22e8455089e 0x2a40bc83908153 0x1174012809904ea 0x10bc0458003001e) (w 0x72c044804d0656 0x7e402b83308153 0x1154227844b0522 0x2a402c800f08ba))) (q (q (w 0xcac21783ef0112 0x28a02bc1cb009a 0xc217805701fe 0x2fc1d382f480af) (w 0x8ac0b28133040e 0xa4403181790042 0x115422b83e704da 0x8e4007832b08b6)) (q (w 0xcac1f780570462 0x69c0e1842f009a 0x149c06f822e8147 0x7141c88103039a) (w 0x133c115815502b6 0x82c0a68097043a 0x28c10681590656 0x13419583ef00b2))))) (q (q (q (q (w 0x15c1188003085e 0x10c0f2404d8396 0xb0409882ab0796 0x11c1cf84d30046) (w 0x9e404c84430a5e 0x40409482d304ba 0xe001804d085e 0xc194816d085d)) (q (w 0x8e07481de8007 0x22021c1470a19 0xbf2004c01d0966 0x32c285404d8646) (w 0x11840c882a480af 0x3640a5409788ca 0x4e00980a68147 0x472053c1370339))) (q (q (w 0xbdc1a040a9863a 0x39c05e40ad82ea 0x48402b81110066 0x2f4146403385b2) (w 0x4003806880af 0x7e0ea801e8167 0x1a2011c39f0045 0xca414640138026)) (q (w 0x3160078448817f 0x12f2065c4bb0441 0xd9415f40cf83ce 0x8c41478263071e) (w 0x13206cc341067e 0x13617f82fd042a 0x652062c1130189 0x7408a40df8642)))) (q (q (q (w 0x5dc040401d86be 0x3a60c081968103 0x112075c1d30539 0xb3203ac07505ce) (w 0x5a40bc808902fa 0x3b60078391096e 0x940be8021010d 0x51c010c00f0156)) (q (w 0x4fc04c8089097e 0x3c076827501fe 0x9541aa83030102 0x5dc08640ed86b2) (w 0x2a078c1250186 0x3d61af852f034a 0x3c40c7818b01a5 0x3c407a40ed81da))) (q (q (w 0x3d613d818f0316 0x24c006832d0181 0x464094812702f2 0x2e1af852f0016) (w 0xadc006c16b06a5 0x26409381190112 0x3b407a84bf01fe 0xd740b0804304aa)) (q (w 0x3d425f81cb02e2 0xd2049c17101da 0x13c025815106a2 0x4d402f8163013e) (w 0x8201ac35d014a 0x3fc04481ed0086 0x2c0b884bf0132 0x3d413d82b70102))))))) (q (q (q (q (q (q (w 0xc44011402181da 0x27a011c35f06ae 0xd440a8807f00de 0x8e1ae81630046) (w 0x8c02182550019 0x46404480210596 0x31c25f80350192 0x5c404c81270126)) (q (w 0xadc040800b01fe 0x72c07680f504f6 0x9ec0058171097e 0x3b407a8081056e) (w 0x5f404a844a8017 0x224007845508b2 0x12dc16380f902f2 0x3b415b800b0722))) (q (q (w 0x49c024400b834e 0x23404481790366 0x21c0298458801b 0x3c22a844d0896) (w 0x3f407b813b006e 0xd7c01681ad001a 0x8612f811f01e2 0x23c0e080cb04c5)) (q (w 0x101422583e700ba 0x32011c455089a 0x8201ac08900d6 0x3c043802302f2) (w 0x640e5402184be 0xa2c17481bd012e 0x10cc24a8337051e 0x6641318389071a)))) (q (q (q (w 0x39c0b4817904d6 0x43401b811701c2 0x3e4064801d0222 0xd7c1ae825f0042) (w 0x47c05c80b7034e 0x94200cc00b006a 0x134027827d00fa 0xd74107813902ce)) (q (w 0x7dc175816a8043 0xcdc24a838d04ce 0xf400b8319051e 0x3241af810d02d2) (w 0x97c0108032802f 0x95400b80af007e 0xd74086802901f2 0x47c1af811101ce))) (q (q (w 0x2dc05c80c9003a 0x4340bc8199006a 0xf9a00bc0c9023e 0x5a40bc816b09da) (w 0x44016812b08b2 0x95c00b83f508aa 0x69c01a845f0032 0x112a00bc00f0016)) (q (w 0xd341e184a9062e 0x95c0a984590606 0xd422f83f50022 0xe44016810d030a) (w 0x3c00b817b086e 0x1c200bc1c3023e 0x2b42918137017a 0x5c41ae80c90156))))) (q (q (q (q (w 0x9412f80868033 0xce40d3801d801e 0x48c0a3814300aa 0x5c41ae8163005e) (w 0x69c094801c8043 0x112c036844c803b 0x36a012c00f08b2 0x95c0c14029801e)) (q (w 0x116422f844b07ea 0xa640bf828f001e 0x97c01282310052 0x7409481190386) (w 0x96044802100b6 0xc4c112807302dd 0x182014c35d01be 0x6a400e8029004a))) (q (q (w 0x96044802102e2 0x6dc04e801102d5 0xfd412b844b0046 0x3c22f844d010e) (w 0x62403081c30112 0x16c0128099035a 0x8e0b880890042 0x5240118011047d)) (q (w 0x940d6814f06ba 0x57a008c25f02e2 0xac416781b903da 0x1c4082802b017a) (w 0x2b400c80270016 0x21403180730162 0x8405a81c3002e 0x5409480d10112)))) (q (q (q (w 0x4dc064835f06ba 0x2e0b880110156 0xcc41b4850300cd 0x70c0d382e502d6) (w 0x2441e74019851e 0xe3c1b2800f0896 0x91c118816b04ce 0xa3c15483550032)) (q (w 0x6c0778319017e 0x1a405980130142 0x34405d80e30386 0x4dc0a381290232) (w 0x224010800b0156 0xd7c1ae8015024e 0x97c0b880110192 0x38c11f801c8017))) (q (q (w 0x6bc0068149029e 0x2c04180470366 0x4041ae80bb02e2 0x34a005c1c3002e) (w 0x2e005801701e2 0x28c1f4400d885e 0x34001401181aa 0x4e007844a8007)) (q (w 0x35a00bc10906c1 0x2a407480dd03a6 0x6ba00cc321026e 0x1da00dc1710292) (w 0xc84056401d84be 0x8e19380a68043 0x42012c17502ad 0x2d4001817b0642)))))) (q (q (q (q (q (w 0xa5c07980648023 0x582013c00302f6 0xcbc241819d000a 0x16001832102f6) (w 0x922008c0270021 0x59403981d3019e 0x16425e80f30426 0x14013808b0186)) (q (w 0xcbc241839107de 0x9e001832102f6 0x4dc0da82d900ad 0x37405a8507004a) (w 0xc0bd832102ca 0x141c880cc8053 0x52c1908011004a 0x10ba012c00302f6))) (q (q (w 0x6cc04c800d004e 0x12013c00302f6 0x32400583ef0052 0xc0bd83210722) (w 0x10bc01380250022 0xc190816c8023 0x10bc00583ee804b 0xcfa013c0030642)) (q (w 0x22c0a3802101d6 0x440bd83210356 0x374217800b004a 0xaf421b40298006) (w 0x120c05080270a4a 0x64190817b065e 0x10bc00580250052 0x59402880a50006)))) (q (q (q (w 0xc0bd832101ba 0x5ec1908078804f 0xae425240298006 0xee4212837d03f2) (w 0xa421384ad06f6 0x1401684af0112 0xc0bd80130032 0x9c06380c30022)) (q (w 0x10bc005802500b2 0x53c00b81ac8033 0x9400c8145047e 0x44013842f0016) (w 0xfbc001832102f6 0xc190842f0016 0xe7414782be802f 0x7cc1188381060e))) (q (q (w 0xc0bd80130982 0x93c03d83f48033 0xe2a012c25504ae 0x9413280d90692) (w 0x115c15c801903b2 0xf3c202803907de 0x10bc007845908be 0xc8400981c302d6)) (q (w 0x4008800302f6 0x922007c00d002e 0x73c0f4849d003a 0x1d414c801f008a) (w 0x14186810b0062 0x30c0a781ab0012 0xc841978483047e 0x5c01d80010022))))) (q (q (q (w 0x49c0d9809d086e 0x16007800302f6 0x52408780e50325 0x10dc0d9809b000a) (w 0x5ec19081270076 0x3c00b80110006 0x53c0044005885e 0xad4084810701aa)) (q (w 0x41978483047e 0x6c293842e8003 0x13f40d9800101ba 0xcbc24180050112) (w 0x1c001832102f6 0xfbc05e4001802e 0x8c01081b5051a 0xb64020811f0a4e))) (q (w 0x594217800b002a 0x5ec197848301ba 0x5c00380030642 0x32421740058002) (w 0x46a000c001000a 0x68c2008321001a 0x31429680010006 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1337619 : (runProg 5 (evenMask 217) (s1337619,get4 s1337619 0) p1337619).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h31 h55 h59 h79 h93 h95 h97 h103 h109 h112 h125 h128
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u61 := (R u63 (R u31 Z3240 31) 63)
  have u47 := (R u63 (R u31 Z3246 31) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s1337619 := ⟨⟨⟨⟨⟨(R u65 Z24 65),Z2053,(R Z3963 u79 79),(R u65 Z24 65)⟩,⟨Z713,(R (R Z2615 u55 55) u59 59),Z4146,Z713⟩,⟨Z1129,(R Z2964 u125 125),Z1129,Z1129⟩,⟨Z1433,Z3680,Z1433,Z1433⟩⟩,⟨⟨Z194,(R (R Z2195 u47 47) u59 59),Z3982,Z194⟩,⟨(R u18 (R u1 Z833 1) 18),Z2699,(R u18 (R u1 Z833 1) 18),(R u18 (R u1 Z833 1) 18)⟩,⟨Z1211,(R u127 Z3051 127),Z1211,Z1211⟩,⟨(R u63 (R u31 Z1572 31) 63),Z3828,(R u63 (R u31 Z1572 31) 63),(R u63 (R u31 Z1572 31) 63)⟩⟩,⟨⟨Z353,Z2258,Z4032,Z353⟩,⟨Z938,Z2781,Z938,Z938⟩,⟨(R u82 Z1316 82),(R Z3120 u128 128),(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨Z1763,Z3875,Z1763,Z1763⟩⟩,⟨⟨Z546,(R (R Z2456 u47 47) u64 64),(R Z4109 u103 103),Z546⟩,⟨Z1023,(R (R Z2883 u55 55) u64 64),Z1023,Z1023⟩,⟨(R Z1389 u95 95),(R (R u127 (R (R Z3263 u95 95) u125 125) 127) u128 128),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R (R Z1901 u97 97) u103 103),Z3918,(R (R Z1901 u97 97) u103 103),(R (R Z1901 u97 97) u103 103)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z2067,(R Z3967 u79 79),(R u65 Z29 65)⟩,⟨Z777,Z2642,Z4162,Z777⟩,⟨Z1162,Z2978,Z1162,Z1162⟩,⟨Z1538,Z3758,Z1538,Z1538⟩⟩,⟨⟨(R u65 Z232 65),Z2217,Z4008,(R u65 Z232 65)⟩,⟨(R u82 (R u65 Z864 65) 82),Z2733,(R u82 (R u65 Z864 65) 82),(R u82 (R u65 Z864 65) 82)⟩,⟨Z1217,(R u127 Z3062 127),Z1217,Z1217⟩,⟨Z1646,Z3839,Z1646,Z1646⟩⟩,⟨⟨Z405,(R Z2271 u112 112),(R Z4050 u93 93),Z405⟩,⟨Z961,Z2801,Z961,Z961⟩,⟨(R u82 Z1325 82),(R (R Z3198 u61 61) u64 64),(R u82 Z1325 82),(R u82 Z1325 82)⟩,⟨(R u98 Z1827 98),(R Z3897 u79 79),(R u98 Z1827 98),(R u98 Z1827 98)⟩⟩,⟨⟨(R Z560 u79 79),(R Z2461 u64 64),Z4118,(R Z560 u79 79)⟩,⟨Z1065,(R Z2907 u128 128),Z1065,Z1065⟩,⟨Z1394,Z3341,Z1394,Z1394⟩,⟨(R u98 Z1942 98),Z3929,(R u98 Z1942 98),(R u98 Z1942 98)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z2114 u97 97),(R Z3973 u79 79),(R u65 Z115 65)⟩,⟨Z786,Z2652,Z786,Z786⟩,⟨(R Z1177 u95 95),Z2998,(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z1542,Z3762,Z1542,Z1542⟩⟩,⟨⟨Z276,Z2223,(R Z4022 u103 103),Z276⟩,⟨(R u82 Z903 82),(R Z2750 u125 125),(R u82 Z903 82),(R u82 Z903 82)⟩,⟨Z1228,(R (R Z3092 u59 59) u64 64),Z1228,Z1228⟩,⟨(R (R Z1656 u95 95) u128 128),Z3861,(R (R Z1656 u95 95) u128 128),(R (R Z1656 u95 95) u128 128)⟩⟩,⟨⟨(R u65 Z446 65),(R (R u109 Z2327 109) u125 125),(R Z4057 u93 93),(R u65 Z446 65)⟩,⟨(R u18 Z973 18),(R u127 Z2834 127),(R u18 Z973 18),(R u18 Z973 18)⟩,⟨Z1337,Z3220,Z1337,Z1337⟩,⟨(R u98 Z1837 98),(R Z3906 u103 103),(R u98 Z1837 98),(R u98 Z1837 98)⟩⟩,⟨⟨Z596,(R Z2538 u97 97),Z4122,Z596⟩,⟨(R u82 Z1107 82),(R (R Z2933 u59 59) u61 61),(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨Z1421,Z3496,Z1421,Z1421⟩,⟨Z1955,(R Z3940 u79 79),Z1955,Z1955⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u98 Z2157 98),(R Z3977 u79 79),(R u65 Z128 65)⟩,⟨Z815,Z2690,Z815,Z815⟩,⟨Z1182,Z3016,Z1182,Z1182⟩,⟨(R u63 (R u31 Z1563 31) 63),Z3789,(R u63 (R u31 Z1563 31) 63),(R u63 (R u31 Z1563 31) 63)⟩⟩,⟨⟨Z309,Z2242,Z4028,Z309⟩,⟨(R u82 Z912 82),Z2755,(R u82 Z912 82),(R u82 Z912 82)⟩,⟨Z1277,Z3112,Z1277,Z1277⟩,⟨(R u98 Z1739 98),Z3866,(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩,⟨⟨(R Z510 u66 66),(R u109 Z2361 109),(R Z4061 u93 93),(R Z510 u66 66)⟩,⟨(R u82 Z1007 82),(R u127 Z2850 127),(R u82 Z1007 82),(R u82 Z1007 82)⟩,⟨Z1376,(R (R Z3227 u125 125) u128 128),Z1376,Z1376⟩,⟨Z1852,Z3914,Z1852,Z1852⟩⟩,⟨⟨Z617,(R u98 (R u82 Z2583 82) 98),(R Z4137 u112 112),Z617⟩,⟨(R u82 Z1115 82),(R Z2959 u125 125),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨Z1426,Z3582,Z1426,Z1426⟩,⟨Z2019,(R Z3952 u112 112),Z2019,Z2019⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z2059 u103 103) u112 112),(R Z3964 u79 79),(R u65 Z25 65)⟩,⟨Z720,(R (R Z2616 u55 55) u59 59),Z4150,Z720⟩,⟨Z1156,Z2965,Z1156,Z1156⟩,⟨Z1437,Z3716,Z1437,Z1437⟩⟩,⟨⟨(R u1 Z213 1),Z2200,(R Z3985 u93 93),(R u1 Z213 1)⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R Z2721 u55 55) u61 61),(R u18 (R u1 Z836 1) 18),(R u18 (R u1 Z836 1) 18)⟩,⟨Z1212,(R u127 Z3055 127),Z1212,Z1212⟩,⟨(R u63 (R u31 Z1573 31) 63),Z3829,(R u63 (R u31 Z1573 31) 63),(R u63 (R u31 Z1573 31) 63)⟩⟩,⟨⟨Z388,Z2259,Z4033,Z388⟩,⟨Z948,Z2783,Z948,Z948⟩,⟨(R u82 Z1319 82),(R Z3122 u128 128),(R u82 Z1319 82),(R u82 Z1319 82)⟩,⟨(R (R Z1794 u97 97) u103 103),Z3878,(R (R Z1794 u97 97) u103 103),(R (R Z1794 u97 97) u103 103)⟩⟩,⟨⟨Z548,(R (R Z2458 u47 47) u64 64),(R Z4110 u103 103),Z548⟩,⟨Z1044,(R (R Z2884 u55 55) u64 64),Z1044,Z1044⟩,⟨(R Z1390 u95 95),Z3328,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u34 Z1911 34),(R Z3919 u79 79),(R u34 Z1911 34),(R u34 Z1911 34)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u109 Z2102 109),(R (R Z3969 u79 79) u103 103),(R u65 Z31 65)⟩,⟨Z779,Z2645,Z4163,Z779⟩,⟨Z1168,Z2992,Z1168,Z1168⟩,⟨Z1539,Z3759,Z1539,Z1539⟩⟩,⟨⟨(R u65 Z233 65),Z2219,Z4010,(R u65 Z233 65)⟩,⟨(R u82 (R u65 Z866 65) 82),(R Z2747 u125 125),(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,⟨Z1222,(R u127 Z3063 127),Z1222,Z1222⟩,⟨(R Z1653 u95 95),Z3858,(R Z1653 u95 95),(R Z1653 u95 95)⟩⟩,⟨⟨(R u65 Z434 65),(R (R u109 Z2323 109) u125 125),(R (R Z4053 u93 93) u103 103),(R u65 Z434 65)⟩,⟨Z962,Z2802,Z962,Z962⟩,⟨(R u82 Z1329 82),(R (R Z3199 u61 61) u64 64),(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨(R u98 Z1828 98),Z3899,(R u98 Z1828 98),(R u98 Z1828 98)⟩⟩,⟨⟨Z565,Z2488,Z4119,Z565⟩,⟨(R Z1074 u93 93),(R Z2909 u128 128),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨Z1410,Z3439,Z1410,Z1410⟩,⟨(R u98 Z1943 98),(R Z3931 u112 112),(R u98 Z1943 98),(R u98 Z1943 98)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u98 Z2145 98),(R Z3974 u79 79),(R u65 Z125 65)⟩,⟨Z790,Z2656,Z790,Z790⟩,⟨(R Z1179 u95 95),Z3004,(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨(R Z1551 u93 93),Z3763,(R Z1551 u93 93),(R Z1551 u93 93)⟩⟩,⟨⟨Z287,Z2229,Z4023,Z287⟩,⟨(R u82 Z906 82),(R Z2751 u125 125),(R u82 Z906 82),(R u82 Z906 82)⟩,⟨Z1235,(R (R Z3093 u59 59) u64 64),Z1235,Z1235⟩,⟨(R (R Z1657 u95 95) u128 128),Z3862,(R (R Z1657 u95 95) u128 128),(R (R Z1657 u95 95) u128 128)⟩⟩,⟨⟨(R u65 Z447 65),(R (R u109 Z2328 109) u125 125),(R Z4058 u93 93),(R u65 Z447 65)⟩,⟨(R u18 Z981 18),(R u127 Z2841 127),(R u18 Z981 18),(R u18 Z981 18)⟩,⟨Z1369,(R (R Z3224 u125 125) u128 128),Z1369,Z1369⟩,⟨(R u98 Z1839 98),Z3907,(R u98 Z1839 98),(R u98 Z1839 98)⟩⟩,⟨⟨Z598,(R Z2539 u97 97),Z4123,Z598⟩,⟨(R u82 Z1108 82),(R (R Z2934 u59 59) u61 61),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z1423,Z3500,Z1423,Z1423⟩,⟨(R (R Z1982 u47 47) u55 55),Z3942,(R (R Z1982 u47 47) u55 55),(R (R Z1982 u47 47) u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u98 Z2160 98),(R Z3978 u79 79),(R u65 Z129 65)⟩,⟨Z817,Z2691,Z817,Z817⟩,⟨Z1201,Z3017,Z1201,Z1201⟩,⟨(R u63 (R u31 Z1566 31) 63),Z3801,(R u63 (R u31 Z1566 31) 63),(R u63 (R u31 Z1566 31) 63)⟩⟩,⟨⟨Z329,Z2252,Z4029,Z329⟩,⟨(R u82 Z914 82),Z2757,(R u82 Z914 82),(R u82 Z914 82)⟩,⟨(R Z1286 u93 93),Z3117,(R Z1286 u93 93),(R Z1286 u93 93)⟩,⟨(R u98 (R (R Z1745 u66 66) u97 97) 98),Z3868,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u98 (R (R Z1745 u66 66) u97 97) 98)⟩⟩,⟨⟨Z512,(R u109 Z2363 109),(R Z4062 u93 93),Z512⟩,⟨(R u82 Z1009 82),Z2859,(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨Z1381,(R u127 Z3257 127),Z1381,Z1381⟩,⟨(R u109 Z1886 109),Z3915,(R u109 Z1886 109),(R u109 Z1886 109)⟩⟩,⟨⟨(R u109 Z651 109),(R u98 (R u82 Z2586 82) 98),(R Z4138 u112 112),(R u109 Z651 109)⟩,⟨(R u82 Z1119 82),(R Z2960 u125 125),(R u82 Z1119 82),(R u82 Z1119 82)⟩,⟨Z1427,Z3620,Z1427,Z1427⟩,⟨Z2020,Z3959,Z2020,Z2020⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z2062 u103 103) u112 112),(R (R Z3965 u79 79) u93 93),(R u65 Z26 65)⟩,⟨Z722,(R (R Z2619 u55 55) u59 59),Z4152,Z722⟩,⟨Z1158,Z2966,Z1158,Z1158⟩,⟨Z1500,Z3718,Z1500,Z1500⟩⟩,⟨⟨(R u65 Z226 65),Z2203,(R Z3986 u93 93),(R u65 Z226 65)⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R Z2722 u55 55) u61 61),(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,⟨Z1213,(R u127 Z3056 127),Z1213,Z1213⟩,⟨Z1643,Z3831,Z1643,Z1643⟩⟩,⟨⟨Z402,Z2265,(R Z4034 u93 93),Z402⟩,⟨Z952,Z2793,Z952,Z952⟩,⟨(R u82 Z1322 82),(R Z3123 u128 128),(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨(R (R Z1795 u97 97) u103 103),Z3881,(R (R Z1795 u97 97) u103 103),(R (R Z1795 u97 97) u103 103)⟩⟩,⟨⟨Z554,(R (R Z2459 u47 47) u64 64),(R Z4113 u103 103),Z554⟩,⟨Z1052,Z2897,Z1052,Z1052⟩,⟨(R Z1392 u95 95),Z3335,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u98 Z1932 98),Z3921,(R u98 Z1932 98),(R u98 Z1932 98)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z2106,(R Z3970 u79 79),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨Z781,Z2646,Z4164,Z781⟩,⟨Z1174,Z2994,Z1174,Z1174⟩,⟨Z1540,Z3760,Z1540,Z1540⟩⟩,⟨⟨(R u65 Z238 65),Z2220,Z4016,(R u65 Z238 65)⟩,⟨(R u18 (R Z900 u2 2) 18),(R Z2748 u125 125),(R u18 (R Z900 u2 2) 18),(R u18 (R Z900 u2 2) 18)⟩,⟨Z1223,Z3068,Z1223,Z1223⟩,⟨(R (R Z1654 u95 95) u128 128),Z3859,(R (R Z1654 u95 95) u128 128),(R (R Z1654 u95 95) u128 128)⟩⟩,⟨⟨(R u65 Z440 65),(R (R u109 Z2325 109) u125 125),(R Z4054 u93 93),(R u65 Z440 65)⟩,⟨Z966,Z2804,Z966,Z966⟩,⟨(R u82 Z1331 82),(R (R Z3200 u61 61) u64 64),(R u82 Z1331 82),(R u82 Z1331 82)⟩,⟨(R u98 Z1829 98),Z3900,(R u98 Z1829 98),(R u98 Z1829 98)⟩⟩,⟨⟨Z590,Z2499,Z4120,Z590⟩,⟨Z1076,(R Z2910 u128 128),Z1076,Z1076⟩,⟨Z1414,Z3488,Z1414,Z1414⟩,⟨(R u98 Z1948 98),Z3933,(R u98 Z1948 98),(R u98 Z1948 98)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u98 Z2152 98),(R Z3975 u79 79),(R u65 Z126 65)⟩,⟨Z792,Z2678,Z792,Z792⟩,⟨(R Z1180 u95 95),Z3013,(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨(R u63 (R u31 Z1557 31) 63),Z3784,(R u63 (R u31 Z1557 31) 63),(R u63 (R u31 Z1557 31) 63)⟩⟩,⟨⟨(R Z296 u66 66),Z2230,(R Z4025 u112 112),(R Z296 u66 66)⟩,⟨(R u82 Z907 82),(R Z2752 u125 125),(R u82 Z907 82),(R u82 Z907 82)⟩,⟨Z1264,(R (R Z3094 u59 59) u64 64),Z1264,Z1264⟩,⟨(R u34 (R Z1729 u2 2) 34),Z3863,(R u34 (R Z1729 u2 2) 34),(R u34 (R Z1729 u2 2) 34)⟩⟩,⟨⟨(R u65 Z452 65),Z2329,(R Z4059 u93 93),(R u65 Z452 65)⟩,⟨(R u82 Z997 82),(R u127 Z2843 127),(R u82 Z997 82),(R u82 Z997 82)⟩,⟨Z1370,(R (R Z3225 u125 125) u128 128),Z1370,Z1370⟩,⟨(R u98 Z1840 98),(R Z3909 u112 112),(R u98 Z1840 98),(R u98 Z1840 98)⟩⟩,⟨⟨Z614,(R u34 (R u18 Z2560 18) 34),(R Z4135 u112 112),Z614⟩,⟨(R u82 Z1109 82),(R (R Z2938 u59 59) u61 61),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z1424,Z3517,Z1424,Z1424⟩,⟨(R (R Z1983 u47 47) u55 55),(R Z3945 u93 93),(R (R Z1983 u47 47) u55 55),(R (R Z1983 u47 47) u55 55)⟩⟩⟩,⟨⟨⟨(R Z190 u66 66),(R u98 Z2163 98),(R Z3979 u79 79),(R Z190 u66 66)⟩,⟨Z820,Z2696,Z820,Z820⟩,⟨Z1203,(R u127 Z3045 127),Z1203,Z1203⟩,⟨(R u63 (R u31 Z1568 31) 63),Z3826,(R u63 (R u31 Z1568 31) 63),(R u63 (R u31 Z1568 31) 63)⟩⟩,⟨⟨Z332,Z2253,Z4030,Z332⟩,⟨(R u82 (R Z916 u66 66) 82),Z2767,(R u82 (R Z916 u66 66) 82),(R u82 (R Z916 u66 66) 82)⟩,⟨(R u18 Z1293 18),(R Z3118 u128 128),(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨Z1746,Z3873,Z1746,Z1746⟩⟩,⟨⟨Z519,(R u109 Z2365 109),(R Z4063 u93 93),Z519⟩,⟨(R u82 Z1012 82),(R (R Z2880 u55 55) u64 64),(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨Z1387,(R u127 Z3258 127),Z1387,Z1387⟩,⟨Z1888,Z3916,Z1888,Z1888⟩⟩,⟨⟨(R u109 Z653 109),(R u98 (R u82 Z2587 82) 98),(R Z4139 u112 112),(R u109 Z653 109)⟩,⟨(R u82 Z1120 82),(R Z2961 u125 125),(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨Z1429,Z3633,Z1429,Z1429⟩,⟨Z2021,(R Z3961 u79 79),Z2021,Z2021⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z2064,(R Z3966 u79 79),(R u65 Z28 65)⟩,⟨(R u31 Z741 31),(R (R Z2620 u55 55) u59 59),Z4160,(R u31 Z741 31)⟩,⟨Z1161,Z2977,Z1161,Z1161⟩,⟨Z1510,Z3721,Z1510,Z1510⟩⟩,⟨⟨(R u65 Z231 65),Z2205,(R Z4000 u112 112),(R u65 Z231 65)⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R Z2726 u55 55) u61 61),(R u82 (R u65 Z862 65) 82),(R u82 (R u65 Z862 65) 82)⟩,⟨Z1216,(R u127 Z3057 127),Z1216,Z1216⟩,⟨Z1644,Z3833,Z1644,Z1644⟩⟩,⟨⟨Z403,Z2269,Z4035,Z403⟩,⟨Z960,Z2794,Z960,Z960⟩,⟨(R u82 Z1323 82),Z3177,(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨(R u34 Z1803 34),Z3896,(R u34 Z1803 34),(R u34 Z1803 34)⟩⟩,⟨⟨Z558,(R (R Z2460 u47 47) u64 64),(R Z4115 u112 112),Z558⟩,⟨Z1053,Z2904,Z1053,Z1053⟩,⟨(R Z1393 u95 95),Z3337,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u98 Z1937 98),(R Z3924 u93 93),(R u98 Z1937 98),(R u98 Z1937 98)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u109 Z2109 109),(R (R Z3972 u79 79) u112 112),(R u1 Z104 1)⟩,⟨Z784,Z2647,Z4167,Z784⟩,⟨(R Z1176 u95 95),Z2995,(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨Z1541,Z3761,Z1541,Z1541⟩⟩,⟨⟨(R u65 Z239 65),Z2221,(R Z4018 u93 93),(R u65 Z239 65)⟩,⟨(R u82 Z902 82),Z2749,(R u82 Z902 82),(R u82 Z902 82)⟩,⟨Z1226,Z3071,Z1226,Z1226⟩,⟨(R (R Z1655 u95 95) u128 128),Z3860,(R (R Z1655 u95 95) u128 128),(R (R Z1655 u95 95) u128 128)⟩⟩,⟨⟨(R u65 Z443 65),(R (R u109 Z2326 109) u125 125),(R (R Z4056 u93 93) u112 112),(R u65 Z443 65)⟩,⟨(R u18 Z971 18),Z2805,(R u18 Z971 18),(R u18 Z971 18)⟩,⟨(R u82 Z1332 82),(R (R Z3201 u61 61) u64 64),(R u82 Z1332 82),(R u82 Z1332 82)⟩,⟨(R u98 Z1836 98),(R Z3902 u93 93),(R u98 Z1836 98),(R u98 Z1836 98)⟩⟩,⟨⟨Z592,(R Z2537 u97 97),Z4121,Z592⟩,⟨(R u82 Z1103 82),(R Z2911 u128 128),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z1415,Z3489,Z1415,Z1415⟩,⟨(R u98 Z1950 98),Z3938,(R u98 Z1950 98),(R u98 Z1950 98)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u98 Z2154 98),(R Z3976 u79 79),(R u65 Z127 65)⟩,⟨Z795,Z2682,Z795,Z795⟩,⟨(R Z1181 u95 95),Z3015,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R u63 (R u31 Z1560 31) 63),Z3786,(R u63 (R u31 Z1560 31) 63),(R u63 (R u31 Z1560 31) 63)⟩⟩,⟨⟨Z300,Z2233,Z4027,Z300⟩,⟨(R u82 Z910 82),Z2753,(R u82 Z910 82),(R u82 Z910 82)⟩,⟨Z1265,(R (R Z3096 u59 59) u64 64),Z1265,Z1265⟩,⟨(R u98 Z1736 98),Z3864,(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩,⟨⟨Z497,Z2345,(R Z4060 u93 93),Z497⟩,⟨(R u82 Z1000 82),(R u127 Z2847 127),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨Z1375,(R (R Z3226 u125 125) u128 128),Z1375,Z1375⟩,⟨(R u98 Z1841 98),Z3911,(R u98 Z1841 98),(R u98 Z1841 98)⟩⟩,⟨⟨Z615,(R u98 (R u82 Z2577 82) 98),(R Z4136 u112 112),Z615⟩,⟨(R u82 Z1113 82),Z2948,(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨Z1425,Z3546,Z1425,Z1425⟩,⟨Z2011,Z3950,Z2011,Z2011⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),(R (R Z2193 u47 47) u59 59),(R Z3980 u79 79),(R Z191 u66 66)⟩,⟨(R (R Z825 u79 79) u112 112),Z2697,(R (R Z825 u79 79) u112 112),(R (R Z825 u79 79) u112 112)⟩,⟨Z1210,(R u127 Z3050 127),Z1210,Z1210⟩,⟨(R u63 (R u31 Z1569 31) 63),Z3827,(R u63 (R u31 Z1569 31) 63),(R u63 (R u31 Z1569 31) 63)⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z2257,Z4031,(R (R Z348 u79 79) u103 103)⟩,⟨Z917,Z2768,Z917,Z917⟩,⟨(R u18 Z1303 18),(R Z3119 u128 128),(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨Z1752,Z3874,Z1752,Z1752⟩⟩,⟨⟨Z541,(R u127 (R u109 Z2420 109) 127),(R Z4064 u93 93),Z541⟩,⟨Z1021,(R (R Z2881 u55 55) u64 64),Z1021,Z1021⟩,⟨(R Z1388 u95 95),(R u127 Z3260 127),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u109 Z1898 109),Z3917,(R u109 Z1898 109),(R u109 Z1898 109)⟩⟩,⟨⟨Z710,Z2597,(R Z4140 u112 112),Z710⟩,⟨Z1126,(R Z2963 u125 125),Z1126,Z1126⟩,⟨Z1432,Z3641,Z1432,Z1432⟩,⟨Z2031,(R Z3962 u79 79),Z2031,Z2031⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1337619 ok1337619)
