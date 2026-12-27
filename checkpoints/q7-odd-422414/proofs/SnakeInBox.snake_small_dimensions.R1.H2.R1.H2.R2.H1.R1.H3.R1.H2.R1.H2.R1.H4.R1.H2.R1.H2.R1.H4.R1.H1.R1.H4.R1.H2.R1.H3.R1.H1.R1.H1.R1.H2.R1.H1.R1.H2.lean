import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2457315 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 11678236702) (lf 90119) (lf 90119)) (lf 3825606697) (lf 1695823) (lf 2007157)) (node (node (lf 9961593089371192508422) (lf 14362001462) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 106114751766673) (lf 7852466261) (lf 3187075)) (node (node (lf 47830836387863) (lf 133055269191766) (lf 47830836387863) (lf 47830836387863)) (lf 1116998273120764056) (lf 68725987057755) (lf 3227973)) (node (lf 10478164998020038606868) (lf 1630279) (lf 136904835915945) (lf 3375485))) (node (node (node (lf 9597689991) (lf 1425443) (lf 9597689991) (lf 9597689991)) (lf 102816082649227) (lf 62128917192783) (lf 991287)) (node (node (lf 7600842263877932630150) (lf 123157785346106) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 102816485367955) (lf 47834326425623) (lf 3457297)) (node (node (lf 963857191810515078) (lf 131956428636256) (lf 963857191810515078) (lf 963857191810515078)) (lf 68723839311931) (lf 123709890863261) (lf 3211609)) (node (lf 12953313433) (lf 7047028807) (lf 15772442827) (lf 117657408552976))) (node (node (node (lf 1006739467) (lf 15435874339) (lf 1006739467) (lf 1006739467)) (lf 12685025453) (lf 123709085556881) (lf 136905641238745)) (node (node (lf 1812111379) (lf 131954281152576) (lf 1812111379) (lf 1812111379)) (lf 12148170901) (lf 53332287234073) (lf 3490079)) (node (node (lf 50029859676187) (lf 131956831289446) (lf 50029859676187) (lf 50029859676187)) (lf 139101174472861) (lf 15101272273) (lf 3260771)) (node (lf 1008893188419813520) (lf 50033081294923) (lf 139104396091565) (lf 105563317338136))) (node (node (node (lf 9887797121271134789642) (lf 13825851470) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 35737416605713) (lf 102158438002440724053245970) (lf 1794235)) (node (node (lf 14161436819) (lf 123159127523406) (lf 14161436819) (lf 14161436819)) (lf 35737953558569) (lf 8265118743802991411352) (lf 3211577)) (node (lf 120407060603027) (lf 12953526449) (lf 1892455) (lf 3441009)) (node (lf 1417379) (lf 1053962173398212746) (lf 132506990739664) (lf 10469425180)))) (node (node (node (node (lf 1138823) (lf 113260301500446) (lf 1138823) (lf 1138823)) (lf 12416524455) (lf 1504246261309030414) (lf 139104933028083)) (node (node (lf 113809185431687) (lf 1876022) (lf 113809185431687) (lf 113809185431687)) (lf 132503030800529) (lf 14832804051) (lf 3293443)) (node (node (lf 30238650327047) (lf 14630559834) (lf 30238650327047) (lf 30238650327047)) (lf 33539064422427) (lf 68725987057741) (lf 3162439)) (node (lf 157232243359766) (lf 118211393167559) (lf 9150634525732254580904) (lf 3506557))) (node (node (node (lf 13355835527) (lf 12482723875) (lf 13355835527) (lf 13355835527)) (lf 8633859947400709554314) (lf 62128917192777) (lf 843863)) (node (node (lf 26939175854093) (lf 128655343566906) (lf 26939175854093) (lf 26939175854093)) (lf 1089973376418857106) (lf 119311441649815) (lf 3211543)) (node (node (lf 10330428896601853558792) (lf 15435874405) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 68723839311917) (lf 8265136760400524181660) (lf 3490139)) (node (lf 15101075615) (lf 5973286921) (lf 1062978719843958954) (lf 128652524994576))) (node (node (node (lf 9597722763) (lf 16107044899) (lf 9597722763) (lf 9597722763)) (lf 8707709976289488486540) (lf 132505178546321) (lf 136905574121656)) (node (node (lf 3422773267) (lf 13825065027) (lf 3422773267) (lf 3422773267)) (lf 16443187381) (lf 136903762043093) (lf 3227941)) (node (node (lf 32437673615379) (lf 131957099724906) (lf 32437673615379) (lf 32437673615379)) (lf 9298023808194401632412) (lf 133606435250403) (lf 3309929)) (node (lf 352291) (lf 58829979607051) (lf 8855504637150434525356) (lf 123155503644696))) (node (node (node (lf 112711552868493) (lf 1425509) (lf 112711552868493) (lf 112711552868493)) (lf 62126769446953) (lf 133605361361107) (lf 1711436585663037500)) (node (node (lf 29138736029715) (lf 128656685744206) (lf 29138736029715) (lf 29138736029715)) (lf 35737953542169) (lf 50033349713947) (lf 3522875)) (node (lf 102815008776339) (lf 680003) (lf 128108608413863) (lf 3539313)) (node (lf 1876137) (lf 5436448781) (lf 1085497268139327664) (lf 117658213859356)))) (node (node (node (node (lf 1335435) (lf 10604027934) (lf 1335435) (lf 1335435)) (lf 15637881001) (lf 114363102478534) (lf 139104933028021)) (node (node (lf 113810124955787) (lf 16241279030) (lf 113810124955787) (lf 113810124955787)) (lf 8855301943827497320592) (lf 14564368533) (lf 3514795)) (node (node (lf 118207768879251) (lf 131956025983066) (lf 118207768879251) (lf 118207768879251)) (lf 1414162721943142426) (lf 123709890977997) (lf 3359055)) (node (lf 10671579279) (lf 127008023109831) (lf 1630362445917470794) (lf 85771570872336))) (node (node (node (lf 13745036271623) (lf 13825761358) (lf 13745036271623) (lf 13745036271623)) (lf 4094042157) (lf 114912858316945) (lf 2039929)) (node (node (lf 10035389090457605750792) (lf 138550948364346) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 7852171315) (lf 118761685827734) (lf 3375389)) (node (node (lf 12416393365) (lf 16108003440) (lf 12416393365) (lf 12416393365)) (lf 106115557187765) (lf 1843297) (lf 3375457)) (node (lf 12953297041) (lf 15638012103) (lf 68726792478765) (lf 138548129792016))) (node (node (node (lf 11476787339) (lf 16643981347) (lf 11476787339) (lf 11476787339)) (lf 96218744414351) (lf 8855446076609906966672) (lf 2072811)) (node (node (lf 10134659219) (lf 15435874371) (lf 10134659219) (lf 10134659219)) (lf 9002857885867424759956) (lf 123709622509721) (lf 3244331)) (node (node (lf 50031738740763) (lf 133057014022256) (lf 50031738740763) (lf 50031738740763)) (lf 1441187618913452080) (lf 827491) (lf 3457387)) (node (lf 1400995) (lf 113813212455051) (lf 1657386792527921232) (lf 128653061865496))) (node (node (node (lf 1171471) (lf 16107552880) (lf 1171471) (lf 1171471)) (lf 97318524526737) (lf 133605092909203) (lf 16980549869)) (node (node (lf 117108525670547) (lf 138552290541646) (lf 117108525670547) (lf 117108525670547)) (lf 66524816023577) (lf 12765561280206010400794) (lf 3408193)) (node (lf 8043618172539944263826) (lf 11953940565911115726914) (lf 127558852591782) (lf 3162487)) (node (lf 1026919682631073954) (lf 15906480331) (lf 7852679219) (lf 126454307012636)))) (node (node (node (node (lf 1543626759) (lf 131951999451166) (lf 1543626759) (lf 1543626759)) (lf 10994736873683535806474) (lf 1712209) (lf 9298276040562678857908)) (node (node (lf 113811198697607) (lf 12482797626) (lf 113811198697607) (lf 113811198697607)) (lf 32439284441139) (lf 9003002018649834406036) (lf 3326217)) (node (node (lf 118208171532435) (lf 15033213024) (lf 118208171532435) (lf 118208171532435)) (lf 1548349) (lf 121510733389981) (lf 3162451)) (node (lf 10671595665) (lf 963883583378350214) (lf 15906726115) (lf 9664118800))) (node (node (node (lf 756688309946753158) (lf 14631067738) (lf 756688309946753158) (lf 756688309946753158)) (lf 11879686315) (lf 132506252353743) (lf 8121032793)) (node (node (lf 14027202705) (lf 119859653066816) (lf 14027202705) (lf 14027202705)) (lf 7852236853) (lf 53332287348761) (lf 3359007)) (node (node (lf 1269787) (lf 16644874360) (lf 1269787) (lf 1269787)) (lf 106115557138589) (lf 193520556769360) (lf 3514795)) (node (lf 15100747921) (lf 15638143177) (lf 139104396091627) (lf 10939990040))) (node (node (node (lf 13624500363) (lf 1425462) (lf 13624500363) (lf 13624500363)) (lf 96768768688270) (lf 63228026200147) (lf 1990875)) (node (node (lf 12013723795) (lf 16643981379) (lf 12013723795) (lf 12013723795)) (lf 3691405335) (lf 136904298930389) (lf 3309875)) (node (node (lf 87421711769747) (lf 138554706460786) (lf 87421711769747) (lf 87421711769747)) (lf 1441187618913452080) (lf 1876195) (lf 3342701)) (node (lf 434211) (lf 129206509461643) (lf 132507057856721) (lf 138548666662936))) (node (node (node (lf 43431850270727) (lf 12482723894) (lf 43431850270727) (lf 43431850270727)) (lf 132503030849705) (lf 5973385299) (lf 139104664527037)) (node (node (lf 1237015) (lf 15369683030) (lf 1237015) (lf 1237015)) (lf 136902151184553) (lf 990912328639266970) (lf 3522881)) (node (lf 1286173) (lf 1745101) (lf 136905372803303) (lf 3375481)) (node (lf 783718705347707014) (lf 14027432077) (lf 16443662547) (lf 136349911810076))))) (node (node (node (node (node (lf 155655) (lf 10603642910) (lf 155655) (lf 155655)) (lf 7046832169) (lf 44535523139599) (lf 68727597867123)) (node (node (lf 87420906365067) (lf 14630469686) (lf 87420906365067) (lf 87420906365067)) (lf 132504104607917) (lf 7852499029) (lf 3195139)) (node (node (lf 47832447000599) (lf 136353804124246) (lf 47832447000599) (lf 47832447000599)) (lf 1116994424494424216) (lf 53332555816989) (lf 3260741)) (node (lf 10478164998020038606860) (lf 43435608825863) (lf 136905372803273) (lf 3391869))) (node (node (node (lf 13355786375) (lf 1425571) (lf 13355786375) (lf 13355786375)) (lf 129205167055019) (lf 53331750412305) (lf 942183)) (node (node (lf 7600842271574581174410) (lf 12483076154) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 133602810945683) (lf 5839151127) (lf 3522833)) (node (node (lf 1253401) (lf 133055940280416) (lf 1253401) (lf 1253401)) (lf 68723570860085) (lf 139103053717661) (lf 3359067)) (node (lf 15100797081) (lf 5973352521) (lf 15772442795) (lf 119856431841296))) (node (node (node (lf 1812062219) (lf 15436374118) (lf 1812062219) (lf 1812062219)) (lf 11879686285) (lf 132505178579089) (lf 136905641238713)) (node (node (lf 3422724115) (lf 133053792796736) (lf 3422724115) (lf 3422724115)) (lf 16443154611) (lf 66526963769369) (lf 3522847)) (node (node (lf 50029725442067) (lf 133056342933606) (lf 50029725442067) (lf 50029725442067)) (lf 139100905906333) (lf 123709823844560) (lf 3309923)) (node (lf 1008911880251736216) (lf 58829979623499) (lf 132507057627309) (lf 113259898847256))) (node (node (node (lf 86321394720907) (lf 14362722390) (lf 86321394720907) (lf 86321394720907)) (lf 62126769446957) (lf 120410953392339) (lf 1135040162709586106)) (node (node (lf 7748434236364146507923) (lf 13825253454) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 35737953558553) (lf 9150593986187708924056) (lf 3359035)) (node (lf 102814874558603) (lf 106115490054320) (lf 7047274567) (lf 3457393)) (node (lf 1482915) (lf 1679437) (lf 132506990739632) (lf 102265050841116)))) (node (node (node (node (lf 1204359) (lf 117658348077086) (lf 1204359) (lf 1204359)) (lf 15637749927) (lf 1504245711217672206) (lf 136905641320661)) (node (node (lf 96217938927759) (lf 15435874358) (lf 96217938927759) (lf 96217938927759)) (lf 132504104607889) (lf 16443416787) (lf 3326211)) (node (node (lf 47830836371463) (lf 15369715802) (lf 47830836371463) (lf 47830836371463)) (lf 1414163272303001642) (lf 68725987057693) (lf 3211591)) (node (lf 157232243359758) (lf 127007486189767) (lf 9150666052578913616040) (lf 3539325))) (node (node (node (lf 11208417415) (lf 12483584058) (lf 11208417415) (lf 11208417415)) (lf 8633913990596238000266) (lf 62128917192721) (lf 843831)) (node (node (lf 44533509398541) (lf 131953878499386) (lf 44533509398541) (lf 44533509398541)) (lf 1482805) (lf 118211661586583) (lf 3424537)) (node (node (lf 10330573028832560988180) (lf 15436914790) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 68723839311901) (lf 9298167940976811344028) (lf 3539291)) (node (lf 10537345169) (lf 7047028745) (lf 1941613) (lf 131951059927056))) (node (node (node (lf 10403029131) (lf 16107462768) (lf 10403029131) (lf 10403029131)) (lf 97318524510375) (lf 132506252353681) (lf 136905573990584)) (node (node (lf 5570256915) (lf 14362001475) (lf 5570256915) (lf 5570256915)) (lf 12685058197) (lf 119311441764505) (lf 3260709)) (node (node (lf 50029859659795) (lf 133056611369066) (lf 50029859659795) (lf 50029859659795)) (lf 9298010295745849426076) (lf 1053968771944571042) (lf 3342697)) (node (lf 417827) (lf 99740291233316286277107722) (lf 9298226494919463764140) (lf 10201374744))) (node (node (node (lf 112711552966797) (lf 1876142) (lf 112711552966797) (lf 112711552966797)) (lf 62125695639569) (lf 133604958691475) (lf 1711436585662906428)) (node (node (lf 46731190542357) (lf 131955220676686) (lf 46731190542357) (lf 46731190542357)) (lf 66524816023605) (lf 1558296054712647754) (lf 3326269)) (node (lf 120407194820755) (lf 811075) (lf 127008828350631) (lf 3277173)) (node (lf 1482925) (lf 7315628109) (lf 1990771) (lf 119857237147676)))) (node (node (node (node (lf 1335443) (lf 15369224222) (lf 1335443) (lf 1335443)) (lf 1400875) (lf 114363102478478) (lf 136905641074869)) (node (node (lf 113811198697611) (lf 16643981366) (lf 113811198697611) (lf 113811198697611)) (lf 8855301943827497287824) (lf 16443482325) (lf 3547567)) (node (node (lf 87421443301511) (lf 133055537627226) (lf 87421443301511) (lf 87421443301511)) (lf 12685107371) (lf 139103322218715) (lf 3408207)) (node (lf 10671546511) (lf 118211393151111) (lf 1630362445917470762) (lf 86871082516496))) (node (node (node (lf 22541666230281) (lf 14362001443) (lf 22541666230281) (lf 22541666230281)) (lf 7315267629) (lf 123709085573321) (lf 8121131113)) (node (node (lf 9731956873) (lf 12885450816) (lf 9731956873) (lf 9731956873)) (lf 4094107701) (lf 118211594469526) (lf 3391773)) (node (node (lf 12416393353) (lf 16241279077) (lf 12416393353) (lf 12416393353)) (lf 106115557187757) (lf 1585320401323098192) (lf 3408225)) (node (lf 15100780689) (lf 13490512009) (lf 68727060930637) (lf 85772107743256))) (node (node (node (lf 13624270987) (lf 16644333688) (lf 13624270987) (lf 13624270987)) (lf 792729753094504590) (lf 8855446076609906933904) (lf 2072795)) (node (node (lf 10403094675) (lf 15704342595) (lf 10403094675) (lf 10403094675)) (lf 3825655859) (lf 136903762043081) (lf 3309867)) (node (node (lf 50031738707987) (lf 136355548954736) (lf 50031738707987) (lf 50031738707987)) (lf 175926223011896) (lf 860261) (lf 3506539)) (node (lf 1466531) (lf 129207314784459) (lf 1657386792527921200) (lf 131951596797976))) (node (node (node (lf 17043571204107) (lf 16241770610) (lf 17043571204107) (lf 17043571204107)) (lf 132503030849709) (lf 981902380739747986) (lf 16980549853)) (node (node (lf 954848893111279762) (lf 119861129461846) (lf 954848893111279762) (lf 954848893111279762)) (lf 94300641405253634983526424) (lf 1558295504352788506) (lf 3440961)) (node (lf 8043618172539944263818) (lf 1679561) (lf 127008761233574) (lf 3211639)) (node (lf 1368103) (lf 13758980237) (lf 64329148424243) (lf 128653330300956)))) (node (node (node (node (lf 4764852231) (lf 133051511095326) (lf 4764852231) (lf 4764852231)) (lf 102816082665643) (lf 53331750412365) (lf 991347)) (node (node (lf 113811198828687) (lf 113262180548666) (lf 113811198828687) (lf 113811198828687)) (lf 32439284424723) (lf 1761367) (lf 3293453)) (node (node (lf 118208171532423) (lf 15369764960) (lf 118208171532423) (lf 118208171532423)) (lf 35738222026805) (lf 139103322218709) (lf 3277139)) (node (lf 12953313437) (lf 1035941177416278150) (lf 130307900334251) (lf 102264245534736))) (node (node (node (lf 900812294115631238) (lf 15033172003) (lf 900812294115631238) (lf 900812294115631238)) (lf 12684992683) (lf 123709085573265) (lf 8120901689)) (node (node (lf 7674638247921714299016) (lf 123158187999296) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 93091568025198314593337364) (lf 66526963769429) (lf 3408159)) (node (node (lf 17044376608787) (lf 16912449637) (lf 17044376608787) (lf 17044376608787)) (lf 139101174472885) (lf 123709890961617) (lf 3539297)) (node (lf 15101075609) (lf 14564270217) (lf 132507057873101) (lf 11678187544))) (node (node (node (lf 7453250302387237781643) (lf 12483674170) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 96768768655502) (lf 63228026216531) (lf 1990843)) (node (node (lf 14161207443) (lf 16912449603) (lf 14161207443) (lf 14161207443)) (lf 11437233557518980268054) (lf 136903762026649) (lf 3326259)) (node (node (lf 87421711769739) (lf 138555109113976) (lf 87421711769739) (lf 87421711769739)) (lf 106115557171377) (lf 1908965) (lf 3285391)) (node (lf 368681) (lf 1053962173398221003) (lf 132507057856689) (lf 86871887822876))) (node (node (node (lf 43432789811215) (lf 12885426230) (lf 43432789811215) (lf 43432789811215)) (lf 106114751783057) (lf 7852433491) (lf 139104664395965)) (node (node (lf 17044108140563) (lf 126458199326806) (lf 17044108140563) (lf 17044108140563)) (lf 136902151184537) (lf 1810525) (lf 3547567)) (node (lf 33537051025429) (lf 1876173) (lf 132506789404873) (lf 3449251)) (node (lf 1035920284480454790) (lf 15906611405) (lf 134706483716307) (lf 138548935098396))))) (node (node (node (node (node (lf 286727) (lf 102265185058846) (lf 286727) (lf 286727)) (lf 7046897705) (lf 1504246261309063238) (lf 68727329415221)) (node (node (lf 96216999387275) (lf 15033172022) (lf 96216999387275) (lf 96216999387275)) (lf 132503030833297) (lf 7852433429) (lf 3227907)) (node (node (lf 30238650327059) (lf 138552827412566) (lf 30238650327059) (lf 30238650327059)) (lf 1116998273120665752) (lf 68725718605853) (lf 3293509)) (node (lf 8117414155484147122316) (lf 56630151012359) (lf 136905372803241) (lf 3416479))) (node (node (node (lf 10134610055) (lf 442403) (lf 10134610055) (lf 10134610055)) (lf 129204361715851) (lf 62127843434513) (lf 942167)) (node (node (lf 7600842271574581174406) (lf 15369453626) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 837768498751226002) (lf 119311441748167) (lf 3424531)) (node (node (lf 31337759301653) (lf 136354475212896) (lf 31337759301653) (lf 31337759301653)) (lf 68723570860061) (lf 139103053652125) (lf 3391835)) (node (lf 12953313425) (lf 7047094345) (lf 129207851638955) (lf 123154966773776))) (node (node (node (lf 5033287691) (lf 15704342563) (lf 5033287691) (lf 5033287691)) (lf 15906250925) (lf 132506252353737) (lf 136904835801273)) (node (node (lf 3422740499) (lf 136352327729216) (lf 3422740499) (lf 3422740499)) (lf 12685090997) (lf 103972048106303450790821912) (lf 3178789)) (node (node (lf 32437539397643) (lf 136354877866086) (lf 32437539397643) (lf 32437539397643)) (lf 7084401006900703232156) (lf 1859683) (lf 3178857)) (node (lf 1008911880251703440) (lf 58829979639883) (lf 139104127393965) (lf 117657945423896))) (node (node (node (lf 112710479093899) (lf 14631157850) (lf 112710479093899) (lf 112710479093899)) (lf 62125695672337) (lf 133605092925651) (lf 2072701)) (node (node (lf 1220629) (lf 15369617486) (lf 1220629) (lf 1220629)) (lf 66524816023607) (lf 1794139) (lf 3391803)) (node (lf 120407060603019) (lf 581699) (lf 128108608643271) (lf 3482023)) (node (lf 1417385) (lf 6241755211) (lf 132506990543024) (lf 105563585773596)))) (node (node (node (node (lf 1335431) (lf 119857371365406) (lf 1335431) (lf 1335431)) (lf 12416589993) (lf 114912858300559) (lf 136905641320629)) (node (node (lf 113811198713999) (lf 15704342582) (lf 113811198713999) (lf 113811198713999)) (lf 7084346957107568115856) (lf 14832836821) (lf 3350935)) (node (node (lf 47832447049751) (lf 126458467762266) (lf 47832447049751) (lf 47832447049751)) (lf 1414163272303001626) (lf 105181121517887267174711324) (lf 3342663)) (node (lf 157232243326990) (lf 127008023060679) (lf 1925227) (lf 3383707))) (node (node (node (lf 13355901063) (lf 12886237248) (lf 13355901063) (lf 13355901063)) (lf 3288703019) (lf 123709085573325) (lf 712759)) (node (node (lf 10035389073414974177288) (lf 133053390143546) (lf 10035389073414974177288) (lf 10035389073414974177288)) (lf 3825639475) (lf 118761685926086) (lf 3522841)) (node (node (lf 10330573028832560988168) (lf 15705350250) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 68723570810909) (lf 9298167940976811278492) (lf 3244381)) (node (lf 12953297049) (lf 14027399367) (lf 68727060930667) (lf 133050571571216))) (node (node (node (lf 11476770955) (lf 16241279011) (lf 11476770955) (lf 11476770955)) (lf 97318524510351) (lf 8265082710607389065360) (lf 136904768684216)) (node (node (lf 5570453523) (lf 14630469699) (lf 5570453523) (lf 5570453523)) (lf 16443220149) (lf 123709622509769) (lf 3309861)) (node (node (lf 32437673615371) (lf 136355146301546) (lf 32437673615371) (lf 32437673615371)) (lf 1581121) (lf 1089997568963535010) (lf 3359083)) (node (lf 811043) (lf 120410416455883) (lf 9298240007367613317292) (lf 15369175064))) (node (node (node (lf 774704907479523466) (lf 15436464230) (lf 774704907479523466) (lf 774704907479523466)) (lf 62126769446929) (lf 133605361377491) (lf 1711436585126035516)) (node (node (lf 10182981059645553156114) (lf 133054732320846) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 35737953443865) (lf 1558296054712647706) (lf 3350935)) (node (lf 102815008776331) (lf 630857) (lf 127558852821190) (lf 3309941)) (node (lf 1876141) (lf 14027432139) (lf 7852679267) (lf 123155772080156)))) (node (node (node (node (lf 89070240874630) (lf 126454441230366) (lf 89070240874630) (lf 89070240874630)) (lf 58827831877675) (lf 114363102445710) (lf 9150688575524852891828)) (node (node (lf 96217938911367) (lf 16912449590) (lf 96217938911367) (lf 96217938911367)) (lf 8855301943827363070096) (lf 14832803989) (lf 3383707)) (node (node (lf 118208171548823) (lf 136354072559706) (lf 118208171548823) (lf 118208171548823)) (lf 12550758555) (lf 123709890977949) (lf 3457359)) (node (lf 87421510402190) (lf 127007486173319) (lf 1630362445917274154) (lf 10939924496))) (node (node (node (lf 40133852274697) (lf 14362632278) (lf 40133852274697) (lf 40133852274697)) (lf 7315365933) (lf 132505178595529) (lf 8121131097)) (node (node (lf 11879456911) (lf 113262583201856) (lf 11879456911) (lf 11879456911)) (lf 7852204085) (lf 1777753) (lf 3490077)) (node (node (lf 14564139161) (lf 16242221170) (lf 14564139161) (lf 14564139161)) (lf 103916399665309) (lf 193520556802136) (lf 3473761)) (node (lf 15101075613) (lf 14564335817) (lf 110016824868412175078228012) (lf 86871619387416))) (node (node (node (lf 11476885643) (lf 16912449571) (lf 11476885643) (lf 11476885643)) (lf 96768768688294) (lf 8855446076609772716176) (lf 2072763)) (node (node (lf 14161191059) (lf 16107044931) (lf 14161191059) (lf 14161191059)) (lf 3825655847) (lf 119311441666201) (lf 3162419)) (node (node (lf 50031738707979) (lf 138554572243056) (lf 50031738707979) (lf 50031738707979)) (lf 175926223011888) (lf 893029) (lf 3539307)) (node (lf 1859747) (lf 129207314800843) (lf 1657386792527724592) (lf 133051108442136))) (node (node (node (lf 43431850270731) (lf 16644423800) (lf 43431850270731) (lf 43431850270731)) (lf 106114751783081) (lf 1089990970819895442) (lf 16980484317)) (node (node (lf 954862087250813074) (lf 123159664394326) (lf 954862087250813074) (lf 954862087250813074)) (lf 136902151184565) (lf 121510733439179) (lf 3473729)) (node (lf 8043618171440365453450) (lf 1745097) (lf 1908841) (lf 3252619)) (node (lf 127005338443943) (lf 14832771277) (lf 7718199347) (lf 131951865233436)))) (node (node (node (node (lf 4765048839) (lf 136350046027806) (lf 4765048839) (lf 4765048839)) (lf 96218878664843) (lf 53331750412361) (lf 991335)) (node (node (lf 6420178585566483398790) (lf 117660227125306) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 63225878437907) (lf 5973401683) (lf 3326221)) (node (node (lf 711652314142883974) (lf 126458870415456) (lf 711652314142883974) (lf 711652314142883974)) (lf 35738222026797) (lf 123709890928797) (lf 3293523)) (node (lf 15100797085) (lf 1035945575462789254) (lf 15906726059) (lf 105562780467216))) (node (node (node (lf 900812294652502150) (lf 15033720928) (lf 900812294652502150) (lf 900812294652502150)) (lf 11611234445) (lf 132505178595473) (lf 66527500640313)) (node (node (lf 1204243) (lf 126456722931776) (lf 1204243) (lf 1204243)) (lf 12416622771) (lf 53332287332377) (lf 3440927)) (node (node (lf 17044376608779) (lf 16913309820) (lf 17044376608779) (lf 17044376608779)) (lf 106115557073053) (lf 15101305049) (lf 3162467)) (node (lf 15101075601) (lf 8560262142083443769480) (lf 132507057873069) (lf 10200989720))) (node (node (node (lf 1155085) (lf 12886327360) (lf 1155085) (lf 1155085)) (lf 96218677297294) (lf 50033618214931) (lf 1925339)) (node (node (lf 12013756563) (lf 117661569302606) (lf 12013756563) (lf 12013756563)) (lf 1515577) (lf 136904298930377) (lf 3473717)) (node (lf 120407194837147) (lf 12953559225) (lf 1941733) (lf 3375473)) (node (lf 10773348927599370633250) (lf 1053955576194228362) (lf 132507057660081) (lf 10940022812))) (node (node (node (lf 43432789794827) (lf 548918) (lf 43432789794827) (lf 43432789794827)) (lf 132504104607919) (lf 5704933397) (lf 1139544861982818492)) (node (node (lf 17044108140551) (lf 128657222615126) (lf 17044108140551) (lf 17044108140551)) (lf 136901614182553) (lf 53332555817045) (lf 3178821)) (node (lf 51131384569883) (lf 1876181) (lf 132506789404841) (lf 3187075)) (node (lf 1035923583015338118) (lf 14832738445) (lf 16309313747) (lf 10603487262))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 105563719991326) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 11879653543) (lf 1504246261309063182) (lf 112434528969722038816768052)) (node (node (lf 113809185431691) (lf 827446) (lf 113809185431691) (lf 113809185431691)) (lf 132504104607913) (lf 14564368595) (lf 3260675)) (node (node (lf 47830836371475) (lf 123159932829786) (lf 47830836371475) (lf 47830836371475)) (lf 1531963) (lf 68725987057749) (lf 3342661)) (node (lf 1302559) (lf 98531217821732469624815622) (lf 8855486620552901755048) (lf 3473789))) (node (node (node (lf 11208351879) (lf 1335350) (lf 11208351879) (lf 11208351879)) (lf 8633913991695816810658) (lf 62128917192781) (lf 942135)) (node (node (lf 1187857) (lf 126456320278586) (lf 1187857) (lf 1187857)) (lf 1089970077883973778) (lf 119311441748119) (lf 3326229)) (node (node (lf 48932092846103) (lf 138553498501216) (lf 48932092846103) (lf 48932092846103)) (lf 68723839311925) (lf 9298167940976811344076) (lf 3473755)) (node (lf 15100797073) (lf 7047159881) (lf 15772246187) (lf 126453501706256))) (node (node (node (lf 2885902347) (lf 15704809578) (lf 2885902347) (lf 2885902347)) (lf 15906349229) (lf 123709085524113) (lf 136905574121688)) (node (node (lf 5570224147) (lf 138551351017536) (lf 5570224147) (lf 5570224147)) (lf 12416622741) (lf 123709622509781) (lf 3195173)) (node (node (lf 50031738724379) (lf 138553901154406) (lf 50031738724379) (lf 50031738724379)) (lf 9298023808194401697948) (lf 106994141352965631956762658) (lf 3211625)) (node (lf 1008911880117485712) (lf 50033081278475) (lf 9298240007368016167084) (lf 119856968712216))) (node (node (node (lf 112710479126669) (lf 15033811040) (lf 112710479126669) (lf 112710479126669)) (lf 35737416572945) (lf 118211795902611) (lf 1711436585663037532)) (node (node (lf 15944596496403) (lf 126457662455886) (lf 15944596496403) (lf 15944596496403)) (lf 66524279136281) (lf 51133398212635) (lf 3506491)) (node (lf 120409073885339) (lf 614467) (lf 128108608643239) (lf 3506545)) (node (lf 1482921) (lf 7315497035) (lf 132506722107568) (lf 113260167282716)))) (node (node (node (node (lf 1204363) (lf 123155906297886) (lf 1204363) (lf 1204363)) (lf 15637815465) (lf 114912858267791) (lf 139104933028053)) (node (node (lf 96217938911371) (lf 16107044918) (lf 96217938911371) (lf 96217938911371)) (lf 8855234388183685070992) (lf 16443449557) (lf 3482023)) (node (node (lf 84023517546404981246148614) (lf 128657491050586) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 1414163272302936090) (lf 123709890978005) (lf 3162443)) (node (lf 10671579287) (lf 118210990497927) (lf 59930564976683) (lf 83572547584016))) (node (node (node (lf 13356032135) (lf 13825064995) (lf 13356032135) (lf 13356032135)) (lf 4094009387) (lf 132505178595533) (lf 13798705061769037660214)) (node (node (lf 10035389090457605750796) (lf 136351925076026) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 3557187605) (lf 118761685926038) (lf 3244315)) (node (node (lf 12416393367) (lf 16107044965) (lf 12416393367) (lf 12416393367)) (lf 95509714816837451367415836) (lf 9298154428528259072156) (lf 3318163)) (node (lf 15100780697) (lf 14564270279) (lf 68726792478797) (lf 136349106503696))) (node (node (node (lf 10403045515) (lf 16241680498) (lf 10403045515) (lf 10403045515)) (lf 97318524477583) (lf 8855378520966094717072) (lf 2072819)) (node (node (lf 82814444134824463330082835) (lf 15033172035) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 16443154581) (lf 136904298930391) (lf 3326245)) (node (node (lf 50029859659787) (lf 138554169589866) (lf 50029859659787) (lf 50029859659787)) (lf 1441187618913452080) (lf 1089999767986790562) (lf 3391851)) (node (lf 1368227) (lf 129206509478091) (lf 1974385) (lf 126454038577176))) (node (node (node (lf 918828892453732493) (lf 15704899690) (lf 918828892453732493) (lf 918828892453732493)) (lf 106114751783085) (lf 120410953375891) (lf 14020088509751603462204)) (node (node (lf 99516339626131) (lf 136353267253326) (lf 99516339626131) (lf 99516339626131)) (lf 66524816023593) (lf 1558296054712582170) (lf 3375425)) (node (lf 120407194820747) (lf 696393) (lf 127558852821158) (lf 3342709)) (node (lf 1876149) (lf 14832738507) (lf 7852679251) (lf 15369207836)))) (node (node (node (node (lf 4764803079) (lf 128653464518686) (lf 4764803079) (lf 4764803079)) (lf 58827831861259) (lf 113813011087502) (lf 9298262528114529304756)) (node (node (lf 113810124955783) (lf 105565599039546) (lf 113810124955783) (lf 113810124955783)) (lf 1466419) (lf 16443416725) (lf 3424519)) (node (node (lf 118207768879239) (lf 138553095848026) (lf 118207768879239) (lf 118207768879239)) (lf 846779546229620890) (lf 121510733455517) (lf 3539279)) (node (lf 10671595673) (lf 127008023044231) (lf 1630361895557480490) (lf 11678122000))) (node (node (node (lf 9740205152083120300038) (lf 14630469667) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 7315234829) (lf 114912858284177) (lf 8121131065)) (node (node (lf 14026940559) (lf 117660629778496) (lf 14026940559) (lf 14026940559)) (lf 4094074901) (lf 66526963769431) (lf 3522845)) (node (node (lf 7969822186296669536392) (lf 16643981413) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 103916399599773) (lf 193520556802128) (lf 3490145)) (node (lf 12953264273) (lf 15638077641) (lf 110016824881924623227781164) (lf 10200834072))) (node (node (node (lf 13624369291) (lf 16912769148) (lf 13624369291) (lf 13624369291)) (lf 792729753094504590) (lf 1728595) (lf 1990891)) (node (node (lf 10403111059) (lf 16241279043) (lf 10403111059) (lf 10403111059)) (lf 3825655831) (lf 136903762043033) (lf 3277107)) (node (node (lf 85231410240267290920763402) (lf 136355683172466) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 175926222979120) (lf 958565) (lf 3244397)) (node (lf 368675) (lf 120410416439435) (lf 1657386792259289136) (lf 136349643374616))) (node (node (node (lf 17043571204103) (lf 16912859260) (lf 17043571204103) (lf 17043571204103)) (lf 97318524493969) (lf 1089990970954113170) (lf 16980484285)) (node (node (lf 954862087519248530) (lf 14362124374) (lf 954862087519248530) (lf 954862087519248530)) (lf 136901614280857) (lf 14698504347) (lf 3506497)) (node (lf 8043618172539877081226) (lf 1876169) (lf 108807751456828358694338600) (lf 3342711)) (node (lf 127005338427527) (lf 15906513101) (lf 16443662563) (lf 133051376877596)))) (node (node (node (node (lf 79187223900077411688054791) (lf 138549069316126) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 129204361732267) (lf 44535523123217) (lf 991319)) (node (node (lf 7600770206283894702214) (lf 119859250413626) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 92487031301390908245950482) (lf 5973401623) (lf 3244303)) (node (node (lf 963853893275631750) (lf 128657893703776) (lf 963853893275631750) (lf 963853893275631750)) (lf 35738222026781) (lf 139103322218701) (lf 3342675)) (node (lf 10671562897) (lf 5973286983) (lf 130307900137643) (lf 113259361976336))) (node (node (node (lf 1138699) (lf 1876131) (lf 1138699) (lf 1138699)) (lf 15906218155) (lf 132506252353741) (lf 13872496542763149099064)) (node (node (lf 1543675923) (lf 128655746220096) (lf 1543675923) (lf 1543675923)) (lf 12685058227) (lf 66526963769417) (lf 3473695)) (node (node (lf 32437673631771) (lf 128658296356966) (lf 32437673631771) (lf 32437673631771)) (lf 139101174472877) (lf 15101305041) (lf 3195235)) (node (lf 864778000343957648) (lf 1663051) (lf 139104396091597) (lf 102264782405656))) (node (node (node (lf 9887797121270329483274) (lf 1425475) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 1450033) (lf 63228026183699) (lf 1925307)) (node (node (lf 14161240211) (lf 119860592590926) (lf 14161240211) (lf 14161240211)) (lf 35737953558581) (lf 136904298930329) (lf 3359031)) (node (lf 102814874558611) (lf 12953559217) (lf 2007269) (lf 3408241)) (node (lf 1384611) (lf 1053962173263995018) (lf 132506789224625) (lf 11678220316))) (node (node (node (lf 43432789794823) (lf 13825065014) (lf 43432789794823) (lf 43432789794823)) (lf 132503030849681) (lf 6241853525) (lf 3162371)) (node (node (lf 30238650343447) (lf 131955757547606) (lf 30238650343447) (lf 30238650343447)) (lf 864792845361676440) (lf 53332555817037) (lf 3195205)) (node (lf 10478020865789331144716) (lf 125358554317000) (lf 136904835915977) (lf 3219847)) (node (lf 1384489) (lf 8707854109071898132620) (lf 1099011914909499570) (lf 10940039198))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x21724aec46d0959 0x10124afc79704da 0xed41bf49618842 0x25961c084ac92c7) (w 0x1bbc4b3c78d0d71 0x1bba4b5c18912d3 0x25a41aa496d8f1a 0x25c60a8818892df)) (q (w 0x1bda37cc6930df1 0x25ce36083570d22 0x15b24bac1511141 0x13541bf49778a92) (w 0x25e64b3873089ab 0x1e4a371c78d0dc5 0x162a4bdc8190856 0x9420a497d8416))) (q (q (w 0x26061f6896292ff 0x1e343ae4983882a 0x10c421b837e930b 0x26261e8837e930f) (w 0x1d5a4c5c6930d85 0xdc42da87010eea 0x1d5e18f87f48b6b 0x12c24c6c42b0a71)) (q (w 0x5440c5498f822e 0x264e30f88629323 0x18b4449499590ea 0x188444049978c3e) (w 0x105a4ccc9971206 0x188444549839306 0x18ac4a2499b8c3a 0x175a4cec99b1126)))) (q (q (q (w 0x1d741ab85390c7a 0x1b5231ec6ef0e62 0xa7c36286d58efa 0x15a42c4499f83ba) (w 0xc841a849a18762 0x269616486189347 0x269e2f383f70bc5 0x26a61d683b50961)) (q (w 0xa924d5c0ff0319 0x1b8c37749ad857a 0xc841a9830b135f 0x26ce24389809363) (w 0x26d63c187850e65 0x26de42c809b10fd 0x215c43b808f0029 0x26ee34a87809373))) (q (q (w 0x1bdc4dec7390e6d 0x1c524e0c537137f 0x26ec35c47158eca 0x27164bc85369387) (w 0x271e3c187850de1 0x59400a49c986aa 0x1e3439149cb82c2 0x1b9a4e7c731139b)) (q (w 0x1e1437249d18d22 0x1ca24e9c6bb0dcb 0x272c44f49d193a2 0x20e400a49cb9056) (w 0x59c0af81631073 0x27343c041679396 0x275642b80149397 0x52416c82d0029))))) (q (q (q (q (w 0x20ac00a483d907a 0x275e1c884109057 0x276628f851b06fd 0x219a26ac4cb09a9) (w 0x5c24edc8e10136 0xdfa0b8c173001e 0x20fc00a4173885a 0x1b7a4eec37f107f)) (q (w 0x261435c46df8f1a 0x23bc310887e8d73 0x22dc316887a93bf 0x200c316880a93c3) (w 0x209e413801493c7 0x240a4f2c21d04b1 0x279e45b888105ca 0x224a4f4c62d1129))) (q (q (w 0x12de4428881096e 0x1b023c1c7850f05 0x135c32546918d22 0x27ae10581f08d83) (w 0x221445d82e51249 0x27be04d825893db 0x20d647c883503e1 0x7c24f8c6fd06e1)) (q (w 0x266242bc93d10ae 0x207249ec4d109be 0x1b3a4f9c8030c42 0x192a346c1dd0d1a) (w 0x18344f546cf8c12 0x73c325864d0abe 0x27d64df835493d7 0x5b44fbc08f0329)))) (q (q (q (w 0x27ee04d819493f3 0x21ec4fec6211189 0x2214310892493ff 0x280e13e83629403) (w 0x1c424ddc9bb0e21 0x281e3988a058f1a 0x1e143924a098812 0x251c2bc89549417)) (q (w 0x283e22d84ec941b 0x284643b827d12a9 0x1afa509c6090c8d 0x285e2048a158e2a) (w 0x286647f857911f5 0x27250dc2dd0c95 0x287620a841100a6 0xfbc288817100b5))) (q (q (w 0xc8418f87fa943f 0x1fdc18f88ac9443 0x1f7c19588769447 0x289e4b9818c944b) (w 0x52514c8230029 0x88412c48319062 0x14941a181849457 0x132c23384ae945b)) (q (w 0x178c1db8588945f 0x188c4804a318bca 0x4fc3f84a338c52 0x192251ac8a7102a) (w 0x179a51bc55b0abe 0x115251cc3b50772 0x105420b83b507da 0x28f634787629477)))))) (q (q (q (q (q (w 0x1fb44938505120d 0xdd41bc8454947f 0x1e363c6874c9483 0xc02521c3950829) (w 0xc0a180c30503ce 0xf7a181c1e503d6 0x16ac2f1430587da 0x178c1fb85ca948b)) (q (w 0x291e0f482110bce 0xd4a524c20d0519 0x15742e54a4b938e 0x293e3778352949b) (w 0xd4c528c9af0619 0x29563be867e94a7 0x295e0ee80070d8a 0x1a52cc25f0bc9))) (q (q (w 0xe7233fc6810cfe 0x1d342ca4681875a 0x296e3c1875e8e9b 0x10523a6c6950e99) (w 0x1a042094a5d805a 0x26bc1aa4681882e 0x298611c822a94bf 0x298e17182e50fad)) (q (w 0xd8a532c9af061d 0x7940f382870696 0x299e17188788697 0x1ba2534c43506fd) (w 0x16ac33646938d26 0x29ae19287ea8dd3 0x1532536c3250cd5 0x1e022a6c1d50ab2)))) (q (q (q (w 0x142c3334a6f8dc6 0x29ce1ea841694e3 0x1bd2388c9850e21 0x84c12e468f8d1e) (w 0x1a3e3478762930b 0x9623b1c7650ea1 0x96253ac23b0482 0x1e143a74a77840e)) (q (w 0x17762ee85c88e9f 0x1c6637e877d0e31 0x150a387c77d0e1d 0x26c5144a798872) (w 0x257c4384a7b812e 0x29fe2d6866c94fb 0x652173c2e71189 0xe6a540c0970056))) (q (q (w 0x12cc2578a83875e 0x13341c484b0950b 0x2a262d685d4950f 0xdfa545c391082d) (w 0xc943f24a8d8a22 0x2a46246837e951f 0x2a4e1fa89a9095e 0x104254ac09b0825)) (q (w 0x7ac14a4a978712 0x26ce4d984b09533 0x17842f2820f0b11 0x131c266837e9537) (w 0x2a7e1c984b2953b 0x2962550c4dd06fd 0x12241bf4a598b56 0x193416486169547))))) (q (q (q (q (w 0x143c5464aa58c8e 0xa4c0f28290951b 0x15d430086468523 0x192c10885868527) (w 0x83c3264aa78c8e 0x97410e8295041a 0x89412e4aa984b6 0x5ce21981729557)) (q (w 0x52556c09b082d 0x1e0433647b98f72 0x295437e46958d2a 0xc437ec371000e) (w 0x4b407580e7006a 0xa6c52b40318256 0xb3430c40358532 0x77c00a42998cf6))) (q (q (w 0xa6e222837e83bf 0x19ee323855f1549 0x295647981470fd1 0xe622a5c5590a95) (w 0x27d429a4aaf875e 0x14ac1bc852c93eb 0x14b639c87668a57 0x263a558c46d095d)) (q (w 0xf54208498f89aa 0x191c108864a9567 0x2ade13d8258956b 0x62455cc9790a69) (w 0x2af608081889577 0x62a55fc7850d75 0x2b06190830d13a6 0x2b0e1e083c70df9)))) (q (q (q (w 0x2b161db83ad0ae1 0x12ba563c9d3061d 0xcac1a94ac9899e 0x150c0d9844e9597) (w 0x172a566c37906ea 0x1a5439145cb87f6 0xa1c2f1469589d6 0x101c5038532959f)) (q (w 0x16b42c84ad18842 0x8c1d9803c95a7 0xece2bc85e68047 0x25c4392cabf0e49) (w 0x2a8255fc15109de 0x10fc14d4aa189b2 0xf140a084ee8537 0x178412285ca95ab))) (q (q (w 0x1d943934ad78bce 0x8740f847518ea2 0x2b660fb81f5002a 0x28e42f185c306fd) (w 0x197432b847495b7 0x2b7e4bc853895bb 0x1ec2118ae18316 0x2b9609f818895c7)) (q (w 0x13ba573c3910965 0x29dc12e4ae98a02 0x10540138a1c94ef 0x2bb64e7853495d7) (w 0x257c1ab4aef89da 0x14b6296873695e3 0x15b42b9820b03f1 0x281c20247379046))))))) (q (q (q (q (q (q (w 0x21b2579c5391047 0x2b7c0c44af58c56 0x2bd657a885895bf 0x216257bc4210ba1) (w 0x18744364af98c56 0x14e257ec87515f7 0x10844384aff883a 0x2c0e31488629603)) (q (w 0x2c16305861d10e9 0x21d4583c62110b1 0x1c1e38383709613 0x191a585c9c70cd9) (w 0x25e40c445d98bb2 0x1cec37c8aca92f3 0x12b401684ae961b 0x2c4620c8410961f))) (q (q (w 0x2c4e20980290821 0x2c56431862910d9 0x14ca58bc3250619 0x2c6e2e88b198a5a) (w 0x12b2388c7110ba1 0xe7258ecb0f0736 0x2a9a58fc4111626 0x133c2a14b21899e)) (q (w 0x2c964e785369647 0x2c9e1fd83f70a85 0x2c0a2ecc5d90a85 0x1932594c37f08ca) (w 0x2cae2c0856f0412 0x2cb6431862d10b1 0x199a380c70106e1 0xe62597c5d114b6)))) (q (q (q (w 0x2cc62b6856f005e 0x25f62b6897d0ae5 0x14da599c5790c8d 0x18043354b358e62) (w 0x2ce60d98796966f 0x2ce259dc15109dd 0x1c141b84b39884a 0x2cf62678b1c8e0b)) (q (w 0x1bec07c86c30319 0x101c50385368d87 0xdc259fc42300f6 0x282429c47198e32) (w 0x1ca639c87289413 0xd4c391c96d0e45 0x2c36586853492db 0x19aa5a0c3910959))) (q (q (w 0x15e42f04b4394de 0x2d1e03d818a968b 0xd5a5a4c3810811 0x285c0c54b4b85c6) (w 0x7542a54a1780f6 0x7e60e781f88a97 0x18520fec1cf03f9 0x157c30b46158abe)) (q (w 0x153e0ea854e8c2f 0x89a153c1d3054d 0x744115422783a2 0x8a60e882288457) (w 0xaa20fdc1cf03f5 0x156c4d042a983a6 0xa960e982a49343 0x18624d2c55f1349))))) (q (q (q (q (w 0x15742e446198abe 0x161e2ad85868b93 0x17322c5c55b0b15 0x15742e345cd8aba) (w 0x16262ad85888b8f 0x29f24d6c1d31359 0x24453d4a7d869a 0x29860e88a6094f7)) (q (w 0x86214cc4930531 0xd941c342198392 0xf2e1b383ca870f 0x181a2bbc5530aed) (w 0x72c14f46078aae 0x16de2aa85b6853f 0x151a230c36908c1 0x4445174547839a))) (q (q (w 0x28b60358a2c945f 0x2aaa2eec55d0bb9 0x72c4cf4aab811e 0x2b3628e8acc933f) (w 0x287a56cc1d115b1 0xd9c5614a1f8a42 0x2aa60478aa89587 0x1a344c689000d)) (q (w 0x1a0c003468b8d16 0x1a1634280068d07 0x7a003c687000d 0x1a94067401f8d2e) (w 0x1a1e36281dc819f 0x77234bc6c703b9 0x1b2c0ee46a58d92 0x77636681dc8d8b)))) (q (q (q (w 0xdc215dc6dd0575 0x1c0c1b846c78dfe 0x1b263b9862e86e3 0x18ba365c7770c5d) (w 0x1e14359462f8ee2 0x1aae3bd86aa8d67 0x33a00fc77b003d 0x1d9435040cf8ef6)) (q (w 0x1ad639c86b48d43 0x1ab2351c6fb0d45 0x1bec35b46ad8df6 0x1b363be873c8d6f) (w 0x18ba36ec77d0e11 0x1dfc39f462f8efa 0x1a0e3bf86828df7 0x1b1a34bc77f0d2d))) (q (q (w 0x1dd434246c78efe 0x1a963ba86a48d0b 0x1d0237fc7750e01 0x1d6c00347018eb6) (w 0x1b163ad86c4800f 0x1a6a1b8c75b06e1 0x1cbc38e469b8e5e 0x1a2639786888e07)) (q (w 0x1a62382c72f0e09 0x1bb434e46998dda 0x1a9e37686a68d3b 0x1baa36dc6ed0db5) (w 0x1bb434546eb8dda 0x73e0e780148d17 0x520f1c1e30029 0x74400a41d583aa)))))) (q (q (q (q (q (w 0x74e0e9801483a3 0x520f0c1e10029 0x210c00a46ed8ffe 0x1c7642780148e13) (w 0x52397c84b0029 0x214c00a47398fba 0x1cfe42380148e7b 0x7c200ac7950029)) (q (w 0x440f8400d801a 0x4e00981f08023 0x7c62a8836b0a8d 0x26822a3c5590a9d) (w 0x157c14c454f8416 0x17761fb85dc8533 0x2ca23a0c3fd143d 0x1c4a3adc86d10d6))) (q (q (w 0x1b9418647659416 0x1dce0a38b168ee3 0x1da43bac98b12e1 0x2bf44d6864a8eef) (w 0x2c5426384af01b2 0x196c2ff886b06fe 0x21b458286570a96 0x1d6e3ad886b06fe)) (q (w 0x1dee008800d03a5 0x1eec40081511579 0xd4a3bec1af033a 0x51c3ef477f863e) (w 0x1e1627d852109da 0x1dcc1928a5f10b9 0x17943ef825f06c2 0x10fc2a183fb0a42)))) (q (q (q (w 0x1e564358aa70c96 0x1e543eec4cf1605 0x196c14b887710b6 0x152c43685ff0c9e) (w 0x2bf432b88650eb6 0x13c42c7866c8f2b 0x1b8c4e68783061e 0x21741aa86ef0de2)) (q (w 0x97c1b08325028e 0x21dc32d85e510b6 0xfec29089d90fbe 0x192c21f854309f6) (w 0x21bc3ad886b154e 0x1e543ee84570cae 0x13c6432886d15fa 0xd843cac3fb0bc9))) (q (q (w 0x10b458e8b028fff 0x1c0c36c48438a86 0x18a423e829f08c2 0x30c4e687850c56) (w 0x1a4c0c08773055e 0x19ac3c587810d6e 0x14843ef8147064a 0x17ac421886509f6)) (q (w 0x21dc300875b10da 0x216c2788afd0c12 0x21b457e87dd0cb6 0x11f618485948187) (w 0x1d6e1aa868f0ba9 0x30e27885f90185 0xc3c277858f0cdd 0x13c63728a0b0f06))))) (q (q (q (q (w 0x2c0a337c7250315 0x196406147859646 0x1dc63b886ba8187 0x102c3eeca150315) (w 0x211e02983de9087 0x2652425c4150822 0x2932427c4c71542 0x214e2f085e7048a)) (q (w 0x106421d895f0ba9 0xca6194868c9343 0x51c33689cb09dd 0x2b3250ac3250a0a) (w 0x16b450a87df109e 0x21841e2885b10e2 0x193c43b865910ca 0x21bc435837f0cb6))) (q (q (w 0x40455f4a1f8cae 0x1f7c40087bb0a0a 0x297e0da81a90376 0x2c24566c60b1665) (w 0xdfc0618a1f109e 0x2d045964a1f90d6 0x270c3364afd8912 0xc942828147157a)) (q (w 0x6ec3ef88010f76 0xd5255ec1b50352 0x2684581c3210d1e 0x268621d885d12be) (w 0x218c582c4651681 0x21c42d689a1157a 0x21bc57e854314f2 0x195c50f884f10ee)))) (q (q (q (w 0x193c435837f0186 0x1964432865b10b6 0x26862828ad4909f 0x15c250fca3d0ba9) (w 0x2c2c1aa4abd95d6 0x2bf659c87de95d7 0x19a258bc0db08e5 0x275c4304b2994b6)) (q (w 0xd5259cc3bf078a 0x345144b4d84be 0x632514c0110026 0x1f742034b4f9316) (w 0x5d25a8c07b0fbb 0x10943ee4b538016 0x2d5e0a88b5580f6 0x28543ef819d1002))) (q (q (w 0x21c443085ad078a 0x110421f842d0f2e 0x216c43b865710de 0x10fe427864f0cb6) (w 0x2cb25acc57915ad 0x2baa5adc86f1672 0x17842f385ab04be 0x16b450a4aeb8af2)) (q (w 0x2d643ef887116bb 0x21dc437886b0a42 0x2bac2d6887096bf 0x2d861908505142a) (w 0xb8c17482ed133d 0x13cc1a9821508ba 0x282c377830f061a 0x1aec4b381510dca)))))))) (q (q (q (q (q (q (q (w 0x1f7c0ce877d1002 0x297c42e832116c2 0x2c8c26f88630f76 0x10fc5ad8b5f0a86) (w 0x196c43b885b1612 0x21bc2f588690c9e 0x30e42780c30cae 0x30e061865910c9)) (q (w 0x102221fc4d91599 0x2b0a1c2c079070a 0x272c276445d88be 0x199c4dd84048efb) (w 0x21d2427c5ad078a 0xf1434a49bb8c36 0x189443146958b5a 0xbd417c8a2894bf))) (q (q (w 0x1c942764ac390d6 0x2d7e2d585e496b7 0x21b25b0c25f0cda 0x1df43354b638c46) (w 0x2d96192877d828e 0xd625b3c7150815 0x13b21acc78b0df2 0x2da633587730be6)) (q (w 0x2dae0c4896906a5 0x2db6439862710b1 0x27243354b6f8186 0x272630185050656) (w 0x73a5b8c0f90961 0x14145b24b73804e 0x2dd63c1866896cb 0x1dca5bbc5ad0ba1)))) (q (q (q (w 0x14142fa85ef1686 0x2de62bc8b309687 0x2d1a5bdc457095d 0x18043254b7d82a2) (w 0x51c5b44b7f85ba 0x1a3c2eb4b698a0a 0x14142764b8186ae 0xa42594b838282)) (q (w 0x28a64358a28970b 0x13aa38cc71908c1 0xe1a5c3c457078a 0x26f42994b898036) (w 0x2e3608a84ae9717 0x148e291852506fd 0x199a292c68d0eb1 0x115c25647598b5a))) (q (q (w 0x2e462758b8f8702 0x12c425680db08e9 0xe342bd856c9727 0x2e5e22b84ec972b) (w 0x15b25ccc02b03f1 0xe342b64b9b8a8e 0x2e7e0658460973b 0x2e862f283b70bc5)) (q (w 0x7c423087030e85 0x2ba427585910196 0x199c3c089cd0f1a 0xa2c1ab885c9747) (w 0x2e7c2754ba584be 0x2e242024b9f95d2 0x2e943cb4b89880e 0x2e2420c84230bca))))) (q (q (q (q (w 0x1cac39386f90e2a 0xdc4385871b173e 0x21a45d185af0d8e 0x179a1b8c3c510be) (w 0xdbc5c445af8516 0x1a0c38d870b08c2 0x6c434c0cb000e 0x101c27784eb0086)) (q (w 0x1cc450289cd080a 0x1cb42864b9f8a66 0x1141e5450d8dfe 0x1d2a022c409080a) (w 0x26d429a43cb8d1a 0x14d2396c66b0dff 0x15ba5d2c353137e 0x12c25d3c5730762))) (q (q (w 0x27140c44ba9872e 0x2eb623e84ee9757 0x2ebe1ba83ad1725 0x2ec61ba838d1725) (w 0x2ece1b9857b10a5 0x26525dac3c516a9 0x2d6c0c44bb7899a 0x2ee6346876e96b7)) (q (w 0xdfa522c25f1489 0x192228bc5190a2e 0x19ac16e8bbb8c02 0x1ccc37c878306a6) (w 0x2bac20c85370e76 0x1a94368821895d7 0x2efe08d8ba8977b 0x27c2575c57915d5)))) (q (q (q (w 0x19b2022c0450e1e 0x142c1928537136a 0x15b401781f88e1f 0x134c2584bc18ade) (w 0x12d43254bc3871a 0x2f1e16e8356978b 0x65425880711691 0x2f2e2c1837e9793)) (q (w 0x2f3626984c906fd 0x2e725e7c57f0ad9 0xebc5984b9d8afe 0x1be45e34bd18ada) (w 0x2f4e2498aa4978f 0x258a5eac5791666 0x2a924b1c48d07ea 0x28a25ebc3750b06))) (q (q (w 0xbec3264bd9841a 0x2f76190835297b7 0xd525efc7490aed 0xedc5524be18642) (w 0x1ec5134be386ea 0x2f9e2ba856c97cb 0x13a4256838112c1 0xa4c2e844e988ae)) (q (w 0x1e0c39a8a3d0cce 0x183c32342938e66 0x178c106864c97d3 0x2dba2dcc5b90b0a) (w 0xfbc5914beb86ea 0x2c0c2eb4bed87da 0x2bc6578885c9607 0x16b45f7c2930a6d)))))) (q (q (q (q (q (w 0x2fce3078b9297e3 0x117257ec50515f9 0xc844fa445988b2 0x2fd64e784ee88bb) (w 0x19aa5fbc65716d9 0x15e45804a4b9496 0x208442f886d173e 0x10842d68b1a9603)) (q (w 0x126c57c8b0097f3 0x14041e28b6d0bd6 0x2c06584886f096a 0x21c458085791629) (w 0x21bc584857517f2 0x1922580c501096a 0x14d4306873b178e 0x97c14282891452))) (q (q (w 0x1e5c2d785e710ba 0x1064210842310e2 0x17ac410885f173e 0x2be4410cb0916da) (w 0xf1425a85010936 0x25b6190896c90bf 0x17a62e182850bd1 0x217e580885f10dd)) (q (w 0x2eca580c32115d5 0x217c5964b15876a 0x217e4338bf710ee 0x217c5cfc64f16d9) (w 0x13ac27484ee90bf 0x17443ae8a05139a 0x14041e284210b5a 0x21c42bc8af489d3)))) (q (q (q (w 0x15d44378b0909d2 0x273423c84ea978f 0x158c29987811746 0x13a442782930cce) (w 0x14041e284210b5a 0xf1441044e98936 0x208643b850110de 0x12f45d185ab06e1)) (q (w 0xf145b685eb0982 0x29142c843718a02 0x1cc437c878d06ae 0x17a43cb4a458e76) (w 0x14dc20c842310a6 0x28a442e8545148a 0x1eec17e82fb1782 0xf14436882106e2))) (q (q (w 0xb74306849b0a02 0x180427488710c9a 0x21bc43b8bc70c8e 0x2be45848b6d0bd6) (w 0x2db442f864f165a 0x15da1b8cbf710ce 0x622274c60706de 0x19645b645e981fe)) (q (w 0xdc442fc8651043 0x29162108b7686e3 0x17842f385bd17b1 0x20045ab879695f3) (w 0x14bc1e2819d0366 0x195c2a1885b10de 0x139406183730cb6 0x30c2bf8af49003))))) (q (q (q (q (w 0x2d5e5848b6d06e2 0x15b4597856310d9 0x21bc1d685ad109e 0x2fac32b85f71002) (w 0x2d5c323860110ee 0xdc45b680c309ba 0x15245ce45639612 0x158e2b188649003)) (q (w 0x213e42e8a251495 0x213a2b1c8210ac5 0x10943cb81b3037a 0x191c30088770ac6) (w 0x13745ab864d05ba 0x2c245b683710186 0x1e5e0da8af08ac7 0x19343068af910a5))) (q (q (w 0x208614d85830c8e 0x2fac435856310e2 0x2db406184dd06e6 0x21b22b1cb0906e2) (w 0x30c2bf83b70f0a 0x1e16584837116da 0x1e5e2a184470f2d 0x6d437a895f143d)) (q (w 0x16b42a18797088e 0x193416e8bf710de 0x2c2426e8afd0f0a 0x30c28287df09f6) (w 0x21dc4328b6d06e2 0x21ac41045638ac6 0x30c26e837317d6 0x21c432c85628f0b)))) (q (q (q (w 0x2c241b88b6d0f0a 0x2da21b8cb6d0c9e 0x275c5b14563864a 0x1e5e1c8856c8f0b) (w 0x1f7e20883af163d 0x12c2410c6130c95 0x105a427c39312fe 0x2e642b9495f810e)) (q (w 0xe443cb85810962 0x15e45bb887092ff 0x183c1bf4a1f8aea 0x2bc629685d4944b) (w 0x2be61ba83891725 0x7e257ec0510825 0x180c3354b09804e 0x98c134868c965f))) (q (q (w 0x2d8e156899e96af 0x2c225b4c3bf0825 0x287c324857105f2 0xe4459c84170832) (w 0x97c2e94a1f877e 0x2e6632483630aea 0x21745d68a1f15e9 0x196442d88650642)) (q (w 0x13a242ec5ad0cb6 0x13a6346874b0ede 0x1e344e6885d10e9 0x19b439a8a3d0e62) (w 0x1ccc3c186670c02 0x2184596886f0b5a 0x181a346c87706e2 0x14d23b6c7050eda))))))) (q (q (q (q (q (q (w 0x2db44338bf70d1a 0x1a365b6864f10e2 0x2ce242ec3ef1521 0x18cc5d68b1b0832) (w 0x1e343c186670cda 0x16b43988733139a 0x264c57d88710a6a 0x195c42d886510de)) (q (w 0x1a3443b865b0cb2 0x2db4327886716da 0x2d042fe897e8d1b 0xdc443084b5165a) (w 0x2dec276485b90ea 0x216e42d8af490cb 0x1db2437cbb90c0d 0x1a3215cc2b90902))) (q (q (w 0x199a240cb6d10b6 0x120215cc66d0572 0xfc42f04481960e 0x10bc2bc89d70d1b) (w 0x21ac5e68af510b7 0x1204596837110c2 0x25fe1e7841090e3 0x1e5a4c9c42f14d1)) (q (w 0x15e45998b410bf6 0x10d42c18852943f 0x287c57a4a6986fe 0x21845b6848110e2) (w 0x10d454b448186e2 0x21c623884ae886b 0x26b2240c4811659 0x120443a4a1f81b2)))) (q (q (q (w 0x2a5e10685e68903 0xe444eb88470829 0x12065838480908f 0x214a57ac2bf0549) (w 0xfbc551468d8d1a 0x174429685389547 0x2c1e2bc879695f7 0x217a58dc395082d)) (q (w 0x120443388770a02 0x217e24384748903 0xe4425880db1681 0x37c06b8ae690cf) (w 0x15b41dc897c81bf 0x160417e864c90ef 0x2ce61c58bce965b 0x12020fcc20703f1))) (q (q (w 0x14b42eb4481973e 0x2e7e215898d16db 0x12b25d1c1b30901 0x26ea5d6c38908e2) (w 0x12043128863099e 0x2ede26e8bb69377 0x12044dd88730186 0x2fac0b98bb98a86)) (q (w 0x21ac1b888610902 0x189457c8862978f 0x213c50e4bcf8bd6 0x15fc55e4a1d8712) (w 0x18a44ca886d0716 0x14f40ce8a1d10c6 0x2fac0b98bc716de 0x21ac1b888610902))))) (q (q (q (q (w 0xfbc3c2486d9746 0x26ec2a1886d0a5e 0x21844358beb02e6 0xc3a3c2c48106e2) (w 0x1e1452f499593a2 0x104427a84ac8f0b 0x21845f581730712 0x12045b7886b06e2)) (q (w 0x5cc4dd854314be 0xdc4430886b17d6 0x150a27ac4810f0a 0x2fac0b9852f176e) (w 0x21b4435837110c2 0x13d443980c306e6 0x13d443986590902 0x1e164dd887289eb))) (q (q (w 0x1e142a18bcf13b1 0x21845f5817310e6 0x120427a886b06e2 0x2ee23c2c4f50c9e) (w 0x5cc27a87850a26 0xdc4430848117d6 0x1844325437190d6 0x13d607f8abe8903)) (q (w 0x2b0c51486110c91 0x17823c2c283050e 0x15b2435c37f07f6 0x1964552486d8af2) (w 0x287617c864c9377 0x185a024c04900d9 0x2af63248a5f891e 0x2bc62158af11319)))) (q (q (q (w 0x175a5b7c14709d9 0x36c0e74ba38aea 0x140422e4bb78056 0x26641c8899c88bb) (w 0x2f1e0ac88269773 0x27d2586c50b1619 0x224a5e7c32b0a16 0x4543de4bd985e2)) (q (w 0x2fde18f835497d7 0x2fe628089c117c1 0x224c25b84c317d5 0x10c41ef44b78a62) (w 0xc943364beb882e 0x2ff6109825897f7 0xe4c25884871305 0x97442c4bff953e))) (q (q (w 0x2f1e0ad8bc69803 0x2a22601cb0b17c1 0xbc45d24c058d1e 0x5343454c078986) (w 0xad43354c098292 0x2f82605c32706a6 0x1a22606c32114ca 0xdfa607c14b029e)) (q (w 0x150c28ec5210a3a 0xc6c17483529823 0x4c00888269827 0x93c0fc4c159112) (w 0x11c457341f9804e 0x306613e8254982f 0x305260dc50315dd 0x15145f34c15801a)))))) (q (q (q (q (q (w 0x307e13f8258983b 0x2fd60a88bf50a65 0x3086413809910b1 0x962611c5df04b5) (w 0x19642a34c2584e6 0x30a60498416984f 0x30ae53b81fb04b9 0x972616c02f04b9)) (q (w 0x17fa530c25b14c2 0x9fc12d4c2f8546 0x30ce0fa856e9863 0x2c5a61ac09b0829) (w 0x273c2754b17890e 0x5a44134c378a6a 0x281c2034c3982da 0x30564448c149877))) (q (q (w 0x7ea61ec33d0672 0x21c4134c3f8416 0x7d412a4c418112 0xccc1988c149887) (w 0x311e0a0818a988b 0xb8c4f684d70f91 0x2f4e5e9864693db 0x12c2624c2c3054d)) (q (w 0x12c2625c4ad176e 0x3640e94c4d90be 0xc161828414989f 0x1052628c361038d) (w 0x2a7c55689b39366 0x30145f04c538726 0xf7427c4c0584da 0x7440e7825c87bb)))) (q (q (q (w 0x26c08d8c5298ab 0x4d609a8c5098a7 0x104c1c880591855 0x27b44424c51882a) (w 0x2a7c24384b093db 0xe442b94c578726 0x316e1c8873698b3 0x2a22626cc4d0965)) (q (w 0x2ca42e94b199632 0x193432585750c02 0x317651b89389653 0x15642ad87971255) (w 0x2a2c4d98ae698bf 0xf4420949b38722 0xdac2a88a5698c3 0xee41d884b08aa3))) (q (q (w 0xb141ae82fe98c7 0x2a0a632c64b156a 0x2a0e25984af0052 0x319e01380290ae5) (w 0x47a634c0e1095d 0x2da2635c009001e 0x15e42b74b698832 0x31be2d083de98db)) (q (w 0x602638c3b10739 0x239a073c14301ce 0x31d643f8c738c56 0xdc263bc4250bad) (w 0x108457d4c798446 0x223c315894095f7 0x22f4315887a9283 0x108461d853898f7))))) (q (q (q (q (w 0x202409f87e69877 0x4fc3fa4c7d9136 0x1fb263fc8ab1032 0x2bec450880f027e) (w 0x14d263ecc7d18fe 0x2bec4424c7f8a16 0x320e10686489903 0x3216441862d11e5)) (q (w 0x32643c421080d 0x20aa644c27504de 0x322e4528011001a 0x32362778765080d) (w 0x340e881cf04a9 0x13c5b94c8f8022 0x322a027c25904aa 0x196c1534b738026))) (q (q (w 0x4c6474c8b862e 0x14141ac8a7e991f 0xfdc5264c918656 0x32562f185e71927) (w 0x325e047809503c5 0x15ca64ccba70731 0x82412a4c9b8a92 0xe042b94c9d841a)) (q (w 0x108c21588ea993f 0x140428187fa9943 0x245426187c69947 0x329e14d85e6994b) (w 0x10121acc359165d 0xf142034ca9878a 0x2a162388a849957 0x254045808f0029)))) (q (q (q (w 0x46c04a8194802b 0xe045b38726995b 0x19143cb4b6789d6 0x15a43234caf90ce) (w 0x1fac28589169963 0x196c6264ca39946 0xc5c06c8c8a989b 0x1ba63c186e89967)) (q (w 0x315265ac31504b9 0xdd42974a7b94f6 0x328c51f4cb786e6 0x32e62d68816947f) (w 0x88e12a82231929 0x32ee2578b0f0239 0x197c32d85470add 0x1104223837e997b))) (q (q (w 0x94015825a888f 0x16a432b854c997f 0x11441b984528a9b 0x114e1bc844c88a3) (w 0x14da2d4c62d1005 0x1441154cc18842 0x8240f28c9d04b6 0xa6c5d94cc3841a)) (q (w 0x15e42f14cc586ea 0x33262b284ac998f 0x206c665c6271005 0x333e14d8542999b) (w 0x17664ec85d90cf9 0x334640a862b1005 0x1922669c6291015 0xbe43244cd5858a))))))))) (q (q (q (q (q (q (q (q (w 0x184466a867c99af 0x33661e2880c99ab 0xdfa66dc3c509dd 0x15e440a4cdd8892) (w 0x2e4c005839a99bf 0xee42c54ce188ea 0x2032108c6450422 0xebc4bb4ce38a02)) (q (w 0x16042b743b98772 0xe64005847292ef 0x339e2bf837e99cb 0x33a621d808d0825) (w 0xd1e1a381eb0691 0xd0e29183430cf9 0xd26004802f1895 0x962291c3b70b15))) (q (q (w 0x33ae1db85870bbe 0x33b61ba8379089d 0x2f4e5e98aa50a86 0x5ae0b5816f039d) (w 0x2c720b7c3c5129d 0xd8a677c4ad0762 0x952678c26f067e 0x172433e4cf380a2)) (q (w 0x314267ac3790a36 0x33cc12d4c518126 0x27cc3158cde99e7 0x82c12d4cdf9006) (w 0x46462a4cf7841e 0x33ee2c28c9499f3 0x21fa515c08f1455 0xa3a67ec88f0842)))) (q (q (q (w 0xb42147c29b088e 0x19ac07282970c02 0x1b943c18181061a 0x1772359c3250d66) (w 0x129c58b45dd848a 0x172e2ae85ca962f 0x2eba3bdc0130ef5 0xddc5eb4baf876a)) (q (w 0x27b61a689ec97af 0x1c622a8c1cd0aa1 0x155c3b6471986d2 0x31460048c508edb) (w 0x33ea1a1c1ed0685 0x7b456d4cfb83ca 0x28c00480a495b7 0x2962698af88147))) (q (q (w 0x26ea57cc6611899 0xc945a149bb8ca6 0x1e1613e87849687 0x1722626c26d1921) (w 0x1a7c04045c9847e 0x22945b940818d0a 0x2dce0128b848d3f 0x2d4a5c2c27f194d)) (q (w 0xc0c1b14b538012 0xbc2b48c3e8607 0x1e6421588849923 0x14d267fc1a50352) (w 0x108c3d84d01937a 0x8fc1154d0391e2 0x167e2cf80591a0b 0x341612a8cf31a09))))) (q (q (q (q (w 0x2852683c3731499 0x169c12c4d09878a 0x23d438789049a17 0x15742f14d0d8fd2) (w 0x341c2c44d0f8ab6 0x34463c18a7e9a0f 0x168c2a34d138e66 0x15bc5d3858a8b47)) (q (w 0x122422785429a2b 0x15da227c37506f2 0xb3432443cb8796 0x1e9421288e09a2f) (w 0x26404986ec9a33 0x347604c8a5c9a37 0x4468fc01318a9 0x322613782751912))) (q (q (w 0x152a64ccc990ae5 0x348e2ff8d218cae 0x165a692c3c509e5 0x14044634d27878a) (w 0x96c2a784149a53 0xccc1988c8e9a57 0x14862908a9c8663 0x34b613d809f1911)) (q (w 0x34008801303a9 0x4c0e74d2f8ab2 0x185e24586169a63 0x34ce3d6842511d9) (w 0x34d63fc85051229 0xd8a69bc6031125 0x2c6a69cc2f904ea 0x4ec3454b1b8132)))) (q (q (q (w 0x344c6604d3b827a 0x34f607e868a9a27 0x3446399850b1a21 0x2a2259bcb370c95) (w 0x330252dca7f14b6 0xebc5484d3f8526 0x1932548c4af0966 0x32526a0c3b7076a)) (q (w 0x10e42f34d079a0e 0x351632b88169a87 0x297c3264d479036 0xbe42c0864914bf) (w 0xf140a38c8c9a93 0x335c17a8d2e991b 0x26c6954cd78c92 0x44006873e9a57))) (q (q (w 0x7426a5c92d0026 0x20c26a6c013001a 0x23940098011001a 0x354609f87ea9a9f) (w 0xdc26a9c18b1322 0x15e45e04d559406 0x2eee2ba8bba9783 0x73c0e88c191451)) (q (w 0x31740098011001a 0x355419d833f0c62 0x192433c8ace9833 0x19e660c8d550b0a) (w 0x2b3e47083c5120d 0x19e260cc1511aa1 0x19142ec4d5186ba 0x35562ad86430b06)))))) (q (q (q (q (q (w 0x35446aa83610bc5 0xd846534d518cf2 0x16fc55086470c1e 0x355633c8d510aba) (w 0x190c2c1835d0bb1 0x15742df8aa11aaa 0x2afa1aec6791aa2 0x323c56145d9878a)) (q (w 0xbe42e0855d0bb6 0x952561c67905ea 0x7440e78a290f0a 0x17040098011001a) (w 0x19e417c82f50aba 0x343c64747859586 0xbe417a8a2904fa 0x26c0e04a298cf2))) (q (q (w 0xd0c12d80b7089a 0x33ca561c00b03f6 0x35560f08d5183f6 0x3554587862511f5) (w 0x250c1a185290912 0x12245878a328687 0x7b41a18d5506fe 0x2b0c2f283f51742)) (q (w 0x19f4329837107ea 0x179432185790c8a 0xbe417d85e31742 0x193c141835d0cf2) (w 0xcfe3c28a29067e 0x1f121a1c62b1285 0xdc21aec10d01fe 0x189c449452984fa)))) (q (q (q (w 0x1884448467992ae 0x96233cc6790c36 0x1e1600480270456 0x28a60a381510fb5) (w 0x2202561c1410fc5 0x4061ae87bd0202 0x2e864468cab10fd 0x44009800d0e11)) (q (w 0x10f42f34d579256 0x356e11283709ab3 0x8626aec2e306a5 0x357e185830d008e) (w 0x4726b0c5811439 0x358e007800905ee 0xa7c30386db0edd 0x18b448046db8562))) (q (q (w 0x156c323476f8c4e 0x268c45f4d658abe 0x2c2c4d14d67929e 0x223432b88909617) (w 0x35ae0458c1e9ad3 0x1c124cac99509dd 0xc9c1944d6d8a0e 0x14242838706864f)) (q (w 0x2bfe25f8afe8653 0x7c26b6c5091ad9 0xe9c29c4d6f8e86 0x290a6b8c4290ba2) (w 0xfac2da40898112 0x290e28085368b6b 0xe1a6b9c09304b1 0x2eda6bac68b0e1a))))) (q (q (q (q (w 0x18ec6804d7787ae 0x34063358a4b0f12 0x340431b86351749 0x5360a6867e974b) (w 0x2662680c5790c91 0x7d44bb4d798c96 0x35ee31588fa92ef 0x29663368a5906a9)) (q (w 0x35f6663823f1929 0x28662b088ff1432 0x2202368c6d11abd 0x35ec4404d5f8ede) (w 0xc3416c89709af7 0xd4c37789670dc6 0x35fe0a883211102 0xb5c169877112e1))) (q (q (w 0x196447981511afe 0x202c45b83211102 0x1dc644e88810ede 0x29526bfc19d14a9) (w 0x106454a4a55832e 0x26f45748537077e 0x295418686e70e52 0x23fa52ac8f30a02)) (q (w 0x4e40ca4d8195d6 0x31de1368c769b07 0x1e0c3528a7f0da1 0x1ccc13182d30d26) (w 0x10846608bf90e76 0x20cc47b8aeb11fe 0xb7c17085010642 0x1b4612f82588d4b)))) (q (q (q (w 0x20ce2808a7f1b01 0x3606336858f09dd 0x3604282819d0fd1 0x20cc47a8d7f061e) (w 0x1b8c4e687831332 0xc841a986ef0de2 0xb4c52a483391e6 0x68c47a86a511ba)) (q (w 0x20cc4f382e30f8a 0x23cc45b83211102 0x35ec32b88fd0cb2 0x22043b78771113a) (w 0x1dc61098ab68d4b 0xa6a3e2c1ad0201 0x1f144b84833887e 0xc3c0388bfc8f8b))) (q (q (w 0x1cc466048b78316 0x1e842158a5a93cf 0x97c13e827b11fe 0x262c34988b694ab) (w 0x180459988fa916f 0x266431584b511fe 0x1e2c29a8a7f0cd6 0x140452a88b70e76)) (q (w 0x174a52ac1511102 0x137c2ba81010eee 0x183417a8b290c92 0x23fc41a85ad1332) (w 0x97c13e827504de 0x2ade21c83b28eef 0x141446e8a7f11fe 0x23ec0da87e91342))))))) (q (q (q (q (q (q (w 0x1e2c44089990c56 0x23d43bb88b70e56 0x23cc0a888fd14aa 0x23fa3bbc6570cb2) (w 0x23ec2d585ad168a 0x2664310862b0572 0x14dc1e183a30832 0x232c2808ae90a6a)) (q (w 0x23d245bc88111ee 0x1e0c39888b7036a 0x1f1435d89671416 0x5443bb83250fd2) (w 0x196432b88f311fa 0x202c352889d0bd6 0x192a3bbc8810ede 0x22de30687c585ea))) (q (q (w 0x23d45788999096a 0x195c47e85ad0352 0x9ec3d0825f0eee 0x23fc13a826f106a) (w 0x290a13ac6a504fa 0x9d43b748358856 0x108c64642759102 0x2376038809b11ba)) (q (w 0x286421585ad1a19 0x23cc47e88dd04b2 0x142c47d86590cae 0x1fa44cc862b0ede) (w 0x6940cd88f50f42 0x227433288810352 0x9d613a87770d4a 0x19fa352c1090cfd)))) (q (q (q (w 0xb5c1a9477780fe 0x641d186fc8f43 0xfa40208485017e 0x62429a85370cd6) (w 0x1e040c181810316 0x1b8c35a8691137a 0x4fc285830d0dce 0x14045d54041864a)) (q (w 0xaf450143e982a2 0x193c48246fd857e 0x1c9456a427584ea 0x14d244ecb470fd3) (w 0x9c61f48dd978a 0x23d60b9854291e7 0x357a47bc50316dd 0x4fc186427584ea))) (q (q (w 0x290e2c18ca69433 0xd4c52ac2d30619 0x2f164c58b469653 0x2d123e2c6110f89) (w 0xfec1bf4c8d8832 0x532686c5e51472 0x41435241498292 0x1a962d58cc6829b)) (q (w 0x15da13ac27510c5 0x8d42ea85d3074a 0x40440542318462 0x202e2468d0c874b) (w 0x218e480861b1205 0x1e0c481cd81061d 0x2cea686c6e3139a 0x1c842624d5f878a))))) (q (q (q (q (w 0x2eec33444c58d8e 0x179c2e18bca8e43 0x110c66e45c38bca 0x2d8a5e5c5c31777) (w 0x326187830b0192 0x3376679822b04a9 0x179a292c5250b6d 0x2a222dbc57b0892)) (q (w 0x18944ab4d7f84da 0x140448a4d858c3e 0x86c1b84d8792b6 0x362e04c825a9b13) (w 0xdc26c6c25b06e1 0x9741b8404f809e 0x14d425189789b1f 0x127c5ad497995de))) (q (q (w 0x61224fc979093a 0x14043354979809a 0x2d6e314888a95df 0x36461238241198d) (w 0x307a6c9c62d1109 0x15e44474d95816e 0x10843d54d979116 0x2aea650cca10f3e)) (q (w 0x16042b84abb8282 0x2d6e3168b5a9b33 0x237a6cdc62d111d 0x14d429c85010846) (w 0x86c13882589b3b 0x298c5ec87bc9b3f 0x298c17387c097b3 0x40408187b485cf)))) (q (q (q (w 0x446a641038936 0x184417b864a94c7 0x2aee2818aba9a9b 0x36863d782e50f31) (w 0x368e660852d15ed 0x34e069849701ed 0x3de2108b6d1981 0x1e8a24bc3c515d1)) (q (w 0x207a5b6c7b10a02 0x1fa46234ce399c6 0x36964c58c468fd3 0x1f9a24fc151093d) (w 0x1fe26d3c8df028e 0x19326d4c7e10c42 0x14044ea4dab8af2 0x36be28587f69b5b))) (q (q (w 0x5de004800b02ed 0x192a6d8c15110f1 0x140424f4db38c1e 0x36d6354810e893f) (w 0x259c37286ef1651 0x1abc0ab4b298d76 0x1a1606581578d0a 0x218a357c3c50fe5)) (q (w 0x116427648639b0a 0xbdc006445989de 0x23a42d688ea9b0b 0x2e8e3ae8ba29b6f) (w 0x36e643f82e511dd 0x35ea482c9e91209 0x4c39c49e996b6 0x250a39cc011001a)))))) (q (q (q (q (q (w 0x23ee51988fb0c4a 0x28ce2f182471929 0x35ee4a78501121d 0x92247dc64f11f5) (w 0x18343244dbb87ee 0x36fe3b28b3a9b7b 0x13ca6e0c5bf1689 0x199a1e4c14f0792)) (q (w 0x8e45314dc39396 0x4c313871c9b8b 0x371e60a800d0022 0x372631386231115) (w 0xd0e6e483431121 0x2d526d2cda50e55 0x34ba6e5c3c50282 0x27146234dcd8506))) (q (q (w 0x18844414dcf8a06 0x264440f4dd1922a 0x18844ad4dd39162 0x36944d04dd5912a) (w 0x1ba637485e49b4b 0x375e43c8621115d 0x3766447862112a5 0x376e3de862b0f9d)) (q (w 0x4c008800d1071 0x1f0c26188ee9bbb 0x24540a888ae9bbf 0x37764858ddc9bc3) (w 0x108c3d784c30f1d 0x378e29a85371bbe 0x37963ec84c312b5 0x14e429a85011a05)))) (q (q (q (w 0x378c2808de49bcf 0x36dc4784de59bce 0x23c46db866c9bcf 0x140455c89709bd3) (w 0x1dee62e877a9573 0x2ae644d8ab911bd 0x2db448b8ca51b39 0x245a62ecde31bca)) (q (w 0x377c55c4ca59ba6 0x54448b4ab991e2 0x21dc2584dd39162 0x37ae1fa85269bbf) (w 0x250a6f6c37909c5 0x255a4a1c61b0c3a 0x108c3d64def8c46 0x317c6ef4df191da))) (q (q (w 0xf644af4ddf8722 0x2ec46bb89d692bf 0x21dc4be85231682 0x15841c88c5f0f2e) (w 0x15846ef497d9a2a 0x250c6f789449a2b 0x25162ad856c9287 0xe445a0848b1725)) (q (w 0x377e1c884b09aef 0x34c6008800d1a61 0x32526f7c3911305 0xa1e0f282870afa) (w 0x275c2f283f11095 0x12a455743f18722 0x25c43f54aaf805a 0x1fbc39c4df395ca))))) (q (q (q (q (w 0x1fbe53f89108e73 0x346a069c2cf01a5 0x35944dd4d1b8136 0x33161bb8cc49377) (w 0x28c26a4c1e71a91 0xddc5f14a319a1e 0xf2e2a983ca97c7 0x290a227c487089d)) (q (w 0x15542da448786ea 0x14962aa85248aa7 0xd2118c1db0461 0x7b42e140358396) (w 0x170e0f68bca8b6b 0x2f8a521c1e51aa9 0xc8458543b5876a 0x202e687880a9617))) (q (q (w 0x101a142c2850b85 0xdd422945c38846 0x2f2e11f8a6288a7 0x247a5f1c1471835) (w 0x51c3fd4c1b8b5a 0x227c28287e29aab 0x1fc40a3890c9beb 0x28c66838a309bef)) (q (w 0x2dc2683c5010a69 0x10ac5b64b718702 0x964109830e9bf3 0x153412684129bf7) (w 0xcf413783629bfb 0x380603889909bff 0x316468a820b12f9 0xc9450c497d8f2e)))) (q (q (q (w 0x1ec46e589169433 0x253c3fd881f11e2 0x12d45bd4d1592aa 0x1444662837e9c07) (w 0xc2a287c65d0a1e 0x9ec1b145118426 0x33044e78cda9c0b 0x2032703c1470a06)) (q (w 0x1fc2704ca291832 0x70a705c81515ca 0x32a2031c0bb00c6 0x1a4c6fd41c38842) (w 0xb0616081849bf7 0x5a60b4816d0e79 0x307a0b6c05915f9 0x8841b84afd810a))) (q (q (w 0x14041908ba49c1b 0x2c461df8b109c1f 0x1042301c6030e59 0xf345504e119326) (w 0x315c23a8a9e9c27 0x17342a64c578016 0x173602984148a9b 0x279664489e50021)) (q (w 0x3592644c60b1641 0xc943f34e15899e 0x97c12c8a7c9c2f 0x156c2ae85e094fb) (w 0x386e1d8839a9c33 0x316243bc94510ed 0xe444338c4b03aa 0x38762318172928b)))))))) (q (q (q (q (q (q (q (w 0xf725cdc65d1735 0x2a721eec00f01ae 0x84c3a64e1f879a 0x3886097811c8e9b) (w 0x211a081c1030749 0x30121d2c9d707de 0x1e6443c8e23884a 0x223c44a887f111a)) (q (w 0x12e025806c9c4b 0x21c2019c0330069 0x9b452d40358232 0x21c61958a7e80db) (w 0x191c16e86011495 0x26b42ff4a5b8c9a 0x26b630584650c96 0x7bc0f482ff146d))) (q (q (w 0x1e6463b888e9c4f 0x15e45e84e2990fe 0x22ac43888b09c57 0x33ea438c7e31152) (w 0x15e42b78e2d840e 0x2cf2718cbc11c5f 0x2cf62678acd08ca 0x15e430982ff0c99)) (q (w 0x17fa719cb331656 0x30aa71ac4890926 0xeb42564e378442 0x38ee136879a9c73) (w 0x38f613682e31701 0x363a036c32b00d9 0x374271fcad71922 0xd5c37789cd09da)))) (q (q (q (w 0x13ec1738e3f14fa 0x2b5c6488c0094fb 0x389425886570c9e 0x12c432d865714fa) (w 0x1224297837b08ae 0x29f64ff864f095e 0x191c6488aa906e1 0x1541cd8a7d1666)) (q (w 0x11c42fc81750012 0x63c65b84af0962 0x68c0d381a90322 0x4e432d864f033a) (w 0x29f612c8370831f 0xc946ea4c0184be 0xb9c43d4e3f9b52 0x23c466d89169c83))) (q (q (w 0x14fc0c74e43929e 0x391662a8370831f 0x391e0c981190236 0x392641386210e79) (w 0x12c40ca84710052 0xbfa725ce47095e 0xa43258ab503c6 0x12c40ca84710bf2)) (q (w 0x6a47258e47095e 0x299255ac18f0346 0x16c12f83570426 0x2c9c1fe83ef0bca) (w 0xd5a532ca210a7e 0x33cc14b825f14a2 0x12b42b2854f1c6a 0x1624532852f0912))))) (q (q (q (q (w 0x386456b8cb719ee 0x193c510853f0cae 0x196c6eb83710a9f 0x29466aa89168b13) (w 0xb4402d82970a21 0x3cc1fe83ef0a23 0x1442532c00f0a5e 0xde424a83db00de)) (q (w 0x33dc139801114ca 0xf6e1f783da892b 0xa34121823900b5 0x16ac2f2820f092a) (w 0x1bc437187830cda 0x292c1a986010dde 0xf6c27d8a2114a2 0x16246eb8e1915ae))) (q (q (w 0xd1c29f865717b2 0xa36180865b0c9e 0x1bc1b8824304b1 0xc3c109805b07fa) (w 0x36a2037ca2107b6 0x1bc6e88301828e 0x28841a986ef0dc6 0x1f8c62688aa80df)) (q (w 0x227c454879b1162 0x2f64146806f068f 0x195c327819313fe 0x6a40d181a70cb6) (w 0x1bc4fb80c280df 0x1f82037c64f196e 0x37dc315888316de 0x1bbc37189cd061e)))) (q (q (q (w 0x229a146ca21069e 0x125643c834f8c56 0xb7412f8213051a 0xff432585e500b6) (w 0x14bc22b85f9164e 0x13ec5ac8b3d163a 0x193c65b865707b6 0x2ad40378d650a7e)) (q (w 0xa52146c65b031e 0x16c12c8a770486 0xc3c3718a4e8487 0x14463f7890e87fb) (w 0x144427581470d5d 0x1bbc37889cd0f06 0x2944256845706a6 0x191c1fe85691b4e))) (q (q (w 0x82417f81fb0c1a 0x90c109821d13d6 0x90e51080091552 0x30a02ec05d0305) (w 0x69c1a381a70486 0x1e3c71187be8487 0x1f443ec87c30fa6 0xa34712824305c6)) (q (w 0x195c1ed865b09f6 0x68c3278cb7034e 0x63c55a806f0352 0x1adc02e805a80df) (w 0x336c4ca872b0426 0x231c0a38325078a 0x22e43f288bf116a 0x193c27d806f112e)))))) (q (q (q (q (q (w 0x63c32b83db0cb6 0x30a02ec1a9156a 0x193c65b805d011e 0x13b4288405d956a) (w 0x1e0c5058e4300df 0x1760ce805c8187 0x2a6a0c7cc911895 0x17f42978573164e)) (q (w 0x193c65b84ad0912 0x2ea472442439c32 0x12242978b271536 0x193c65b84af08e2) (w 0x34142f2428d9c32 0x298404f80b5068f 0x90c146802d06e2 0x2b5c0c7865b00ba))) (q (q (w 0x14fc32b864f1c32 0x6fc6c2809e8487 0xdc4530827304fe 0x17e42f2864b06c2) (w 0x16142978b1d164e 0x63c1218b3d16b2 0x196c32b8e1915ae 0x14fc3278cb700ba)) (q (w 0x28845258dd48487 0x1acc6d4428d97b2 0x27cc6f98c190d76 0x29445da87b087b7) (w 0x253c478891712aa 0x27fc0de83db103e 0xa644d28619051a 0x4442ff8e350c02)))) (q (q (q (w 0x15ac25780f9189e 0xd240e7839b08e2 0x195c27d8a611896 0x196c02e864f196e) (w 0x1b12146c3710486 0x8b42ab871b0402 0x11ec2308be11816 0x390c14cc3530cd6)) (q (w 0xc3418780cd0396 0x282c3c180c30dde 0x354c35d89670dca 0x17ac51089f31832) (w 0x193c32b865b1bae 0xa401284b08397 0x27fc0de809f07b7 0x375c14680710396))) (q (q (w 0x17432d84fb0936 0x29841b8428d8486 0x288452d818f0b13 0x2afc37c87a08c33) (w 0x294472183c50e56 0x22544a788f1122e 0x18665108619103e 0x231c357c5ad1a11)) (q (w 0x1f9445c88bf116a 0x336c3f946b39182 0xc3c19287e70fd6 0x37cc35d86e51416) (w 0x1abc40c47a19832 0x203440488170fb6 0x3e410987a08d5f 0x11c41b084af04b2))))) (q (q (q (q (w 0xd240c781cf0c9a 0xdc432d865714c2 0x6f468a86570d5e 0x195c32786190d66) (w 0x33414c418f8cb6 0xc3c061830d0392 0x1bbc3c186e51442 0x30646a986bb12ce)) (q (w 0x1c9465246198d5e 0x18643d0ca511c86 0xf6c04f81bd0d66 0x17ac24d818f00e2) (w 0x63e32d86570c9e 0x6e44c585e90f7d 0x2b543f7c79b0e56 0x1f8c45581411b96))) (q (q (w 0x21e444f889b1152 0x90c146818f100a 0x196c02e865709f6 0x2f841098c00831f) (w 0x259c37286ef061e 0x2d1c6d042438d76 0x90c1b8854f1b72 0x27cc60c865b02e2)) (q (w 0x14ba0b8c64f1442 0xff424482130e82 0x5c40dc8bd91976 0x193c51089f31832) (w 0x89a0b8c00f0cb6 0x1d042f2823904fa 0x32ec244852f164e 0xa36007853f0376)))) (q (q (q (w 0xa344ff81711ba9 0x5c632d86570c9e 0x259c3c186ef14b1 0x28844f98d530d76) (w 0x3244679428d8c9e 0x47405184b104fa 0x3c00481bb037a 0x27fc14687a08147)) (q (w 0x13ec0b880710146 0x193c70c8ad70cb6 0x192a051c53f0cae 0xe6c2fc84b11c42) (w 0x195c3278b59163a 0x28c6eb41719c32 0x14fc3278cb702e2 0x3c004865b00ba))) (q (q (w 0x1ec6d040a3831e 0x30c37883531b72 0x37cc07c84af08ae 0xa365108c190486) (w 0x115c1cdc0c30de1 0x6e45ec8cbb06a6 0x126c51081cb051a 0x195c3578c190c9e)) (q (w 0x30c2768a6a851b 0x1e04037454f9416 0xc3c37386e30e52 0x1f9c03d879080df) (w 0x1aec6a9806f064a 0x14bc3a082130a9e 0x6f465d84570912 0x13ec14689ff0376))))))) (q (q (q (q (q (q (w 0x3064007865b0c9e 0x32ea146c6570d5e 0x1aec0dd854f08ae 0x1c40e58d5313fe) (w 0x126c3578c19051a 0x3c32b864f09f6 0x1ba0e5c64f1baa 0x12c422b8c91130a)) (q (w 0x37cc1b880f9095e 0x28843578c190486 0x193c27d8a2114b6 0xdc2037c6570396) (w 0x191c648836119e6 0x4742fc84b10c96 0x3c00481bb1976 0x1864038806e8487))) (q (q (w 0x13ec24d82430d66 0x72c32b864f0bd6 0x3fc0dc87d880df 0xf146e58abf0f62) (w 0x23c448b87fb12aa 0x1bc40f8895129e 0x1be32b864f09f6 0x372c4d081410fdd)) (q (w 0x22a445887e31156 0x201443c889f1136 0x193c0c780a300de 0x1be02e865b0cae) (w 0x1aec3c18a2114b1 0x38d2051c9670dde 0x191c2b289ad01b2 0x122425784ad0cb6)))) (q (q (q (w 0xd240128588831f 0x12b4238811d0012 0x14741d88c630397 0x14fc0d78e1915ae) (w 0x17403786570c9e 0x388c40342438cb6 0x202440b88190f26 0x23942ec892c851b)) (q (w 0x9b4585453f9216 0x23ac3cf88b51b72 0x18844a6454f9b6e 0x2afc71283c50c33) (w 0x153e2a78dd113fe 0x183417f8cc306e1 0x195c1d8864d0c8e 0x14742a781cb0cb6))) (q (q (w 0x193c27d80f90a7e 0x6cc14681af0cb6 0x174121806f036a 0x3fc3e641cb8cae) (w 0xe344ce47419112 0x13ec2a787410a3a 0x191c1d8851c8a9f 0x12c42fc854f1aca)) (q (w 0x6cc14681cb095e 0x195c32781b5035e 0x90c32d805d00de 0xa360a884ec8397) (w 0x153e0d98b550f61 0x153a3d0c07b0f61 0x245c4aa83c502a2 0x72c40f894f11e2))))) (q (q (q (q (w 0x1bc32b864f0486 0x33141a741cb80ba 0x2f92121c8a50a3a 0x1e6c13680ff05c6) (w 0x6bc0d988970f7e 0x90c455834f836a 0x72c40288791136 0x17432d86570c9e)) (q (w 0x1c94146405d80de 0xaac6a7406f92e2 0x130425e82730eda 0x292c12f845d06e2) (w 0xfd41fd82dd0bca 0x17e4293864b07c6 0x2c042c28cef0912 0xc8460388ef14b6))) (q (q (w 0x232446f88b50f86 0x193c2f584fb11c2 0x317450041cb80ba 0x90e5f086f7137a) (w 0xd4c12f86e90de1 0x27fc1908bd90486 0x153e1908c068487 0x247c45f894d0fa2)) (q (w 0x90e32782428dd3 0x1cac37c8be118f5 0x2fe23f7c3c509d6 0x22fc3d489858846) (w 0x1fbe3f789a5923e 0x2436441862b1219 0xfec2f2825f0fde 0x2c7422b84890a4e)))) (q (q (q (w 0x2b5c1218b590b06 0x66432b84fb1c32 0x14ac0cd81970396 0x37aa0e5c64f00ba) (w 0x6640e5824388a6 0x72e327805d0a56 0x1bbc3c08b611345 0x35ac1b843fb8642)) (q (w 0x27345c88ca88fdf 0x26b659a83c5140a 0x253c49384fb1a06 0x72c0cc891711e2) (w 0x193c02e852b0cae 0x277c5ac8c728397 0x1eba4f5ce1910fe 0x2cec707872b178a))) (q (q (w 0x28044ff89f302a2 0x259c1fd4a4f878a 0x1ea40a882e5168e 0x205c44688bf129a) (w 0x1622172cdd1149e 0x5c4004834907b6 0x2d642c18cef08e2 0x386456b89eb05ca)) (q (w 0x193c32d865709f6 0x33ba172c05d0396 0x2ae40378b5908ae 0x21fa1fdc8df09f6) (w 0x1f0c1fd858981fe 0x17432d88e11012 0x193c70c8ad70396 0x13d440743fb8cae)))))) (q (q (q (q (q (w 0x221448f87c9159e 0xf1459d8cde89eb 0x205c5be87a8949f 0x1cc44c589cd149e) (w 0x374427a8de30e76 0x149c3ff864a89eb 0x2d6467784890bf2 0x193c70c8ad700ba)) (q (w 0x6b41fd84f50cae 0x72c29584fb05ca 0x1741218e1915ae 0x1ed2121c6570c9e) (w 0x203c403881d0a9e 0xfee139837085cb 0x36fc2e144f58b6a 0x245c3d883c500f6))) (q (q (w 0x249c40f894f11e2 0x195c32784fb0486 0x1762121c1cb00ba 0x37443eb889301fe) (w 0x27fc5008321174a 0xdc2172c6e905ca 0x241ed822b183e 0x11c42448171050a)) (q (w 0xb945ac858319de 0x14ac32d84fb0356 0x1740e589eb0486 0x195c3278e1915ae) (w 0x23841f488de82e3 0x17641f4891e85cb 0x63c4f982e51ba2 0x124c2578b1d01f2)))) (q (q (q (w 0xfd422485270912 0x195c27d81710832 0x17432782430396 0x63e13f837082e3) (w 0x1064293827f0f29 0x12bc29b848906e2 0x2afc4e680f90e62 0x23c448b83c51676)) (q (w 0x5c4493881f129e 0x13ec0e582430362 0x193c02e852b0cae 0x1e7c0cf87c282e3) (w 0x26f41a9883505c6 0x37a43c587890df2 0x237c45a887f0642 0x30120e5c8e111d6))) (q (q (w 0x22ec49087a51a32 0x90c65089ac8487 0x112630c888c8487 0x25243d4826d1349) (w 0x3012121c243117e 0x1e8c48888b91942 0x6641218907121e 0x14ac32b84fb0396)) (q (w 0x72e02e864f02e2 0xab416b80c5133d 0x25c4186820104c6 0x262c3498be106a6) (w 0xc846f4878b0df2 0x23ac46f88b502a2 0x29fa121c80911c6 0x203c1908b3b1396))))) (q (q (q (q (w 0x2484483891f159e 0x2f74460454f9176 0x2cec39582d70df2 0x108440c888f0bb2) (w 0x37422dac3c5135a 0x330430cc5ad0526 0x16d62da89110842 0x1ccc07c8b7b0185)) (q (w 0xc842108cc11756 0x243c45f894902a2 0x17ac12185b5102e 0x72c32b854f0c9e) (w 0x30e02e817109f6 0x25540e5c4211359 0x249c4a788f1122e 0x195c27d80c30a9f))) (q (q (w 0x30e0b8864f00ba 0x14dc4d686191221 0x273422b828c8b6b 0x14dc07c8731095e) (w 0x6c4650461987d2 0x202446f86190dd3 0x1dc41b847ff91c2 0x1e944c8859500e2)) (q (w 0x1c9c5aa898b0ec6 0x16b459d81510e56 0x241c48f8acf101e 0x1ba44d647719242) (w 0x16d2374c52b09f6 0x13ec37489110842 0x252421086188b6b 0x1dc42da8817121e)))) (q (q (q (w 0x195c27d819b0ffe 0x30c2a7864f0a56 0x17432b84fb02e2 0x2d6445740c38c9e) (w 0x22943158621114e 0x26b420c817190f2 0x22a444d889f09f6 0x30c02e88a10cae)) (q (w 0x22aa2a7c65b0c9e 0x226c454854f0396 0x17406188a1113e 0x17632d865709f6) (w 0x30e4e687831b01 0xff45ee86ef0de2 0x1f0c28e82f11b4e 0x1344266832111de))) (q (q (w 0x239446f88b5099e 0x13ec47088e911e2 0x51c4e68cda8397 0x2f846d482f18dde) (w 0x147412f89ff1baa 0x133c2668e191016 0x17432784fb0a76 0x107c0cc87a487fb)) (q (w 0x1c6c00383831952 0x54c23d84610e32 0x336c275866b02aa 0x1bc450289cd0f06) (w 0x202c12f8be10dde 0x22ec1f183f50642 0x249c48c88cf1076 0xf141fe852b0a4e)))))))))) (q (q (q (q (w 0x12342f584fb0936 0x193c32b805d0396 0x241c2678dd0800f 0x1122003c05d000e) (w 0x1c32b891f099e 0x9fc3ce400780ba 0x2f844038b4706e2 0x231a0aaca2904be)) (q (w 0x262c0aa87fb17ee 0x28a466d872b0df2 0x9fc3d1415584be 0x30640518b4706e2) (w 0xff640689171172 0x2d1c1b8827f0f51 0x205c4a788bf0146 0x14741fe8a2902aa))) (q (q (w 0x14ec2668e191016 0x1be45f040a389f6 0x2cec405872b04be 0x22ec567880f07ea) (w 0x149c4938907123e 0x123427d80070146 0x193c32b805d0396 0x28e4e38bdc800f)) (q (w 0x1720aac72319b5 0x27b45ee41cb8a7a 0xc8453f878b0df2 0x249c48f88bb1242) (w 0x195c02e84fb0396 0x14fa003c0070c9e 0x72e28e88130e82 0xff648e862b1109)))) (q (q (q (w 0x27343c08a7f1bb1 0x51c1928994883f 0x202a2a7c3c50a7f 0x17429d85298a52) (w 0x16d60cd852a8a77 0x16d220fce3f083d 0x1c02e864f0a7a 0x14ee29d80068a7b)) (q (w 0x5443d28bc50e55 0x2b3c40781b11676 0x14ac48388e1123e 0x195c32784fb0a76) (w 0x374229dc53d000e 0x1abc60c841f19b6 0x176407f8894883f 0x107c48b87d9103e))) (q (w 0x13340e589df0892 0x72e27d84cf09a2 0x72c493877111c1 0x195c32784fb0a76) (w 0x1e29e800700ba 0x237c0e5c45d1169 0x97c32784b511e2 0x83f)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,73450397984372232077180987),(6,1026919682631073927),(8,1026919682631073931),(9,1026919682631073939),(10,788217355763310608),(15,127242025229758921382625287),(17,109412682498185),(24,3122240455364105195389349438561857214248787978),(25,136123914096138966376498872388426949271558),(26,1094493471136538771),(32,2535548817783202240660741470543901),(34,454634856505781752285016908601761049657410),(36,774704907479539853),(37,774704908217745549),(39,96768433021074),(46,8966113035201755668686),(49,37222603098597377640259602120770150536),(54,309519165923766788923356061713),(55,3394610782212584628246),(64,193138594659002634868287946758),(68,1040445877024596103),(81,1715940181867454520),(82,9187568539678377894089),(97,8458787380978076171463203540525082),(100,52174511276858908223245567086349860904),(103,127242468005662085500534803),(105,134700644655253),(111,1040449725315375251),(115,85837127803408787347546131),(123,4169432588352093806640),(128,117657944973335),(129,963857191876878359),(154,8265118727857723637904),(164,117570471193471488694116358),(166,117570471175457090184601610),(170,11843291631065303212058),(171,1338782645162543749576811622776838),(179,707150362641645626),(180,9150427321111833264248),(181,986380138286637190),(182,114363102224523),(183,9298212923638247186507),(184,76171219020328988810100794),(185,1026944424327389391),(187,981886983952621703),(199,16174686353),(225,100949475383920686996774982),(229,4178651785109840634542106228514864),(231,91819019944070),(232,94018043199622),(233,98416089710726),(234,124804368777350),(238,14905419600110310195234),(239,92918531571846),(240,95117554827398),(241,99515601338502),(248,194621209362531),(252,11879637135),(253,126455112851590),(254,126455515504774),(264,131957033476281),(268,1342130966025822218),(273,623994626140594960057253593254),(275,1053944579064430763),(276,1053937981860438154),(277,1053944578930204810),(280,111234457600773039487164461),(289,2810220604971443568850141143217920444019097659),(314,14362820694),(322,1121528812594897041),(323,9298244509318174482601),(326,12765561280206010277919),(327,564568667813847565138505597096),(328,1080969475564880016),(329,874060931337305936670510252112),(332,34714232176000836032643961585131396813145961152530),(333,1085492869623087313),(335,11289920813158069854226),(338,102266662445202),(339,133052988022930),(340,133053390676114),(348,517249969341432039186687935647780430217282),(349,128150416794022560659816468),(352,66497856869826268782346380),(370,4543799555339394357266725294301206),(371,1116998270905163831),(376,97020245041686963913449501),(384,1116978475602239515),(385,9150454358653925695640),(386,70730204160228680669446282),(403,123617277192009961460531234),(404,123315045737123898500644930),(408,68915893012529460567990440),(415,139104932995265),(417,1982694),(419,72846414644858892733243558),(420,118761685573767),(421,76171218835662161023672476),(423,557129238521819793298523873311),(428,309521584070553915114385768496),(430,963853886832238615),(440,174),(450,12322888955985366491143),(451,12027736550504451858438),(461,53340385092371818682350289003013963802),(466,70730683838633239379574991),(473,1121528813870252208),(474,1135044011537080521),(476,1094503917571219657),(484,12765628834200420605963),(485,297137347494716228791800496162),(493,118761685377159),(494,579422437386256546727319494803),(500,37782510941179011878084630),(504,596757829619378413292138127536),(509,16174686381),(510,15436873824),(527,4929165341136310976259480888131643),(538,1085485721589465289),(543,9187573055923462873301),(547,1026944424327389329),(548,16644915306),(551,8855450582408893153424),(552,1080987069898670224),(553,1008923428546789520),(556,57491443542417847953778846112267059206),(558,37782510941183410327478320),(560,12470512451469814947858),(574,109411771653769707727052827),(576,1139547609419415733),(579,9187564041576979701936),(586,15436562490),(587,104576695564622343550132250),(591,4612122917624860860447),(603,9150301215920327696438),(610,2434136767347830231678982132613144),(618,1026940026482163865),(628,19940793260979432362414474015183011874),(632,8458074324795364698291946002014234),(634,1121528812595183789),(646,2515266406971510306941989988876316),(647,76171219006822039359824091),(648,940906974040123966614305194044),(651,1026942225773822109),(654,1026944424931295389),(656,8412728729038313152669),(657,1117024664621293736),(658,307042983687456028022492430370),(660,1085489020795486401),(661,1135030266232520860),(662,3023201),(671,37782326473734976247775261),(675,16242262243),(677,15705358563),(678,623994324020014191021168885930),(679,309517351981630540618521722909),(680,29922832695026112912244742),(681,307042076882487431396084695084),(689,940939013525403965817992208413),(699,13282196222757367775272),(707,1080992019110232232),(708,927784406272385047),(709,1117024664621220008),(719,130305752514731),(721,16242204843),(724,10603913246),(727,1085495067505336465),(730,9298167940976811188383),(731,1085494517279621265),(732,9335174030111171870889),(737,12322861933837510909966),(739,1135039063399415980),(740,1080994218401956011),(741,1135037413930541228),(742,936862535571259531),(748,32342160285471893740576790),(750,130307833077937),(756,1288059732078313497),(769,37783396492990289057349692),(771,13724918087124272185396),(778,1117027414004367540),(779,1135041812513841332),(791,14352107383980324208694),(798,124523824041332732282282032),(823,190767348006926),(828,2031858),(829,9298280542513307254996),(831,14351864145614343323654),(832,8486466158039661658246),(833,14499438098204019736582),(834,1683603422718953213516427619811334),(835,14315123789751604543522),(836,14942159955973048975366),(837,15089733908562725388294),(838,9298244509318241714379),(839,3023169),(840,3514655),(841,3547451),(842,309519165923766794971811274812),(843,14499591230488700059682),(844,3350793),(845,3318029),(846,3350797),(847,837768498281513018),(848,3481873),(849,3547409),(850,1121528813869989997),(851,3350805),(853,3449113),(854,3547417),(857,5111761502069282085085689812615227),(858,3514653),(859,3547421),(860,3023135),(864,1121530462063755417),(865,238054401105934),(866,14794739135668052885538),(867,14499591248083033849922),(868,14462787848422581518390),(869,15053083658781287170102),(870,3187043),(871,1139547611231617208),(872,96218677100593),(874,3186995),(877,36272091640008663909163026),(878,3187015),(879,3383607),(881,3383611),(882,3416379),(885,3350845),(886,711649014735487006),(892,3547457),(893,3219811),(894,1085473625216540847),(895,209463475404888),(896,3285347),(897,3318099),(898,14942313105852063088706),(899,15052993570294320398402),(900,1035908187906162790),(903,4612172460518827057181),(904,1508768004824694864),(906,3481935),(908,282280555275775397087943393298),(910,1089951383434608754),(912,114857140170669537115316284),(914,2842911),(916,3514715),(918,4612208489316651565116),(919,1080944184179867760),(923,1040455772025503878),(924,810742502202245148),(926,1116972981198831736),(927,1053922586415644778),(934,1860080661596823626),(935,3416427),(936,2974043),(939,8855139778499468304443),(940,14020088509751939129436),(941,4169450593402942357552),(945,3481963),(946,2842959),(950,297140974714950986839901093940),(951,16242098231),(953,11585118278274758623261),(954,1950108670390165526),(955,963141229284086599958348816394),(957,6789212565475876470904),(958,309520072064724675183499501597),(959,1441187618846343197),(961,3416445),(962,70729023428980979902242951),(966,3383659),(970,1085489020191482032),(971,1044962122311327951),(976,9297807599670978142223),(988,684627416971264024),(994,1139547609419489461),(1006,2951834876848101343246),(1007,8486479672687237652682),(1012,32342160285471891861512206),(1015,132502560956561),(1024,9187573052624927908041),(1029,1085489020795486384),(1040,1121515068766748853),(1041,1589814654229102662),(1043,80273610948662),(1045,837749804301860922),(1046,864771402066083904),(1048,927821796849270862),(1049,75264598474125008059506897),(1050,12987070839973862924305),(1052,981864992377716826),(1054,1008886590141939808),(1055,125903880405126),(1057,2914918868503522131982),(1059,70730683825120790760251596),(1061,8634058125577939419334),(1063,972895730972352647),(1065,9298244509318241714380),(1067,1135006073687965820),(1069,9187564043225576104141),(1070,1026942225639629000),(1071,1089990971155439762),(1073,16644980950),(1074,104580053358461655569883162),(1075,1040450275608486035),(1076,30510117960608411251356660745974163549692723544070),(1077,72846340947973834312122568),(1078,1121528813870399686),(1079,2434178864865468816020628893401122),(1080,7707939643711617683618049972248634),(1083,9150666051479267909830),(1102,264946977058585738129508089873),(1115,1121529912375124149),(1134,12987629358351507005532),(1145,128108541042831),(1146,8412728728488490205391),(1147,12765583798204147130397),(1149,16980426966),(1153,63145348290970494991996903881989120026),(1154,16913186940),(1158,15436824666),(1182,15101272217),(1184,16108011632),(1185,16644980966),(1186,8523368657784717525126),(1198,1094495120471548102),(1199,1058459725174284427),(1200,12322934001327489499206),(1201,125359158403281),(1202,118761685925959),(1203,3383583),(1204,2629919),(1205,176473696845846),(1206,1562817794536857656),(1207,157784281153584),(1208,1288079525166702614),(1209,157784281120816),(1210,8264979067335235330075),(1211,1121523315976298665),(1212,66497856824778177679360139),(1213,8855148803293056737310),(1214,74962330121229603585056975),(1215,1058460275534569670),(1216,1026940026280878283),(1217,8412692695292820635790),(1218,309514329630133965006056062993),(1219,1026937277300465809),(1220,8412670174545636294795),(1221,3547423),(1222,1585329197751664657),(1223,8412683683694915035271),(1224,1288079525166702606),(1225,1085492868750647503),(1226,27808651491857247890653210),(1227,2031703),(1228,2031830),(1229,1884281),(1230,2031846),(1231,282280554095039643588122443794),(1232,104576695564619044209549341),(1233,11806479192865622130736),(1235,132506722082992),(1236,118211527385238),(1237,1288059732078305294),(1239,2629947),(1240,4611978784842518511658),(1241,8523422700980246069390),(1242,3121505),(1243,87420771614774),(1244,9297875165764312416380),(1245,1121523865262686420),(1246,3514721),(1247,2892097),(1248,176478126571600),(1249,3121439),(1250,157786428899408),(1252,37783396492986988710199325),(1253,3121499),(1254,3383643),(1255,2892123),(1256,2842939),(1257,2580767),(1258,1134987379708313724),(1259,1040449725382910154),(1260,1139536065151606984),(1261,1008893737302753358),(1262,7822338331537795268742),(1263,16644685902),(1264,14362869824),(1265,14362591262),(1266,68915892971990466314748043),(1267,1855545175393927247),(1268,1884374),(1271,932341891634380959),(1272,14315123807345938333762),(1273,16644292638),(1274,3579082729848245289008),(1275,788217356300238987),(1276,842269348257251467),(1277,932341340804694166),(1278,136352327270455),(1279,16644571200),(1280,16644833376),(1281,1085473625686343855),(1282,3383631),(1283,2892111),(1284,3579064711052628901902),(1285,3416411),(1286,9298280537558256320614),(1287,12765664863547799822362),(1288,1135013220848730224),(1289,1139547611231748312),(1290,4612172457219889520669),(1291,2951834874649078087697),(1292,11585118260681968443421),(1293,136905573990457),(1294,1121523865061171369),(1295,102266997989527),(1296,1134992872366907451),(1297,8929061886975671803965),(1298,9335174032309725266120),(1299,2398328957551734079502),(1300,711654509138894875),(1301,842269899086880907),(1302,9334975834338937225364),(1303,118211795427475),(1304,623996742093032377854448730280),(1305,9298244509318241558704),(1306,8486340030308973068315),(1307,16711983288),(1308,132505715417264),(1309,72543814295617704243101838),(1310,3481969),(1311,1135030266030686301),(1312,1080987070167130256),(1313,8486295003659689410694),(1314,111225787599529900205940815),(1315,76171219020309195453202601),(1316,7084382987553988771984),(1317,4612208486566060326968),(1318,1135037413930401964),(1321,2398346977999235465242),(1322,11584825526706659319834),(1323,2028404384168011861222355525255174),(1325,75264192533107112520720444),(1326,936862532081139847),(1327,76171514217785310546690228),(1328,8633913992245169733770),(1329,1026919682631098536),(1331,837705268711596057),(1332,623997044324487280414646984908),(1334,14020088509750529450013),(1335,3121467),(1336,14020088509751603503133),(1337,1058466322848465038),(1338,103915594293390),(1339,96218677321870),(1340,1085491220020134095),(1341,7637740263871517638790),(1342,11812552846),(1343,14020088508102268911676),(1344,932336942758183047),(1345,8486470663288824971407),(1346,73450730012249808406995078),(1347,1013428127551529110),(1348,13577366650333239574576),(1349,1040449725315760270),(1350,1026944424931451080),(1351,7084252354570109820987),(1352,8412710711340798935190),(1353,8412710711340798976150),(1354,936862535503962271),(1355,1085495067505270953),(1356,8855301946026721869968),(1358,1026944424662982860),(1359,968389382498336903),(1360,1121521666642092236),(1361,1026942225236975816),(1362,76171514204269013838266580),(1363,75264635363109006095352008),(1365,1058442130840871051),(1366,932356186829086879),(1367,119310837670039),(1368,1094495120471548054),(1369,1058466322915647686),(1371,9187564043226247192752),(1373,3579078226246335963158),(1374,76171514204269013099806900),(1375,3394610777814538117142),(1376,37781330205426611837419534),(1377,6862891406993494630427),(1378,127007620407462),(1379,1292566082363932698),(1380,1121520016703504534),(1381,1441220604597829661),(1382,9187573055923462799573),(1383,8265123242997524987979),(1384,34155733486843123370377230),(1385,13356005721448725102666),(1387,76171219020335037466517712),(1388,69823878608786598065922194),(1389,8892375597952793968813),(1390,129206845071506),(1391,3579064711049407315990),(1392,3579064711049407315982),(1393,3579064710499651502097),(1394,1288061931101593622),(1395,1040449725517127830),(1396,12765709902292852490266),(1397,616566985867709923647262564412),(1398,190771777732696),(1399,14020088509750865256508),(1400,4169450602750334599185),(1401,3579064711052628934726),(1402,103916332540050),(1403,13577312604388730871887),(1404,968382784086392978),(1405,4169450606599229603919),(1406,1085463728873414795),(1407,1585333595798102089),(1408,616566985867709923647262564411),(1409,37783101295536166142435376),(1410,8966158070098450620623),(1411,9187564043226314367183),(1412,95668787273871),(1414,4612122915974116999197),(1415,118761685926023),(1416,113812741693515),(1417,114363102478471),(1418,9298244509318174679241),(1419,119861331779735),(1420,309519165923789313520106602544),(1421,1040445326933483655),(1422,8486475169637500305608),(1423,8486466158589753508040),(1424,616567892894588977933727752392),(1425,1121520017039089872),(1426,190771777732688),(1428,10588723865274370416666),(1429,1121523315976634537),(1430,1121523315305160857),(1431,14020088512500852293692),(1432,8560329705974331457736),(1433,1121530463808970968),(1435,114857140314817161924935740),(1436,1121523315976560841),(1437,12765561280205473407007),(1439,3579082724901046706193),(1440,1040450275608510671),(1441,4612203982417885093917),(1442,1121528814205984976),(1443,1288072926217846801),(1444,1504311682318065678),(1445,1441187618577842201),(1446,175933739245628),(1447,238046347968526),(1448,2951834876848101343249),(1449,981886983818403975),(1450,4169319985712931749905),(1451,123616834470152191827386402),(1452,623997044324487282064988283088),(1453,1884247),(1454,37783101309053012942479389),(1455,132505111232621),(1457,282280554205729115229634494482),(1458,4612208486017445355549),(1459,60147454136610015368790030),(1460,113808983597131),(1461,2398346976348290105366),(1462,9298140877039728304144),(1463,12765561280206010277917),(1464,118761684787223),(1465,118211594018951),(1466,1878069771875745852),(1467,13577366650333239771216),(1468,75264524642109967228846280),(1471,136903694131257),(1472,4169432579004432842800),(1473,12765709898993713274909),(1474,72846340947976033335107729),(1475,12766097217358431739983),(1476,827042477460455760500823244872),(1477,1932097572630626384),(1478,972895731106177177),(1479,118761684885575),(1481,8929206035155875692742),(1482,1085494518957662409),(1483,1558361475721682970),(1484,911199133549191299056666550380),(1485,1089998668676423878),(1486,1121523315976626377),(1487,4169432588351825117201),(1488,100953939941839588544659470),(1489,1855611147165237296),(1490,4612231007314788229180),(1491,127008761258150),(1492,1040450275608019079),(1493,3579082725447916797974),(1494,8966090515553747280019),(1495,1089990971021205705),(1496,8929264583050610270409),(1497,9298244509318174605513),(1499,116009685147786),(1500,16644694215),(1501,1085492868750647441),(1502,262473513392650549699564290058),(1503,1040450275608092807),(1504,9187564043226314031272),(1505,1121523315238314134),(1507,716158662817660982),(1508,827009236169709322316370542671),(1509,1067478468093370536),(1510,1121521666105204940),(1511,4612122915974116933661),(1512,8560329705974532849870),(1513,41875732786451682386022610691887317136),(1514,623997044361412295409798979800),(1515,9298280542513911234761),(1516,136349642924089),(1517,1121523865061171353),(1518,1441220604597854264),(1519,14905509701243808317480),(1520,1441220604597854256),(1521,3579078226249758760989),(1523,127008761233513),(1524,1139547610493419733),(1525,579421832554398342737652990090),(1526,1121520016703463627),(1527,616559426170573551440616980560),(1528,616559426170573550890861166672),(1529,626472924550668016853850972358),(1530,240188176272918691969226989599),(1531,1441187618846277661),(1532,37782510941179012280967216),(1533,14020088505352482938909),(1534,96768768458795),(1535,8412683685340961161351),(1537,37782916774043986845720624),(1538,37783101309046965024546833),(1539,4464548965583463874585),(1540,123615100291544634567647238),(1541,14020966716625669070901),(1542,4611978784841981575194),(1543,122407096840658888262115334),(1544,8412728726288929980573),(1545,1441187618846318617),(1546,98967590600758),(1547,8966158069548157419667),(1548,981870484633411611),(1549,8634085101539662078048),(1550,127006881423459),(1551,1085463728873414798),(1552,932325396812218422),(1553,8892380097151891718286),(1554,1085463729074946190),(1555,15705333979),(1556,932356186829086859),(1557,1035924132972314758),(1558,896312544523829383),(1559,9003105606938620502163),(1560,1085463728604979342),(1561,1044962122311000233),(1562,936862535235526815),(1563,3579082731499056414794),(1564,842260551895662646),(1565,4169401058206027431950),(1566,869298643206905910),(1567,128108541042822),(1568,932325396946477110),(1569,1040428282691272873),(1570,869298644482064438),(1571,1288079523287638030),(1572,134706416214162),(1573,972895730300936330),(1575,98416425255046),(1576,968388282986913931),(1577,8412683685342639022215),(1578,788210208669253766),(1579,8929206034605582499975),(1580,1040455773166624934),(1581,8523413693780991524998),(1582,871585959134110393705593700449),(1583,125908511481958),(1584,936862535705018507),(1585,128107534688406),(1586,1121530462130905240),(1587,127008760782983),(1588,972895729025728659),(1589,117657945956491),(1590,1121528813870399654),(1591,1022436975872401546),(1592,1049465171377447046),(1594,15436726350),(1595,13577312602188029632529),(1596,15772115115),(1597,15436611648),(1598,39881383643386211227351677722457473051),(1599,1585335794821431325),(1600,67704015349025832409096246),(1601,1121530463204548777),(1602,14631485530),(1603,12322934001327489499150),(1604,5050921702712394336472547949453512),(1605,6936818043812565958802),(1606,1121528814205984849),(1607,8412526042313250930856),(1608,15637995687),(1609,1135037413930442924),(1610,9298244509318241452204),(1611,815247750492995727),(1612,8523413693231168536710),(1613,1094503917571063974),(1614,101716571013289),(1615,127008760971335),(1616,1080977169931051089),(1617,1135026963334570077),(1619,8892375604000980631728),(1620,12322906976431257542726),(1621,12322906976431257542670),(1622,968370137823658119),(1623,75264155684704447117074579),(1624,9187577554024525258919),(1625,6936818043812565958807),(1626,842269348727054478),(1627,1135028616763613340),(1628,8633787863964255625246),(1629,7969961829221736317074),(1630,127558852501670),(1631,96768768532615),(1632,1585329197751697487),(1633,1053944579802652841),(1635,1121528814205984944),(1636,8597223194671640666322),(1637,10604142622),(1638,16241639454),(1639,8892357587952868196564),(1640,15436333086),(1641,117658348216350),(1642,9335174027362191507637),(1643,9187577554575019221164),(1644,8043492043707663343646),(1645,12765628834750780792858),(1646,8633913992795529773222),(1647,132506788806686),(1648,4908912642396202648349303235002568),(1649,9298140884736309698590),(1650,65894353330339971014918343),(1651,9187528014429429596364),(1652,1013423729169260689),(1653,70428415436174596618125454),(1654,1080981022584717456),(1655,8597218685024632193230),(1656,1139516820946280621),(1657,96768768655499),(1658,626471413208890032881357258924),(1659,128104850071694),(1660,64986219880867479893917830),(1661,9298280541963685331113),(1662,1080977166776803382),(1663,869282146840879158),(1664,1121530463808970936),(1665,9298086833846011830353),(1666,8744810635517526139046),(1667,1585335794821455960),(1669,1058457524674879630),(1670,8458787380978076171463203540656154),(1671,16175112368),(1672,106692315775975040330727453),(1673,37783101309056312685486140),(1675,1121523863249158325),(1676,8265069165717538734161),(1677,932341339932188702),(1678,936862533691826311),(1679,564555066033151200969620537478),(1680,16309338339),(1681,1099011915177935026),(1682,12765628834200420999194),(1683,13355924648408021327914),(1684,9298023757610624966720),(1685,74961997935707891241967775),(1686,4624899479266078854838976766886022),(1687,124806650757288),(1688,1026919682631073959),(1689,8929151952371149840465),(1690,9150566931049000927325),(1691,1116961434917298230),(1692,1121502422705234089),(1693,123615100178952994481725446),(1694,1012654900665982928595003260938),(1695,5050854819189338533401534304747599),(1696,136903225057464),(1697,1085495068646301872),(1698,133601266843678),(1699,86869069873182),(1700,9298280542513239957673),(1701,1053941280395296874),(1702,1139547609419391129),(1703,927840490828922958),(1704,8486295003659353809030),(1707,1035926881885814886),(1708,1085495067438088337),(1709,15771984011),(1710,1441187618913443865),(1711,104576031414278396255363103),(1712,1121523315305357481),(1713,9187311814154826997899),(1714,16711983320),(1715,792357796103220073476047437872),(1716,7651278902),(1717,1085463728873529489),(1718,122408351372412926619615298),(1719,222109000056931),(1720,13578388967448719925321),(1721,932341891634380939),(1722,2069018727022511956627962493747206),(1723,74055635715979087561023695),(1724,134154915856568),(1725,9298212975316300472413),(1726,623997044324487282614945054891),(1727,111225787599529898595065873),(1728,7708172341677700124820318760296474),(1729,87421241901083),(1731,9298276025712023183453),(1732,12550774955),(1733,932341891634348167),(1734,11812520078),(1735,11409866894),(1736,1121528813870096557),(1737,15033172055),(1738,1085482420906836113),(1739,1121524407836917814),(1740,1121523314097201318),(1741,16107044951),(1742,106393515834313753963986961),(1743,842269349196734606),(1745,4169450606599229636687),(1746,37782879876059934434238478),(1747,8043708243427744768027),(1748,16644276252),(1749,1121528813870317752),(1750,76167713706561583562072155),(1751,8928926761944420720733),(1752,837719562094108699),(1753,1139547609419653304),(1754,118477903405421912725274630),(1755,8855491110951476633678),(1757,63173938086708093874684044),(1758,1121529913448792245),(1760,9335174030110903369933),(1761,1562817797959811164),(1762,1026919682966642856),(1763,1089996466230231208),(1764,1884275),(1765,34156102417216046910119953),(1766,8892353066758370107560),(1767,3579078221848289452046),(1768,16644784218),(1769,9298140900131283918875),(1770,16913465468),(1771,16644522042),(1772,16644964464),(1773,15436283928),(1774,981883686357368922),(1775,1040450275608486038),(1776,9150566947541339070491),(1777,106394622638973023098249308),(1778,871585959134056320822714048603),(1779,9298240005716868702286),(1780,940910601039015841510602686524),(1782,9150593986187239162008),(1783,69823878775441777262977166),(1784,8929151952371149709393),(1785,10552519480646496935958),(1786,8043618171438351753274),(1787,8486484144393913065499),(1788,76170370064718250629636177),(1789,130872714015405558066536474),(1790,584378731421040985658298343599),(1791,869295894897729693),(1792,1288108114616737823),(1793,118207567044691),(1794,869298094524981393),(1795,34156102444244244965580829),(1796,981871590654828571),(1797,86446682316374402262327318),(1798,12550758539),(1799,4612231007314721120315),(1800,8892357580805170086086),(1801,75264044999738604926918859),(1802,136904567431383),(1803,7600761188634916790331),(1804,16175112400),(1805,1049465170840576134),(1806,68917073739273562312286415),(1807,68917073739274662092333259),(1809,37783101309046415268732945),(1811,136904567160984),(1812,111230030769521959713120310),(1813,75264524642109967430238414),(1814,9298280541963685273767),(1815,76171514199766513923932329),(1816,76171514199766513923932334),(1817,616566985868164852638690050200),(1818,1094498969097773234),(1819,8486344543253510054022),(1820,972895731106586825),(1821,6862837375893064073265),(1822,34155991687204313780920337),(1824,1116998270905221177),(1825,856730678146176996341057290266),(1826,80273879416966)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2457315,get4 s2457315 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2457315 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2f844ff8b5918f5 0x13ec29a873b0df2 0x149c1fa837b096a 0x1f621bdc48d0a62) (w 0xbbc176895b09ae 0x390c18485950a4a 0x1be44e6878d06ae 0x1cec398831d0636)) (q (w 0x253c25a853513ea 0x245c46383c510aa 0x97c20f837b129e 0x195c27d85cf1016) (w 0x14c429383f507c6 0x193c003805d091a 0xc8437f8de885df 0x2c621bdc8f1116a))) (q (q (w 0x107e22e88c10842 0x24bc23d85b110dd 0x2bbc33682011092 0xc846058bdd14fe) (w 0x29fc2d6847c899b 0x13ac20f84cd1182 0x1cec37c8cdb078a 0x1e0c398878d139a)) (q (w 0x144220fc5350e66 0x27fa266c8b90642 0x12d420f86311c1e 0x9b40cc87a88a23) (w 0x144445f894908ba 0x14d43998783099a 0x2e2c3c44511896a 0x149648884cd0842)))) (q (q (q (w 0x225429dc26d1695 0x65c0cc87d90f62 0x1084299873b0df2 0xdec2888955118e) (w 0x195c2f584fb05de 0x174298852b096a 0x23c21bdc64f000e 0x383c40342438486)) (q (w 0x27341e2841f1676 0xa6220fc5350e62 0xa34190830f018e 0x211445f815112e2) (w 0x27343c1841f102e 0x1ccc37c898b0d26 0xa6629a873b0e62 0x149220fc42117e9))) (q (q (w 0xf1420f42998532 0x253c48b8955103e 0xbbc1218299083f 0x17ac27d849b06f6) (w 0x17425a86570c9e 0xfd42944243800e 0x14c42da42998a4e 0xbbe121864f000e)) (q (w 0x193c00385310531 0xa66121805d091a 0x32843e1858905c9 0x14c429581b1035a) (w 0x3742172c80911e2 0x20621bdc9f31abe 0x336a288c9111abe 0x1e344e683c508fa))))) (q (q (q (q (w 0x220c03d89aa8a4b 0x1cec4c581b10f46 0x29fc292880d0f8e 0xdec26b85110b5a) (w 0x1ccc3c18731139a 0xdee27d84b50a6a 0x5445a381b10f51 0x262c1bd8817121e)) (q (w 0x12d427d85350e76 0xbbc14c82e5083e 0x1c298852b0486 0x12d432b864f09f6) (w 0x133c6eb400780ba 0x138a14cc65b0487 0x1d40ab42e5832e 0x55e21185c3070a))) (q (q (w 0x229c0ab81990f35 0x13bc06582e516b2 0x30dc3988a05139a 0x123425a84fb0a6a) (w 0x61c1e288991052 0x5e445482991142 0x22944b186570c9e 0x66471d40cb8cb6)) (q (w 0x32c45584211632 0x14ac29388a106e6 0x123425a84fb0532 0x195c454889f00ba) (w 0x1c45888971136 0x5c2065c65b0c9e 0x195c02e88a512c6 0x55e32d80070c9e)))) (q (q (q (w 0x1f8c43889cb1341 0x9620b8c8b11152 0x1c4398825f0e9a 0x2b446608b1906e2) (w 0x5c429088a10842 0x20140ab88ab0b5a 0x12d427d88970196 0x193c45888a500ba)) (q (w 0x195c454889f078a 0x32e32d80071136 0x196c32782430b69 0x1ec0d8879a82e3) (w 0x90c29588a115a2 0x5c440281571156 0x226c45483c50196 0x17425a8007113e))) (q (q (w 0x196c32b864f09f6 0x357407f896a800f 0x32e3068b3280bb 0x2f720abc72519b5) (w 0x2d1a0b8c30d135e 0x2cda121c423138a 0xfd43ca429985ba 0x1e9c315879885df)) (q (w 0x251c315889486f7 0xc341178218870b 0xe0460e42198622 0x28f46548591148a) (w 0x1e043c38a050f1a 0xf1453f85ad0842 0x24fc315888c845f 0x16b46e18cda883f)))))) (q (q (q (q (q (w 0x14466b28aa689c7 0x149653f89cb19b5 0x2cea293ccb91031 0x306c4904529964a) (w 0x237c21089108a57 0x16260d887a68a7b 0x2cea2dac3c515a5 0xe3c4c7461995da)) (q (w 0x1abe13f85b6871f 0x1ba640484211031 0x279a175c2eb0d0d 0x97c1a846ff939a) (w 0x1c6e3ab88c086a3 0x17a2391c1411139 0x207444985e98282 0x1b23a0c7d70ff2))) (q (q (w 0x50402e406d884a 0x1d5e6db86668e9b 0x336c02180790d09 0x28144e6840709d6) (w 0xf1421185370e62 0x1ebc31087988d0b 0x1e1e70c8b588ee3 0x2d9a0abc1570315)) (q (w 0x1e5625784b108ae 0x16d639387630b69 0x15ca3ffc1f51b31 0x249a41dc39703ee) (w 0x57c41848458a56 0x26f4660484982c6 0x12242468b1c90ab 0x21c61368a2690df)))) (q (q (q (w 0x336440b489d80f6 0x2c744378ce09233 0x189c4ab486f800e 0x14845d8492f8c42) (w 0x170452f45218a3a 0x24fe6638d010af2 0x2f54437ca8d10dd 0x24042678b2317ae)) (q (w 0xf142ca4901926a 0x25ae0388a7c92af 0x20824d2c5851439 0x2af44d2482185ea) (w 0xcfc0f3858505f2 0x4040818802934b 0x1f7c70c8e128203 0xa92081c4cf0872))) (q (q (w 0xd8c15f877b0666 0xcce0ce87e4857f 0x265229fc5050a7d 0xc94453477b828e) (w 0x1fa43f147df8fe2 0x1f9644f889b1152 0x150a3f4c02703f5 0x3c65d48a7951a)) (q (w 0x151c0fb809f1662 0x16f412a82590352 0x2f6c6478bcb0916 0x112c55088211666) (w 0x2adc2f383f7194e 0xcfc2bc8d49198e 0x2dba243cd0f090e 0xbd4647499593a2))))) (q (q (q (q (w 0x23cc12c42f985f2 0x25c456148f384aa 0xbbc29749ad8312 0x28dc19849c7999e) (w 0x1ec0c649cb86c6 0x199c1b086a493a3 0x15e44ac86010c9a 0x244a352c33f1666)) (q (w 0x2eac1bf814108c6 0x22420c84370862 0x2d0443384b1023a 0x1f5466680ff126a) (w 0x10de1a1876f0722 0x244c433c3cd13ad 0x12d45e68abb0862 0x1dbc4978935086e))) (q (q (w 0x1f5466680ff0686 0x22b43308912886f 0x10845d5813f0282 0x1f5407f843711da) (w 0x6dc4918ccd0fee 0x10de0de81a50362 0x22b44a5832514fd 0x194c330865d12b2)) (q (w 0x27b60cd87f713d7 0x27b44a885791735 0x24bc1a184090702 0x32542648ada93db) (w 0x25442bc86a504fa 0xdc44f586530cba 0x1fdc49783430ede 0x69422646a58336)))) (q (q (q (w 0x121c50ec5e7134e 0x2f045ce8b0704fa 0x113251bc5790a8e 0x121c2f389a7175e) (w 0x1fda243c57904fa 0x335c0cd860114da 0x15e42cc8cc70506 0x197c456833f12b2)) (q (w 0x121a527c92f0686 0x331c2ce8b071ad6 0x121e4d28bc104fa 0x264c25a8d9d1245) (w 0xbd4309864d0536 0x26f43d68dc719ae 0x17843c4828b0506 0x121c2cc8a4f198e))) (q (q (w 0x26942bc8959146e 0x24bc1a18935067e 0x20d449144878ede 0xfb46374a378352) (w 0x9401584150ae6 0xd0c3b7839118ae 0x312c62c4a4f8012 0xf341ea8bcd0a8e)) (q (w 0x293c1e6c391126a 0xd0c3b7892f0012 0x1eb407f8870949f 0x1cdc61a808d199a) (w 0x1c417189510a8e 0x26043ea885b079e 0x132426b8bcd1bde 0x1dbc1c8892f126a))))))) (q (q (q (q (q (q (w 0x2e02528ca4f0686 0x14c02c86d11436 0x151c3cb85750e6e 0x24bc6bb8b3312a2) (w 0x25141ec884b0832 0x29445c98379149e 0xf5c1a1876f0722 0x1dbc1a18a51128a)) (q (w 0xf5c1e646d1949e 0x7041a08662879b 0x23412783631396 0x31644bb8caf186a) (w 0x26041e785470e6e 0x132426b8bcd1bde 0x24d438e8945099e 0x27921a0c3cd0722))) (q (q (w 0x1cdc4bb871d9042 0x14c2a38bcd06fe 0x2941a083d907a2 0x293c36888c3079a) (w 0x1dbc1c8892f126a 0x30a443940a58686 0x1dbc1a180a50722 0xf361ed89448683)) (q (w 0x26ac40d809b10e5 0x1eb44c6873b1316 0x38443ea843112a2 0x132426b8bcd1246) (w 0x24bc49a84b5099e 0x2a2c03889d70722 0x10c63b78343014a 0x2a2c21883410799)))) (q (q (q (w 0x2961a1876f014a 0x142c456813f0485 0x244c32989590cc2 0x33343fb807b1b9e) (w 0x6b43d68d331246 0x25440db81bb0342 0x23b41a182fb1b56 0x24bc3b784d7014a)) (q (w 0xec06981368683 0x2efc08a81971792 0x262c50289d11036 0x2e043b4875d05ae) (w 0x1eb4699826d18ee 0xd0446180a511da 0x1dbc26b8dab12a2 0x622069c92f0686))) (q (q (w 0x1be44c5835502fa 0x3dc5c0876905ae 0x25620bec4210bae 0x140c28589130ca6) (w 0x1b46195866a8863 0x1a1c09e813b0eed 0xb5c16f8189031a 0x288c10d82488277)) (q (w 0x1a409d83530632 0x183c308837f1b8e 0x17442d586d112b2 0x1be44c58a3d0f06) (w 0x330439d87350e66 0x97c13182690862 0x1fdc491842102fa 0x67c0d581b9199a))))) (q (q (q (q (w 0x235c499893501a6 0x230c05288ed109a 0x36ac4a88b2d0682 0x15fc2ba864b0c02) (w 0x24bc3b784d70c9a 0xb5c52940698686 0x2ca457280d385b2 0x22b43fb8a23027e)) (q (w 0x1be45ee89588277 0x10241bf8717145a 0x12bc1c0838d08c6 0x24d44c889130962) (w 0x135c05288ed0686 0xd04461892f0ede 0xc5c6348c8a827b 0x4f445683370436))) (q (q (w 0x1dbc26b8b470272 0x294476807b125e 0xf9423f84c4827b 0x101c29c8537073e) (w 0x259c38a87310812 0x333403d813d0d7e 0x65c49187ad1be2 0x235c49981af0356)) (q (w 0x294476862d0c42 0x19544ac413d8246 0x26844a5417d9596 0x2564330865f1226) (w 0x5f437789cd0caa 0x230c05288ed0276 0x25aa0bec7f70682 0x102412f8a230436)))) (q (q (q (w 0x1be4502835706a6 0x10c429b873b0e62 0x1eb449183810846 0x206c0cf81a30962) (w 0x371c09e87f702fa 0xb7417b812f0262 0x294476893500d2 0xd0c59683411186)) (q (w 0x21cc497876f09ae 0x4c65b8840880d3 0x2ccc6d582c90c2d 0x19442a38bc0827b) (w 0xdfc2e28cc704e6 0x2ccc308860f1b8e 0x5f61a1892f126a 0x24d4124c5150a41))) (q (q (w 0x11fe4b284088683 0x2ccc66787150916 0x22744e889510d7e 0x6cc20c87ad00f6) (w 0xd0c49a83410a86 0xb8c07f80a511da 0x24bc26780690faa 0xcac3a643418ede)) (q (w 0x195433089591226 0x1f541a0813b0fee 0x166c64e413b80d2 0x38cc309854705fe) (w 0x2f341bf8b331b56 0x9fc66385e707ee 0x24bc49a85790d5e 0xdc4034834d0ede)))))) (q (q (q (q (q (w 0x6143fb43418686 0x4ac18c80e502f6 0x1cec37c86ad1aba 0x2b7c29c83f90272) (w 0x24d425a8bcd12c6 0xb8c07f876f125e 0x4a2072c0690faa 0x2d5c345803701d2)) (q (w 0x12f426087070d32 0x26ac29c807d00fe 0x1bdc4b386ab137a 0xb8c07f86ef0de6) (w 0x1c1a0bdc2690842 0x295a1fcc4bd0982 0x1f403f82b70182 0x262c35689ab0256))) (q (q (w 0x3fc56f85390e76 0x256432a88ac8257 0x2d5c19382b78636 0x357409583f90a2b) (w 0x24cc131826902f6 0x1f54171884d11ae 0x4ec491842100d2 0x14861f180a511da)) (q (w 0x1a2c332814b0a19 0x13041fc8aa51a76 0x330429c84b5097a 0x15d44b389bd0312) (w 0x1f403f86ef0dee 0x148451383571702 0x24cc49a837907c6 0x3fc497884d11ae)))) (q (q (q (w 0x108403487d505c6 0x294476813b1246 0x1c140ff8bde8a1b 0xfac25e84c105fe) (w 0x175466085390592 0x28f44de864d0c8e 0x2e0437a86f70aea 0x7fe210834d06ae)) (q (w 0x5ec1fc85151ab9 0x2f340ff8269109a 0x248c3b789350a1a 0x1a43ea82e30276) (w 0x24bc31080a511da 0x5ee49988d70c56 0xc9c19485b317dd 0x2e241f38af6864f))) (q (q (w 0x1cc439a8a05147a 0x1c445c443e78842 0xf9c66083e507d6 0x1084386874b0aee) (w 0x357419382b687cf 0x9a41f38b570842 0x2f340ff884d0c5a 0x248c4a8876f126a)) (q (w 0x1a43ea82e30276 0x24bc31080a511da 0xade49988d70c56 0x1a2c01b80c10251) (w 0x26ac0c4807d00fe 0x1bbc37989670d56 0x5ec1f38699056e 0x3fc316884d0982))))) (q (q (q (q (w 0x14345e681ff04d2 0x4ec491876f126a 0x23b403487d505c6 0x18ac4978621014a) (w 0xde4a8893311ae 0x4ac39d86f91ab9 0x98c13480370a72 0x10842868bcd03fe)) (q (w 0x24d4053834112a2 0x18ac42688d71266 0x23b4310876f125e 0x1a43ea82e3014a) (w 0xde666813b1246 0x1ffc060c2c905fd 0x3941c08b331b56 0x15e438a85e70812))) (q (q (w 0x289c4a886bf04be 0x37c403d889d13a2 0x248c1b880370f5a 0x24bc1a682e30276) (w 0x3fc05288ed0686 0xde03487d5199a 0x15b4489865d0a8d 0x102429b83810a02)) (q (w 0x15e405288ed0846 0x3964ac8343125e 0x240409e841908fd 0x1cc40728923099e) (w 0x63435f89670e2a 0x18b43b7892f00f6 0x3fc05288ed0686 0x2f02072c0690faa)))) (q (q (q (w 0x2f2c2de85471b2a 0xdfc5e688211b8e 0x16bc2db8cc70886 0x269407287ad0516) (w 0x24bc49a8579067e 0x10da072c3430ede 0x6f449181b11b5e 0x230c072895112b2)) (q (w 0x4ae3d68ccd006e 0x1fdc28186531225 0x6f40d884371246 0xdc46180e512a2) (w 0x4ae3d6812b199a 0x2c4056826500c1 0x1c2c1c38001002e 0xf9438386c70d3a))) (q (q (w 0x33040bc84bd0982 0x24cc49181c10a72 0x109405387d511ae 0x4742a3883a8003) (w 0x12c422780db15ba 0x18ac00084cf095a 0xd0c316876f125e 0x259c39886a1014e)) (q (w 0x1c542048381080e 0x1f5407f818d0d7e 0x4ac212807b00d2 0xdc46180e512a2) (w 0x21cc05288ed199a 0x118c2ba89ba8003 0xefc02284f9148a 0x1c2c0ae8b89070e)))))))) (q (q (q (q (q (q (q (w 0x140436387f71226 0x130427d850b0a12 0x14e466084b5097a 0x235c499873b0ed2) (w 0x1f54316892f0c56 0x10843b7800100d2 0x1eb201bc0a511da 0xd5c3fb826d0332)) (q (w 0x1a43ea82e31596 0xfe401840458002 0x39c2d982d30d16 0x142c1928bfb0ee6) (w 0x1542018c77305b2 0x994135832d0286 0x29fc66d83c50b22 0x197c4a585ad1512))) (q (q (w 0x1a944898031115a 0x1e0c21b87ad00ea 0x1ccc4e6878d147a 0x142c29b87310e6a) (w 0x114461819b0fee 0x1be435686b70d26 0x213446b8933006e 0x108400080690faa)) (q (w 0x1fda01bc0a511da 0x39628580b18332 0x1be402281a51185 0x1eb407285370e76) (w 0x1084000803700f2 0x2c201bc0a511da 0x252c32989131c0e 0x432a8651115a)))) (q (q (q (w 0x230a058c0a511da 0x66c2ba812b9c7a 0x381c1c087f70ada 0x252c32989131952) (w 0x195432888ad0a8e 0xdc4ac80b10f5a 0x29447683430842 0xde00080690faa)) (q (w 0xe042a18ced1725 0x244c5ce8ca913b2 0x194432985471296 0x2c626788ed126a) (w 0x2f4c2ba81a90255 0x24d405384250162 0x1f5405288ed0686 0x133c2e7800100d2))) (q (q (w 0x1dbc49780371246 0x29c0d387ac814f 0xde00080371246 0x248c3fb84311981) (w 0x29447681a70332 0xdc50287310002 0x6a449140a78f5a 0x22b44898e070163)) (q (w 0x194432a86531296 0x28143988a368257 0x66c3fb812b12b2 0x1be4053853b1186) (w 0xdc03487d50e2e 0x4ee05288ed0002 0x244c4f5850b0161 0x1fdc09589590276))))) (q (q (q (q (w 0x29c29d88c30336 0x1c5c38986f90f06 0x1f5405288ed006e 0x1c6201bc00100d2) (w 0x19ac073847b0706 0x22b419288f70062 0x252c328865f12b2 0x101c1e383c50782)) (q (w 0x28144e687830812 0x1ccc35686b70d26 0x140c660873b0e62 0x18b442688d71266) (w 0xdc03487d511da 0x34cc3d6819b0fee 0x6a449180a5034a 0x1e0c4f640318002))) (q (q (w 0x33043988733140a 0x694699803711da 0x40d48923014a 0x248c01889130862) (w 0x40cd81a90fee 0x29e0cc8a228063 0xd4c29d87ad0cc2 0xc446182e30002)) (q (w 0x3b2058c0690faa 0x4a416d82af0862 0xe1c0018017003a 0xfe44f886a70dba) (w 0x18ac46b893307ca 0x1f5426084bd0c5a 0xe0425880f900d2 0x14e4660876f096a)))) (q (q (q (w 0x1f5401888c305c6 0x1bcc35586df00d2 0x101c20486f7137a 0x23b405886ef140a) (w 0x31da001c037014a 0x151c0d387ad17ce 0xe0400189230cba 0x29447683430812)) (q (w 0xc446180370002 0x1bd451e86ef140a 0x69c49140038162 0x5e4768d330842) (w 0x2fca00ec1a70001 0x10245e986470702 0x1bbc5c08a050aea 0x743d6853b04da))) (q (q (w 0x173c4768935099e 0xc446182e3006e 0x5c00180690faa 0x24bc3b780a50002) (w 0x8dc27e8552803b 0x20d466083a1078a 0x102420385d5015e 0x281451e86a1137a)) (q (w 0x1bbc37a86f71702 0x2c6171853b04da 0x12d45c98be912b1 0x330429c83810a02) (w 0x1bdc50289bd0812 0x244c01b88ed0dde 0x29400080170006 0x74491892f0ede)))))) (q (q (q (q (q (w 0x256432a80a681db 0x1eb41718353008a 0x244c00e89230162 0xdc01888c30006) (w 0x1a43ea8001002e 0x11646b80a511da 0x13f426082630aa5 0x14e45c083c50a02)) (q (w 0x15d42038af71982 0x3b45028a3d137a 0x11437786f50dee 0xb8c01b88ed11ae) (w 0x1a43ea80311186 0x400b80031226 0xe00e8923014a 0x2f045ca827d1439))) (q (q (w 0x121a00bc5790a8e 0x5c32e89130a02 0x1dbc19f89a512b2 0x254400080a50686) (w 0x5e298892f0006 0x9fc0458d9f1929 0x252c5e086850f5a 0xcac456865f0a8e)) (q (w 0x235c2808aeb1602 0x61c05288ed109a 0xc4a885790002 0x5c4618343125e) (w 0x4f427c401d92b2 0x101429c83bf096a 0x28144de80e51be2 0x5ac27d86ef0dee)))) (q (q (q (w 0x15bc5808bdd0702 0x22b45e0886d1076 0x244c32e86610a8e 0x2944768959003a) (w 0x5c46182e30af2 0x24bc00189510686 0x1a43ea876f0002 0x2bcc2df8c8c803b)) (q (w 0x5f4018c4b5179a 0x2e5443683c50702 0x194c2a3894b1226 0x23b449a801d0ca2) (w 0xc4a88343014a 0xc200ec76f125e 0x21b459583c50702 0x194c2a3894b1226))) (q (q (w 0x29447689350ca2 0x24bc00189510686 0x32f2018c01d0ede 0xde2bc865f1c5a) (w 0x244c32e85471c5d 0xdc4568b010a02 0x230c00e803112b2 0xc4a8892f002e)) (q (w 0x83465340178686 0xb2419f860f05fe 0x151c2cc8cc6803b 0x6a417f8e33041a) (w 0x36ac164801d154a 0x5c49184cf1666 0x400189510af2 0x24bc3b7834300d2))))) (q (q (q (q (w 0x25a45ee4003926a 0x15d45c040179322 0x151c2b9401d85ba 0xe00188908063) (w 0x11623c849d0e31 0x29620d84ff0a6d 0x161a053c575173d 0x4fc0c540b198c6)) (q (w 0x3b607d868a81cb 0xeca094c60f1665 0xf2a095cb45048a 0x23c612413b840a) (w 0xf61dd803c8287 0x13aa0b5c4211411 0x2146cf417b8a02 0x7fe182841682fb))) (q (q (w 0xcca102c5b51341 0xa2e28088bb0a0a 0x108c29b8a070b85 0xade65a8194855f) (w 0xdc2193c0b908a9 0x320c2f34333984a 0x1c9427943418b0a 0xeee04d83708707)) (q (w 0xf1e008800d1a3d 0xbfc63281eb19e9 0x93c32780308797 0xbf417b8a628063) (w 0xf9e4fd837087cb 0x39021f5c09306e1 0x1641ff443197b2 0x33bc3234437809a)))) (q (q (q (w 0xa6c2f044439666 0x2cac2dc8546889f 0x264223cc5851426 0x101a23dc1510706) (w 0x13ec38a85430832 0xf140c581570d7e 0x331c139886088ff 0x184423c8d4f0b82)) (q (w 0x2ce44ee44879666 0x4c008800d0b7e 0x264c0958b451a5e 0x11e42af8611090e) (w 0xd0a243cb330252 0x30ac1b8449d8c9e 0x121e243849c8a1b 0x14566f989ad113d))) (q (q (w 0x7fa290c0711b19 0xeb42b645518012 0x9b41aa45999662 0x16ce13685d48b37) (w 0x6222dac26f06e1 0x7342cb44a38946 0x159c12a41cd8392 0xf1459f45b78bbe)) (q (w 0x16f62be85e68b73 0x20644068e07102d 0x1f6c4048805101e 0x23f4316888c8b87) (w 0x17461628d168b8b 0x1dba2f0c5650c8d 0x1a6613a88810cb6 0x1932352c2f51b79))))))) (q (q (q (q (q (q (w 0x15c2060c6470182 0x1fa412a46a79692 0x140466046ad84b2 0x38607082a68d5f) (w 0x13ba153c4210a71 0x7e420a47058a06 0x1b5e38086d68e17 0x1c12380ce2910f5)) (q (w 0x280c43d4705828e 0x98413382ea8e1b 0x1cd2175c35506a6 0x2be05785390d42) (w 0x104c20a83af10b9 0x2c8c267886e875f 0x8409980388d43 0x15c420a82090166))) (q (q (w 0x15fc1c5864d077a 0xf145a8402189ba 0x1eac4a488eb1942 0x253c28287f28073) (w 0x24440a888aa8167 0x177c02c82588267 0x23c62887971516 0x5b461f8c228717)) (q (w 0xada1dec09b0012 0x169c638822b0232 0x96c2ef8413186a 0xef404d8c3f03a2) (w 0x324415b822a89bb 0x104c61a8d1d0b4e 0x169c1ef45718136 0x3244540841709ee)))) (q (q (q (w 0x15c421785df04b6 0xef604d83bd09ba 0x9746758c911869 0x79c04d8579077a) (w 0x188c00143bd83d6 0x13de18d8b5689bb 0x54455f8b111755 0xb8c07f8a268ae3)) (q (w 0x249c64388f08e23 0x9b44b78b468e4b 0x1d364b1880a8e97 0x28ea3b7c6250005) (w 0x11d23bbc4150a82 0x13646d947ad8916 0x1fa6671880e8fab 0x1fde6508d191241))) (q (q (w 0x2e0a405c5010b71 0x27344b381410946 0x128c32b85268947 0x1bbc37887830cda) (w 0x113a40dc5050ede 0x15e440785ab09b2 0x206c575866d1666 0x2054368832b0c02)) (q (w 0x1e0c40e88071026 0x18a437786f10946 0x1b12227c5050c3e 0x155c303876b104a) (w 0x302c3368237090a 0x1e040c181810da2 0x16a40a084a30d62 0x141430f86250c5a))))) (q (q (q (q (w 0x2b2c19583550402 0x113e316844f10f6 0x12160f886d7053d 0x2b3468084db05fd) (w 0x7940f582850c16 0x7b4419812a850b 0x136e21284088947 0x18b443c865b0edd)) (q (w 0x28e414d84e08aaf 0x34046d583b3091e 0xbe41b1448f9a1e 0x16a612c83310436) (w 0x209a303caa10c99 0x1052314c0250126 0x3ca358c41707da 0x1204168849101a2))) (q (q (w 0x353a079c6110676 0x17cc577433b8506 0x1e0c1868491851a 0x54435d86e51416) (w 0x742308c5011322 0x9fc2f346c59c1a 0x1b5e04b81948da3 0x121a3b5c5850bcd)) (q (w 0x2f2a40dc401179a 0x189c00048218aba 0x1a631380688003 0x50a010c4330041) (w 0x14142a74143843a 0xe3e1b9838e8867 0xda26cc4d917d1 0x343c3a640378caa)))) (q (q (q (w 0x1d3670c8ad68a9f 0x143a419c3751911 0x36c1ee450f8a26 0x7260e48bbc87bb) (w 0xe3a079c2f501e5 0xdf4419437786ee 0xe3e0f5893e86fb 0x1a12117c501045d)) (q (w 0xa1464946858b72 0xdc2142ccc70766 0x213612f883393de 0x21865df839710ed) (w 0xe440048def1895 0x21ce62d8c5918ce 0x2532440c5fb0959 0x256c3fc89151342))) (q (q (w 0x34d4391894c9123 0x256c3fc87af122a 0x1e863d0881e8e47 0x22b649381a9037a) (w 0x1084461c5ad0e1d 0x2b3c0a88b5091af 0x90a476c401120e 0x20543d387f10a16)) (q (w 0x2052121c947146a 0x23b43d248fd99a6 0x1f963f2880491db 0x3ac02f869d0e0d) (w 0x6040c18215042e 0x4940c0405f861e 0x49633784ec81d7 0x6063e380ff1105)))))) (q (q (q (q (q (w 0xee09b81b70075 0x4de3eb86210f79 0x19be619820f1885 0xdc234ec83b06e1) (w 0x1bfc27649019b3e 0x207c5fc8806922b 0x226a491c80d100a 0x24be40488df02a2)) (q (w 0x349201cc0391221 0x19bc1b8493382a2 0x87e10f86ac8cdf 0x107c1bd85b91219) (w 0x228249acc7519be 0x203c470891f11da 0xf8602983e091db 0x24fe005800f013d))) (q (q (w 0x1c940b7c16f122d 0x209a392c8f112aa 0x38024a8c7090c56 0xeb422649599316) (w 0x1e9468c8b5092b7 0xf1440788e11242 0x259648388e1123e 0x16421d1c3a30089)) (q (w 0x37444ef8449078a 0x101c6438d1892d7 0x2606190805c92df 0x20724c6c0ff07d1) (w 0x8bc60388191602 0x201c3da8d450642 0x203c40f87e9100a 0x1e4a4d2c809101a)))) (q (q (q (w 0x248c403881904da 0x272e28088f09247 0x2e0a4eec9811175 0xbdc32449eb88ae) (w 0x1f8c19588b093db 0x272c46f4a079442 0x282669488b89397 0x175c2e984211bcd)) (q (w 0x28761908c029437 0x21aa511c43902d9 0x22d2435c48d12c6 0x22aa516c8c10842) (w 0x9e43b54a378842 0x14e420e83288ed7 0x8cc34343298a6a 0xd4c100866d1816))) (q (q (w 0x8b40e4423386aa 0x1076186830b008e 0xe244c985cd0869 0x19b4537830e886b) (w 0x36606c82a88b9b 0x229a154c6410bfd 0x1c33141038206 0x287c54888fc914f)) (q (w 0x122471a84930c96 0x152c409837f091a 0x346c1b8448d8cb6 0xedc2ef85869027) (w 0xa540d983448b0f 0x19f41ad82c50caa 0x34b2162c20f0c86 0x5cc14782950352))))) (q (q (q (q (w 0x156c0068011088e 0x12043ea8543041e 0x15e42ad89d9058a 0x189c441400d8afe) (w 0x2232147c913041f 0x223c3f087991b96 0x21fa1a2c069058b 0xa3c666834500d2)) (q (w 0xa3e05c81bf00d3 0xe6449f87ad1975 0xa62b9825d0052 0x32445c9876f0d31) (w 0x6bc06085870052 0x151c11c81e5051e 0x7ac1bc861506e6 0xa605c8291085a))) (q (q (w 0x21e4380868f17ed 0xc313887b0fc2 0x6740d180c10aea 0x19540f2825f0052) (w 0xde430a80b90ca6 0x10b40f5864f0cfa 0x90412286510a86 0x289429140298b6a)) (q (w 0x8e60f681e5076e 0x8e432784d90cf1 0x91433e85430052 0x68c034428f8482) (w 0x181c1b082ff035e 0x7ac147861502e6 0x194432781ed03ca 0xa411c80b90ca6)))) (q (q (q (w 0x904122867d0a86 0x7b4673402987f6 0x1a6014851f0a36 0x27641d88b9311f5) (w 0x193c28d81ed00d2 0x191a034c0290a26 0xa601480690ce6 0x227c0a08a290fc5)) (q (w 0x187c34c40699832 0x90631282748473 0x9163e382e31171 0x220a147cdb11105) (w 0x10942d94291988e 0xd6e25a8d06868b 0x275c20a80531289 0x19640034399909e))) (q (q (w 0x12060058a848763 0xa26cc5eb17ad 0x146e31385138cb6 0x16ac50a451f8f32) (w 0x1c465584190bca 0x1c9c13e871504b2 0x149466d83710f56 0x10cc19281470426)) (q (w 0x14141e2851f0f36 0xb4c1a88cc68a3f 0x1dcc3b8879906f6 0x1cac3d586f90d26) (w 0x285466d85250b56 0xcac28283c5028e 0xeca1a8c51f0f3a 0x17228fccc707ee))))))))) (q (q (q (q (q (q (q (q (w 0xb9c1a9458782a2 0xa1c6e642e7918a 0x30ac01785508b67 0x20b22a8c09b04ba) (w 0xdc22dac111022e 0x2c44570460784a2 0x355a30ac15108f6 0x117c6ba4673841a)) (q (w 0x13ac00d804308b6 0x2734655840519b6 0x30a200dc3c5140a 0x193c504404387b2) (w 0xfbc589467d8cb2 0x2d6c13a43ef87ea 0x2f744b489708d1f 0x1dc60128a5c8edf))) (q (q (w 0x38da3d5cc2906e1 0xdc247dc0090126 0x21a427548fd811a 0x79c54c486995d2) (w 0x186c07e82f283cf 0x1a5c4cf86890dc2 0x244e06282ad03ba 0x43c2d58cc716b5)) (q (w 0xad460988930cd2 0x1a0c34382eb0d52 0x209444383210cfe 0x984133825f10fa) (w 0xbae67d899c856b 0x9d45ff89b303f6 0x1bbc3c082b5020e 0x1dc371825710fe)))) (q (q (q (w 0x2b04186807100f6 0xc1c10982171226 0xc841b886650b1a 0x21f44128889110e) (w 0x984133825f01f2 0x24343008aee927f 0x6bc32c86c1110a 0x26cc3f08343133a)) (q (w 0x2fc13a87bd02fe 0x2a415a810701f6 0x21fc038807300ee 0x1bbc3c08b470316) (w 0x1b9c37186b50d22 0xc84183893f061e 0x2a616e80f91112 0x1aa414f8625021d))) (q (q (w 0x1a2434182ed0db2 0x1dc06282ad1226 0x259c371818b061a 0x30343778217042a) (w 0x221c19080a906aa 0x3052054c87d104a 0x16ac2f1827304f2 0x15e415582b10cd2)) (q (w 0x18944cb8b5b053e 0x2ffc4d98c2a821f 0x43e444810f04ea 0x9b42e986330db5) (w 0x29fc33485f10906 0x1b64087888f0b5a 0x1dc10980c50d12 0xc3443f807100e6))))) (q (q (q (q (w 0x28f45a3818b061e 0x1bd44b386e30f06 0xdc418386ef0de2 0x3e443e88250642) (w 0x9b4054888e821f 0xc840878be106a6 0x15e41c78c948153 0x43e2f58dc90cf2)) (q (w 0x1584247849b0d91 0xbcc09186ad0c62 0x1b84109863119f6 0x163433282dd021e) (w 0x13cc32c888282ff 0x224c31b86690b1e 0xc14f80cd02fe 0x1a5c44786d5021e))) (q (q (w 0x99c13682dd0d0e 0xd4c10a82ad04be 0x1bbc187830d17c2 0x259c3728a0b0f06) (w 0x209405481890d76 0xdc4332858d110e 0x34c0c440a98642 0x2a619080a91652)) (q (w 0x34e08d81190e79 0x189c087c6590005 0x85632b800282ff 0x67417242678c4e) (w 0x2e54232851b02ea 0x2efc1cb88610966 0x18b434c80090016 0x5fc4ce86270006)))) (q (q (q (w 0x56c0ac873c853f 0x231418f82e6855b 0x108c3d781a5033e 0x273437c87310a6e) (w 0xf1428187050e56 0x37443108267129a 0x5543bf42b182fe 0x375446284311a6a)) (q (w 0x280432781a90346 0x22bc1568da90562 0x65409c829f02d2 0x26cc47786270006) (w 0x24e44ce862d0d32 0x37443108267129a 0x26fc5ee416982fe 0x193c6ea8de5053f))) (q (q (w 0x66446284311402 0xc3fc819b033a 0x4540bf8dd10c4e 0x1a642008621115e) (w 0x55456542ad8c5a 0x375446284311a6a 0xac4500864f0352 0xc1568179028e)) (q (w 0x25340bf8dd10c4e 0x18b434c811504ce 0x55631088af02d2 0x314467b838b0a45) (w 0x5e608d879718b6 0x5e4477865b02a9 0x1a644ce816901a6 0x189c00186210c5a)))))) (q (q (q (q (q (w 0x10c414f8de282ab 0x66c0cb8199118a 0x188447782b10ff2 0x1fe40cd82e682d3) (w 0x13bc38285970612 0x1cc437c89cd0f1a 0xefc20c85370e76 0x26cc5458415022a)) (q (w 0x374449c81690722 0x5542a28267129a 0x26743278d871baa 0x18b434c86270006) (w 0x22ba0aac62102fe 0x55631081550a36 0x1bbc37881471a19 0x196c565832b115e))) (q (q (w 0x23142188da91a6a 0x28040d481a3033a 0xc3278dd502aa 0x25340bf8dd10c4e) (w 0x37520aac62104ce 0x193c00141698c9e 0x1cf2156c627053f 0x25c04880d3182e)) (q (w 0x319c2fe8b728563 0x1a64313800302aa 0xaba15ac99d0c5a 0xbc45ee42e59b0e) (w 0x10c46d48d35115e 0x68c0ce865b118a 0x1c41728a010352 0x55415888ef078a)))) (q (q (q (w 0x1a643138003133a 0x1884133894d0c5a 0xab46ea817f1ba2 0x2814398853485cb) (w 0x12d425983810816 0x1cf46c3879508e2 0x69c0418a0101a6 0x1c415a82e50f5e)) (q (w 0x55415888ef078a 0x1a643138003133a 0x1884133894d0c5a 0x20e156817f1ba2) (w 0x2b2069c621103a 0x141402387a500c2 0x118427584f30a02 0x15dc1b6836f0756))) (q (q (w 0x1b3434d87030e8a 0x7c4101822d0e86 0x2b4c5bb8a890b2a 0x18b431586210b5a) (w 0x35ec56840478c4e 0x1d740238657123e 0x28143518a0b0e9e 0x1fdc4b787170e26)) (q (w 0x2f401a84b5099e 0x189c001862d0d32 0x19942e7840109ca 0x281412f8ba2808f) (w 0x10942038c8f0ade 0x73c0f081df0e12 0x20fc00a81d5192e 0x100431580a1008e))))) (q (q (q (q (w 0x106459187f6808f 0x2cc6bf879080c3 0x6743ca828b0a0a 0x28143ae84cf0352) (w 0x1c2e78061080e 0x1004313800309ca 0x286332862d0d32 0x20ec12c808f008d)) (q (w 0x16542a2825f0426 0x247c4228ad31512 0x1c4c3a7862b123a 0x28141b886650eba) (w 0x1c2e78061080e 0x1004313800309ca 0x1abc050862d0d32 0x1842038a050e62))) (q (q (w 0xc27280070b9e 0x18b434c84010c4e 0x189c00180d30cae 0x4e44fb8370808f) (w 0x115c1cb84f313aa 0x193c25784b1128e 0xc31580a1806a 0x2b631686990c4e)) (q (w 0x133c059c64f124d 0x101c3898a0b015a 0x139400385cf00c2 0x1a6420086270006) (w 0x12d461d40ad8c5a 0x18ac02380ad0142 0x18420387131416 0xc27280070b9e)))) (q (q (q (w 0x1a6406984010c4e 0x14ec46340478c5a 0x1f646608ca30336 0x1c5c37c864f0f62) (w 0x1842038a050e62 0xc27280070b9e 0x18b434c84010c4e 0x231c510859a8143)) (q (w 0x196c0d4819d1162 0x189c00187b1124e 0x28431380030c9e 0x18420387170df2) (w 0xc27280070b9e 0x18b434c84010c4e 0xd5c55588be8143 0x30416e820903be))) (q (q (w 0x2a242eb85750c9a 0x1ea413688be815b 0x16b45fe859482ab 0xa2c32b81548517) (w 0x64c0d480ad04be 0x1a6408c81150236 0x2b631380030c5a 0x22ec145c8b715b1)) (q (w 0x97c136825b04b2 0x195c48f42b19236 0x20f404782b11512 0x18ac05687a5123a) (w 0x1c4c3a786270006 0x1d741b881190236 0x101c38b86f9140a 0x1a6420085cf00c2))))))) (q (q (q (q (q (q (w 0x30745bb40ad8c5a 0x247432b891f15a6 0x18ac05684cf155e 0x1c4c3a786270006) (w 0x1842038a050eba 0x18b434c84010b9e 0x11c08a80a10d5e 0x1842038a050e62)) (q (w 0x100400380d30b9e 0xc316869909ca 0x273443440478c4e 0x1d4050c079140a) (w 0x108c68382af0e62 0x189c316862b0f36 0x1d628088991052 0x19f43ce84230a65))) (q (q (w 0x1be44de83571176 0x21a2056c7550ea6 0x28415742b180f2 0x1e7445985330e62) (w 0x18b431588bb0cfa 0x4b2050c6270006 0x7cc07c82db0066 0x1e41c0825d0966)) (q (w 0x233c2038ca900e2 0x281435587a50f92 0x1bbc379845d0dbe 0x2d1420c80a11346) (w 0x15542d88213042e 0x16442cb81cd0b56 0x17f468082dd015a 0x189c001827d0bee)))) (q (q (q (w 0x1a6426b84cf096a 0x15141e2825f0c5a 0x73a019c18f06e2 0x6540e3815b02b2) (w 0x7e40178aaf04fa 0xcc2b7856d1c62 0x133c2008579031e 0xce316869909ae)) (q (w 0x1be45088b4b118d 0x97c68185390e76 0xcc3ec8927031e 0x133c25a85cf0b1a) (w 0xc200864f09ae 0x20c31686990c4e 0x1e632b894e8067 0x28648f845d117d))) (q (q (w 0xa1c35282831a95 0x193c01980790142 0x195c12f84cf096a 0x189c00180830af2) (w 0x1e8a019c62d0d32 0x1bdc13f89bd1b3a 0x97c45c8be106e2 0x1a941418ddc80f3)) (q (w 0x193c48b8079050e 0x10040198659120e 0x15e432b84cf096a 0x1a6431380030106) (w 0x1a9419d40338c5a 0x23c40e58579050e 0x238432c88df0c9e 0x195c12f84cf096a))))) (q (q (q (q (w 0x216c62f8bcc80f3 0x2b628f8bcc8143 0x2b203cc07911ca 0x28403c80331a1e) (w 0xc31686990c56 0x2e52019c0830c4e 0x1e628f837f0bee 0xdfc1d688811729)) (q (w 0x2e3406040ad90a6 0x32c59985b30bf6 0x8342bc86571426 0x9cc698412d9b56) (w 0x834096856f1c62 0x284c0658dab0cae 0x359403c8d650af2 0x20c0198acd1666))) (q (q (w 0x189c001862d0d32 0xdfc40080ac8067 0x2f345668b331426 0x1e62bc8d0f0a3e) (w 0x20e6988d2f18d9 0x20c13985f71c61 0x284c6b2820d0cae 0x15e46d58b330196)) (q (w 0x15b425285fe815b 0x1e742dc88b4825b 0xd5c6b388b90cfa 0x36745b641598cb2) (w 0x26f429c85351a06 0x56632c81590dee 0x22ec0e3c1510151 0x241c493891f0f4a)))) (q (q (q (w 0x152432c89a502b2 0x340416e82bd025a 0x389c041864f0c1a 0x9fc13c827304fa) (w 0x133c26b80a106e2 0x1e412f80ad096a 0x18b434c862b0af2 0xcc18386270006)) (q (w 0x37540e38dd08143 0x189c001864f0cb2 0x9fc13e87af118a 0xcc31080a1103a) (w 0xc2a4894d06e2 0x2b631080a10c4e 0x1e5c62c85df0e15 0xc846ea412d8722))) (q (q (w 0x23bc5a3864f1652 0x19646e88151025a 0x9fc13e87af118a 0x18b434c80ad06e2) (w 0x28440e86270006 0x2ca2056c0330c42 0x6d450041598642 0x195c4a687231016)) (q (w 0x1ebc5a3815913fe 0x37440a886270006 0x37540198621103a 0x6c444841c78142) (w 0x84c18841cb8c42 0x25c403882d904b2 0x1cac4c586931322 0x189c00186570396)))))) (q (q (q (q (q (w 0x20746e88151015a 0x72e01986210142 0x25c416c82d702e1 0x23140b8c32102b2) (w 0x37440a881c70396 0x37540198621103a 0xc32781c78142 0x28447783710c4e)) (q (w 0xac5ff41cb8c42 0x73662c8c5b1612 0x10e407c83e91401 0x207420a89b30832) (w 0x188405089390066 0x7ce31686990722 0x195c500854107e1 0x259c25a87311a0e))) (q (q (w 0x1c40498991128a 0xc316869903e6 0x188440e8dd10c4e 0x7ce01980a1015a) (w 0x5a20fcc6b106fd 0x15f40e6883b03e6 0x189c00181cb0f2e 0x1a6431080a11272)) (q (w 0x189c00186590c5a 0x18840e3887482d3 0x28020e3c0a102fe 0xfc425a84391a0e) (w 0x1cc40e388ef1682 0x18b434c862112ce 0x5a40bf8dd10a92 0xc3278dd5015a)))) (q (q (q (w 0x13520e3c0a10c4e 0x12bc3eb8565134e 0x24e407c80ff0966 0x5440e381888397) (w 0x5a40e5817f1ba2 0x284019881d015a 0x71e310862d0d32 0x1ebc4b58bbb16bd)) (q (w 0x11ec393807b0ec6 0x207420083c51266 0x15244a685451272 0x5a40bf8dd10c42) (w 0x115c0508033015a 0x18b434c81c708ca 0x11ea056c6270006 0x384420a83bf00e2))) (q (q (w 0x2b447783911326 0x37440e3845708ca 0xc316869902fe 0x24e4019881d0c4e) (w 0x2172019c6210142 0x10441cc83a50772 0x2c12056c0070722 0x1c056899312c6)) (q (w 0x192c50f8d2282d3 0x258c54989930c16 0x192c50f85fe838f 0x355c1fd82ee8397) (w 0x72c305860d06fe 0x195c2a5874d0b0a 0x12b425784870712 0x5fc00381c70802))))) (q (q (q (q (w 0xcc4ce862b1256 0x1a643138003060e 0xfac0e941cd8c5a 0x17fc1fd8d570546) (w 0xc1c0e383af0a96 0x16145e683ef0a9e 0x5fc003886b0c82 0x18ac49586270006)) (q (w 0x734316869909a6 0xc32b8033133a 0x2f3442741c78c4e 0xfac20941cd87de) (w 0x1c2421a8aa303a7 0x11c42328993039a 0x1a640bf8007038e 0x24ac31380030c5a))) (q (q (w 0x71e019899d0c56 0x73621783d103a5 0x119430581cb095d 0x7ce2a58a6903a7) (w 0x7345e684870cae 0x189c001862d0d32 0x2674315892b060e 0x7ca0e6c4010066)) (q (w 0x7ce2008bcd090e 0x2052151c92b0cae 0x1c404b84570c2a 0x1dc41c98bff153e) (w 0x1a6425a862b1256 0x11c461742b58c5a 0x1a6415a884e85b7 0xd046ab42b58c5a)))) (q (q (q (w 0x1dac1b842e585b6 0xb943068d5705cf 0xad438486570a96 0x2c8c48e8659121a) (w 0x2674151842f038e 0x1a643138003060e 0x18ac0e680330c5a 0xde421784f4839b)) (q (w 0xc1c4ce862b0546 0x189c001862d0d32 0x19ca0e6c1cd0066 0x110c32685e70c1a) (w 0x2a5c32642a399de 0x13043b642b58b0a 0x1bdc4de8535097a 0x376c1a983e31496))) (q (q (w 0xb7417b832106fe 0x191c32588bd0b06 0x355c155860d116e 0x11944868501056a) (w 0x24ac31082a308da 0x2c8c48e81cd11a2 0x193c4a3862d0d32 0x26740e386270006)) (q (w 0x2052151c0330c56 0x120407c81190bb2 0x108c15842e591ce 0x1fc40cc837b055e) (w 0x27343848705007e 0x2054398811b140a 0x210446885d90a6a 0x193c4a38501096a)))))))) (q (q (q (q (w 0x18b434c86270006 0xcc0e688e7078a 0x205201fc0f90c56 0x273459d8cdb1b06) (w 0x14d401f87311506 0x243428083c505ca 0x239c32b8659083e 0x251c25a891d039a)) (q (w 0x1a6431380030c9e 0xfe019862b0c5a 0x71c31686991646 0x107a158c033133a) (w 0xbc61e282e58cae 0x12d40e688e7186e 0x11b4486850108ae 0xc32789470562))) (q (q (w 0x2c8c48e82a30c4e 0x26740e3862d0d32 0x90a151c62b0066 0x239c0db81a1035a) (w 0xb6470542438c56 0x1fc451a804102b2 0x210449488d1060e 0x1e9a158c62b102a)) (q (w 0x239c0ac8b470356 0x90c45e82b1102a 0x193c4a38307039a 0x2c8c48e86270006) (w 0x26740e3862d0d32 0x2432158c0330c56 0xac40a882f38cb2 0x189c001862b102a)))) (q (q (q (w 0x65c6fb42b18066 0x1a4c52a8bdc8613 0xc24276872b0df2 0x2ac422b890d0a02) (w 0xc841588115171a 0xc1c26b8243117a 0x1a64591891d039a 0x71c32789470c5a)) (q (w 0x18ac3138003133a 0x26f446e42438066 0xd4c52586f70c02 0xd3419082e305fe) (w 0x18b434c8b23123a 0x193c4a381e503d6 0xc4ce81c70546 0x90c6ed862b0c4e))) (q (q (w 0x1f7c02f42a38066 0x130421185890fe2 0x1cc429a8537014a 0x1cac4e686b70d26) (w 0x22f432b841f19b6 0x234418385010546 0x24740e688e71252 0x251c31686991646)) (q (w 0xc4ce81c70c9e 0x90c6ed862b0c4e 0x66c6fb42b18066 0x140415188bd0562) (w 0x193c4a3817f121a 0x2c8c48e86270006 0x26740e3862d0d32 0x151c0330c56)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16241639479),(1,1982578),(3,1094496220117393614),(6,5132066195198657317092247775617196),(8,1026919682631073931),(9,1026919682631073939),(10,788217355763310608),(11,37782289463144991978414094),(13,562165579976300144974562315531499812175906),(14,8597015966407490805808),(15,127242025229758921382625287),(16,1121523315909451977),(17,109412682498185),(20,9335174021313803460781),(24,76473192207292168823758991),(25,132506653777975),(26,1094493471136538771),(27,1121528813870080169),(28,4868357726708844335851576957853722),(29,4381495708741934918596408827347078),(30,977373488317800582),(31,8892339569155639828535),(32,2535548817783202240660741470543901),(33,1058459725174530187),(34,34458075608697675058839570),(35,3225259687867441854286529409826830),(36,774704907479539853),(37,774704908217745549),(39,96768433021074),(46,2398346975798534291481),(47,234988638077703220236388424989183592296723222729269264),(48,75264487699076176057335889),(49,37222603098597377640259602120770150536),(52,8043618172539943247899),(54,309519165923766788373600247825),(55,3394610782212584628246),(58,30907471878496549515729067655993704503),(60,9187573055923462791344),(64,193138594659002634868287946758),(65,75264524642111064458494120),(68,1040445877024596103),(80,1121528813869031479),(81,1715940181867454520),(82,1585320401255915597),(83,8596691698438763839505),(84,37782879758955349006303249),(86,73450766964293001883082960),(87,29319698112926089977380876),(88,8855486620552029077654),(89,133605696176224),(96,9187523502581048737944),(97,8458787380978076171463203540525082),(100,52174511276858908223245567086349860904),(101,9187573055923462799541),(103,127242468005662085500534803),(105,16643448862),(108,133053390676119),(111,1040449725315375251),(112,133055068405939),(114,1288061931101593614),(115,85837127803408787347546131),(117,703177749821813142582290751511),(118,1012654900665982928595003195398),(121,626472922631931891616528400535),(123,4169432588352093806640),(128,117658348617751),(129,5050916747929848845424482691178696),(135,1794162),(146,3394610782210705539086),(148,9335174030110903435477),(149,1121528813870252205),(150,8892371099301170503857),(152,100953275899579284265820174),(153,8855419042361449373723),(154,8265118727857723637904),(155,16644243480),(157,297137347494716231541116469282),(158,76171514204273961841918163),(161,1085463729074856075),(164,117570471193471488694116358),(166,117570471175457090184601610),(170,8633940996796946661425),(171,32342160285471891861487630),(172,10588994084000791715866),(179,707150362641645626),(180,73451135912689123448275159),(181,4169401058206027399182),(182,114363102224523),(183,9298212975317508284491),(184,37782289463144991911305242),(185,1026944424327389391),(187,981886983952621703),(188,5030609578316005951336709367120011),(189,12765709902292852555850),(190,842269349196734603),(191,1794103),(192,981868287690530839),(199,16174686353),(225,100949475383920686996774982),(227,132505982689335),(228,32040223802813787805122570),(229,616567893005251421379398942871),(230,132505043165239),(231,91819019944070),(232,94018043199622),(233,75264598406562766439227578),(234,124804368777350),(238,14905419600110310195234),(239,92918531571846),(240,95117554827398),(241,99515601338502),(243,1080969475833340048),(248,194621209362531),(249,41377150591097023482573975074213822650),(252,8412670174545434951822),(253,126455112851590),(254,126455515504774),(255,8634058125027579117706),(258,309519165923793816569373777949),(263,14630674522),(264,131957033476281),(266,1925234),(268,94911671576630320557146122),(271,8671005639326553186472),(273,623994626140594960057253593254),(275,1053944579064430763),(276,1053937981860438154),(277,1053944578930204810),(279,571966081251154743316013768764),(280,111234457600773039487164461),(281,7870515857365382719099762832277538),(284,1753209),(288,14362820723),(289,1085481869673717815),(290,8043645190834743615543),(292,73148535509391543813988509),(307,1925175),(314,14362820694),(322,5111783787710920992413176739266705),(323,9298244509318174482601),(325,41377150566336408791470465588995088530),(326,12765561280206010277919),(327,981886976972283931),(328,10552519424569524854798),(329,874060931337305936670510252112),(332,114857140314784724117061689),(333,1085492869623087313),(335,2072690),(337,1085481870076370999),(338,102266662445202),(339,1585329197751664719),(340,75264598438093461523153074),(342,2072631),(343,3579082724901046591502),(346,1121528812863619241),(347,6899870504772298784910),(348,517249969341432039186687935647780430217282),(349,128150416794022560659816468),(351,58337460004466084392616056),(352,66497856869826268782346380),(354,594281946773462707135102500895),(365,9003105606938956046483),(370,16309338218),(371,136905372598441),(373,9298244509318107234473),(375,132505983885488),(376,1094501159395778635),(377,16309338202),(380,75264044855604722401665196),(384,1116978475602239515),(385,9150454358653925695640),(386,70730204160228680669446282),(403,8855446076609772716209),(404,1010265462141132823407404638274),(408,68915893012529460567990440),(409,132502762373262),(415,139104932995265),(417,1982694),(418,13577312604387052888081),(419,72846414644858892733243558),(420,118761685573767),(421,76171218835662161023672476),(423,557129238521819793298523873311),(424,356564514194065579107261063184),(428,309521584070553915114385768496),(429,1585386374235431003),(430,963853886832238615),(440,174),(443,118210990121095),(445,15436218384),(446,75264598469620858474914005),(449,1292583126337929242),(450,16913318012),(451,12027736550504451858438),(453,596756922740532746384017973387),(460,8523368657784785199302),(461,53340385092371818682350289003013963802),(465,34458075608697675394416658),(472,133605495595214),(473,1121528813870252208),(474,1135044011537080521),(477,13892837519),(478,75264524651106718908276895),(483,8412526041763293757582),(484,12765628834200420605963),(485,2821383229397899311282636839930986123060641944),(486,8523368657784717566090),(493,118761685377159),(494,70730278001249820706267283),(496,1053962173398212751),(498,9187505471138766872729),(499,113810125045910),(500,37782510941179011878084630),(501,13892706443),(504,596757829619378413292138127536),(508,123314123386405014953541657),(509,16174686381),(510,15436873824),(526,6368939089060312379133258705018920),(527,15705358442),(536,136352327991353),(537,37782879876059936313393181),(538,72846193315469501341966475),(539,8707854109071897878667),(543,9187573055923462873301),(547,1026944424327389329),(548,16644915306),(551,7084261361771176714269),(552,1080987069898670224),(553,1008923428546789520),(556,57491443542417847953778846112267059206),(558,37782510941183410327478320),(560,12470512451469814947858),(572,9335174030110903435433),(573,3357676757270472679438),(574,109411771653769707727052827),(575,557138303620693416452764680206),(578,34458149440694021641363474),(582,5050921700899005575513860916625438),(584,517286689366230118061172669833153459150879),(586,15436562490),(587,104576695564622343550132250),(590,2072806),(591,4612122917624860860447),(593,9187573055923462873261),(603,9150301215920327696438),(610,2434136767347830231678982132613144),(614,7707909931336695836263705259753531),(618,1026940026482163865),(620,9298280541962477576307),(621,12322933991431280402446),(622,1982567),(625,309520072839559989372977274906),(628,19940793260979432362414474015183011874),(632,8458074324795364698291946002014234),(635,1012669107979486760398422941730),(646,126455246864518),(647,8892371100401353335003),(648,9187577558973267247304),(649,1532018),(650,10552519497145680912406),(651,1026942225773822109),(653,1531959),(654,1026944424931295389),(655,1121528813870227632),(656,11812519951),(658,309519165923766794971609792538),(659,8855491084563197567006),(660,29319845736435871566487583),(661,8855491120847081283680),(662,3023201),(670,8855419053355559501905),(671,4612095886679368613917),(675,16242262243),(677,15705358563),(678,623994324020014191021168885930),(680,70730646931628243079741599),(681,307042076882487431396084695084),(683,712762),(689,940939013525403965817992208413),(696,512567021671301089449495224342),(699,13282196222757367775272),(707,27505460743210812892766233),(709,1117024664621220008),(716,8560329705974331482318),(719,130305752514731),(721,16242204843),(724,616563055457122893113695993998),(727,1085495067505336465),(730,7932964726946336424000),(731,72846377854976078946623658),(734,1085494517749383337),(737,4868357728522676066395152671014942),(738,15705227370),(739,1135039063399415980),(740,1080994218401956011),(741,1135037413930541228),(742,37782916774041237999403034),(744,136904768463029),(748,32342160285471893740576790),(750,130307833077937),(752,9187577554025263595719),(756,10551947467966604615705),(769,37783396492990289057349692),(771,11476983951),(776,309519770017737200168606097422),(779,1135041812513841332),(780,29319845736440269612998687),(788,7637740259473471168566),(791,14352107383980324208694),(798,124523824041332732282282032),(823,127008761004201),(828,2031858),(829,9298280542513307254996),(830,1094480269077618752),(831,14351864145614343323654),(832,8486466158039661658246),(833,14499438098204019736582),(834,17780392065163277217908578819422519313),(835,14315123789751604543522),(836,14942159955973048975366),(837,15089733908562725388294),(838,9298244509318241714379),(839,15436791994),(841,3547451),(842,309519165923766794971811274812),(844,1753174),(846,127008761372807),(847,837768498281513018),(848,616563661211475943816483684552),(850,1121529913448865973),(851,100953866267494516076961806),(854,1035924683063902376),(856,113813212414094),(857,5111761502069282085085689812615227),(858,3514653),(859,3547421),(860,3023135),(864,1121530462063755417),(865,238054401105934),(866,102815814008966),(867,14499591248083033849922),(868,14462787848422581518390),(869,15053083658781287170102),(871,1139547611231617208),(872,1085495067505189009),(875,932332544376094855),(878,3187015),(881,3383611),(882,3416379),(884,8855364983771751915550),(885,3350845),(886,711649014735487006),(892,3547457),(893,3219811),(894,1085473625216540847),(895,1562811199614845007),(896,111230030769548350676860982),(899,15052993570294320398402),(900,1035908187906162790),(902,8892177421424763863094),(903,4612172460518827057181),(904,2398324453952106733582),(906,3481935),(908,282280555275775397087943393298),(909,8855301932278463569979),(910,5050884557257033510424541899374731),(912,114857140170669537115316284),(914,6774948801943641015287354764525582),(916,3514715),(918,4612208489316651565116),(919,1080944184179867760),(923,1040455772025503878),(924,810742502202245148),(927,1053922586415644778),(928,86447346399161059162128475),(933,34155069282443883503108113),(935,3416427),(936,2974043),(939,940906974040069923420387377230),(940,14020088509751939129436),(941,4169450593402942357552),(946,2842959),(949,1121528812326477993),(951,37782289463144991978414102),(952,114363102060679),(953,11585118278274758623261),(954,1950108670390165526),(955,8855414550312466382990),(957,27808651491857247890653213),(958,309520072064724675183499501597),(959,1441187618846343197),(961,3416445),(962,70729023428980979902242951),(963,76171514199766513923891408),(966,3383659),(970,534855082268526168386226962446),(971,1044962122311327951),(976,9297870661063897899023),(981,113813011087499),(982,1103514964244193426),(988,684627416971264024),(994,1139547609419489461),(1002,1139547610023633080),(1006,2951834876848101343246),(1007,8486340029207381065789),(1010,4746623651378161915606844475654158),(1012,9298167939323516395550),(1015,132502560956561),(1019,1080987069696835665),(1023,1121523314097250473),(1029,37782879903088132489469969),(1033,113809252540446),(1037,76473745654666871608828108),(1040,130304208887976),(1041,1589814654229102662),(1043,80273610948662),(1045,837749804301860922),(1046,864771402066083904),(1048,927821796849270862),(1049,113811266027679),(1050,12987070839973862924305),(1052,981864992377716826),(1053,1040455773166362759),(1054,1008886590141939808),(1057,2914918868503522131982),(1058,9298240005718076661856),(1059,70730683825120790760251596),(1060,7600900817820719300686),(1061,8634058125577939419334),(1062,113810863284273),(1063,972895730972352647),(1066,1932106369059225679),(1067,1135006073687965820),(1069,9187564043225576104141),(1071,1089990971155439762),(1073,16644980950),(1074,104580053358461655569883162),(1075,8523382168583667310797),(1078,1121528813870399686),(1079,569521335145023207765188395208),(1080,34154552733061479466672142),(1081,69823878815974173909311662),(1083,9150666051479267909830),(1102,34155069282441684479819793),(1107,76170960707363512923046074),(1110,9298028276053860540431),(1115,1121529912375124149),(1121,37783101309056311880015901),(1131,37783101309056311812907037),(1142,4746638510286148794878871739301968),(1145,1049465168827113642),(1146,8412728728488490205391),(1147,12765583798204147130397),(1149,1035941726299480203),(1150,13892722831),(1152,102815948218510),(1153,63145348290970494991996903881989120026),(1154,16913186940),(1158,15436824666),(1162,34155733486844772839186458),(1164,8634058098081557733406),(1169,41875550185329618828039415127968710686),(1175,8043708259925788049435),(1177,104576031409769848825667615),(1178,40047740033817424747429685159969693788),(1182,15101272217),(1184,16108011632),(1185,16644980966),(1186,8523368657784717525126),(1192,126453636219014),(1195,13355929156955451023402),(1196,1950137259840200735),(1197,8265082710607389057168),(1198,1094495120471548102),(1199,1058459725174284427),(1200,12322934001327489499206),(1202,4868357728522676066379758568210458),(1203,3383583),(1206,1562817794536857656),(1208,1288079525166702614),(1209,157784281120816),(1210,8264979067335235330075),(1211,1121523315976298665),(1212,66497856824778177679360139),(1213,8855148803293056737310),(1214,74962330121229603585056975),(1215,1058460275534569670),(1216,37781330205429360616488985),(1217,8412692695292820635790),(1218,309514329630133965006056062993),(1219,1026937277300465809),(1220,8412670174545636294795),(1221,3547423),(1222,309514329630138465306879975449),(1223,8412683683694915035271),(1224,1288079525166702606),(1225,1085492868750647503),(1226,11621863147636018077725),(1227,2031703),(1228,2031830),(1229,1884281),(1230,2031846),(1232,104576695564619044209549341),(1233,11806479192865622130736),(1236,118211527385238),(1237,1288059732078305294),(1238,10552375365460568563734),(1239,2629947),(1240,4611978784842518511658),(1241,8523422700980246069390),(1242,3121505),(1243,87420771614774),(1244,9297875165764312416380),(1245,1121523865262686420),(1246,3514721),(1248,176478126571600),(1249,3121439),(1250,157786428899408),(1251,5111763976136230234897721209520284),(1252,37783396492986988710199325),(1253,9298140911124588765262),(1254,3383643),(1255,2892123),(1256,1288072926217814033),(1257,2580767),(1258,1134987379708313724),(1259,1040449725382910154),(1260,1139536065151606984),(1261,1008893737302753358),(1262,4543735157975533664551676160458777),(1263,16644685902),(1264,14362869824),(1265,14362591262),(1266,68915892971990466314748043),(1267,1855545175393927247),(1268,1884374),(1269,12766097227253968789533),(1270,1121530463204581529),(1271,932341891634380959),(1272,14315123807345938333762),(1273,16644292638),(1274,3579082729848245289008),(1275,788217356300238987),(1276,842269348257251467),(1277,932341340804694166),(1278,136352327270455),(1279,16644571200),(1280,16644833376),(1281,1085473625686343855),(1282,3383631),(1283,1135009371148263485),(1285,3416411),(1286,9298280537558256320614),(1287,12765664863547799822362),(1290,4612172457219889520669),(1291,2951834874649078087697),(1292,11585118260681968443421),(1293,7464550728467797728579036809797680),(1294,4612172457769041354800),(1295,102266997989527),(1296,1134992872366907451),(1297,1085491219147350155),(1299,2398328957551734079502),(1300,711654509138894875),(1301,842269899086880907),(1302,8855365002463449587776),(1303,118211795427475),(1304,623996742093032377854448730280),(1305,9298244509318241558704),(1307,8855274878243026100282),(1309,72543814295617704243101838),(1310,3481969),(1311,1135030266030686301),(1312,1080987070167130256),(1313,8486295003659689410694),(1314,111225787599529900205940815),(1315,76171219020309195453202601),(1316,7084382987553988771984),(1318,1135037413930401964),(1325,75264192533107112520720444),(1328,8633913992245169733770),(1329,1026919682631098536),(1331,837705268711596057),(1336,14020088509751603503133),(1337,1058466322848465038),(1338,103915594293390),(1339,96218677321870),(1340,1085491220020134095),(1341,7637740263871517638790),(1342,11812552846),(1343,14020088508102268911676),(1347,1013428127551529110),(1348,13577366650333239574576),(1349,1040449725315760270),(1350,1026944424931451080),(1351,7084252354570109820987),(1354,936862535503962271),(1358,1026944424662982860),(1360,1121521666642092236),(1366,932356186829086879),(1367,119310837670039),(1369,1058466322915647686),(1373,3579078226246335963158),(1375,3394610777814538117142),(1378,127007620407462),(1379,1292566082363932698),(1380,1121520016703504534),(1382,9187573055923462799573),(1383,8265123242997524987979),(1385,13356005721448725102666),(1388,69823878608786598065922194),(1391,3579064711049407315990),(1392,3579064711049407315982),(1393,3579064710499651502097),(1394,1288061931101593622),(1395,1040449725517127830),(1396,12765709902292852490266),(1397,616566985867709923647262564412),(1400,4169450602750334599185),(1401,3579064711052628934726),(1402,103916332540050),(1403,13577312604388730871887),(1404,968382784086392978),(1405,4169450606599229603919),(1406,1085463728873414795),(1407,1585333595798102089),(1408,616566985867709923647262564411),(1409,37783101295536166142435376),(1412,95668787273871),(1414,4612122915974116999197),(1415,118761685926023),(1418,9298244509318174679241),(1419,119861331779735),(1421,1040445326933483655),(1422,8486475169637500305608),(1423,8486466158589753508040),(1424,616567892894588977933727752392),(1425,1121520017039089872),(1426,190771777732688),(1431,14020088512500852293692),(1433,1121530463808970968),(1437,12765561280205473407007),(1440,1040450275608510671),(1441,4612203982417885093917),(1442,1121528814205984976),(1443,1288072926217846801),(1446,175933739245628),(1447,238046347968526),(1448,2951834876848101343249),(1449,981886983818403975),(1450,4169319985712931749905),(1451,123616834470152191827386402),(1454,37783101309053012942479389),(1457,282280554205729115229634494482),(1458,4612208486017445355549),(1460,113808983597131),(1461,2398346976348290105366),(1462,9298140877039728304144),(1465,118211594018951),(1466,1878069771875745852),(1467,13577366650333239771216),(1468,75264524642109967228846280),(1471,136903694131257),(1472,4169432579004432842800),(1473,12765709898993713274909),(1474,72846340947976033335107729),(1475,12766097217358431739983),(1476,827042477460455760500823244872),(1478,972895731106177177),(1479,118761684885575),(1481,8929206035155875692742),(1483,1558361475721682970),(1484,911199133549191299056666550380),(1486,1121523315976626377),(1488,100953939941839588544659470),(1490,4612231007314788229180),(1491,127008761258150),(1492,1040450275608019079),(1493,3579082725447916797974),(1494,8966090515553747280019),(1495,1089990971021205705),(1496,8929264583050610270409),(1497,9298244509318174605513),(1499,116009685147786),(1500,16644694215),(1501,1085492868750647441),(1503,1040450275608092807),(1504,9187564043226314031272),(1505,1121523315238314134),(1507,716158662817660982),(1510,1121521666105204940),(1511,4612122915974116933661),(1512,8560329705974532849870),(1514,623997044361412295409798979800),(1515,9298280542513911234761),(1516,136349642924089),(1518,1441220604597854264),(1520,1441220604597854256),(1521,3579078226249758760989),(1525,579421832554398342737652990090),(1526,1121520016703463627),(1527,616559426170573551440616980560),(1528,616559426170573550890861166672),(1531,1441187618846277661),(1532,37782510941179012280967216),(1533,14020088505352482938909),(1535,8412683685340961161351),(1538,37783101309046965024546833),(1540,123615100291544634567647238),(1541,14020966716625669070901),(1543,122407096840658888262115334),(1544,8412728726288929980573),(1545,1441187618846318617),(1546,98967590600758),(1551,1085463728873414798),(1552,932325396812218422),(1554,1085463729074946190),(1555,15705333979),(1556,932356186829086859),(1557,1035924132972314758),(1558,896312544523829383),(1560,1085463728604979342),(1561,1044962122311000233),(1562,936862535235526815),(1564,842260551895662646),(1566,869298643206905910),(1567,128108541042822),(1568,932325396946477110),(1570,869298644482064438),(1572,134706416214162),(1573,972895730300936330),(1575,98416425255046),(1576,968388282986913931),(1577,8412683685342639022215),(1578,788210208669253766),(1580,1040455773166624934),(1581,8523413693780991524998),(1582,871585959134110393705593700449),(1583,125908511481958),(1584,936862535705018507),(1586,1121530462130905240),(1587,127008760782983),(1589,117657945956491),(1590,1121528813870399654),(1594,15436726350),(1595,13577312602188029632529),(1596,15772115115),(1598,39881383643386211227351677722457473051),(1599,1585335794821431325),(1600,67704015349025832409096246),(1602,14631485530),(1605,6936818043812565958802),(1607,8412526042313250930856),(1608,15637995687),(1610,9298244509318241452204),(1612,8523413693231168536710),(1613,1094503917571063974),(1615,127008760971335),(1617,1135026963334570077),(1620,12322906976431257542726),(1621,12322906976431257542670),(1622,968370137823658119),(1624,9187577554024525258919),(1625,6936818043812565958807),(1627,1135028616763613340),(1629,7969961829221736317074),(1631,96768768532615),(1632,1585329197751697487),(1633,1053944579802652841),(1635,1121528814205984944),(1636,8597223194671640666322),(1637,10604142622),(1639,8892357587952868196564),(1640,15436333086),(1642,9335174027362191507637),(1645,12765628834750780792858),(1646,8633913992795529773222),(1647,132506788806686),(1649,9298140884736309698590),(1650,65894353330339971014918343),(1652,1013423729169260689),(1654,1080981022584717456),(1655,8597218685024632193230),(1656,1139516820946280621),(1657,96768768655499),(1659,128104850071694),(1660,64986219880867479893917830),(1661,9298280541963685331113),(1662,1080977166776803382),(1663,869282146840879158),(1664,1121530463808970936),(1665,9298086833846011830353),(1666,8744810635517526139046),(1667,1585335794821455960),(1669,1058457524674879630),(1671,16175112368),(1672,106692315775975040330727453),(1673,37783101309056312685486140),(1680,16309338339),(1682,12765628834200420999194),(1683,13355924648408021327914),(1685,74961997935707891241967775),(1688,1026919682631073959),(1691,1116961434917298230),(1692,1121502422705234089),(1694,1012654900665982928595003260938),(1695,5050854819189338533401534304747599),(1696,136903225057464),(1697,1085495068646301872),(1699,86869069873182),(1700,9298280542513239957673),(1702,1139547609419391129),(1704,8486295003659353809030),(1708,1085495067438088337),(1709,15771984011),(1710,1441187618913443865),(1712,1121523315305357481),(1713,9187311814154826997899),(1714,16711983320),(1716,7651278902),(1718,122408351372412926619615298),(1719,222109000056931),(1720,13578388967448719925321),(1721,932341891634380939),(1724,134154915856568),(1725,9298212975316300472413),(1726,623997044324487282614945054891),(1728,7708172341677700124820318760296474),(1731,9298276025712023183453),(1732,12550774955),(1733,932341891634348167),(1734,11812520078),(1735,11409866894),(1736,1121528813870096557),(1737,15033172055),(1739,1121524407836917814),(1741,16107044951),(1745,4169450606599229636687),(1746,37782879876059934434238478),(1747,8043708243427744768027),(1748,16644276252),(1749,1121528813870317752),(1750,76167713706561583562072155),(1754,118477903405421912725274630),(1755,8855491110951476633678),(1757,63173938086708093874684044),(1760,9335174030110903369933),(1762,1026919682966642856),(1763,1089996466230231208),(1764,1884275),(1767,3579078221848289452046),(1768,16644784218),(1769,9298140900131283918875),(1770,16913465468),(1771,16644522042),(1772,16644964464),(1773,15436283928),(1774,981883686357368922),(1775,1040450275608486038),(1776,9150566947541339070491),(1780,940910601039015841510602686524),(1782,9150593986187239162008),(1783,69823878775441777262977166),(1786,8043618171438351753274),(1787,8486484144393913065499),(1788,76170370064718250629636177),(1789,130872714015405558066536474),(1790,584378731421040985658298343599),(1791,869295894897729693),(1793,118207567044691),(1794,869298094524981393),(1795,34156102444244244965580829),(1796,981871590654828571),(1798,12550758539),(1800,8892357580805170086086),(1801,75264044999738604926918859),(1802,136904567431383),(1803,7600761188634916790331),(1805,1049465170840576134),(1806,68917073739273562312286415),(1807,68917073739274662092333259),(1809,37783101309046415268732945),(1813,75264524642109967430238414),(1816,76171514199766513923932334),(1818,1094498969097773234),(1820,972895731106586825),(1821,6862837375893064073265),(1825,856730678146176996341057290266),(1826,80273879416966)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2457315 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x205407f85d905c9 0x5fc48685010546 0x193c4a382431bb6 0x18b434c8b23123a) (w 0x71c4ce86270006 0x18ac01981cd11ce 0x90e2328b1c838f 0xa8e267829b088a)) (q (w 0x90e1ba84c90485 0x13aa158ce391639 0x14dc39889cd05e2 0x251c28082b108ae) (w 0x247420c88e70c9e 0xc4ce81cd0546 0x71c31686990c4e 0xbc6019862b1256))) (q (q (w 0xfa184c3211ab9 0x273432b841f170e 0x251c29c85010e62 0x239c17884b50c9e) (w 0x71c151891d0832 0x26740e6862b1256 0x1a6431380030066 0xc01982f30c5a)) (q (w 0x14143be40338c4e 0xfe18387f10fbe 0x67445e889d1029 0x191c300803f036a) (w 0x26a41db82dd01f2 0x243401989411a82 0x115c327894711ce 0x2c8c223837b0562)))) (q (q (q (w 0x2674121817f000e 0x18b434c86270006 0x161a0e3c62b1256 0x22f440a8ddb0642) (w 0xfc0da819d035e 0x115c0e38b210c02 0x24ac0198b230562 0x1c3278947121a)) (q (w 0xc316869902fe 0xfe315899d0c4e 0x71e33588550f11 0x250431588bd0642) (w 0x5fc48685010066 0x205437f828c839b 0x732178c91d0a02 0x2504178819b0c02))) (q (q (w 0x251c473890d0066 0xfc48e817f0c9e 0x73631380030c56 0x1be4184819b1179) (w 0x2e346ed8cc10e76 0x140447380331282 0x251c486803f123a 0x115c315817f0c9e)) (q (w 0xc3168699039a 0xfa440a42f18c4e 0x115c25780f905e2 0x193c4a3890d039a) (w 0xc316869902fe 0xfc48e84210c4e 0x18ac47380331282 0x7343ef81c6839b))))) (q (q (q (q (w 0xcc4a083070c02 0xfc48e850111ce 0x5fc3278947121a 0x71e31586270006) (w 0x1f7c6fb852505c9 0xc1c31380030c56 0x243428080331282 0xb4c20e41cd82fe)) (q (w 0xd4c6058a7f04d2 0xcc4a0832117f2 0x2434280862b1252 0x66c40a42f182fe) (w 0x191c6778457051a 0x27343c182f1117a 0x1cc439986f90d26 0x71c0e68cc10e76))) (q (q (w 0xfc48e84210a02 0xcc4a0864f128e 0x5fc31588e7121a 0x1a643138003133a) (w 0x66c0e6403f8c5a 0xc2445e898d102a 0x1404299873b0df2 0x108425a817f121a)) (q (w 0x247447380331282 0xfc26b8ddb099e 0x18ac3168699133a 0xfc3278384807f) (w 0x25c201fc6270006 0x66c3ef41c781fe 0x71c53f88bd102a 0x1be44c587830612)))) (q (q (q (w 0x140429a873b0e66 0x133c26b891d1bb6 0xc1c3168699096a 0x107c0bf890d133a) (w 0x251c31380030cae 0xcc4a0862b055a 0xe241db884a839b 0x734288864706e6)) (q (w 0xc31686990cae 0x5fc4ce80330c4e 0x24463041cd807e 0x2fba178c0350e12) (w 0x10640b9891d0a02 0xbce315892b133a 0x14043ac87750f15 0x24340198941123a))) (q (q (w 0x1804156894702fe 0xc263158815039a 0x1fc43ac89c315c9 0xc2447a8c1109f6) (w 0xdfc17982f1102a 0x2c3c2d680f90712 0x17e420f84af095a 0x250431686990cae)) (q (w 0x5fc486892b0066 0x18ac1568947007e 0x26740e6860b0c02 0xb9201fc6270006) (w 0x14d439987830eb2 0x12d4267891d0a02 0x251c0e68601007e 0x26740bf890d055a)))))) (q (q (q (q (q (w 0x18b434c862b1282 0xfe01986270006 0x17f40ea811915cd 0x25c048809b10e6) (w 0x7361c88c5f1306 0x101c3f983c50fd5 0x1c943968757064a 0x1ccc3c18731140a)) (q (w 0x972172ca3f0a6a 0x1a942e38567086e 0xdc43ff89e503d6 0x46c25481d5179a) (w 0x196445381930232 0x114432b864f060e 0x13240e684cf0066 0xc01f818701a6))) (q (q (w 0x18ac31686990c4e 0xaa6154856c85e3 0x1fd2178c1a505e1 0x286c4aa89110ee6) (w 0x1cec39a8693147a 0x9ec0cd87f70a72 0x191414b82bf04be 0x1cdc15485750b02)) (q (w 0x193c32c82f10ada 0x133c25a80330c42 0x34c26481cd0cae 0x189c001803f030e) (w 0x46c25484a70c56 0xafe31686990232 0x15642af82a50bfd 0x129c08c82bf03de)))) (q (q (q (w 0x189c001862d0d32 0x66c39c42bf860e 0x24c432c8ddd1c0e 0x7a40f688e5125a) (w 0x385c6f442f183de 0x1c4179c7250812 0xe0415280dd032a 0x18b434c84b30bfe)) (q (w 0xcc18386270006 0x27dc0f040dd947e 0x6460c88c671612 0x2d4c0ba89e50e6d) (w 0x16046988191032a 0x11c4252856d0ae6 0x3720c8c6590336 0x1cc43998a050f06))) (q (q (w 0x66c32c84cf0a72 0x73417881910c9e 0x12d432b862b0992 0xc1c01f82bf0066) (w 0x61c069862d0d32 0x6943fb86270006 0x18ac26481cd099e 0xfc019818701a6)) (q (w 0x18b434c86270006 0x1fd42d687f281bb 0x390c333872d064a 0xb9403881950272) (w 0x1ccc3fb89cd0f06 0x28fc29a81a50e62 0x37430086090336 0x12d432b8659099e))))) (q (q (q (q (w 0x13240e682bf0066 0x18ac01f818701a6 0x189c001862d0d32 0xf8402483fe81bb) (w 0x5d402b83fe8093 0x12602481950096 0x1144024864f0b8d 0x18340cd82db034a)) (q (w 0x2f3400380dd03d6 0xcc18382f10cb2 0x13240e68657099e 0x18ac01f818701a6) (w 0x1a643138003057e 0x17f425940498c5a 0x28fc179404b8aca 0x69409a87f70a42))) (q (q (w 0x1cc43998a050f06 0x66c25a8a3f0a6a 0x12cc32483810ad6 0xcc32785fd0bee) (w 0x13240e68657099e 0x12402586590c56 0xfc0c380d3057e 0x18b434c86270006)) (q (w 0xc340a387b28093 0xd4c169824505c6 0x288439d86f90d26 0xcc51f86b30a6a) (w 0xa9457a82c08097 0x255413687b080af 0x1e3a06ecbdd06ae 0x1f4c3ec87d1180a)))) (q (q (q (w 0x4d601980dd05c6 0xf14574847d045d 0x22fc45a88b90b5a 0x1e3409a88c1118e) (w 0x1cec39886f9139a 0xfc01987f70a72 0x317c04d8dee826b 0x12c0cc813482eb)) (q (w 0x19640ba86570c9e 0xfc31380030c56 0x132426b84cf096a 0x18b434c818701a6) (w 0x317c43940498092 0x12602483708097 0x1e94602819b1175 0x28543f681990fee))) (q (q (w 0x2b3c3278927108a 0x1964483837102ea 0xfc31380030c56 0x247c01989210992) (w 0x1a640c380d3099e 0xc32b80490c5a 0x30143d240498c4e 0x1a5451f81990fee)) (q (w 0xc84483892111c2 0x4d41c886b0826b 0x2cc48f88bb06fe 0x317c0fc41359236) (w 0x6643d141918722 0x8bc60288c30fd6 0x736190803f0842 0x1c404583c5008d))))))) (q (q (q (q (q (q (w 0x11e0c38c551072 0x19f20fcc4211a7d 0x7340fc8ca30336 0xc024818701a6) (w 0x6420e6c5ad0c4e 0x25140498c511482 0x2efc65189cb0332 0x1a4c02f41f98a62)) (q (w 0xc945fd878b0d6e 0x67c3f38da70f86 0x238c46487f70332 0xcc316869918a2) (w 0x5462a405f8832 0x109c214842b00be 0x16b40e681f917de 0xd45df80330c56))) (q (q (w 0x61c0698b9d0092 0x189c001803f0cb2 0x56298862d0d32 0x17e5a084650321) (w 0x30410e856904b9 0x2e3430689e5078e 0x25dc25784ad0396 0x27920cfc08f1aca)) (q (w 0x2f7446081cb916e 0x192c39582dd0df2 0x67c22b85f909d6 0x23c02f88eb078a) (w 0x54488872f0a02 0xd45df80330c56 0xc1838659173a 0x18b434c89770c4e)))) (q (q (q (w 0x34c0248d65007e 0xb1c0c24015830e 0x66c63282ff039b 0x1fec0ad8065032e) (w 0x1c478864b1c0e 0x26e40cf805f0bf2 0x544aa891713aa 0xd45df80330c56)) (q (w 0x74c1bf89770cb2 0x34c5ce8d65060e 0x1a64024803f030e 0x5631380030c5a) (w 0x33cc12c828b117d 0x3dc37c825f17ba 0x330416e85750e76 0x17e4474864b0c8e))) (q (q (w 0x1cfc047819f00be 0x544a4894f1af6 0x2efc01a86570c56 0xc1c32c8b9d0066) (w 0x18b434c86270006 0x34c0248d65007e 0xd443c84015830e 0x1ec43cf815b8f46)) (q (w 0x1acc5c0826d02aa 0x2c8c0d38419033a 0x17c00381cb026a 0xcc32b862b011e) (w 0xc1c0e989770cb2 0x115c00a8b9d1aca 0x191c2ba864b05ba 0x1a6431380030bf2))))) (q (q (q (q (w 0x61c069803f0c5a 0x11c418405f8092 0x17c4a280478e7e 0x1245df80350cae) (w 0x189c001803f0cb2 0xe6a02fc62d0d32 0x1c6c06e81470a0a 0x69c4608a8b0fea)) (q (w 0x6a45f6808f033a 0x255449089110e5e 0x17e432582dd00be 0x2efc01a865708ae) (w 0x74c1bf86590066 0x34c5ce8d65060e 0x1a64024803f030e 0x5431380030c5a))) (q (q (w 0x67c023872e802b 0xd432b80151682 0x61c0698049177e 0xc1c01f86590066) (w 0x18b434c86270006 0x17dc2f084ac802b 0x34c32780150bfa 0xc024803f030e)) (q (w 0x5631686990c4e 0x11e2328cc903a5 0x17e19c833d0025 0x4d64498bd906b1) (w 0x15b40aacaaf0181 0x72e2678884833f 0x1a9a0e9c35f0661 0x2d4a0fcc071049e)))) (q (q (q (w 0x91608d81950336 0x93e11d8d9111e5 0x151c2b6840f12b5 0x309435680b70cb6) (w 0x32541fb81e50436 0x2802145c5e30bce 0x9440ff42a58a02 0x19e215fcc590722)) (q (w 0x86c17c42c18cb6 0x15e40e986ad1406 0xa2c68782c119f6 0x82c67941d38cca) (w 0x23cc11d822b1462 0x11240ab89de8417 0x50c3f28a2913e6 0x12ca0a1c4e51ae6))) (q (q (w 0x209c66f84710326 0x36a46eb80331b9e 0x1c44cc86791402 0x10640138c910286) (w 0x28fc03885e504aa 0x37fc53a82470476 0x74c5018a3309ca 0x360422440278cca)) (q (w 0x1a4c4e68783061e 0x14dc39d87310e66 0x28fc18c8a291402 0x50e6eb84e50cca) (w 0x1efc25a80f90075 0x20142f48d07135a 0xee43c88a10fc6 0x13b422b85ff0cf1)))))) (q (q (q (q (q (w 0x27344de803b1452 0x1e2c3c087891316 0x1e142b385ab0cda 0x50c20c83470bca) (w 0xb2c37e857b0632 0x323c19c8a3f059a 0x82c1438d0f004e 0x199450181d31466)) (q (w 0x1064695403b89ca 0x252a0a1c53718ba 0x115c2f985b70bfe 0xc3c27682131b02) (w 0x16ac2f28301061a 0x27343c1866b0cda 0x1cec39887330d26 0x13943328a3f0286))) (q (q (w 0x6940d08a011bae 0x1bf419c82cd0076 0x82c1438027191e 0x28cc18c81d31a1e) (w 0x3542013c6651406 0x93c356822b0012 0x28cc0138cfb0af2 0x9e0e986651406)) (q (w 0xee272824513d1 0x2eec1a182430d1d 0x13941fe8501126a 0x2ffc4f441438af2) (w 0x94465f803b0286 0x17940e98cc303f6 0xbe42bc88f3047e 0x61201dc0271a1e)))) (q (q (q (w 0x114c22680f505de 0x2546c581770382 0x221207ac0b70016 0x1234316887907d2) (w 0x11ac34c81010932 0x290c4c981f301e2 0x27c0e0842f0cc6 0xbec0e984e50cca)) (q (w 0x10640138d0f05f2 0x12c44f440b7816e 0x2dc04d81931c36 0x179401d8a6101ea) (w 0x93c10e823f047a 0x191432182f511e6 0x15e42c182fb05f2 0x9c0e98d0f09ca))) (q (q (w 0x62403b8148804f 0x9f40e9403b831a 0x28644e980e480ef 0x4ac2bc8598816f) (w 0x105c02c81fe81cb 0x3b607683f881e3 0x105207ac5791af9 0x50e2f3825b1922)) (q (w 0xecc2bc840f0ad9 0x74e03d801682ef 0x320f9c42d12fd 0x133c20a80290bba) (w 0xe443cb897d0062 0x18743e7400d8a8e 0x133c09b40298fae 0x179437c8b4c8417))))) (q (q (q (q (w 0x51c27785ab0e56 0x8ee1908505142a 0x9f451983031929 0x333c23282b0847b) (w 0x1ee2121ca790a86 0x10d2122cbad086a 0x90c26e424786ea 0x93e3e7820b0f9a)) (q (w 0x93c43783b117ad 0x93e014820b0f9a 0x1f341ba824517ad 0x95604987ba848b) (w 0xd40df827d0139 0x104c05a82550f72 0x14741bf89c717da 0x213c122810314f2))) (q (q (w 0x1f3412784390416 0x348471a409d8052 0x2d432d8a1e816b 0x12242498ac90c96) (w 0x82c1278a79013a 0x2a540df40298052 0xa426e409d84fa 0xe441cc40298f9e)) (q (w 0x5a2081c439016b 0x143c5c9416992ba 0x150c256848902d2 0x91630d87d682d3) (w 0x2a34056800317aa 0x1f342a18169071a 0x1ef20b4c20b0052 0x4da127c0030c4e)))) (q (q (q (w 0x5a414d824f159a 0xa610587cd0052 0x13743e741698c9e 0x194c014425582d2) (w 0x333c09482448517 0xa43e68bb113b2 0xa2c00182550416 0x189c001402982d2)) (q (w 0x91628d87bc82d3 0x9143df80150f75 0xfd405642458f7a 0x11c2bf837f151a) (w 0x2b619084fb14b6 0x1e3c0e986590f8d 0xb7447a84470f86 0x1f34323864d0c16))) (q (q (w 0x1efc12782450f6a 0x74e10585430f82 0x2c0c223826d0f1d 0x10640e98575008e) (w 0x193c3ec80ad0a86 0x93c3df87c10f9a 0x4dc10580290fa6 0xc8414c8bdc8053)) (q (w 0x196c0148dda808f 0x2b600087bc8053 0x1f1a014c2450052 0x6a4056413793d6) (w 0x2742056c65b0052 0x4da0e9c07b0262 0xe0450584ad12ba 0x4fc5a38a170d76)))))))) (q (q (q (q (q (q (q (w 0x1ecc3ec878f0f6a 0x6d432781bd0352 0x2b43df80290416 0x1ef40b484190f86) (w 0x6a41d88000815b 0x1ef410580ad0a86 0x2d46ed40018052 0x5a2014c0010416)) (q (w 0x5cc6ed8b4108ca 0x82c3e680010052 0x9fc6ac40018f7a 0x2b664d80028053) (w 0x4de27e84ff13e1 0x21fa0b4c8230a65 0x23ba105c79900f6 0x2122c7af00f6))) (q (q (w 0x10e4209424f81fe 0x93e127835c84ab 0x133c145c6250d31 0x4ac06580828533) (w 0x7de0fb83708563 0xc32165c20b1741 0x2742166c1510642 0xa169c423138a)) (q (w 0x183400142db88da 0xbbe2ff800285cb 0x151a178c5490005 0x17f400142f38bd6) (w 0xc062fb800285ff 0xa181c5eb08e9 0x11a4001430988ca 0xcee2f584768673)))) (q (q (q (w 0xa19ec4710005 0x17ac33143418bf2 0xd6630580028687 0x2e4a1aec5eb0cf5) (w 0x10fc001435f8bd6 0xdbe2f58bb086db 0x2eba1c7c5eb0769 0x17ac2d1439b8bd6)) (q (w 0xeae2f58d48874b 0x218a1d6c6cf0005 0x17ac6e343af8bd6 0xed62f589428763) (w 0xa1dcc5eb12f9 0x17ac33c437d86fa 0x1e003800287c3 0xa065c0cb0005))) (q (q (w 0x17ac09e4035806a 0xfbe45b8002827b 0x185a205c5eb1891 0x1a94001440f8bd6) (w 0xa161428002886b 0x217a21bc4a30005 0x17ac3d6443f8bd6 0x3662f580d88887)) (q (w 0xa154c2a90005 0xa8c00140b38166 0x3862f580e08547 0x3203cc0790005) (w 0x17ac124400d8bd6 0x90e12180028493 0x2282001c2b10005 0x18ac48e80a10a26))))) (q (q (q (q (w 0xadc0178af88563 0xbe04a811b0016 0x343c198828705d5 0x291a04ac65f04fa) (w 0x26c22642b783ca 0x8f41fb85a9071e 0x6a468785e70bc6 0x280c15b81a1034a)) (q (w 0x8f632f827d012a 0x15e417c821b11e5 0x8f41f0827d1a1e 0x195404a8a030a26) (w 0x27ec47d8cf8812b 0x1c2211ec02f0136 0xe8465442eb8c56 0x1cc46d18a050036))) (q (q (w 0x223444a85370b5a 0x221443f8883111e 0x188c313887d104a 0x66c32f8661147e) (w 0x19540d481a50fee 0x1c7200dc513012a 0x315462f81911476 0x15845ce83ab0722)) (q (w 0x6a408c82f3034a 0x26c4fd8513047a 0x25432a82c10036 0x30e200dc65f005e) (w 0x6c04ac02f0c4e 0x254289401b8a26 0x1e5415781ca812b 0x22140ce87e08397)))) (q (q (q (w 0xf140e585010a0a 0x198444a888d1106 0x1c41f086550cbe 0x6540458799136e) (w 0x209c08c8513012a 0x223a045c02f0a36 0x4d43c18aeb14fe 0x22141aa85010de2)) (q (w 0x21ec4468883112a 0x144c4fc81150a36 0x8840478c2b0cbe 0x198400d8655005e) (w 0x4d60458a2b04be 0x133c53f8d970181 0x141437888930f06 0x22543f083551392))) (q (q (w 0x189c43d888d1106 0x27e408a8135033a 0x1954289865f14ee 0x28ac12f86610036) (w 0x8840178c2b0ac2 0xf8209ac08b011e 0x30ac0d381e71a02 0x23c515801b005e)) (q (w 0x322c15e85130816 0x4d418c8317001e 0x72e04a808b0442 0x1e641c5868510fd) (w 0x14043f0819903ce 0x220c44a88850656 0x21f4412887b111a 0x1954330801b060e)))))) (q (q (q (q (q (w 0xbc0478c2b1456 0x322c289865f05e6 0x3c04a81350632 0x189c0e5808b0442) (w 0xc94481401b8a26 0x1dca017c1470a0a 0x37ec39d408b932a 0x2564fa853504be)) (q (w 0x2a2c53d805913dd 0x3422a41358136 0xf641eb839b0172 0x30d435881350716) (w 0x3c00483911516 0x1084387400d811e 0x6640d387e1110a 0x21e42d6826d0f32))) (q (q (w 0x964112888d0036 0x349a0e5c08f04be 0xc3c4418153090a 0x1b8c3c6810f0616) (w 0x2f645ee86ef07c2 0xaac0e5888f01ea 0x84c1128ad9111a 0x96c09a825910fe)) (q (w 0x23c007800904be 0x225419088890ac2 0x22120a9c01b10f2 0x6640ce8799130a) (w 0x6c43c802f0fc2 0x25dc6cb819e8397 0x4542b0810f07c2 0x16340e58883184e)))) (q (q (q (w 0x1bbc4e686e313ee 0xc841aa86f10f06 0x72e43f801b10f2 0x221462e850115d5) (w 0x220c2b187e1033a 0x89432e821515fa 0x273437181cb111a 0x26f437887830dde)) (q (w 0x4540a983550dee 0x21e444a832113ee 0x22120e5c5cf0036 0x106421c888317f2) (w 0xe445458c3507ae 0x21e444a808f0396 0x6c4fb811502a6 0xd343328c05111e))) (q (q (w 0x223420c801b10f2 0x1e640478a8b07b2 0x4d41c88c350172 0x320a9c009001e) (w 0x54c44a829f05e6 0x23e0478a8b07b2 0xc7c0a9c1990fc1 0x1bbc3ae83550e02)) (q (w 0x72e00d8879069a 0x175c0d384211109 0x79e447887f0e02 0x32a45c4839f0a71) (w 0x6640ce87f7110a 0xc7c34387e10dba 0x304c1aa82ed063a 0x1d9c37c89bd06ae))))) (q (q (q (q (w 0x72c50281e70ed2 0x67c4418575078a 0xbcc446865312ee 0x23c3de887f0ca2) (w 0xf84412888710f2 0xd342b0849b0c4e 0x23e4fb81150036 0x32520cfc05512f1)) (q (w 0x2413e8cf3187e 0x3be07781848397 0x79e636824b01e9 0xbcc2e3822187c2) (w 0x167411f82271b92 0x34142ed856e844b 0x2ccc5e68598847b 0x92c1f085790766))) (q (q (w 0xbcc2ae85bf047a 0x167411f82271b92 0x82a11ec2250ce2 0xaae4768ae10c4e) (w 0x27dc3fb85c318fa 0xf4254819f0176 0x191c1f282c7096a 0x16ac2ae856d0c92)) (q (w 0x14402680550012 0x208433886770ca6 0x92c6e482f312ee 0x19d4591823f044e) (w 0x8f42e483f7044a 0x32046cb403d8b3a 0x12d405dc62710fe 0xf4648835f0583)))) (q (q (q (w 0x19d42b085ab1646 0x8f42e4837907ee 0x16746e482250ca6 0xb043e2403d8482) (w 0x2c8c2b785610b56 0x8f42e483f70cea 0x2084004803d1932 0x8946e482f312ee)) (q (w 0xb062ce823f044e 0x2ec25a8d4d1975 0x189c047887a8177 0x97c59182c10176) (w 0xf4682856f1932 0xbcc2d589771042 0x1540048dc90ac2 0xfdc33a823f044e))) (q (q (w 0x8f42e483790606 0x3c11286530b3a 0xbe41f0403d87c2 0x92c33b855d06c6) (w 0x89c6e482f30ade 0xaaa047c59d047e 0x18c2e187f700d2 0x2f344fb85bf07ee)) (q (w 0x2f442678aaf0046 0xf8432383e5096a 0x194c02882c7033e 0x30cc2b686710cea) (w 0x23c007855d15b2 0xbcc6e4856f0496 0x167411f82270cee 0x89401e857500aa))))))) (q (q (q (q (q (q (w 0x8c32483e08047 0x894338803d0aea 0x88411440239c1a 0x19542e38dc905e6) (w 0x8fc2ce80230456 0x8c0878dd08047 0x18e22b8932807b 0x23e4fb84b31006)) (q (w 0x2c5c27585430549 0x12d431f40bb88ae 0x2ec17784ad0c02 0x15c3a98729011e) (w 0x10cc1e287e10b2a 0x11244ef8dd51332 0x43c28986211bae 0x32442b3800f053e))) (q (q (w 0x16ac2ba85db19e6 0x171c2e582270426 0x144c115804d00aa 0x8fc14f8a4d07ee) (w 0x1de401e80230b3a 0x37544d189fe80af 0x325412f827d1bae 0x144c11386ef00ae)) (q (w 0x8fc2ce829f0b8e 0x255c4ef40578046 0x15c3c6808f8892 0xf42ce82130b56) (w 0xc84386403d933a 0x1e343c086690632 0x375c6ea8637011e 0x89c10985ab0c42)))) (q (q (q (w 0x167414f85c70a26 0x8c01e82dd047e 0xf6011810f1ba2 0xf445780331125) (w 0xa7c11f859d0b8e 0x73201ec0230a26 0x15e2bc8d010ba2 0x221412f89850f31)) (q (w 0x1a8443d8d051862 0x15c0e581fb13d2 0x223443f84330fc2 0x84c2ae8033112a) (w 0x13402a80090b96 0xb941b9822b00a2 0x144c113876b1042 0x171c01e8a4d07ee))) (q (q (w 0x1674011823f053e 0x9d459188a0809b 0x18b425a827f00ea 0x21e406580f5078a) (w 0x1254454889b1162 0x1dac41085cb009a 0x29341fb8513044e 0x8fc14f85c7007a)) (q (w 0x220a01ec59d0046 0x171c01e889f0066 0x8c289810f053e 0x144a011c23f0b3a) (w 0x10bc0b6822b1b92 0x8fc2ce8023149a 0xafc0f383ae807b 0x198428982f3007a))))) (q (q (q (q (w 0x10bc0b6822b0452 0x8c11f859d149a 0xa7c5458240807b 0x8ac011859f00a2) (w 0x167411f803d0caa 0x1a0440d83b4809b 0x167c0048051009a 0x195414f85bf0456)) (q (w 0x8fc2ce855d007a 0x5b4115403d8046 0x17242e383f70caa 0x167411f8023007a) (w 0xf60dd824e8047 0x136328865519b9 0xe0425084b304e9 0x220a028c0f908ae))) (q (q (w 0x2bca02ac653055a 0x189c43c40578842 0x23e313888480eb 0x21fa05dc627111d) (w 0x32e446888f0386 0x372207ac3e1053d 0x19a20cfc4b3072e 0x198444141c38b56)) (q (w 0x17bc4e68b830397 0x142c63f872d0e62 0x12d432a88950656 0x221400d88030fc2) (w 0x37220e6c3e1099e 0x886195850b15d6 0x70617a8e050381 0x96433080710521)))) (q (q (q (w 0x70460a821b04de 0x1cec1d5898b188a 0x195444a8c7f1b92 0x1f8425a81cd10f6) (w 0x221400d880309ae 0x7061b883e1099e 0x1f8428186531105 0x4fc0758ae4839b)) (q (w 0x21fc703805481d7 0x223c075880302ea 0x262c35b851f06a6 0x3724311825f0df2) (w 0x73429a89f50e76 0x12d41f084d70f7a 0x70443c87e1063e 0x3ae328888d06f2))) (q (q (w 0x22140e6c4cf07c1 0x22541b880eb0437 0x22245e683e081d7 0x29fc0a281c8844b) (w 0x1e0c185830d04c6 0x18142f8888f0d26 0x804110873b0e66 0x2f3c1f08c7f0e5a)) (q (w 0x12d4443850b161a 0x70443c87e1063e 0x3ae10d822501d6 0x31fa0a2c3731bd9) (w 0x194c44a83251a22 0x22140e08879096a 0x72644687e1039a 0xcfc28f827d1c61)))))) (q (q (q (q (q (w 0x3cc6788c8e8437 0x36410885810062 0xe443cb8def0096 0x2d0c43f8ae7112a) (w 0x220c5f18e0708ae 0xbcc10d888f0392 0x70443c84b5111a 0x1f840e688850246)) (q (w 0xf842648889179a 0x188c6e480eb10f6 0x220a025c6510063 0x1e0c2b180d98cba) (w 0x1cc43998693139a 0x12c44a8c7f0e76 0x21e43f084b50062 0xc60e688850382))) (q (q (w 0x1ef4025c4d707c1 0x10c2018c28b0062 0xf82075c1a90346 0x12c14540f38532) (w 0xe6418481728097 0xcf461041c1895a 0x9b41f8888e8393 0x12cc07c8a2704be)) (q (w 0x200c70f83d10392 0x25fc038819d13ae 0x2a742638def085a 0x6d443d84310382) (w 0x26644ce83e11772 0x7060d987991112 0x720e4c10f1105 0x223c325864704da)))) (q (q (q (w 0x2d0408188f50916 0x7659184191112 0x40e4b38a0503a5 0x7362ba85790e01) (w 0x22541118bdd10f1 0x9b442c888f08f2 0x794106820906ae 0x73432680c105ba)) (q (w 0x21fc08186ef0eba 0x106443d81af003a 0x9245918799036a 0xf8431286990366) (w 0x3cc0ce88031112 0x2dd4378401d9b92 0x8260a881c883a7 0x2a410dc29f1129))) (q (q (w 0x200c0da887b0412 0x6cc3cc801d033a 0x7443c8215111a 0x7060d781c08413) (w 0x82600e85130411 0x8864ce84cf13d1 0x1a62111c0331bad 0x8746b942258c5a)) (q (w 0x8a608b883c844f 0x18941f08bcd0d31 0x15d45bb423d9112 0x28f43cb842b047f) (w 0x372439a887f111e 0x220c683880b00ee 0x197c44682f30cc2 0x1e6432a8895110a))))) (q (q (q (q (w 0x9fc28f40778362 0xe0406581ca8493 0x16b457d85750ada 0x1cc4502888d05e6) (w 0x197c43f888f054e 0x195444a8dc90492 0x2346f78dc88397 0x138403b81c50396)) (q (w 0xc444484b5028a 0xde41b980f3110a 0x12c4018859047a 0x223c12487988097) (w 0x1de43f84210846 0x5960b08165104d 0x2734279805100ad 0x2232028c2a70e62))) (q (q (w 0x1440e5c3c50ca2 0x862028c501112a 0x1441468cdb0bea 0x1a4c4e686890da6) (w 0x2b7c39d873101f6 0x9244478421054e 0x21fc105807f00fa 0x21f441280711bde)) (q (w 0x37240a883791112 0x21e414584d70f7a 0x221411e88030096 0x14642c84b501e6) (w 0x21fc3cc808d1bdd 0x370444784210856 0x10643988d07112a 0x1444c88ae112ce)))) (q (q (q (w 0x222425a81511b92 0x8f41bc80f3110a 0x12c43c880310b2 0x219c03b40518516) (w 0x2f8443d40778832 0x147c44a825f04fa 0x86642c823d0ca6 0x2a24124c65d1119)) (q (w 0x15b41c084da84df 0xbcc3cc820b0422 0x30f432e81b106c6 0x223c43f80310756) (w 0x29142d687208523 0x1ccc3c18735147a 0x17c40e183fe8533 0x221c446841d07a6))) (q (q (w 0xb743cc80670532 0xc845ee826904da 0x97c148887b1826 0x1ef4401889504de) (w 0x1a4c018851909ae 0x1cd451e8731140a 0x219c43f87330f06 0x1cec37c8219111e)) (q (w 0x216414580770a72 0x3cc44284b5047a 0x21e402888831b92 0x14444186530096) (w 0x15b411f888e8097 0x59427c84a510da 0x197444682f31076 0x1cd451e80310a32))))))))) (q (q (q (q (q (q (q (q (w 0x8f442c80770a72 0x22540798885096a 0x372402583ed0ca6 0xa2c0288883047a) (w 0x65c0a2404b87c2 0x57421f819e80a3 0x12c005811b195a 0x16a005c03110b2)) (q (w 0x19417983a50b42 0x46425488270ada 0x8dc09d405b832a 0xd141d08357015e) (w 0x147c447870104da 0x16c03881f90812 0x281451e8c13039a 0x1cec39887350df2))) (q (q (w 0x5d443f84230a72 0x209425a86231b92 0x21e43188379110a 0x14426b87bd0036) (w 0x2f1c079823d10b2 0x21ec0cc87990016 0xa2c02580310336 0x14613f83b28017)) (q (w 0x255202dccf7078d 0x10646818a0d0da2 0x2ccc164808280cb 0x1de13c82731b56) (w 0x231a057cd871249 0x283a08cca07151e 0x1e04023415d8a0a 0x273469b81758df2)))) (q (q (q (w 0x14140ae8b650e56 0x65600d837082bb 0x67e4e68783005d 0x5a20e1c2ad1111) (w 0x24c425a83810842 0x15b44728501078a 0x242c49680a11aca 0x24e44958c5f114a)) (q (w 0x144c087821511f2 0x189c31686210c56 0x215c444855b0ab2 0x7bc0f681e90386) (w 0x23e470a89388143 0x246c444862d0c42 0x262470840a18142 0xe0a0b4c0a1048e))) (q (q (w 0xdfa0e1c97102a2 0x1ac41798ac50672 0x942b98a730ee2 0x281c44b41e98142) (w 0x7a44f441198232 0x36c090802d0056 0x2b605689e883db 0xac004841707be)) (q (w 0xcec0908025005a 0x36c0f6847306f2 0x1e945b685368243 0x71413e8d0a83db) (w 0xdc406d811d004a 0x9442784171482 0x8541af80db023a 0x7be09084a70956))))) (q (q (q (q (w 0x7e629b806f1141 0x275441585010ae1 0x197c1b88043107a 0x8de02183708433) (w 0x1bb210cc2191072 0x45c3288219046e 0x12ac06d80f903de 0x78c1d841ef8242)) (q (w 0x36c08b81df03c2 0x77e0508121042a 0x363a10ccdc90429 0x2edc10c8c590b4a) (w 0x77c08e8025082e 0x257c09084ab01b6 0x197409084ab03de 0x7be62c8dc883bf))) (q (q (w 0xb6c1798237976e 0x12ac3d5812103be 0xf5c11b423d8242 0x48416d82f3047a) (w 0x940ff423783be 0xf345628190847b 0x129c1cc8561176e 0xbfc3cb423f8956)) (q (w 0xc242b08191076e 0x129c1cc80db1026 0x332c0908cd10956 0x245c0e188b08323) (w 0x220c0e18878848f 0x24c0788d7284df 0x4b61798c5b025a 0x7f404980f11855)))) (q (q (q (w 0x9ba096cc4b025a 0x316c0fe426f8c4e 0x446b186c083fb 0x23ec0fa817d0772) (w 0x9bc050802b03fa 0x29040438417077e 0xac08e884b025a 0x64422b80f91896)) (q (w 0x77c17980db0886 0x129c255835f06f2 0x4840f782370242 0x144c008c1df05e6) (w 0x1254037890c810f 0xdc41df8c28825b 0x1cc44e684eb02fb 0xc8c34341ef83f2))) (q (q (w 0x29fc01d820304ca 0x28f43c18b771512 0x1cd43998dd31316 0x14dc5d5829f0e76) (w 0x241c3d1889f1222 0x233441b8909121e 0xe6420c898703de 0xc240b48457025a)) (q (w 0xd04325403b8142 0x2db460288b905f6 0xe6414f8987122e 0x227c48689111ba2) (w 0xc240b4890f120e 0x36c004811d0076 0x8dc0c88011010e 0x48425384ab03be)))))) (q (q (q (q (q (w 0x70a096c0a101f2 0xa7c458416982fa 0x5a4450850102fb 0x21c01d8457025a) (w 0x77c11b81910022 0x3e409084a70956 0x22142808384825b 0x1254486803f053e)) (q (w 0xec0968419016a 0x8dc0c88011010e 0x48425384ab03be 0xfc24a403b81f2) (w 0x36c11e8950810f 0x8fc0ef82370956 0x48400883090076 0xf3417586288023))) (q (q (w 0x48425380db004a 0x7fc70e84148077 0x4409084ab0076 0x20aa01dc3710142) (w 0x20e41df847b0cbe 0x12ac22b8ab30822 0x9437680710242 0x1532096c0db0076)) (q (w 0x10e4216840d0ca2 0xf340e881e1025a 0x48425380db004a 0x972012c03b0022) (w 0x941b884170b4e 0x4842558bb70076 0x4bc36083e0804b 0x10540b983090916)))) (q (q (q (w 0x2408e83710126 0x4842558011004a 0xd0a008c0a101b6 0x1641798c2b001a) (w 0x118c62a8aad0086 0x36c08d801b0956 0x284008809b02e6 0xac3308a60801b)) (q (w 0x68c08f8c6b0cba 0x3419d80110136 0x169c0ff400d81b6 0xac016825d155a) (w 0xce40d1811f18d6 0x36c04d800d0612 0xdc405081730022 0x9653d8370801b))) (q (q (w 0xee06d81a3023d 0x442558c3506e1 0x1dc401d4043801a 0x3600680110086) (w 0x2b201dc3bd06e1 0x36c08f833b005a 0x10e1ec8bb707aa 0x316c1db83270269)) (q (w 0x14b441a409b8f2e 0x7a418240ad9512 0x4404b802b13d2 0x47c6358043005a) (w 0x8fc6e4402b81b6 0x10e16d846307ae 0x26c1db86471339 0x1ac420a837f1326))))) (q (q (q (q (w 0x46c00680db0326 0x12ac1af82ff0682 0x10c0508011094e 0x15e404d40978056) (w 0x36c05a879702f2 0x244253811b001a 0x24402c850d0022 0xde418483df05e6)) (q (w 0x4408d8043012e 0xf6401240438056 0x36c015811b0086 0x4bc6bc402b8022) (w 0x454239848b162e 0x10e06d80110056 0x44c02183d70049 0x9600880db0056))) (q (q (w 0x46c2558aad18b5 0xbcc3128dc90d32 0x94008810f0cba 0x10e55683708057) (w 0x244209841917dd 0x225441385010b5a 0x2ccc14f8885111e 0x265c642862d0b8a)) (q (w 0xdd4245839d042a 0xb434c833b08e6 0x3400880db0956 0x10c0158b17004a) (w 0x2b2006c011004a 0x24341bd83850856 0x461fe8941083e 0x28425484cb1305)))) (q (q (q (w 0x21e41f48894804b 0xae40188851106 0xb610a854b05dd 0x10e00481ad0239) (w 0x276202cc0a106fd 0x28426a40918142 0x26e050898e812f 0xa6a056c0a11539)) (q (w 0x2844c140db8142 0x4560508b208227 0x4a08dc0a11541 0x2845e640138142) (w 0x4860508516823f 0x2ffa096c0a118a5 0x2844d9412f8142 0x5a60508446826b))) (q (q (w 0x298a0b9c0a11325 0x2841d841798142 0x64e0508e128323 0x2a320e8c0a11709) (w 0x2841f241df8142 0x7a60508bba83c3 0x37120f7c0a105f1 0x28469841f98142)) (q (w 0x20e050808283fb 0xa8a02fc0a100bd 0x28412141ff8142 0xe05080028407) (w 0x1da02dc0a100b5 0x66c3f640778142 0x43c48380b3142a 0x1a6400d88a10c4e))))))) (q (q (q (q (q (q (w 0x2a2a00dc8850c5a 0xefc1e28acf13b6 0x241c15888450036 0x18b434c810f053e) (w 0x247c500862707fa 0x1e434c401b910a 0x22141fe862d0c4e 0x2212050ca0104fa)) (q (w 0x89444242378a36 0x1e2c4ac8a8a847b 0x28fc50a8bfb077e 0x36ea11fc9070fda) (w 0xd840f789d700d6 0x2b4c5cc8213077e 0xaa42a283010b26 0x17c19e84b3189e))) (q (q (w 0x2641e6883d023e 0x17e1c887ff0126 0x4d43bb800d1681 0x1afc3a78a3d00be) (w 0x6c43e481c70d76 0x14ac483823f035a 0x2cc1c8829f021e 0x247c500862707fa)) (q (w 0x2284490880f110a 0x8f400d80a1046e 0x25940d887ec80bf 0x241c5678151142a) (w 0x203c059810f0a56 0x228402f8627123e 0x28400d8885046e 0x2d040068dde8037)))) (q (q (q (w 0x146c019889880bf 0x24e08f805e80d7 0x2861b4836702f5 0x2b2059c4cf00bd) (w 0x1d4405040ad83e6 0x234c46d88cd15a6 0xd9c10a829f021e 0x189c03588d506d6)) (q (w 0x2b4c10a88d28143 0x106420287130e9e 0xd9c1b280071646 0x232403588d506d6) (w 0x133c14f88db00be 0x2364313862d1196 0x233c31588d10c42 0x1ae313810f0142))) (q (q (w 0x11a050c5011749 0x1ac43e404786b6 0x17c263811280d7 0x1294672417b8722) (w 0x1f40a7818a83df 0x1ac07d8d3c829f 0x144c32f82f281f7 0x8de0b48b2283e7)) (q (w 0x391211ec9730315 0x79410f423f80e2 0x90e5638188843f 0x1efa137c97b1245) (w 0x1be422e835714ce 0x199a139cd070e76 0x9e62808d07136a 0xa461d9845306b9))))) (q (q (q (q (w 0x2a2a028c05106e1 0xe4443b4299860a 0x17c26b83b88537 0xa9605d810e8547) (w 0x322154cd9b11fd 0x1a4c1aa83530402 0xd447f42ab8df2 0xd6313862d0092)) (q (w 0x12628089c117b9 0x22aa01ac035111d 0xd61548035032a 0x44419e84d1095d) (w 0x4cc4c042a991fe 0x255428982b19156 0x2064152888f053e 0x23040d787d3006a))) (q (q (w 0xaa215fc0bb036a 0x2552154c0bb1b36 0xa7c4a488eb1342 0x23fc267821500be) (w 0x282c3168dd91282 0x244444785e90d76 0x53c07d42c18fa6 0xaa416042db8312)) (q (w 0xd440c82bf0fea 0x1a2a01ac0bb054a 0x1ac4f842a580d6 0xafe03587068553) (w 0x19fa160c06b0d8d 0x1ac34142eb80d6 0xae603582b885db 0x3022177c06b181d)))) (q (q (q (w 0x1ac6b642f980d6 0x10603580408607 0x5220a6c06b0299 0x1ac2a9414980d6) (w 0xc9e03583f8860b 0x202195c06b0989 0x1ac194408180d6 0x4de03581368653)) (q (w 0x1a2035c06b01d9 0x3c0214069830e 0x3b621c81fe8087 0x7fe02f843f15cd) (w 0x43a0fdc1e503f5 0x30143cc43319b92 0x223443d8879112a 0x230c4424339911e))) (q (q (w 0x223443c87e1112a 0xade15b834a8677 0x2252097c099025d 0x1dc148434b8c4e) (w 0x8b45b142918af2 0x16b46d1422d8402 0x14044e28990869b 0x8ac0fd8a6086b7)) (q (w 0x162c26b8ba883f7 0x4ea08bc377022e 0xd5c15382b3074e 0x8ae377873106aa) (w 0xace28f811f1665 0x21fa1b0c14d026d 0xa242de43658c4e 0x1bac0ec832e8513)))))) (q (q (q (q (q (w 0x140427f832700d6 0x1b7415441d981fa 0x102420383870782 0x76429b8731140a) (w 0x49c1ab835304c6 0x53c4c8818d01fa 0x130425e86f91316 0x2bda07ec4211b9e)) (q (w 0x9a41318577060a 0x175411a822a83b3 0x1bbc0ec83550bae 0x62c1c38967000a) (w 0x140427386dd0e8e 0x29429b82a90582 0x1da420484071956 0x12f407e87170e76))) (q (q (w 0x1752002c4210982 0x1c5c3b48ca9060a 0x49c4b8832e814b 0x262c1aa835705d2) (w 0x622052c0a50df2 0x15dc0a585d70d72 0x75c0ed80fb054a 0x1bac3a38387014a)) (q (w 0x4dc19382c10dba 0x12f4280850309fe 0x1fc03e84210982 0x273c22c40a5800a) (w 0x33c35e40fb8a6e 0x1dc1b840cf81d2 0x22e40a8889681d3 0x62e1768db481fb)))) (q (q (q (w 0x53c4c8897100fe 0x766088822883af 0x35320edc01b06e1 0x9402f422989ae) (w 0xe3402c4025826a 0x97410681f8846b 0x58427c41f984b6 0x1fa4275416188de)) (q (w 0xf143898a0b1266 0xd64016420d9952 0x34256402d8612 0xdc2006ca870712) (w 0xe545f5425b802a 0x279a044c0090112 0x1ea43f981030a16 0x252421081b7035a))) (q (q (w 0x17c6d5894f11d2 0x112426b82fb075a 0x2234313841f0b8a 0x298212ec1a1102e) (w 0x26004834907b6 0x23a20bfc17f1119 0x106421083bf13ae 0x252407f83e9157e)) (q (w 0x35ec00a8033102e 0x144c14f88a9129e 0x243c313841f0b8a 0x9743e8888d02fe) (w 0x2cca0bfc371002b 0xd5212ecdab0592 0x127c2ab42a9863a 0x116c280806e8583))))) (q (q (q (q (w 0xb260bf891e80df 0xa2174c975120d 0x235c44740298af2 0x21fc43c87e1111a) (w 0x223403184ae85db 0x28450043058016 0x27fc4498dd50642 0xf8414f8dd70143)) (q (w 0x125c45443278446 0xc9c6e8432f9142 0x36a4225823a864f 0x2a410483c50f32) (w 0xa7c4ff8dd50892 0x88c6eb8151042a 0xc9e6e8832707c2 0x277a1b3c1cf18b1))) (q (q (w 0x36b459d4327864e 0x2b9c505811103b2 0x11ec4c884570d76 0xf441df80710132) (w 0x211c4eb8415028a 0x249a04cc39100be 0x2b9c07c8adf0ede 0x5cc04b83090862)) (q (w 0x12d404c8419085e 0x25e0a8805f042a 0x1c4218825f0479 0x10e40bd84d107e2) (w 0x54402f8215012e 0x3d41f08dd713fe 0x37441b88999064e 0x31dc1d0813a812f)))) (q (q (q (w 0x8f418e831b147a 0x109450b874b0d7e 0x9143d7899104da 0x2b8204cc85102a2) (w 0x1ebc51d842b00e2 0x2b207ac4b5124a 0x3762056c05f0722 0x8ac2eb4111812e)) (q (w 0xa7c057413b8842 0x54450080af9756 0xe7c15341459bae 0x273438a87311952) (w 0x1c7c23089330e4e 0x1f40a682a5026e 0xf1429487dd09fa 0x8540848105129a))) (q (q (w 0x24dc4288893028a 0x277c5008421132e 0xafa082cdd702a2 0x12fc31e8b6b09ee) (w 0x259c27e84ff0c76 0x5444b88bab15be 0x2bfc0638044828b 0x282c3988933054e)) (q (w 0xaea022c6bb12ce 0x2d5c4b0831b0e2a 0xafc1c080c5017e 0x12fc2588b8103ae) (w 0x18e431a863b0986 0x51407c8621096a 0x108429484ff09fa 0x273403184b2817f)))))))) (q (q (q (q (q (w 0xa9c02b87310702 0x14a427f8045017e 0x3e410a888d078a 0x18844438825028a) (w 0x265c6eb8421020a 0x374450089df1332 0x1fe2022c11107c2 0x6e40d984310efe)) (q (w 0x1f5a02bc9670dde 0x26402b81c70372 0x225202bc9df1126 0x8243f0829f16ba) (w 0x375c1e280570c42 0x8542248dd113be 0xf842b08111008a 0x15e14d805e808b))) (q (q (w 0x9414c800f0239 0x3e0468089026a 0x1c43cc842b15c1 0x376407a8a3b0c42) (w 0x9650084b51772 0x94007c00f06e1 0x266402f8bb9030e 0x3752012cdd102a2)) (q (w 0x10c400b8063853e 0x940bd893d00e2 0x2ee402f887705e2 0x25c6e889991bae) (w 0x5e4ff804507c2 0x9620d85090a6d 0x1bbc154875d0275 0x2263168274808b)))) (q (q (q (w 0x2bfc15f84bb0651 0x5640c44025804a 0x266084818c812f 0x5c05fc3e1021d) (w 0x140c18f877a802f 0x5244848686818f 0x1244166410582a2 0x1bc437189cd0f06)) (q (w 0xd4a084c3210dde 0x4ee2d5811183a6 0x21fa0a2c12f06e1 0x526441888d1a4a) (w 0x2f745f080c50459 0x1b9437782cd061e 0x54419086bb12ce 0x5e00b899c829b))) (q (q (w 0x1cc42768e031a0d 0x140435d89671416 0xfa45b48abe82f7 0x29246d541d38a02) (w 0x2d142dd811f0522 0x2b8a0ebc12b0766 0x249c47887b11ba6 0x114c005835c83b3)) (q (w 0x189413a865103ae 0x75e00b85790c4e 0x16ec041811f04b9 0x8ae0958b450512) (w 0x4f425780f90055 0x8ac20c81e90992 0x61c313862504ea 0x75e0eb80170ca2))))) (q (q (q (w 0x8ae08f812900b1 0x81c66a83fb03f9 0x147c6e085bf07ea 0x31b42bc8b9d0456) (w 0x1dc52441fd802e 0x39471583b31b56 0xd0a072c5790b32 0x75c17980e503fa)) (q (w 0x9fc5e040e5802e 0x4a20fec3b30512 0x7f40f485990992 0xbcc07283430af2) (w 0xa072c01703ae 0xb944f64003856a 0x34041808b788253 0x135c094808305fa))) (q (w 0x4ac5d98003038a 0xa7c10a8579030e 0x3a403c4129802e 0x7141808598838b) (w 0x39409485791666 0x1c5802e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,123709487775768),(1,9187564043225643221106),(2,10962522410937311888044401098057317259458482741262),(3,995415378846400626),(4,8634049122225565851783),(5,14563565622),(6,1013428677844263113),(7,579425761895389517357620904081),(8,623994323983120713869939572784),(9,98967590600851),(10,1053948427421696097),(11,136352328269855),(13,1053965471060451424),(14,123705595158582),(15,127242025229758921382625287),(16,1121523315909451977),(17,1941675),(18,123323420671536547930841167),(19,41377110008946353176264323359732375643),(20,9187564043225038971025),(21,623989487689348250317785317398),(22,9187514494833447551090),(23,940939013525403961419945697309),(24,119307481538614),(25,16173719607),(26,131956496031856),(27,1121528813870080169),(28,4868357726708844335851576957853722),(29,9187564044324550647967),(30,1013416022721683479),(31,15435522103),(32,309515236545769524621889232925),(33,869281600038428811),(34,68457675951880885720917222854052151330),(35,63145470000320874737957369572219166779),(36,37782510941179012280967224),(37,119307615756342),(38,1139507474493440166),(39,96768433021074),(40,1121528813870252177),(42,2072666),(43,9150666051479267893455),(44,14228750536),(45,1049437680969285774),(46,2398346975798534291481),(47,127008090284239),(48,75264487699076176057335889),(49,16644014194),(50,5111783776525921695298741219369041),(52,981886983817388059),(53,16617317561419300461217300369379508230),(54,309519165923766788373600247825),(55,309519770017737215012013072406),(58,12483190842),(59,9187564043225642967215),(60,9187564043225575850098),(64,23575307942155871548686342),(65,9187564043223227007144),(67,15436562487),(68,14362820663),(69,37782326473739374294351901),(71,15033327712),(72,139103322218696),(73,1121523315238363340),(74,3549773284930045095105665733976090),(75,37781330205429360616488982),(76,1288059732078215175),(77,968386083359498375),(78,4888575760105759737261835827740816),(80,76171477229694073698738230),(81,1715940181867454520),(82,89804983590398458986900303567159956154049976554741785),(83,8596691698438763839505),(84,37782879758955349006303249),(86,1058472921126330575),(87,41210611668861739143501763736416501782),(88,8855486620552029077654),(89,1121523315909517519),(90,1040450275608494287),(91,4611951758295274070030),(93,16107069552),(95,2031835),(96,9187523502581048737944),(97,8458787380978076171463203540525082),(99,29319808766378283138105373),(100,52174511276858908223245567086349860904),(101,827016490425814922734827257910),(103,710602367484690443780088840211),(105,16643448862),(108,15771320374),(109,132506252378321),(110,96723363809126563359187000),(111,1040449725315375251),(112,116010557792371),(114,4888632710486092024540750941151263),(115,85837127803408787347546131),(116,1121528813870317745),(117,136354542641209),(118,75264524637605817912795250),(119,66497856869814173953056908),(120,8634058125027579355278),(121,15101272179),(122,337599989369241582996095479082186380140570),(123,4169432588352093806640),(125,156546506101200544669018389208894210785286),(126,8043645209524696244251),(128,117658348617751),(129,124829560836968210466332689),(130,4421711386238358975924283461820422),(132,6510963002542203947807878729392159),(135,1794162),(136,4612208495362153349176),(137,977397681265098894),(138,75264635363109005894017224),(139,72544146400065821831536775),(140,1135012671697158205),(141,136904298930380),(143,136903762043084),(144,121510733349021),(146,3394610782210705539086),(148,40047679164299043550488795138921218079),(149,1121528813870252205),(150,968387731083485319),(151,968387731083411591),(152,100953275899579284265820174),(153,8855419042361449373723),(154,1040449725315334286),(155,14315123814493904920648),(157,8744319704667785756728),(158,76171514199764863649734771),(161,8892267506061763010702),(162,118211392749703),(164,104580717454789893650038810),(166,47688589932264868859384327930470719511),(167,1288079526508879883),(169,87420905635868),(170,616564264862611905650470617239),(171,32342160285471891861487630),(172,10588994084000791715866),(173,539789010548616072404778049552),(174,294024736539827407547123956183018066124826),(176,8117553798961654112403),(178,986374640459890742),(179,707150362641645626),(180,123709286916241),(181,4169401058206027399182),(182,114363102224523),(183,9298212975317508284491),(184,37782289463144991911305242),(185,132505379938511),(186,1072180602568011019820156330043),(187,75264524642109966758838415),(188,98967590625448),(189,86748360332910008484978714),(190,102262903816250),(191,128655813328993),(192,981868287690530839),(197,212942008510136900825406062598),(199,16174686353),(200,98967590600819),(201,9187491979034602627275),(202,14429937823),(207,1032566825940000646801157218333),(224,1117016416538828854),(225,3357676757270472679446),(226,40047679164302066234035766882185904159),(227,10551947470167238500377),(228,7651147830),(229,1139460738806014006),(230,911199133143534076117038268470),(231,91819019944070),(232,8892375602350840471697),(233,512550097742866670766921080854),(234,124804368777350),(236,5111721883151878862502224338812959),(237,128657894416480),(238,14905419600110310195234),(239,123709890977992),(240,1121498023584948377),(241,99515601338502),(243,623997044324487282064853688491),(246,106394770294026689950908432),(247,65894464010804413272228039),(248,194621209362531),(249,1859771),(251,15503515783),(252,833264898855452814),(253,579425458483162829202853544070),(255,69823509831548701609443443),(257,72846267147486191104483442),(258,309519165923793816569373777949),(260,15100780598),(261,927820691699654671),(262,343041848662144463806124594928179883851835),(263,14630674522),(264,131957033476281),(266,1925234),(268,1925350),(269,8322433078),(271,1058472368081854637),(272,15436882137),(273,136355616604215),(274,1753143),(275,932341891634405515),(276,1139547609352282265),(279,571966081251154743316013768764),(280,111234457600773039487164461),(281,7870515857365382719099762832277538),(282,1040449725651321031),(283,9187491979584224264337),(284,1753209),(285,596749967690269139898234003485),(287,80273610948623),(288,14362820723),(289,2213875024314985824278),(291,623987673119747942697870286870),(292,14697709622),(295,1013393482733314071),(298,1085491219147604110),(301,10670792759),(307,1925175),(311,5111761497232619485844655166988318),(313,460559638407429735796041064496),(314,14362820694),(316,4612208495364301086808),(322,5111783787106199814656589785342066),(323,9298244509318174482601),(325,1753203),(326,12765561280206010277919),(327,981886976972283931),(328,41875732783973081929155758403452272755),(329,874060931337305936670510252112),(335,2072690),(337,72544072590571531473723507),(338,1841990940500246534),(339,1585329197751664719),(341,8782565638935674197615565276020778),(342,2072631),(343,3579082724901046591502),(344,4868318102953192130084776423186457),(345,9187577559523090161840),(347,623994626214408963447481245852),(348,63140865398124028221031242144504447048),(351,1837523629186318408),(352,563003285842878495),(354,594281946773462707135102500895),(356,128657894416490),(357,827014676003788606187160125471),(358,94905288935630121780789279),(361,3579082724898160951313),(365,1012721393689206735332954030105),(371,136905372598441),(372,8265123232001669980187),(373,1751918947952836614),(374,594281948618326301427622486070),(375,14942272545964605792262),(376,129208120270962),(377,15705333875),(380,15089702383366206349318),(383,15235440754),(385,14942425704640249831496),(386,57493857433904421848078933768557477919),(388,118211795902578),(405,297135835857889432578000748568),(407,7018293146508572174869041974296602),(408,1884379),(409,132502762373262),(412,623994323982949556188411985974),(413,623992510225258214677939879990),(414,118211661160562),(415,139104932995265),(416,16443400306),(418,13577312604387052888081),(419,72846414644858892733243558),(420,118761685573767),(421,16912449651),(422,37783101309060161311834191),(423,557129238521819793298523873311),(424,356564514194065579107261063184),(428,136905641074802),(429,37782510941179011878084622),(430,9298280537014675341427),(431,8043753311868605218931),(432,16617317571327355649384538369299767306),(434,13825368142),(435,69823804979453880693768326),(438,9187564043226247241842),(439,8523377665534265466995),(440,174),(446,75264487744117670493724786),(450,16913318012),(455,1135044009322422387),(465,34458075608697675394416658),(477,13892837519),(484,12765628834200420605963),(485,2821383229397899311282636839930986123060641944),(494,70730278001249820706267283),(496,2031731),(499,113810125045910),(500,37782510941179011878084630),(501,13892706443),(503,1121515067424546930),(509,16174686381),(510,15436873824),(519,1135041810433212531),(527,15705358442),(537,37782879876059936313393181),(538,1121523863517569138),(539,9187564043226246914162),(545,1103501769634365555),(548,16644915306),(551,7084261361771176714269),(553,1008923428546789520),(572,9335174030110903435433),(573,3357676757270472679438),(575,557138303620693416452764680206),(586,15436562490),(590,2072806),(591,4612122917624860860447),(603,9150301215920327696438),(614,7707909931336695836263705259753531),(620,9298280541962477576307),(621,12322933991431280402446),(625,309520072839559989372977274906),(628,19940793260979432362414474015183011874),(632,8458074324795364698291946002014234),(646,126455246864518),(649,1532018),(650,10552519497145680912406),(655,1121528813870227632),(658,309519165923766794971609792538),(659,8855491084563197567006),(670,8855419053355559501905),(671,4612095886679368613917),(680,70730646931628243079741599),(689,940939013525403965817992208413),(727,1085495067505336465),(730,7932964726946336424000),(742,37782916774041237999403034),(748,32342160285471893740576790),(769,37783396492990289057349692),(771,11476983951),(776,309519770017737200168606097422),(780,29319845736440269612998687),(791,14352107383980324208694),(823,127008761004201),(838,9298244509318241714379),(839,15436791994),(841,3547451),(844,1753174),(846,127008761372807),(847,837768498281513018),(854,1035924683063902376),(856,113813212414094),(857,5111761502069282085085689812615227),(858,3514653),(859,3547421),(864,1121530462063755417),(865,238054401105934),(866,102815814008966),(868,14462787848422581518390),(869,15053083658781287170102),(875,932332544376094855),(878,3187015),(881,3383611),(882,3416379),(884,8855364983771751915550),(886,711649014735487006),(892,3547457),(893,3219811),(904,2398324453952106733582),(906,3481935),(908,282280555275775397087943393298),(914,6774948801943641015287354764525582),(916,3514715),(927,1053922586415644778),(928,86447346399161059162128475),(933,34155069282443883503108113),(935,3416427),(940,14020088509751939129436),(941,4169450593402942357552),(946,2842959),(952,114363102060679),(961,3416445),(963,76171514199766513923891408),(976,9297870661063897899023),(1002,1139547610023633080),(1006,2951834876848101343246),(1012,9298167939323516395550),(1015,132502560956561),(1019,1080987069696835665),(1029,37782879903088132489469969),(1043,80273610948662),(1046,864771402066083904),(1049,113811266027679),(1050,12987070839973862924305),(1052,981864992377716826),(1053,1040455773166362759),(1054,1008886590141939808),(1057,2914918868503522131982),(1060,7600900817820719300686),(1062,113810863284273),(1069,9187564043225576104141),(1074,104580053358461655569883162),(1080,34154552733061479466672142),(1110,9298028276053860540431),(1121,37783101309056311880015901),(1142,4746638510286148794878871739301968),(1145,1049465168827113642),(1147,12765583798204147130397),(1150,13892722831),(1152,102815948218510),(1154,16913186940),(1158,15436824666),(1162,34155733486844772839186458),(1164,8634058098081557733406),(1175,8043708259925788049435),(1184,16108011632),(1203,3383583),(1206,1562817794536857656),(1208,1288079525166702614),(1211,1121523315976298665),(1213,8855148803293056737310),(1215,1058460275534569670),(1221,3547423),(1224,1288079525166702606),(1228,2031830),(1229,1884281),(1230,2031846),(1232,104576695564619044209549341),(1237,1288059732078305294),(1239,2629947),(1240,4611978784842518511658),(1242,3121505),(1245,1121523865262686420),(1246,3514721),(1253,9298140911124588765262),(1254,3383643),(1255,2892123),(1256,1288072926217814033),(1259,1040449725382910154),(1262,4543735157975533664551676160458777),(1263,16644685902),(1264,14362869824),(1265,14362591262),(1268,1884374),(1278,136352327270455),(1280,16644833376),(1282,3383631),(1285,3416411),(1290,4612172457219889520669),(1291,2951834874649078087697),(1294,4612172457769041354800),(1297,1085491219147350155),(1302,8855365002463449587776),(1303,118211795427475),(1307,8855274878243026100282),(1310,3481969),(1311,1135030266030686301),(1314,111225787599529900205940815),(1325,75264192533107112520720444),(1336,14020088509751603503133),(1342,11812552846),(1343,14020088508102268911676),(1348,13577366650333239574576),(1367,119310837670039),(1373,3579078226246335963158),(1380,1121520016703504534),(1385,13356005721448725102666),(1391,3579064711049407315990),(1392,3579064711049407315982),(1395,1040449725517127830),(1396,12765709902292852490266),(1400,4169450602750334599185),(1408,616566985867709923647262564411),(1418,9298244509318174679241),(1421,1040445326933483655),(1423,8486466158589753508040),(1425,1121520017039089872),(1426,190771777732688),(1431,14020088512500852293692),(1433,1121530463808970968),(1441,4612203982417885093917),(1443,1288072926217846801),(1447,238046347968526),(1448,2951834876848101343249),(1449,981886983818403975),(1450,4169319985712931749905),(1451,123616834470152191827386402),(1458,4612208486017445355549),(1465,118211594018951),(1467,13577366650333239771216),(1468,75264524642109967228846280),(1471,136903694131257),(1476,827042477460455760500823244872),(1479,118761684885575),(1483,1558361475721682970),(1486,1121523315976626377),(1491,127008761258150),(1492,1040450275608019079),(1493,3579082725447916797974),(1505,1121523315238314134),(1512,8560329705974532849870),(1518,1441220604597854264),(1520,1441220604597854256),(1528,616559426170573550890861166672),(1531,1441187618846277661),(1532,37782510941179012280967216),(1533,14020088505352482938909),(1538,37783101309046965024546833),(1541,14020966716625669070901),(1546,98967590600758),(1551,1085463728873414798),(1556,932356186829086859),(1557,1035924132972314758),(1558,896312544523829383),(1566,869298643206905910),(1568,932325396946477110),(1573,972895730300936330),(1580,1040455773166624934),(1587,127008760782983),(1594,15436726350),(1596,15772115115),(1599,1585335794821431325),(1602,14631485530),(1605,6936818043812565958802),(1610,9298244509318241452204),(1612,8523413693231168536710),(1615,127008760971335),(1624,9187577554024525258919),(1625,6936818043812565958807),(1627,1135028616763613340),(1629,7969961829221736317074),(1635,1121528814205984944),(1637,10604142622),(1645,12765628834750780792858),(1649,9298140884736309698590),(1652,1013423729169260689),(1654,1080981022584717456),(1657,96768768655499),(1661,9298280541963685331113),(1662,1080977166776803382),(1663,869282146840879158),(1667,1585335794821455960),(1673,37783101309056312685486140),(1692,1121502422705234089),(1697,1085495068646301872),(1699,86869069873182),(1709,15771984011),(1710,1441187618913443865),(1712,1121523315305357481),(1716,7651278902),(1719,222109000056931),(1720,13578388967448719925321),(1732,12550774955),(1734,11812520078),(1735,11409866894),(1736,1121528813870096557),(1737,15033172055),(1739,1121524407836917814),(1746,37782879876059934434238478),(1748,16644276252),(1749,1121528813870317752),(1755,8855491110951476633678),(1764,1884275),(1768,16644784218),(1769,9298140900131283918875),(1771,16644522042),(1772,16644964464),(1776,9150566947541339070491),(1780,940910601039015841510602686524),(1786,8043618171438351753274),(1788,76170370064718250629636177),(1790,584378731421040985658298343599),(1795,34156102444244244965580829),(1796,981871590654828571),(1798,12550758539),(1809,37783101309046415268732945),(1816,76171514199766513923932334),(1821,6862837375893064073265),(1826,80273879416966)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2457315 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x227c44d880b1151 0x1be412f8be10f36 0x14e402c873b0a3e 0x71425a8b1503b2) (w 0x4a420c845311da 0x39410a8187053e 0x14400b4129802e 0x2e414240518252)) (q (w 0x8540948051053e 0x732028c01701ca 0x14dc3138735147a 0x21fc081875c8173) (w 0xe2072c1cd0f32 0x189c07240398266 0x3963128275002e 0x1e6443f828f142d))) (q (q (w 0xd7c1c086270253 0x394323860f0482 0x39600b80510fee 0x394099c6270015) (w 0x2484190874a81cb 0x238417487a5124e 0xd6c43c41c59142 0x189c44a820b1106)) (q (w 0x1443fb80e5038a 0x71609b853481cb 0x23c0ebc62719f9 0x189c14741d980a2) (w 0x117c14e80ce83d3 0x1ac17582db16ae 0x29427f8137057e 0x12f403e807f01f6)))) (q (q (q (w 0x1f72002c4c1000a 0x1944065406b8396 0x13fc38a832b073e 0x25c45d586bf09fa) (w 0x209c10e8256814b 0x62c25880bd0ad2 0x1f403f80a501f2 0x644138806b00e2)) (q (w 0x143de8229022e 0x15843188627104a 0x221a002c5810936 0x194418240cf8c4e) (w 0x189c39880f9139a 0x33c002853915be 0x1603a81e9041e 0x62c25780bd0885))) (q (q (w 0x2b7a07dc49b01f2 0x1f403f80fb014a 0x18c4060812300d6 0x209444186470936) (w 0x9dc026406b8c4e 0x33c03581e503ea 0x2ec002807503d2 0x14400b80e503b2)) (q (w 0x4cc047837106ca 0x9a41ab40058482 0x12bc4e68b96809b 0x14dc07c800b0e62) (w 0x14041f4862704ea 0x412035c151093e 0x1ac107407d85be 0x23c0eb80750696))))) (q (q (q (q (w 0x226a002c051000a 0x25b4574406b946e 0x26444b8840305ae 0x544210895502b2) (w 0xb5c0518de8811f 0x5440ac8971042a 0x23c4e588f10642 0x23e67e853d00d6)) (q (w 0x8ca026c2e10099 0xbac3a481dd0462 0x28e0a58c0b05de 0xcba04cc07f0131) (w 0x13404c80a3042a 0x273451e8783029e 0x1cd439986f91316 0x140429b873b0e62))) (q (q (w 0x22c444d88ab10f2 0x1362b088a31052 0xc8428085251ad1 0x54444a887f111e) (w 0x12416b83e88147 0x91c5c78404814b 0x12d438a821502de 0x5444b88adf0d7e)) (q (w 0xe0410640bb814a 0x135c25784b108ae 0x85407f894f0fb2 0x2940c380bb01f2) (w 0x29447880a5120a 0x23c318804d0146 0x26d4266404d853e 0x7c3b040a38a6e)))) (q (q (q (w 0xe7c1d48d7100fe 0xb7c16a832b020a 0x7e1908bdd1aba 0x2646b882f9057d) (w 0x1bbc37a8967147a 0x1f200fc539003e 0x1be44c58bdd0132 0x141c04b801f0e76)) (q (w 0x9a413180a30a12 0x85448785ad0eb6 0x242441b80170c62 0x126c44f83211222) (w 0x2146588252803f 0x26c441c86010426 0xb6419e825f0222 0x1d6c1b887a305ae))) (q (q (w 0x30145d484af0962 0x60448784d70b5a 0x5c00f80f9042a 0x227c19089111106) (w 0x13446f8917190a 0x144002829f011e 0x5c4442401f802e 0x228448382e9124e)) (q (w 0x16002829f003e 0x1cec4c581310319 0x372200fc731140a 0x14610a804d800a) (w 0x1cac4e684b502e9 0xf142808ae90c32 0x54420f8c75070a 0x134486829f092a)))))) (q (q (q (q (q (w 0xff4002801700a2 0x103c2574005800a 0x13628f82b3023e 0x12ba028c6530009) (w 0x102425a87170d86 0x136203ec42102d6 0x170460a407f89a6 0x1dc06082f7198e)) (q (w 0x15e400584791b56 0x180409d8cc6810b 0x2ccc03b832105ba 0x1de00588951b56) (w 0xbcc718408f8c4e 0x5c329808f0cba 0x1d6002833100ea 0x23e13681030089))) (q (q (w 0x47204bc65d05e5 0x118c25783dd0356 0x19a204cc12100b2 0x1be43c18bdd16fe) (w 0x15d452287690ebe 0xde42d6832106ba 0x1974446833b0132 0xdc404b8b9d1076)) (q (w 0x223c67e808f0f32 0x21e4412800b112a 0x1d4002863110fe 0x61c00b856100a2) (w 0x1419882410c4e 0x16087800480a3 0x6d428a405180a2 0x6f43d7403d807a)))) (q (q (q (w 0x37441e28de116aa 0x112431089df1bb2 0x1d61f082150446 0x22546d281bd0415) (w 0x82444687e1053e 0x85403a888310fe 0x22a03ac0bf07c2 0x22e5b285050be2)) (q (w 0xcfc04880610251 0xe040458895037a 0x3cc25784b108ae 0x9d400e87e11106) (w 0xd7a047c8790c4a 0x2c8c0948ced0702 0x6f419f809100c2 0x282c3c18563112a))) (q (q (w 0x3e428a86bb0dca 0x189413a836f011e 0x3cc44188790fc2 0x23e03a8627003a) (w 0x12c4256833d0239 0x1ea41a888ac812f 0x102450b87910f46 0xbfc1a485728133)) (q (w 0x2641c08097095a 0x61c14f82150a62 0x6d40348b230832 0x133c00381bd0376) (w 0x9d401e86bf0e2a 0x26603a808f0c5a 0x23c4474802f0fcd 0xa7c10a809911be))))) (q (q (q (q (w 0x1e0c50586e5036a 0x266047803d0d76 0x22a445889a10fc5 0x282c04c889f1136) (w 0xf414f81b50d76 0x223a01ec08f042a 0x1494038820b183e 0xc942828da50426)) (q (w 0xdc414f88950866 0x21e4104888d0fc2 0xf4441887f051e 0x43c01ec08f042a) (w 0x92204cc627011f 0x2c8c20c87dd0b1e 0x90c335866909f6 0x4fc05b83250be2))) (q (q (w 0x1022051c01d0fc2 0x13ec09e838100c2 0x3e433584af0962 0x2dc19280a30be2) (w 0x189413a8653112a 0x1aec35f87830e2a 0x4fc3cc820b168e 0x21fc43c87e1037a)) (q (w 0x23c04c801d01e6 0x2eaa00ec075007a 0x25a01ec069147e 0x1c5426d8381035a) (w 0x63400f86bf03da 0xfa43d1401f830e 0xf400f807b0f42 0x6c0c387f70072)))) (q (q (q (w 0xf42ec853c803f 0x5400f81b1147e 0x741b880090036 0x14f200ac2150066) (w 0x1c9400fc5391a0e 0x1afc4b387150e62 0x6c43d14039831a 0x19201ec9710a2a)) (q (w 0x1cc429c82a7003e 0xe403d803d12ce 0x742b083710036 0x5425a82150066) (w 0xae410a8db6802b 0x259c3c187310a6a 0x140421384290d76 0x23c4475897107d2))) (q (q (w 0x5446f88e311c2 0x560198631003a 0x1c40a8817b1321 0xbec0fc81810fb2) (w 0xd04323864b0ad2 0x12bc25883710036 0xa9a00fc0f907de 0x5442808cdb139e)) (q (w 0x6043e487d90fa6 0xb2400f84b509ae 0x1040d687e6803f 0x238441788f10f86) (w 0x3fc16c801f11c6 0x740198015042a 0x2fc44554015853e 0x1a7c140807900d6))))))) (q (q (q (q (q (q (w 0x1f8a00fc3ef1ac2 0x7c25a8abb0362 0x226c169879b0592 0xa7c458889f0a02) (w 0xe610a801d1142 0x202c26b801f0f35 0x85407f82c90f7e 0x226c45885010072)) (q (w 0xa7c00e88a1113e 0x2ba00ac089002a 0x1eba00fca010842 0x1f5c1e28b55036e) (w 0x7c10a80ff129a 0x277c6e88dd91bc2 0x5400e82230c42 0x33f425a8002802b))) (q (q (w 0x22540158d070832 0x61c14f8883110a 0x220c4b889670e62 0x1404031401f90f2) (w 0x5fa01ec5d90073 0x221400f803d042a 0x7e43c887f1106 0xb6c3cc81b70f79)) (q (w 0x223444a817b1016 0x126c10a86cb053e 0xa3c43f88830ac2 0x86a01ec631104a) (w 0xf413a8041893e 0x3e443c8883110a 0xf600e8015003e 0x84c15280c50621)))) (q (q (q (w 0x1a4c3988259004a 0x2734038801904f6 0x55c0a787990e56 0x14040bd880b15d2) (w 0xf141b8829f112a 0x224c4cc8215111a 0x221400f80f9007a 0xa3c43f8883003a)) (q (w 0x544128879110e 0x223a00fc627002b 0x225409e8501122a 0x32a012c4570016) (w 0x194444181490eca 0x115c1c08025067e 0x21fc44184af0962 0x16bc3cc40258016))) (q (q (w 0x106467e84230af2 0x6c4165403d90fe 0x2eac28187e10ca2 0x1afc38a803d0056) (w 0x9d401280f912e2 0xa3c43c83e10c4a 0x5400f88851106 0x8d200ac01d030e)) (q (w 0x7e25784b108c6 0x96313810f0029 0x1d7413d81030f31 0x365c2b48a4519e6) (w 0x22344dd88950aea 0xdc42b0865d0ca6 0x12bc1bc846f104e 0x21fc5d4801f0962))))) (q (q (q (q (w 0x3e41208065807a 0x22141f0800b002a 0x2eaa035c025003a 0x61203ac13f0a16) (w 0x3440b083dd07e6 0x30f40908043104e 0x2e7403a87e102ca 0x194c1798009112a)) (q (w 0xf443c81870cba 0x1941b8800b1ac2 0x22141f0800b002a 0x9040358025003a) (w 0xd9a004c015021e 0x26443df401583aa 0x4d426b80710302 0x43407f827500be))) (q (q (w 0x17c120401d81f2 0xf631380258016 0x30a400a40438012 0x11ec1df83711636) (w 0x220c0388457067a 0xe44087813515ce 0x10c00480f91332 0xe429a406590f2)) (q (w 0x18a01cc05f096a 0x1f844468063805e 0xe450081c1015a 0x1b9450587830e62) (w 0x220c4b886bb12ce 0x240328999021e 0x43a01cc8790086 0x10444240658086)))) (q (q (q (w 0x40403288830376 0x21e4021818704ea 0x3104215879880d7 0xcf4442888f15c2) (w 0x133c147885b00e2 0x24c09a8ae7096a 0x3e4035805f021e 0x1ae01c80430012)) (q (w 0x220c13a804110f1 0x2234017821a8083 0x22140da82150fc2 0x1b9450587830082) (w 0x19444189710d76 0xbe03588790086 0x259c21487310389 0x25c44478adf0c5e))) (q (q (w 0x220c147885b110a 0x43c04984b5099e 0x1ac017849b00be 0x221c43c80390c62) (w 0xbe02180090ac2 0x61c298800f01e9 0x18844a9839100be 0x18a01cc05705e2)) (q (w 0x1aec3728a0b0f06 0x6d42688da90e82 0xbc422480391402 0x37441118de100ae) (w 0x17c01781870c42 0x2402180651332 0x22401740399bae 0xf2421483608083)))))) (q (q (q (q (q (w 0x115c5058ae1024a 0x1edc3e986bb02a2 0x60457382c90f96 0x3e410a80ff003a) (w 0x12d4032802f0086 0x216c02f84d7099e 0xe404986b100e2 0x7600480410722)) (q (w 0x10a456983031add 0x15e4848911122e 0x2dcc38c80bd0029 0x24ec4aa84570852) (w 0x15c68384fd0386 0xa7c1df80530592 0x14d420c89d712fe 0x259c3a787310a72))) (q (q (w 0x158400e818d0d76 0x12d424d80650086 0x216c1f1805f099e 0xe404986b100e2) (w 0x76c00480410722 0x10410a805f099e 0x5600480430072 0x259c3988d0702f9)) (q (w 0x227c45087bf1356 0x135c3588071002a 0xe4404984b5099e 0xe4032804100be) (w 0x260048043005e 0x54439d8181169d 0x225200acae10a72 0x76442888300de)))) (q (q (q (w 0xbe20b8c2d1855 0x7ea01cc0090661 0x97c0978259044e 0x10d4008820b182a) (w 0x34e43f080b10362 0x222c3118319064a 0x5ec4c88071133a 0x2254147800913d2)) (q (w 0xe444183710036 0x31d40978c2a8023 0x442e68d130426 0xa3c0bd899100e2) (w 0x6c280800913d2 0x16b401c888306e2 0x4644782c9112a 0x1e0c39882b91a0d))) (q (q (w 0x1aec4b38429084e 0x4407c81890056 0x61c44a85010b5a 0x221c1b8801b0592) (w 0xe41478883111e 0x244cd888b0c46 0x244458623053e 0x3722008c009010e)) (q (w 0xae10a801b8012 0x2404340118022 0x9c01185e28083 0xcfc67d88950d5a) (w 0x1040878883133a 0x4413e80090036 0x10f404681428023 0xac00883708037))))) (q (q (q (q (w 0x23ca008c009092a 0xd1c6a1814304a2 0x10e4015800904fa 0x822011c3710022) (w 0x9e0048011010e 0x273428a80f910c9 0x1d6427887810d76 0xe143008505064a)) (q (w 0x3414f81150fc2 0x125420f8221121a 0x2674043894113d2 0xac00480111b92) (w 0x3601c802700d2 0x10444182c510fd 0x340158011037a 0x11fa006c039004e))) (q (q (w 0x220c43f820b0442 0x32020c041111a 0x1a40de80410046 0x440048039004e) (w 0x20d440f40098056 0x3640687931032 0x461988025021d 0x2e22011c13910c9)) (q (w 0x2406940278dba 0xe612d88aa8057 0x2fea020c33f01a5 0x31fa021c5ad0a16) (w 0x1ba44de80b5096a 0x10c46187890832 0xa4c00640439032 0x207c40c810f19c6)))) (q (q (q (w 0xc8c274400d92f6 0x2034671827914fe 0x28f43c18b77021e 0x1cd4399826b04ca) (w 0x3425a853915e2 0x1f6c0d8879312f6 0x207c29389e30086 0x20443fe88051032)) (q (w 0x362b086310012 0x13a2021c25b0fc5 0x29fc1358265065a 0x1e0c5bb8a8914e2) (w 0x14dc39a8733147a 0x1e6c2d6850b0856 0x96c45188291162 0x66c2b086310086))) (q (q (w 0xab4043800d034a 0x189c13382c90056 0xab4043800d0072 0xac13382c90c4e) (w 0x1ab2006c26703b6 0x84c1b8827d056e 0x24020800c8073 0x1e414180828083)) (q (w 0x18b43138275086a 0xa1c00480d30af2 0x99c043800d0082 0x1061268370801b) (w 0xdc2029c24b06e1 0x33a41b84057825a 0x1966fe837080c7 0xdc2035c1d106e1)))))))) (q (q (q (q (q (q (q (w 0x15441b8406f92ee 0x1ee04e837080eb 0xdc202dc05b06e1 0x79c1b84089812a) (w 0x23e10f8370811b 0xdc204ac29106e1 0x7ec1b840298052 0x6e00d8370812f)) (q (w 0xdc2017c02f06e1 0x1dc1b84085810a 0x266006824880ef 0x27600682191119) (w 0x223404e80250429 0x158c10a409d801a 0x1ccc34989cd0f06 0x108c29b873b0e62))) (q (q (w 0x194444a809d10fe 0x223404c88830a06 0x66c3f0888510f2 0x2440181a50f32) (w 0x9414f4099801a 0x4204ec00d093a 0x33fc4614011801a 0x14da051c19b0fc2)) (q (w 0x39c47b8c7f0746 0x1b9c35a8729137a 0xe429f830f0786 0x6843de88871b92) (w 0x51c28583250b1a 0x28c447819b0fc2 0x200c4428099112a 0xe600688790012)))) (q (q (q (w 0x12d425c805f0d31 0x1ccc349819e8147 0x28c63f873b0e62 0x225400888830072) (w 0x1f844428879013a 0x200c0d087bd0336 0x4604c800d0012 0x43c018809507c1)) (q (w 0x194c44a82ed0662 0x4404c858d0336 0x22140048803034a 0x2c9466d4031801a) (w 0x220c0a385030073 0x4443f84230062 0x6943f087990132 0x21e440188850336))) (q (q (w 0x278a006c009001a 0x34043802b0166 0x4600681a90012 0x43c40689191429) (w 0x149c0da87db0c4e 0x244028809103e 0x3415682670022 0x20a008c00d0352)) (q (w 0x189c2bc8437086a 0x44043833f050e 0x46015800d04ce 0xae0a385050a49) (w 0x2254018cb430115 0x200a045c6511106 0x2400680110352 0x36109884c8013))))) (q (q (q (q (w 0xba008c3930135 0xbe1ec83eb1ab6 0x10bc1e780650bc9 0x16d40a240658b76) (w 0x1c43084095905a 0x1bb441c883d0642 0x28bc00880951c8a 0x23e1fd808e8023)) (q (w 0x26f43778781008d 0x6a023c6e70dc6 0x2d4c36b401b831e 0x9bc40740958ee2) (w 0x140458040998012 0x10ac47e879c8137 0x230445c83e903a6 0x228204ec8bb118e))) (q (q (w 0x28e004889700a2 0x1c447e8e3b0e21 0x135c26481130f7e 0x225c051805f0722) (w 0x1a646eb88ab0012 0x24a051c4950c5a 0xeec052c3910d62 0x2c6087889e815f)) (q (w 0x1be41ab40b5845e 0x9b41a282e30ed2 0x6640cb879b0f7e 0x2bc44d80b50232) (w 0x189c45080a3100a 0x22c42d68009112e 0x99c45488ab055a 0x125431686991bae)))) (q (q (q (w 0x1a46fa85248147 0x22a4004834f0232 0x1a644f88b104ce 0x1e6c0218df500d9) (w 0x1a440281a7033a 0x28c059810f1136 0x18b424a8dd70d32 0x22a431382ad1162)) (q (w 0x22ac004889704ce 0x2400b80d28087 0x1b626b805e80d3 0x43c3e080ff0139) (w 0x140401c409d80da 0x28b408788b901fa 0x2784403809d116a 0x10c313808704b6))) (q (q (w 0x231c13388bf00d2 0xe600488bb055a 0x3fc03888710f61 0x43c358800f05c6) (w 0x1b404983910fb2 0x99c004881f00a2 0x1e8c1df8618813b 0x10642158df913ae)) (q (w 0x3c25a8071002a 0xe4402f810f0d62 0x24028806d0126 0xe4156862704ce) (w 0x1a43168699010e 0x26200ac04304b6 0x99c1c8810f001e 0x1a6404382ad0c4e)))))) (q (q (q (q (q (w 0x3e021825b0c5a 0x2024689810f0fd1 0xc8400a8d47001e 0x1a41568627013a) (w 0x10c12d80870072 0xac2007c62d0d32 0x14403687d3021e 0x1a6400789551032)) (q (w 0x24043825b0c5a 0x1a415680430c4e 0xba44ee400f8072 0x2403687c9021e) (w 0x249c03480430c4e 0xfc4078005055a 0x3c6c9869904b6 0xe402186270012))) (q (q (w 0x3e00489fc800b 0x6cc1e28b550f39 0x22e407e86b3116a 0xfc403810f0166) (w 0xab4007825b13c2 0x99c00488c1117e 0x3e00280430c4e 0x23c43d8816f16a1)) (q (w 0x26bc06e4015903e 0xe616c82d7061a 0x205c3c98c051031 0x56401c818900db) (w 0x6bc08c8e09002a 0xab400780090372 0x150c20c825b04ce 0x43c0598007099e)))) (q (q (q (w 0x18b434c8043007e 0xe60348627000a 0x5640f8dd30029 0x71c49789d10f45) (w 0x1bbc4b3824f00ba 0xe400082e301ba 0x150c20c80150642 0x43c0598007099e)) (q (w 0x143168699007e 0xab412d80690c4e 0x1b4007804304ce 0xab40078267002a) (w 0x133c2a1841904b6 0xfc08780b3000e 0x1431686990086 0x32ea000c0690c4e))) (q (q (w 0xc2424c8ac901a2 0xe4000816906b2 0x2cc26780070a86 0x18b401f8699021e) (w 0x10c313806904b6 0xcc44b4001800a 0x2c2002c0010012 0x3a425a84d704e6)) (q (w 0x22c4450807904be 0xab431680330d32 0x140008069010e 0x2c8c11240058c4e) (w 0x189c1b680db0f0e 0x21c0348267055a 0x8e2000c0050002 0x4449800b00be))))) (q (q (q (q (w 0x2400b8802800b 0x284441400f8002 0xf8443c829f021e 0x143200ac0010012) (w 0x3341464033812e 0x1a4c4e68081059a 0x1e2c3c082170032 0x53453f85cd1322)) (q (w 0xa3c0e985010152 0x223419885ad1106 0x20946e484010432 0x200c442888f110e) (w 0x21e424e88950642 0x66000800910f6 0x9b42158bf90391 0x225400c88fd0f32))) (q (q (w 0x21e44478885093a 0x3724000800910f6 0xe610980c88033 0x19b413182ab0f15) (w 0xc842d68501143a 0xa7c6b48213112a 0x43c10a888300ea 0x21e4443888f110a)) (q (w 0x3724000800910f6 0xfe01e80198032 0x10ac19c4043853e 0x444780090f32) (w 0x9d416081c880bb 0x225402e88fd014a 0xfc10a88850086 0x6600080150032)))) (q (q (q (w 0x98c41982130555 0x29fc50e878b04be 0x220c19085ad0a02 0x200c14f810f112a) (w 0x221410a888d0032 0x21ec43c8887111e 0x6601f80010012 0x28543cc83bf00c5)) (q (w 0x16b40548331121a 0x1f8409f829f112a 0x223c4468dc90412 0x864004887b10f2) (w 0x287201fc0010032 0x2254282826d0b5a 0x69c14f88830f32 0x372401f8803021e))) (q (q (w 0x223c104888d0fc2 0x4004887b10f2 0x57201fc2190032 0x220c44a845b028e) (w 0x85432e86510016 0x21ec01f80ad04ea 0x8243f088790012 0x150a021c0010032)) (q (w 0x18c21d819303be 0x2a422787991106 0x9d401e829f112a 0x5c09f80b30042) (w 0x8243f0803f1006 0x21e4004887b0032 0x860008043111a 0x960008025007d))))))) (q (q (q (q (q (q (w 0x14142e6800d1439 0x225444185ad028e 0x84012829f021e 0x1f8418f8043111a) (w 0x21ec43c888f0412 0x3600c80010012 0x2243de812717b9 0x74c28080110212)) (q (w 0x1fc441828f00b2 0x194444a83210cba 0x21e40068803002e 0x4442800910f6) (w 0x27343c082328023 0x1cc146810905d6 0x116c28081070216 0x1974441801d0c22))) (q (q (w 0x221c412801104ea 0x2254190801b0f32 0x3440180650ca2 0x2214004887b10f2) (w 0x362008c02f0002 0xc8400880710c22 0x21e44018651112a 0x4442800910f6)) (q (w 0xefc58f4011842a 0xbdc309823b0d82 0x30544418cb70a5e 0x21e443d808f0cba) (w 0x150c1738651112a 0x46c21c81bf0fc2 0x200c00b801b00ca 0x44104800d0012)))) (q (q (q (w 0x8c1f340118002 0x1a643c084b7139a 0x224c30f8b2f0c06 0x21ec43c83210016) (w 0x6628080010012 0x6452d803b00b5 0x2c1dd800d0a02 0x2443d88790642)) (q (w 0x169c28640198002 0x10e41048255012a 0x220c0478019110a 0x194432e8215112a) (w 0x3400080110776 0x194403b82148023 0x21e4004887b001a 0x85200cc0110002))) (q (q (w 0x160088019000a 0x2254054810f051d 0x6c3cc8dc9053e 0x21e4004887b001a) (w 0x460028001111a 0xa5c0b6802d02e5 0x11c02b830b0066 0xc84441850113d2)) (q (w 0x2443d8879112a 0x1d41dd899d0426 0x200c6e4829f021e 0x3400280010022) (w 0x288c04a80328033 0x6444284390412 0xeec6e4810f00ea 0x3400080111006))))) (q (q (q (q (w 0x6601e8011800a 0x26c0e4401b853e 0x21ec006801b112a 0x5c00c801110f2) (w 0x6e00480011006 0xc34684df00f5 0x10e41048d43053e 0x365c014801b110a)) (q (w 0x173c0048803002e 0x15840028001001a 0x282002c0190022 0x5e00088790012) (w 0x9543f083bf0475 0x5a00dc4390412 0x225400d88850136 0xeec087829f1106))) (q (q (w 0x21e40088019000a 0x34000800910f6 0x360288884800b 0x4004887b1006) (w 0x2443d4011800a 0x54c3cc40178002 0x220c5fc826d0062 0x21e4328865d112a)) (q (w 0x281401340198002 0x130405c8045026e 0x1e643de80c104da 0xf143f08199032e) (w 0x21e431880091c0e 0x1443f8887104a 0x6e000800b0936 0x225402e819905d9)))) (q (q (q (w 0x7600880050002 0x1e64060826d014d 0x6c3f08199032e 0x1bc00e80551c0e) (w 0xf840048dc90c46 0xbcc43f800b10f2 0x1467e8019111a 0x40088017111e)) (q (w 0x444240118482 0xa7c00e40118022 0x44428011042a 0xdf400382368023) (w 0x6e711815a8033 0xa7c00c80610671 0x2410a89e9000e 0x372400280110002))) (q (q (w 0x200a00cc99d0662 0xac44a401d8002 0xa7c18f888d1106 0xf843f08215021e) (w 0x21ec43c820910fe 0x4400280010012 0x22a010c001111e 0x110459140238cba)) (q (w 0x7e5e1801f03be 0x8243f0802310f1 0x11041ee40258002 0x7c0ef811d1646) (w 0x183c1e5401f8372 0x24459181690faa 0x220c01888950372 0x1bc34e8b9d003e)))))) (q (q (q (q (q (w 0x189413a802505e6 0x8400280090016 0x8243f088790032 0x812005c0010022) (w 0xa7c37d889503e2 0x18c42b0849b0d92 0x86a00fc2090fc2 0x220c00f8275089e)) (q (w 0x2c10a888d021e 0xc7c09f874b0f32 0x82443f88030fc2 0x4004887b10f2) (w 0x640088021000a 0x2c000888e8017 0x1bc0e680c08017 0x8c37a82f3147a))) (q (q (w 0x1e643f0826d17ee 0x4004887b10f2 0x69c0d1819d000a 0x9d4267800b0032) (w 0x6600880210c4a 0x2e00581a70021 0x225200fc019021d 0x82443f8d690036)) (q (w 0x4004887b10f2 0x2c00f829f000a 0x444780110032 0x4004800c8017) (w 0x1c101400d800a 0x222c31189e9021e 0x1e00580050002 0x1c006c00d002d)))) (q (q (q (w 0x1a3c006800f099e 0x240424007803a 0x21e2008c00b0002 0x5c005800100ee) (w 0x1c00780118022 0x1ac10481be802f 0x137c2bc80010012 0x2c1b680db0006)) (q (w 0x1c0068017001e 0x3722001c0011006 0x43c003c3e10022 0x14140618432801b) (w 0xd4c44a86ef0de2 0x35a40a380eb053e 0x1f8418f800d1106 0x21ec43c887f0412))) (q (q (w 0xc00280010012 0x29f2007c015000e 0x97c10082610072 0xabc0248bf900e2) (w 0x11c0cc87990846 0xf1444a85010642 0xc10a888d053e 0x2443d8007001e)) (q (w 0x1443f888710f2 0x40068883110a 0x5600382148023 0x60c29b80ab0f31) (w 0x1adc39887ef06aa 0x1cac4e682130df2 0x22341e28cdb018e 0x220c2818147002a))))) (q (q (q (q (w 0x443f0831f001a 0x21ec001800b110a 0x1443f88790012 0x3b44f440118002) (w 0x225200bc0db06da 0x2443d829f0476 0xc0ce87e110f2 0x220c00a888d078a)) (q (w 0x4002887f001a 0x1c0078011002e 0xe18380018016 0x2002c6550001) (w 0xcd400040078542 0x2e32f80008013 0x2006cc790001 0xc54000400f82c6))) (q (q (w 0x560af80008023 0x200bc3170001 0xc4c00040198cc2 0x766c480008037) (w 0x200fce0d0001 0xc0b34021866e 0x8e28980008007 0x2012ccb30001)) (q (w 0x212400040279202 0xae01b80008053 0x2016c6c50001 0x7cc000402f832a) (w 0x664580008063 0x78a019cdc90045 0x8a01bc00f002a 0x181c078403987c2)))) (q (q (q (w 0xee006839118b2 0xd8a01ec69d0515 0xec145403f85ea 0x3417980330032) (w 0x190406a82d08077 0xa2c00384b10966 0xbcc03781790ada 0xe400d801d001a)) (q (w 0x129407140438066 0x192432682cf17a2 0x5e400380430ad2 0xe400682f300de) (w 0xa2a021c01d0066 0x642b6864106be 0xbcc03781790c26 0xe400e8033001a))) (q (q (w 0x15a4557864c808b 0x10c06882d1008a 0x1bc0bc801b000e 0xe400e803305e6) (w 0x12c2021c00d0076 0xd72022c56d0422 0x119c022856903de 0x312a022cb9d01c6)) (q (w 0x552023c56d0422 0x1a6402280470ad2 0x10c0f082c70c4a 0x640038005003e) (w 0x1bc0bc801b007e 0x74019800d05e6 0x21fa003c03b0072 0x223444a8885069a))))))))) (q (q (q (q (q (w 0x3bc27d8627111e 0x5e400281b300ce 0xe400682f300de 0x21fa01fc01d0066) (w 0x225444187e11b4a 0x10e3138ccb111a 0x10a022c6270095 0x1f44424043801a)) (q (w 0x332c233888f10fe 0x6cc01f80590c4e 0xe04038809f0086 0x15cc6c68c990aea) (w 0xec003856f174e 0x1400f80190036 0xcc00682f3005a 0xe4052828a800f))) (q (q (w 0x6e01980070082 0x21fc442850101ed 0x189c44788951106 0x6d414a401f84be) (w 0x17b4271403b8366 0x8142828141007f 0x225444187e110fe 0x189c6658041911a)) (q (w 0x6400f80350076 0x14c2b785750036 0x1bc0168005000e 0xcc01c800d05e6) (w 0xf40194007803a 0x44003800d05e6 0x7fc151811c800f 0xcc022805e801b)))) (q (q (q (w 0x11432540118516 0x401081908037 0xa2c02284ae8003 0x8400b802501c2) (w 0xbcc33780010026 0x600380330016 0xb146d28071004d 0x225444187e110fe)) (q (w 0x189c6658191111a 0x2c179866f0027 0x1c01980050002 0x6a000c0110032) (w 0x2400b82c3057a 0x600380010072 0x189c6658041111d 0x64008800b0002))) (q (q (w 0x37c0064001800a 0x2c17980190516 0x210a004c0010066 0x1cfc11f83c5193e) (w 0xc01481cf0dda 0x4e40198015001e 0x2c179866f0026 0x640048033000a)) (q (w 0x812001c0070002 0x1f8443f8505007e 0x223c44688951106 0xdc00586271996) (w 0x4e400480190006 0x319a000c0050002 0x40fb8d8f0062 0x60118033000e))))) (q (q (w 0x13401280d7009d 0xccc1c7817716f2 0x20c0958d9107f6 0x8c179808d0056) (w 0xe019800b000a 0x7ac64a804501d1 0x8c2bc800b0006 0xcc01c80050002)) (w 0x4017828a8003 0x46 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z886 := (m.upC 17 0 [16, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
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
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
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
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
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
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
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
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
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
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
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
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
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
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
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
  intro h23 h59 h80 h91 h95 h97 h111 h119 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u125 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u119 119) u123 123) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2457315 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z3963 u23 23),(R u1 Z8 1),(R u1 Z8 1)⟩,(R u18 Z981 18),Z1958,Z2965⟩,⟨⟨(R Z323 u23 23),(R Z4039 u91 91),(R Z323 u23 23),(R Z323 u23 23)⟩,Z1222,(R u34 Z2131 34),Z3318⟩,⟨⟨Z519,Z4121,Z519,Z519⟩,(R Z1443 u91 91),Z2332,Z3635⟩,⟨(R Z694 u16 16),Z1746,Z2682,Z3873⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3981 u23 23),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1063,Z2019,(R u63 (R u59 Z3025 59) 63)⟩,⟨⟨Z349,Z4056,Z349,Z349⟩,Z1267,Z2185,Z3395⟩,⟨⟨(R Z564 u91 91),Z4137,(R Z564 u91 91),(R Z564 u91 91)⟩,Z1504,Z2370,Z3726⟩,⟨(R u80 Z809 80),(R u34 Z1802 34),(R u125 Z2743 125),Z3907⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4005,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u82 Z1113 82),Z2052,Z3111⟩,⟨⟨(R u1 Z411 1),Z4075,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u82 Z1322 82),Z2241,Z3465⟩,⟨⟨Z622,Z4154,Z622,Z622⟩,Z1542,(R u80 Z2479 80),Z3771⟩,⟨(R u80 Z825 80),Z1854,Z2794,Z3925⟩⟩,⟨⟨⟨(R Z272 u2 2),(R Z4022 u23 23),(R Z272 u2 2),(R Z272 u2 2)⟩,Z1196,Z2088,(R u127 (R u125 Z3166 125) 127)⟩,⟨⟨(R u65 Z452 65),Z4105,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1399,Z2271,Z3582⟩,⟨Z651,(R u80 Z1649 80),Z2594,Z3828⟩,⟨(R u82 Z902 82),(R Z1904 u97 97),(R (R Z2906 u119 119) u128 128),(R Z3944 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3969,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z998 82),(R (R Z1983 u47 47) u55 55),Z2992⟩,⟨⟨Z333,(R Z4043 u91 91),Z333,Z333⟩,Z1227,(R u98 Z2148 98),Z3325⟩,⟨⟨Z529,Z4125,Z529,Z529⟩,Z1455,Z2343,Z3642⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),Z1777,Z2697,Z3878⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3985,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1072,Z2028,(R u63 (R u59 Z3035 59) 63)⟩,⟨⟨Z356,Z4060,Z356,Z356⟩,(R Z1287 u91 91),Z2205,Z3424⟩,⟨⟨(R Z586 u16 16),Z4141,(R Z586 u16 16),(R Z586 u16 16)⟩,Z1515,Z2377,Z3739⟩,⟨(R u80 Z813 80),(R u34 Z1814 34),(R Z2749 u119 119),Z3913⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4009,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1126,Z2056,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨(R u1 Z423 1),Z4079,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u82 Z1329 82),Z2252,Z3491⟩,⟨⟨Z630,Z4158,Z630,Z630⟩,Z1550,Z2525,Z3799⟩,⟨(R u18 (R u1 Z836 1) 18),Z1872,Z2802,Z3931⟩⟩,⟨⟨⟨Z289,(R Z4026 u23 23),Z289,Z289⟩,Z1200,Z2096,(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z462,Z4109,Z462,Z462⟩,Z1406,Z2294,Z3596⟩,⟨Z656,(R u34 (R u1 Z1668 1) 34),Z2630,Z3832⟩,⟨(R u82 Z909 82),(R u34 Z1918 34),(R Z2911 u128 128),Z3950⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3973,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z1011 82),(R (R Z2005 u111 111) u119 119),Z3004⟩,⟨⟨Z341,(R Z4047 u91 91),Z341,Z341⟩,Z1232,(R u98 Z2158 98),Z3337⟩,⟨⟨Z542,Z4129,Z542,Z542⟩,(R (R Z1473 u31 31) u61 61),Z2357,Z3680⟩,⟨(R u80 Z752 80),Z1789,(R (R Z2721 u55 55) u61 61),Z3896⟩⟩,⟨⟨⟨Z146,Z3994,Z146,Z146⟩,(R u18 Z1087 18),Z2041,Z3071⟩,⟨⟨(R Z378 u16 16),Z4064,(R Z378 u16 16),(R Z378 u16 16)⟩,(R u18 Z1297 18),(R (R Z2221 u111 111) u123 123),Z3451⟩,⟨⟨(R u80 Z603 80),Z4146,(R u80 Z603 80),(R u80 Z603 80)⟩,Z1527,Z2435,Z3758⟩,⟨(R u80 Z817 80),(R u98 Z1828 98),Z2762,Z3917⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4013,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1167,Z2061,(R u127 (R u125 Z3152 125) 127)⟩,⟨⟨(R u65 Z434 65),Z4091,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1337,Z2256,Z3521⟩,⟨⟨Z634,Z4162,Z634,Z634⟩,(R (R Z1628 u31 31) u64 64),(R u34 (R u18 Z2551 18) 34),Z3806⟩,⟨(R u82 (R u65 Z862 65) 82),Z1882,(R (R Z2880 u55 55) u64 64),Z3935⟩⟩,⟨⟨⟨Z300,(R Z4030 u23 23),Z300,Z300⟩,Z1211,Z2106,(R u125 Z3208 125)⟩,⟨⟨Z492,Z4113,Z492,Z492⟩,Z1413,(R Z2301 u61 61),Z3615⟩,⟨Z667,(R u34 (R Z1729 u2 2) 34),(R (R Z2645 u119 119) u123 123),Z3850⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1937 98),(R u59 Z2916 59),Z3955⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3977,(R u1 Z99 1),(R u1 Z99 1)⟩,(R Z1046 u23 23),Z2011,Z3017⟩,⟨⟨Z345,Z4051,Z345,Z345⟩,Z1236,Z2166,Z3359⟩,⟨⟨Z551,Z4133,Z551,Z551⟩,Z1500,Z2364,Z3697⟩,⟨(R u80 Z805 80),(R Z1794 u97 97),(R u125 Z2731 125),(R Z3901 u91 91)⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3998,(R Z188 u66 66),(R Z188 u66 66)⟩,(R u82 Z1103 82),Z2045,(R u59 Z3079 59)⟩,⟨⟨(R u80 Z399 80),Z4069,(R u80 Z399 80),(R u80 Z399 80)⟩,(R u18 Z1306 18),Z2230,Z3460⟩,⟨⟨Z618,Z4150,Z618,Z618⟩,Z1538,(R (R (R Z2460 u16 16) u47 47) u64 64),Z3763⟩,⟨(R u80 Z821 80),(R u98 Z1839 98),Z2781,Z3921⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z4017 u23 23) u91 91),(R u65 Z239 65),(R u65 Z239 65)⟩,(R (R Z1179 u95 95) u119 119),Z2070,(R u127 (R u125 Z3162 125) 127)⟩,⟨⟨(R u65 Z446 65),Z4099,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u59 Z1357 59),Z2261,Z3560⟩,⟨⟨Z645,Z4166,Z645,Z645⟩,(R (R Z1632 u16 16) u64 64),(R u98 (R u82 Z2577 82) 98),Z3817⟩,⟨(R u18 Z887 18),Z1894,Z2897,Z3939⟩⟩,⟨⟨⟨Z307,(R Z4034 u91 91),Z307,Z307⟩,Z1215,(R u34 Z2119 34),Z3221⟩,⟨⟨Z512,Z4117,Z512,Z512⟩,Z1438,(R Z2324 u111 111),Z3619⟩,⟨Z671,(R u98 Z1739 98),Z2678,Z3858⟩,⟨(R Z964 u91 91),(R u98 Z1944 98),(R u125 Z2944 125),Z3959⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z3964 u91 91),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u18 Z983 18),Z1962,Z2966⟩,⟨⟨Z328,(R Z4040 u91 91),Z328,Z328⟩,Z1223,(R u34 Z2134 34),Z3319⟩,⟨⟨Z522,Z4122,Z522,Z522⟩,(R Z1444 u91 91),Z2333,Z3637⟩,⟨(R Z695 u16 16),Z1753,Z2690,Z3874⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3982 u23 23),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1064,Z2020,(R u63 (R u59 Z3029 59) 63)⟩,⟨⟨Z350,Z4057,Z350,Z350⟩,Z1271,(R u59 Z2186 59),Z3399⟩,⟨⟨Z565,Z4138,Z565,Z565⟩,Z1507,Z2374,Z3733⟩,⟨(R u80 Z810 80),(R u34 Z1810 34),(R u125 Z2744 125),Z3908⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4006,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1114 82),Z2053,Z3112⟩,⟨⟨(R u1 Z414 1),Z4076,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u82 Z1323 82),Z2242,Z3467⟩,⟨⟨Z625,Z4155,Z625,Z625⟩,Z1546,(R (R Z2482 u111 111) u128 128),Z3773⟩,⟨(R u80 Z826 80),Z1860,Z2795,Z3928⟩⟩,⟨⟨⟨Z275,(R Z4023 u23 23),Z275,Z275⟩,Z1197,Z2091,(R u125 Z3175 125)⟩,⟨⟨Z455,Z4106,Z455,Z455⟩,Z1400,Z2275,Z3589⟩,⟨Z652,(R (R Z1654 u95 95) u128 128),(R u59 Z2602 59),Z3829⟩,⟨(R u82 Z903 82),Z1905,(R (R Z2907 u119 119) u128 128),Z3945⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3970,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1000 82),(R (R Z1984 u47 47) u55 55),Z2994⟩,⟨⟨Z334,(R Z4044 u91 91),Z334,Z334⟩,Z1228,(R u98 Z2151 98),Z3327⟩,⟨⟨Z530,Z4126,Z530,Z530⟩,(R (R Z1469 u31 31) u61 61),Z2345,Z3644⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),Z1778,Z2699,Z3879⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3986,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1074,Z2031,(R u63 (R u59 Z3036 59) 63)⟩,⟨⟨Z369,Z4061,Z369,Z369⟩,Z1288,Z2211,Z3434⟩,⟨⟨(R Z588 u16 16),Z4142,(R Z588 u16 16),(R Z588 u16 16)⟩,Z1516,Z2378,Z3741⟩,⟨(R u80 Z814 80),(R u34 Z1815 34),Z2753,Z3914⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4010,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1156,Z2057,(R (R Z3120 u123 123) u128 128)⟩,⟨⟨(R u1 Z424 1),Z4081,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u82 Z1331 82),Z2253,Z3493⟩,⟨⟨Z631,Z4159,Z631,Z631⟩,Z1551,(R Z2537 u97 97),Z3800⟩,⟨(R u18 (R u1 Z838 1) 18),Z1877,Z2804,Z3932⟩⟩,⟨⟨⟨Z293,(R Z4027 u23 23),Z293,Z293⟩,Z1201,Z2100,(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z472,Z4110,Z472,Z472⟩,Z1407,(R (R Z2297 u47 47) u61 61),Z3604⟩,⟨Z657,(R u34 (R u1 Z1669 1) 34),Z2636,Z3847⟩,⟨(R u82 Z910 82),(R u34 Z1922 34),Z2912,Z3951⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3974,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1023,(R (R Z2008 u111 111) u119 119),Z3007⟩,⟨⟨Z342,(R Z4048 u91 91),Z342,Z342⟩,Z1233,(R u98 Z2160 98),Z3339⟩,⟨⟨Z543,Z4130,Z543,Z543⟩,(R u125 Z1482 125),Z2358,Z3682⟩,⟨(R u80 Z755 80),Z1790,(R (R Z2722 u55 55) u61 61),Z3897⟩⟩,⟨⟨⟨Z158,Z3995,Z158,Z158⟩,(R u18 Z1089 18),Z2042,(R u59 Z3073 59)⟩,⟨⟨(R u80 Z384 80),Z4065,(R u80 Z384 80),(R u80 Z384 80)⟩,(R u18 Z1299 18),(R (R Z2222 u111 111) u123 123),Z3452⟩,⟨⟨(R u80 Z608 80),Z4147,(R u80 Z608 80),(R u80 Z608 80)⟩,Z1528,(R (R Z2456 u47 47) u64 64),Z3759⟩,⟨(R u80 Z818 80),(R u98 Z1829 98),Z2767,Z3918⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4014,(R u65 Z233 65),(R u65 Z233 65)⟩,(R Z1176 u95 95),Z2062,(R u127 (R u125 Z3153 125) 127)⟩,⟨⟨(R u65 Z437 65),Z4093,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u59 Z1345 59),Z2257,Z3524⟩,⟨⟨Z637,Z4163,Z637,Z637⟩,(R (R (R Z1629 u16 16) u31 31) u64 64),(R u34 (R u18 Z2557 18) 34),Z3808⟩,⟨(R u82 (R u65 Z864 65) 82),Z1886,(R (R Z2881 u55 55) u64 64),Z3936⟩⟩,⟨⟨⟨Z302,(R Z4031 u23 23),Z302,Z302⟩,Z1212,(R Z2112 u97 97),(R u125 Z3209 125)⟩,⟨⟨(R Z507 u66 66),Z4114,(R Z507 u66 66),(R Z507 u66 66)⟩,Z1418,(R (R Z2302 u47 47) u61 61),Z3616⟩,⟨Z668,(R u98 Z1735 98),(R (R Z2646 u119 119) u123 123),Z3852⟩,⟨Z917,(R u98 Z1938 98),Z2922,Z3956⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3978,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1051,Z2013,(R u63 (R u59 Z3019 59) 63)⟩,⟨⟨Z346,Z4053,Z346,Z346⟩,Z1247,Z2170,Z3378⟩,⟨⟨Z556,Z4134,Z556,Z556⟩,Z1501,Z2367,Z3703⟩,⟨(R u80 Z806 80),(R Z1795 u97 97),Z2733,Z3902⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3999,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z1107 82),Z2046,(R u59 Z3081 59)⟩,⟨⟨Z402,Z4070,Z402,Z402⟩,Z1311,Z2235,Z3462⟩,⟨⟨Z619,Z4151,Z619,Z619⟩,Z1539,Z2472,Z3764⟩,⟨(R u80 Z822 80),(R u98 Z1840 98),Z2782,(R Z3922 u23 23)⟩⟩,⟨⟨⟨Z244,(R Z4018 u23 23),Z244,Z244⟩,(R (R Z1180 u95 95) u119 119),Z2076,(R u127 (R u125 Z3163 125) 127)⟩,⟨⟨(R u65 Z447 65),Z4101,(R u65 Z447 65),(R u65 Z447 65)⟩,(R Z1362 u31 31),Z2265,Z3561⟩,⟨⟨Z646,Z4167,Z646,Z646⟩,Z1643,(R u98 (R u82 Z2583 82) 98),Z3823⟩,⟨(R u18 Z890 18),(R Z1899 u97 97),Z2898,Z3940⟩⟩,⟨⟨⟨Z309,(R Z4035 u91 91),Z309,Z309⟩,Z1216,(R u34 Z2125 34),Z3222⟩,⟨⟨Z513,Z4118,Z513,Z513⟩,Z1439,Z2329,Z3620⟩,⟨Z677,(R u98 Z1740 98),Z2679,Z3861⟩,⟨(R Z967 u91 91),(R u98 Z1948 98),Z2946,Z3960⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3965,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u18 Z985 18),(R (R Z1979 u47 47) u55 55),Z2972⟩,⟨⟨Z329,(R Z4041 u91 91),Z329,Z329⟩,Z1224,(R u34 Z2137 34),Z3321⟩,⟨⟨Z524,Z4123,Z524,Z524⟩,(R Z1445 u91 91),Z2339,Z3639⟩,⟨Z722,Z1765,Z2691,Z3875⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z3983 u91 91),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1065,Z2021,(R u63 (R u59 Z3030 59) 63)⟩,⟨⟨Z351,Z4058,Z351,Z351⟩,(R Z1282 u91 91),Z2198,Z3405⟩,⟨⟨Z568,Z4139,Z568,Z568⟩,Z1510,Z2375,Z3735⟩,⟨(R u80 Z811 80),(R u34 Z1811 34),Z2745,Z3909⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4007,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1115 82),Z2054,Z3117⟩,⟨⟨(R u1 Z420 1),Z4077,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u82 Z1325 82),Z2247,Z3488⟩,⟨⟨Z626,Z4156,Z626,Z626⟩,Z1547,Z2488,Z3793⟩,⟨(R u80 Z828 80),Z1866,Z2799,Z3929⟩⟩,⟨⟨⟨Z282,(R Z4024 u23 23),Z282,Z282⟩,Z1198,Z2093,Z3177⟩,⟨⟨Z459,Z4107,Z459,Z459⟩,Z1401,Z2276,Z3591⟩,⟨Z653,(R u34 (R u1 Z1663 1) 34),Z2623,Z3830⟩,⟨(R u82 Z906 82),(R u34 Z1910 34),(R (R Z2909 u119 119) u128 128),Z3946⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3971,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z1007 82),Z1988,Z2995⟩,⟨⟨Z336,(R Z4045 u91 91),Z336,Z336⟩,Z1229,(R u98 Z2154 98),Z3328⟩,⟨⟨Z531,Z4127,Z531,Z531⟩,(R (R Z1470 u31 31) u61 61),Z2354,Z3651⟩,⟨(R (R (R Z749 u16 16) u31 31) u47 47),Z1780,Z2700,Z3881⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3988,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z1077 18),Z2039,(R u63 (R u59 Z3037 59) 63)⟩,⟨⟨(R Z375 u16 16),Z4062,(R Z375 u16 16),(R Z375 u16 16)⟩,(R u18 Z1290 18),(R (R Z2217 u111 111) u123 123),Z3439⟩,⟨⟨(R Z590 u16 16),Z4144,(R Z590 u16 16),(R Z590 u16 16)⟩,Z1519,Z2379,Z3745⟩,⟨(R u80 Z815 80),(R u98 Z1826 98),Z2755,Z3915⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4011,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1158,Z2059,(R (R Z3122 u123 123) u128 128)⟩,⟨⟨(R u1 Z426 1),Z4083,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u82 Z1332 82),Z2254,Z3495⟩,⟨⟨Z632,Z4160,Z632,Z632⟩,Z1606,(R Z2538 u97 97),Z3801⟩,⟨(R u18 (R u1 Z840 1) 18),Z1880,Z2805,Z3933⟩⟩,⟨⟨⟨(R Z294 u66 66),(R Z4028 u23 23),(R Z294 u66 66),(R Z294 u66 66)⟩,Z1202,Z2102,(R (R Z3201 u61 61) u64 64)⟩,⟨⟨(R Z484 u2 2),Z4111,(R Z484 u2 2),(R Z484 u2 2)⟩,Z1411,(R (R Z2299 u47 47) u61 61),Z3613⟩,⟨Z658,(R u34 Z1719 34),(R (R Z2641 u119 119) u123 123),Z3848⟩,⟨(R u82 Z912 82),(R u98 Z1932 98),(R u59 Z2914 59),Z3952⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3975,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1032,(R (R Z2009 u111 111) u119 119),Z3015⟩,⟨⟨Z343,(R Z4049 u91 91),Z343,Z343⟩,Z1234,(R u98 Z2161 98),Z3341⟩,⟨⟨Z545,Z4131,Z545,Z545⟩,(R u125 Z1493 125),Z2359,Z3684⟩,⟨(R (R Z776 u95 95) u111 111),Z1791,(R (R Z2724 u55 55) u61 61),Z3899⟩⟩,⟨⟨⟨Z159,Z3996,Z159,Z159⟩,(R u18 Z1094 18),Z2043,(R u59 Z3074 59)⟩,⟨⟨(R u80 Z387 80),Z4067,(R u80 Z387 80),(R u80 Z387 80)⟩,(R u18 Z1303 18),Z2223,Z3456⟩,⟨⟨(R u80 Z610 80),Z4148,(R u80 Z610 80),(R u80 Z610 80)⟩,Z1532,(R (R (R Z2458 u16 16) u47 47) u64 64),Z3761⟩,⟨(R u80 Z819 80),(R u98 Z1836 98),Z2778,Z3919⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4015,(R u65 Z237 65),(R u65 Z237 65)⟩,(R (R Z1177 u95 95) u119 119),Z2063,(R u127 (R u125 Z3154 125) 127)⟩,⟨⟨(R u65 Z441 65),Z4095,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u59 Z1350 59),Z2258,Z3553⟩,⟨⟨Z638,Z4164,Z638,Z638⟩,(R (R (R Z1630 u16 16) u31 31) u64 64),(R u34 (R u18 Z2560 18) 34),Z3809⟩,⟨(R u82 (R u65 Z866 65) 82),Z1892,(R (R Z2883 u55 55) u64 64),Z3937⟩⟩,⟨⟨⟨Z304,(R Z4032 u23 23),Z304,Z304⟩,Z1213,(R Z2115 u97 97),(R u125 Z3211 125)⟩,⟨⟨(R Z509 u66 66),Z4115,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1433,Z2307,Z3617⟩,⟨Z669,(R u98 Z1736 98),Z2647,Z3854⟩,⟨Z950,(R u98 Z1942 98),(R u59 Z2928 59),Z3957⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3979,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1052,Z2016,(R u63 (R u59 Z3023 59) 63)⟩,⟨⟨Z347,Z4054,Z347,Z347⟩,Z1254,(R u59 Z2173 59),Z3380⟩,⟨⟨(R Z559 u91 91),Z4135,(R Z559 u91 91),(R Z559 u91 91)⟩,Z1502,Z2368,Z3704⟩,⟨(R u80 Z807 80),(R Z1796 u97 97),(R u125 Z2735 125),Z3903⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4000,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z1108 82),Z2047,Z3091⟩,⟨⟨Z406,Z4073,Z406,Z406⟩,(R u82 Z1316 82),Z2236,Z3463⟩,⟨⟨Z620,Z4152,Z620,Z620⟩,Z1540,(R u80 Z2474 80),Z3765⟩,⟨(R u80 Z823 80),Z1850,Z2783,(R Z3923 u91 91)⟩⟩,⟨⟨⟨Z247,(R Z4019 u23 23),Z247,Z247⟩,(R (R Z1181 u95 95) u119 119),Z2077,(R u127 (R u125 Z3164 125) 127)⟩,⟨⟨(R u65 Z449 65),Z4103,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1394,Z2266,Z3568⟩,⟨Z648,(R u80 Z1644 80),(R u98 (R u82 Z2586 82) 98),Z3826⟩,⟨(R u18 (R Z900 u2 2) 18),(R Z1901 u97 97),Z2901,Z3942⟩⟩,⟨⟨⟨Z315,(R Z4036 u91 91),Z315,Z315⟩,Z1217,(R u34 Z2126 34),(R Z3229 u128 128)⟩,⟨⟨Z517,Z4119,Z517,Z517⟩,Z1440,Z2330,Z3632⟩,⟨Z681,(R u98 Z1742 98),Z2680,Z3866⟩,⟨(R Z969 u91 91),(R u98 Z1949 98),(R u125 Z2955 125),Z3961⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3966,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z997 82),(R (R Z1982 u47 47) u55 55),Z2989⟩,⟨⟨Z330,(R Z4042 u91 91),Z330,Z330⟩,Z1226,(R u98 Z2145 98),Z3323⟩,⟨⟨Z525,Z4124,Z525,Z525⟩,Z1447,Z2341,Z3641⟩,⟨Z724,Z1770,Z2696,Z3877⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3984 u91 91),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1071,Z2025,(R u63 (R u59 Z3031 59) 63)⟩,⟨⟨Z353,Z4059,Z353,Z353⟩,(R Z1285 u91 91),Z2200,Z3420⟩,⟨⟨Z575,Z4140,Z575,Z575⟩,Z1513,Z2376,Z3738⟩,⟨(R u80 Z812 80),(R u34 Z1813 34),(R u125 Z2746 125),Z3912⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4008,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1120 82),Z2055,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨(R u1 Z421 1),Z4078,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u82 Z1328 82),Z2250,Z3489⟩,⟨⟨Z628,Z4157,Z628,Z628⟩,Z1549,Z2512,Z3794⟩,⟨(R u80 Z829 80),Z1867,Z2801,Z3930⟩⟩,⟨⟨⟨Z288,(R Z4025 u23 23),Z288,Z288⟩,Z1199,Z2094,(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z460,Z4108,Z460,Z460⟩,Z1404,Z2285,Z3595⟩,⟨Z654,(R u34 (R u1 Z1666 1) 34),Z2624,Z3831⟩,⟨(R u82 Z907 82),(R u34 Z1911 34),(R (R Z2910 u119 119) u128 128),Z3949⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3972,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1009 82),Z1991,Z3003⟩,⟨⟨Z340,(R Z4046 u91 91),Z340,Z340⟩,Z1231,(R u98 Z2157 98),Z3335⟩,⟨⟨Z536,Z4128,Z536,Z536⟩,(R (R Z1471 u31 31) u61 61),Z2356,Z3661⟩,⟨(R u80 Z751 80),Z1781,Z2710,Z3895⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3993,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z1081 18),Z2040,(R u59 Z3042 59)⟩,⟨⟨(R Z377 u16 16),Z4063,(R Z377 u16 16),(R Z377 u16 16)⟩,(R u18 Z1296 18),(R (R Z2219 u111 111) u123 123),Z3445⟩,⟨⟨(R u80 Z597 80),Z4145,(R u80 Z597 80),(R u80 Z597 80)⟩,Z1525,Z2380,Z3756⟩,⟨(R u80 Z816 80),(R u98 Z1827 98),Z2761,Z3916⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4012,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1161,Z2060,(R u127 (R u125 Z3151 125) 127)⟩,⟨⟨Z429,Z4085,Z429,Z429⟩,(R u82 Z1334 82),Z2255,Z3496⟩,⟨⟨Z633,Z4161,Z633,Z633⟩,(R (R Z1627 u16 16) u31 31),(R Z2539 u97 97),Z3803⟩,⟨(R u82 (R u65 Z859 65) 82),Z1881,Z2859,Z3934⟩⟩,⟨⟨⟨(R Z299 u66 66),(R Z4029 u23 23),(R Z299 u66 66),(R Z299 u66 66)⟩,Z1210,Z2103,(R Z3202 u61 61)⟩,⟨⟨Z491,Z4112,Z491,Z491⟩,Z1412,(R (R Z2300 u47 47) u61 61),Z3614⟩,⟨Z659,(R u34 Z1720 34),(R (R Z2642 u119 119) u123 123),Z3849⟩,⟨(R u82 Z914 82),(R u98 Z1936 98),(R u59 Z2915 59),Z3954⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3976,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1043,(R (R Z2010 u111 111) u119 119),Z3016⟩,⟨⟨Z344,Z4050,Z344,Z344⟩,Z1235,(R u98 Z2163 98),Z3343⟩,⟨⟨Z547,Z4132,Z547,Z547⟩,(R Z1494 u95 95),Z2362,Z3688⟩,⟨(R u80 Z804 80),Z1792,(R (R Z2726 u55 55) u61 61),(R Z3900 u23 23)⟩⟩,⟨⟨⟨(R Z164 u2 2),Z3997,(R Z164 u2 2),(R Z164 u2 2)⟩,(R u18 Z1095 18),Z2044,(R u59 Z3075 59)⟩,⟨⟨(R u80 Z388 80),Z4068,(R u80 Z388 80),(R u80 Z388 80)⟩,(R u18 Z1305 18),Z2229,Z3458⟩,⟨⟨Z615,Z4149,Z615,Z615⟩,Z1534,(R (R (R Z2459 u16 16) u47 47) u64 64),Z3762⟩,⟨(R u80 Z820 80),(R u98 Z1837 98),Z2779,Z3920⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4016,(R u65 Z238 65),(R u65 Z238 65)⟩,(R Z1178 u119 119),Z2064,(R u127 (R u125 Z3161 125) 127)⟩,⟨⟨(R u65 Z443 65),Z4097,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u59 Z1351 59),Z2259,Z3559⟩,⟨⟨Z639,Z4165,Z639,Z639⟩,(R (R (R Z1631 u16 16) u31 31) u64 64),(R u34 (R u18 Z2561 18) 34),Z3813⟩,⟨(R u18 Z886 18),Z1893,(R (R Z2884 u55 55) u64 64),Z3938⟩⟩,⟨⟨⟨Z305,(R Z4033 u23 23),Z305,Z305⟩,Z1214,(R Z2116 u97 97),(R u125 Z3212 125)⟩,⟨⟨(R Z510 u66 66),Z4116,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1436,(R u125 Z2322 125),Z3618⟩,⟨Z670,(R u98 Z1737 98),Z2671,Z3857⟩,⟨Z962,(R u98 Z1943 98),(R u125 Z2943 125),Z3958⟩⟩⟩,⟨⟨⟨⟨Z113,Z3980,Z113,Z113⟩,Z1053,Z2018,(R u63 (R u59 Z3024 59) 63)⟩,⟨⟨Z348,Z4055,Z348,Z348⟩,Z1259,(R u59 Z2180 59),Z3385⟩,⟨⟨(R Z562 u91 91),Z4136,(R Z562 u91 91),(R Z562 u91 91)⟩,Z1503,Z2369,Z3706⟩,⟨(R u80 Z808 80),(R u34 Z1801 34),Z2736,Z3906⟩⟩,⟨⟨⟨Z194,Z4004,Z194,Z194⟩,(R u82 Z1109 82),Z2051,(R Z3097 u64 64)⟩,⟨⟨(R u1 Z408 1),Z4074,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u82 Z1319 82),Z2240,Z3464⟩,⟨⟨Z621,Z4153,Z621,Z621⟩,Z1541,(R u80 Z2476 80),Z3767⟩,⟨(R u80 Z824 80),Z1852,Z2793,Z3924⟩⟩,⟨⟨⟨(R Z270 u2 2),(R Z4020 u23 23),(R Z270 u2 2),(R Z270 u2 2)⟩,Z1182,Z2083,(R u127 (R u125 Z3165 125) 127)⟩,⟨⟨(R u65 Z450 65),Z4104,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1395,Z2268,Z3572⟩,⟨Z650,(R u80 Z1646 80),(R u98 (R u82 Z2587 82) 98),Z3827⟩,⟨(R u82 Z901 82),(R Z1903 u97 97),Z2904,(R Z3943 u23 23)⟩⟩,⟨⟨⟨Z318,(R Z4038 u91 91),Z318,Z318⟩,Z1218,(R u34 Z2128 34),Z3317⟩,⟨⟨Z518,Z4120,Z518,Z518⟩,(R Z1441 u91 91),Z2331,Z3633⟩,⟨(R Z692 u16 16),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2681,Z3868⟩,⟨Z970,Z1955,(R Z2962 u123 123),Z3962⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
