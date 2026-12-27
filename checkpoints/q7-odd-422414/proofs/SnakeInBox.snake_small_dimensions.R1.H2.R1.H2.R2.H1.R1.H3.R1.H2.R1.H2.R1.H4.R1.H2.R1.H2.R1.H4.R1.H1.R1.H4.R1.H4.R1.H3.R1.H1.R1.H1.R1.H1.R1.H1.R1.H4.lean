import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s1872411 : Store4 := (node (node (node (node (node (lf 1138823) (lf 16443220149) (lf 958565) (lf 131953610063926)) (node (lf 12013756563) (lf 532539) (lf 62129655578704) (lf 16107044954)) (node (lf 35736342749209) (lf 1679437) (lf 139104597278908) (lf 35736342749209)) (node (lf 129205167038635) (lf 53332287348761) (lf 11677319198) (lf 129205167038635))) (node (node (lf 11208417415) (lf 106115288719541) (lf 66528037642343) (lf 133053390143546)) (node (lf 118209782145171) (lf 869298094524989600) (lf 134706483585203) (lf 16913309820)) (node (lf 123708011454621) (lf 1712209) (lf 95667175669776) (lf 123708011454621)) (node (lf 97318524510375) (lf 136903762026649) (lf 16643981342) (lf 97318524510375))) (node (node (lf 13624369291) (lf 9150449853405299277976) (lf 15906726059) (lf 14362894422)) (node (lf 7969822190145161576596) (lf 1876173) (lf 139104664576181) (lf 7969822190145161576596)) (node (lf 1417385) (lf 8855446076609906966672) (lf 10939990040) (lf 1417385)) (node (lf 97318524493969) (lf 139103322218709) (lf 15704809578) (lf 97318524493969))) (node (node (lf 113811198697607) (lf 106115557187757) (lf 9298240007368016167116) (lf 128656685744206)) (node (lf 121506572230797) (lf 14027399367) (lf 136905641107641) (lf 121506572230797)) (node (lf 8486285992611741450374) (lf 16443482325) (lf 95667980976156) (lf 8486285992611741450374)) (node (lf 133603213615283) (lf 53332220182560) (lf 126455514972206) (lf 133603213615283)))) (node (node (node (lf 1204363) (lf 101717107957911) (lf 2007269) (lf 105565599039546)) (node (lf 954862087250813074) (lf 483383) (lf 16175177937) (lf 15369764960)) (node (lf 53330676293663) (lf 14832771277) (lf 3309861) (lf 53330676293663)) (node (lf 8633859947400709554314) (lf 66526963769369) (lf 548894) (lf 8633859947400709554314))) (node (node (lf 110510650499207) (lf 106115288719513) (lf 136905372803273) (lf 113262583201856)) (node (lf 963870386017198226) (lf 106115221553312) (lf 134156727763122) (lf 136354877866086)) (node (lf 123708011454609) (lf 62127843434513) (lf 13087408144) (lf 123708011454609)) (node (lf 11745452175) (lf 9150562459341049888920) (lf 12215148598) (lf 11745452175))) (node (node (lf 95117487743115) (lf 103916399583387) (lf 1941613) (lf 15436636262)) (node (lf 1269787) (lf 56630687948871) (lf 139104664330421) (lf 1269787)) (node (lf 1876141) (lf 63228026216531) (lf 105563317338136) (lf 1876141)) (node (lf 106114751766673) (lf 139103322218653) (lf 16912449571) (lf 106114751766673))) (node (node (lf 927837190414786694) (lf 139100906021045) (lf 1974507) (lf 138552290541646)) (node (lf 6936696433977169445004) (lf 14564335817) (lf 136904768684216) (lf 6936696433977169445004)) (node (lf 11342766217) (lf 48384350765078) (lf 13087506460) (lf 11342766217)) (node (lf 133603213598867) (lf 123709622460577) (lf 136351119769646) (lf 133603213598867)))) (node (node (node (lf 1597587) (lf 101167352135846) (lf 56631426072614) (lf 117660227125306)) (node (lf 47830836387863) (lf 450591) (lf 1085497268139327664) (lf 133055940280416)) (node (lf 53330676293661) (lf 8707854109071898132620) (lf 3342661) (lf 53330676293661)) (node (lf 12684992683) (lf 119311441764505) (lf 737310) (lf 12684992683))) (node (node (lf 900812294652502150) (lf 136901614297241) (lf 9150634525732254580904) (lf 15369502784)) (node (lf 119307280507029) (lf 1859779) (lf 68727597867123) (lf 136355146301546)) (node (lf 1368227) (lf 123709085573325) (lf 126453501706256) (lf 1368227)) (node (lf 62126769446959) (lf 50583642390554) (lf 1597603) (lf 62126769446959))) (node (node (lf 25840603766799) (lf 103366643826842) (lf 139104396091627) (lf 16241942642)) (node (lf 102814874558603) (lf 118210990497927) (lf 9298276040562678857908) (lf 102814874558603)) (node (lf 100617059377319) (lf 1089987672217763986) (lf 123155503644696) (lf 100617059377319)) (node (lf 132504104607913) (lf 1008927826794610844) (lf 105564793733166) (lf 132504104607913))) (node (node (lf 6493974569610265067656) (lf 106115557138589) (lf 1925351) (lf 131955757547606)) (node (lf 2080595991) (lf 14564270217) (lf 68727262249020) (lf 2080595991)) (node (lf 12416524425) (lf 119311441649815) (lf 123155772080156) (lf 12416524425)) (node (lf 12416622771) (lf 123709555343520) (lf 13087719478) (lf 12416622771)))) (node (node (node (lf 11208302727) (lf 1515577) (lf 15504007367) (lf 15369453626)) (node (lf 118207768879251) (lf 106115557171377) (lf 63779392602162) (lf 15705350250)) (node (lf 88521223381137) (lf 43985767284750) (lf 83572547584016) (lf 88521223381137)) (node (lf 15906250925) (lf 136903762043081) (lf 15435874334) (lf 15906250925))) (node (node (lf 10403045515) (lf 136902151184553) (lf 59380809154602) (lf 133053792796736)) (node (lf 119309428007063) (lf 1745091) (lf 139104933028083) (lf 138554572243056)) (node (lf 10773348927599370633250) (lf 123709085556881) (lf 136349106503696) (lf 10773348927599370633250)) (node (lf 106114751783085) (lf 53332555816989) (lf 15033720928) (lf 106114751783085))) (node (node (lf 96216999387275) (lf 68723570860061) (lf 139104127639725) (lf 117661569302606)) (node (lf 1286173) (lf 8486466157489772093634) (lf 66528238829624) (lf 1286173)) (node (lf 100617059360903) (lf 14295916693) (lf 131951596797976) (lf 100617059360903)) (node (lf 102816619602099) (lf 1843297) (lf 117659421818926) (lf 102816619602099))) (node (node (lf 12013707411) (lf 139101174472861) (lf 1892527) (lf 15033172058)) (node (lf 18144022470673) (lf 58829979639883) (lf 139104664527037) (lf 18144022470673)) (node (lf 1400875) (lf 118761685827734) (lf 133051376877596) (lf 1400875)) (node (lf 12685090997) (lf 8634112179769926238370) (lf 123157516910646) (lf 12685090997))))) (node (node (node (node (lf 1204359) (lf 9002857885867424759956) (lf 1876195) (lf 133053121708086)) (node (lf 14161240211) (lf 532535) (lf 62129655578672) (lf 16241279066)) (node (lf 53328528793625) (lf 14027432139) (lf 139104060407996) (lf 53328528793625)) (node (lf 102816082649227) (lf 66526426882073) (lf 12214255646) (lf 102816082649227))) (node (node (lf 13355901063) (lf 101717107974297) (lf 136905372803303) (lf 136351925076026)) (node (lf 118209782145159) (lf 106115490054320) (lf 133605898215603) (lf 128658296356966)) (node (lf 106113677861009) (lf 44535523123217) (lf 100065222246416) (lf 106113677861009)) (node (lf 11879702699) (lf 136904298930377) (lf 16912449566) (lf 11879702699))) (node (node (lf 13624500363) (lf 1531963) (lf 130307900334251) (lf 1597530)) (node (lf 7969822186296669536392) (lf 1026937276964864194) (lf 139104933028053) (lf 7969822186296669536392)) (node (lf 1482921) (lf 8855446076609906933904) (lf 95667712540696) (lf 1482921)) (node (lf 132503030849705) (lf 123709890928797) (lf 16107462768) (lf 132503030849705))) (node (node (lf 783705509597364358) (lf 106115557187741) (lf 9298240007368016167084) (lf 131955220676686)) (node (lf 121508719730843) (lf 14564270279) (lf 136905574121688) (lf 121508719730843)) (node (lf 8486322021408760414342) (lf 16443416725) (lf 100066027552796) (lf 8486322021408760414342)) (node (lf 102816619585683) (lf 436899747296051232) (lf 128654538260526) (lf 102816619585683)))) (node (node (node (lf 1335435) (lf 101717107859607) (lf 57181517660230) (lf 12482797626)) (node (lf 954862087519248530) (lf 483375) (lf 16175145169) (lf 126458870415456)) (node (lf 35736342732825) (lf 15906513101) (lf 3326245) (lf 35736342732825)) (node (lf 8633913990596238000266) (lf 103971162662587912732344344) (lf 1597470) (lf 8633913990596238000266))) (node (node (lf 92919001391241) (lf 136902151184567) (lf 136905372803241) (lf 117660629778496)) (node (lf 963870386017198214) (lf 1630403) (lf 1099011914909499570) (lf 138553901154406)) (node (lf 864779649611399312) (lf 62127843418129) (lf 113259361976336) (lf 864779649611399312)) (node (lf 11745419407) (lf 9150593986187708924056) (lf 12482723875) (lf 11745419407))) (node (node (lf 918820095555379338) (lf 102816351084699) (lf 68727060930667) (lf 15704342595)) (node (lf 50029859676187) (lf 118211393167559) (lf 9298276040563618513076) (lf 50029859676187)) (node (lf 1876149) (lf 133605092925651) (lf 13087473688) (lf 1876149)) (node (lf 132504104607917) (lf 139103053717661) (lf 16912769148) (lf 132504104607917))) (node (node (lf 1187857) (lf 103916399599773) (lf 1974503) (lf 123159664394326)) (node (lf 8117414157133615939732) (lf 15638077641) (lf 1121530463204868280) (lf 8117414157133615939732)) (node (lf 15637749927) (lf 48384350666774) (lf 113260167282716) (lf 15637749927)) (node (lf 6863008549520194945170) (lf 123709823844560) (lf 138550143057966) (lf 6863008549520194945170)))) (node (node (node (lf 873787397950750854) (lf 101167352135830) (lf 128108608643271) (lf 12482986042)) (node (lf 47832447000599) (lf 385055) (lf 1990771) (lf 136354475212896)) (node (lf 53328528744465) (lf 1695823) (lf 3211609) (lf 53328528744465)) (node (lf 11611234445) (lf 123709622509769) (lf 15033171998) (lf 11611234445))) (node (node (lf 900812294652559497) (lf 106115288703129) (lf 1925227) (lf 126456722931776)) (node (lf 88520954929289) (lf 11953940565911115726914) (lf 66528306159701) (lf 138554169589866)) (node (lf 1400995) (lf 123709085573321) (lf 128652524994576) (lf 1400995)) (node (lf 62125695688721) (lf 50033282596890) (lf 13825761358) (lf 62125695688721))) (node (node (lf 43432789811215) (lf 103366643761306) (lf 132507057873101) (lf 16644595832)) (node (lf 85772310036618) (lf 127008023109831) (lf 2039929) (lf 85772310036618)) (node (lf 96218610196615) (lf 14564368595) (lf 15369175064) (lf 96218610196615)) (node (lf 132503030800529) (lf 1135030266232471708) (lf 11677491246) (lf 132503030800529))) (node (node (lf 7674638247921714299016) (lf 139101174472885) (lf 1925327) (lf 133055269191766)) (node (lf 144132232251097102) (lf 15638012041) (lf 68727262117948) (lf 144132232251097102)) (node (lf 15637881001) (lf 118761685926086) (lf 15369207836) (lf 15637881001)) (node (lf 12685058227) (lf 1013430876934635680) (lf 113261912113206) (lf 12685058227)))) (node (node (node (lf 10134610055) (lf 66524279136281) (lf 15504007335) (lf 126456320278586)) (node (lf 100615582834823) (lf 106115557171361) (lf 63228495937586) (lf 16108003440)) (node (lf 106113677893785) (lf 14027448519) (lf 85771570872336) (lf 106113677893785)) (node (lf 15906218125) (lf 119311441666201) (lf 15704342558) (lf 15906218125))) (node (node (lf 11476787339) (lf 136902151184537) (lf 58830449360938) (lf 136352327729216)) (node (lf 119307817394325) (lf 1679561) (lf 136905641320661) (lf 136355683172466)) (node (lf 1384611) (lf 132506252353737) (lf 138548129792016) (lf 1384611)) (node (lf 97318524526737) (lf 68725718605853) (lf 1876131) (lf 97318524526737))) (node (node (lf 96216999387271) (lf 68723839311901) (lf 139104396091565) (lf 13825163342)) (node (lf 88521223397517) (lf 7896134315035445444742) (lf 66527433523256) (lf 88521223397517)) (node (lf 127005875364007) (lf 14832836821) (lf 136349643374616) (lf 127005875364007)) (node (lf 100617462112403) (lf 53332488683600) (lf 11677679662) (lf 100617462112403))) (node (node (lf 10403111059) (lf 9298023808194401697964) (lf 1695919) (lf 1876058)) (node (lf 35736342749213) (lf 129206375243915) (lf 139104664395965) (lf 35736342749213)) (node (lf 102816082665643) (lf 118211594469526) (lf 136349911810076) (lf 102816082665643)) (node (lf 12416622741) (lf 8929260084949279064226) (lf 15369420854) (lf 12416622741))))) (node (node (node (node (lf 1335431) (lf 1499191) (lf 1908965) (lf 136351656640566)) (node (lf 14161436819) (lf 532527) (lf 62129655382064) (lf 16643981402)) (node (lf 35736342749201) (lf 14832738507) (lf 1139544861982818492) (lf 35736342749201)) (node (lf 129205167055019) (lf 66526963769429) (lf 12482723870) (lf 129205167055019))) (node (node (lf 13356032135) (lf 136901614297269) (lf 136904835915977) (lf 138550948364346)) (node (lf 819738705199775878) (lf 106115490054304) (lf 134156727894226) (lf 131956831289446)) (node (lf 123705863905425) (lf 62128917192783) (lf 102264245534736) (lf 123705863905425)) (node (lf 11879702695) (lf 136904298930329) (lf 11677319203) (lf 11879702695))) (node (node (lf 7453250302387237781643) (lf 103916399648939) (lf 15772442795) (lf 15033983072)) (node (lf 7969822190145161576584) (lf 1630279) (lf 139104933028021) (lf 7969822190145161576584)) (node (lf 1876137) (lf 8855446076609772716176) (lf 100065759117336) (lf 1876137)) (node (lf 106114751783057) (lf 139103322218701) (lf 16241680498) (lf 106114751783057))) (node (node (lf 927820697673220230) (lf 139101174472891) (lf 8855504637150434525356) (lf 133054732320846)) (node (lf 103914654638221) (lf 15638012103) (lf 136905574121656) (lf 103914654638221)) (node (lf 11879653543) (lf 1761367) (lf 102265050841116) (lf 11879653543)) (node (lf 133603213631667) (lf 123709890961569) (lf 131953073193006) (lf 133603213631667)))) (node (node (node (lf 1597579) (lf 100617327796375) (lf 57181517660198) (lf 13087752250)) (node (lf 1237015) (lf 483359) (lf 132507057856721) (lf 128657893703776)) (node (lf 53328528777241) (lf 15906611405) (lf 3195205) (lf 53328528777241)) (node (lf 1417261) (lf 123709622509781) (lf 13825064990) (lf 1417261))) (node (node (lf 900803498022609030) (lf 101717107875993) (lf 136904835670185) (lf 12885639232)) (node (lf 1253401) (lf 1663171) (lf 133605831098546) (lf 131957099724906)) (node (lf 1008894837687255184) (lf 62127843385361) (lf 9664413712) (lf 1008894837687255184)) (node (lf 792729753094504590) (lf 50583642456138) (lf 12483584058) (lf 792729753094504590))) (node (node (lf 918828891648401546) (lf 846779546229620890) (lf 68727060930637) (lf 15705071722)) (node (lf 50031738724379) (lf 113812943986823) (lf 9150688575524852891828) (lf 50031738724379)) (node (lf 1026919682631073954) (lf 133605092909203) (lf 113259898847256) (lf 1026919682631073954)) (node (lf 132503030833297) (lf 139103053652125) (lf 100067235512366) (lf 132503030833297))) (node (node (lf 88520417992845) (lf 139100906021037) (lf 1974479) (lf 15369683030)) (node (lf 8117414157133615939724) (lf 14027399305) (lf 2072701) (lf 8117414157133615939724)) (node (lf 12416589993) (lf 47834259308566) (lf 117658213859356) (lf 12416589993)) (node (lf 8929043885775664726162) (lf 123709823844512) (lf 102266795671606) (lf 8929043885775664726162)))) (node (node (node (lf 9597689991) (lf 101167352037526) (lf 15638257863) (lf 123157785346106)) (node (lf 47832447049751) (lf 1581121) (lf 63779392733266) (lf 138553498501216)) (node (lf 53330676293657) (lf 43985767317574) (lf 3318163) (lf 53330676293657)) (node (lf 15906218155) (lf 136904298930391) (lf 827422) (lf 15906218155))) (node (node (lf 10403029131) (lf 136902151184565) (lf 59380809351242) (lf 128655746220096)) (node (lf 101715631349911) (lf 1646787) (lf 66528306159669) (lf 133057014022256)) (node (lf 1466531) (lf 132506252353743) (lf 131951059927056) (lf 1466531)) (node (lf 62125695639569) (lf 1810525) (lf 14362632278) (lf 62125695639569))) (node (node (lf 43433863553039) (lf 102816283967642) (lf 132507057873069) (lf 16912449603)) (node (lf 102265051635858) (lf 118211393151111) (lf 66528238960728) (lf 102265051635858)) (node (lf 100616656707719) (lf 14832804051) (lf 126454038577176) (lf 100616656707719)) (node (lf 8855234388183685070992) (lf 1135030266232406172) (lf 13087653934) (lf 8855234388183685070992))) (node (node (lf 7674638256168252850316) (lf 106115557073053) (lf 1925295) (lf 136353804124246)) (node (lf 1318945) (lf 8560262142083443769480) (lf 68726725247036) (lf 1318945)) (node (lf 15637749897) (lf 118761685926038) (lf 128653330300956) (lf 15637749897)) (node (lf 12148170901) (lf 1859683) (lf 117659958689846) (lf 12148170901)))) (node (node (node (lf 11208351879) (lf 66524279119897) (lf 1044962122311188646) (lf 128655343566906)) (node (lf 118207768879239) (lf 106115557105825) (lf 134706483716307) (lf 16242221170)) (node (lf 106113677893777) (lf 14027448463) (lf 9663922192) (lf 106113677893777)) (node (lf 8707709976289488486540) (lf 136904298930389) (lf 16107044894) (lf 8707709976289488486540))) (node (node (lf 13624270987) (lf 7084382990303170461848) (lf 15906726115) (lf 138551351017536)) (node (lf 119309428007049) (lf 1745097) (lf 136905641320629) (lf 138554706460786)) (node (lf 1417379) (lf 123709085524113) (lf 85772107743256) (lf 1417379)) (node (lf 132503030849709) (lf 68725987057693) (lf 15436374118) (lf 132503030849709))) (node (node (lf 113811198713999) (lf 68723570810909) (lf 132507057627309) (lf 123159127523406)) (node (lf 103914654638235) (lf 8486430125394151096454) (lf 136905641238745) (lf 103914654638235)) (node (lf 127005875298439) (lf 16443449557) (lf 10469228572) (lf 127005875298439)) (node (lf 133602945179827) (lf 53332488683552) (lf 123156980039726) (lf 133602945179827))) (node (node (lf 12013723795) (lf 9298010295745849426076) (lf 1080992568866095278) (lf 15435874394)) (node (lf 53328528793629) (lf 927853687049044106) (lf 139104597410012) (lf 53328528793629)) (node (lf 96218878664843) (lf 1777753) (lf 138548935098396) (lf 96218878664843)) (node (lf 16443187381) (lf 8929278099347788546210) (lf 126456051843126) (lf 16443187381))))) (node (node (node (node (lf 1597575) (lf 101717107957927) (lf 1941733) (lf 138550679928886)) (node (lf 954848893111279762) (lf 532511) (lf 62129386946608) (lf 16912449626)) (node (lf 53328528793617) (lf 15906480331) (lf 3350935) (lf 53328528793617)) (node (lf 129205167022219) (lf 66526963769417) (lf 12885426206) (lf 129205167022219))) (node (node (lf 7305658333200028598407) (lf 106115288719529) (lf 136904835915945) (lf 13087801408)) (node (lf 963853893275631750) (lf 106115489988768) (lf 134156727894194) (lf 133056342933606)) (node (lf 123708011454617) (lf 53331750412305) (lf 105562780467216) (lf 123708011454617)) (node (lf 11745452199) (lf 136903761928345) (lf 11678277678) (lf 11745452199))) (node (node (lf 86321394720907) (lf 103916399648923) (lf 1062978719843958954) (lf 1876163)) (node (lf 7969822190145161560200) (lf 56630151028807) (lf 136905641074869) (lf 7969822190145161560200)) (node (lf 1482925) (lf 1728595) (lf 102264782405656) (lf 1482925)) (node (lf 132504104607919) (lf 123709890863261) (lf 16644333688) (lf 132504104607919))) (node (node (lf 927837190414786698) (lf 103916399665309) (lf 9298240007367613317292) (lf 136353267253326)) (node (lf 121508719763613) (lf 13490512009) (lf 136905573990584) (lf 121508719763613)) (node (lf 12416524455) (lf 48384350765126) (lf 105563585773596) (lf 12416524455)) (node (lf 133602945163411) (lf 123709890896033) (lf 133052584837166) (lf 133602945163411)))) (node (node (node (lf 1335443) (lf 828762948696850582) (lf 57181517430822) (lf 113262180548666)) (node (lf 30238650343447) (lf 450607) (lf 132507057660081) (lf 131956428636256)) (node (lf 53328528777233) (lf 14832738445) (lf 3293509) (lf 53328528777233)) (node (lf 11879686315) (lf 136903762043093) (lf 14362001438) (lf 11879686315))) (node (node (lf 900812294115631238) (lf 136901614297257) (lf 8855486620552901755048) (lf 123158187999296)) (node (lf 101715094462613) (lf 1728707) (lf 2007157) (lf 133056611369066)) (node (lf 1008911880453062808) (lf 62128917192721) (lf 123154966773776) (lf 1008911880453062808)) (node (lf 1450033) (lf 50583642456090) (lf 12886237248) (lf 1450033))) (node (node (lf 1171471) (lf 103366643826858) (lf 68727060930605) (lf 16107724912)) (node (lf 102814874558611) (lf 127008023060679) (lf 9298262528114529304756) (lf 102814874558611)) (node (lf 1368103) (lf 963886882651390098) (lf 117657945423896) (lf 1368103)) (node (lf 106114751733905) (lf 1135030266232471756) (lf 102266258800686) (lf 106114751733905))) (node (node (lf 114909770817679) (lf 139100906021021) (lf 1974447) (lf 126458199326806)) (node (lf 8117414155484147122316) (lf 15638143177) (lf 68727262249052) (lf 8117414155484147122316)) (node (lf 15637815465) (lf 119311441748119) (lf 10469720092) (lf 15637815465)) (node (lf 8929061900174174208146) (lf 123709823778976) (lf 105565330604086) (lf 8929061900174174208146)))) (node (node (node (lf 10134560903) (lf 100617260679318) (lf 15638257831) (lf 12483076154)) (node (lf 100615582834835) (lf 4362575905) (lf 63779392733234) (lf 15436914790)) (node (lf 53330676293649) (lf 43985767317518) (lf 3219847) (lf 53330676293649)) (node (lf 12685025453) (lf 123709622509721) (lf 1875998) (lf 12685025453))) (node (node (lf 11476770955) (lf 106115288604825) (lf 59380809351210) (lf 131954281152576)) (node (lf 119307817394327) (lf 1679555) (lf 68727597867093) (lf 136355548954736)) (node (lf 1859747) (lf 132506252353741) (lf 133050571571216) (lf 1859747)) (node (lf 62126769446929) (lf 68725987057755) (lf 1335386) (lf 62126769446929))) (node (node (lf 43433863667727) (lf 1548349) (lf 139104127639757) (lf 16913031292)) (node (lf 102265051635850) (lf 127008023044231) (lf 66528238960696) (lf 102265051635850)) (node (lf 127005875314855) (lf 16443416787) (lf 128653061865496) (lf 127005875314855)) (node (lf 1466419) (lf 1135028616360984732) (lf 113261375242286) (lf 1466419))) (node (node (lf 7674638256168252833928) (lf 139101174472877) (lf 1892559) (lf 138552827412566)) (node (lf 18144022470681) (lf 1663051) (lf 139104664527069) (lf 18144022470681)) (node (lf 8560118009301034123400) (lf 972895731106496662) (lf 131951865233436) (lf 8560118009301034123400)) (node (lf 16443154611) (lf 63229100089443) (lf 12214550582) (lf 16443154611)))) (node (node (node (lf 13355835527) (lf 66524816023577) (lf 1908841) (lf 131953878499386)) (node (lf 118209782161559) (lf 106115288670369) (lf 134706483716275) (lf 16644874360)) (node (lf 123705863938193) (lf 936862535504150670) (lf 10939924496) (lf 123705863938193)) (node (lf 1433647) (lf 123709622493337) (lf 16241279006) (lf 1433647))) (node (node (lf 11476885643) (lf 9150418326558640242840) (lf 15906726091) (lf 13826023502)) (node (lf 6789122479188201341064) (lf 1745101) (lf 139104664576213) (lf 138555109113976)) (node (lf 1482915) (lf 8855378520966094717072) (lf 10200793112) (lf 1482915)) (node (lf 106114751783081) (lf 68725718556701) (lf 15704342563) (lf 106114751783081))) (node (node (lf 113811198697611) (lf 106115557187765) (lf 139104127393965) (lf 15369617486)) (node (lf 121506840682651) (lf 8486466154191170060422) (lf 136905641238713) (lf 121506840682651)) (node (lf 6715398561535624495238) (lf 14564368533) (lf 10940022812) (lf 6715398561535624495238)) (node (lf 102816485367955) (lf 53332488618016) (lf 15369355310) (lf 102816485367955))) (node (node (lf 14161207443) (lf 9298023808193998979228) (lf 1974385) (lf 15704342618)) (node (lf 18144022437905) (lf 1053954476615417994) (lf 139104597409980) (lf 18144022437905)) (node (lf 102815948431499) (lf 66526963769431) (lf 1335326) (lf 102815948431499)) (node (lf 12685058197) (lf 893029) (lf 128655075131446) (lf 12685058197))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b060d981b70ba1 0x1b0429081b10a4d 0x1b0619283148363 0x121a361c2e90585) (w 0xa1c2d041b18362 0x1a3c1c485588d8b 0xec03145598d6e 0x1b1e1cd82c28077)) (q (w 0x1732364c42109a9 0x121a365c2850506 0x59c10946cd836e 0x1b0e18186c28d9f) (w 0x852368c3110585 0xf82369c09b02b2 0xee42bb46d58642 0x44c1f045778d02))) (q (q (w 0xa2c2e846d7865e 0x17bc14885868db3 0x1b7604e83788db7 0x1b7e14082830bd9) (w 0x14ba0d8c4210361 0x173a082c109020a 0x4a370c2850502 0x1342371c13503d2)) (q (w 0xba41bc46e583fa 0x108420746e785c2 0x1ba621084da881f 0x13fa375c1f103d5) (w 0x1892376c191032a 0x532377c63d04c6 0x9bc30446f18466 0x4a377c6ef04f2)))) (q (q (q (w 0x168a320c6410b6a 0x13aa379c58704f2 0x102434f823b074a 0x74415444eb880a) (w 0x1bde14485848deb 0x16de32185b70025 0x190e30980cf01a2 0x1be62e586570025)) (q (w 0x16be31385af0025 0x16e62dc86450025 0x16b630685ad0025 0xa94154819704f9) (w 0xacc28385108c8b 0xf0416145078a16 0x8dc378450b878a 0xe461c886c68a23))) (q (q (w 0x35606b800901a9 0x35e314847b0ba1 0x4a363c3310585 0xa342c345bb8b76) (w 0x16a400946f18502 0x6e415346fb8be2 0x53237fc2770dfb 0x6fc0a6470182d6)) (q (w 0x17ec2d485cd04be 0x1442381c1970bda 0x98413286a10b96 0x1c1e0dc814c8e0b) (w 0x1c2635085cb0bd6 0x17ec2d482610a21 0x6fc2f545a98bda 0x16d40a647098e12))))) (q (q (q (q (w 0x4d412745b58cda 0x102427f466d8266 0x19b4288870b880e 0x1a842e5814c8a23) (w 0x8cc11b85110b97 0x19b614185828a23 0x1c1a386c4b909cd 0x63c1274707837e)) (q (w 0x1c02387c2610546 0x139c2748409097a 0x102425347018262 0x1c4e13282508e23) (w 0x1c562ee81830b71 0x1c5e0988135042d 0x1c6615582af06f5 0xa8a38dc28f0ba1))) (q (q (w 0x12e4253471d838e 0x8040b7814c8e3f 0x1c860cb84e709d2 0x1c8e09881350421) (w 0x134c1d284eb0e42 0x8a409382a50552 0xb7e15582de89d7 0x112390c1f30421)) (q (w 0xa342e7472581aa 0xa2c2c247278b02 0x1c1a394c7270526 0x1c1e391815b0e42) (w 0xa162c382850b01 0xa1414382930ba1 0x1664207859c850b 0x169c2ea8012881f)))) (q (q (q (w 0x1c6438b80128e47 0x18fc2d980128e2f 0x167c1fb859a8b67 0x22e0fa808a8c7f) (w 0x1292207c40f0b41 0x582395c4030812 0x764127472d8262 0x1024272472f84be)) (q (w 0x78c1094731880a 0xdfc2f44733812e 0xeec33c47358bb2 0x136239bc5710d2a) (w 0x51c11f47398962 0xe0c26c473b8282 0x1cfe22584368e7b 0x13623a0c4210901))) (q (q (w 0x112c27747438712 0x7c40fc82508e8b 0x1d2625885a08e8f 0xba208c14f0821) (w 0x1d242d1474b85e2 0x1d3612c84f28e93 0x13d23a7c21b0e85 0xef427947518896)) (q (w 0x4dc20183fa8ea7 0x1d561de84ee87f7 0x1d5e27f84af092d 0x13323acc32f090d) (w 0x71c2ce475b86ba 0x1d7e25785008ebb 0xa8a3b0c3470935 0x123c2324763844e)))))) (q (q (q (q (q (w 0xf8e19783e2891f 0xfaa3b2c3610a05 0x107c26d4767866a 0x1dae0d784848ed3) (w 0x1db617382e502ed 0x135a3b7c38309b5 0x112c2424771895e 0x1b3e367872c8ee7)) (q (w 0xb0a3bac42109ad 0x941bc477786b6 0xe341c982c28ef3 0x1df616a837a8ef7) (w 0x12523bfc3a30585 0x50412047818962 0x13a40fe84ce8f07 0x6440d6478589c6))) (q (q (w 0x1e2621084828f0f 0x10ba3c5c1f10479 0x1e3627184e702e6 0x12023c7c16f09d1) (w 0xccc36347918896 0x1b1e0b3872c8667 0x4a3c9c6cf042d 0xdca2a0c54b0a82)) (q (w 0x12bc26c454b8636 0x7e415347958952 0x51c0ea87978552 0x11d41fc47998286) (w 0x804268479b88f2 0x4ec009479d89f6 0xa940b6823e8277 0xcec161479f854e)))) (q (q (q (w 0x1e860f282168677 0x1e8e1f8830907d9 0x1e9615d82bf0752 0x9523d3c421090d) (w 0x98412947a983ca 0x141e28381388f57 0x1e9a3d6c3290909 0xba41f647a78652)) (q (w 0xeec27a47af87de 0xfe620183f88f63 0xf523d9c2e305b5 0xf821e9c3d3057e) (w 0x59c0a643d5865e 0x84c10b81f90302 0x1ed60f2825104aa 0x12921c8c3910db9))) (q (q (w 0xe6427146dd86c2 0x5cc27347b7885a 0xc3c039417389c6 0x28c00947b98612) (w 0x79425647bb8142 0x76e0ed82128f7b 0x13323dfc349075d 0xcfa3e0c1f70942)) (q (w 0xaf41f583ed023e 0x12bc26a47c3857e 0x10d622584348f8b 0x1dfa3e3c11b0549) (w 0xcdc19d477f873a 0xbe406583b08677 0x1f2e17c843a8f93 0x1f360fb8201049d))))) (q (q (q (q (w 0x1f3e210838909b5 0x1dc03a80150061 0x1d60f284a6802b 0xdaa3e8c3250901) (w 0xc9c18b47d38126 0x11540a647d580a6 0x1f5e1dc83dc88ab 0x1f661b580950b01)) (q (w 0xf723edc1870f51 0xedc1ee47dd8712 0x1f8620f840a8fbf 0x1cb23f1c32707c1) (w 0x95c27847e582ca 0x1fa6164836a8fcf 0xf723f5c3b709dd 0x1fac2f547ed877a))) (q (q (w 0x1f1a3f5c4af097e 0x1ef439447ef84c6 0x1fce36485e48fe3 0x108420547f58ece) (w 0x11543c647f78bca 0x139a22ac1e102e6 0x178222ac4550dd6 0x123427147f78fee)) (q (w 0x1fe61db83da891b 0x10843e847fb8bd6 0x1ffe21e84a48ffb 0x200e1b9880186ba) (w 0x1ffa402c4bb0ffd 0x1f623f5c4490fd6 0x17343ecc5d70592 0x11400948078bc2)))) (q (q (q (w 0x79c06a819b00de 0x1ef43e18467067e 0x11041f683eb095a 0xd7415f843d08d2) (w 0x177c2d38361097e 0x177440387ff0baa 0xb7440185d90fd6 0x1162ed84730baa)) (q (w 0xfac1f68125067d 0xafc1b0806f88d2 0xe0c2a187ff01ab 0x17742f4804506fa) (w 0x200c2ec88050fd6 0x176c23985d505ba 0x4960938284808b 0x112233c7f50bc1))) (q (q (w 0x1fcc2f04045887e 0x1f0e1648314887f 0x1fce1b9802306e9 0x12bc23347f59002) (w 0x12ec2f4836106ba 0x1fc624f87f088cf 0x1fc4400c43d0959 0xb242eb47f18ffe)) (q (w 0x1f62402c7f71007 0x17743ff85e108ce 0x17643f885cd0fd6 0x119e02285db0fea) (w 0x12ec2ef85a708a9 0x115411884e688ab 0xe0425d85430952 0x1fd42ec80030e6a))))))) (q (q (q (q (q (q (w 0x35222ac37d008a 0x17a41c1854308e6 0x17643ff837d0976 0x11542ee80450fea) (w 0x864154404588ce 0x1156190848081ab 0x136a233c1270549 0x11c402247d98436)) (q (w 0x1fcc16e8372808b 0x1fc625784ee8fd7 0x112421e85eb094a 0xb0c22b85eb076e) (w 0x1fd62ef85d5008a 0x177c3c6837d07b5 0x20261ca878c900f 0x1732405c39507d5))) (q (q (w 0x79439447d38fa6 0xb242a187d3101b 0xfac2ec837d074a 0x177c0fb84d11016) (w 0x11cc2eb85e10ffe 0xc3418587f50bba 0x177c2ea82c308ae 0x843964045808a)) (q (w 0x1fd610882130fa7 0x1732022c0451001 0x1ffe394829103ca 0x53411784110421) (w 0x50c3e94411897a 0x176a3e9c2110426 0x201a022c471008a 0x1fc421e84a70942)))) (q (q (q (w 0x112423985d7064a 0x17ac1db85e5008a 0xd5c3c647f188ae 0x1fc416183531003) (w 0x1fc602285d50bbe 0x10843e884730bad 0x11242f287f10bd2 0xd9a3f8c5dd0bc2)) (q (w 0x11a43f848078592 0xc2c1f547f18bb6 0xe54161880f861a 0xdf41b348118696) (w 0xd1c186830b07d6 0x1dfc40048138bb2 0x200c40948018586 0x204440085d908e6))) (q (q (w 0x177c2ea80450fe2 0x12341f548038bc2 0xb0c3bf835706aa 0x17542ef880308a6) (w 0x1b22229c7f1008a 0x1602246c5e9095e 0x1f642e648038522 0x150c24684a7101a)) (q (w 0xdf42f48421072e 0x1f6640385d8891b 0xfac2eb837d091a 0x1141a3843d08e6) (w 0x120221ec30b061a 0x10f43f8480d8652 0x10f62f084530bca 0x150c164838306cd))))) (q (q (q (q (w 0x2046239806f0bae 0xb0c1a9835507d5 0x1fc421e85df0baa 0x17942108455008a) (w 0x178422985e90892 0x1ed42e6404588d2 0x177c2d387290522 0x994394443d8b02)) (q (w 0x89c1084453850a 0x1ed619283da88ab 0x129a3f8c07f0425 0x112409c4bd03ba) (w 0x108c271404588e2 0x205e06483ae902b 0x12e427e83b507b5 0xdf402287f90bd6))) (q (q (w 0x175c19285d50fd6 0x13f23fcc4730bca 0x1fee3fd88198972 0x1faa3fcc7f90bb5) (w 0x17741ca881b88e6 0x84a3fcc5d50ff2 0x200c2e6481d89c2 0x12a438784109007)) (q (w 0x1ef40f2822b07ea 0x10ba208c729050a 0x2086274881f82d6 0xca41f7811f0a41) (w 0x169c20848238642 0x11cc2eb82c91006 0x17843fc85d90bbe 0x1eec37282128823)))) (q (q (q (w 0x1ca40f281870952 0xdec04f83aa8ff3 0xcbc290482586e6 0x143e28782b2904f) (w 0x1ed4414c3b70bb5 0x79426884a88f6b 0x1fe439482850e5e 0x169c2c082910b9a)) (q (w 0x1fe627685d50bbe 0x129425681f709a1 0x1fe620887f89057 0x175c416c2c90815) (w 0x17942f4842108e6 0x13b441583f50bc2 0x1fe42ec85df0822 0xfd43e284a48ff3))) (q (q (w 0x1f162f285e10842 0x1fdc16288251005 0x11cc3f5837d0f8a 0x20be20885e90baa) (w 0x11cc3f5837d09a9 0x20bc28584fd095e 0x10842ef85d5008a 0x17842f284110bd2)) (q (w 0x1fda417c7f90bd6 0x11cc2eb82c90f8a 0x17642f485e10e6a 0x20c636485e88f8b) (w 0xc8419c81270361 0xe0c1f583ed0a86 0x17642f4883106fa 0x177428584fd095e)))))) (q (q (q (q (q (w 0x1fe42f5882f0f8a 0x175416185e1008a 0x6c62f284110bbe 0xc5a208c3950fd5) (w 0xedc1ef47c580a6 0x6c623481b08ff3 0x1fea417c0530631 0x1e34192837d06b6)) (q (w 0x11cc23485d70bca 0x177425d80450bbe 0x1dfc234878c8ff7 0xafc2ea85df0ff6) (w 0x1fee2ed81b10976 0x1cd436484690bc9 0x17842ea84730fd6 0xd7425787fb0bd2))) (q (q (w 0x175440d48318362 0x13561c184d49037 0x17942a188338842 0x1764239846900de) (w 0xafc41885dd1036 0x12bc2f087fb0bd2 0x1be0d8836106ba 0x175c23487b50bc9)) (q (w 0xdf41c685dd08e6 0x6c41ad84fd0bd6 0x1fda0d8c04500de 0x11a440247b58592) (w 0x12941fa85e108e6 0x1fec2f481b10bb2 0x1ffc2c041b180de 0x201614485ce8fff)))) (q (q (q (w 0x176440dc4211059 0x11a42eb87eb0bca 0x17a42f085d508e6 0x1bc25283f50ff6) (w 0x95c151406f8362 0x1fee28584fc8363 0x1ba418c2d306e5 0x4a4142406f88e2)) (q (w 0x17843da85d8906b 0x1ed623985d708d2 0x1ca241bc8170bb5 0xed41a3883704aa) (w 0x20e603784a3088a 0x17340a682270425 0xa44127826104be 0x169c2c08729050a))) (q (q (w 0xeec41b483b8bbe 0x93c12a80dd0ac2 0x3761f687290bb6 0xdbc22284a31075) (w 0x20e41a380dd00de 0x12743fd85eb0f6a 0x11142ef85d5008a 0x37603783f50946)) (q (w 0x1e34404837d0fb1 0x177c24e80dd0bd2 0x175c2f0806f068e 0x17a206ec46908e6) (w 0xd4c1aa88011022 0xd1c2ea85df057e 0x128e2f0846900de 0x84c10b816702c1))))) (q (q (q (q (w 0xc03f80851006 0x17542d384a3069e 0x17920b0c5d900de 0x202c1f585e1091a) (w 0x11422383050606 0xd2c16180dd08d2 0x177c2ea806f02c2 0xc0e06583ae808b)) (q (w 0xd1c246c5810ac2 0xd2c16183c7076a 0x176c0b085df0baa 0x10fc2f444a380de) (w 0x10f221fc37d072a 0x4842e680d30f76 0x169c2c082850522 0xfb439481870baa))) (q (q (w 0x1ffc25384af087e 0x5841a680450946 0x11606e846900de 0x139a037c0530a41) (w 0xac41fd40dd8456 0x1e603c808a82c3 0x7ba045c13707f1 0x4c40af41ef826a)) (q (w 0xd3e157834e82bf 0x133a1fcc4090999 0x4dc1fe43fb8812 0xb6615582d887fb) (w 0x7b216dc2ab05b5 0xabc1a841ed826a 0x62e099818a86a3 0xbf20c4c1330311)))) (q (q (q (w 0x4c40b142fd855a 0xb7615582dc82c7 0x7aa21ec4090995 0x102437241eb826a) (w 0x128e20484d0887f 0x119217fc2ad05fd 0xab43614465880e 0x10be202842e855b)) (q (w 0x118a230c40708c1 0x10142184463880e 0x132e09a86ea8863 0x1e6a266c4090eb5) (w 0xaac3d944cf826e 0x169e20487c089a3 0x16a2361c3610f39 0x101c24745a98452))) (q (q (w 0x14463828510891f 0x4e2372c2990e0d 0x143415941398a12 0x145428742b38a2e) (w 0x4c609880128a13 0x4a09fc13f0025 0x4cc0094137826e 0x4d609a80128267)) (q (w 0x4a09ec13d0025 0x16f4009450d8afe 0x14562e280128a1f 0x4a28bc5c30025) (w 0x171c009455f8abe 0x16f62e080128aff 0x532009c51f0025 0x2c0a64005800a)))))))) (q (q (q (q (q (q (q (w 0x3e007814c8017 0x16ea0a6c5b10299 0xac4045451f8c8e 0xff620183fc8b63) (w 0x169a267c403099d 0x102436145a786ae 0x4de15881368b77 0x123a0a6c6470299)) (q (w 0x162c286448f8616 0x143e324850e8a1b 0x145a28ac6510a29 0x15a42af45178c9e) (w 0x15a6329857e8abf 0x4a2bfc64d0b79 0x11c402240138a52 0x14a617c87c2808b))) (q (q (w 0x175404587ff0959 0x1ffc25345bd808a 0x22c2de83570b83 0x17542ef82c3008a) (w 0x174411585cc8b87 0x82426545c58512 0x175404585c08b8f 0x1409a45c1808a)) (q (w 0xbe41d646478016 0xd3c04284a68c93 0xcdc198847c8c9b 0xcde01f81888663) (w 0x128c128824f028e 0x1e4a328c50b0b76 0x34a329c00300fe 0xf1c24646c3807e)))) (q (q (q (w 0xd1c2ed83eb076a 0x1142e185bd0662 0x17543288728891b 0x34c12846518bbe) (w 0x1cb414d81210002 0x85c0fe81670482 0x194c1d4836f0426 0xfbc3948803024a)) (q (w 0x6440c443a98ca2 0x1bae12a865184a2 0x1ca4382c0090106 0x12341d48395069e) (w 0x170c15f80450662 0xcc62e085bd0942 0x1b721d4c2f90765 0xd5c256448d86aa))) (q (q (w 0xbe421a45bd894e 0x11dc23585d70bca 0xfd42f585db0bc6 0xcfa21ac3c1091a) (w 0x170e1f685c1906a 0x12a41ae86dd87d6 0x10d4189846b0ffe 0x175419885df0586)) (q (w 0x11dc2eb4707808a 0x1c1e19887070eb7 0xfac198846b0b81 0x10d4383835307da) (w 0xcc42ea85df0586 0x10d61988477008a 0x2052383c2590f61 0xeec3e447938976))))) (q (q (q (q (w 0xc5a3cec5610f37 0x1fc1a7406f80de 0x1ece19487c48f63 0xf1c19c811f07dd) (w 0x15841e3882300de 0x178c17c85e50f36 0x1d6c02284350b02 0x14391406f8662)) (q (w 0x12a208fc00b001e 0x11ac03747b5868e 0x117c19b406f8662 0xf142818251049e) (w 0x11439487ff08a6 0x11621a806f0bd6 0x1c8a037c2650a05 0x842198c0a10146))) (q (q (w 0x19443d443c582ca 0x1142ed443583ca 0x19461a6837a808b 0x1eee25883f70929) (w 0x1fda3e0c2290a85 0xb1423985e307ee 0x1efc2ec87eb06e6 0xd6c1da85810196)) (q (w 0x176c1e1856106aa 0x177c16180450bce 0xc0a3e1c5e10baa 0x1f162c083038692) (w 0x1efc2ec846d0fd5 0x179c1aa85810196 0x176c1e18561008a 0xd6c2f487c3076a)))) (q (q (q (w 0x1f0e2ea85df0586 0x12c423887450bc5 0x179c2f483b50bd6 0xb0c1e085e5008a) (w 0x11ac3e185d50bbe 0xd6c3c647c38f86 0x17542ef82c306c2 0x19242eb47d98f86)) (q (w 0xd2423884770bc6 0x176420a83728fef 0xed43ec84e30fee 0x176c1b0835506b6) (w 0x179c2ea85df0586 0x104220ac7c3008a 0x179c3e285d908da 0x176c1aa83b5008a))) (q (q (w 0x105440a83c30ac2 0x177c161836106b6 0x47a20ac7c30baa 0x1f0e2ef82350472) (w 0x17162e786e10b89 0xe0c3e2c09106d1 0x17023ecc5430b02 0x10541f583ed08e6)) (q (w 0x1b7620a86dc8b83 0x16023fbc41507d9 0x4943ec47c58f8a 0x1142f387d98692) (w 0x205622985009023 0xd5c3dd88238bd6 0xc6c2f08373068e 0x20442ec86dd08ee)))))) (q (q (q (q (q (w 0xb0c02285e707d6 0x1fdc20a85d50bbe 0x17062e085e90bc6 0x150c1be87c50bb1) (w 0xe342ec8349073e 0x179c2ea85df0586 0x87c39c46dd808a 0x1b742e045d18ba2)) (q (w 0xd241be87c48b83 0x150c02285e70bb2 0xb0c3fb838d073e 0xc0a1cfc5d50bbe) (w 0x15842c086dd8776 0x150c1c185d10242 0x1e042f545d1824a 0xfdc1a3835709fa))) (q (q (w 0x12242f185e10fd6 0x179c2ea846908d6 0x12261f58767008a 0x176239cc46b0fd5) (w 0x177c16187d90912 0x1142f384150baa 0x1e061a488068913 0x179c20a85d11045)) (q (w 0xe342ec835d008a 0x17542ef82c30912 0xe7e2f485c1073e 0x3ca244c4b10d91) (w 0xe7c2ed45c180a6 0x174622584f0873f 0x1d323ddc0cb01e5 0x1134283474d8776)))) (q (q (q (w 0x65c0ea444f889e 0xa9a283c2a9054a 0x1fda3e2c1cb04c2 0x177c161839f073a) (w 0x11a419f47d98baa 0xb0c1ce841507d6 0x1f6441a85d50bbe 0x1e723fbc473073e)) (q (w 0x175c2c082850242 0x17641a484948f3b 0x1e341b983f7095e 0x11dc18d85e11002) (w 0x179c3ce876707d6 0xb0c1ce8415008a 0x1f641cf85d50bbe 0xc6e3fb85e30bb6))) (q (q (w 0xc6c2f584c31029 0x17542ef82c3082a 0x12bc273431b873e 0xe7e1dd83ae873b) (w 0x21432944158196 0x194e11487c6892b 0xa1439485cd04c6 0x7c1bd47678522)) (q (w 0x47e2ef811e8f3b 0x1f1e1e583cd0585 0xdca3ecc3470759 0xeb43fbc2c5068e) (w 0x1fc1a846c18d82 0xf7a400c37906e6 0xd2c252480781ea 0x130425344bf897e))))) (q (q (q (q (w 0xdca40ac1dd1023 0x12c43a24823859e 0x20e603c80c2906f 0x94a41dc32507c1) (w 0x10fc3e9483d84ca 0xb5c1bc47d38946 0x21060688252907f 0x2143824843830e)) (q (w 0x9840c082528e0b 0xaf41708800908b 0x211e0f2821085c3 0xc5a26dc21909b5) (w 0xef41ef484985f2 0x213619283de9097 0xa8a427c2d106f1 0x7c40f748518456))) (q (q (w 0xb0a429c217042a 0x20fa1c7c399071e 0xe84161483f8146 0x8ec15443a1874e) (w 0x21561fd84e6874f 0x840b3820b02bd 0x13920afc379083a 0x140a42bc4c5044a)) (q (w 0x140242cc45904da 0x7b242dc4c504d2 0x217612782530102 0x85a42fc47102c1) (w 0x8041fd486183c6 0x219611784e890c7 0xafc18d4867884e 0x50c1fd4869857a)))) (q (q (q (w 0x78c391486b885e 0x207640e84a690db 0x21be0f28181049d 0x942438c3250f21) (w 0x9bc1e8487383ca 0x206625c881909fe 0x129243ac45b09fd 0x984151464d8c9a)) (q (w 0x21e60f287f490ef 0xd9a43dc16f085d 0x11dc2f043678692 0x10ac211872c90fb) (w 0x220622c84fe90ff 0x220e197810f07bd 0x2002442c20104a1 0x13ca443c2bd0596))) (q (q (w 0xaf41e848898962 0x22360d784829117 0xdd2447c22b0549 0x47a448c34d0142) (w 0x7a412a489383a2 0x225e1a98350912b 0xb4c1bc807f1061 0x226615f846485a7)) (q (w 0xda244dc3d50a41 0x1b8c12843698692 0x227e0488368913b 0x22862ed83bb09e5) (w 0x1efa451c3b90761 0x72c44948a5819a 0x229e11c84e89127 0x1ca2454c19909fd))))))) (q (q (q (q (q (q (w 0xcbc42548ab84be 0x22be1318728915b 0x22bc458c7ed0ac1 0x22d612f811e9167) (w 0x22ca45bc7ff0bcd 0xd741fd48b381ea 0x200a45dc4e51173 0x47444d48bd8456)) (q (w 0x3d4458889b81ea 0x75245fc2a51163 0x22fc2f248c182ca 0x43c1ea48bf86fa) (w 0x22ac08f81cf0a42 0x22ae2ee837d032e 0x1582461c0fd0b01 0x1032455c8af1156))) (q (q (w 0x22cc15448c587ea 0x17742f288bf1156 0x72429048ab86fa 0x150c11086d7023e) (w 0x5b414887670b9a 0x17323b3c37d0b02 0x173c08f8289044e 0x173e0fc826304ea)) (q (w 0x1d9e15387670bc9 0x15841de88c307b9 0x1d9e1be87671167 0x1d9a2e7c5cf1165) (w 0x179445585cf1162 0x173e1be85dd0bd6 0xa4408187c10b99 0x148419783de8ecf)))) (q (q (q (w 0x15840e780fd0f83 0x1ca412f8263023e 0x20a415481970b02 0xf72455c5e5054a) (w 0x177445588b181ea 0x11dc39648b38bd6 0x176410982110146 0x150c08f838103b2)) (q (w 0x175c29081230392 0x5bc1ef8325065e 0x1ca414885cd09d2 0x1f0245fc0f50b02) (w 0x17a41c485430246 0x3d415188bf0f83 0x95c1ce84f2917f 0x179445987c1117e))) (q (q (w 0x17742e788ab01ea 0x17742f588290bd6 0x16043b383dc873b 0x171413087c28b9f) (w 0x173e41485ce8b8b 0x1d9e197811307bd 0x8ec0e485430a42 0x8a440147c18f86)) (q (w 0x17a41c485430f87 0xa9c41487c09157 0x17942e788ab0b8a 0x17741ce88b10b8b) (w 0x226c2b045cf8bd6 0x17142f285cf077a 0x17162f585dd073a 0x17141c488bd0bd1))))) (q (q (q (q (w 0x17741ce87c30a86 0x8403f8130873b 0x173e0c182528b8b 0x9523e0c39706f1) (w 0xfc0994829830a 0x22ae1db85f69137 0xb0a458c38107c1 0x1bea459c3c70786)) (q (w 0x142fd800f0016 0xd741a984a4917b 0x230e1a9834e917f 0x1ec21b3c37d06cd) (w 0x78412747b186a6 0x22f62fd88bc918f 0x232613882330549 0x129a465c1e904a1))) (q (q (w 0x93a466c1e1097a 0xec2467c2530102 0x8dc45e43b185f2 0x5c401948d18466) (w 0x43c2ae4033817a 0x1df400d831e817b 0x21ac3c642d585aa 0x5e421d477d8f0a)) (q (w 0x1e1644b83788877 0xb72435c07d0269 0xdec1ba88d385c6 0x235e0ad821491ab) (w 0x140427f830d07a1 0x236e398869e91b3 0x103246ec1cb10ed 0xb941bc48df87ee)))) (q (q (q (w 0x13ec43148e185de 0xdd400f88d291c7 0xeac1ba48d386f6 0x239e1fd84e491cb) (w 0x1d2474c3f7092d 0x9140f548eb8972 0x13fc18281f3088e 0x193227ec45709fa)) (q (w 0x21427e82af071e 0x22fc25c84a7094a 0x20641cb823c91db 0x7ac27f82650c9a) (w 0x52c0a2840711b6 0x13f426988bf11da 0x12e425384a5010a 0x116413684fe83d7))) (q (q (w 0x132c0f884050c8e 0x7ac273817309c6 0x129c25282af010a 0xca436641eb8972) (w 0x15402b851c847b 0x1634028852a80af 0xc94295405180ae 0x132e194848680af)) (q (w 0x13f6365871b0bdd 0x1936149828f0b05 0x149a365c4750509 0x1b363178587020e) (w 0xfac1f880df07ad 0x22de14988b68e37 0x182430a84eb0c45 0x35a476c5470bda)))))) (q (q (q (q (q (w 0x1452477c293050e 0x23c634e800b000a 0x12479c3b500dd 0x191a47ac1bf0372) (w 0x62a47bc1bf0372 0x49c37e48f98322 0xa342d485f911a2 0x3a468c2290522)) (q (w 0x142d648fb8b2e 0x16da2d6c6190016 0x160a47ec00b000a 0xa3c40246f78dee) (w 0x16a414585cc900b 0x1bda145c229100a 0x8a4130828b11a2 0xa2e09382a707b2))) (q (q (w 0x16a628685970015 0x23ec2d485970009 0x23ee45e82910b53 0x8dc11982290516) (w 0x23fe42685928517 0x167447f83b90b21 0x157423d846f0b1a 0xee42fb48ff8b26)) (q (w 0x11bc2f98601109a 0x23442b1829108f6 0x3d408d88ff0522 0x8a447d8261054e) (w 0xa2e14582370466 0xa2c114864d0f85 0xa4414685ec8517 0x16b600785ac8f87)))) (q (q (q (w 0xa2c3e1c7c30ded 0x3c286428b8452 0xa442cb88f50016 0x8cc11481b9117a) (w 0x200a119c28b046e 0x140c303428b8c9a 0xa2a326c3b50776 0x19b2119c2290466)) (q (w 0x1262336c6db050e 0xd4224cc5910692 0x1dd42cc46db86aa 0x22f619487729007) (w 0x234627f836107f1 0x7942cf874909ad 0x129c2cf48ff8b42 0x23fc26b84af0e92))) (q (q (w 0x1472480c5a10842 0x143402d84810652 0x11240cc81ad0072 0x81c3b8858d09fe) (w 0x9b412788cf04a6 0x16642ce84211202 0x11ec23c846f099e 0x162c2d085a902f6)) (q (w 0xa1437882190b0a 0x19b411682310446 0x3c2d749038466 0x5ec0c18005120b) (w 0x11e431949078c62 0x18ec10c87751213 0xa1c33682850462 0xa12485c2331206))))) (q (q (q (q (w 0x2034293490d88f2 0x13fc2d7844900b6 0x22a40d688ef0072 0x12bc48686330842) (w 0x94c10386471216 0x189c318824f119e 0x8b448382310c76 0x1824142866d0446)) (q (w 0x8cc3788903050e 0x14005890491df 0x11bc31b49058c62 0x1bc4304826d11de) (w 0x240c1438905050a 0x8cc3368223045a 0x56404d82168447 0x129c2de843e91df))) (q (q (w 0x242e23a8634887f 0x12bc25880750c71 0x133c31986370eea 0x88c31e847908de) (w 0xa1c31386090c76 0xa1433682311206 0x88e11982190de2 0x1822119c2f90c59)) (q (w 0xeec44446d98db2 0x18cc164862a9207 0x24460fc824e921f 0x9b422c88d110b1) (w 0x2346136885c90b3 0x11923b2c76507f1 0x13fc0c4830d08de 0x1dd2376c6ed0a02)))) (q (q (q (w 0x7c448849138962 0x5b40b381ac9223 0x10f63b2843c922b 0xc9e193832f0cc5) (w 0x1d961db83b90af9 0xf8248bc3b90f7d 0x187a02bc3d500ae 0x129a48cc52507aa)) (q (w 0x1b8436c491b899e 0x1b8647084308db3 0x186c30a87cf0c3d 0xca48ec5470c46) (w 0xce1bc80270732 0x17ba368c3430da1 0xa2636f86090512 0xee630a83b90ac9))) (q (q (w 0x23522f7c3890dad 0xd1c1d446df88f2 0x24860ac8216923f 0xaec15f835111c9) (w 0x89c110800a91cb 0x24961de87dc9247 0x1d942b783bd0d0d 0x14da493c3dd0ecb)) (q (w 0x1a0a494c53b0962 0xdf426c46838962 0x11a423585b09257 0x17a448185e6925b) (w 0xf5a497c5610bd6 0xc62498c3ed0f46 0x156164832900aa 0x22a191c3230631))))))))) (q (q (q (q (q (q (q (q (w 0x22e23984ad08ee 0xa92499c10d0fb9 0x68c488493584be 0x24e61868464926f) (w 0x24ee28084ff030a 0xaa249ec1fd1222 0x88c381c2a50e06 0xaa4336493f8a8a)) (q (w 0x24d42d449418446 0x25040df81b91287 0x19b4145853f0446 0x2504148893e9283) (w 0xa2c0cf82430cda 0x25060df814c927f 0x251637d82910a19 0x1323fcc32f0ff1))) (q (q (w 0x13607480eb061e 0x1ed2075c38107b9 0xa0c31647b5895e 0xaf41eb49478bee) (w 0x1d9439b49498576 0x164c14885f88e6f 0x1804148859c8bf3 0xe243a484d88c03)) (q (w 0x19b23b2c5a10b3e 0x8e4154494b854e 0x253e1dd85f6929b 0x4400186e3087d) (w 0x244c30149518012 0x133c30085fd12a2 0xaa410c846f08f2 0xa2c14886070c0a)))) (q (q (q (w 0x23ec4a682650022 0x19b44a5826104be 0x11e440186009227 0x86c2cf874908de) (w 0x254210dc5830b42 0x24fc145821b099e 0x23ec4a682650022 0x19b44a5826104be)) (q (w 0x244e33682a91226 0x232e46580830951 0x13600480cf0099 0xfc43d182e1067d) (w 0x10842c7859905a6 0x135c2c9837d0706 0x167c3a4874f09b2 0x8d40fe85a11196))) (q (q (w 0x97c0e381c50432 0x112c2cd42d383be 0x24fc16982a485c3 0x23ec12f81c70c02) (w 0x244c2c181b9037e 0x1402169c28b0cda 0x7f43a7c4ff1272 0x97c46782a5030a)) (q (w 0x112c32684ee9273 0x6142ff84630bee 0xa4430384b1119e 0x232c02686030ac6) (w 0x8d40fe81fb0c0a 0xa440ef825f0c02 0x6fc47d893905a6 0x244c0e281b9038e))))) (q (q (q (q (w 0xa44381828b0cda 0x6fc47d893905a6 0x90c48981b9038e 0x136336828b033e) (w 0xa2c0cf82430e05 0xa2a0efc2910cda 0xdf41f641fb926e 0x7ec0ef42d3876a)) (q (w 0x77e336825f054e 0x11d42ff894f0ea1 0x1804131856304ae 0xa2c33682a708de) (w 0x99415341fb8522 0xa4433681fb0c0e 0x19360df88fa83f7 0xa2c0ef81fb0372))) (q (q (w 0x24dc15241df8cda 0x6e40df88fb04be 0x2920fdc28b0cda 0x1032381c3750fe6) (w 0x112c406440d8842 0x166c2c68421101b 0x11e423a847b0b32 0x1432465c5a10b46)) (q (w 0x91448a805b00b2 0x232c28e84cf087e 0x253410d846f0c02 0x984132825f0b52) (w 0x162c0fd82a70552 0x24fc336804d03be 0x9fc129404d8516 0x5a40388047006a)))) (q (q (q (w 0x5040a18059035a 0x16c0d640478382 0x11a038c1c102a6 0x1c40e0850d0552) (w 0xce419e82c2808f 0x70c0de85a882a7 0x139c177881e837b 0xaf441041c389ca)) (q (w 0x77e0e183fb06ba 0xe2c2c883b709e5 0x16542c482b30a26 0xd0415d834283f7) (w 0xace0d082108437 0xa8a19cc49f02c1 0x11ac218434184ca 0x9a427f43438922))) (q (q (w 0x894336438b898a 0xf441ad84e7046a 0x1d1a06cc0d907b2 0x11bc2728911066e) (w 0x36428585928863 0x10c421487c70aba 0xc3426285970b16 0x3661c5845110b6)) (q (w 0xe2e11c822f0cd9 0x8e41a0443189d2 0x10ac1c584e48a27 0x125e31f84968717) (w 0xa542c4c46f0509 0x161c0e883408b2b 0x10c41c584e10b2a 0x36606c85a90856)))))) (q (q (q (q (q (w 0x1ca437882730e39 0x10c623787288717 0x7640f8871d0515 0xb241b384e883e3) (w 0xd9e2c685990b3e 0x170a270c33b0ef9 0xafc1b0846908ea 0xd9c17584dd09c2)) (q (w 0x166c27685970b16 0xc842c685990a52 0xd5c26f84110b1e 0x162c2cb84dd09c2) (w 0x166c23984ed05d6 0x107c19084810896 0xcd42c883678b3a 0xccc25d84c30b46))) (q (q (w 0x168a19ac5970b16 0xd9e25d84c306ce 0xd9a26fc5290b35 0x11d42c043678916) (w 0xc641b3815300a2 0x163419085970b16 0xc16e4051866a 0xd5c1b3c3511002)) (q (w 0x14426f448b8822 0x162c245858f0592 0x166426e82eb0642 0x1642028c3350b1a) (w 0x65c2d44335876e 0x137e21282c28917 0xdf41bf84e90b41 0x7240b785a889c3)))) (q (q (q (w 0x165611588768a53 0x10ba2e1c22b0421 0x1772410c46d08ee 0x88c06047358e6a) (w 0x188c1c1854690b7 0x18141c185449197 0x24de12187c29227 0x24e6154820b0359)) (q (w 0x103c2d4814f0e41 0xaa40e381970dca 0x24e2372c597054a 0x6e4050850d02fa) (w 0x11bc02f833e8e43 0x28409e872100b2 0x1b9411085a906ea 0x163c1b987f3058a))) (q (q (w 0xd5406e85a10706 0x165c29f82c306c2 0x1e8c49b828d0b16 0x1b961be83f107da) (w 0x16a413a82771291 0x1c8615482a70442 0xa9413882731291 0x1c840dc85a90442)) (q (w 0x24e611584e88e43 0xdf41f687210dc9 0x122a372c937051a 0x139c15282a90402) (w 0xe0c2a8448b8456 0xe04349472186fe 0x153a390c7210ab6 0x14fa49fc66b0712))))) (q (q (q (q (w 0x122c2d085930712 0x24dc146837d0dca 0x1b9611382a88917 0x24dc245894b837e) (w 0x2140f7448b8de2 0x10ba042c1f70942 0xcfa4a7c2eb08de 0x19d24a8c2bd057e)) (q (w 0x842390c721127e 0x214109493f83ee 0x1c5c320495386ea 0x2556050850c8e2f) (w 0x1faa4abc159014d 0x9f24acc37305ca 0x23da3c3c29d0f0e 0xa8c0df81b9029a))) (q (q (w 0x7dc0f784b90f0e 0x9dc151495b841a 0x7bc007895d8372 0x14724afc1f70972) (w 0x16740d781c50eb2 0x168a38ec71d0546 0xc941a8871f0f22 0x1674050808506ae)) (q (w 0x254c2c689590b36 0x11d42378479099e 0x37449c841f08f6 0xe042d0858f0456) (w 0x162c1be85930712 0x1d442ce47598a7e 0x1e4623a846f0b36 0x12bc146874d0ab9)))) (q (q (q (w 0x84403e81ee92a7 0x25742d44959842a 0x12e4262895902a2 0xdf406e89530b46) (w 0x24dc3ac81210b22 0xa3424586f10486 0x25640a885a892a7 0x53c0ad840e92c3)) (q (w 0x7dc4008211058a 0x90c4b0838b0992 0x1faa264c95d051a 0x84404283730eda) (w 0x11ec23c8151037e 0x90c26484c10b52 0x13264ae828d0b16 0x16342cd891f0949))) (q (q (w 0x258423d8475099e 0x2574146858b0486 0x247e0ee891a8edb 0xafc1e084650a09) (w 0xfac24785048783 0x16643d3858c891f 0x123c28582cf0596 0x165c2c583c11002)) (q (w 0x247c23a81af0b3a 0x1db41c582730546 0x162c121895d0992 0xb2e14685a10b22) (w 0x168c1dd82590f21 0x16841c1858f0596 0x147429f837d12a6 0x4842ae80cd0252))))))) (q (q (q (q (q (q (w 0x122c12189370eb2 0x96614685910de2 0xbe418a87f70765 0x11d42c6859b0652) (w 0x163c237859d08f6 0x96411585a10706 0x48428e855d019a 0x14fc2c887590252)) (q (w 0x90c1be848b0de2 0x90c3948937051a 0xc56176802e84b3 0xaf417683d707e5) (w 0x31c04d802f0576 0x9c413981ff10b6 0x6fc0dc81c50b52 0x88c09382a50552))) (q (q (w 0xdfc49c85a085db 0x27c017858f05e6 0x7fc42d80c70136 0x6fc0dc81c50b52) (w 0x164c11182a50552 0x163a1c5c37d05da 0x24e42d0837f06f2 0xbb42c982f305ce)) (q (w 0x1ca41c580b306fa 0x90c37b82810b0e 0xba1e0c259051a 0xf0410a815102b2) (w 0xe2c09182230166 0x96414085870e52 0x2ce14682430dee 0x16841bf83750b1d)))) (q (q (q (w 0x1e41ac836301ba 0x1e61be82130186 0x16a44ae87530b45 0x1c7425782570402) (w 0xa8c25c827c8187 0x50c0a081bf12c2 0x168420f80dd0186 0x27c2c7837f09c2)) (q (w 0x46c2ae80b300f2 0xdf417685930716 0x161c37b82590446 0x90c3948281051a) (w 0x1474456855c80f3 0x2ce07a81230236 0x138410a809f0b1d 0x9c42d4816f02ca))) (q (q (w 0x8a415282a904ea 0x9d413885a88187 0x7440e585a884b3 0x8e411a85a885db) (w 0xd8e148859a86b3 0x13a21c5c23b08cd 0x21aa172c37305ca 0xf0612882530306)) (q (w 0xfce11d82630549 0x41428e81170b25 0xcec0a981d4820b 0x54e15883fc822f) (w 0x17121fec2b1099d 0xdbc3d84467855e 0x123e1b088e28917 0x207a264c0830db5))))) (q (q (q (q (w 0x41436644cf880a 0x141608d88c8820b 0x191a1f9c11b07e5 0x28c49045c5801e) (w 0x1b360a388588c8f 0xe42172c39905c9 0x1cac4154391800e 0x70e39881c28db7)) (q (w 0xc8a1ffc3ff089d 0x403442c7858e 0xc055406780ce 0x5342e240698152) (w 0x2ae1cc88868153 0x7c2191c47b0dbd 0x1cec43b41f183e6 0xbfe02082fe889f))) (q (q (w 0x129a2d6c6190b59 0x1e72251c5bd0946 0x23e40d645c58036 0x88413982a28dbf) (w 0x1c7611082a28def 0x16423acc77f01b9 0x90c21847078e0e 0x89c110811e8863)) (q (w 0x7bc001872c8f3b 0x1fde16e83788f63 0x164a40fc01b0429 0x56c0e1482b87c2) (w 0x216e04184ac90b3 0x221e03c808d06d5 0x1ca2456c1570385 0x17442d148c98486)))) (q (q (q (w 0xa3425784b911c7 0xdbe1b780a691f3 0x23e406e84a5016e 0x7cc2ce859b03de) (w 0x854108881f00fa 0x90c23a83fd0356 0x95c49b822b051a 0x14d247cc2430e52)) (q (w 0x15e1f08057064e 0x7bc000836f0949 0x1f40f981910316 0x216405b8211035a) (w 0x8ac154885101ba 0xb9423186d083df 0x12ec090811d01ce 0x64401b80430972))) (q (q (w 0x6b44ac895b010a 0x8ac46d82a90422 0x284428820109a6 0x112c3834085801a) (w 0x16a42ae895d0b46 0x1434042815104b2 0x166c2ce80a10146 0x7bc100828d08f6)) (q (w 0x23e4394847507fa 0x90c218822b0552 0x163a042c93710a2 0x23404281ef8fd2) (w 0x163423c859900f2 0xa34121872908f6 0x12bc4af88e2810b 0x854109885902a2)))))) (q (q (q (q (q (w 0x167423a859b010a 0x214446d82570e52 0x10c414682430456 0x852042c93709a6) (w 0x214378425990b2 0x1b4603c86e8810b 0x7ba383c74d0b21 0x234146858d00f2)) (q (w 0x1f4422586f283df 0xc42379c593025a 0xf941f4877b09f2 0x1e1c06682cb0eda) (w 0x147437981210aba 0x166c2cb82810486 0x108423d858d08ea 0x10c42ce80850b42))) (q (q (w 0x8440f984790b32 0x164437882a3126e 0x3344514281851a 0x4a408e85930aba) (w 0x1bc42c882f90502 0xa342c684750b36 0xdc021892308f6 0x28c286800d02fa)) (q (w 0x6b40f7809f0142 0x165c23d86f1126e 0x10e14684790b32 0x147419488490b21) (w 0x24dc050850d00b2 0x11ec2c684750b36 0x13c14684310b3a 0x1472066c0430036)))) (q (q (q (w 0xca40f7c5930252 0x4a44154281864a 0xa0407a80790a3a 0x15c2c942cb851a) (w 0x1ac07a828d00f2 0x13e600d80a680d7 0x84402180cd00fa 0x1ac0938937042a)) (q (w 0xa342ce858d0596 0x136c378843108f6 0x2142d0842100f2 0x11e42cc84310b3a) (w 0x136c1544043851a 0x16842cc84210086 0x1e414684790b3a 0x10e37880850862))) (q (q (w 0x167404286d10b41 0x10c0ad85990862 0x1bc406a828d126e 0x1aac21086be80d7) (w 0x1a443c08678819b 0x16a206ac68b0cba 0x11d417042cb84e6 0x16a44ae82e18b46)) (q (w 0x54410982a303e6 0x1684210807909b6 0x10c0ad8599010a 0x1bc414684310b3a) (w 0x16842108481126e 0x10c0ad8599010a 0x10c42ce806b0502 0xa342c689370de2))))) (q (q (q (q (w 0xb844ae82ca89b7 0x136c10582a30902 0x2142d0842102a2 0x24dc021815b0b32) (w 0x10c42ce806b0502 0x10e378828d0b1a 0x10a035c6d70a7d 0x10e121872908f6)) (q (w 0x129a042c79d0549 0x132c2eb42cb8836 0x159c3eb862c85c3 0x14bc194865c8863) (w 0xca423d858c89b7 0xa3437881c50a3a 0x2322368c8c90086 0x7dc10946d788f6))) (q (q (w 0x70c20746f389ca 0x854109814f03ee 0x16a411088d708fe 0xa3402181bf0372) (w 0x103e49b88c90de2 0xb243a6c4790b31 0x1664164840e8edb 0x6e42d4822111ae)) (q (w 0xa3402188c9037e 0x221a207c6f1126e 0xa34464840f0eda 0x1e404f806a881f) (w 0x10c46481c50a3a 0x1ae49b86f1051a 0x107c21084e50b41 0x16640fb848700f3)))) (q (q (q (w 0x1b440d788d70426 0x6fc0dc85a90442 0x1bc414680431192 0x103c2c7806b126e) (w 0x11e4464406b851a 0x15741468706881f 0x215c15285a30242 0x1e42d084af0402)) (q (w 0x88420785990842 0x23240df81b90b52 0x1ac2c989370086 0x1bc414686d70b1a) (w 0x1b440d78487083e 0x108435d406b8086 0x3c287440f8d4e 0x6fc0dc88f50016))) (q (q (w 0x1a5c31982210d4f 0x2c00785688da3 0x8ac36bc69f000a 0x1c1e0b681b90442) (w 0x19ce33984b10ced 0x2324035875d0de1 0xdd2021c28d0086 0xbe421c406b86ae)) (q (w 0xbce17980308873 0x1652378c37f0fd9 0xd74431475d8396 0x10ac428893909ca) (w 0x79405481d10a26 0x1d74115873103e2 0x1d7623787290516 0x11a43de870506dd)))))))) (q (q (q (q (q (q (q (w 0xd7405b83fb125a 0xd04154893909ca 0xdbe428825f0456 0x1db61768293023d) (w 0x1cb23c3c07b04a1 0xdbc0e8882b88d6 0x84c108802110fe 0xa2c394822b0eba)) (q (w 0xa4c286436f88de 0x1cbc19b82508ebb 0x1c8a19bc25f028e 0x84415475d8eba) (w 0x7c40a182130422 0x11bc14582210e52 0x1ec396820e83e3 0x224c151482b8006))) (q (q (w 0xe2425884d90432 0x150c2f485dd0bd6 0x86426c48498bce 0x164c15187490712) (w 0xbb42cf853f0b42 0xdbc23788490526 0x114403742ed83e2 0x1d8e0e8876288a3)) (q (w 0x1db2424c09f0425 0x7c423781cb03a2 0x1db619882148397 0x1e74431c2930b51) (w 0xaa43e28227110f 0x7c4237828b0e52 0x221c14548938396 0x93a443c1f108de)))) (q (q (q (w 0x3d436a48a3916e 0x1da424846d59126 0x150c1c486d50432 0x17a40e585dd0446) (w 0x1b561b7846f0526 0x116c12781e505d9 0x88c14586d5032a 0x1ca444988870536)) (q (w 0x1efc2ec46d588de 0x1c6c45b83bb0ef6 0x11743d5824f0bd6 0x21a419d819508b6) (w 0x176c06581490baa 0xed43e4445d8526 0x12441a182ef07d6 0x21a42b0833b08ba))) (q (q (w 0x11b42eb86d50242 0xa4c2ea85e30bb6 0x72c1b7846f0e52 0x524449829b08d2) (w 0x5fc0694149910e 0x1ef4128824f0e0a 0x13fc21e892d03ca 0x11760f2843e8687)) (q (w 0x124221dc43b049d 0x824370837507d2 0xd1c1a4858f0876 0x117431f859f075a) (w 0x11ac2c6859905f2 0xeec2cd892d08da 0xa2c39483430b46 0x13ba1a1c55d0b22))))) (q (q (q (q (w 0x93c0f2859f0e92 0x65422d85a30776 0x4842ae83430892 0x72c0f8828b0e52) (w 0x11bc44388930536 0x5242c8836f08d2 0x9441a388168687 0x21d417681e50952)) (q (w 0xa2c39484d9095e 0x116c28142ed88de 0xbb41da83b70b46 0x16842c983890b22) (w 0x5241a1853f06de 0x864111829b110e 0x218c08f41499126 0x11bc394814910ee))) (q (q (w 0x16c20a4c1cb03e2 0x211c176c4a302ae 0x240c2f388b70687 0x17a42ed85eb0ac2) (w 0xd0a1f4c2270526 0x1d24279434383ca 0x15741dd83430b3e 0x22bc1f485910b46)) (q (w 0x89c151834104ae 0xa2c39484690292 0x72c0f8836f08de 0x72e3a985928293) (w 0x7c62cc82930bc1 0xdbe2d182930bd5 0xfa622d843d10e9 0x178a21dc77503e1)))) (q (q (q (w 0x11dc23885d70762 0x16041dd80cb0876 0xdbc0a485e50bb6 0x178a1d8c1210ac2) (w 0x5e40c083f50e7e 0x179c45b824f087e 0x11b61e3877a88b7 0xc6c3738209049d)) (q (w 0xe0c2ec83f10f46 0xa9c0c784d906fa 0x1ca43ce82610762 0x24bc2ed43b18516) (w 0x47c0b288470dab 0x95c0cb825f04c6 0x1ca4370c2a9054a 0x84a3b4c4d30516))) (q (q (w 0x1db4198815510da 0x175c3d381f08663 0x175a3b6c47308e2 0x120c194842110fa) (w 0x1db42f1844b0ee6 0x1074173802c8edb 0x54c26b841f02ee 0x10ec0ab884708e2)) (q (w 0x97c08f83310002 0x1db40d782a310ee 0x148426c83830bb2 0x179439487690252) (w 0x2b4145836f0292 0x494370402d8762 0x150a173c4d30446 0xa2c39482e7005a)))))) (q (q (q (q (q (w 0x10bc23b82e0805b 0x13943ac841f0576 0x179438781e507f6 0x51c43485d50bbe) (w 0x724290822b0282 0x211c47342e1835e 0xb9e0a1816502de 0x75412f81290549)) (q (w 0x21a417082e7023e 0x1b742ed42e18456 0x3741ca85d90663 0x21a41fd85e70763) (w 0x10ee457856104be 0x211c02283a30e01 0xb8442885950876 0x10340f842e18456))) (q (q (w 0x128c0a7815707ea 0xa2c39481e5108e 0xe0c3f4440d8bd2 0xdbc12b88a08bab) (w 0x11c42e885e28dc3 0x22bc37085608ed3 0x17a401682190546 0xa2c1b7858105c2)) (q (w 0x1da2370c1490e52 0x1da60a485e504ae 0x11dc2f188bd0bad 0x4a429081af08e2) (w 0x5242f28769054a 0x175c23985e28ed3 0x6bc24184cb0896 0x1da42f281f10842)))) (q (q (q (w 0x17a401682190dc2 0x1ca4145858105c2 0x211a0f8c36f0292 0x120a3b4c87902ca) (w 0x22d4152476d8896 0x148409481cf0392 0xb410c86e103e2 0xa2c39482e10bd2)) (q (w 0xb62c0836f0292 0x72408f879d1269 0x9843ce41f1839e 0x7c4170c2a9054e) (w 0x12c445141f18252 0x1e7414c85e9031e 0x12c42f346e18456 0x59417388470bd2))) (q (q (w 0xb8617086e10a0e 0x12bc25883b10bd1 0x7c417081210ac2 0xfc23342e790d2) (w 0x12a4109824f04a2 0xb9c2f388b7108e 0xb84257829f053a 0x1032173c86903e2)) (q (w 0xa2c3948847115a 0x12c42f443b18bca 0x47c1d885e70876 0x12bc151887704be) (w 0xdbc2c0802d05ce 0xb9e0a487290516 0xa6c2f484b108b5 0xb84173822b0f3a))))) (q (q (q (q (w 0x1604434802d03e2 0x1ca414585e506de 0xff422e402d8292 0x12c435041f18456) (w 0x23c2170c69f0d3a 0x3c2b486f90962 0xb9e17080050016 0x19d4079c09101e5)) (q (w 0xfdc24d834711a6 0x1aa435880c903ae 0x1eac027801b049e 0x6b423c847508f6) (w 0x5ec13081b902b2 0x1184025819c8763 0x10360bd87aa8097 0x6b421dc207049d))) (q (q (w 0x156a350c03908b7 0x88c3a484b10762 0x203433243b18456 0x1ad420785370d5e) (w 0x11d423d80650762 0x5ec22d814908f2 0x89c17381b904c2 0x4a407a82210456)) (q (w 0x5ec20686a1054e 0x7c417381b904c2 0xb4110822b044e 0x4e40da84ca8763) (w 0x12c16383010a12 0x11e423a80cd0d56 0x12cc25a847b0cd2 0x172432a86bd0a76)))) (q (q (q (w 0x13c1d886b90d7e 0x4a420686a108b6 0x9840bd82a70242 0x1004173818d0372) (w 0x89c11582210292 0x34a025c02d03e2 0x116c03280cd8006 0x4840bd840d0d42)) (q (w 0xb40dc82a70252 0x7c6016847b04c2 0x1a5a180c42111bd 0x1dd428b43b18eea) (w 0x2c00785690a1e 0x3c09b4401800a 0x103620180050016 0x100434d83b10d3d))) (q (q (w 0x89c02581f108f2 0x52410c82210456 0x764054402d805a 0x2c00781308097) (w 0x6e443b41f1829a 0x10061ab83fa8763 0x103e35c84b10d69 0x12ce2bd83bb0d09)) (q (w 0xa8a25ac7bb0d0d 0x97c39785378342 0xd8e1b185fe8b93 0x158e2ae82910ac5) (w 0x13407a88ab07bd 0x5243008523065e 0x158c09085f9023a 0x19563e1804d0cda))))))) (q (q (q (q (q (w 0xa4428e832f100d 0x4842fc811d0caa 0x18043e1804d0ac6 0xa4419a866d0292) (w 0x158c09085f90caa 0xcbe3e1804d0cda 0x17de2c882910bed 0xa8a197c32f0776)) (q (w 0x34a32ac239037e 0x199646782530082 0x1a7e2f982910b19 0xd8a355c3610ef9) (w 0x52430084750e8a 0x12bc336828b065e 0xca414885228d7b 0x18043e1804d0502))) (q (q (w 0x3ca370c66d0292 0x148c2a285f500a6 0xcbc27740f38522 0x112c23a83628eeb) (w 0x166431f882c8ef7 0x1dac15148078b1e 0x95c0a486010ef6 0x13409486e10516)) (q (w 0xdb23b5c66d0f86 0x166425282c9068e 0x163c049847907fa 0x7b4079853f0b06) (w 0x12bc12788cf0192 0x23ec3ba817b0f56 0x49c07a876b046a 0x19540a486010ef6)))) (q (q (q (w 0x134094828b04ae 0x1eaa079c66d0f86 0xaf4175817b0e36 0x8d421788fb0576) (w 0x1af427384e308f2 0x13b434f80f3072a 0x95c32a81490f86 0x2172079c66d0516)) (q (w 0xa2c3e188fb02f6 0xa2c23d80f28d7b 0x166414885fc81e7 0x163c04985d48bfb) (w 0x1c6e29f85830b42 0x19b40a487410c01 0x16823b5c2910c0a 0x11e42fe876b0e82))) (q (q (w 0x1a7c37081490c02 0x134094828b08f6 0x18043bd866d0f86 0x19b414580f30292) (w 0x13407a884c81e7 0x19b40a486010f86 0x3ce07985f9065e 0x3cc197c47b0d3d)) (q (w 0x4a42fc40f38516 0x1f0c02683250dc2 0x1b8633681490c02 0x1d423b5c4750515) (w 0x52430087758776 0x19b43b5836301e6 0xedc3a8477b8bee 0x1dec2b181210bf2))))) (q (q (q (q (w 0x18043e1804d0bee 0xd8c079866d0292 0xef442640f38ed6 0x16a4025833686c7) (w 0x165c0e281cf0392 0x163c04f80c48ac7 0x16842d4837f0056 0xa841d3826104be)) (q (w 0x7244a1402b86fa 0x16a2015c02b039e 0xaa4130825f039e 0x4442c383a7854a) (w 0x2cc015477b81ea 0x88c021858501e6 0x96e12d87508057 0x1dec1ee802b0b0e))) (q (q (w 0x10c2c288830a3a 0x11340fd402b8446 0x1084151848104ae 0x5941bf8385070e) (w 0x77c39685a10e92 0x11d423882850b32 0x88c2cb84ed0002 0x16140f2859f03b2)) (q (w 0x11fc2cd80f30086 0x2cc06241fb8a7e 0x14340ac8019050a 0x1ccc1be820d03f6) (w 0x1614079853f0446 0x12bc24c40b38086 0x16842c7859f09ce 0x85404f858f06fe)))) (q (q (w 0xdf40eb81e50166 0x10c2c2822301e6 0x166c239858d064a 0x2ce2c9853f0056) (w 0x80423a887903bd 0x1384273847102d6 0xdfc0c385a1049e 0x212404d858f0a1a)) (q (w 0x1ccc05982130422 0x165c07984ed06fa 0xac2cd847f0446 0x10c2c285930a7e) (w 0x57 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1026919682631073927),(5,1026919682631073931),(7,1026919682631073939),(9,657604719695413264),(10,515043509127709532471063355532),(21,554634920701091861070874910744),(22,76170628539852352141058094),(25,5050852365374812762992500056113287),(29,783720353071489158),(33,59),(34,1094498417932353582),(35,41874475133435564093121463093094916126),(37,8412557571359201657000),(38,12550848672),(40,5050926655077125077272603241701406),(42,4169428079254035619857),(43,8855364976075170578464),(51,113261375783055),(52,117659959230615),(53,1103500670391722134),(55,1139540462862344379),(56,788223404620783751),(58,1099011914909311159),(60,9002839832431151603742),(66,58337607596431973335433262),(69,1094490172065071282),(84,1026919683100868776),(85,1121529362552316105),(94,702614870398582801),(97,477900169424069408243508256798),(102,85772309971079),(106,73148498597878544135290967),(107,105558351282222),(108,9335174030107950284830),(110,1121530462130938039),(117,436899747228549145),(121,1491069),(130,123158188392481),(139,4624946526731039330177480918401192),(143,810743601982406702),(146,123706736386201),(152,873790146729820294),(153,873792345753075846),(154,873796743799586950),(155,124804368777350),(156,14905419600110310195234),(157,873791246241448070),(158,873793445264703622),(159,873797843311214726),(164,1974465),(166,107214464712872),(169,16242262243),(175,574474002033400409435051335854),(176,16242229475),(177,1035927981128999046),(185,136905573990569),(196,1053937981860438154),(197,1053944578930204810),(216,106115221553213),(222,1085466478122491934),(225,9187577558973266985127),(229,8264704358751001624605),(237,828762948898046099),(239,5111783787408652626005323712725159),(245,9335174031210683580598),(246,1089971177462849682),(247,869283245211238416),(248,8412526040113757872262),(269,1080987069898670224),(273,1515673),(281,864749957629435968),(286,508963937799643153),(300,75264635363083714307678358),(301,4612194984015327404061),(320,7121168354119737008158),(322,1573038),(324,12886425782),(325,1491118),(342,1026940026280878283),(345,6789226075725338370219),(355,463914197227544590),(357,1099011915244781735),(361,123705796304985),(362,7933045821979957477511),(364,1035945575865450695),(365,963883583378350214),(366,1035941177416278150),(367,1035945575462789254),(368,1135043461781430389),(370,1121514518809747640),(371,76171477310752275358351477),(374,5111781311830583937523975525310631),(377,1049431082355728518),(382,113263389532298),(383,128656552321179),(384,4464630041924447559718),(385,4243165518152532746269),(394,941344690761965702),(397,1013422079767593006),(401,968389380350853254),(403,1080977166776803345),(407,12215246926),(408,52592885357216585478299677),(409,8412728724089973891266),(410,68725987057694),(411,70729281732942006387622062),(412,134705611301043),(413,8892357587952331268290),(416,1139516821147680944),(417,5111781311830583955540573393682601),(423,117661972979858),(424,133055135768722),(428,1121502422503882782),(433,4612194978516896579613),(435,599232500218713724553526886600),(436,517963990832963606),(439,16912859260),(453,1121520015226929305),(455,9187505488733838868674),(456,8412683683694915035271),(462,9298240000218438680622),(463,562999986703540250),(464,9187505488733100589209),(467,7121285486748013568030),(468,481935193411280922),(472,869297544769167533),(476,8264979100320718872634),(480,58639839069350577686372486),(482,828762948696940713),(489,138553499295900),(490,508960090112655377),(497,4169401060405654323217),(500,76473708765689468830515373),(505,1121502422637977753),(508,1117027414004367540),(509,1135041812513849524),(510,1859759),(511,2535581007851665260734022372622370),(512,1135041812513841332),(518,124806650757288),(519,9298249016208954138736),(520,616563661100750440629039333570),(522,562999986703556637),(535,1080992019110232232),(536,7084252339178557669408),(538,73450877460088965743984778),(540,486447589735653418),(541,6936818046562217574567),(542,9150688575525389566132),(543,9298276039463032791218),(551,74960522101592658407694488),(552,9335137998014611202235),(553,16980091054),(554,869295345343209638),(557,465521978879489530049099808910),(558,76171477315281164759933111),(560,1135039063399416012),(561,1135039063399415980),(562,1080994218401956012),(563,116009685147786),(566,68917073748281861346967709),(580,4612231017211802476632),(581,14564352151),(582,133605831188693),(583,134706416558269),(586,1035943925054292115),(587,73148645685392346746077214),(593,9298276039463032750258),(601,1116978477884440669),(602,76166901572384150427713550),(607,1139544311555875029),(612,133055739748507),(613,508963937799503889),(614,1117027414004408500),(615,1080992019110232231),(616,977398780709625990),(618,544999333566275609),(621,8265069165717538734161),(623,75264229494205887253414082),(629,1121520015226888345),(636,963853893275631759),(638,12886393006),(642,106115020071065),(643,72542670448848202592682128),(644,14942313105852063088706),(645,9335079445721964413122),(646,80273610948638),(647,1035908187906162790),(648,7121285487298574753916),(649,9335174003719671251113),(650,1089951383434608754),(651,1080944184179867760),(655,125903880405126),(660,8597052032044659515422),(667,7121289990348647784615),(672,684627416971264024),(677,972895731106586831),(684,9150666047626010296409),(687,702641815480746012),(689,70729281732942006118916126),(692,1116972981198831736),(699,1080949679992873053),(703,1053922586415644778),(708,1974464),(714,9187347846252058771629),(723,136355885244595),(724,98967590600734),(726,837768498281513018),(727,864771402066083904),(728,15705358563),(729,927821796849270862),(730,963869287847886934),(731,80273610948698),(732,1008886590141939808),(733,136355885326525),(734,133605831123122),(736,2914729695878360252433),(737,1121502422369714342),(738,118211594018951),(739,837771247530205330),(740,58337570707452373950128295),(741,1135006073687965820),(743,846779546028163211),(744,563013732679901244),(746,4464575984433388265494),(759,544997683828563985),(763,1491034),(764,15033876576),(766,15436529766),(768,16107618416),(799,1089999759597133854),(800,963850593868234838),(801,707150362641645626),(802,76169447916704787734986908),(803,968374537145409671),(804,481935743771099215),(806,7121262966551994556588),(808,1094492920239800467),(809,869298094457725081),(810,1121502422705234089),(818,914334090999971996),(822,1573046),(825,9298249001915302977622),(833,1089939837421527130),(847,13825917006),(848,3813556050980778230162225634697355),(851,69521647212432485109850214),(853,41875732793879927379801613684080050376),(862,1089974476131958952),(864,534855080903489625480418156618),(865,94018714427538),(866,16643981377),(867,1035929630799093894),(868,544999334170386520),(869,1925312),(870,9335169527061300076717),(871,69519986937908557633470598),(872,69520060747404500412448832),(873,828762948495417479),(874,76171477310748975748841518),(875,1116991675178483832),(876,12886425774),(877,9298276039463033012434),(878,4612203982418153299997),(879,579413066993516285054074077322),(880,12214476879),(881,8965991420966902775942),(882,869295345208991904),(883,118211527385238),(884,544997684231733304),(885,8633918497494601515146),(886,9335151508261589835914),(887,851266649557827642),(888,4612231007314452414493),(889,9187523484988258820246),(890,1085473625417785504),(891,1139516820879220912),(892,1134987379708313724),(893,819735405792378934),(894,869298093920985248),(895,1139516820342284448),(896,9187573042176412975271),(897,7969961829223346929810),(898,1053958323832209555),(899,7121276479000144109688),(900,9298028306845622304814),(901,16980418748),(902,1139547611231617208),(903,869297544769192109),(904,133606032556210),(905,1139516821147631770),(906,67706745750898610778406958),(907,6752183951195412414550),(908,14430003350),(909,74961296842309258497875998),(910,869298094457921712),(911,1139547611231699122),(912,1117015867252736089),(913,783706608773414958),(914,61057616845031901366419595),(915,12483674158),(916,1523886),(917,16309330130),(918,1035923583082487942),(919,869297544702107818),(920,16711983288),(921,842274297670213779),(922,9150593984535890436142),(923,138553498763357),(924,72845750593610632733982914),(925,1116994424628682904),(926,544999332425170969),(927,563012083009732650),(928,544997684567400528),(929,544999333096259609),(930,563013732679901276),(931,102816753819802),(932,1135043453391888414),(933,977373487780929670),(934,11744886814),(935,9335151511563211866284),(936,563012083009683516),(937,563013731605774365),(938,563013732344274973),(939,9335115454170903887922),(940,616567892451844588970341572791),(941,127005270589486),(942,95667310641286),(943,139102986403957),(944,116006195052594),(945,1085473625686335657),(946,76171477310706637840039961),(947,508960090381033489),(948,73450729886136926427553966),(949,1925302),(950,563012083009781808),(951,544992735355404313),(952,134698295427128),(953,563012083009585200),(954,4612194984015260254237),(955,8412710712439907877058),(956,972895728220422279),(958,5111783787408652626005325860470984),(959,9187505493132019597506),(960,4243215057748501389391),(961,9150449853405299318936),(962,8929192521607073153170),(963,846779546229465235),(964,544997684567400496),(965,7084382990303103352984),(966,75264635363109006095352008),(967,1121515066820534441),(968,788198660441079838),(969,9187573055923462799573),(970,8966063473609245655096),(971,106115020226720),(972,8855306449626147848336),(973,4612167953620597465117),(974,7121276478999942758446),(975,74960522106096258303393944),(976,1094477526070509718),(977,123709555318944),(978,9150598488137598763160),(979,4464621029225755181073),(980,1094477526070542490),(981,869297544030929050),(982,508966136822759441),(983,123709823721632),(984,599232499111751435999570624679),(985,508950193568473105),(986,133602609111123),(987,1121530462063894697),(988,8154384215269987958920),(989,3357451553647590817806),(990,1094498968359362743),(991,517964540790104090),(992,1013428126947156118),(993,1523894),(994,1085473625619144864),(995,9335079443521531822237),(996,3948017612972643049501),(997,481939042305957930),(998,134702725243050),(999,4464621029226963206169),(1000,508966138500882511),(1001,623996742240588306150480822446),(1002,436892599530545169),(1003,436899197539844125),(1004,116004651491402),(1005,8966176068551893532811),(1006,544988887400054809),(1007,563003285842886688),(1008,128100017651782),(1009,436897547668422673),(1010,1035925232752582790),(1011,103912238383212),(1012,463919145969901590),(1013,69521204589670402503540930),(1014,563003285641101341),(1015,869297544769020057),(1016,950360688727310483),(1017,118761685926023),(1018,8486331036855090659496),(1019,69521204589668203077222534),(1020,4612194978517701885969),(1021,76473561164708137047490754),(1022,4464621031976145264719),(1023,133602676686894),(1024,1089989871509602502),(1025,8486047273240563744798),(1026,12483674167),(1027,73148646198857130159235102),(1028,616567892894588977933727752392),(1029,1121520017039089872),(1030,4612194984016132825105),(1031,130307229155533),(1032,1139544311555596466),(1033,1121529913046130869),(1034,1139544311555612853),(1035,85218325913682),(1036,626472924476854022259514900667),(1037,4464621029227030569039),(1038,75264598406563314047271062),(1039,828762947891355783),(1040,128106997809320),(1041,1040450275608510665),(1042,614085967264501865862003212471),(1043,6420115518126182506542),(1044,1058448728716075162),(1045,569508035411287266775788642451),(1046,468430992672743503),(1047,360331405596811281),(1048,1040450275608510671),(1049,4464634545523806363673),(1050,123706736386193),(1051,4612231017211802509404),(1052,534854176828931903333271257224),(1053,508960090113040416),(1054,1139516821147566234),(1055,1040450275608289415),(1056,846779545692643467),(1057,1058449279075721355),(1058,1058452027854921882),(1059,1094477526137757862),(1060,968375087236792473),(1061,563003285104230429),(1062,508960090381475872),(1063,972895730502123655),(1064,1121502422705299632),(1065,8929061901822569136274),(1066,76171514204260216671240372),(1067,1139547610493149365),(1068,75264635363083714307678375),(1069,1094498966211616915),(1070,8929070911221921120426),(1071,16242270435),(1072,842273746773524627),(1074,1121523865061089449),(1075,1121523315305275561),(1076,123709353738286),(1077,873796744135131270),(1079,8966176069101918019757),(1080,4612194984016132972623),(1081,1094478076094898330),(1083,869297544769175725),(1085,1080992019110232241),(1087,9187564044322335940742),(1088,1139544861915447469),(1089,508960090381066257),(1090,1103484725191131290),(1092,563016481593065532),(1093,1008927826257715356),(1094,97314363244648),(1095,1121502422705299616),(1096,1094493471136735379),(1098,1094477525197996179),(1099,133055471313042),(1100,1080994218402029740),(1101,873792346357121158),(1102,73449401725068866288173190),(1103,4243161012903637934105),(1106,4243165518152532975645),(1107,1121523865061171369),(1108,1139544858761240749),(1112,436896997979717657),(1113,8412728729037172129949),(1116,1135041812513890484),(1117,76171514204269013099806900),(1118,4612194984014454849553),(1119,133605831155925),(1120,8855234388183685062800),(1121,119311374639250),(1122,124801549918246),(1123,1094478076094881962),(1125,9150422813659485626426),(1126,1121529913046163637),(1127,103366643761299),(1128,76473487157030168680571050),(1129,8486470663288824971407),(1130,8486470663288824971398),(1131,1040432681274695830),(1132,9335151502765642449052),(1133,15369437304),(1134,1085473625619234989),(1136,128107534688406),(1138,614091407762745033066942742674),(1140,522480785875066930),(1141,9335174031210079281335),(1142,56219478263038699408637976),(1143,824256600088977543),(1144,8929034874177625145458),(1145,1139540461050355805),(1146,8412584591307564245127),(1147,564559297937638673671957897362),(1149,100067639132328),(1150,8412526040113757700186),(1151,623996740100554306270441963550),(1152,5111781306690915210182034161336350),(1153,4612231017210325729309),(1154,864790096045736000),(1155,58035339234529919429312576),(1156,105564861153344),(1157,105564861186112),(1158,1892544),(1159,8486466149785069477952),(1160,102816753819818),(1161,9150404799260976144438),(1162,833262149740863630),(1163,4243188036150669582362),(1164,72542412014244848996925472),(1165,1099011912761753775),(1166,614090803521236676588155125816),(1170,4612231007310761402393),(1171,1134992874514612256),(1172,9298248963432396005392),(1173,119305132736568),(1174,1974499),(1176,9298172441827256565916),(1177,544988887400030233),(1178,869297544769216672),(1180,1121523865061171383),(1181,626471413208682846405227020459),(1182,626470202364397343411522625708),(1183,1103483076057931942),(1184,7195099482442733838508),(1186,100065357152390),(1187,12886392922),(1188,138553297805468),(1189,869295345141883040),(1190,1121502421899878560),(1191,1049465171041706152),(1192,1080981022584717456),(1194,7932924193449306013726),(1195,64684283645935392755212434),(1196,8929061902373466046630),(1198,1139516820946280621)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1872411,get4 s1872411 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1872411 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3d408783a70a39 0xf74059c1110b0e 0x13b423881de818b 0x16140ec81e50b2e) (w 0x3120fdc0f30086 0x164c02185850056 0x1622015c53f0446 0x1b4c28640c58292)) (q (w 0x3142ce43858e66 0x1632015c02b070f 0x11bc2ce847b109a 0x161c14b8790889b) (w 0x3cc22680f50186 0xac2ae853f0b26 0xa1408d80c2852f 0x14fc2c980f3052e))) (q (q (w 0x167a061c02b0aba 0x1fbc2c24297906e 0xf52226c2230086 0x16742c9851d020a) (w 0x94c135804a820b 0x165c023849984aa 0x11e0c180d10012 0x138613381d90499)) (q (w 0x416142846f0209 0xa140828119008d 0x3cc27680c3089a 0x14fc11180430b0a) (w 0x3ca023c02b0aba 0x88c0218585070a 0xa12023c0470a7e 0xac2ae80470fde)))) (q (q (q (w 0x10c2c2853f0446 0x11e42f84468057 0xa140a487670b39 0x7240e7804a8187) (w 0x147408e82a1020b 0xa142cb82630186 0x466021858501e6 0x28c075c0eb0b1d)) (q (w 0x12c0aa82a1842a 0x165c08282a304c2 0x434021858501e6 0xe1601585930aba) (w 0xe14226c8830a39 0xac2c981190aba 0x46614281490b3a 0x46410c822b0ec9))) (q (q (w 0x161407984ed03ca 0xa1401585930086 0x30c08e851c8233 0x16141c2c263054e) (w 0x9322c4c2850086 0x55410846d381a6 0x97c1308005044e 0x10c2c280f30da6)) (q (w 0x16a2369c50d0b2e 0x7240e783a70442 0x1624061851d023a 0x3cc28681190da6) (w 0xac2c980430b0a 0x30c28e4119850a 0x98c068824d020a 0x165c021858501e6))))) (q (q (q (q (w 0x41422640c3850a 0x165c021858501e6 0x161412781490b3a 0x30c2ae82850086) (w 0x162601585930232 0xa6414e83a70899 0x1614061855d0b12 0x167401585930086)) (q (w 0x30e08c82850292 0x29c22382fb071d 0x109c423821502c2 0x427384e502d6) (w 0x12bc3a94161801a 0x166c49985a102c2 0x16742cb84490896 0x97c2d482270292))) (q (q (w 0x3cc021858504c2 0x13d4056828504ae 0x164c2ae811904ae 0x79412741198056) (w 0xa663ee85a082c3 0x1574086811910a2 0xa14015859301e6 0x161406183850186)) (q (w 0xa1401585930086 0x466067824c8187 0x233c2c242fb84c6 0x28407543858086) (w 0x9842d482270426 0x1574086838504be 0x3cc06181e305f6 0xac2c980430b0a)))) (q (q (q (w 0xe043f640c3850a 0x89c10980a10b1e 0x9842ae85a9021a 0x78c142826304be) (w 0x3ae021858501e6 0x16843b283890f29 0x13b410982190456 0x944041807b01e6)) (q (w 0x3cc0f1802b0b26 0x164c07580430b0a 0x52075c2850056 0xf6c19080770052) (w 0x5fc0c781930a1a 0x89c2d085a90712 0x2b407982210456 0x1614089851d01ea))) (q (q (w 0x157413182a50086 0x10c2c280f5021a 0x95c3a84015850a 0x1c3c2d481650546) (w 0x16140798211066e 0xa140a4859d0086 0xdf449c40298b36 0x12c28e816f07aa)) (q (w 0x20dc0c785630b42 0x794122859f0546 0x165c021858501e6 0xa40a4859d0b36) (w 0x30c0758015050a 0x84a014c5930056 0x64e0f288470042 0x840aa804b0425)))))) (q (q (q (q (q (w 0x60428682a102ab 0x16140798029030e 0x3ac00a85970086 0xa62c9802b0186) (w 0x54014822b0531 0x3cc14280c301d6 0xf7200ac02b0b26 0x56428640298e42)) (q (w 0x12c11282108057 0x132a061c5970b52 0x3ae0dd851d035e 0x2c4043811d03a9) (w 0xa94151878706be 0x16142d4825f0406 0x29a043c1490086 0xf5403d8593072a))) (q (q (w 0x147407a80b7049a 0x165429482a5031e 0x84c043814704c2 0xdf42ce80430b0a) (w 0x574272816b01ba 0x1652043c1490386 0x5ac043804b111a 0x167402185850b2e)) (q (w 0x21e272841f0292 0x166a058c3690b21 0x11fc21784710eda 0x5bc0d782ef083e) (w 0x5240de82848407 0x6f4101859c837b 0x65c0cc84ff0b46 0x16140ec816f0186)))) (q (q (q (w 0xa8c10884e70086 0x161414282610456 0x132c28e42038086 0x11ec075858c8533) (w 0x824470880681d7 0xe428642a1883e 0x85c12a801b00f6 0x139c03a82a106d3)) (q (w 0x3ac0d6847507fa 0x11e42c6842f05de 0x107c101817b08f6 0x5042ce80430b0a) (w 0x10c1b4858481d7 0x1dcc3ab85a28407 0xa862cd83f70b3a 0x16642c681d70652))) (q (q (w 0x11d423c847b049e 0x6f42ce8199035e 0x167c0dd851d028e 0x5ec0dc866d02c2) (w 0x6f60218585032e 0x6ac10181d70541 0x1214224847f0352 0x1dcc2d188eb0b3e)) (q (w 0xff433684750b36 0x121c21085a1050a 0x16141948587036e 0x18fc21b41ab8086) (w 0x30a150c59b0896 0x30e0218585045e 0x11f21b4c43d09fd 0x22c10b84ad0836))))) (q (q (q (q (w 0x34c008807b0e0a 0xda40f2843501be 0x5fc0ca82a700de 0x8840a4817b031e) (w 0x10c2c282610456 0x169c26485008117 0x1c6417187768703 0x16421c2c37506f6)) (q (w 0x3242cf83a78f7e 0x1eac1c083850b1e 0x165c127820908be 0x9840b083690a02) (w 0x10c2c282210b52 0x8842d4808b0456 0x11dc474859887b7 0x164c09483eb12a2))) (q (q (w 0xfe427b84cd0e86 0x66415383db095e 0x93c2cf836903ae 0x8642cd808b02c2) (w 0x16840a482230a7e 0x8842d482610456 0x1b32045c0430b0a 0xf6e130818102c2)) (q (w 0xe041ba873d0b1d 0x1eac12784cd0412 0x14040ca84af02c2 0xf6c04583b500de) (w 0x1684111853f0432 0x8842d482610456 0x164a045c0430b0a 0x864230880f0e86)))) (q (q (q (w 0xf6e0a482230a7e 0x143414f80350339 0x16841ed883f07da 0x9840b0859f0e92) (w 0xdf411580430b0a 0xe0c1c4858f0b26 0x54c480859909b2 0x1674111853f0432)) (q (w 0x233c3d585a10292 0x9840b0859f0e92 0xd611580430b0a 0x86401a84711005) (w 0x1d242d081490b3a 0x161413081610b3e 0x1cf201ac22b0086 0xf6e111853f0432))) (q (q (w 0xf6c2c7892b06e9 0x8243a480350992 0x5843d5824f0b3e 0x98411585a10432) (w 0xa5a01ac0430b0a 0x168c2d083f508ba 0x10c2c284370b36 0x168c2cd844b0456)) (q (w 0x164a14bc1490b3a 0x47441a855d077a 0x52439f859c87b7 0x1634140877287db) (w 0x18fc140c59908ee 0x6cc1f683f508ba 0x166c14b83db0a3a 0x63c0c08581054e))))))) (q (q (q (q (q (q (w 0x168c01a817902f6 0x16742d482610116 0x16140a4822b0442 0x10fc15040358086) (w 0x5ec0d3804b0186 0x10c2c2859702f2 0x16741fe847509da 0xa1423c859908de)) (q (w 0x1f9c0b0408b806a 0x60610181ac8187 0x112c02180c30b09 0x11bc2ce84750b36) (w 0x14740db88bc8187 0x6b4350850d00b6 0x94c4678207037a 0x161c0218585049e))) (q (q (w 0x11d42cd846f0b3a 0x6ce142847b0b1a 0x9ac2ae87750b21 0x24442d481b304ae) (w 0x11d42ce859b0116 0xa14021858508de 0x9b42d4408b806a 0x1472101c1f90367)) (q (w 0x1a84286805b0356 0x11bc0de859d08b6 0x11e42c682530b32 0x78c025847b02f6) (w 0x80c01a82850b2e 0x10c2c2808b0b46 0x16a40fe86ec8357 0x93c0bd8183030a)))) (q (q (q (w 0x22c2d182030356 0x10c2c28035050a 0x22e2ea858e806b 0x1ec046850d0c8e) (w 0x10c2c28251042e 0x16840b382230a7e 0x163423c8599045e 0xd4113828508f6)) (q (w 0x23fc3b886ec8357 0x10c2c281830356 0x166421084750432 0x167411785a108f2) (w 0xd4113828508de 0x135c186875e8357 0x24040b0836908ca 0x86402185850356))) (q (q (w 0xff423a81410286 0x168423c85990842 0xa14237859d045e 0x234a0d5c035044e) (w 0x18fc40d858f0ec2 0x75c0f282090b3e 0x10c2c28181035a 0x163423a816d02ce)) (q (w 0x168423c859908f6 0xa14237859d045e 0x25520c0c035044e 0x85c046808b0c8e) (w 0x6ac0c08183048a 0x11e423d85990b1a 0x89c11782850b42 0x10c2c2803502ce))))) (q (q (q (q (w 0xcba01ac2230a7e 0xd414582230e36 0x5ec1ac874d0117 0x161401a866d0516) (w 0x12341a741818086 0x12e41fe8501094a 0x22c2fe41ab847e 0x7b40d5823908f2)) (q (w 0x604488824f119e 0x13414d828b0446 0xd407985a30cda 0x34a045c0430b0a) (w 0x12842fc85010792 0x17f44a285c50f9e 0x6b40f684790072 0x2444129824f119e))) (q (q (w 0xa2c23786010432 0x19b4026829b053e 0x17e41f287028303 0x10e42fb41ab8e86) (w 0xc2c18382d50d3e 0x6ac037844908ca 0x88c29f8219128a 0x1d3c257859b0116)) (q (w 0x13414d80f30b46 0xd4336828b08de 0xfe20d5c0430b0a 0x80e3a783691132) (w 0x16842d381e90355 0x6143a7818302f2 0x3cc2d182230e76 0xa2c237804d0536)))) (q (q (q (w 0x10c2c280350cda 0x4843a185f88357 0x19b4111853f0432 0x10c2c28035009a) (w 0xb560418322852f 0x944069800300f6 0x12bc14b81830356 0x22c0c081850e9e)) (q (w 0x168c111873b0a7e 0x11bc026829b01e6 0x10c2c2866d0516 0x80a0d5c0350b42) (w 0x1d3c0d5829783fa 0x168439d8181030a 0xa2c23782230a7e 0x10c2c2804d0536))) (q (q (w 0xd407985a30cda 0x37c069408b8116 0x233c0d685010072 0x1af40bd87ab0972) (w 0x22c11c823506b2 0x13414d829f0516 0xd407985a30cda 0x34a045c0430b0a)) (q (w 0x14040b180df0002 0x1eac25c8479119e 0x8d41ac86bd02f6 0x19b4026829b0516) (w 0x161401a80f30b46 0x58e04581670086 0x58c39d893d047d 0xa6c2d1808b02ce)))))) (q (q (q (q (q (w 0xa2c02680f308de 0x161411180350cda 0x68c1a040358086 0x19b401a80f30b46) (w 0x22e14580430b0a 0x1f340b1c4750e9d 0x23ec132846f0116 0x168c1a081bf12ba)) (q (w 0xd4021858501e6 0x1432045c28b0cda 0x139a0c0c007001a 0x11320d5c4c306b6) (w 0x12c2ce88510392 0x11e44338423050a 0x13a402185850b2e 0x166214dc08b006a))) (q (q (w 0x5842cf829b092e 0x10c2c281d70116 0xa6c1be87d68537 0x2cc27f84af008e) (w 0x15743328591061a 0x93c2cb87c70586 0x5841da88cf0302 0x22c0d580430b0a)) (q (w 0xe9c2c7429b806a 0x22c0b0859f0732 0x10c2c282530192 0xa12191c29b076a) (w 0x384152819d037a 0x12c1e8803501be 0x13a4273842d09ee 0x94c12785970646)))) (q (q (q (w 0x22c0d580430b0a 0xa6c15d83d9006a 0x1664023849681c3 0x139c21284af09ee) (w 0xf2433283a309d2 0x165c07085930a16 0x22c0b0859f006a 0x233c0c0824f03ae)) (q (w 0xfaa070c0430b0a 0x115c24b41ab85d6 0x75c14dc59f037b 0x12c22c84968647) (w 0x13a419182c3085a 0x5842cf80350b2e 0x60412781d70116 0x140426184af119e))) (q (q (w 0x10c2c280e10a06 0x245c2c843238b32 0x5842cf83990b1e 0x157412980c90116) (w 0xb0a197c0430b0a 0x167c2cb832f037a 0x233c0c0824f03ae 0x140c28084c3095e)) (q (w 0x22c0b0859901c2 0x6f619180430b0a 0xe42c682df063d 0x164406987810002) (w 0xe8c183830b0b1e 0x6f42c9877f072a 0x94c2cb832306fa 0x60404581610b3e))))) (q (q (q (q (w 0x16140708503119e 0x207a0dec5990086 0xba4274401d803a 0xb3418f42df85d6) (w 0x16743e88592859b 0x13a420f84290356 0x166414d82c30892 0x93c0eb8503095e)) (q (w 0x233c0c0859702c2 0x161407085010986 0x6ae01a808b0086 0xdf41c787810b1d) (w 0x6042cf85970356 0x16642c888cf0536 0x3842818501095e 0x16140b0824f03ae))) (q (q (w 0xeca0d5c08b0086 0xb342c782f70692 0xb7c0d5858d0156 0x143414d82c3003a) (w 0x16640de80d10b22 0x5842cf80350b2e 0x32412781d70116 0x140c467818104a6)) (q (w 0x38428084c3095e 0x14720d5c0430b0a 0x167407a810507aa 0xa140a482a510a2) (w 0xdf43bf859308f2 0x165c161842509d2 0x22c01a80430b0a 0x8c1b882da837b)))) (q (q (q (w 0x219c0ab8215083a 0x115c0258153084e 0x11dc0de82bb08be 0x140428184c30356) (w 0x93c467818101c2 0x22c01a859702c2 0x114a070c0430b0a 0x14720d5c0e108f2)) (q (w 0x16342868059047a 0x5bc0d6847b0036 0x16741328587083e 0x84410a807d01b2) (w 0x9b42d4845302a2 0x10c2c280e104d2 0x125a06cc0350116 0x29a0dec59f08ea))) (q (q (w 0x6f211ec395074a 0x54410881d7108e 0x9a413685a908a6 0x6ac2cc80430b0a) (w 0xd406c84e5095e 0x5206cc0e10116 0x22e2070c593066a 0x29c10986f303ca)) (q (w 0x3841ca83a50357 0xd4021858509ca 0x6f606c85a30116 0xe541d281ab09c9) (w 0x7940ec83fa8357 0x168c06188b88537 0xb3604580d9095e 0x3442ae80b30fad)))))))) (q (q (q (q (q (q (q (w 0xb34100824d0b22 0xdf4272835d0536 0x6ac2c981bd0a1a 0x161401a808b01b2) (w 0x4343f640b38086 0x51c0aa8210837b 0x13941ae88b90536 0x16142cb80b30326)) (q (w 0x36404580350086 0x70c0a482848167 0x2c2166c15902ba 0x64c2c7859f06fa) (w 0xb3410a80a3011a 0x1614045803509ba 0x1472058c0b30086 0x11d402c859b101a))) (q (q (w 0x107c217816f035a 0x16a2166c59d05de 0x11bc07582cd084e 0x3642d1847b0b1a) (w 0x2c428680b309ba 0x22c01a821103b2 0x382075c0430b0a 0xd410a80eb047a)) (q (w 0x2c406c85a30116 0x112c0fd859a81d7 0xe9405380870426 0x21fc070859d072a) (w 0x168c0458035050a 0x3ac05884dd01b2 0x34427040878166 0xd423788588163)))) (q (q (q (w 0x22c059808709ba 0x30c1fd408781d6 0x10bc25787cd057a 0x161423c84e909ce) (w 0x168c04580350086 0x2ce043846f01b2 0x139c2cc84af092d 0x167c0eb847908ea)) (q (w 0x2cc0a888470422 0x22c01a80430b0a 0x1441f540b3810e 0x3742c883bb002a) (w 0x157404582851272 0x211c4288263091e 0x1614433816b02de 0x3642d180350086))) (q (q (w 0x2cc142893901ba 0x166a00ac0870116 0x2084238858d117a 0xa6c28e82bd085e) (w 0x21dc38781c9035e 0x167400a872f0b52 0xa140a480dd1272 0x10c2c280870166)) (q (w 0x3642d1808b006a 0x77c0ab85a8802b 0x165c0a4826104be 0x22c01a80430b0a) (w 0x21e03d825480a3 0x540f180b38426 0x22c01a80430b0a 0x168c13481b2802b))))) (q (q (q (q (w 0x36603d82128187 0x22c0f180350165 0x932059c0430b0a 0xa1206cc1e301b2) (w 0x161413180d10056 0x1642015c08b0086 0x22242d140e19206 0x128a075c0150b42)) (q (w 0x1084075859f118a 0x16a41dd81570b32 0x98412f85a30b3a 0x168414284530292) (w 0x15740a78257002a 0x22c10885910056 0x161412a80b3006a 0xeec3c840eb8086))) (q (q (w 0x1644015855d04ae 0x10c2c282550166 0xd4045821101d6 0x84407581510186) (w 0x22c01a80430b0a 0x6b402c851c8057 0xa62061c1af036e 0x70414c40eb80b2)) (q (w 0x11ec2c680eb035a 0x161c04581510186 0x10840218585107a 0x30e00a85a10b32) (w 0x163c2c6863f1035 0x1434051847b08ea 0x542d085990186 0x54401a82150166)))) (q (q (q (w 0x11bc2ce84790116 0x7942cb826d0096 0x161401582470116 0x7428640c38086) (w 0x1664474859a81d7 0x1d240eb847908ea 0xac0f2859f0186 0x5402185850116)) (q (w 0x5407085a08187 0x98c2ae85a30b3e 0x794061828508a6 0x22c02185850056) (w 0x17442ce402b84ae 0x30e25882570292 0xe1a070c4b10ba1 0x6ce00a85a10842))) (q (q (w 0x10c2c2802b049d 0x80c0cc8368836f 0x58424b859e83f7 0x10c2c2808b0056) (w 0xa8a123c1b703ae 0x163214cc02b006a 0x121c28e84730652 0x91c14c81af020a)) (q (w 0x161404585970b0e 0x3142ce81b70086 0x1b2c24b41b38366 0x6dc0eb81b3052a) (w 0x22c01581610b3e 0x3aa0d9c0430b0a 0x3ae04580350072 0x107429f841f09a9)))))) (q (q (q (q (q (w 0x28c011809b0b1e 0x168401a815d042a 0x22c0d98599002a 0x91e14c8284836f) (w 0x7ec2d183bb106d 0x3442ae8591048e 0x76423c81b70a1a 0x542d0824f04a6)) (q (w 0x6cc2cc859f0166 0xac0b081530b36 0x11fc02185850116 0x1664062859d08e2) (w 0x1e424141b38366 0x13fc22484710b32 0xd41a081af03f6 0x1d2412781d9095e))) (q (q (w 0x540b0859f0366 0x10c2c2808b0056 0x20b42c7407988fe 0x6b40ac820d11aa) (w 0x3ac0fd83810b1a 0x11fc0ec80b308f6 0x1b2c31f85a10842 0xa1423c8599049e)) (q (w 0x6cc3a4825300f2 0x5404581610b3e 0xe1c01580430b0a 0x8403d850c802b) (w 0xfc12582110426 0x22c01a80430b0a 0x30c2d0402b802a 0x1e62d1859f00a2)))) (q (q (q (w 0x1c0425781ab0395 0x16c403c8343094e 0x8428681870b36 0x114c2d182570426) (w 0x5ac0ab82630aba 0x69c142825f0b52 0x10c2c282510322 0x22c10880150056)) (q (w 0x17542d04079806a 0x11cc3de858d00a2 0x62429f858f088a 0x2439980a100fe) (w 0x16a40ab859900f2 0x644142845304be 0x84c12881a7011a 0xd402185850422))) (q (q (w 0x14601580150116 0xa8c0c781051181 0x9140d382850292 0x28c02a858e80f3) (w 0x11cc28685990b1a 0x1e410a818708e2 0x23dc2c081490b3a 0x14740f1818103b2)) (q (w 0x91401a82a3020a 0x16142cb8051002a 0xa02059c08b0086 0xa940bc85a30542) (w 0xa8c0a481af0b3a 0x166c00a8245006a 0x22c02881e50166 0x2cc10180430b0a))))) (q (q (q (q (w 0x52404581d903ca 0x91401a82a3031e 0x54021858500a2 0x4b41e680ee8167) (w 0xdc0538395071e 0x1632061c0b70002 0x11cc2c7859900aa 0x14340c480a308e2)) (q (w 0x2dc45c80890186 0x2cc27484e506ba 0x7542c0851d02de 0x16740c788f7020a) (w 0xac0a482a3054a 0x60412281d903ca 0x14403c821503c6 0x165c0218585002a))) (q (q (w 0x1f82059c0350116 0x18fc2c781770592 0x16642c680a3002e 0x11e423d83c10096) (w 0xa140bd81850346 0x60403c82150166 0x1440f281e3048a 0x10c2c285970056)) (q (w 0x5600a808b006a 0x12a015c0a10425 0xd6109821502ae 0x13ca028c2450545) (w 0x24e203cc3af0f6a 0x22e427440b39176 0x49c15440c389ca 0x8bc20640eb846e)))) (q (q (q (w 0x9a41284177844a 0x6ae44280748303 0x154c005800f0a81 0x15fa0d9c553000a) (w 0x1a64007800b000a 0x72e0bd88ce836f 0x91e00780050265 0x8ac113840d0945)) (q (w 0x2c00285b28503 0x16b214cc65f001e 0x12e427242a18086 0x10c14785ec859b) (w 0xba6132824e85b7 0x153a17bc26509fd 0x151a047c095011e 0x16e204ac6150fba))) (q (q (w 0xc1e005800f000a 0x43e087810d0a31 0x151c2c280910c21 0x151404885f48617) (w 0x40c297408f811e 0x1a24183432381fe 0xcbe13982a4860f 0x227a1acc00f11e1)) (q (w 0x78440843878706 0x26404e81328733 0xe8e21388a68133 0x521d3c2870029) (w 0x101427143af8526 0xae436d43b38812 0x5821e0c2b1055e 0x12a21edc26102fe))))))) (q (q (q (q (q (q (w 0x1f41ba43ed83ca 0xff4222818887eb 0x1016164831887f7 0x942211c1470f05) (w 0x1fc42564437819e 0xe94273443983ce 0x12b42de834e874b 0x9d411b85b4887f)) (q (w 0x46c28282a70552 0x6fc0dc85b4846f 0x184211bc2370a0a 0x8d4273444d8086) (w 0x643a54453897a 0x7e40ff80c1017e 0x2fe25c85008033 0xfbc1f883c70efd))) (q (q (w 0xc8619087728183 0x77a1f7c08f0b1d 0x21ea23fc1c303ee 0x120e38682cd05de) (w 0xb3405f82ef0f8d 0xbbc27344858e1a 0x125e42b84c5085e 0x13260f981f90421)) (q (w 0xb4e44482d30d91 0x83a26ac15112b1 0x660f981430032 0x7ce2bc84b10af9) (w 0x137635f87df0d09 0x2102270c17b0095 0x34424c44f78306 0x9540c8827e8a53)))) (q (q (q (w 0x2224348427f84a2 0xc9429a454583ca 0x181a193c3270a56 0x22e079808b0522) (w 0x14fa079c48f09cd 0x24e1b2808f0126 0x91e0a6800b048d 0x123e007800b01a5)) (q (w 0xd62295c37f07a9 0xc9c1ef43598d3a 0x153e09882108a6b 0x1a022a9c0050016) (w 0x14b22b1c6b9076e 0x168a2bcc53b076e 0x55c4ac4335866a 0x33600080cc8b13))) (q (q (w 0x165e005804b0301 0x154a017c02f018d 0x4d42a745538152 0x1666136886e8a9f) (w 0x16e221bc1e3086d 0x139a2cec0d1019e 0x3c2af459f8536 0x145a2d3c00b000a)) (q (w 0x16a60058005001e 0x13922dec26d1209 0x63c12345d5897a 0x80c0e880a88c0f) (w 0x1eca0e8c2650e16 0x41c28d463f85f2 0x9cc3a746a181fa 0x3c2a94273828e))))) (q (q (q (q (w 0x20e44244553829a 0x2f428e46cd813e 0xd8c32c40bd8d42 0x27c33886770ada) (w 0x19660a4839c8adb 0x189207cc0f90ae1 0x40c2a445718086 0x45429f46778212)) (q (w 0x3c47e46a18212 0x40c07e853c8da7 0x14fc086855c8de7 0x1a6c2d4410d8de6) (w 0x15341c486668b53 0x1b4e33d86d28de7 0x12c380c24705d1 0x44c28d47058e16))) (q (q (w 0x15ea087c10f0a7a 0xf542b143bd877a 0xef435f45638af2 0x73c08e894c877b) (w 0x5bc42380b28af3 0x1cf6113814302ca 0xf7c37983250ab1 0xa22acc3d907ba)) (q (w 0x44c29f40298e6e 0x40c28c4107820e 0x1bd2083c1070a3a 0x236c0544113844e) (w 0x1ef422284348a33 0x2424a807b112a 0x64c1098157014e 0x21ba21ac1e5108e)))) (q (q (q (w 0x4143fa451d84c2 0xdec01288d48de7 0xdc420e46f5842a 0x88405482808e7f) (w 0x50c17684548e93 0xa06110828085db 0x11743a5c41b0b61 0x79410987a10456)) (q (w 0x28405181368e9b 0x1d7e02186228eaf 0x19c433786730d91 0x1622337c6750e42) (w 0x76419b45898286 0x19ce4728460866f 0x10bc15e82ef10a9 0x8ac3fa81d90166))) (q (q (w 0xb9c36486968ceb 0x7642d486d70096 0x1d9e06f80cc8ecb 0x1d3a3b6c48b0949) (w 0x1db438647719152 0x9dc440476d8972 0xdec17183aa8ee7 0x59415142e386ea)) (q (w 0x1dca3bbc2110fea 0x10f613b8459087a 0xfe21dcc3b90c25 0x4ca035c4cd00d6) (w 0xabc24a82270326 0x111440a87bd048e 0xfc385847d0a3a 0x9940b081e504a2)))))) (q (q (q (q (q (w 0xa9c3b3813287f3 0xe14280449580de 0x73c379438580d6 0x8540b2804a899b) (w 0x99438583410426 0x65404184948de7 0x5843de8251031e 0x125613281e507b6)) (q (w 0x1d9e28282750b51 0x3e00781310b85 0x1dee011837109a1 0x14e23bfc19903a9) (w 0x76a3c1c6b707aa 0x9f442841db812e 0x25623c8c14102de 0x1cb23cac73103be))) (q (q (w 0x5a436647b3804a 0x27c1ba82150696 0x1fd43d8895882d3 0x1ab420788e88d9b) (w 0x106c25147b18d6a 0x11c40f28847066e 0x15ce2b985a68f6b 0xba4128882b0d85)) (q (w 0x99438588dd0096 0x24e405b86f28b4f 0x1efe1148265054a 0x8ac1e0813d0e91) (w 0x1d0a09ec51f044e 0x1d260d986d705ce 0xbca17fc30505fd 0xebc3ff417582ea)))) (q (q (q (w 0x24e102809285e7 0x10f2353c6970d4d 0x1f43c3443d828e 0x6ae0ec81aa8f0f) (w 0xfa2016c3af0059 0x7e400c43e9828e 0x2ce11580b28033 0xd0a0efc73103bd)) (q (w 0x1cc423f43438286 0x172611085c888ff 0x1f5e43b818f0f55 0xb9c2b9844b0ea9) (w 0x1d560db85a90b96 0x1ec635b87b10d49 0x7e2e2801f0f09 0x1c022e2c195048d))) (q (q (w 0xee43ee47018152 0xf6402186230a8e 0x1e161fb850e8773 0x6223eec0431231) (w 0x73c37247df831e 0xcbe110832e8dcb 0x18523f0c44b0d19 0x89c1a047ed8086)) (q (w 0xa0421a87f48fe3 0x10d623881e50a3a 0x17140ca81d10fe1 0xda4385883d04a2) (w 0x1d2c10b419584ca 0x34c008807b092a 0x584128803f0312 0x12920e8c26503ca))))) (q (q (q (q (w 0x112c3c4474b855e 0x1ffe11089348fe3 0x1842401c0430c3d 0xeec2b248079196) (w 0x2294311480d8c26 0x15ec35f86850966 0x233c0688134901f 0xbea40dc7ab049e)) (q (w 0x89c15042fb83c6 0x9c413a86d6903f 0x98412f86d69057 0x98412f8358905b) (w 0x14005800e9073 0x97c39e814d0a32 0x65c115873109a6 0x50c0b780b2801f))) (q (q (w 0x171402582e88167 0x1c2c1b481fb08b2 0x5840c78280829b 0x884150451983ca) (w 0x101619484048e7b 0xa0241fc7b50ed1 0x1c12420c1e504c2 0x9940b082a7031e)) (q (w 0x10742f04855865e 0x75c05388e90046 0x84410a812503c6 0xe742f485e30962) (w 0x5940b785e70e4e 0x89c0a181bf0e12 0x151434a485782a6 0x48c39b85350d26)))) (q (q (q (w 0x11ec0d6801d014e 0x8540f18263048a 0xe740a889590422 0xa8c12b814301ea) (w 0x151611383af10ae 0x17a42f180e10bd5 0x29a42fc5e70bca 0x91403e81ad003a)) (q (w 0x217c0a88211042a 0x1514075812104fa 0xa8c12b81410286 0x151611383af10ae) (w 0x178206ac0d50cd5 0x49423885431066 0xe742f485d90962 0x6fc38485e70bca))) (q (q (w 0x19ae2a28143075e 0x20ca42bc4750739 0x17642f085430962 0x179c2f285e90bd6) (w 0x215c07584751067 0x11c43358545075e 0xee430a40eb8a8a 0x15163a483068773)) (q (w 0x10c1dc466b8432 0x1a240dc87548773 0x1a260dc804b03b2 0x1a2634482b3049d) (w 0x184c30883030c41 0x10c00a86890aca 0x84a181c29f0e6e 0x1a2606c821112ae))))))))) (q (q (q (q (q (q (q (q (w 0xb8434e88e90d2d 0x1a22170c1d70096 0x1fc434542b38566 0x1a2634a868f0d1a) (w 0x1f7439087650565 0x1a2639081af0d12 0x1c8434487830d25 0xa7c0e283030236)) (q (w 0x352181c0f50372 0x5ec22d805d07ba 0x3d41dc873701ea 0x8a4096866b0e42) (w 0x24a41f1840e8773 0x1d0c0d943e389b2 0x158c1f1440f85ce 0x1a3c244868a87c7))) (q (q (w 0xf8c26cc6950d22 0xf8c26e869287c7 0x8a439083b9023a 0xc0c38e82a30432) (w 0xebc1ce80eb01ea 0x12c17086988607 0xe7423c830285c3 0xf5430a4303875e)) (q (w 0xee6021861f0a4a 0xf56308837f0c29 0xc0a1dcc0430772 0xc0e1d7839d08ea) (w 0x60c069807b041d 0xf8e12782510342 0xa8c1d882e10565 0x3ac1d78833005a)))) (q (q (q (w 0x186a159c303024e 0x1874312861f0fe2 0x232c24444dd8086 0x1894310861f0c36) (w 0x1d7c2b1c0430c22 0xc0c09382b30cd7 0x11cc2e085d68567 0x75404888450192)) (q (w 0x11d42ec85210a86 0x19ac01680150546 0x3ac07a83af0566 0x7561818129024e) (w 0x17ac159c3310ac1 0x11e42ec85810bce 0xebc181812103aa 0xb9c3a985ca83ab))) (q (q (w 0x97c13083070ae6 0x1592181c25704c6 0x184431286150de2 0x1a2607a83318086) (w 0x1a2413882750541 0xef427a43038606 0x112c41586bf0d26 0xc0c35f86b70d62)) (q (w 0xebc1ce847504ae 0x16a2181c1d501d6 0x6dc17385cb0ba2 0x174612b825f04c2) (w 0x20b43af45638ac6 0x11d408f45638ac6 0x158c335825f04c2 0x97c130811e8ac7))))) (q (q (q (q (w 0x158c23c86898e4e 0x3ac0ea8303024e 0x11bc39340eb875e 0x13c41dd81f283ab) (w 0x7ce278868309ea 0xc1a075c14901d5 0x8843838303881e 0x6e40df82a50432)) (q (w 0x13c623a85d0881f 0x1512207c1bf081e 0xaa41308219044e 0x103e2078797054e) (w 0x97c23a8755060d 0xaa415283b1037e 0x103e1ce840f0452 0x1b4439086e90b51))) (q (q (w 0x8840b687070372 0xa9415386530432 0xa5423c840f04c6 0x103e1d7839d01d6) (w 0x17460dc81bf0e79 0x2f429780f90b25 0x2f60e2875f0772 0x1c8426c810d0051)) (q (w 0xa440786ba8053 0xaa411484790cde 0x1b243534029817a 0x9c42d486d705ce) (w 0xa439085d1054a 0x2f623c81b9037e 0xb9c353837f0d91 0x14143b383070dae)))) (q (q (q (w 0x11e405e8653046e 0x2f601481bf0372 0xa9c1548275103d 0x103c01480bd0f2e) (w 0xa607583af073a 0x1ba205ec3af1065 0x6cc2d485b50706 0x86411087070da2)) (q (w 0x6e40df8295054a 0x3ac05e81bf09e2 0x1ebc1da8836817b 0x17942f485eb0636) (w 0x11c423c85e30bce 0x3ac1d787a5017a 0xebc36a40bd8052 0x3ac11482a504ae))) (q (q (w 0x11d43f881b681f3 0x6fc2d481af0d4e 0x11e4086c19704be 0x1c2407c81bf105a) (w 0x2f411482a504be 0xa9205ec0eb075e 0x3ac05e8263005a 0x13c43ce40bd8052)) (q (w 0xa9c1548261044e 0x2f607583af017a 0x174415281bf0ac5 0x2f41d7872708f2) (w 0x122430f40f981d6 0x8de02186250c42 0x31e1f88315018d 0x8dc18ac0430c35)))))) (q (q (q (q (q (w 0x6404d80c706fa 0x7140df827d03fe 0x6611482a50372 0x1a9c17382d306b1) (w 0x6413887670e12 0x11e40dc81bf0052 0x95c1d780bd0e4e 0x3ac07c8229054a)) (q (w 0x6402188ec8033 0xa5410280f9015a 0x6605e802907b2 0xaa411480bd0cd5) (w 0x1c9c23c80eb0032 0x21200cc3af017a 0xa6089846f0d12 0x6401487c503a9))) (q (q (w 0x1fd200cc3af01d6 0x10d401683430f6a 0xa9a014c1e5024a 0xaa2042c2a50a32) (w 0xa40428841107e 0x17244234029873a 0xff422e80858946 0x183a014c1e50052)) (q (w 0x18543e880bd88f6 0xdac16480bc818f 0x184430d88070616 0xebc01487270086) (w 0xcb428440eb8032 0x10c198862281f3 0xa4075811b024e 0x11e407a8019075e)))) (q (q (q (w 0x641d780290e4e 0x49613a86fc8227 0xd3c46182bd005d 0x7fc0ed88ef0956) (w 0x6fc152820103ba 0xa8411482a9038a 0x8a415481bf0372 0x44c23c85b101d6)) (q (w 0xebc014872708ea 0xbb43fa40298032 0x16c40f2845d08de 0xa41d781d508d2) (w 0x66014846b0032 0x17ac2f087f10bc5 0x6bc1d785e50bd2 0x1a54070868c8053))) (q (q (w 0x217a017c6910d1e 0xe7401680eb8362 0x2222089c029075e 0xffc24041b1877e) (w 0x75410e84d683ab 0xa8c12b81b103ab 0xb1c26581af036a 0x1584290832900a6)) (q (w 0x174c2d281210252 0x14820edc4b10842 0x1a2437281ff8996 0x76c15482a5035e) (w 0x1794210839d0b02 0x175c01685eb0bce 0xe742f485430bc2 0x44e0898473075e))))) (q (q (q (q (w 0x7942d883370945 0x1e61dd807883b7 0xebc2b085db0bd6 0x1f6c06882570192) (w 0x20fc01581310546 0x14741408193108e 0x44c0f283c103b6 0xae441241138032)) (q (w 0xb8412741db8556 0x20da102c1bf0346 0x1be428a8517076e 0x167406886430afe) (w 0xac10881a1049a 0x87612182e10c8e 0x1ac433388bd0a71 0x4b410e86bf0d6e))) (q (q (w 0x6bc0df81c5053a 0x150210ec47b0762 0x1642af86f9124a 0x9140a881ad00e2) (w 0x15ca038c1e305c2 0x5442e581b3124a 0x95c01780710422 0x1d42017c26304be)) (q (w 0x1afc35b86b1077a 0x98c096802f0d26 0x6410e82a304ae 0xbe07a81130762) (w 0x1a8c33087a70a65 0xec414e820480e3 0x112c0f942058226 0x1c612b807103e7)))) (q (q (q (w 0x5440db80e106b1 0x75211bc211043b 0xb1c0d88329036a 0x15d429984b10842) (w 0x192c35185570cc2 0x13c0f986af0b7e 0x914038821d035a 0x1c612b847b046e)) (q (w 0x23433480530969 0x172c0a8821508f6 0x54038857d0a76 0x8440eb87b080e3) (w 0x1c603885a902a2 0x199c02987bb0d09 0x54410a847b011a 0x1c441685390af6))) (q (q (w 0x48410282a304be 0x5407a802f0252 0x20b2017c1130762 0x97c0df8709021a) (w 0x67c01782a50552 0x1f3c183402f8226 0x1b4438385a90366 0x88410c82950372)) (q (w 0x19cc0ce4071844e 0x1eac12780db0412 0x5ec153812d05f6 0xb741d5880081b7) (w 0x67423082bb057e 0x36c02e806d00b6 0xa9c2a2817b08b6 0x1c411382210432))))))) (q (q (q (q (q (q (w 0x984181406d805a 0x89c110821900da 0x12cc2ac406d805a 0x36c22d811d00ba) (w 0x1b5c08182a702f6 0x1a4c35f855b105a 0x89c016807100da 0x6400a802f0442)) (q (w 0x1fc42d4402f8226 0x6fc0d786a7036e 0x794042405d8372 0x11d42d8802f08ba) (w 0xebc075402f8226 0x8a442481e50052 0x1a5a014c019005e 0xd642d4804b0602))) (q (q (w 0xec40a886d7036e 0x8540a781d90052 0x8a442481e5013e 0xe72014c019005e) (w 0x943e0806d875e 0x27c10a81650e5a 0x49c03640258452 0xa423a80250552)) (q (w 0x9600c802f0452 0xa60cf805d0e11 0xbe01281af09b9 0x50413e8121018d) (w 0x1c640684f480bb 0x1742d6808584ea 0xa415482a304ae 0x189430e844b0842)))) (q (q (q (w 0xa601287290086 0x17622581af0f11 0xa8c12b827100e1 0x1874225802900ba) (w 0xc5401280430c4a 0x17bc3454029804a 0x47409085550a62 0xa4401405d8236)) (q (w 0xefc2774029804a 0xcac07c40c7896e 0x112c12e81390902 0x6d42d5860b0c2e) (w 0x159406380710fe2 0x247409481210a4a 0x8a422584210432 0x89c11085ad031a))) (q (q (w 0xa9c12b808480e3 0x16b4225802f00e2 0x9401482270442 0x10c30e40298086) (w 0x942b880250052 0x944018025062a 0xfc2014c0250ebe 0x11d4394402f867e)) (q (w 0x96014802500e3 0xa8a014c14309a9 0xa8a042c2750372 0x112c45e81af0fce) (w 0x175c09485210962 0xebc2f1839d0bce 0xdbc012847108ee 0xebc016839c818f))))) (q (q (q (q (w 0x1792063c0c7005b 0x9423c80c7075e 0x89c2c440c78e52 0x9423c80c681b7) (w 0x10341ed813c818f 0x1ed405180a10946 0x11e43a682ed066e 0x3ae394847103ca)) (q (w 0x11e400c8025018e 0x1e8c01740c7804a 0xd420e82cf06e2 0x141c0a2815702de) (w 0x73c15282a9032e 0xaa4152839d0d12 0x11c40a98477075e 0x1ca40638019004a))) (q (q (w 0x640758729005a 0x660128479004a 0x17a2016c8230585 0x9423c8019075e) (w 0x89c01440198292 0x8a43b78542804b 0x80c0fd88770432 0x17942108265066e)) (q (w 0x1cd43f440298bd2 0x4a40ff402f8bb2 0x175c379808d005e 0x17a42f2842108e6) (w 0x10f43ce82a3035e 0x9941d785d90052 0xa61d785e10032 0xba410483810709)))) (q (q (q (w 0x50443b845f0b8a 0x654101836903f6 0xbe132870b066e 0x17842eb87a70a41) (w 0x13341d785e50bd2 0x99438581af053e 0x64014802f08e6 0x1c741138704818f)) (q (w 0xbc21e80c70682 0xa600c82650052 0x1ffc15282270299 0x641328029054e) (w 0x31e15784948053 0x11cc2d881890f7a 0x5841fc8251007e 0x64132802903ca))) (q (q (w 0x114406f85a68053 0xcbc0c083370442 0x1c2c1f487050096 0x622075c2650ec6) (w 0x944256803f018e 0x11a40f281610b62 0x64132802901d6 0x7ec0d1872e8053)) (q (w 0x1e0434040c784ca 0x199a075c6710cc6 0x3e63c485390f5a 0x3ae07c80eb0d69) (w 0x3ac354805d0d49 0x37c281844908f6 0x7140d78721025a 0x14ac009405d84ca)))))) (q (q (q (q (q (w 0x190438a85170ad2 0x3d40cf805d0136 0x1ec3978183038a 0x60414f85c9041e) (w 0x6fc0dc804b03f6 0x64132870b0052 0x4c09083e28027 0xa7c0dc81bf0096)) (q (w 0x6401482650e16 0x16e43fe85b28027 0x17628b850f0ad2 0x17402d805701a9) (w 0xe40e580f50e42 0x15c09080d280af 0x72c22d803908f6 0x1c140ca84490b8a))) (q (q (w 0x1c74114822706d2 0x99438580130682 0x234a009c0290032 0xba422d82090702) (w 0x89c1b481950b8a 0x11ec06383410e3a 0x15e23a82650e16 0x4c15387ff03f5)) (q (w 0xa423a826500ae 0x115438240138032 0x16c440881a702f6 0x4c23a81e502c2) (w 0x64132802908de 0x1fd2014c7290027 0x2a42534057878a 0x1dcc27f840d080e)))) (q (q (q (w 0x48c3f1852480bb 0x185430787e90616 0x3d402186110c36 0x10c1ea8622818f) (w 0xca441740c7818e 0x186c30785250592 0x200c2268043002a 0xa423d80c70252)) (q (w 0x4c15040c78026 0xcbc01486ff1296 0x183a063c019018e 0x11ec02186151076) (w 0x356009802901ea 0xf84193811d0aed 0x11ec06a868f07ba 0xa8206ac02901ea))) (q (q (w 0x3ae19786ff1296 0x64014801301aa 0xdd40eb876081ab 0xfdc04f82291092) (w 0x188430d861d0a8e 0x3541be83890086 0x4c01480c708ea 0x4c3af80130fda)) (q (w 0x5a44ae85ac81f3 0x10c2a382290236 0x1fb400c837d0712 0x4c07c88150ebe) (w 0xa406384750b62 0x4c07580d50032 0x183a063c0190052 0x161429286130c7e))))) (q (q (q (q (w 0x4c021847b0c3a 0x31c094802908ea 0x64014801301d6 0x4e0a480131006) (w 0x1cd42ee883b0bad 0x11c401783af0bca 0xa6009801908ee 0x17a42ee87430a85)) (q (w 0x12bc10c8229075e 0xfc0c486ed0e1e 0xa40f2816104a2 0x64009847104ca) (w 0x2152014c72901ea 0xa9c15281fb044e 0x31e394832f04ca 0x6400984710052))) (q (q (w 0x16041c385da8053 0x17642f485e70a86 0x11c40e8802f075e 0x49c09080190026) (w 0x11c406387290052 0x4c23c80190026 0xaa014c01308d6 0x5ec123402b83c6)) (q (w 0xad415781da805f 0x12a41ae82e2818f 0xd3444881e70142 0x19dc350858681ab) (w 0x18f4244863881d7 0x436014828481f3 0x3e631980f90c6d 0x3e2089c26b0499)))) (q (q (q (w 0x3e60148015050e 0x45630481150a8d 0x128c42381a70f99 0x7941fe891b08ba) (w 0x6ac25141398782 0x4f60f287db0b62 0x5160f286cf0f41 0x186c2a3821f0f9d)) (q (w 0xa402186090c3e 0x18e41c48488829b 0x152431986370c7a 0x53e0148015050e) (w 0x5a609e80d1124d 0xa40a781390509 0x6361d38608829f 0x53c0a641958086))) (q (q (w 0x53e1d38636829b 0x10841fb82c50815 0x18e431a809f06f2 0x54143862b0c66) (w 0xdfc142814f08ea 0x53401480f906fa 0x1ccc363886081f3 0x27c38b419d812e)) (q (w 0x4f406885668357 0x6c62c385af01fa 0x14342ae80d10279 0x4460d881110212) (w 0xf0409b845d0a9d 0x15b41bf81690363 0x34421f85b108e6 0x27c08881b1027a)))))))) (q (q (q (q (q (q (w 0x79409c8145033a 0x6540a6802901f2 0x20ec31440f98052 0x9b42cb411188f6) (w 0x3ac088414d84a6 0x60448341118052 0x245c2b3416984aa 0x5a406480cf0c5a)) (q (w 0x6763f480d68303 0x67c046809f0c56 0x34421841b38c66 0x60c3188151029a) (w 0x5440c041b5842a 0x78c015820f0c56 0x88c0d981b50b5e 0x13dc21b85ae8303))) (q (q (w 0x60408841b584de 0x9b41c041118052 0x544483800b029a 0x85439981d9026a) (w 0x27c1ba82230426 0xdfc1c4862b0a92 0x606313863106fa 0x60408880fd0029)) (q (w 0xa431c81b50ace 0x54448a88468223 0x9a41368039091e 0x7940c1816104aa) (w 0x18ac048819c8303 0x540c085af01aa 0x18c40cf83d90a92 0x6061d381b50c66)))) (q (q (q (w 0x60411181b30425 0x21220c0c1e5074e 0xe2431585490446 0x4440f2818106fe) (w 0x3e4014810d074e 0x53c0218029031a 0x5fc2cb40f98052 0x78c0994111829a)) (q (w 0x21820a6c25304a2 0x6ac2a040a18142 0x6140f18254829f 0x4fc056824082ff) (w 0x31c0a7854f0276 0xea431440ad86ca 0x18ea063c6350c5a 0x3e607c80290d8a))) (q (q (w 0x1fda09fc4750b61 0x53e1a882bd06a6 0x3e607c846f0219 0x532086c14f11a9) (w 0x4f40d8414d8b9e 0x2b60568640827b 0x216a0a7c46f0db1 0x11740c940818102)) (q (w 0x7e001801e8303 0x63615d84570ff5 0x20220cfc42d10c9 0xd3425641ab8976) (w 0xaac1b941b183ce 0x1d5c32841b3855e 0xfba0dac153026e 0xe540d940938126))))) (q (q (q (q (w 0x746355878c839f 0x139c0b9878b094d 0x187c12d862483ab 0x10420edc5650c3a) (w 0x79e1ca87930696 0x7ce1aa83610955 0x14ea0fdc1870265 0xc8c2c941ff8c7e)) (q (w 0x161a083c1070aa2 0x3de2b3854901ee 0x2132101c1010a79 0xaf41e741098212) (w 0x73436942058576 0x1cac01641cd83a6 0x74e19e83f0805b 0x52e0a584030945))) (q (q (w 0x16342a681030ab1 0x137c27141038cba 0x83e1e183c70766 0x57e274847902bd) (w 0xb94256807d0b8d 0x8c4424421d86ea 0x8c61d9878c843f 0x8de27184130949)) (q (w 0x252417581210181 0x9761d9880909c6 0x9c611c878f1299 0xd541b0823706e5) (w 0x3ee07d820284eb 0x1642101c7e10d1d 0xe42140c62d050e 0xaec445429585a2)))) (q (q (q (w 0xa86051884e853f 0x74a11bc23706ed 0xe4c28541d38252 0xf040e783ce8557) (w 0x1f4a0e7c2b70572 0x13f415fc07503ca 0x11ac2d8846f058f 0xd5439c414f829e)) (q (w 0x53a168c949029e 0x18220a7c2d106b6 0x42c2ae41db83b6 0x3de07b80fb0a7e) (w 0x16c43368139057d 0x10c0a781db121a 0x10643f540fb876a 0xd54246838d06e6))) (q (q (w 0x3ee1e9894901f6 0x42e3d087790289 0x161207dc6cb01f5 0x183c30983b50f92) (w 0x4e602185650c3a 0x3ee07d80190115 0x53e30786490c39 0x205c13f42d18c26)) (q (w 0xb7623784fc85a7 0x7343dc81750921 0x4ac0698039102e 0x87c13f810b0146) (w 0xf5c18682dd03ca 0xd34168846f119a 0x11ac2d88411068e 0x79c49883b30676)))))) (q (w 0x3ec1da8043072a 0x161a095c94907a6 0x10542c641cd882a 0x10542cd41e78ad6) (w 0xeb40f382f90aea 0x3cf 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1026919682631073927),(5,1026919682631073931),(7,76171513983568989845381297),(9,136354878464183),(10,30),(12,138555109679287),(14,101167351849095),(15,1089989317391147143),(18,8929093428670369226921),(20,16644579511),(21,968376736571383955),(22,601708682528739388760551686338),(23,8412557569709665771688),(25,5050852365374812762992500056113287),(26,69823878640316744065187990),(29,783720353071489158),(33,59),(34,1094498417932353582),(35,1090000867967975594),(37,8412557571359201657000),(38,12550848672),(40,7121285486749288890539),(42,4169428079254035619857),(43,8486331036855090684078),(46,626471413319574983329378107560),(51,113261375783055),(52,117659959230615),(53,9150688575523980214422),(54,1135039062526664878),(55,1139540462862344379),(56,1925306),(58,1099011914909311159),(60,73448811145478948190920730),(64,133605830647955),(66,869295894897729693),(67,842270998262898835),(69,2064566),(71,963870386016215063),(73,963870386016411671),(74,67706708771828323725033504),(76,7932973744041330139274),(80,968376736504135827),(84,1026919683100868776),(85,1121529362552316105),(86,614085966415820998893636730966),(88,6899906541816393212043),(89,76171514204247570341306537),(94,102266326073402),(95,1139547611231649980),(96,75264044999732556069077149),(97,9298280542513306992820),(98,241),(99,8634004073577928196122),(102,10470252679),(106,74962366942651357987012755),(107,105558351282222),(108,6936818046012461760659),(109,8929264569304701395113),(110,1121530462130938039),(112,4612231017211802509372),(117,105563317608481),(121,9187568541327712297144),(123,105563586494497),(124,1117019163707097185),(125,623996742166760799109807358108),(129,74962256262181965846511694),(130,68915893003520062491336849),(131,123155504037921),(132,4169401060405050613791),(133,601708380297284471357550477462),(134,73148498557346151113310342),(135,702645114417979425),(136,76472970648196653763477643),(137,6899884019420209848474),(138,7084387477404552478753),(139,4624946526731039330177480918401192),(140,6936818042713054355603),(143,810743601982406702),(146,869290946961080477),(149,41875611089516366602812957651216367772),(152,873790146729820294),(153,873792345753075846),(154,873796743799586950),(155,124804368777350),(156,1053963822665515164),(157,873791246241448070),(158,5111781311830436381587432015020166),(159,15436898479),(162,73450729886136376067539078),(164,1974465),(165,1135043461848539314),(166,58639839069354977142194310),(167,70729761343734289388945466),(169,16242262243),(170,68915671629080378624761991),(175,75264192600716640591208646),(176,1094478076094898346),(177,9335151511560124752044),(180,626455695217627941818929987648),(185,136905573990569),(186,128103306305670),(187,1121521114201645228),(191,8670811988390866796691),(192,76171477315281164759916679),(196,1053937981860438154),(197,1053944578930204810),(198,76473561160204537420161218),(201,1094477526137757831),(202,1573050),(206,58032239767145984813285398),(207,1121515067961434281),(213,5050921702712394336472547949453512),(216,1094498968694874259),(217,14497276099),(218,70730536237648054674604166),(219,1053941280395296874),(222,563003285641076761),(225,9187577558973266985127),(229,846779546028318867),(230,7084112724291171647517),(231,1135040711592960195),(232,5111783787408652626005326196048072),(233,1013428676904624273),(234,616567893005251421378190950552),(237,623994323982949556189217390650),(239,623997044361407791257462669479),(243,70729761208644442576871506),(245,9335174031210683580598),(246,1089971177462849682),(247,869283245211238416),(248,8412526040113757872262),(249,1094498969097773234),(253,8670843515787013144710),(255,623965305704639281067289337887),(257,8855491120847081283680),(258,138553499295945),(263,616567892562525062759924121757),(269,1080987069898670224),(270,616567590146562182669951115450),(273,1515673),(280,9187577558973267247304),(281,864749957629435968),(283,616567893005273939377871536278),(286,9187491977930661314694),(291,1026919682631098536),(300,75264635363083714307678358),(301,4612194984015327404061),(302,343046003027177000709026959349680654794945),(312,1121515067424448672),(313,9335151511563211907253),(314,75264598429083513422274773),(320,1572954),(322,1573038),(324,12886425782),(325,1491118),(330,8412683683695116361863),(331,5132063722038993922395282962063532),(332,927840490828922958),(333,9298262511619103187123),(335,123160135016604),(336,972895730502393991),(341,76472970819354333613318338),(342,1026940026280878283),(345,52594029100400547658579999),(351,5111781311830436557243762615967918),(355,5111781311830436557243762951545006),(357,1099011915244781735),(358,1139547611231748280),(361,5111642645619230229437219697549394),(362,7932888166852115718278),(364,1035945575865450695),(365,12483739695),(367,136903225057464),(370,1121514518809747640),(372,1139516821147631786),(377,16308920494),(379,1139544861982597307),(382,113263389532298),(383,128657693171867),(400,941321049181347888),(403,1080977169931051089),(409,8412728724089973891266),(410,138544975421470),(411,8633945524040772264110),(412,134705611301043),(413,8892357587952331268290),(416,1139516821147680944),(423,117661972979858),(424,133055135768722),(433,4612194978516896579613),(435,599232500218713724553526886600),(439,16912859260),(453,1121520015226929305),(455,9187505488733838868674),(460,1139544311555645621),(462,9298240000218438680622),(463,562999986703540250),(464,9187505488733100589209),(465,1121523315305357481),(466,1121530462734844057),(467,65),(471,47),(472,869297544769167533),(473,16711983320),(489,138553499295900),(502,1099011913835569335),(505,1121502422637977753),(506,972895731106341011),(509,124806113878154),(510,1859759),(512,1135041812513841332),(514,4169428079254035374094),(518,124806650757288),(520,616563661100750440629039333570),(529,1116998273120706712),(535,1080992019110232232),(540,1094498966614499475),(541,6936818046562217574567),(551,74960522101592658407694488),(553,1121529912375124149),(561,1135039063399415980),(562,1080994218401956012),(563,116009685147786),(566,68917073748281861346967709),(575,623997044361407791257462661287),(577,76473745663680668939780273),(578,626472924476817976968210743453),(581,14564352151),(582,133605831188693),(587,626472924366146514227314466984),(588,68915671624569631903293594),(593,9298276039463032750258),(602,76166901572384150427713550),(607,1139544311555875029),(612,103916131229862),(615,1080992019110232231),(616,977398780709625990),(621,8265069165717538734161),(624,68915671624574580175495336),(629,1121520015226888345),(635,846779546028187787),(636,963853893275631759),(638,12886393006),(645,9335079445721964413122),(648,7121285487298574753916),(649,9335174003719671251113),(650,1089951383434608754),(651,1080944184179867760),(655,125903880405126),(660,68915671624569631903293579),(666,8855364976075170611232),(667,7121289990348647784615),(677,972895731106586831),(679,7158165463545855164550),(681,8412544060560386654376),(687,702641815480746012),(700,1121502421430018193),(703,1053922586415644778),(714,9187347846252058771629),(716,9335147005211651268781),(719,623997043402050974995499638963),(724,1080962878159519856),(726,837768498281513018),(727,864771402066083904),(728,15705358563),(729,927821796849270862),(731,80273610948698),(732,1008886590141939808),(733,136355885326525),(734,76471642491632745759178816),(736,2914729695878360252433),(737,1121502422369714342),(738,1067478468093370536),(740,7121285486199667286183),(741,1135006073687965820),(746,1121529913448792245),(763,1491034),(764,15033876576),(766,15436529766),(768,16107618416),(771,1026919682966642856),(799,4169446095851568226321),(802,76169447916704787734986908),(803,968374537145409671),(806,7121262966551994556588),(810,1121502422705234089),(812,1135030264353112110),(818,914334090999971996),(822,1573046),(826,41875732786451682312077987517155360936),(847,13825917006),(862,1089974476131958952),(864,534855080903489625480418156618),(865,94018714427538),(869,1925312),(870,599232499111769452597506064552),(877,9298276039463033012434),(878,4612203982418153299997),(879,579413066993516285054074077322),(880,12214476879),(881,8965991420966902775942),(882,869295344739156113),(883,118211527385238),(885,8633918497494601515146),(886,9335151508261589835914),(887,851266649557827642),(889,76471679376112044857458838),(890,69521167673662056447795350),(891,1139516820879220912),(892,1134987379708313724),(893,819735405792378934),(896,76472970675220451356410024),(897,7969961829223346929810),(901,16980418748),(902,1139547611231617208),(904,133606032556210),(905,1139516821147631770),(908,14430003350),(909,74961296842309258497875998),(910,869298094457921712),(911,1139547611231699122),(913,783706608773414958),(914,61057616845031901366419595),(915,12483674158),(916,1523886),(919,869297544702107818),(920,16711983288),(923,138553498763357),(925,1116994424628682904),(927,70126220951343373172916375),(928,544997684567400528),(930,563013732679901276),(931,102816753819802),(933,134156727894211),(935,9335151511563211866284),(940,616567892451844588970341572791),(941,127005270589486),(942,95667310641286),(948,73450729886136926427553966),(949,1925302),(950,9335174031210079256727),(952,9335151511563211866289),(954,4612194984015260254237),(955,69520355917831526730317998),(957,119310837670039),(958,5111783787408652626005325860470984),(959,8855504605810728960144),(962,69518621698681124309262435),(963,103366643605651),(968,5111783784686835339746356487331996),(970,5111783787408652625982233968566452),(972,8855306449626147848336),(973,4612167953620597465117),(975,74960522106096258303393944),(976,1094477526070509718),(980,1094477526070542490),(981,869297544030929050),(985,1035937327380496551),(987,1121530462063894697),(989,3357451553647590817806),(990,1094498968359362743),(991,626472924070831977511016300697),(993,1523894),(995,9335079443521531822237),(997,481939042305957930),(998,134702725243050),(1002,436892599530545169),(1003,869297544769151130),(1004,116004651491402),(1005,8966176068551893532811),(1007,1053939631262097546),(1010,1035925232752582790),(1012,463919145969901590),(1013,69521204589670402503540930),(1014,15033909344),(1015,869297544769020057),(1017,118761685926023),(1020,4612194978517701885969),(1025,16107651184),(1026,12483674167),(1028,616567892894588977933727752392),(1029,1121520017039089872),(1033,1121529913046130869),(1035,85218325913682),(1036,626472924476854022259514900667),(1037,480379072850341992482815058054),(1038,75264598406563314047271062),(1040,128106997809320),(1043,6420115518126182506542),(1044,1058448728716075162),(1046,9150454359204419666040),(1048,1040450275608510671),(1050,123706736386193),(1052,8929093430319905046642),(1054,1139516821147566234),(1057,1058449279075721355),(1059,1094477526137757862),(1061,563003285104230429),(1062,508960090381475872),(1064,1121502422705299632),(1065,8929061901822569136274),(1068,75264635363083714307678375),(1070,8929070911221921120426),(1074,1121523865061089449),(1075,1121523315305275561),(1076,123709353738286),(1077,873796744135131270),(1080,4612194984016132972623),(1081,1094478076094898330),(1083,869297544769175725),(1095,1121502422705299616),(1096,1094493471136735379),(1099,133055471313042),(1101,873792346357121158),(1102,73449401725068866288173190),(1112,436896997979717657),(1113,8412728729037172129949),(1116,1135041812513890484),(1118,4612194984014454849553),(1119,133605831155925),(1123,1094478076094881962),(1126,1121529913046163637),(1127,103366643761299),(1128,76473487157030168680571050),(1130,8486470663288824971398),(1131,1040432681274695830),(1132,9335151502765642449052),(1133,15369437304),(1134,1085473625619234989),(1136,128107534688406),(1140,522480785875066930),(1141,9335174031210079281335),(1145,1139540461050355805),(1146,8412584591307564245127),(1147,564559297937638673671957897362),(1154,864790096045736000),(1155,58035339234529919429312576),(1156,105564861153344),(1157,105564861186112),(1158,1892544),(1159,8486466149785069477952),(1160,102816753819818),(1161,9150404799260976144438),(1162,833262149740863630),(1174,1974499),(1176,9298172441827256565916),(1180,1121523865061171383),(1181,626471413208682846405227020459),(1183,1103483076057931942),(1184,7195099482442733838508),(1187,12886392922),(1188,138553297805468),(1189,869295345141883040),(1190,1121502421899878560),(1191,1049465171041706152),(1192,1080981022584717456),(1196,8929061902373466046630),(1198,1139516820946280621)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1872411 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x161a095c1490255 0x96c340421f8f36 0x1a1c2b7862d0cfe 0xd1c16981da84b7) (w 0x8c425084bd0822 0x243412d8411072a 0x3ec4a48043076a 0x6aa0edc12b07a6)) (q (w 0x6ae1ca83b304ea 0x11e4022c3af0089 0x1ae40ff85a284b7 0x79e0f386690d66) (w 0x1a1c33f87450d01 0x1044257834703ce 0x76c094825b0462 0xed409581ab1262))) (q (q (w 0xf4c07d83951292 0x3ec23a804481f7 0x2a2022c94907a6 0x1c0a07dc1e102f6) (w 0x13dc44e412b87ea 0x94c07d82508357 0x57405187a081f7 0xfc067813282bb)) (q (w 0x20720edc16110e6 0xcec1f841e78916 0x176a0ffc3950242 0x33c09b425b875e) (w 0x1094167815e84eb 0xb41d9849d1166 0xf0c1e38395041e 0x33c099824e805b)))) (q (q (q (w 0x33e27b81ab0dc6 0x205a0afc0d104e9 0x2437541ab876a 0x5dc0ab8210841f) (w 0x79c3de427583ca 0xb6c39341e783ca 0x4840148479009a 0x98c0ed828a84ff)) (q (w 0x11448684790e52 0xd6c04e83aa859f 0x6aa04ec7f306f6 0x81416b809d068e) (w 0x1f5c08d823e813b 0x7840a0818f054e 0x27412982510312 0x1ca40ae800104c6))) (q (q (w 0x2434022827f08f2 0x6bc190409d859e 0x48423682a707e2 0x96a0d5c2630cf6) (w 0x1b204ec09d08f2 0x243404e802d08f2 0x53a04ec0c5008a 0x604336414f876a)) (q (w 0x4f402641e18b62 0x78406780e301ce 0x1b6c1a3814f069a 0x16c42468043008a) (w 0xd1c0a782c7013a 0x2742d8848d0db6 0x60404541e18086 0x60613185b1019e))))) (q (q (q (q (w 0x7840c082bf0115 0xd1c0228043029e 0x2742d8848d0db6 0x1a1c0d58280829f) (w 0x19e20c0c6810cfe 0x19f4210818110e2 0x184c33f86810d0a 0x10c0a7865b0d0e)) (q (w 0x53e04e80c5008a 0xe5445987d90439 0x4242c24181876a 0x187c30783b50c12) (w 0x39c4a541098c2a 0x1c9c04285ad0caa 0x1f0c1158813075e 0x187417c81810212))) (q (q (w 0x4262d886190c1e 0x1ea40c0c1830265 0x6c40ed847d01c6 0x22cc33685b10542) (w 0x53c08483950766 0x114062809d0086 0x11f447a80ce8357 0x6ac1318121054e)) (q (w 0x42446683950766 0x53c0218045018a 0x9520d5c09d0b62 0x191c0ed80e30302) (w 0x6c423e818183ca 0x53c084866d0b62 0x2740218045018a 0x87606f82a683c3)))) (q (q (q (w 0x33c32a88f501f6 0x78403680cf84c6 0x23340d583cf0582 0x31402280430212) (w 0x53c04e85b1091a 0x251c0d8818081f7 0x233433d8045019e 0x53c02180fb0c26)) (q (w 0x27423e809d0b62 0x33e23a809d818a 0x25630a81150129 0x27207dc0cf0e51) (w 0x33c27e410988d2 0xa5404c881a829f 0x5b411f86e7022e 0x210c15283f10f32))) (q (q (w 0x98c09081d3054e 0x27423688b3029e 0xf1c1e180cf01f6 0x177a04cc109008a) (w 0x33c04c85fb051e 0xa840af813c8133 0xafc23688b31122 0x2640f284710296)) (q (w 0x3ec04e80450786 0xd6c3f54099819e 0x1114251410986aa 0x4f6128825504ce) (w 0x5820a5c0cf0515 0xafc09e844501c6 0x11c410280450212 0xfb209ec1e5013a)))))) (q (q (q (q (q (w 0x52a0afc35506c2 0x3ec0678099027a 0x16b409288048133 0x97416f84bd0472) (w 0xa2409081ff0182 0xb41e180430bda 0x1141ca83b31166 0x111c19c824e81f7)) (q (w 0x45c17e8199031e 0x210c15380c104ba 0x98c09081ff04e2 0x27407d80cf029e) (w 0x11401683c70786 0xb604c83950766 0x48449c82eb0181 0x1ea43ed81328183))) (q (q (w 0x3040ca81db01c6 0x22cc01688910542 0x27402283950766 0x1274118402d8132) (w 0x7ec22340c18fd6 0x42c06088910146 0x58407187a88183 0x11406081e7088a)) (q (w 0x11d4182830d040a 0x52c0af83cf08d2 0x27404c802d08e2 0x12b2016c09d00e2) (w 0x33409940458256 0x128417482510306 0x113a038c265069a 0x266132874f0ee2)))) (q (q (q (w 0x11604c80710089 0x112038c1bf0151 0x11bc132870b0556 0xeac022409987fa) (w 0xff425f8099053e 0xb433687c308de 0xe6432640458516 0x88c1fe834112ba)) (q (w 0x1dac02240998516 0x1f0c016866d0132 0x26617c87d4808b 0xa440c285ff0a46) (w 0x1a7c00a85f9107a 0x37c08e85f70516 0x19b402680450792 0x120a022c7c3005a))) (q (q (w 0x18fc2c9404d82da 0x19e4346868f0a5e 0x2740878534813b 0x294470407780ee) (w 0x29204ec50b019a 0x8c41aa8237019a 0x233c04e829f11b2 0x8d411d85c5107a)) (q (w 0xe3c38684e302e6 0x99417b870b061a 0x12e43e1866d0292 0x3a204ec02d008a) (w 0x2bc05a813501a2 0x7540f488e1052a 0x1d3c2d8819b0e3e 0x138c2128429090a))))) (q (q (q (q (w 0x12e4137870b071e 0x110c488840c814b 0x1edc05281eb08b2 0x1f1c25c83cd090a) (w 0x20f2052c26f0e16 0x1742e28771043a 0x138c21480a5046a 0x1f1c1c784850f6e)) (q (w 0xf2413788190e16 0x12e404e83cd0796 0x11601687c3008a 0x176150846b01f1) (w 0x188c02e839b0129 0x454426405d8c2a 0x17430f86c10736 0x1f1c30e82f90c2a))) (q (q (w 0x184c30781390792 0xb402183b50c32 0xa8444d405d808a 0x142c155887302c2) (w 0x6c403a84090b76 0x2541fe8284812b 0x25602e8045005a 0x16ec43986c302c1)) (q (w 0x27649681b100ea 0x296439803f02c1 0x8b409780770205 0x2c423816d02e2) (w 0x13ec134826d0596 0xd940ae80ad014a 0xb040f2802d076a 0x57c1e8830f0612)))) (q (q (q (w 0x11402e8095013a 0x16ec05280ac8017 0x16c423e80750c8e 0x2740f283650016) (w 0x2e022805d012a 0x6c40da841911a9 0x2406a834d012e 0x11404a800b0006)) (q (w 0x62414a84228017 0x29432381930586 0x9bc0ed81610e16 0x7940af800b079a) (w 0x1b2c022802d00ba 0x1032005c0450052 0x294134826d04ea 0xd34475815d026e))) (q (q (w 0x84a02ec4b907da 0x16640bb870d0916 0x7941f6805d0b62 0x1db202ec4b911d6) (w 0x1c9c12c8479027e 0x6541158149075e 0x11400584b900ba 0xa0c313400b805a)) (q (w 0x3400887bd0df6 0x4615882af000e 0xb61cb83e50f3d 0xf441d580b90fdd) (w 0xad40d98719005a 0x12e400882b70572 0xe643de84a509f6 0xac4157860d039e))))))) (q (q (q (q (q (q (w 0xd9a005c0430016 0x4600587eb0212 0x160a016c2b10e95 0x5ca022c08f0126) (w 0x3cc1f5405d8976 0x99411a885c80eb 0x1c2c01740778682 0x9942898077046a)) (q (w 0xb1418c402f8682 0x89449f84e680ef 0x24e132800e811f 0x107204ac35706a1) (w 0x25e213886709a2 0x214c0d6822f09c1 0x28c0ac8647042a 0x78c08c409d8006))) (q (q (w 0x400480a6815b 0x2d649c8028815f 0xd7c0fa80bb0111 0x94401b80ef01da) (w 0xde068800904a6 0x62018c2f10061 0x1994023401989d6 0xc4c07880c68113)) (q (w 0x10cc2c380b986da 0xebc0ce40bb8592 0x88c2a480910c66 0x3fc2e040c18b0e) (w 0x6ec12985270192 0x241c06b81ad032e 0x18ec112822f120a 0x182404880c10706)))) (q (q (q (w 0xa141d785870086 0x24611185490cda 0x78c1ba808304a9 0x4c40158225120e) (w 0x10c304862702b2 0x306336828502a2 0xdd404181a70499 0xdf4060824103f2)) (q (w 0xac11181e302a2 0x189c14281590262 0x31e02186090cda 0x88c06087470481) (w 0x189c0ac81310056 0x19b40a880430c12 0x1d1c30440c1850a 0x6f42b340cf8086))) (q (q (w 0xe54126862f04d6 0x33c4828241120e 0x5440b4863d0182 0xac111854903c6) (w 0x189c14281590262 0x31c02186090cda 0xa140ac813105aa 0x21a060c66d0c4e)) (q (w 0x11e4487408783c6 0x33e1c1836a818f 0x161c06384750171 0x211c31c862b0692) (w 0x1824336828502a2 0x18b41d780d70086 0xca411983168173 0x31a06ac527018f))))) (q (q (q (q (w 0x161c0e0852700a6 0x11bc31b847b0c52 0x16406a40c7850a 0x18d406381ad009e) (w 0x11bc31486370d96 0x28c2d7818308f6 0x54405c802b042a 0x19b414280430c12)) (q (w 0x11bc3ba86368173 0x53431e856704ae 0x189c31881110932 0x18240c180010cda) (w 0x16f2063c2850086 0x87c31e80d584d2 0x1eea06fc0430c12 0x6b40dd852700a6))) (q (q (w 0x37c127820d0096 0xe4068856701ee 0x19b42c38631018e 0xa1402186090306) (w 0x27c31680c7811a 0x242204fc0b90cda 0x18b406fc3490176 0x18e4142809f0c56)) (q (w 0x3440898904813f 0x38e02186090162 0x10c30480d5049d 0xa1404f890a81ab) (w 0xd2437a862a813f 0x18d41fb849b068e 0x18cc189862d08ea 0x27c10981d711ae)))) (q (q (q (w 0x27e33682850c72 0x159c31e80790c59 0x95c07180d50192 0x27c05281e504aa) (w 0xa1402186090306 0x16c203cc0b90cda 0x119c03d87bd02fe 0x64c42385af02b6)) (q (w 0x2961a480ba813f 0xac23a862b0c6a 0x5640ad85af0c66 0x19b414280430c12) (w 0x16ba05cc63900f2 0x10c304802b0146 0x11d406f86348057 0xac3158639050a))) (q (q (w 0xa140218609013e 0x19b2015c0790cda 0x18aa03cc02b0426 0x2e410a409f814a) (w 0x1824015807903ca 0x35c316866d0086 0x69c142402b875e 0x134c488824080f3)) (q (w 0xac11180430c12 0x2b613580ac814b 0xd2431c83fd0959 0x954041862d039a) (w 0x89448280ad0ace 0x35431e80a50c76 0x304098862b00f2 0x189c10b815902a2)))))) (q (q (q (q (q (w 0x19b414280430c12 0x1b7431c40798056 0x10c304866d03ca 0x242a052c5670b0e) (w 0x18b431483490176 0x18cc0488061015b 0x4d40158207050a 0x79431c81e30c4e)) (q (w 0x11e402186090cda 0x18f2030c28500f2 0x135c12286ed0962 0x1ac1208421122a) (w 0x18431582190c76 0x18cc23a846f0c6e 0xac11181d908f2 0x1e40f28639050a))) (q (q (w 0x1ae02186090cda 0xcc029832900ed 0x18dc00281bb0a4e 0x11bc06b822f013a) (w 0x4d41d7858700d6 0x76410381e30c4e 0x19b4015807903ca 0x18c40218609050a)) (q (w 0x18ac00f80610c56 0x7940f1813500c2 0x10c304862700f2 0x43404f40058cda) (w 0x423c86330c5a 0xa1402f86290012 0xa144858639000a 0x19b414281830f52)))) (q (q (q (w 0x10c30480050072 0x18f4052862a803f 0x44412a8499021a 0x2400086310f52) (w 0x7c48a866d08f2 0x182400281830056 0x18b4142847b0086 0x434048862a8067)) (q (w 0x401581e5040e 0x19b400f84790012 0x11ec0218609000a 0x95c3ba405f850a) (w 0x17c06a824f0c7a 0x18b401980d10ace 0x7c48a846f0c6e 0x182400281830056))) (q (q (w 0xa1448582850086 0x95401c85ae800b 0x8240218609010e 0x7e015866d000a) (w 0x88c1b284f90121 0xac33680050416 0x2452019c28508f2 0x18b40c180c7003e)) (q (w 0x18ac00fc0a30b5e 0x18243de807f0066 0x19b400282230086 0xebc06b83fd0056) (w 0xce14284750c6a 0x10c30480a1003d 0x19b4002820b0446 0x18d41d780d70056))))) (q (q (q (q (w 0x18aa002c28508ea 0xcc31c8005015a 0xa1423d84790c66 0x7e0ab8096800b) (w 0xae18f847305fd 0xc1417e403387ce 0x186488885c80bf 0x1ae07581010c5d)) (q (w 0xb0a002c3a70009 0xa442c74077833e 0x8d42ea40798bea 0x17645f805c8123) (w 0xcca041c083069d 0x25e1f585010986 0x9442568081069d 0x20e1aa8082813b))) (q (q (w 0xf9c28583e505e9 0x202c1ca8010813f 0x12c4ae80048023 0x54434d824f040e) (w 0x91c37b80048143 0x1a6c050817b0342 0x9b42d440a182a2 0x2860a880a104d2)) (q (w 0x12c2d481f90425 0x12052c1510d36 0x29605280ad84c2 0x2940ac864f0299) (w 0x2ee29b80d88173 0x2ec11081cb0b51 0x11fc10940c182a2 0xfc0b0843b0052)))) (q (q (q (w 0x2e400280c10a2e 0x56c0ac80a1014a 0x8ac014403f842a 0xfe01f80050143) (w 0x2962d482270009 0x29605282210009 0x2940bd80ad049d 0x12052c03f0412)) (q (w 0x12009c4790026 0x193c01c81ad11ee 0x2b6129824f0d36 0x56c23385b10f79) (w 0x2e60c18185108e 0x216405d82010b51 0x21ac28b821102a2 0x4c1d8803f0c9e))) (q (q (w 0x9140d640bb814a 0x76402588f70caa 0xc010801b0422 0x1a6c32783b10176) (w 0x1400980a5007e 0x11d447486ac8177 0x8440eb86b50d4a 0x3060528847095e)) (q (w 0x2dc05788090259 0x1640028263129a 0x1394177816f035a 0x1a6c23c80c109ce) (w 0x4c05d8183007e 0xec4002403f814a 0x84434d803f0096 0x24056403f814a)))))))) (q (q (q (q (q (q (q (w 0x76405d803f0306 0x16a201fc0a50422 0x141d888590f9a 0x2ec0c1803f02a2) (w 0xaa2009c0a50026 0x3e115888f001e 0x5201fc2ef085d 0x16540f640a58522)) (q (w 0x94c12887df0312 0x55c39f801e815b 0x401a83a302de 0x8ac3ef818f0c0e) (w 0x46c423827c803f 0x8a42e5894b02a2 0x5d44a780728177 0xc441c780768183))) (q (q (w 0x17410d80a7007a 0x11ec00d806508c6 0x39c0d6847507fa 0x23dc05d80e50242) (w 0x9ec4ac85791296 0x85403e846f04fa 0x195c39880a902a2 0x15f407a84b4807b)) (q (w 0xa1c31e86ef1296 0x90c046804f0b46 0x794061816f035a 0x2a40a88215007a) (w 0xe94053403d8e62 0x21c42dc404f872a 0x4b402c85b30afe 0x252c13180b7009e)))) (q (q (q (w 0x11d420f88b9000a 0x85400d842b0026 0x13ca02ec0c302d6 0x11ec4a883eb0e6e) (w 0x1de131825700b2 0x29c033831d1015 0x1b400d81270252 0x2ec03b803c8177)) (q (w 0x1df412282b910d6 0x10b41a082a303a2 0x524433827102de 0x7640f181e50282) (w 0x24e410487310036 0x1b203bc0dd095e 0x19d441880a70716 0x19c01c883d0802))) (q (q (w 0x23740c7810500c6 0x2a443b83b104c2 0x78c0f280dd00ee 0x824398801b03b2) (w 0x18c01c87aa80cf 0x21dc1d8818f020a 0x1cc400d81d90152 0xe441e40778412)) (q (w 0x144c082803b00c6 0x22e4027806c8077 0x82439881d90076 0x6c03380770292) (w 0x17200dc1e503c6 0xd04122803d08f6 0x50400d81bf0caa 0x78c0f2806700ee))))) (q (q (q (q (w 0x1400dc20903b2 0xaf4177859e8077 0x7640f280c3085e 0x11e43c2857e807b) (w 0x78c3ae405d88ea 0x5e43e585b680c7 0x141d8807080cf 0x16cc02e8067035a)) (q (w 0x18c23a847b0afe 0x1454106820903b2 0xec0f1851f03ca 0x18e08282a880bb) (w 0x3ac2a8806b0b25 0x18e07a810700c6 0x22c2033c16f0efd 0xd042f28105104e))) (q (q (w 0x1440d6406b873a 0x1ac2ec405191ee 0x1441d785dd0a86 0x140a4873100c6) (w 0x1c10681d903c6 0x28c04d8209003a 0x5bc04f406380ba 0x2b422086070a06)) (q (w 0xe7c1b7406b907a 0x34c1a480cb00d6 0x5401180170bb6 0x28c2ec81e50bce) (w 0x24c44781210ac2 0x18c3988051075e 0x83402e8007003a 0x5e0f181d90412)))) (q (q (q (w 0xa8c1b782630565 0x179c2ec80170682 0x28c0f283af002a 0x1c00e873100a2) (w 0x764104820d00ba 0x29a003c00503c6 0x1200bc38f0742 0x8340ec81e300a2)) (q (w 0x1c1048731001a 0x21a41ce40238076 0x1eec2b0403b8536 0x20f429080d100a6) (w 0x223c00f810501ea 0x2340ec82650682 0x175c1048731000e 0x7940a982850b02))) (q (q (w 0xec1ca84e6803f 0xa140628209073a 0xec00f85da8077 0x78c0038001014e) (w 0x13a200fc4710046 0x1041ca804700ce 0x61c421883d025a 0x7c23e834104ca)) (q (w 0x9941a0888f020a 0x29c01182850076 0x1c00081e303ca 0x7e1048731018a) (w 0x5bc426877f11e5 0x223c08280b709d2 0x1604132834101fa 0xe742b085e50bae)))))) (q (q (q (q (q (w 0x13ac1f980510bba 0x8340ec81e30036 0x1cc40628007001a 0xebc002801f0412) (w 0x8e1e68036803f 0x139a01bc1870111 0x139a01dc897012a 0x152c0534041809e)) (q (w 0x8f427580750802 0x314000806d0082 0x1cc400d8051003e 0x78c1068007001a) (w 0x13e0ec820903ca 0xa8c0b784770079 0x3140f280c3009e 0x13e0ec8209003e))) (q (q (w 0x2dc14f882109d1 0x14a43bf812d0a06 0xa941a087310c0e 0x8c096405d84ca) (w 0x5bc49c87bf002e 0x34000805d0282 0x99415283410e62 0x29c055850a802f)) (q (w 0x5c11e84eb012e 0x13c1328341020a 0x78c0f2801b00a2 0x34000820d03b2) (w 0x1cc400f80c5000e 0x30a003c0050412 0x11fa00bc22f0856 0x8bc00b8215006a)))) (q (q (q (w 0x1c0ec81e50152 0x8ac46d8552802f 0x1344ac401b89a6 0x1d1c123401f82ca) (w 0x994007402382ce 0x172414c400f911e 0xa4c2eb81510762 0x1201ac015000a)) (q (w 0xe5405a404d8e5e 0x64057816b0052 0xa4c1ce8723023e 0x8400a80050292) (w 0x93c130847b0033 0x14174807b009a 0x954106820b006a 0x11cc1074035841a))) (q (q (w 0x83414985d70032 0xd4130824904ca 0x6600a800504be 0x20e40db80e11059) (w 0x20a405c81df0b96 0x64009815b02a2 0x994124826104be 0x834002814904ae)) (q (w 0x1f9200cc0350416 0x6415181a10eb6 0xa4c010820b006a 0xa200cc015000a) (w 0xa2010c0050b86 0x8201ac005000e 0x2f200cc0350032 0x6600c87290086))))) (q (q (q (q (w 0x862e6847b0be5 0x5414982910032 0xa4c14880208033 0x5440254021802a) (w 0xd610a82130762 0x6423d865f0142 0x82025c0050042 0xd12026c0050052)) (q (w 0x74015830905be 0x6643f287b300de 0x11dc3eb8165020a 0x177c32c83410de6) (w 0xae1158213042a 0x1ecc037801d0065 0x11dc3d586750fca 0x8ac43b8141001e))) (q (q (w 0x50443b877f0c0e 0x1bcc00b40338456 0x76401588350066 0x3c10a821305e6) (w 0x175c2ef804d0456 0x640a482930096 0x6600a80050042 0x10c00c80bd0e51)) (q (w 0x48413c888e8033 0x9dc0e488508043 0xce26282728057 0x2442e182ef099d) (w 0xa92025c1dd08a6 0x15a026c2210992 0x764110833708e2 0x2cc01e404f8dee)))) (q (q (q (w 0x8ac42887770ed2 0x29c172877c807b 0x68406c823d0076 0x1c7402584c5098e) (w 0x5640ad81f104be 0x1c108815110b2 0x1cc427583b1006a 0x1c10a403b8456)) (q (w 0x14611585c3000f 0x15e04381910f0d 0x644011840d0e21 0x7e40b381e50f52) (w 0x15c1fd87bc8047 0x15e004808700fe 0x84c10b802310e5 0x106c0a2402383ca))) (q (q (w 0x85c011808107fa 0xe0f2800300ae 0x842011c14711a1 0x3143004007800e) (w 0x176370801880af 0x632031c4b90949 0x22f400c40678582 0x1c63f4801880d7)) (q (w 0x1df203ac1f30139 0x210c01b40778766 0x10743bd8864806f 0x55c23b822f042a) (w 0xadc033407b884e 0x1fe112849680cf 0x21e132870b0e01 0x50c014822b003d))))))) (q (q (q (q (q (q (w 0x109c16680da803f 0xa2044c0290456 0x22400f401b8036 0x23606687e4803f) (w 0x19c0c581ad08f9 0x1043ac8001003a 0x256403e84b9005a 0x6418985c3042a)) (q (w 0x22411584d311b6 0x214413b86f70036 0x1db410a402d8052 0x19e23c807e8083) (w 0x16c401281510081 0x257423a84790036 0x19a020c0290456 0x19e02080290286))) (q (q (w 0x2164014800f0e51 0x65c00d804d0402 0xa4447822b0552 0x186c02a86108123) (w 0x1ec40180430a4a 0xe542e184e5093e 0x594059816f0e4e 0x244372894b04e2)) (q (w 0x8ac00c800f0552 0x12c3c840558052 0x25441758077085e 0x8ac27480190626) (w 0x252400840778052 0x101430d40119016 0x4a4021852500a6 0x5602a80150032)))) (q (q (q (w 0x18441ca80770021 0xa4021860d002a 0xc4c02a81210252 0x1ca2008c8030032) (w 0x46008801588f2 0x64299879b0a59 0x146c0f784710a76 0x154090812907b2)) (q (w 0x214412f801a8087 0x178a029c0290b2a 0xebc1b785e500d6 0x10c2388053035e) (w 0x44003815702b6 0xf2021c0290456 0x10c00880290076 0x84c001823c8077))) (q (q (w 0x5c0ef816b10ca 0x98412f805302aa 0x1c021803b053a 0x134c46d80550022) (w 0x1ca2001c0290456 0x9dc016801b02a2 0x8ac42886f70682 0x1b32008c0290006)) (q (w 0x7c03f801b12ba 0x5e014822b0906 0x181c4ae808d1079 0x70c0b284c50036) (w 0x236c0088017000e 0xc010822b09a6 0x105c27440118052 0x4a43bf850307ca))))) (q (q (q (q (w 0x3c132816502b6 0xc014822b000e 0x5400840178022 0x22400d4015802e) (w 0x214437b834104ee 0x8ac0018011002a 0xd0439440038052 0xd0402080290456)) (q (w 0x46014822b0dee 0x176a00ac0670e51 0x14842f185810132 0xac00c83af0bba) (w 0x694027801b08e2 0x8ac00381650006 0x5e00a80290022 0x11f4023803700bd))) (q (q (w 0x5840cc806f002e 0x69402786070036 0x54003826502ca 0x236c00c83130022) (w 0x46014822b09a6 0x11d400ac00300da 0x23c01f84e4802f 0x8ac3ca802503ee)) (q (w 0x170c00a84790022 0x214200fc02900a2 0x5c47a80218dbe 0x8ac26988db003a) (w 0x11e400f804b00a2 0x8200bc029002a 0x250200ec02900a2 0x4742af40218372)))) (q (q (q (w 0x7407a884b00ca 0x145c19280210552 0x11d42a785b90df2 0x1f400f804b002e) (w 0x6418985c3042a 0x11e400880290456 0x10e200bc0150006 0x157a00ec0290456)) (q (w 0x16e437c851706c6 0xec432280f5003a 0x64025801b010a 0x54400880290456) (w 0x11e42d8801702b2 0xa8a00ec0150006 0x77c0e18201034a 0x5c00a8479003a))) (q (q (w 0x11d4014822b0022 0xc3f64017802a 0x4419a83de803b 0xc4c00e8327051a) (w 0x1fe4309401f8032 0x149400886250c3e 0x120200ec01d003e 0x213434a84db0406)) (q (w 0x1cdc05b84e9083e 0x54400d80b1025a 0x4c01a83b108ea 0x134c46d80150306) (w 0x6418980170022 0x740038003001e 0x14a007c0290456 0x1c00a8151038a)))))) (q (q (q (q (q (w 0x1e00780290456 0xc403982ad0e49 0x69c02480c11272 0x8043ca801b0976) (w 0x134c46d81c302a2 0x16400380010022 0x48c08e8851002e 0xa411581c50552)) (q (w 0x5f413e4013801e 0x47400984c9035a 0x71402c88510552 0x5c00880290456) (w 0xc0368007001e 0x6943f240078022 0x23dc03640018002 0xaa400085c3009a))) (q (q (w 0x134c46d800701ea 0x4400180290456 0x600b8009001a 0x52400084790029) (w 0xe002808b0003 0x14003c0010f85 0x360d482528013 0x163a007c0010009)) (q (w 0x46022853f019e 0x180a009c25f118d 0x560028001014a 0x168200bc2970e9d) (w 0x170429140118022 0x1a7c02d871b0522 0xe437180450bfa 0x6a4006824f0192)))) (q (q (q (w 0x3623c847b01ea 0x9c23282bb05b1 0x20403a813b00de 0xe6404382650496) (w 0xa4448980708037 0x402280790bfa 0x1b8c01382c50022 0x4034801b0e26)) (q (w 0x1d3c25c84ed0a22 0xe64043817102ce 0x6b40c182650546 0x21c25c8167001a) (w 0xa8c27685110e9e 0x11ec1328475054e 0x11e41fe839908de 0x20c031400d8002))) (q (q (w 0x88c39d4011817e 0x340bd87ab0022 0x994151800107fa 0x17c4148858a801b) (w 0x24ea006c00d0002 0x6e404380130982 0x99400681c7037e 0x71c1328162801b)) (q (w 0x440d187cc8023 0x5a008c1bf010e 0xbc030818508de 0x3400882a30002) (w 0x5ec011401184ca 0xa2c000800d0022 0x4145400d8002 0x1400086048023))))) (q (q (q (w 0x124c35e4013814a 0x7605f80148037 0x182005c00b0029 0x124c00b40158926) (w 0x99432a801a802f 0x7e145801b800a 0x24045800d0009 0x3600085fc8013)) (q (w 0x6a007c00f00ad 0x5ec3a7801703fa 0x9940628001002a 0xcc00f40158006) (w 0x11d400380c50002 0x5e000828b0006 0x541a081af090d 0xc00684750842))) (q (q (w 0x4c000805d001e 0x11e400b80070022 0x1d0400940118022 0x34037801d0892) (w 0x17413284790016 0xc4c001800f0012 0xa2c00880010032 0x280070002)) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H4 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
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
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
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
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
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
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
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
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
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
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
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
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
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
  intro h31 h79 h95 h109 h119 h123 h128 h136
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := posOk (f:=f) (i:=136) ((endpointIff z 7 (by decide)).mpr h136)
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u55 := (R u119 Z2806 119)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u61 := (R u63 (R u31 Z3240 31) 63)
  have u59 := (R u63 (R u31 Z3243 31) 63)
  have u47 := (R u63 (R u31 Z3246 31) 63)
  have u125 := (R u127 (R u119 Z3254 119) 127)
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u206 := (R u136 Z3392 136)
  have u211 := (R u136 Z3395 136)
  have u213 := (R u136 Z3397 136)
  have u215 := (R u136 Z3399 136)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u212 := (R u211 Z3830 211)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u2 := Z3893
  have u66 := Z3894
  have u143 := (R Z3460 u205 205)
  have good : Claims4 f s1872411 := ⟨⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z1332 82),(R u34 (R u18 Z2561 18) 34),Z4046⟩,⟨(R u65 Z449 65),(R u63 (R u31 Z1557 31) 63),(R (R (R Z2880 u55 55) u64 64) u184 184),(R Z4129 u109 109)⟩,⟨Z783,Z1905,(R (R Z3226 u125 125) u128 128),Z783⟩,⟨Z1058,Z2230,(R Z3963 u79 79),Z1058⟩⟩,⟨⟨(R u65 Z128 65),Z1421,Z2652,Z4062⟩,⟨Z554,(R Z1653 u95 95),Z2948,Z4152⟩,⟨Z819,Z2011,Z3900,Z819⟩,⟨Z1156,Z2265,(R Z3979 u79 79),Z1156⟩⟩,⟨⟨(R u65 Z238 65),Z1446,(R u119 Z2730 119),Z4082⟩,⟨Z614,(R u98 Z1740 98),Z2998,Z614⟩,⟨(R u82 Z906 82),Z2061,Z3921,(R u82 Z906 82)⟩,⟨Z1214,Z2367,Z4008,Z1214⟩⟩,⟨⟨Z345,Z1528,Z2800,Z4109⟩,⟨Z706,(R u98 Z1826 98),Z3113,Z706⟩,⟨Z966,(R u98 Z2160 98),Z3943,Z966⟩,⟨Z1268,(R (R (R Z2460 u47 47) u64 64) u176 176),Z4028,Z1268⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1370,(R u98 (R u82 Z2587 82) 98),Z4050⟩,⟨(R Z509 u66 66),(R u63 (R u31 Z1566 31) 63),(R u119 Z2888 119),Z4134⟩,⟨Z787,(R u98 Z1942 98),Z3495,Z787⟩,⟨Z1072,Z2242,(R Z3967 u79 79),Z1072⟩⟩,⟨⟨Z174,Z1426,Z2690,Z4067⟩,⟨(R Z561 u79 79),(R (R Z1657 u95 95) u128 128),(R (R Z2961 u123 123) u125 125),Z4156⟩,⟨Z823,Z2021,Z3905,Z823⟩,⟨(R u119 Z1171 119),Z2273,Z3984,(R u119 Z1171 119)⟩⟩,⟨⟨Z276,Z1481,Z2753,Z4092⟩,⟨Z618,Z1763,Z3010,Z618⟩,⟨(R u82 Z912 82),Z2076,Z3925,(R u82 Z912 82)⟩,⟨Z1222,Z2371,Z4015,Z1222⟩⟩,⟨⟨(R Z351 u79 79),Z1533,(R u127 (R u119 Z2834 119) 127),Z4113⟩,⟨Z718,(R u98 Z1836 98),(R (R Z3122 u123 123) u128 128),Z718⟩,⟨(R u82 Z999 82),(R (R (R Z2193 u47 47) u59 59) u171 171),Z3948,(R u82 Z999 82)⟩,⟨Z1280,Z2479,Z4032,Z1280⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z1389 u95 95) u123 123),(R (R (R Z2620 u55 55) u59 59) u179 179),Z4054⟩,⟨Z519,(R u63 (R u31 Z1572 31) 63),(R Z2911 u128 128),Z4138⟩,⟨Z793,Z1955,Z3641,Z793⟩,⟨(R u82 Z1107 82),Z2253,(R (R Z3971 u79 79) u109 109),(R u82 Z1107 82)⟩⟩,⟨⟨(R Z191 u66 66),Z1430,Z2697,Z4072⟩,⟨Z595,(R u98 (R u65 Z1695 65) 98),Z2966,Z4160⟩,⟨(R u82 (R u65 Z859 65) 82),Z2039,Z3912,(R u82 (R u65 Z859 65) 82)⟩,⟨Z1191,(R (R (R Z2300 u47 47) u61 61) u173 173),Z3992,Z1191⟩⟩,⟨⟨Z308,(R (R Z1496 u95 95) u125 125),Z2781,Z4098⟩,⟨Z652,Z1781,Z3017,Z652⟩,⟨Z948,(R Z2115 u109 109),Z3931,Z948⟩,⟨Z1226,(R Z2377 u109 109),Z4019,Z1226⟩⟩,⟨⟨Z400,Z1538,(R u127 (R u119 Z2843 119) 127),Z4120⟩,⟨(R u31 Z736 31),(R u98 Z1840 98),(R (R (R Z3199 u61 61) u64 64) u190 190),(R u31 Z736 31)⟩,⟨(R u82 Z1010 82),Z2205,Z3952,(R u82 Z1010 82)⟩,⟨(R u82 Z1316 82),(R (R Z2486 u111 111) u128 128),Z4037,(R u82 Z1316 82)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1394,(R u119 Z2632 119),Z4058⟩,⟨Z542,Z1643,(R (R (R Z2935 u59 59) u61 61) u185 185),Z4144⟩,⟨Z814,(R (R (R Z1983 u47 47) u55 55) u167 167),Z3895,Z814⟩,⟨(R u82 Z1115 82),Z2257,(R Z3975 u79 79),(R u82 Z1115 82)⟩⟩,⟨⟨(R u65 Z231 65),Z1438,(R (R (R Z2724 u55 55) u61 61) u181 181),Z4076⟩,⟨Z601,(R u98 Z1732 98),Z2992,Z4164⟩,⟨(R u18 (R Z900 u2 2) 18),Z2052,Z3916,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1210,Z2333,Z4000,Z1210⟩⟩,⟨⟨Z329,Z1510,Z2788,Z4103⟩,⟨Z671,Z1793,(R (R (R Z3094 u59 59) u64 64) u188 188),Z671⟩,⟨Z960,(R u98 Z2152 98),Z3936,Z960⟩,⟨Z1262,Z2435,Z4023,Z1262⟩⟩,⟨⟨(R u65 Z440 65),Z1542,(R u127 (R u119 Z2850 119) 127),(R Z4124 u109 109)⟩,⟨Z779,Z1866,Z3221,Z779⟩,⟨Z1023,(R (R Z2221 u111 111) u123 123),Z3958,Z1023⟩,⟨(R u82 Z1325 82),Z2537,Z4041,(R u82 Z1325 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1337,(R u98 (R u82 Z2577 82) 98),Z4047⟩,⟨(R u65 Z450 65),(R u63 (R u31 Z1560 31) 63),(R (R (R Z2881 u55 55) u64 64) u184 184),(R Z4130 u109 109)⟩,⟨Z784,(R u98 Z1932 98),(R (R Z3227 u125 125) u128 128),Z784⟩,⟨Z1063,Z2233,(R Z3964 u79 79),Z1063⟩⟩,⟨⟨(R u65 Z129 65),Z1423,Z2678,Z4063⟩,⟨Z558,(R (R Z1654 u95 95) u128 128),Z2958,Z4153⟩,⟨Z820,Z2018,Z3901,Z820⟩,⟨(R u119 Z1159 119),Z2266,(R Z3980 u79 79),(R u119 Z1159 119)⟩⟩,⟨⟨(R u65 Z239 65),Z1447,Z2733,(R Z4084 u109 109)⟩,⟨Z615,(R u98 (R Z1745 u66 66) 98),Z3003,Z615⟩,⟨(R u82 Z907 82),Z2062,Z3922,(R u82 Z907 82)⟩,⟨Z1215,Z2368,Z4010,Z1215⟩⟩,⟨⟨(R Z347 u79 79),Z1529,Z2801,Z4110⟩,⟨Z707,(R u98 Z1827 98),(R (R Z3118 u123 123) u128 128),Z707⟩,⟨Z967,(R u98 Z2163 98),Z3944,Z967⟩,⟨Z1273,(R (R Z2461 u64 64) u176 176),Z4029,Z1273⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1375,(R (R (R Z2615 u55 55) u59 59) u179 179),Z4051⟩,⟨(R Z510 u66 66),(R u63 (R u31 Z1568 31) 63),(R u119 Z2891 119),Z4135⟩,⟨Z789,(R u98 Z1943 98),Z3496,Z789⟩,⟨Z1074,Z2245,(R Z3968 u79 79),Z1074⟩⟩,⟨⟨Z184,Z1427,Z2691,Z4068⟩,⟨(R Z563 u79 79),(R u98 (R u65 Z1689 65) 98),(R Z2962 u123 123),Z4157⟩,⟨(R Z824 u79 79),Z2027,Z3906,(R Z824 u79 79)⟩,⟨(R u119 Z1174 119),Z2275,Z3985,(R u119 Z1174 119)⟩⟩,⟨⟨(R Z295 u66 66),Z1490,Z2755,Z4093⟩,⟨Z622,Z1777,Z3013,Z622⟩,⟨(R u82 Z914 82),Z2093,Z3927,(R u82 Z914 82)⟩,⟨Z1223,Z2374,Z4016,Z1223⟩⟩,⟨⟨Z353,Z1534,(R u127 (R u119 Z2837 119) 127),Z4115⟩,⟨Z720,(R u98 Z1837 98),(R Z3123 u128 128),Z720⟩,⟨(R u82 Z1000 82),(R (R (R Z2195 u47 47) u59 59) u171 171),Z3949,(R u82 Z1000 82)⟩,⟨Z1282,(R (R Z2482 u111 111) u128 128),Z4033,Z1282⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R (R Z1390 u95 95) u123 123),Z2623,(R Z4055 u109 109)⟩,⟨Z522,(R u63 (R u31 Z1573 31) 63),Z2912,Z4139⟩,⟨Z795,Z1958,Z3726,Z795⟩,⟨(R u82 Z1108 82),Z2254,(R Z3972 u79 79),(R u82 Z1108 82)⟩⟩,⟨⟨(R Z193 u66 66),Z1432,Z2700,Z4073⟩,⟨Z596,(R u34 (R Z1729 u2 2) 34),Z2968,Z4161⟩,⟨(R u82 (R u65 Z862 65) 82),Z2042,Z3913,(R u82 (R u65 Z862 65) 82)⟩,⟨Z1192,(R (R (R Z2302 u47 47) u61 61) u173 173),Z3994,Z1192⟩⟩,⟨⟨Z309,(R (R Z1497 u95 95) u125 125),Z2782,Z4100⟩,⟨(R (R Z666 u79 79) u109 109),Z1789,Z3071,(R (R Z666 u79 79) u109 109)⟩,⟨Z949,(R u98 Z2145 98),Z3933,Z949⟩,⟨Z1227,(R Z2378 u109 109),Z4020,Z1227⟩⟩,⟨⟨Z402,Z1539,(R u127 (R u119 Z2846 119) 127),Z4121⟩,⟨(R (R Z746 u47 47) u143 143),(R u98 Z1841 98),(R (R (R Z3200 u61 61) u64 64) u190 190),(R (R Z746 u47 47) u143 143)⟩,⟨(R u82 Z1011 82),(R (R Z2217 u111 111) u123 123),Z3954,(R u82 Z1011 82)⟩,⟨(R u82 Z1319 82),(R Z2487 u128 128),Z4038,(R u82 Z1319 82)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1404,(R u119 Z2633 119),Z4059⟩,⟨Z546,Z1644,(R (R (R Z2938 u59 59) u61 61) u185 185),Z4146⟩,⟨Z815,(R u119 Z1990 119),Z3896,Z815⟩,⟨(R u82 Z1121 82),Z2258,(R Z3976 u79 79),(R u82 Z1121 82)⟩⟩,⟨⟨(R u65 Z232 65),Z1439,(R (R (R Z2726 u55 55) u61 61) u181 181),Z4077⟩,⟨Z604,(R u98 Z1735 98),Z2994,Z4165⟩,⟨(R u82 Z901 82),Z2054,Z3917,(R u82 Z901 82)⟩,⟨Z1211,Z2339,Z4004,Z1211⟩⟩,⟨⟨Z332,Z1516,Z2794,(R Z4104 u109 109)⟩,⟨Z699,Z1794,(R (R (R Z3096 u59 59) u64 64) u188 188),Z699⟩,⟨Z961,(R u98 Z2154 98),Z3938,Z961⟩,⟨Z1264,(R (R (R Z2456 u47 47) u64 64) u176 176),(R Z4024 u109 109),Z1264⟩⟩,⟨⟨(R u65 Z443 65),Z1548,(R u127 (R u119 Z2852 119) 127),(R Z4126 u109 109)⟩,⟨Z780,Z1888,Z3222,Z780⟩,⟨Z1051,(R (R Z2222 u111 111) u123 123),Z3959,Z1051⟩,⟨(R u82 Z1328 82),Z2538,Z4043,(R u82 Z1328 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1341,(R u98 (R u82 Z2583 82) 98),Z4048⟩,⟨(R u65 Z452 65),(R u63 (R u31 Z1562 31) 63),(R (R (R Z2883 u55 55) u64 64) u184 184),(R Z4131 u109 109)⟩,⟨Z785,(R u98 Z1936 98),(R Z3229 u128 128),Z785⟩,⟨Z1064,Z2235,(R Z3965 u79 79),Z1064⟩⟩,⟨⟨(R u65 Z130 65),Z1424,Z2681,Z4064⟩,⟨(R Z559 u79 79),(R (R Z1655 u95 95) u128 128),(R (R Z2959 u123 123) u125 125),Z4154⟩,⟨Z821,Z2019,Z3902,Z821⟩,⟨(R u119 Z1162 119),Z2268,Z3981,(R u119 Z1162 119)⟩⟩,⟨⟨Z244,Z1478,(R u119 Z2739 119),Z4086⟩,⟨Z616,Z1746,Z3004,Z616⟩,⟨(R u82 Z909 82),Z2063,Z3923,(R u82 Z909 82)⟩,⟨Z1216,Z2369,Z4012,Z1216⟩⟩,⟨⟨(R Z348 u79 79),Z1530,Z2802,Z4111⟩,⟨Z711,(R u98 Z1828 98),(R (R Z3119 u123 123) u128 128),Z711⟩,⟨(R u82 Z997 82),Z2170,Z3945,(R u82 Z997 82)⟩,⟨Z1274,Z2474,Z4030,Z1274⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1381,(R (R (R Z2616 u55 55) u59 59) u179 179),Z4052⟩,⟨Z512,(R u63 (R u31 Z1569 31) 63),Z2897,Z4136⟩,⟨Z790,(R u98 Z1948 98),Z3633,Z790⟩,⟨Z1076,Z2250,(R Z3969 u79 79),Z1076⟩⟩,⟨⟨(R Z189 u66 66),Z1428,Z2693,(R Z4069 u109 109)⟩,⟨Z565,(R u98 (R u65 Z1692 65) 98),(R (R Z2964 u123 123) u125 125),Z4158⟩,⟨(R Z825 u79 79),Z2030,(R Z3908 u109 109),(R Z825 u79 79)⟩,⟨(R Z1176 u95 95),(R (R (R Z2297 u47 47) u61 61) u173 173),Z3986,(R Z1176 u95 95)⟩⟩,⟨⟨(R Z296 u66 66),(R Z1494 u95 95),Z2767,Z4094⟩,⟨Z628,Z1779,Z3015,Z628⟩,⟨(R u82 (R Z916 u66 66) 82),Z2106,Z3928,(R u82 (R Z916 u66 66) 82)⟩,⟨Z1224,Z2375,Z4017,Z1224⟩⟩,⟨⟨Z381,Z1535,(R u127 (R u119 Z2840 119) 127),Z4117⟩,⟨Z721,(R u98 Z1838 98),Z3177,Z721⟩,⟨(R u82 Z1007 82),(R (R (R Z2196 u47 47) u59 59) u171 171),Z3950,(R u82 Z1007 82)⟩,⟨Z1285,(R (R Z2484 u111 111) u128 128),Z4034,Z1285⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z1392 u95 95) u123 123),(R u119 Z2626 119),Z4056⟩,⟨Z531,Z1606,(R (R (R Z2933 u59 59) u61 61) u185 185),Z4140⟩,⟨Z796,(R (R (R Z1979 u47 47) u55 55) u167 167),Z3756,Z796⟩,⟨(R u82 Z1109 82),Z2255,(R Z3973 u79 79),(R u82 Z1109 82)⟩⟩,⟨⟨(R u65 Z225 65),Z1433,(R (R (R Z2721 u55 55) u61 61) u181 181),Z4074⟩,⟨Z597,(R u98 Z1730 98),Z2969,Z4162⟩,⟨(R u82 (R u65 Z864 65) 82),Z2045,Z3914,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1201,Z2329,Z3996,Z1201⟩⟩,⟨⟨Z310,(R (R Z1499 u95 95) u125 125),Z2783,Z4101⟩,⟨(R (R Z667 u79 79) u109 109),Z1790,(R (R (R Z3092 u59 59) u64 64) u188 188),(R (R Z667 u79 79) u109 109)⟩,⟨Z951,(R u98 Z2148 98),Z3934,Z951⟩,⟨Z1231,(R Z2379 u109 109),Z4021,Z1231⟩⟩,⟨⟨Z403,Z1540,(R u127 (R u119 Z2847 119) 127),Z4122⟩,⟨Z777,Z1850,(R (R (R Z3201 u61 61) u64 64) u190 190),Z777⟩,⟨(R u82 Z1012 82),(R (R Z2219 u111 111) u123 123),Z3956,(R u82 Z1012 82)⟩,⟨(R u82 Z1322 82),Z2488,Z4039,(R u82 Z1322 82)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1410,(R Z2644 u123 123),Z4060⟩,⟨Z547,Z1646,Z2946,Z4148⟩,⟨Z817,(R u119 Z1994 119),(R Z3897 u79 79),Z817⟩,⟨Z1126,Z2261,(R Z3977 u79 79),Z1126⟩⟩,⟨⟨(R u65 Z233 65),Z1441,(R u119 Z2727 119),Z4078⟩,⟨Z611,(R u98 Z1736 98),Z2995,Z4166⟩,⟨(R u82 Z902 82),Z2055,Z3918,(R u82 Z902 82)⟩,⟨Z1212,Z2345,Z4006,Z1212⟩⟩,⟨⟨Z336,Z1519,Z2795,Z4105⟩,⟨Z700,Z1795,Z3111,Z700⟩,⟨Z963,(R u98 Z2157 98),(R Z3940 u79 79),Z963⟩,⟨Z1265,(R (R (R Z2458 u47 47) u64 64) u176 176),Z4025,Z1265⟩⟩,⟨⟨(R u65 Z446 65),Z1551,(R u119 Z2855 119),(R Z4127 u109 109)⟩,⟨Z781,(R Z1900 u109 109),(R (R Z3224 u125 125) u128 128),Z781⟩,⟨Z1052,Z2223,Z3960,Z1052⟩,⟨(R u82 Z1329 82),Z2539,Z4044,(R u82 Z1329 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z1369,(R u98 (R u82 Z2586 82) 98),Z4049⟩,⟨(R Z507 u66 66),(R u63 (R u31 Z1563 31) 63),(R (R (R Z2884 u55 55) u64 64) u184 184),(R Z4132 u109 109)⟩,⟨Z786,(R u98 Z1937 98),Z3328,Z786⟩,⟨Z1069,Z2240,(R Z3966 u79 79),Z1069⟩⟩,⟨⟨Z139,Z1425,Z2682,Z4066⟩,⟨(R Z560 u79 79),(R (R Z1656 u95 95) u128 128),(R (R Z2960 u123 123) u125 125),Z4155⟩,⟨Z822,Z2020,Z3903,Z822⟩,⟨(R u119 Z1168 119),Z2269,Z3982,(R u119 Z1168 119)⟩⟩,⟨⟨Z275,Z1479,(R Z2751 u125 125),Z4090⟩,⟨Z617,Z1752,Z3007,Z617⟩,⟨(R u82 Z910 82),Z2064,Z3924,(R u82 Z910 82)⟩,⟨Z1217,Z2370,Z4014,Z1217⟩⟩,⟨⟨(R Z350 u79 79),Z1532,Z2805,Z4112⟩,⟨Z713,(R u98 Z1829 98),(R (R Z3120 u123 123) u128 128),Z713⟩,⟨(R u82 Z998 82),(R (R (R Z2191 u47 47) u59 59) u171 171),Z3946,(R u82 Z998 82)⟩,⟨Z1277,Z2476,Z4031,Z1277⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1388 u95 95),(R (R (R Z2619 u55 55) u59 59) u179 179),Z4053⟩,⟨Z518,(R u63 (R u31 Z1571 31) 63),Z2901,Z4137⟩,⟨Z792,(R u98 Z1949 98),Z3639,Z792⟩,⟨(R u82 Z1103 82),Z2252,(R Z3970 u79 79),(R u82 Z1103 82)⟩⟩,⟨⟨(R Z190 u66 66),Z1429,Z2696,Z4070⟩,⟨Z594,(R u98 (R u65 Z1694 65) 98),Z2965,Z4159⟩,⟨(R Z826 u79 79),Z2031,Z3909,(R Z826 u79 79)⟩,⟨Z1182,(R (R (R Z2299 u47 47) u61 61) u173 173),Z3988,Z1182⟩⟩,⟨⟨Z300,(R (R Z1495 u95 95) u125 125),Z2768,Z4096⟩,⟨Z650,Z1780,Z3016,Z650⟩,⟨Z917,(R Z2112 u109 109),Z3929,Z917⟩,⟨Z1225,(R Z2376 u109 109),Z4018,Z1225⟩⟩,⟨⟨Z388,Z1536,(R u127 (R u119 Z2841 119) 127),Z4118⟩,⟨Z722,(R u98 Z1839 98),(R (R (R Z3198 u61 61) u64 64) u190 190),Z722⟩,⟨(R u82 Z1009 82),Z2200,(R Z3951 u109 109),(R u82 Z1009 82)⟩,⟨Z1286,(R (R Z2485 u111 111) u128 128),Z4035,Z1286⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z1393 u95 95) u123 123),(R u119 Z2627 119),Z4057⟩,⟨Z541,(R u31 Z1609 31),(R (R (R Z2934 u59 59) u61 61) u185 185),Z4142⟩,⟨Z797,(R (R (R Z1982 u47 47) u55 55) u167 167),Z3868,Z797⟩,⟨(R u82 Z1113 82),Z2256,(R Z3974 u79 79),(R u82 Z1113 82)⟩⟩,⟨⟨(R u65 Z226 65),Z1437,(R (R (R Z2722 u55 55) u61 61) u181 181),Z4075⟩,⟨Z598,(R u98 Z1731 98),Z2977,Z4163⟩,⟨(R u82 (R u65 Z866 65) 82),Z2051,Z3915,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1202,Z2332,(R Z3998 u109 109),Z1202⟩⟩,⟨⟨Z320,Z1500,Z2787,Z4102⟩,⟨(R (R Z668 u79 79) u109 109),Z1792,(R (R (R Z3093 u59 59) u64 64) u188 188),(R (R Z668 u79 79) u109 109)⟩,⟨Z952,(R u98 Z2151 98),Z3935,Z952⟩,⟨Z1235,(R Z2380 u109 109),Z4022,Z1235⟩⟩,⟨⟨Z405,Z1541,(R u127 (R u119 Z2849 119) 127),Z4123⟩,⟨Z778,Z1852,Z3220,Z778⟩,⟨Z1021,(R Z2220 u123 123),Z3957,Z1021⟩,⟨(R u82 Z1323 82),Z2499,(R Z4040 u109 109),(R u82 Z1323 82)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1413,Z2647,Z4061⟩,⟨Z548,Z1649,Z2947,Z4150⟩,⟨Z818,(R Z2006 u111 111),Z3899,Z818⟩,⟨Z1129,Z2262,(R Z3978 u79 79),Z1129⟩⟩,⟨⟨(R u65 Z237 65),Z1444,(R u119 Z2729 119),Z4080⟩,⟨Z612,(R u98 Z1739 98),Z2997,Z4167⟩,⟨(R u82 Z903 82),Z2060,(R Z3919 u79 79),(R u82 Z903 82)⟩,⟨Z1213,Z2348,Z4007,Z1213⟩⟩,⟨⟨Z342,Z1527,Z2799,Z4107⟩,⟨Z701,Z1796,Z3112,Z701⟩,⟨Z964,(R u98 Z2158 98),Z3942,Z964⟩,⟨Z1267,(R (R (R Z2459 u47 47) u64 64) u176 176),Z4027,Z1267⟩⟩,⟨⟨(R u65 Z447 65),Z1552,Z2859,(R Z4128 u109 109)⟩,⟨Z782,(R Z1903 u109 109),(R (R Z3225 u125 125) u128 128),Z782⟩,⟨Z1057,Z2229,(R Z3962 u79 79),Z1057⟩,⟨(R u82 Z1331 82),(R u34 (R u18 Z2560 18) 34),Z4045,(R u82 Z1331 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
