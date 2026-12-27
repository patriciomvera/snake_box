import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s2577967 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 131955220676686) (lf 155655) (lf 155655)) (lf 97318524477583) (lf 118761350283414) (lf 3408159)) (node (lf 96217938911367) (lf 66524279136281) (lf 123709823844560) (lf 3359083)) (node (lf 119307817394327) (lf 1026937276964864194) (lf 62129722712141) (lf 1335452)) (node (lf 811043) (lf 1071971074416623758) (lf 991287) (lf 119858445107246))) (node (node (node (lf 2617368583) (lf 15705350250) (lf 2617368583) (lf 2617368583)) (lf 132503030849705) (lf 16711950553) (lf 3506479)) (node (lf 936836693155233928) (lf 136902151184537) (lf 16040927459) (lf 3252619)) (node (lf 14765236372) (lf 7047159881) (lf 16175194287) (lf 10940039198)) (node (lf 1368103) (lf 123709085573321) (lf 1121530463204868280) (lf 15369420854))) (node (node (lf 1188989885655097350) (lf 102816619602099) (lf 120960977617098) (lf 3162439)) (node (lf 86321931657363) (lf 1581121) (lf 1621361843598295112) (lf 102264245534736)) (node (lf 53330676293663) (lf 129206509478091) (lf 132506789224625) (lf 11677319203)) (node (lf 15637815465) (lf 8855446076609772716176) (lf 137455329968348) (lf 136351925076026))) (node (node (lf 43433863553039) (lf 1499191) (lf 15101305045) (lf 3473755)) (node (lf 10671546515) (lf 1859779) (lf 1630362445917470762) (lf 95667712540696)) (node (lf 106113677893785) (lf 7315628109) (lf 1126034063570518226) (lf 15033172003)) (node (lf 129204361715851) (lf 14564368595) (lf 3350935) (lf 15033983072)))) (node (node (node (node (lf 1335431) (lf 14630559834) (lf 1335431) (lf 1335431)) (lf 1071953480082833550) (lf 14094483606) (lf 3522847)) (node (lf 6420178585566483398790) (lf 136901614297269) (lf 1859683) (lf 3244397)) (node (lf 7969714099905612644488) (lf 13893181639) (lf 132507057873101) (lf 12886179904)) (node (lf 1859747) (lf 53331750412361) (lf 8121032793) (lf 128654538260526))) (node (node (node (lf 4765048839) (lf 16242221170) (lf 4765048839) (lf 4765048839)) (lf 106114751766673) (lf 16711884953) (lf 3375425)) (node (lf 1204243) (lf 9150449853405299277976) (lf 15637995687) (lf 3424633)) (node (lf 88521357582479) (lf 15638012103) (lf 1958095) (lf 105563719991326)) (node (lf 12282306727) (lf 123709085573265) (lf 2056411) (lf 136351656640566))) (node (node (lf 110512261243017) (lf 102816619585683) (lf 1810525) (lf 3359055)) (node (lf 954862087519248530) (lf 12953518240) (lf 16712016073) (lf 113259361976336)) (node (lf 53330676293649) (lf 129206375243915) (lf 1085498367650955440) (lf 12482723875)) (node (lf 8560118009301034123400) (lf 14698586323) (lf 137455329968348) (lf 119859653066816))) (node (node (lf 87420906365067) (lf 101717107957927) (lf 15101304989) (lf 3375457)) (node (lf 12282224791) (lf 630857) (lf 131407546245291) (lf 10201096216)) (node (lf 123708011454621) (lf 14832771277) (lf 2007157) (lf 15704809578)) (node (lf 8633913990596238000266) (lf 14832836821) (lf 3383707) (lf 15705071722)))) (node (node (node (node (lf 1597579) (lf 133055537627226) (lf 1597579) (lf 1597579)) (lf 62126769446959) (lf 66526963769417) (lf 3326245)) (node (lf 1187857) (lf 101717107875993) (lf 827491) (lf 3375473)) (node (lf 3959676947) (lf 1695943) (lf 16175177933) (lf 14631010394)) (node (lf 1482915) (lf 62127843434513) (lf 13872496542763149099064) (lf 102266795671606))) (node (node (node (lf 10134610055) (lf 133056611369066) (lf 10134610055) (lf 10134610055)) (lf 132504104607913) (lf 123709622395033) (lf 3522881)) (node (lf 10134659219) (lf 138001260109995) (lf 16040648871) (lf 3416479)) (node (lf 87971601760398) (lf 14027399305) (lf 1657386792527921232) (lf 119857371365406)) (node (lf 12282290311) (lf 132505178579089) (lf 16846315707) (lf 113262180548666))) (node (node (lf 13624270987) (lf 6863008549520194945170) (lf 123709890977997) (lf 3539279)) (node (lf 30238650343447) (lf 1597507) (lf 136905372803241) (lf 128652524994576)) (node (lf 123705863954589) (lf 129207314768011) (lf 13651113095330339110962) (lf 548899)) (node (lf 102816082665643) (lf 16309248211) (lf 3162371) (lf 131954281152576))) (node (node (lf 96216999387271) (lf 101167352135846) (lf 1843297) (lf 3514795)) (node (lf 48932092846103) (lf 1646787) (lf 138004481728715) (lf 123155503644696)) (node (lf 7084274890716363292816) (lf 1504246261309063238) (lf 136905641320629) (lf 16241680498)) (node (lf 15906250925) (lf 14832803989) (lf 3457297) (lf 16241942642)))) (node (node (node (node (lf 1105927) (lf 128657893703776) (lf 1105927) (lf 1105927)) (lf 97318524526737) (lf 15101272277) (lf 3309867)) (node (lf 114909770817679) (lf 136902151184565) (lf 1876195) (lf 3539313)) (node (lf 10738704532) (lf 1646665) (lf 8855504637150434525356) (lf 16107405424)) (node (lf 1482925) (lf 62128917192721) (lf 136904835801273) (lf 113261912113206))) (node (node (node (lf 13355901063) (lf 136355683172466) (lf 13355901063) (lf 13355901063)) (lf 8855234388183685070992) (lf 6241869899) (lf 3227973)) (node (lf 14161207443) (lf 16778748074) (lf 130857454583974) (lf 86871082516496)) (node (lf 35736342749209) (lf 1663051) (lf 132507192107217) (lf 128653464518686)) (node (lf 11342766217) (lf 132506252353681) (lf 16846332141) (lf 15369453626))) (node (node (lf 1171471) (lf 12148170901) (lf 121510733455517) (lf 3178841)) (node (lf 10671562903) (lf 811075) (lf 59930565173291) (lf 10470227992)) (node (lf 106113677910161) (lf 1679437) (lf 134706483585203) (lf 13825064995)) (node (lf 129205167038635) (lf 8929206032956583854226) (lf 3252619) (lf 13826023502))) (node (node (lf 113811198713999) (lf 100617260679318) (lf 1585320401323032608) (lf 3342691)) (node (lf 84628054252200188107210760) (lf 1745097) (lf 8781713157805590528170) (lf 131951596797976)) (node (lf 8265006124671490523280) (lf 114912858267791) (lf 16712114357) (lf 105564793733166)) (node (lf 1360113478899417102) (lf 14564352151) (lf 3162391) (lf 123159127523406))))) (node (node (node (node (node (lf 1161964990027153414) (lf 133054732320846) (lf 1161964990027153414) (lf 1161964990027153414)) (lf 1071953480082866342) (lf 14497235094) (lf 3440927)) (node (lf 113810124955783) (lf 66524816023577) (lf 123709823844512) (lf 3391851)) (node (lf 101715631349909) (lf 1630279) (lf 1639370194860933196) (lf 11678220334)) (node (lf 1368227) (lf 1071970524325265550) (lf 942135) (lf 123156980039726))) (node (node (node (lf 4764852231) (lf 16107044965) (lf 4764852231) (lf 4764852231)) (lf 106114751783057) (lf 15101272217) (lf 3522863)) (node (lf 936845489248256136) (lf 136901614182553) (lf 15638225095) (lf 3277175)) (node (lf 120957017759892) (lf 5973286921) (lf 1958123) (lf 95668115193886)) (node (lf 1324087979878400006) (lf 132505178595529) (lf 136904768684216) (lf 128655075131446))) (node (node (lf 84122371432583) (lf 100617462112403) (lf 137453719216338) (lf 3211591)) (node (lf 99516339658901) (lf 1441187618644951072) (lf 16712081641) (lf 105562780467216)) (node (lf 35736342700049) (lf 113813212455051) (lf 1085498367919587536) (lf 11678277678)) (node (lf 12416524425) (lf 1728595) (lf 16779215084) (lf 12885450816))) (node (node (lf 25840603750407) (lf 3825655847) (lf 123709890928797) (lf 3490139)) (node (lf 12282159251) (lf 598083) (lf 1630362445917274154) (lf 100065759117336)) (node (lf 123705863938201) (lf 14027432139) (lf 1126034063570518194) (lf 15033720928)) (node (lf 129205167022219) (lf 14832804051) (lf 3482023) (lf 1597541)))) (node (node (node (node (lf 1597575) (lf 15369715802) (lf 1597575) (lf 1597575)) (lf 1071952929991475342) (lf 1777753) (lf 3178789)) (node (lf 7600770206283894702214) (lf 106115288719529) (lf 13060808269526108487714) (lf 3309933)) (node (lf 7969822190145161576596) (lf 1646791) (lf 132507057873069) (lf 1278019)) (node (lf 19596607522) (lf 44535523123217) (lf 8121032761) (lf 131953073193006))) (node (node (node (lf 9597689991) (lf 16643981413) (lf 9597689991) (lf 9597689991)) (lf 132504104607917) (lf 136904298930389) (lf 3440961)) (node (lf 172051) (lf 1531963) (lf 16040878279) (lf 3449251)) (node (lf 87971601760398) (lf 13490512009) (lf 1958063) (lf 10603749406)) (node (lf 100617059360903) (lf 132505178595473) (lf 2056379) (lf 105565599039546))) (node (node (lf 900812294115631238) (lf 133603213631667) (lf 53332555817045) (lf 3408207)) (node (lf 1237015) (lf 12953452704) (lf 16712016041) (lf 119856431841296)) (node (lf 88521357631641) (lf 129207314800843) (lf 1085497268139327664) (lf 12483584058)) (node (lf 1400875) (lf 16309199059) (lf 16376496348) (lf 123158187999296))) (node (node (lf 96216999387275) (lf 101717107957911) (lf 14832803997) (lf 3408225)) (node (lf 12282159239) (lf 696393) (lf 130307900334283) (lf 13087473688)) (node (lf 106113677861009) (lf 15906513101) (lf 1675405039932047444) (lf 16107044899)) (node (lf 8633913991695749628042) (lf 16443449557) (lf 3293449) (lf 16107044931)))) (node (node (node (node (lf 1335443) (lf 136354072559706) (lf 1335443) (lf 1335443)) (lf 62125695688721) (lf 53332287234073) (lf 3162407)) (node (lf 44533509398537) (lf 136901614297257) (lf 860261) (lf 3457393)) (node (lf 6107160595) (lf 13893165191) (lf 16175177901) (lf 15033663584)) (node (lf 1417385) (lf 62128917192781) (lf 136905641238745) (lf 105565330604086))) (node (node (node (lf 11208351879) (lf 136355146301546) (lf 11208351879) (lf 11208351879)) (lf 132503030800529) (lf 136904298930329) (lf 3547567)) (node (lf 12013707411) (lf 12550815914) (lf 130857454813382) (lf 3383707)) (node (lf 10671538318) (lf 15638143177) (lf 1657386792527921200) (lf 123155906297886)) (node (lf 6715398561535624495238) (lf 132506252353737) (lf 16846250203) (lf 119859250413626))) (node (node (lf 13624500363) (lf 8929043885775664726162) (lf 15101305051) (lf 3162451)) (node (lf 10256632912558071889926) (lf 581699) (lf 136904835670185) (lf 131951059927056)) (node (lf 88521357598865) (lf 8043708269824413548682) (lf 138005152948403) (lf 1597475)) (node (lf 96218878664843) (lf 14698569875) (lf 3187075) (lf 133053792796736))) (node (node (lf 113809185431687) (lf 101167352135830) (lf 53332555800657) (lf 3539297)) (node (lf 48932092846089) (lf 1679555) (lf 138004481728683) (lf 10201374744)) (node (lf 8264866511433774596240) (lf 1504246261309063182) (lf 16443662549) (lf 16643981347)) (node (lf 129754184655018) (lf 16443416725) (lf 3490065) (lf 16643981379)))) (node (node (node (node (lf 1543577607) (lf 131956428636256) (lf 1543577607) (lf 1543577607)) (lf 132503030849709) (lf 16711885013) (lf 3359023)) (node (lf 114910844559503) (lf 136901614280857) (lf 1908965) (lf 3391859)) (node (lf 120957017759892) (lf 5973286983) (lf 16175194347) (lf 16241623154)) (node (lf 1876141) (lf 123709085573325) (lf 136905574121688) (lf 119858981978166))) (node (node (lf 13356032135) (lf 8855301943827497320592) (lf 1558296054712647754) (lf 3260741)) (node (lf 14161436819) (lf 137451504287914) (lf 130857051930790) (lf 10939924496)) (node (lf 53328528793625) (lf 58829174317131) (lf 132507057856721) (lf 131951999451166)) (node (lf 15637749927) (lf 8855446076609906966728) (lf 16846332125) (lf 128655343566906))) (node (node (lf 43431850270727) (lf 16443154611) (lf 14832853197) (lf 3211609)) (node (lf 10268893319) (lf 1630403) (lf 59930564976683) (lf 86871619387416)) (node (lf 123705863954577) (lf 5436448843) (lf 138005018599635) (lf 13825761358)) (node (lf 129204227498123) (lf 1744981) (lf 3260675) (lf 14630469699))) (node (node (lf 96217938911371) (lf 1515577) (lf 1585320401054597152) (lf 3178857)) (node (lf 101715094462613) (lf 1876169) (lf 9224444023324234301610) (lf 133051108442136)) (node (lf 1335331) (lf 113813078204559) (lf 136905641074869) (lf 11677491246)) (node (lf 1360113478899384334) (lf 14564253847) (lf 3424537) (lf 13825253454))))) (node (node (node (node (node (lf 1138823) (lf 136353267253326) (lf 1138823) (lf 1138823)) (lf 8781442908838841073806) (lf 118761350283414) (lf 3473695)) (node (lf 113811198697607) (lf 106115288719541) (lf 123709823778976) (lf 3506539)) (node (lf 119307817394325) (lf 1468213065706651654) (lf 1639371844329701452) (lf 12215091254)) (node (lf 1400995) (lf 1712209) (lf 205616728391734) (lf 11677769774))) (node (node (node (lf 2617434119) (lf 16108003440) (lf 2617434119) (lf 2617434119)) (lf 132504104607919) (lf 16711885001) (lf 3244349)) (node (lf 936845490254913678) (lf 7084382990303170461848) (lf 15638225063) (lf 3309943)) (node (lf 1302559) (lf 14027399367) (lf 16040943823) (lf 100066161770526)) (node (lf 100617059377319) (lf 114912858284177) (lf 2056435) (lf 131953610063926))) (node (node (lf 92919001391241) (lf 133602945179827) (lf 137453719216330) (lf 3293511)) (node (lf 117108525703317) (lf 106115288670369) (lf 16175145161) (lf 9664225296)) (node (lf 53328528744465) (lf 129207314784459) (lf 1085498367919587504) (lf 12214255651)) (node (lf 15637881001) (lf 63228026183699) (lf 16779215068) (lf 13087801408))) (node (node (lf 43432789794823) (lf 3825655831) (lf 15101305037) (lf 3539291)) (node (lf 100615985488007) (lf 630851) (lf 1630361895557480490) (lf 102264782405656)) (node (lf 106113677893777) (lf 14832738507) (lf 1126034063570387122) (lf 1335397)) (node (lf 6862972516324592599178) (lf 16443416787) (lf 3514795) (lf 1876163)))) (node (node (node (node (lf 1204363) (lf 128657491050586) (lf 1204363) (lf 1204363)) (lf 1450033) (lf 66526963769429) (lf 3227941)) (node (lf 7600842263877932630150) (lf 106115288719513) (lf 16309379299) (lf 3342701)) (node (lf 7969822190145161576584) (lf 13490512007) (lf 15906726093) (lf 1597596)) (node (lf 1384611) (lf 62128917192783) (lf 8120901689) (lf 133052584837166))) (node (node (node (lf 11208302727) (lf 16644874360) (lf 11208302727) (lf 11208302727)) (lf 132503030833297) (lf 123709622493337) (lf 3473729)) (node (lf 188435) (lf 483371) (lf 16040878247) (lf 3187075)) (node (lf 10738720918) (lf 14564335817) (lf 16040714415) (lf 13087522846)) (node (lf 12282355879) (lf 132506252353741) (lf 16846315755) (lf 12482797626))) (node (node (lf 900812294652502150) (lf 133602945163411) (lf 53332555817037) (lf 3457359)) (node (lf 17044108140563) (lf 106115221553312) (lf 15638012073) (lf 123154966773776)) (node (lf 88521357631633) (lf 120410416439435) (lf 1990771) (lf 12885426211)) (node (lf 58827831894059) (lf 14295916691) (lf 2056431) (lf 15369502784))) (node (node (lf 113809185431691) (lf 101717107859607) (lf 14832738461) (lf 3473761)) (node (lf 6715326495144419672198) (lf 696397) (lf 130307900334251) (lf 113259898847256)) (node (lf 123705863905425) (lf 15906611405) (lf 16712114419) (lf 16107462768)) (node (lf 11879686315) (lf 14564368533) (lf 3326221) (lf 16107724912)))) (node (node (node (node (lf 1597587) (lf 15033213024) (lf 1597587) (lf 1597587)) (lf 62126769446929) (lf 66526963769369) (lf 3211559)) (node (lf 82209907429036952849072136) (lf 136901614297241) (lf 893029) (lf 3482023)) (node (lf 6107389983) (lf 13893165191) (lf 132507057627309) (lf 1876124)) (node (lf 1482921) (lf 53331750395921) (lf 136905641238713) (lf 12214362166))) (node (node (node (lf 13355835527) (lf 133057014022256) (lf 13355835527) (lf 13355835527)) (lf 132504104607889) (lf 9150593986187708924056) (lf 3178821)) (node (lf 14161191059) (lf 137451504287914) (lf 130857454813350) (lf 83572547584016)) (node (lf 1318945) (lf 14564270217) (lf 1657386792527724592) (lf 10604027934)) (node (lf 11879653543) (lf 123709085524113) (lf 16846250171) (lf 123157785346106))) (node (node (lf 111062084075659) (lf 8929061900174174208146) (lf 123709890977949) (lf 3277139)) (node (lf 10268893331) (lf 614467) (lf 9150666052578913616040) (lf 133050571571216)) (node (lf 106113677910169) (lf 8634004080183119200394) (lf 134706483716307) (lf 1335363)) (node (lf 129204361732267) (lf 16309182611) (lf 3195139) (lf 136352327729216))) (node (node (lf 96217938927759) (lf 828762948696850582) (lf 1585320401323098192) (lf 3195235)) (node (lf 84626873552489231146975240) (lf 1745091) (lf 9224444023324234498250) (lf 15369175064)) (node (lf 8265006124671624773784) (lf 1504246261309030414) (lf 16443662517) (lf 16644333688)) (node (lf 1433647) (lf 9003002018649834406036) (lf 3522833) (lf 16644595832)))) (node (node (node (node (lf 2617319431) (lf 133055940280416) (lf 2617319431) (lf 2617319431)) (lf 106114751783081) (lf 14564368537) (lf 3408175)) (node (lf 114910844690577) (lf 106115288604825) (lf 1941733) (lf 3228021)) (node (lf 120957017759892) (lf 7047028807) (lf 1974511) (lf 16644276344)) (node (lf 1876149) (lf 132505178595533) (lf 136905574121656) (lf 123157516910646))) (node (node (lf 13745036271623) (lf 8855301943827497287824) (lf 121510733439179) (lf 3293509)) (node (lf 1220629) (lf 137451504287914) (lf 1908841) (lf 95667175669776)) (node (lf 35736342749201) (lf 58829979639883) (lf 132507057856689) (lf 133051511095326)) (node (lf 12416589993) (lf 8265082710607389065360) (lf 16846266589) (lf 131953878499386))) (node (node (lf 25840603766799) (lf 12416622741) (lf 121510733389981) (lf 3359067)) (node (lf 12282175639) (lf 1663171) (lf 58830516477995) (lf 10200834072)) (node (lf 123708011454623) (lf 6241755211) (lf 138005018599603) (lf 14630469667)) (node (lf 102816082649227) (lf 6241853525) (lf 3293443) (lf 14631329882))) (node (node (lf 113810124955787) (lf 35737953558553) (lf 123709890961569) (lf 3309929)) (node (lf 119307280507029) (lf 1745101) (lf 9224444022773874507946) (lf 136349643374616)) (node (lf 319523) (lf 1071971074416656582) (lf 9150688575524852891828) (lf 13087653934)) (node (lf 1360112928808026126) (lf 14161600663) (lf 3522841) (lf 15369617486))))) (node (node (node (node (node (lf 1204359) (lf 123159932829786) (lf 1204359) (lf 1204359)) (lf 1071953480082866318) (lf 14497136790) (lf 3490079)) (node (lf 113811198828687) (lf 101717107974297) (lf 123709555343520) (lf 3539307)) (node (lf 119309428072601) (lf 13893181639) (lf 16175177963) (lf 12483526714)) (node (lf 1466531) (lf 53331750412365) (lf 2039929) (lf 15369355310))) (node (node (node (lf 4764917767) (lf 16241279077) (lf 4764917767) (lf 4764917767)) (lf 132503030849681) (lf 14564270233) (lf 3350935)) (node (lf 936845490254913672) (lf 9150418326558640242840) (lf 16040927399) (lf 3342711)) (node (lf 1288047087694561294) (lf 14564270279) (lf 16040943791) (lf 102265185058846)) (node (lf 11745435815) (lf 132506252353743) (lf 2056427) (lf 133053121708086))) (node (node (lf 110511187435657) (lf 133603213615283) (lf 137453652033738) (lf 3342663)) (node (lf 954862087250813074) (lf 12953518256) (lf 16175145129) (lf 13087408144)) (node (lf 53330676293657) (lf 120410282221707) (lf 1085498367919390896) (lf 12215148598)) (node (lf 15637749897) (lf 12470512450370236071954) (lf 16779149532) (lf 113262583201856))) (node (node (lf 43433863667727) (lf 3691307031) (lf 123709890863261) (lf 3318163)) (node (lf 10671546503) (lf 696387) (lf 131407546245347) (lf 105563317338136)) (node (lf 123705863938193) (lf 15906480331) (lf 1126033512673722546) (lf 1876131)) (node (lf 8633859947400709554314) (lf 14295916693) (lf 3547567) (lf 15704342595)))) (node (node (node (node (lf 1335435) (lf 131956025983066) (lf 1335435) (lf 1335435)) (lf 35737416622097) (lf 53332287332377) (lf 3309861)) (node (lf 7600842271574514024582) (lf 136902151184567) (lf 8929278099347788546210) (lf 3285391)) (node (lf 7969822190145161560200) (lf 13490512007) (lf 15906726061) (lf 13825704014)) (node (lf 1417379) (lf 53331750412305) (lf 66527500640313) (lf 136351119769646))) (node (node (node (lf 13355786375) (lf 131957099724906) (lf 13355786375) (lf 13355786375)) (lf 106114751733905) (lf 136904298930377) (lf 3506497)) (node (lf 679955) (lf 3959840811) (lf 15235342503) (lf 3219847)) (node (lf 10738720910) (lf 15638077641) (lf 1974385) (lf 113260301500446)) (node (lf 11745419399) (lf 123709085556881) (lf 16846315739) (lf 13087752250))) (node (node (lf 11476787339) (lf 133603213598867) (lf 123709890978005) (lf 3490127)) (node (lf 17044108140551) (lf 106115221553312) (lf 136905372803273) (lf 15369109520)) (node (lf 106113677910173) (lf 129206509461643) (lf 7718330451) (lf 12886237248)) (node (lf 1342104577880973346) (lf 133605361361107) (lf 2048238) (lf 128655746220096))) (node (node (lf 87420906365063) (lf 100617327796375) (lf 8265136760400524181660) (lf 3490145)) (node (lf 1253401) (lf 11953940565911115726914) (lf 130307900137643) (lf 119856968712216)) (node (lf 123708011454609) (lf 1695823) (lf 136905641320661) (lf 16241279011)) (node (lf 15906218155) (lf 16443482325) (lf 3375377) (lf 16241279043)))) (node (node (node (node (lf 873787397950750854) (lf 15369764960) (lf 873787397950750854) (lf 873787397950750854)) (lf 106114751783085) (lf 12691900403601361141784) (lf 3326247)) (node (lf 97317584773263) (lf 106115288703129) (lf 958565) (lf 3506545)) (node (lf 6107389971) (lf 1630343) (lf 15906480301) (lf 15704752234)) (node (lf 1876137) (lf 53331750363153) (lf 136905641107641) (lf 13087719478))) (node (node (node (lf 11208417415) (lf 136355548954736) (lf 11208417415) (lf 11208417415)) (lf 7084346957107568115856) (lf 1794139) (lf 3195205)) (node (lf 12013723795) (lf 16778748082) (lf 127558517047462) (lf 10470162448)) (node (lf 18144022437905) (lf 15638012041) (lf 1657386792259289136) (lf 15369224222)) (node (lf 12416524455) (lf 132505178546321) (lf 16846119099) (lf 12483076154))) (node (node (lf 2195532) (lf 12416622771) (lf 14832853205) (lf 3342675)) (node (lf 100615985504407) (lf 680003) (lf 1925227) (lf 136349106503696)) (node (lf 123705863954585) (lf 8634058123378647646346) (lf 134706483716275) (lf 1597603)) (node (lf 102815948431499) (lf 133605361344659) (lf 3219847) (lf 13825065027))) (node (node (lf 113810124972175) (lf 101167352037526) (lf 1585320401323098144) (lf 3309923)) (node (lf 84628054252200188107210772) (lf 1679561) (lf 9224444023324234498218) (lf 128653061865496)) (node (lf 8265006124671624741008) (lf 1504245711217672206) (lf 16712114389) (lf 100067235512366)) (node (lf 1360113478899417126) (lf 14564352199) (lf 3326229) (lf 119860592590926)))) (node (node (node (node (lf 4764803079) (lf 136354475212896) (lf 4764803079) (lf 4764803079)) (lf 97318524493969) (lf 15101272265) (lf 3457327)) (node (lf 792721505079378056) (lf 136902151184553) (lf 2007269) (lf 3162487)) (node (lf 14765260957) (lf 7047094345) (lf 16175194319) (lf 10603487262)) (node (lf 1026919682631073954) (lf 114912858316945) (lf 136905573990584) (lf 12214640694))) (node (node (lf 40133852274697) (lf 8855301943827363070096) (lf 1126020867820241098) (lf 3342661)) (node (lf 151738241949714) (lf 2588730) (lf 66528037642313) (lf 100065222246416)) (node (lf 53328528793617) (lf 120410416455883) (lf 132507057660081) (lf 136350046027806)) (node (lf 11879653513) (lf 8855378520966094717072) (lf 16443613405) (lf 133053390143546))) (node (node (lf 43432789811215) (lf 16443187381) (lf 14832853149) (lf 3391835)) (node (lf 100615985488019) (lf 1728707) (lf 1630362445917470794) (lf 10939990040)) (node (lf 88521223381137) (lf 7315497035) (lf 133605898215603) (lf 14631067738)) (node (lf 129205167055019) (lf 6241820693) (lf 3326211) (lf 15033172035))) (node (node (lf 113811198697611) (lf 66524816023607) (lf 123709622460577) (lf 3342697)) (node (lf 101715631349911) (lf 1876181) (lf 1941613) (lf 10604478494)) (node (lf 352291) (lf 936862535504150670) (lf 991347) (lf 113261375242286)) (node (lf 97318524510351) (lf 14497235142) (lf 3359007) (lf 128656685744206))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1e0a41dc3d107fd 0x140a41ec6cd0426 0x8543bc483f892a 0x84436148418426) (w 0xdc2420c8410d7a 0xcb41804843871a 0x211e18183fe908b 0x18a22ffc6b30bfd)) (q (w 0x105437c48498d66 0x1f02425c8371036 0x13c044484d822a 0x18c62f38630909f) (w 0x179431748518586 0x1aa2429c6070586 0x123425946a98d56 0x215e213830090ab))) (q (q (w 0x11ea42cc6b30c35 0x17fc334485b8282 0x364099485d824e 0x1cec1cc86b890bf) (w 0x18f4333860e90c3 0x1cea431c2ef0316 0x212430d4865822a 0xb7417084f49093)) (q (w 0x21a60dd84d490cf 0xe02435c3d1087d 0xd8c422486d8062 0x1a42438c38110df) (w 0xe9418048738d66 0x183c0c54875873e 0x21de06081228c1f 0x182243cc3430601)))) (q (q (q (w 0x1a8434446098bce 0x140e17785030c72 0xafa2f9c6710be5 0x62c30685d90c4a) (w 0x17660ef820a857f 0x1a42312c1cb0571 0x844161487b90b2 0x21fe09a812e90fb)) (q (w 0x1812440c24f056d 0x1cca441c61f0d2a 0x221e4038885822a 0x203a444c1150e7d) (w 0x51423d486590ca 0x36c203488b8732 0x21c64388382911b 0x1c9c447c1cd03f1))) (q (q (w 0x4f436648918e46 0x163c29b48938282 0x19a434882c308f6 0x93c00b458f8c52) (w 0xea41c0424f830e 0x225e0748132912b 0x151244cc34306f9 0x226e2e6854906d6)) (q (w 0x101a016c02d0099 0x226244ec325065a 0x12c420348998b9a 0x344093489f8b9e) (w 0x95c12848a18276 0x1f2422987ca9147 0x229e2838542914b 0x130c454c1ad0969))))) (q (q (q (q (w 0x1f443bc87930a3a 0x10a42d148ab8faa 0x22be14b819e915b 0xada458c431090d) (w 0x36409648b38b56 0x4ba45bc723116b 0x109c08448b9810e 0x19c433748bb81b2)) (q (w 0x193245fc62f117b 0x8c4166464d8d2a 0x230e1d984869183 0x1884462c6710c9d) (w 0x1976359865c918f 0x1d7c00b48c98cd2 0x1d3c00b475f8fba 0x1f8400b474f8f8a))) (q (q (w 0x1d2c00b47638ec6 0xe84180474b8f5e 0x120c243846508c2 0x2336188837c9197) (w 0xc04232839b0909 0x233e4658431085a 0x1194468c4610601 0x171c0f882ca91a7)) (q (w 0x22be14e88ae91ab 0x16a422d833f0889 0x215e20e885691af 0x7ec46cc5e30c3d) (w 0x127c2e148db8c5a 0x186c0fd48dd893a 0xe6c18045e98bd2 0x1d9e3b380168c37)))) (q (q (q (w 0x237e16e82df087d 0x238624e849f0b81 0x238e29b85e70d31 0x239640285810f31) (w 0x1d1e3cb8747002d 0x7ec2f3c5e70c45 0x23a60e9820691cf 0x9e2475c2170595)) (q (w 0x116c18048ed835a 0x181e2f2860691df 0x4ba478c4290b3d 0x21c10348f380fa) (w 0x23de31a82ee91eb 0x23e60c281870569 0x16ac47c88dd115d 0x1c942c0873e915f))) (q (q (w 0x62c2f0861091f3 0x18460e882b88bc3 0x167a47dc07b025d 0x7b415a48fd8ada) (w 0x127c2b148ff858e 0x216433449018932 0x100a482c1fb1207 0x1f43a7490787a6)) (q (w 0x60c0c382789213 0x24360ef82029217 0x1f1a487c5110a85 0xb7c20449099212) (w 0x21c099491185b6 0x1f542bf87d29227 0x1e4c2c087d4922b 0x24662c0881e922f)))))) (q (q (q (q (q (w 0x15b42b1491b8f3a 0x247e24684f6923b 0x110a490c5a90b9d 0x1acc324492388a6) (w 0xdd4493c669124b 0x197e358865e9253 0x166a495c3110701 0xdd4397492d8ada)) (q (w 0x24c63268604925f 0x24ba499c22b0595 0x1794302864f024e 0x179630f86210bc6) (w 0xe041be80510111 0x6b429584b88c3f 0x24be0d6820a8c9f 0x24d616d82e10975))) (q (q (w 0x5a429c853024d 0x5a49bc7430efa 0x5a485c9111216 0x15823adc7d90eb6) (w 0x81a49cc499093e 0x49a49dc07f03ba 0x48249ec1fb1106 0xf34201493f88da)) (q (w 0x96c2a982549283 0x126c24f859c8aa7 0xcb419985489287 0xcb41b183c0928b) (w 0x1a4a4a3c3810706 0xbf41e049498bc6 0x1acc340494b85f2 0x1ace18a83808d03)))) (q (q (q (w 0x25360c98199054d 0xb0a4a7c20f0585 0x21ec299495191b6 0x3640a5812c90f7) (w 0x8de0de823692a7 0x255616e82df088d 0x255e07380e1002d 0x17424acc257056d)) (q (w 0x62c001860b0d5a 0x175c2ea800292b7 0x1a6a2ebc6430bab 0x1744001469b8d62) (w 0x53c09745d18ba6 0x257601c83808ba7 0x18724afc1ed03d1 0x2dc15b49618d62))) (q (q (w 0x9f413f86fc92c7 0x259611882c684ff 0x259e3e081cd0f1d 0xada4b4c3a30601) (w 0x20c098496b8176 0x25be1a5838292db 0x18b2324c8730c91 0xb0c2f1c6930bc6)) (q (w 0x141c2e046938a6a 0x25c606b812c90e7 0x10fc477c45711dd 0x21ee43d81f892e7) (w 0x110a4bac3eb0af9 0x734271497788be 0x25ee27f85c092f3 0xb1a358c6b10d05))))) (q (q (q (q (w 0x14fc28c497d8516 0x260627f85c692ff 0x1a0a4c1c4c50a85 0xfbc2e3468392c2) (w 0x18d4356865292c3 0x194e0ae812c8c6b 0x29a4c2c3a70901 0x15dc2e24987866a)) (q (w 0x1e2c10786d29313 0x26360fa82111317 0x166a4c5c8411315 0xa043ea498f897a) (w 0xc1c20c83008503 0x101a4c8c4090806 0x111a4c9c41f060e 0xae24cac5af07a2))) (q (q (w 0xc441c149978b6e 0x14a446649998a52 0x266e2288300919b 0x267601b803b0811) (w 0x100c4cfc3e90601 0xdf24d0c369113a 0x20c48449a3860e 0x114422249098f8e)) (q (w 0xfac19a8300934b 0x106420f8300866b 0x26a61898408934f 0xc024d5c1510909) (w 0x64c15449ad885e 0x26c60e687aa935f 0x266a4d9c3e30601 0x64c11d49b5889e)))) (q (q (q (w 0xf44221423b847a 0x82a4dbc5af047b 0x8e416549b983c2 0x186e1d0861a9377) (w 0x26f629680870705 0x26fe28f83a706f9 0x4b2311c8e30c45 0x1b7c00b48e381be)) (q (w 0x6644dd46df8dd6 0x1a409749bb832a 0x6360c680169383 0xb2c16481bd054d) (w 0x270e1d98300854f 0x120a4e2c0e70259 0xae24e3c48706d2 0xa3c16449c98b9a))) (q (q (w 0x121419684829397 0x273e1f585c0939b 0x1a44e8c15b025d 0x27561cc847a93a7) (w 0x1a5a4ebc07d0255 0x92c15b49d98ce2 0x27761e8840293b7 0x277e22d83450889)) (q (w 0x1582446c8571119 0x78c15c49e187de 0x14941a5837c93c7 0x134c212859a93cb) (w 0x166c0e2859e89a7 0x247e291891e93cf 0x27a622383650885 0x27ae2d8824b0acd))))))) (q (q (q (q (q (q (w 0x12124f6c24304e5 0x12e24f7c16f075e 0x100a4f8c32f064a 0x15642be49f38842) (w 0x59c1df49f584b6 0xbf417c84810906 0x27e6118854493ef 0xe341b9892708e9)) (q (w 0xbc195804c93f7 0x15224fec1c30657 0x58416449ff8986 0x10c421683009403) (w 0x26b621589ac9407 0xf624e1c3ad1385 0x173a502c5b30b5a 0xf241a94a078b62))) (q (q (w 0x1702504c2dd0602 0xac0264a0b8b4a 0x1022015c0a7014a 0xcc30f4a0d8622) (w 0x143427a4a0f8702 0x19be4ec866e9423 0xdc24ecc077025d 0x49a509c47b124e)) (q (w 0x14c250ac3731262 0x131c25a4a17871a 0xe343c54a198352 0x287609d86e09437) (w 0xb2250fc29104ed 0x5043708779051a 0x18fc1774a218276 0x288e29285ce8c7f)))) (q (q (q (w 0x1f40994a258b5a 0x14ee29d859a944f 0x15cc2b084e70b9d 0x234c2e244e78b5a) (w 0x28ae23587029453 0xe61ff80390805 0x28b6298866f08e9 0x28a63be87871451)) (q (w 0x210c517c6490a61 0xe3429a4a31871a 0x28d621084809467 0x139c51bc50d0601) (w 0x1202273c7870efa 0x171251cc36d06d6 0xc041f28a3b87c6 0x16b43be87870a1a))) (q (q (w 0x2e413944e789ce 0x12d40db85a2947b 0x6a425a4a3f8996 0xbba521c4cb1483) (w 0xc5425d46398c72 0x12cc43484ba948b 0x291e25e853090d3 0x170a524c4c30b35)) (q (w 0x15b45054a4b8ada 0x287650e8722949b 0x1d0c00b895701aa 0x11b438147438efa) (w 0x293e063811a92af 0xffc20480dd0869 0x18f631e82ee94a3 0x171a529c15d138d))))) (q (q (q (q (w 0xc042d6895792ae 0x295627387870efa 0x295e1b9892708f1 0x11ea31ac63505dd) (w 0x19c433149299252 0x19c627385c28cc7 0xfd252ac57314a9 0x295433843f5818a)) (q (w 0x115c50546718b5a 0x13d4029835294ab 0xc441ff435389ee 0x296e261854294b3) (w 0xdd252ec1690e05 0x9f41614a5f8606 0x298e10682ca94c3 0x167a4d2c3451349))) (q (q (w 0x6e40164a65851e 0x6e60c38254805b 0x15f20d9c1830365 0x6242474255893e) (w 0x94e0c38252891f 0x7921ecc2df07b1 0x6140f441e5830a 0x79e0c281e683d3)) (q (w 0x7aa128c18704a1 0xb741ab41eb830a 0x146624e851886af 0x21ba1aac2dd06a9) (w 0x126c26a457d85ba 0x21be0c388a289ab 0x262a2a9c1870aa5 0x127c19a48a38582)))) (q (q (q (w 0x25d624f8974866b 0x27d24afc18512bd 0x16b448f498b893e 0x27d616f8a04923f) (w 0x1302182c2d30609 0x125c2b544c18926 0x141624a8504892f 0x73a1e3c2d7078d)) (q (w 0x5f40d141cf82fe 0x6060c0848a8347 0x25fa245c52d1275 0x169c4ef456b893a) (w 0x25fe03d89b89277 0x27da4d0c9111341 0x24444c849b988c6 0x277e2d285c49323))) (q (q (w 0xa2eec5dd0005 0x176c00145df8bbe 0x176e305818a8007 0xbba0c5c60d0315) (w 0x18ec177460b8c6e 0x1836351858485df 0x161231bc6a50b09 0x1a7c2c2463b8d4e)) (q (w 0x17ee35585fa8b0b 0x17d22f8c6950be1 0x18cc2fe45f58c66 0x18ce35686408bfb) (w 0x184a2fcc6ad0bf1 0x1ab42c246138d5a 0x190635786748b0b 0x1a72305c6af0c15)))))) (q (q (q (q (q (w 0x1a840c546758d42 0x18e635086388317 0xbba001c68f0005 0x199c2f542ef8d1e) (w 0x191633386448bd7 0x18f22eec6670bb9 0x189c2f6463d8cce 0x17de31385f68bdb)) (q (w 0x177a30bc6270c2d 0x60c00b45df8c4e 0x6460c880168307 0x5a0c4c189002d) (w 0x61400b417b82f6 0x61e0c38016830b 0x5a0c7c18f002d 0x1d9400b46278eaa))) (q (q (w 0x1a3e39080168ccf 0x5a34ac771002d 0x1c0400b469d8eda 0x1a863ba80168d3f) (w 0x5a351c769002d 0x240cf40178d76 0x3e007819e8013 0x67a009c013033d)) (q (w 0xb640c0419f8eae 0x1f943b341818922 0x123e24c848e8923 0x622352c3e51315) (w 0x1d4c0bd418985c2 0x189e168862682f7 0x67a333c7e30ccd 0xdac2b5419f8fca)))) (q (q (q (w 0x1a9e293897e8ad7 0x1a52347c72d0d1d 0x1fb434e46958fe2 0x1a7e386869e8d3b) (w 0x1a8a350c7f50d41 0x1b1c00b46a38fd2 0x1aae1b28480802f 0x21ba356c1b104a1)) (q (w 0x240c346af84d6 0x14442e346bb801e 0x1c861a384448e03 0x23423aac3d113d1) (w 0x17123abc77d0f0e 0xf8c4f047658ae6 0x1da602c812e8ecf 0xd5a3b6c51d0b9d))) (q (q (w 0x1dc61c0837d00a2 0x1e1c18085731451 0x26e438147758efa 0x39406f81888fcb) (w 0x1dd62d2877491a3 0x25fe340848909bd 0x210414183910d25 0x58c0b386e10d7a)) (q (w 0x1212349c1350ef2 0x262e23383af02ce 0x24da4f0c04f03cd 0x27de00780130012) (w 0x281625e81a10971 0x1712514c36b0b8d 0x11945144a678ada 0x29742424a298eea))))) (q (q (q (q (w 0x11942e34a6988ca 0x1a4c3814a6b8eea 0x13fc1b388cd0efe 0x1e3c534848514d6) (w 0x1e2c3ba84651452 0x1a4e3ba84650e02 0x2934514c36b1469 0x16943ba84650d26)) (q (w 0x1dd635884de8d27 0x24da534c3670b8d 0x10fa535c0e301d6 0x16bc51a83d106c6) (w 0xc5c2044a6d88a2 0x29c6181837094df 0x1c8a3bac7750c95 0x19241b84a7381d2))) (q (q (w 0xfcc08e4a758a62 0x101a53bc5c50e06 0x15fc3c74a798196 0x1a4c53ec78d14f7) (w 0x170427f853094ff 0x2a0e31e867c9503 0x1e32542ca770601 0x14449b4a878afe)) (q (w 0x2a2e1a584449513 0x1112546c06f0261 0xf242214a8f8672 0x2a4e29485ce9523) (w 0x1f9254ac339087d 0x1df43c383010856 0x14ec2e547e594fe 0x10ac24085770fca)))) (q (q (q (w 0x1d5c3be87870602 0x160c3bb453b94fe 0x178c29b47e5851e 0x1de44208a978586) (w 0x166c13d84bd0fca 0xea43c585770b3e 0x1a4c3c6853b130a 0x12041c28483026a)) (q (w 0x1e1c180842b0eae 0x280229dca7f0efa 0x3f408d4757851a 0x1f9601a840881fb) (w 0x15cc54cc4490b89 0x2a6e3be87870602 0x2a76224811f0e05 0x195c18282eb078d))) (q (q (w 0x8c05785df0c8e 0x197432bc8430876 0x11d44fd8669124a 0x1d043bd833d153a) (w 0x2a7e3c0878b071a 0x2a7c550c6710f11 0x171a54fc77f0f1a 0x2a962888aa38892)) (q (w 0x27da553c50509bd 0x1d9418049f78f0e 0x1e1c3be8449154a 0x2aae28889569553) (w 0xe241c38635078d 0x22f421d8475015e 0x13fc26f86850cc6 0xf2c2b084890b86)))))))) (q (q (q (q (q (q (q (w 0x2aac18083db0ae6 0x1e1c3be833d1552 0x2a843c6877b0f0a 0xcf421d46358f1a) (w 0x1dfc31a8a9e8cc7 0x8c18246358f02 0xe341b98843153f 0x1e1c2888a849543)) (q (w 0x15fc31a4a858efa 0x175a31ac78f0f06 0x2a841e285d78046 0xe3421d884306e6) (w 0x2aae06c84029553 0x2ab6235846d0601 0x1df43818aaf8b8e 0x28ac53b4ab18f0e))) (q (q (w 0x1e1c3be85110602 0x10ea515c78b1562 0xc0c32e84050786 0x14c453a80dd0d22) (w 0xcf42c085890eee 0x1b8427f84e70f12 0x2ac453ac38d082a 0x1e3c3bf8a2b0f02)) (q (w 0x2a82515ca7b0f1a 0x1e2419e8589145e 0x29de20884ff09ce 0x171a559c6310ca1) (w 0x11243c6878b14ee 0x1134305864308e6 0x1044206877b0f0a 0x15cc1e583f494ef)))) (q (q (q (w 0x2ad60e3810c87eb 0x29dc1fa8aa50601 0x1e3451584490e06 0x18d420a86e114f6) (w 0x1e3c3c187870efa 0x177a1fac7810efe 0x18d60118647015e 0x27ec55088430876)) (q (w 0x28b43c484bf067a 0x1d043bd84ff09ce 0x24945588a2b871a 0x15fc3c686690cba) (w 0x1e0c205838d08ea 0x1dd253bc78f0f16 0x190c33b8aa10302 0x1c8a3bac60b0c7a))) (q (q (w 0x11ec02c8a210262 0x1a5c49288bd06e6 0x1dd425f85310d22 0xcf42c0877701ba) (w 0x1e1427f84e70f12 0x1e2c1c6878f0ef6 0xbf421a85c70f1a 0x112c53d878d1536)) (q (w 0x1e0c53b8449089a 0x2a12510c40b0efe 0x1df4288830107d2 0xfa44e74a778f0e) (w 0x273c4ab8300939f 0x28843c3877d14ee 0x2a7a1fac78107ea 0x182c1b983710c86))))) (q (q (q (q (w 0x2a1a4abc41108e6 0xfd63c783f50b4a 0x57c3bc88410b1d 0x105438186e102c2) (w 0xffa2c7c13508f6 0x210c21d83030786 0xffc05c83d89443 0x13142594a77880e)) (q (w 0x12ca542c30b0a3a 0x3742034a878616 0x16043bb830b1537 0x1054370840b14ea) (w 0x2a862aa85c294eb 0x29ec3c685a51561 0x2ade1858406954b 0x16043bb80dd154a))) (q (q (w 0x29ec3c6840b14ea 0x1e2c3c784150dc2 0x2ae617b835294eb 0x150a55dc48d1509) (w 0x151255ec329064a 0x101a55fc547065e 0x287c4fb4ac181b2 0x15942028245095e)) (q (w 0xc042b983cb0ac2 0x1df42d285110a26 0x9ca257c0dd0f0e 0x6a42af89f7050e) (w 0x2a1418584b9080a 0x1e3428984af098a 0x19c2257c0dd0a3a 0x12bc5524a1f9576)))) (q (q (q (w 0x1b8453a85810eee 0x29ec205878f082a 0xdcc54f8370954b 0x2a145508404953f) (w 0x12bc55285a5157a 0x16043bb851d01ba 0x1b8453d878d0816 0x12be53a878f082a)) (q (w 0x2a7a42ac52310a9 0x27ec21d88430c6a 0x12f442a8789067a 0x28ac51683190616) (w 0xe343a0877b09fe 0x123455c86708c6b 0x10dc3be85ad0a46 0xcf432b89fa9457))) (q (q (w 0x197431a8a2b0f12 0xe3423a8669124a 0x1e3c1b787410ef6 0x12be2578a7b0f1a) (w 0xfd231ac2350a91 0x16942e743f5826a 0x1e2c515c51d0caf 0x12be53d878d095e)) (q (w 0x190c1e382eb153d 0x2bc00185d50caa 0xdc41b9843b0046 0x11d433489250cba) (w 0x2be24684f48007 0xcf43c482eb8a46 0x1dec3c289570672 0xf1e2d2844b089a)))))) (q (q (q (q (q (w 0x1a44492843912ad 0x1e1423984ff0a62 0x10e6225844d0ef6 0x2a7232ac449023d) (w 0x1934492866d0b1e 0x11cc3c58439078e 0x1ac455343c78f1a 0x1e2419e89570c96)) (q (w 0x6041e3852f143e 0x18f434486770b12 0x1dec3c284110c72 0x113453d878d0f1e) (w 0x15821e3c4af0896 0x10e62d285730796 0x11ce53d8a2b0f19 0x249442a8691148d))) (q (q (w 0x1e343ba8a9f0f12 0x1e143058643071a 0x15d42b1458f8ef6 0x27dc33bc2450c73) (w 0x123442a850f099a 0xc2c2c7833d0f12 0x13fc3c685a50632 0x22f41fa847a899b)) (q (w 0x1dd425f85310d2e 0x13342738789067a 0xdbc3bd878509fe 0x29ec3c6843708e2) (w 0xf1c257844b089a 0xe343c785810eee 0x171a1e3c4730f16 0xf1c55143f58b4a)))) (q (q (q (w 0x29ec3c684af0b4a 0x11ce2d485c6878f 0x14403780b9126d 0x4bc2218445025a) (w 0x12fe28d88a6895f 0x1d0c07380db1439 0x163e0758a6e899b 0x140a3a1c6450c1d)) (q (w 0xd7426f450386c2 0x117c381477586c2 0x255e2f0867e914f 0x171250ec5a90885) (w 0xc2c1ff4a1f8b52 0x29d64778442948f 0x16bc1e888a70885 0x1e043c7857f0f1a))) (q (q (w 0x117c08f43c7878e 0x11602281c8953b 0x173a0e4c241056d 0xca425a4aa18a46) (w 0xd941a94aa58976 0x101a057c48d015e 0xccc25f4353862e 0x270c2424aa7865a)) (q (w 0x2aee0ec82b89573 0x2af655c84190905 0x12041d983ad0a75 0xbe41928a769587) (w 0xbe41858a76958b 0x2b261b58472958f 0x1c0a53fc9cd14fd 0x1e0c53f8acb88d2))))) (q (q (q (q (w 0xd9c2224a7f878e 0x9c2566c5a90b8e 0x2c40644acf8496 0x29f2058c10d021e) (w 0xcf450a410f936e 0x1af4391878900be 0xed406580e910aa 0x12042038385065e)) (q (w 0x1e3c2c087770616 0xf1c3c18a7d0d26 0x43c3c08a7f026a 0xf1c3c18693083e) (w 0xf1c3c18acb14fa 0x117422c8300821f 0x11660738352878f 0x1b8403481450d79))) (q (q (w 0x4b445b812f099a 0x101a266c1350e46 0xa8416448b7861a 0x285654184c0936f) (w 0x12ba53ec28f058d 0xec0d944af829a 0x1af425787028077 0x12ca257c5a9071e)) (q (w 0x6e201dc4b50076 0x29fe13c827704ae 0x11ea541c0e50362 0x19341a9866d0816) (w 0x1640288373126e 0x111409983d30672 0x160c3bb80e90886 0x12bc3c085a90f1a)))) (q (q (q (w 0x3a409644af8f02 0x1e342c1877715a3 0x1e0c25781350e46 0x109420344af8e46) (w 0x9ec1614ad38616 0x1e0445384ae95ab 0x101c02c8a5e895f 0xf842be4a5f8266)) (q (w 0x109420d830095af 0x2b6e26484b295b3 0xd4a543c4c9150d 0xf4c1ff4add81d6) (w 0xd4418089370616 0x2b7e3c3877d068a 0x173a56ac63115a9 0xda44224ae18a36))) (q (q (w 0x16cc550484587d2 0x132401b84b895c7 0x2b7c1808353062e 0x148c3c3877d068a) (w 0x2b9628785c695bf 0x16cc4c48adf0889 0x28dc2e34adf821e 0x2b7c49d8ad895cf)) (q (w 0x2b7e08787870efa 0x1e02574c2a10b45 0x2b7e3c088a715be 0x168c20384a904ed) (w 0x2bb614a8aeb81ba 0x110a577c13b0dc2 0x11141a3893707a6 0xfdc54a8a1295e3))))))) (q (q (q (q (q (q (w 0x1b8254ac40b0606 0x2bce087813b0852 0x260257ac5170b8d 0x9b40d94af78b52) (w 0x101c25b8037036e 0x1324578830095f3 0x16a454887870efa 0xc0257dc10f15ba)) (q (w 0xa4c4fb830b15ea 0x168c2cd825f15f2 0x160c3bb8a9115f6 0x2b7c247878d0f0e) (w 0x1e042d4810f0efa 0x14442be85429523 0xfdc56c841b087e 0x16a428e84c30966))) (q (q (w 0x102c579847a95f7 0x164c5404af3871a 0xa242ce4a81897a 0x6c45784afd8af2) (w 0x4ec54a8a81096e 0x1ddc56c84290dc2 0x2bcc33689490b06 0x1df457d878b071a)) (q (w 0x2a442d4810f0f0e 0x12bc3c187810f1a 0x12be56f877d091e 0xc2c540caf90b45) (w 0x1e0445384ae9523 0x28461a28a10895f 0x269254ac5790b89 0x12bc3c089a58b52)))) (q (q (q (w 0x148c13689f095bf 0x22742d185830eee 0x1e3456f853b065e 0x1e04229810f0902) (w 0x2b242404adf895e 0x2b26257878108a6 0x14ec19783251501 0x120456f848f1592)) (q (w 0x12bc087877d08a6 0x11445664a818f02 0x1e042578a81135a 0x12be08787870efa) (w 0x2b92540c24904f1 0x14342e34ac98b4e 0x2b7e2bb859a959b 0x132c578c2930b45))) (q (q (w 0x2bee2d38aa095e7 0x13442a281bd0b45 0x14ea57fc5070a36 0x2a8a580c2f905fa) (w 0x15dc53b4aa38b56 0x1c8c08a81ce9607 0x29dc1f38120839f 0x13fc518830307fe)) (q (w 0x1e2c3c4833d086e 0x9c40718552960b 0x165453b84a904ee 0x2a8c2e385cb0aee) (w 0x10dc2248703160a 0x130c2c18777097a 0x19745544aa38f1a 0x28b4348831b124a))))) (q (q (q (q (w 0xe3419e8a310a62 0x2bbc5398402945b 0x19b421d84790786 0x29ce325864d0cbe) (w 0x190c30583db14ed 0x19ac23a831b153e 0x210c1818a210cbe 0x2a8c516850114e6)) (q (w 0x1ddc261878b071a 0x1dec3c284bd0b06 0xcf43c684370e82 0x1e0c2578afb0f12) (w 0xe14538466b821e 0x1e1628e85430966 0x100c1ec80b5127d 0x171c2e684b504da))) (q (q (w 0x27dc56383010a2e 0x1ddc2bb857915e6 0x1c0c2c1859b0b46 0x10dc3c687870892) (w 0x1df457d848f095e 0x29ca516c66b021e 0x14742a18785070a 0x15e457989f70a2e)) (q (w 0x1e1c2cd85770602 0x19745104a718efa 0x11e453986691443 0x51c538878b071a) (w 0xa5414786e10ef2 0x168c2c18777158e 0x1df4247878d086e 0x12bc57d8789067a)))) (q (q (q (w 0x28b4335810f0f06 0xaee2d582ba8cd7 0x1a4429b8a5d1081 0xebc1818371124a) (w 0x28d42418a77070a 0x13243c5853b11a6 0x1e1c3be84bd0986 0x2bec3c4833d086e)) (q (w 0x43c3358b01095e 0x21044288650945b 0xe141d7878b06e2 0x271c51a8ac3026a) (w 0x14ec46987790606 0x1ddc563828f15f2 0x28b42d1827b0b06 0x123c21b878d0f0e))) (q (q (w 0x2bec3c4833d0efa 0x14ee087866b095e 0x9da335c5b50b9d 0x169c2e14851894a) (w 0x73a52ec50d145b 0x1024272861901d2 0xf0c1e2854f0bba 0xdc421d83030046)) (q (w 0x19a4492865d0d02 0x1d043bd89fb08ea 0x73e1c685830eee 0x16435e81350141) (w 0xb41b9888b08f6 0x1a5c25d8925117a 0x28c429883030d22 0x171427f836b0b9a)))))) (q (q (q (q (q (w 0x123c0e784490b96 0x1e2c1c68a5d0f12 0x12bc25e85930986 0x1e1c56c87830816) (w 0x10a437084250efa 0xf1629d810f0f1a 0x2b6428685a71561 0x43c212877d0f0e)) (q (w 0x4d408f454f8a76 0x12cc1818a130c33 0x12dc1fd827694e3 0x145c2cb89f70352) (w 0x29c42e685c70b8a 0x2b6420584490e06 0x1c0e57e877d0f0e 0x1e2c49285110f09))) (q (q (w 0x1c0c23a81cf0cd2 0x2b642c187770816 0x243a0e7c77d0f0e 0xe141c6878b0a3a) (w 0x153c3c4848f039e 0x2b643c184af078a 0x1e1c087853b0f1a 0x164c52e41cf8efa)) (q (w 0xcf42a78788878b 0x21420e7c4af039e 0x10840e744af8b32 0xffa0e7c10f0a76) (w 0xea29dc6710652 0xf4429d454f947e 0x19c628685c28a77 0x16b43c3877d15b2)))) (q (q (q (w 0x143c2e147038ada 0x139c0578a4c8f0b 0x16b43be85230992 0xdbc21b87030b36) (w 0x23bc52647038ada 0x139e3c3877d09ce 0x139c212853b0b35 0x73c2b687030f02)) (q (w 0x130c50d44e7821e 0x14ee3a0877b0006 0x15c43398ad50b39 0x8cc0a389f708ee) (w 0x15243bc820d045a 0x1e2c35e851d0c6a 0xc1c2838d071e 0x73c2a687410ef6))) (q (q (w 0x2a6429d4003821e 0x14ec54c80028a77 0xcf42a684290dc2 0x43c2b6840b0f12) (w 0x1e0c27381cf0b4a 0x14ee4928a208007 0xc04348897f0ecd 0x170c27f836d0a62)) (q (w 0x1df41c684c90b8a 0x12f42d2833d0f0e 0x43c0e7856d0b36 0x1af4261878a8d7b) (w 0x73c2b6859b0f12 0x139c3c18003021e 0xdb41b3843e8007 0x1af622d8a4c89cf))))) (q (q (q (q (w 0x43c2b688a70b89 0x73c00187810b5e 0xf442738ad88007 0xda418044e78b5e) (w 0x15c412385648e07 0x2b6427386bc8e83 0x1af62d28a4a89cf 0x12023c4c5130b85)) (q (w 0x166c197878b9596 0x73c349842f0ada 0x3b2001c003021e 0x2ec49b410f800a) (w 0x29ac0d88a0d04e6 0x1ddc18888990976 0x13320e7c5cd0b06 0xc4425944cd8276))) (q (q (w 0xd9c2e048518a52 0x73e46681cf06ca 0x73c422836b0b95 0xc3bf83c5091e) (w 0x1df43c38ad90f1a 0x2b9244cc5930b32 0x6a446689f7108a 0x123c25c85a70682)) (q (w 0x14a4428831115fa 0x2b643c685830eee 0x173a453c77d0f0e 0x25fe292890f8b4e) (w 0xc3bf8899114d 0xe0c036894a9133 0x12ec247834f06fa 0x29ac2cf8a4904da)))) (q (q (q (w 0xc4453b840707ca 0x160c3bb852914b2 0x79250dc78d0efa 0x15ec2cf4a2183de) (w 0xc4c43684069497 0x2976036838290db 0xc02535c3e50601 0x10dc50d4a718aee)) (q (w 0x29ce44c80030efe 0xe1402c885d08f1 0x1c8c1be8383099a 0x374074834d0dc2) (w 0xf4c20389370196 0x14a452c831115ba 0xc3bf85830eee 0x168c14a854e899b))) (q (q (w 0x26264c483008a9f 0x29cc3c684cd0f01 0xe02266c8990f06 0xc44466886d1512) (w 0x1e0e33785348f03 0x101a44cc3c70889 0x296418887810172 0x29ce2d38ae68f03)) (q (w 0x29da439c5a710e5 0x29ea544c2f9060e 0x2832266c78d099a 0x6cc1e48aa381c6) (w 0xd340198301126e 0x23341c08333067e 0x14a43c3877d0f02 0x11ba3c0c1bb0622))))))))) (q (q (q (q (q (q (q (q (w 0x5ac1644aa985f2 0x2b0e09a82c89563 0xb22565c0330365 0xa845004ad582ca) (w 0x1dfc2d28a9295cf 0xc02266c4cd0006 0xd944cf4aef91ae 0xb2c11488ae960b)) (q (w 0x38c2014b078592 0xd9c2a14b0987aa 0xe7428f84c3119a 0x2c361a0837c9617) (w 0x268a1cec39d12d1 0xf5420143a38746 0x268e2d68aa092d3 0x141c55389cf0601))) (q (q (w 0x2c3e1888770939f 0x26ca588c14f0595 0x19bc23d49b386ca 0x2142298c5311627) (w 0xdec2204b158986 0x1124545437b8812 0x6c45224b17899a 0x6c418a84b8948b)) (q (w 0x172c1b581ce9633 0x16642c983c5091e 0x1e3c50d88a715b2 0x1e343c3877d0afe) (w 0xf161f083d8839f 0x2962275c4eb0b91 0x172618884070172 0x167a3c7c15f0239)))) (q (q (q (w 0x73c3bf48a784da 0x73e26684490006 0x286e259833310d1 0x2c6e26582a30b45) (w 0xc3bf85a9162d 0x110c1e48aee962f 0xcbc2d487870efa 0x123c42884bb0f02)) (q (w 0x11243be8311162e 0x1dfc29481cf099a 0xc2456d41cf8006 0x6d40d944cd8a52) (w 0x73e32b81ce8f03 0x146256dc57313bd 0x14a40e74b1785fa 0x299a0e7c0030efe))) (q (q (w 0x7bc15c4a678b4a 0x19bc29b4b1d8a32 0x2c861cc89d5163f 0x2b0208ec0c50239) (w 0x93c15b4ac190ae 0x2c962d585ce9647 0x29ca593c421039d 0x2c9c53d4a7391a6)) (q (w 0x2a9c3b84a7b8f1a 0x1e2a553c2f7064e 0x1dfc580861b14f6 0x73c3be87870006) (w 0x29ec20f869294f7 0x2c0430d878b039e 0x1df43c380030efe 0x15e42cf4003839e))))) (q (q (q (q (w 0x1a4e2bc85ca839f 0x1df62e088450b35 0x121c242842f11a5 0x1a1646286848eff) (w 0x12ca3c3c51f154d 0xa7c2d1478b8986 0x17042c9854294f7 0x7c42e145c18a22)) (q (w 0xe643c189d4954f 0xccc0e084d48f07 0x2c9e25e85369603 0x60a594c48d10d1) (w 0x4ca595c0370172 0xc4c2034b2d81ce 0x2cc614187a8965f 0x1ea420a80d90dc5))) (q (q (w 0x2cd624684fc9667 0xc4c20383e110e1 0xcf43cd4b379352 0x212642481f89673) (w 0x177259dc1110bbd 0x118c1804b3d8226 0x16c43b64b3f88ce 0x2d0e12382bc9683)) (q (w 0x1e84009800f0e8d 0xcc1008780968b 0x2d1e08a87908f03 0x2d125a4c3d51419) (w 0xf842b04b458012 0x1c41044b4b87d6 0x2d360ef82b880e3 0xe0a545c5b31515)))) (q (q (q (w 0x2d1c3924b4f80fe 0x2d4608a879a968f 0xfa44cd4b538f22 0x8244af820a9337) (w 0x2d562d4844492bf 0x12d25abc2270411 0x5440974b59834e 0x2d76043838096b7)) (q (w 0x10ea5afc36306ad 0xdca464c4771192 0x1e845a24b61924e 0x8bc14e82cc968b) (w 0x2d9614b82c896c7 0xaa5b3c2290595 0x29e05381c7066e 0x2da6039806d0e8d))) (q (q (w 0x2d125b5c1a70405 0x95214bc297053a 0x16a44b9429d87ca 0x29d62d48a7492e7) (w 0xd341be88450881 0x2db628f85ce8883 0x2dbe1ff8b2b080d 0x2dc605b8031030d)) (q (w 0x7ea5b9c5b7088d 0x16cc2214b758c46 0x2dde180835507d2 0x101a5bcc0e10265) (w 0x39c3b14b7b878a 0x2dfe05b818696fb 0x1c0a5c0c5b70b9d 0x2e0e223844507c6)))))) (q (q (q (q (q (w 0x159c2b0825b04a1 0x2d7e5af8380970b 0x2b5e1c08ad7080d 0x159a5c3c0e10259) (w 0x96c2b34b8987a2 0x159a5c5c3d10ac2 0x2e2e1e88b8b04a2 0x2cb25c6c1070869)) (q (w 0x27a45bb4b8f8102 0x6b413b4b77888e 0x2e4e2d785ce9723 0x2e560c281830415) (w 0x2e5e16d82dd1379 0x6ca5ccc52d1255 0x2e6e25984bb0376 0x101a5cec1470ddd))) (q (q (w 0x2e7e18989a907c2 0x13d2359c5290d65 0x138a27ac4fd1442 0xccc25c44e38d06) (w 0x288607086de8d07 0xc025d0c3110975 0xc445cd4ba38616 0x2e2e2d78b8a974b)) (q (w 0x17142e1836d08dd 0x2ea610986c0974f 0x7da5d5c9431059 0x12742e14bad8bce) (w 0x126424d8850975f 0x2ece1088a609763 0xc444cc8ad71419 0x2ed611582c695af)))) (q (q (q (w 0x12e25dbc33909c9 0xca42034bb98622 0x9ec2cf43298666 0x2ef60f780549777) (w 0x2efe2d4845b0e01 0x12ea5e0c04f0571 0x2dda5e1c033006a 0x244420484030616)) (q (w 0x2f1605d840296ef 0x11125e3c4350805 0x1c4a5e4c5a908be 0x7c428c4bcb829e) (w 0x2f3e16385c3179b 0x9dc13880e516fd 0x2f4e063812097a3 0x2f5618083cf14e9))) (q (q (w 0x186a5ebc4c30969 0x2f66241848708c6 0xd5a5edc61b090d 0xc243414bdd89e2) (w 0xc2446946838a52 0x175430a81a297bf 0x19c416f8ad88c2b 0x15b45d7856d0ac2)) (q (w 0x126c3c286ba8ce3 0x167c4f3859b04ae 0x158416f80bb0ce2 0x13f2338c56d0ac6) (w 0x21ea5d7c4f706ce 0x19c35c487b8422 0x1743644be180c2 0x14da5f1cbe10e5e))))) (q (q (q (q (w 0xe342984be58722 0xe345b0847a8a63 0x1ca409f86c296c3 0x3444294be78f96) (w 0x2fae0de859c97d3 0x1ca25f6c38d06e5 0x1f4a5f7c7c700ce 0x171a5f8c6d50446)) (q (w 0x2434a4bf38b56 0x225fac829001e 0x2fd25fbc21d042e 0x1aea5fcc21d042e) (w 0x1d2a5fdc21d042e 0x2ff63dc800f0012 0x80a5ffc52b040d 0x3c00481850306))) (q (q (w 0x4c5fe4c01833e 0xacc2d8825297fb 0x4c6004c038572 0x24007868e9803) (w 0x7b415c4c058e6e 0x1cdc0098c04980f 0x18462d58610980b 0x2400780130e9d)) (q (w 0x16ac15c4c098f9a 0x3036040874e9817 0x3032607c5210405 0x52c3844c0d80f6) (w 0x304e24684ba9823 0x80a60ac48d0969 0xd5260bc1bd036e 0x306622389e9010e)))) (q (q (q (w 0x20024b0c96104a9 0xaa260dc38f0732 0x10d260ec1790842 0x105436c4c1f87c2) (w 0x10543774c218e3a 0x270c2a44c239026 0x309e0a78704984b 0xdc2614c92506e5)) (q (w 0xcf41b94c2b867a 0x30be12e8118985b 0xd52618c075025d 0x2de21aac44713d2) (w 0x2e3c0c283d31832 0x77c0ee85b712aa 0x2de6074890a83bf 0x214260cc1ab04f1))) (q (q (w 0xc02619c5c90b32 0xd9c4d34c35879a 0x1a4037890a986f 0x148c25c4c3981d2) (w 0x30f604681329877 0xf645e34c3f96fe 0x22025e3c2f705fa 0xfa423748818b62)) (q (w 0x2f065e0812e9883 0x2dc60978b71056d 0x310e15980b71805 0x26525b8cbc116e1) (w 0x18435f4bc180a2 0x311e1b68518988b 0x1762061c0c30231 0xa7c16645d98a4e))))))) (q (q (q (q (q (q (w 0x311e62385c49893 0x5143c14c4b8b86 0xe40764c4d882a 0x6bc1044c4f8806) (w 0x123c25a4c519786 0xebc1da830098a7 0xc401b820898ab 0x1c0e1f7870298af)) (q (w 0x76191801d0081 0x25400e85eb0c1d 0x10617e83bc803b 0xc8e03680730d1d) (w 0x7a22f5c38d08f1 0x301262cc209009e 0x150c2a48513036a 0x6dc0da82ce98b7))) (q (q (w 0x144c1158abe98bb 0x5243948c5d180a 0x1d0c1824c5d826a 0x231404a8375003e) (w 0x2f8c0fd86210be6 0x316c1c2839d0e5e 0x1cb417c8319098a 0x68439a871f0e6e)) (q (w 0x260a2f9c51d0d72 0x1c8a3a1c5130a3a 0x3174106821b0be6 0x1ae428e84b9157e) (w 0x1d0c1978325076e 0x171a2f9c5130332 0x1512381c5c30e06 0x231626187238a3a)))) (q (q (q (w 0x260e39b872d0e05 0x171c55fcaad0dfd 0x316e28987370e5a 0x1d0c2f989c30e65) (w 0x1cdc3968c5b05f2 0x1d0e28e85468be7 0x1cf462dc5830e49 0x168c2b6829318bb)) (q (w 0x152262fc4d113ce 0x13440de8c618a3a 0x318e3968737108a 0x16742df851d0a85) (w 0x1cb462f884518c6 0x12022dfc4d10e6e 0x15e45244c639386 0x2b6262fcc5f180a))) (q (q (w 0x1cdc2e58c658a22 0x133c55f85930e5a 0x2afe62f87370e5a 0x319e396873718c9) (w 0x319c2a185cd0b85 0x1cb439b88450af2 0x319c2df8c0498cf 0x2faa2dfcabf18be)) (q (w 0x17342a185490b72 0x14742e08ad88b73 0x16e639b872d0b72 0x314a2e0c32d1305) (w 0x14fc52685c10b4e 0x14fe2dc872d036a 0x1cb429f8c650a89 0x14e4381453f8e6e))))) (q (q (q (q (w 0x16e4196853f0b9a 0x317c39b872d180a 0x1a4a29cc5bf157e 0x317c2df853918ca) (w 0xc0229cc7370e5a 0xf9430d453f876e 0x71419984d48b73 0x73427045bf8b32)) (q (w 0xccc193885489c3 0xd0428682ea8b83 0x2afe26584b49307 0x1bfa4c1c5ad1305) (w 0x16b43b383e70242 0x15cc2b04767891a 0x260c180876717d7 0x16b439b872d0612))) (q (q (w 0x93447c4309891a 0x16b405785c68ecf 0x148c396830909de 0xc041e78bea8613) (w 0x1a3c1878309068a 0x16b439b872d0ece 0x1a3a184c053091a 0xc242b3831707aa)) (q (w 0xc2624685ad00a6 0x2ebc18584390601 0x16b439b872d0612 0x10e2184c48d0a46) (w 0x1cdc3968a37091a 0xc2c2d6830905d6 0xc3e2d686708613 0xc2618483cf891a)))) (q (q (q (w 0x76c5cd86771809 0x6ec2d6800503c2 0x215424685230976 0x6bc0f241db8612) (w 0x158c05d82470d1e 0x12ec0cc85750ac2 0x16b40ed8309091a 0x1ab434744ef8a46)) (q (w 0x1c1268b9a8ce3 0x159a338c4bb0ce2 0x754338867787aa 0x30140ec85ad03b6) (w 0x148c25d81bb09de 0x1ab61848855091a 0x1ab434781b111f1 0x76433885630ada))) (q (q (w 0x76c2778c0503aa 0x148c25d81bb0b5a 0x76e1848855091a 0x15d42b1824511f1) (w 0x6ec1e7850f180a 0x13dc18488550976 0x148c2d6848d03b6 0xc2655685ca83b7)) (q (w 0x9c2277c5a51239 0xcbc26a4671851e 0x1d9e14282c88d5b 0xb3242ac28f0b45) (w 0x2ec0dc491d8516 0xefa4c1c25b0ab2 0x9c251bc2f905fa 0x260c1394baf84b6)))))) (q (q (q (q (q (w 0x24be295892e97d7 0xb1a629c0e30d1d 0x85c1634c5f8402 0x319e027820298cb) (w 0x9dc13880b70371 0x31ae28c85ca98d3 0x12a636c527121d 0x1fc5cc4c6f8662)) (q (w 0x319e63382089733 0x31c617b8a031185 0x31ce118822b1809 0x31d614f82991809) (w 0x82263bc1db0e79 0x2dfa63cc1c10376 0x31ee15b82b903ba 0x1cca63ec52b0b9d))) (q (q (w 0x224e44986b90292 0x31fe118822b1689 0x32063d2838d0f31 0x320e114822f1689) (w 0x186a642c36b09f5 0x121a643c4850832 0x315411c4c89934e 0x19c3cc4c8b9386)) (q (w 0x323e22f8704991b 0x123a4cdc41f1335 0x7c42b5448f85c2 0x2cae16f8b2a8ad7) (w 0x296a175c5ad05d5 0xa3414b4a5b8a3a 0x224e4498be6852f 0x2d8a5f3c16116c9)))) (q (q (q (w 0xb745824b6382d6 0x26ce16f89b2960b 0x2e22191c0770645 0x15cc52a4b898b5e) (w 0x278e2da89e294ab 0x2c32508c5b31421 0x146c4874b0d8a4a 0x1aee00986ba921f)) (q (w 0x2e825b5c52b16d5 0x3ac60c4ba18a52 0x2b161968ac49833 0x1e1a648c425158d) (w 0x2c4464787865a 0x324e2d889da911b 0x2a0a4e7c5a7139d 0x25545c14a83800e))) (q (q (w 0x2e962948ba49707 0x2ba184c19b0611 0x4422040af8b5a 0x2cde0058b368883) (w 0x2dda60ec1071839 0x147c1d14b77941a 0x1aee0cf86ba8747 0x2c3a64ac4251511)) (q (w 0x14a456b4b0f8a52 0x2be29180ae95af 0x1462594c5231651 0x25341634c9783de) (w 0x2ff63dc8bfc9933 0x29fa3f2c0310fc9 0xa141634c9b8356 0xa2c1428c00993b))))) (q (q (q (q (w 0x4400a874e993f 0x27b606f89ec9943 0x328e145828513ed 0x329624d849d0a89) (w 0x329e06f824d04f1 0x63a654c0df0265 0x9141268c0903a6 0x67c0c14ca19942)) (q (w 0x13cc2474cab801e 0x12d455284d489e7 0x1ccc0b786b8995b 0x4a657c38d0722) (w 0x37c48949ed93da 0xf8c1df84809963 0x4ba659c2f905fa 0x16c04a4cb582b2))) (q (q (w 0x32de0a782c880b7 0x4ba4abc9570981 0xe443fc4cb982ba 0x1fc3474cbb8d9a) (w 0x96c1394cbd810a 0x4c5ca4cbf8b3a 0x8740cf8bf7001e 0x4c3504bf7842e)) (q (w 0x20b4660c009001e 0x331607489109987 0x18e2663c33d09c9 0x16d45a646398b4a) (w 0x33261f28402969b 0x82463380310115 0x33360ea8c0e9997 0x2992667c3370099)))) (q (q (q (w 0x4840b94cd18836 0x3356118897c99a7 0xad266bc0dd04e5 0x25843c44cd98b62) (w 0x119c4d347898a26 0x13de29284f699b7 0x2400780130311 0x90435d4cdd8932)) (q (w 0x3386009818299bf 0x200a671c19f001e 0xe2672c6d50722 0x337c15b4ce787a2) (w 0x33ae117822919d3 0x13ea676c9490a6d 0x8bc66f4cef8a46 0x92c66c4cf18452))) (q (q (w 0x33ce12482b299b3 0x170a67ac8ff1809 0x33e64b08cf78b56 0x10244888327133d) (w 0x3064629499f8806 0x16ac6238cf698a7 0x33e458b8254988f 0x9da58bcc470b56)) (q (w 0x1b6a623c0330062 0x7c467c4cfb81ba 0x84c35c4cfd962e 0x3406071827299ff) (w 0x337a681c1ad04e1 0x341613982770352 0x1ce2683c0eb04ed 0x2e420edc73d03b6)))))))) (q (q (q (q (q (q (q (w 0x17343c54d0981d2 0xa241498cdc8f17 0x343602989949a17 0x1b7a687c2a50b3d) (w 0x2437a800f0026 0x243514d118dea 0x1a8e4108013001e 0x344e00980090309)) (q (w 0x4c00780090eb5 0x90c1384d158ffa 0x346608a87109a2f 0x223a68dc4c30b39) (w 0x31fa271c1cd09c6 0x67c0c1858304e2 0x3c0048bf50456 0x15b42bc86bb0026))) (q (q (w 0x8ac4b28d1b093e 0x15b42ce4965858e 0x1fe419e880698ff 0x347e2c18b449a3b) (w 0x4c0048695051e 0x127435d84ef001e 0xa7c14c851319ba 0x147401d4d2192ca)) (q (w 0x7d4692c4c31a47 0xa7c66e828f1a4f 0x3002694c9650532 0x27dc1128521194a) (w 0x259414f82991a52 0x34a60e5820293ef 0x200a695c4c30a89 0x8ac3914d2d80c2)))) (q (q (q (w 0x34be08a88108e47 0x25942e185950e45 0x1e8a391cd2113ee 0x34aa698c791039a) (w 0x27dc11587230b9a 0x48c34f47239a42 0x3c009800907e6 0x8ac24f825f04aa)) (q (w 0x27e42a285cb058a 0xfce2d285cd0e46 0x33044fbc2851a45 0x2434f4cc1891e) (w 0x27dc690c00f0026 0x243b14d23891e 0x2fd2695c00f0026 0x974699c0130afe))) (q (q (w 0x8946608d230246 0x348e24e81bd058a 0x123c66089f71a65 0x27dc0db84b493ef) (w 0x53c44449f7891e 0x330640987c10e3a 0x33042bf85810f4d 0x34ce2bf86fa9983)) (q (w 0x207469ac57f103d 0x27dc64f8cc09a6f 0x1bfa4fbc49d0b9a 0x15fc4094c9f822a) (w 0x1c1a69cc8111983 0x30b43cc4d3b993e 0x27dc1654d3d8f46 0x1c8c1f985131a46))))) (q (q (q (q (w 0x16942d485ab0b4e 0x11a438a88d287e7 0x1b321d9c3b313ef 0x34e2691c1370276) (w 0x16a43918c73022a 0x8ac2d58bfd0b4a 0x34fe007801698e7 0x7e2695c8171a55)) (q (w 0x1da423a89039206 0x1da61c28449082a 0x330c3b483b31a55 0x2ff468881cd18e6) (w 0xa1465186a3033e 0x169c2d58723051a 0x894162820d13f2 0x16f42a185450456))) (q (q (w 0x1a7a1d9c5cd07e6 0x1da60058011002a 0x328e2348c7391a6 0x151411283b30075) (w 0x17341f985bd13f2 0xece2d285a7091e 0xdca1f9c01317e9 0x1c4a2a2c1f9118e)) (q (w 0x15fc38d48c7996e 0x1c8c5fac71d13f3 0xece1d98cb70b4a 0x1cf2661c1150e71) (w 0x15fc4444d41822a 0x15fc3e048899a82 0xecc69c88890f7e 0x1c8c2d585a90b4a)))) (q (q (q (w 0x27a44cf84428767 0xcb441d488987a2 0x19c42e499f864a 0x5641654d418bd6) (w 0x29ee2658a7a9a87 0x1414d828901d9 0x4544034d45801a 0x352603387f89a8f)) (q (w 0x214a6a5c0671279 0xc026a6c20f00ba 0x126c2cd4d4f899a 0x21043e84d51893e) (w 0x2dc2014841931a 0x22c60ab88b09aa7 0x4b24d7c199135d 0x15346344b7196e2))) (q (q (w 0x7e401081a29aab 0x176c309802183ee 0x184e03986b28347 0xc12359c07f040d) (w 0x2caa6abc5df0c8e 0x10cc2cf4d59869a 0x2afe0d38abe8867 0x356e284834109f5)) (q (w 0x31526aec3b90a91 0x357e243848308c6 0x8226b0c21517c9 0x9740914d6380b2) (w 0x359606081188247 0x23126b3c61b0901 0x7bc2e34d698a0e 0x35b605981209ad7)))))) (q (q (q (q (q (w 0x35be55c842b0905 0x120c242842d18a9 0x172c2d3856a9ae3 0x2d926b9c4850b8a) (w 0xe1452d4b65826a 0x35de27f84e09aeb 0x151c4a2836d0601 0x2cd62d68b34928b)) (q (w 0x176c088c1110ba1 0x35ee14c82c89af3 0x121424384671359 0x35fe10681fa9afb) (w 0x151a6c0c0bb04a1 0x25126c1c5070a36 0x54408f494587d2 0x361e46984829b0b))) (q (q (w 0x362661d848f096d 0x18326c5c88303f1 0x33c59d42ef85de 0x182c32d84168c1b) (w 0x7b40f884fa8cb7 0xec61d8853e9b1b 0x9c46338c5716fd 0x2ab229fc1ad1722)) (q (w 0x23f463f8a670666 0x29060e28a409b1f 0x15126c8c38d0a6d 0xedc2a44d93867a) (w 0x1ac427243b7898a 0x365e03a89d09b2b 0x31a24bcc33d12f1 0x15e46344d99834a)))) (q (q (q (w 0x36764d684829b37 0x7e26b8c16d1ae1 0x11ea6cfc20f00c2 0x220c0fe485d90ba) (w 0xd641804da1824e 0x369626187a49b47 0x1b4a025c3370095 0xcde60d86c9071a)) (q (w 0x2cf2364c4cb0971 0x6f41044c1b80c6 0x74410c82069b4f 0x323664687249b53) (w 0x2cc613f8b310dc5 0x9fe13f82810dcd 0x822140c067024d 0x344a10fc21f034a))) (q (q (w 0x33da689c19f001e 0x151a6d5c49f093a 0x98c0fd4dad8a26 0x36be31885e7129e) (w 0x36c611682330d75 0xfca6d9c9391051 0x2eb433943f39052 0x8445194bad8342)) (q (w 0x36d60c182709467 0x36de3e380610d85 0x17aa6dcc57f1039 0x2fba337ca330cde) (w 0xda41de4dbb8422 0x36f62248120877b 0x17ac6dfc8bf10f9 0x370e2c088049b83))))) (q (q (q (q (w 0x371638285810e39 0x371e0e581a103f9 0x1ca26e4cd190e0d 0x1b2a6e5c7c9022a) (w 0x19c3874dcd822a 0x374625e8b209b9f 0xafa6e9c20f0d6d 0x31a26eac7b70e92)) (q (w 0x351c3da4dd78352 0x68413d82769bb3 0x1eaa6edc1fb0586 0x130c2d14dcb9b96) (w 0x377e0d48ace9bbb 0x378617082db0965 0x22ca6f1c2ab057d 0x4c69f4de599be))) (q (q (w 0x2ab408d4d3f8012 0x37a62bb859e9bcf 0x36d26f5c1151015 0x4544094db5830e) (w 0x37be4b388329bdb 0x37c613182651a95 0x17a631482670bd1 0x37d61618df390a6)) (q (w 0x378a6fbc57f1005 0xafa6f1c7450f3e 0x37e615588230ed6 0x1e426fdc5810f35) (w 0x37526fec1150b02 0xcf438b4dff822a 0x380e0a486b69c03 0x7dc2448d950c39)))) (q (q (q (w 0x1a445934d958342 0x381e22f85c69c0b 0x3c00480130d39 0x112427f866e9c13) (w 0x382e08a87aa8cdf 0x38360cc85791895 0x23da707c51114b5 0x7b468945f98bf2)) (q (w 0x4c2c186949c23 0x384e5a28009001e 0x1aea70ac1cb1815 0x385e6d58b170462) (w 0x2ff2312c62509c9 0x160c3824e19845e 0x38762c1879c9c37 0x1cba661ccc30f75))) (q (q (w 0x7344194e1f822a 0x37ec4094e218f82 0x388e07d81189bf7 0x312a712c13f0d6d) (w 0x33fc39d4e278332 0x5ae0b582ca99ff 0x38a63de81cd105d 0x8e2715c1ed1815)) (q (w 0x1bfa716c1950332 0x19c3934e259c4a 0xa345584e2f8f62 0x2ea65d487bc9563) (w 0x1c1c718cd190dfd 0x1e442c087c09c67 0x330e661880c9c6b 0x1ed26f6cded0f81))))))) (q (q (q (q (q (q (w 0x15d46254e37910e 0x4ec3734e398332 0x4543724e3b8282 0x5040a386da9c7b) (w 0x390608a86da9c7f 0x20da721c6ef0dca 0x1d7a722c7a50b02 0x391e009800f0012)) (q (w 0x1bfc724c13b0db1 0x393608a87bc9c97 0x2012704c8251c11 0x1c42727c6ed082a) (w 0x380638c8b611c02 0x3802728c38d0e31 0x5945b34e0180ce 0x37366e686c09ca7))) (q (q (w 0x39563de8115101d 0x454723c80b1c8d 0x396620a87c09caf 0x390e6118e43022a) (w 0x1f2272dc1150fed 0xa240e74e0b9c16 0x350e1148d429cbb 0x337c15dcd130575)) (q (w 0x1b3c69f4e5f9b56 0x1b640a286b68d9f 0x2cd40f782ea9a7f 0x398e72986b89cc3) (w 0x201272cce590dc9 0x5946244df79bee 0xe344254e65845e 0x11c423b84791c9e)))) (q (q (q (w 0x4fc0a286da9ccf 0x1ae409d86b49cd3 0xa2c4604e6b9cd2 0x1fdc03086ca9183) (w 0x39b410981fa9cdb 0x3482736c80f0d96 0xfc40634d218e2a 0x1aea737c119023e)) (q (w 0xcdc42e4e719756 0x381c0b94e7397c6 0xb24163822903e2 0x1e260cc87889ceb) (w 0x33a24e4c1ed1391 0x36ac2d587230f12 0x19ae291866a9cef 0x9dc73cc4b10811))) (q (q (w 0x373e6e781269cf7 0x2b8273ec5af1525 0x8a40514e7f8b5a 0x3a0e19484b69d03) (w 0x101a742c9830b39 0xbf421a4e879436 0x38c07581889d13 0x66411c8c9c9d17)) (q (w 0x3a3e7298dc89d1b 0x1b54748c57f0dad 0x3a5612d8d1a9d27 0x3a5e401838f0da9) (w 0x1ec474cce1f0fed 0x7ce0e581f29d37 0xbf435d83bb1d01 0xcac185843505fe))))) (q (q (q (q (w 0x2ec04784090806 0xcae13981b9001a 0x2d82740c38d0e1d 0x17345bb4e9d80ce) (w 0x9e4656800d0176 0x2ec47434e9f94fe 0xd3c52e4e878622 0x2b1c6ac88cc94bb)) (q (w 0x286c43486ad14b2 0x32b41888bb110a2 0xf1c18c83049ab3 0x2cec222871d0c8e) (w 0x4541ba80cf1026 0x19a43048925024e 0x3a7423d83390ce6 0x1fcc09d8067071a))) (q (q (w 0x242a59dc773105a 0x2012750ca7f0362 0x2cee3e088371676 0x239a6ebc1951bad) (w 0x239e1638673041a 0x2176033838d10b9 0x32aa751ccf1058d 0x32ae751827111fe)) (q (w 0x2f8c19b88e708f5 0x3a8e2df84b691cf 0x75c485831706a6 0xadc15c824904d2) (w 0x3a9e24d84b29d4b 0x20d4754c57f106d 0x19a41c78c289d57 0x3ab62548a769853)))) (q (q (q (w 0xc4452c83e514ed 0x3ac618884069d5f 0x3c0cf800919c1 0x3ace3918dec99c3) (w 0x15fc3df857f1a5d 0x28ac3b685a91d66 0x172c29e83b29d67 0x3ad664e825b0b8a)) (q (w 0x3acc73bccd51ced 0xfe42b04eb39456 0x23f425384a104ee 0x3ade2d2856d18fe) (w 0x1c6259dc7f51675 0x17fc334847b1d02 0x32c7398ad51b9e 0x3ae62d28a931d03))) (q (q (w 0x2f3a75dc33d1d39 0x10e44c1843505ee 0x12c425684071cf6 0x3adc75c827304ee) (w 0x16944d1865708e2 0xcd44cf80a2979f 0x1594114805117aa 0x337422389e907fe)) (q (w 0xb8424c84ab1d16 0x169432b8b8907a2 0x1ec46bb87fe866b 0x112438c838d0b8e) (w 0x1ac4334847708f6 0x394c6e786010bfe 0x1806739848919ba 0x49c0338e5b1c5d)))))) (q (q (q (q (q (w 0x164425e8af897ab 0x159c2b483f907fa 0x16940fa86010b8a 0x180c354827b1346) (w 0x17fc33484770892 0x39cc19a80cb17aa 0x169454980cb04d6 0xcd65e7828b050a)) (q (w 0xc9c25584390869 0x334a2b4c4030812 0x23542c8ce8f08e2 0x330c6168e9a8c03) (w 0x2f8c2f389251cda 0x394c3398669066e 0x1804224846f08ee 0x10d424f82f7001e))) (q (q (w 0x12b40c1889f0ac6 0x268c13c81a10362 0x244414585a51526 0xa141e580c707a2) (w 0x195c147856907aa 0xc2c741460188e2 0x17142e1836d0602 0x157c4c18c4b0336)) (q (w 0x15a41e5860104d2 0xa3c59d83351222 0x11c44d18a93179e 0x1694759813b01de) (w 0x2a9c62543358cae 0x102419384348c03 0x24e444446a98806 0xcec54f4aa787a2)))) (q (q (q (w 0x181447b86450c9a 0x18de09385850c6e 0x18dc065889f04ed 0x20cc7278067071a) (w 0x3adc42587f31056 0x195c2a6847104c2 0x169454989a30816 0xc2c6d188f68c8b)) (q (w 0x15a420385d10796 0x18dc06580cd019e 0x20cc7278067071a 0x1fd43f987731056) (w 0x1914147884b105a 0x11c413089a31526 0x16942a6813b01de 0x104c207840b0cae))) (q (q (w 0xcd67598335082a 0x21542cf84a71b35 0x19161c68df68c6f 0x3aac6fb8a991a81) (w 0x16a406583c904aa 0x35de1fd8ea29533 0x3aac74e87fd14e9 0xb746bb83ff0616)) (q (w 0x123c54c84470672 0x4ec2d489210a46 0x19a4322847a9533 0x2a645ea8eab0bfe) (w 0x3a04142828f04da 0x32c19a8eb30276 0xf641fc8de88c8b 0x266416e88709533))))) (q (q (q (q (w 0x35de188852910e3 0x16449e820d14f9 0x2a6452c841b1aee 0x250c0718ba10342) (w 0x123c29489210196 0x375c6ac8a930b4e 0x2a4c2d3848f0a52 0xa2c1368cac9533)) (q (w 0x169c2478a99051e 0x4ec32285291526 0xf62322c3351d66 0x2a6605d898319a2) (w 0x272c49f822902e5 0x6e435d80b314fa 0x102456c84a915fa 0x375c4908a990806))) (q (q (w 0x24444a1827704e6 0x39ec2538e8482e7 0xcd4077847102e6 0x2a66322827704e6) (w 0x66428c83e30b95 0x260c0dc8bc707b2 0x6646354cd18176 0xcac66982c898d7)) (q (w 0xfac1f683e918d6 0x2bec20186a905fa 0xcae13b81b11bae 0x6e42d486011939) (w 0xcac05d898319a2 0x11c40fa82731532 0x2bec322833501de 0x16fc259432b9d66)))) (q (q (q (w 0x16441654a9987ee 0xf8c00785cb03e2 0x3a841ec82ff07ce 0x382475d86a28b23) (w 0x37da351cd151c8e 0x2d4180893f1c02 0x66c4888591079a 0x2b1c14e8afb0d46)) (q (w 0xa3c49082851532 0xa761458afb091e 0x7c41658e8f19a5 0x25d41f683e90b96) (w 0x1a8c14e84030d52 0xa1457d84711242 0x138214ec28b051e 0x20c43df81fd09ba))) (q (q (w 0x1642f386811d3a 0x19a47558df70afe 0x13fc23b8bbd0ce6 0x17142e18449087a) (w 0x227c21a82fb001e 0x29fc75082550342 0x2bec23883d30792 0x12c417f8e9e89bb)) (q (w 0x11c426e84090d52 0x13762e68afb091e 0x15fc270c1150f7d 0x173459d84dd1a72) (w 0xa14147828b053a 0x3acc09d80ef0656 0x3a1a14ec645066a 0x14a457d848f02e6)))))))))) (q (q (q (q (q (w 0x5cc1478e8682e7 0x11c4322829d0a52 0x2bec19a848f01de 0x3ab4634429d9d66) (w 0x18dc2bc85771242 0xcae20588550b3e 0x181c31f860d024d 0x223c2a286210676)) (q (w 0x19c1c682c7041a 0x1dcc4158def1066 0x212c72c8e4f0fe6 0x4ec07784710656) (w 0x104c20781f515f6 0xf94221433b882a 0x13762d485c504aa 0x23bc6a0830b14f1))) (q (q (w 0x1fd472184dd0892 0xa3c4258e4f105a 0x3bc238833b050a 0xcee20a840b0276) (w 0x14a44908eaf0b3d 0x123c6eb81731ab2 0x5ce294840b15f6 0xa3c1458d591d0d)) (q (w 0xa7419d852902e6 0x3bc2388afb091e 0x9520b9c3351d66 0x5ca14ec9751992) (w 0x8bc65543359926 0x32c07580e31ce6 0x9241ec433b8392 0x34141398e7b1cea)))) (q (q (q (w 0x29f430085770676 0x36ac2d58471051e 0x302a19dcb250cd6 0x137658b8cf903de) (w 0x16ac33581c90676 0x19c46038cde8677 0x29f453d8855094e 0x13742c8cdab0b56)) (q (w 0x2c940e4833b0816 0x239a19dc5ab0cd6 0x9cc13b8cf10342 0x9dc0da8cde89bb) (w 0x18366d582c704e6 0x3acc09d80ef0675 0x2a4a19ac33502e6 0x5ce19a81730b56))) (q (q (w 0x23343a183670ee1 0x195a19ac3110a3e 0x191614786379d6e 0x7d467f8be31121) (w 0x1d0e56a86fe8d47 0x11ec33985e70d46 0x222c5d68c689097 0x7d467f86b91d1a)) (q (w 0x7344b287430e76 0x5cc3938afb0e72 0xcac14786451bae 0x212a195c28f0c8a) (w 0x1ce4195873f082a 0x14a4397838d15f6 0x5cc32b851d0e76 0x394c37f46459586))))) (q (q (q (q (w 0x11ec33985e70d46 0x1ce4195873f082a 0x14a4397838d15f6 0x301432b851d0e76) (w 0x191414281730516 0x392c7348e628d47 0xa141458c050d46 0x19160b980ef0c8a)) (q (w 0x1914351c57f0e79 0xcae0b9832b0e7e 0x12dc13781a919e9 0x102c2c984dd07f6) (w 0x18042478cfd0b22 0x2bec5498b250392 0x4d416385ab0e6e 0xcac6498e770592))) (q (q (w 0x324c35144dd82e6 0xcac26e828f0e7e 0x84c482417382e6 0x8e2195c05d13aa) (w 0x130c42a44dd83e2 0x191608a86ee8b23 0x34ca351c42915d5 0x1c8c0b986fd1456)) (q (w 0x1624311888e8e87 0x1b9457d8bcf0dee 0xb1c10682c9026a 0x1ad41cc86db00ba) (w 0x1bf43a186f915aa 0x5cc37586f51b1e 0x381442a46238eae 0xcac0fd840b10b2)))) (q (q (w 0xe6402e8c690342 0x212e2bf86fc8657 0x38b431186fb0656 0x2b5409a820d0d6a) (w 0x1b6c0fa82c9058e 0x5cc3ab87430df2 0xce422f886a8657 0x73408a85450dde)) (q (w 0x2bec29486f70dda 0x1bec32b85a500ba 0x1ad410983990afe 0xa2c37e8d111ca6) (w 0x1be41958285051e 0x1d5c36d86e50e86 0x32b82e6 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1425454),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(14,370243832365260899336396033602587111596046),(16,11143157508501051662378),(21,62871522110316105037971601),(22,109962371203209),(28,14497235079),(29,8781695138456325701800),(32,8265100726655300206736),(34,70124486732194071539032209),(37,1049431081818857606),(45,673463562802440916150167601159),(56,8781442908838572466311),(83,8597119583838906024081),(87,73450951463258936370118850),(88,534854176828936409132123234440),(97,99516541018265),(126,8117544761522809675927),(135,6715326495144419672203),(136,14351864159359312584710),(142,990909026748571801),(145,990893634995093661),(181,106114684493969),(185,7121267458051624263705),(189,80273610948643),(192,23757471843),(193,873790146729820294),(194,873792345753075846),(195,873796743799586950),(196,124804368777350),(197,26643038242),(198,873791246241448070),(199,873793445264703622),(200,873797843311214726),(207,107214464712872),(209,91277588972940015912173602),(217,819750800968704134),(220,1089973376486105234),(228,137451504328885),(231,136903694680245),(237,86869069873182),(239,986391134476787871),(242,837765199746654346),(243,1053937981860438154),(244,1053944578930204810),(245,1053944579064422538),(249,129754184654891),(271,8781474434036165386382),(283,7084382987553988771984),(285,1080969475564880016),(286,137455262728411),(295,8965991420966902775942),(296,837769598330101906),(297,1089971177462849682),(298,1117027414004367540),(319,1116998270905163831),(320,10551893420373096783894),(331,869296444452053046),(334,1117027414004105366),(339,9150454355355659141272),(349,8412557569709867106472),(351,6711361570),(373,133606502392010),(375,297140067504077441804152619062),(386,179225227747334),(388,9003074067446503940253),(391,136905507037410),(401,932325396946477086),(404,15638012054),(405,58337533809446881397055535),(410,8892384605701536342192),(411,1080977169931051089),(413,2698716874325985360610724129113759723485921311),(425,14496743559),(426,9224425999578198294666),(427,1053962173263995018),(445,8117553796213210529935),(462,8892357580805304344770),(465,132505044336841),(472,8892357580805304238225),(473,138004884422849),(475,1085498365570318481),(478,8265136755452319170704),(482,1089990971155439762),(483,8412710713539151020189),(487,16712098027),(492,1089990970819895442),(505,1089970077414260850),(506,16309387484),(537,1121530462734844057),(540,16309305557),(544,589328375552210345581478461579),(556,14496817287),(569,15839494363),(581,932347939015483531),(583,16242262243),(584,125903880405126),(587,204517216788564),(599,9187528012229667905686),(607,132506923630800),(608,197920146923592),(614,136904365957321),(617,136905573867689),(618,1117024664621220008),(622,8855504605810728960144),(624,1089973372056199199),(625,32644945066125572801159182),(627,9187573048775831920834),(629,9224471044371705987275),(631,136905506963634),(633,138004951490731),(634,619041959399944847107890200714),(635,9224435015574619807914),(641,32947139744653367101161538),(642,200118633341004),(652,1080994218401956012),(664,34156139369260888915304480),(668,1121528809910419486),(669,1022603758613384357447966777418),(671,8781523978580808564911),(674,24181431311148993462222862),(679,75264413966149124732862617),(681,1130538209128112274),(692,74962367010210302011834518),(693,130307833077937),(702,1026940026280878283),(706,213863065600054),(711,14094360711),(712,1121528812863496375),(732,74055119180119577168830658),(735,131957033476281),(736,133606435135689),(740,14497210515),(744,1751936541212688390),(745,106113543676046),(746,1769950939722170374),(747,12064490416065755627535),(748,1058448728514674830),(749,26039058466),(750,1823994135250616326),(751,1842008533760098310),(752,27448344610),(753,3023169),(754,750253929316182053738829234190),(755,3547439),(756,11843057419692470886414),(757,12987016787981905813536),(758,3350797),(760,3481873),(761,1126032409604898846),(762,3547409),(763,3350805),(764,10293733599277256081474),(765,3449113),(766,3547417),(767,3383583),(768,1126034063369257137),(771,3514655),(772,3547423),(773,14499591248083033849922),(774,7121285486749557293206),(775,27112800290),(776,12550791341),(777,114363102011527),(778,2435213433552297410566),(779,3350823),(780,14765236257),(781,8412728724089973891266),(783,589322330480304826479157575814),(786,13356568712084076642378),(787,80273610948675),(792,3547457),(793,3187015),(794,8892402627796627103889),(795,136905506619575),(796,133605830860978),(797,224308426063926),(798,14942313105852063088706),(799,15052993570294320398402),(800,3219811),(802,981868285610156056),(804,3023183),(806,3481935),(807,127556637876399),(809,123708011438230),(810,10738704477),(811,1990894),(813,297135835857880420980431011864),(814,3383643),(815,3416411),(817,12765628834750780817487),(819,80273610948709),(821,1925307),(823,586850375942205011821372760096),(824,1121502422369714342),(826,3252597),(827,1126033512673460371),(832,3383659),(833,119310904795302),(834,2974031),(839,711649014735487006),(841,136905037152437),(842,1089951383434608754),(845,3416435),(846,1080944184179867760),(847,85771705991302),(848,1116972981198831736),(849,136901547188377),(850,136355885244595),(851,1058442130840871051),(852,9150593983438795243670),(853,1013428677374484683),(854,1117024664621293736),(855,837771247530205330),(856,3416427),(857,8781582520977380950155),(861,1026919683100868776),(862,16712098028),(868,1121527162387898534),(871,810742502202146832),(879,684627416971264024),(896,137455128510669),(897,9224435011725188202690),(912,1126020867820200075),(913,16712081601),(928,9224493566766748229813),(931,819735405792378934),(933,837749804301860922),(935,864771402066083904),(938,137455262720205),(941,927821796849270862),(943,981864992377716826),(945,1008886590141939808),(946,137455262728405),(947,106115154485408),(948,1597596),(950,2048241),(952,71939720325196013834436806),(954,1630361895557636173),(958,619045284278035233156659552450),(959,9187505493131415535776),(960,100067437764751),(961,34156139337730741036646417),(962,137455329960109),(963,1085487371528036553),(964,1126036262526787757),(965,1130540411842740422),(967,990878239953158289),(1010,14094033031),(1053,133605361385670),(1054,8264925050529462878257),(1055,200118431989836),(1056,8855301942176215605295),(1057,12322934001327489499206),(1058,1026942225639678146),(1059,14497235015),(1060,1445681871819456526),(1061,136349643333656),(1062,1116994970223075359),(1063,6420237140058287759494),(1064,15571108047),(1065,19647110820264355939139598),(1066,1121523865061171383),(1067,1026940025743884441),(1068,3383599),(1069,12986944725439260139551),(1070,279803768576604364068803043350),(1071,10671562894),(1072,8855148803293056737310),(1073,3689727158896883679266),(1074,1080983767940464699),(1075,1126030764565946563),(1076,74962256325244460224544966),(1078,1071975472530317447),(1079,837771247731761298),(1080,71939498959765728715653262),(1081,134156593750236),(1082,8412670175645416308881),(1083,990879889489076371),(1084,68916594069877852527411339),(1085,34156139369243293977493518),(1086,11806425149669892284448),(1087,10671472673),(1088,16308986003),(1089,2482463),(1090,1008893184392781883),(1091,1008926173902405691),(1092,1126033512808013974),(1093,12987016787981636935697),(1094,1026932878515314823),(1095,11142315338119512449038),(1096,747772005199160331514836926478),(1097,1008911880251637793),(1098,8781663602814647148686),(1099,12282224782),(1100,75566276427611317466579101),(1101,1130536013192077488),(1102,14027399318),(1103,137453450354838),(1104,10551974489564368805902),(1105,1080959577744744497),(1106,995401077208334400),(1107,9187577545775973195927),(1108,1071984269831102639),(1109,68311392898444385069744174),(1110,136904768422041),(1111,869297544836251801),(1112,1013424278857834649),(1113,1532082),(1114,10738720921),(1115,118760745910407),(1116,113811198836895),(1117,7416311780993062305928),(1118,3514721),(1119,2892097),(1120,1085473625350676640),(1121,1085491219751575712),(1122,136905372827824),(1123,1008912431752405088),(1124,29319845736440270149992480),(1125,8412728726288862822560),(1126,13960339658),(1127,8412728721340187803801),(1128,1022417731398590602),(1129,1026944424931295426),(1130,1126020866075107488),(1131,14698537165),(1132,3481903),(1133,1445681871819423758),(1134,2048229),(1135,137453719216323),(1136,16779092188),(1137,100616052662419),(1138,136353267761230),(1140,8781442908839042203787),(1141,106114617548960),(1142,100617260753046),(1143,1026942225773822146),(1144,136905573728409),(1145,113810192195723),(1146,8781582520977380950175),(1147,14315123807345938333762),(1148,136351656951838),(1149,96218006151307),(1150,136905506881720),(1151,9224241334399545000109),(1152,137455262802098),(1153,1589797059895312398),(1155,120411019985043),(1156,7084265876919165763648),(1157,824241204979908742),(1158,8781708627814328426662),(1159,1974507),(1160,1597590),(1161,113811198828694),(1162,136355683762240),(1163,136352328237120),(1164,136354475016247),(1165,136354475720800),(1166,869295345208991904),(1167,133606502391978),(1168,1949915),(1169,137454054760658),(1170,3383631),(1171,2892111),(1172,29319698112943135964528654),(1173,130855844044942),(1174,136905507012824),(1175,100617059385486),(1176,2744607),(1177,132504104575136),(1178,15973507238),(1179,783706608773414958),(1180,137455262802130),(1181,15772377293),(1182,14508844000472858901004302),(1183,13758603412),(1184,118761551216787),(1185,16711983288),(1186,596759038434531075377449156784),(1187,594283158208368342341235376270),(1188,3481969),(1189,1080987070167130256),(1190,1116994424628682904),(1191,11806208971939372072977),(1192,19647110820272602746191886),(1193,10671595673),(1194,16779010243),(1195,540489686356394018),(1196,137451504345269),(1197,450396248902615046),(1198,8781587041617827709063),(1199,71939720181062681064751242),(1200,9224489064268780372148),(1201,137451504066707),(1203,9150422825756194070571),(1204,133605159518355),(1205,137453114974355),(1206,932333094467453063),(1207,8781708645408595034254),(1208,100616052662425),(1209,8412701701392228221122),(1210,1117027414004408500),(1211,137453652033693),(1212,109411771653779054783848495),(1213,137455329837165),(1214,106115154444457),(1215,1925327),(1216,16779018349),(1217,134704335896755),(1218,1085491220020134095),(1219,8006823787225169526929),(1220,75567051231404705787216066),(1221,123708816728209),(1222,1080943079768596527),(1223,136905573990505),(1224,8412728722990328021142),(1225,123708951306390),(1226,16309248202),(1227,14698373290),(1228,13893189774),(1229,8412728729038447386818),(1230,14094229639),(1231,133605361328329),(1232,1026942225169916054),(1233,1990891),(1234,129207717552333),(1235,1026944424662892738),(1236,115462613680263),(1237,1013430876397363357),(1238,9187505493132019597506),(1239,1116998273120706712),(1240,7084387452663326171179),(1241,1026942225236975816),(1242,8412728729038447247554),(1243,136902150979737),(1244,8855450584058294812829),(1245,8855306449626147848336),(1246,932356186829086879),(1247,1085491219147604166),(1248,87971601719435),(1249,8892357587952331268290),(1250,10738720903),(1251,123709555318944),(1252,131404190326957),(1253,136902151168160),(1254,123709823721632),(1255,8892389114799325806786),(1256,123705729622158),(1257,123705729622155),(1258,12987016787981636993041),(1259,932333094467453067),(1260,113810192195729),(1261,137455262458039),(1262,133605361385622),(1263,16376553692),(1264,1053937981860438159),(1265,15772115083),(1266,1058466322915647686),(1267,136905573990569),(1268,137453652033741),(1269,1094498968359362743),(1270,68915560944106289157628051),(1271,1013430876196315281),(1272,130855911104678),(1273,136904298872982),(1274,1130532713315066002),(1275,123709890822338),(1276,16241623161),(1277,34155733486843123370377230),(1278,109413823348873),(1279,1121528814340014256),(1280,106115221397657),(1281,8412728726838417309849),(1282,130855172120615),(1283,16309403835),(1284,68916557171886655438127242),(1285,134156727976156),(1286,14094557334),(1287,589322330480304826479761670288),(1288,1071985919098839245),(1289,29319698112943136233275424),(1290,36271648855100501573304386),(1291,13577312604388730871887),(1292,1085498367248097449),(1293,74962256325244460224684230),(1294,14765744338),(1295,16376365275),(1296,5866749245605387747352),(1297,16779141327),(1298,16309379279),(1299,113810125013131),(1300,1121526614444441805),(1301,1990897),(1302,16376496363),(1303,1508768004824694864),(1304,34156139369260888311283782),(1305,111225344855148633803726895),(1306,136904298954960),(1307,1080981022584717456),(1308,130307229155533),(1309,137455329779923),(1310,950360688727310483),(1311,1121527164267331753),(1312,1071980968544755881),(1313,1121527164267061417),(1314,1071980970021150855),(1315,14497235145),(1316,136905574195416),(1317,1121515068766748853),(1318,136905507045596),(1319,66498742309027761852973202),(1320,74961665912330613857763511),(1321,1013428677173059743),(1322,133606502260949),(1323,29319845686895725909377038),(1324,14497235151),(1325,136905372827856),(1326,8781708638810920853643),(1327,12323397906178733899855),(1328,11806208971389683367961),(1329,12953321521),(1330,1121530462130938039),(1331,16712098012),(1332,137453719101643),(1333,9039931532844889342146),(1334,1121529912979316941),(1335,14094090375),(1336,9187582055974079889602),(1337,8670996659067816575170),(1338,1026941125658214594),(1339,1089990971088339142),(1340,14497136663),(1341,136903694753961),(1342,136902151168176),(1343,8929061901822569136274),(1344,842273746773524627),(1345,1089973376687267975),(1346,16175087817),(1347,136905171419337),(1348,1089990971088298185),(1349,129207382008015),(1350,720663361621205127),(1351,137453719216203),(1352,9187523508080217759918),(1353,2048207),(1354,137455665381557),(1355,34155991687204313848217632),(1357,118760544854169),(1358,14698152093),(1359,12323893258702270578760),(1360,2048235),(1361,115462613950611),(1362,130857051955366),(1363,137455262720150),(1364,8265136760399987286172),(1365,118761349963929),(1366,1026942224498704541),(1367,9224435011724584173725),(1368,106115154256017),(1369,2744641),(1370,70427898814747242860322966),(1371,14497161366),(1372,72846193360509895997669536),(1373,137454725587117),(1374,8892357587952868016288),(1375,1121527164266995881),(1376,8412634140800210690201),(1377,12953518113),(1378,133055538405577),(1379,133055538462921),(1380,15772385453),(1381,819750800968704143),(1382,137454725857485),(1383,1094477526137757862),(1384,12282232991),(1385,16711753878),(1387,125358218330254),(1388,1121521666105114818),(1389,16309256405),(1390,14497013895),(1391,136904768684245),(1392,16779190507),(1393,1925339),(1394,137454725857453),(1395,136902150955161),(1396,1121523865061171353),(1398,136903694672025),(1399,8412701702492075393218),(1400,1121523865061089449),(1401,136903694672041),(1402,137453719101613),(1403,14765744237),(1404,8560307182477562552494),(1405,235),(1406,136904768413877),(1407,1121528814138753193),(1408,1117024664621359281),(1409,9187582063671600939206),(1410,1026942225639629000),(1411,869297543158374545),(1412,133605159788691),(1413,136905372590285),(1414,1058460275534569670),(1415,1053962173532463308),(1416,106114684543133),(1417,1661881594719895584),(1418,136905372745935),(1419,74962330121231250234966188),(1420,1071984268556034183),(1421,136903694557337),(1422,9224453031073177764027),(1423,1589832797848731696),(1424,34155991763778151360233489),(1425,9224466518229405220998),(1426,1949883),(1427,1657452763560935472),(1428,74962367014719950161510598),(1429,116009685147786),(1430,10671472775),(1431,118761148563591),(1432,1116992773347090489),(1433,74960116147105199498666038),(1434,1094505567106973866),(1435,8781677113610308010119),(1436,8043600130098720235574),(1438,14942272563556993196038),(1439,8412728729037172129949),(1440,16309428411),(1441,1126033510056239274),(1442,819754099772031030),(1443,837769596852985910),(1444,133604555538579),(1445,1126033512673779925),(1446,15772115119),(1447,8781582535272575656075),(1448,981884778284761119),(1449,981886985562406943),(1450,14765744330),(1451,8892402596457726746766),(1452,1071984269831037097),(1453,123705729720462),(1454,8781587041620982096031),(1455,589330188904001239532652576906),(1456,34155733468823776722681870),(1457,106114214731921),(1458,106115020038177),(1459,106114483224721),(1460,7637771781922016583734),(1461,96768768688297),(1462,16779190479),(1463,972886384183664778),(1464,1126006572021186719),(1465,120410617757883),(1466,34155991687194967395319822),(1467,9224398977980433612938),(1468,824246152782233734),(1469,8929206032405955264658),(1470,8264857500385557954656),(1471,873796744135131270),(1472,15973703867),(1473,9224398977980366930120),(1474,75566829861463123251609746),(1475,10738720915),(1476,133605831172274),(1477,8966135553747634798738),(1478,74961665934849711506137249),(1479,11745353863),(1480,101167352111254),(1481,16309403867),(1482,71938244391981243870298246),(1483,113812541137055),(1484,114363102257291),(1485,8781668101465398689926),(1486,8043465016613079097377),(1487,117111881121927),(1488,15168299174),(1489,1026937276964856002),(1490,1017927327454445702),(1491,9224471038323787989148),(1492,8855274904080005603375),(1493,15369437304),(1495,1103483076057931942),(1496,1876175),(1497,96718234826095207838384153),(1498,132504104665261),(1499,1630414672719790122),(1500,130857454657702),(1501,136905573990457),(1503,16175030477),(1504,133605360787595),(1505,130857051480199),(1506,118759269515411),(1507,614091407762758543865824854162),(1508,14698496157),(1509,1008912430208901216),(1510,1080994218401956017),(1512,7158165463547197513866),(1513,8117522254519789093010),(1514,5801308950768048777592174132060182),(1515,1121528814340161702),(1516,68917073725758364242411677),(1517,68917073725761113894174880),(1518,9261287961978067312778),(1519,8412728729037641932994),(1520,711647911263723535),(1521,927828394320977935),(1522,13577312602188029493265),(1523,106115020071065),(1524,160949132097932079029763121166),(1525,9039854957905986379926),(1526,12322934001327489499150),(1527,7600923336362504347663),(1528,8929021365024385925136),(1529,15839494331),(1530,16644980892),(1531,71939498851661743459262606),(1532,73147133340642768407642226),(1533,564559297937638673671957897362),(1534,837768498281513018),(1535,96768768688270),(1536,71939498793112749145948328),(1537,842273197957398674),(1538,810742502202261534),(1540,864790096045736000),(1541,1532074),(1542,7084337941660231131200),(1543,1085464278964977830),(1544,864779649812734016),(1545,1094505567106941094),(1546,1094505567107219622),(1547,1071958427885191337),(1548,100617260753031),(1549,122407096840666035289055247),(1550,537324012315302589081849135248),(1551,9150593986187641815192),(1552,1116978479696191577),(1553,9150566928848098377817),(1554,596759038582136557562832109744),(1555,869294794446463030),(1556,13023838208638473871374),(1557,12322906976431257542726),(1558,12322906976431257542670),(1559,101716973584541),(1560,96218006151313),(1561,1121520565922242707),(1562,8412665669296540106899),(1563,8744783635362990350530),(1564,824246152782291087),(1565,129208187142310),(1566,62266099893245867210129542),(1567,510089935692546074917433589894),(1568,8265136760400859725980),(1569,842273197957398679),(1570,6715263404610951700495),(1571,101167351849095),(1572,1121502421899878560),(1573,1126034063369257132),(1574,36574175493945280184918033),(1575,7969939295830436675730),(1576,1071980967940710535),(1577,55314924076476331686182942),(1578,8412728724089973784721),(1579,1071953480082710663),(1580,589330187723269991831885406374),(1581,100066162270238),(1582,133053122068510),(1583,869295894897680527),(1584,132506722107568),(1585,72846193360509896266252482),(1586,106115221545133),(1587,1071953480082833547),(1588,8929061902373466046630),(1590,1925295),(1591,941344690761965702),(1592,72846193360499449428967577),(1593,1026944424931295388),(1594,9187347845151808798750),(1595,129203220398110),(1596,1071984816164249742),(1597,9224245837998568169606),(1598,2048175),(1599,136905507012792),(1600,8855364996965891448886),(1601,7121262966551994310710),(1602,75566645434554234321846442),(1603,68917073743778261182726304),(1604,8412728721890614984864),(1605,4624946526731039330177480918401192),(1606,7600878300365559554063),(1607,121510733201462),(1608,136905439789257),(1609,16308986039),(1610,1121529362753642697),(1611,1080994218401956011),(1612,9150454355355390812312),(1613,73146875099735434166681735),(1614,106115154485424),(1615,86871888322619),(1616,4929100957977402469016370397888576),(1617,125359426871496),(1618,132507124932784),(1619,1094475325906346131),(1620,100615985455246),(1622,9150666055327558205606),(1623,58336611359628461123166238),(1624,932345739924988051),(1625,72543851184605551442641040),(1626,106113543577742),(1627,106115221414045),(1628,123708011438222),(1629,8265069165717538734161),(1630,7637740263321761865758),(1631,9187523484988258820246),(1632,136354072518746),(1633,1053962172055666794),(1634,13087727775),(1635,13355924648408021327914),(1637,589321724873593299405102047376),(1638,8892389086209204658342),(1639,1049431082355728518),(1642,132504104657065),(1643,101167352135833),(1644,133603213631658),(1645,8412728729038312980637),(1646,124806650757288),(1647,8412557571359201657000),(1648,1026919682631073959),(1649,8412526040113757872262),(1650,8929151952371149840465),(1651,133605361385607),(1652,9224398960386435809448),(1653,75566276310509479676747921),(1654,1914091971019407408),(1655,1126029664986939562),(1657,102816619511955),(1659,16376496315),(1660,9224489062619109875892),(1661,824245603361079320),(1662,619044981972811368699797078193),(1663,8855148803289835233310),(1664,101167352135827),(1665,101167352135855),(1666,8412557571909225906326),(1667,101167352037511),(1668,101167352111263),(1669,1121521114201645228),(1670,133605361016971),(1671,616567892008974100318041473176),(1672,810742502202212376),(1673,1026919682631098536),(1674,927840490828922958),(1675,828762948898177171),(1676,119857236893727),(1677,136905574195384),(1678,8265123242997524987979),(1679,819754099772031091),(1680,98967590600860),(1681,1008885483583037465),(1682,9187564040474582171816),(1683,9187564040474582122543),(1684,1071953480082833451),(1685,1008905284121591904),(1686,8929151935873978343439),(1687,1089990964241981471),(1688,8633913996085943459883),(1689,133051108499480),(1690,136354475171936),(1691,136355684024416),(1693,102265185861723),(1694,827014676003959742973000204302),(1695,702645114417979425),(1697,106114483216529),(1698,9187311814154826997899),(1699,1008926169741352991),(1700,8265069139324829949967),(1701,23878056036510077672480790),(1702,19647110815760756311769105),(1703,75264045004238355592478914),(1704,16711983320),(1705,118761350127763),(1706,6863017558368784269427),(1707,2656650938473884303366),(1708,614091408353144437765641142423),(1709,75566756128543769246671018),(1710,8892402627797767815313),(1711,68917073725751215135105169),(1712,13577312602188029632529),(1713,1071953480082833423),(1714,87971467567251),(1715,68917073743777711762563266),(1716,136905372819632),(1717,137453718839467),(1718,120958292828307),(1719,75264524628598618993475744),(1720,8412728728487013326993),(1721,1099002018901926048),(1722,136905372827729),(1723,1026940026280861838),(1724,3689646084755191750662),(1725,136902151151776),(1726,75264044999732556069077149),(1727,1360184397399375886),(1728,950361788171845811),(1729,132506923434160),(1730,123709823377565),(1731,8412728726288393060512),(1732,133056477839526),(1733,1292559484488859662),(1734,9224444022772263690413),(1735,9187573048774153928861),(1736,13577312602189237706800),(1737,264946674421302474197661204494),(1738,68612701957576669935296554),(1739,123706803478673),(1740,73146875104243433854066857),(1742,75264044999739153810210976),(1743,11142189240628413808657),(1744,14206428078128464511811598),(1746,1121524412534620214),(1747,8781483441235420299406),(1748,8781492448434943303822),(1749,1876155),(1750,1085498366040080557),(1751,1072075721095066102517565890574),(1752,8892357563211104788625),(1753,137454323122290),(1754,7158165463545855164550),(1755,7600923328665922953231),(1756,133055940337760),(1757,62266763971508573785415695),(1758,10537304157),(1759,13023910258534722691104),(1760,279803768724178326555694850080),(1761,136353266909239),(1762,16644489372),(1763,1360181106917629966),(1764,119859250954271),(1765,981890284366577728),(1766,981886983012081680),(1768,70424098393610353373347857),(1769,702640711069474863),(1770,1523770),(1771,1089973376754573481),(1772,1008926175781453855),(1773,6491118844266153468700924303376398),(1774,136905372663992),(1775,1094477526137757865),(1776,15973810371),(1777,12550848566),(1778,1026923531660001448),(1779,8412616124200396234900),(1780,136903694917816),(1781,125908711596063),(1782,1117012566838542367),(1783,9150639005139001606187),(1784,23878388113937700028153887),(1785,6510814431904284138174343830298638),(1786,160949132097932087276167487502),(1787,136355683876942),(1788,16107659376),(1789,136354073067610),(1790,837769594369957919),(1791,12482994207),(1793,702640713217089569),(1795,137454792958109),(1796,1080962878159519856),(1797,981890284365807647),(1798,1126036812148326581),(1799,136905372598477),(1800,1026919682966642856),(1801,8929251052458102587560),(1802,1531947),(1803,5030636815413910122132326481010860),(1804,58337533795946528882434106),(1805,12215091315),(1806,123157517066336),(1807,927828390764462139),(1808,9150639005135377129515),(1809,833253902531109015),(1810,711654512695975969),(1811,1126034063369257141),(1812,8855491099955487432747),(1813,12550807725),(1814,1080963428250927248),(1815,7600896314764337471503),(1816,119857371906107),(1817,119859250970780),(1818,136351925583930),(1819,1008926175781961824),(1820,1126033513613443253),(1821,864774697848676383),(1822,837753099681783832),(1823,711652310518341665),(1824,711652310115639320),(1826,136355549462640),(1827,981883686357368922),(1828,702645111263338527),(1829,711654513232846881),(1830,1080966172667240479),(1832,1080949678986109007),(1833,106114483200145),(1834,1080983769819512863),(1835,8043591158639565955103),(1836,9150422813660022513722),(1838,136903694672053),(1839,842273747713228968),(1840,1094505567106973869),(1842,1121502421430018193),(1843,871584749913088801011032358944),(1845,711652313672720417),(1847,810735904394248338),(1848,6789212565475876470904),(1851,1090003613928349879),(1852,131405733748886),(1853,1076475772011995286),(1854,16309248207),(1855,16309428459),(1859,9150666055327558525078),(1860,9150593986187239162008),(1861,124806851911818),(1864,136349106462736),(1865,136355683368976),(1866,1121528810715914419),(1867,8929151952371149709393),(1868,981897979068268603),(1869,981897980947972174),(1870,279803768576604378913216659487),(1872,8929061901821495361674),(1874,619042563530637611364188004502),(1875,130857253486790),(1876,136355548913776),(1877,136355684155504),(1878,8929273590249864986791),(1879,1103514964244234447),(1880,14497210518),(1882,8892321541561179873459)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577967,get4 s2577967 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577967 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x188e19581730db1 0xf2c4c183d1174d 0x11c406e8cd71cf6 0xcac2d28657051a) (w 0x84c59047438c46 0xa34351871c8eaf 0x260c30082c690d7 0x239e06e8cd71cf6)) (q (w 0x188e195886b0c45 0x188c3a1832b13f1 0x2bec14688e68657 0x188e32b851d0b4a) (w 0x1d0e0d481c10969 0x344a435c9c9058d 0x3364256863911fe 0x16ac32b824b159e))) (q (q (w 0x38ac11c44ad9b56 0xb1c11cc4ad1cee 0x16ac549833a895b 0x2b3c19582c9026a) (w 0x7d425681b50462 0x33a219dc32b058e 0x12b66d585ab176a 0xcac16381f50471)) (q (w 0x33f42748c0a8473 0x1834080885519f2 0x65416485ab164a 0x6d456781c10326) (w 0xb1c11c82310676 0x16ac1638ceb0656 0x34ca080c32b1b56 0xcac14786fd1926)))) (q (q (q (w 0x4060b98101051a 0x8e616382310959 0xcee7168e2b1809 0xcec0c980dd0c19) (w 0xa3455882c70472 0x5cc19581010db6 0xd346da410183ea 0x16444b417385ba)) (q (w 0x36d40d88bd08473 0xcee0728a8c8657 0x12b661c80e90261 0x1c4438b89790e1d) (w 0x239e03e8ad68c73 0x13247fc5af154d 0x27e04f80a50662 0x2a0c75085c91879))) (q (q (w 0x184402490581d2 0x34b436a49658dae 0x2a046e382b29393 0x71c66749f98492) (w 0x2a9e0438cbc9533 0x2862420c1f51081 0x148c59a4a198a3a 0x2b3e2918e609563)) (q (w 0x22a23c2c5a70f09 0x16c43a048a98a56 0xede28e83b68e83 0x270256ac5251ab5) (w 0xa2465f4aeb829a 0x2cd61788c709643 0x14fa59dc0e918a5 0x11844ef453f8a56))))) (q (q (q (q (w 0x255e249895693bf 0x33e25d6c3e11965 0x12542814bbd8b56 0x2f3e09e8d4c8a07) (w 0x33f244cc9551131 0x5fc00e4bd18b56 0x25be292896e803b 0x2cd25aec52d16b9)) (q (w 0x16bc4444b3585f6 0x277e2b989de9113 0x1024a2cca51289 0x1a434f404185f2) (w 0x314e007832a980f 0x3a415c8ea513c1 0xd45bd4c6b912e 0x7bc6894b7b8fca))) (q (q (w 0xaee35d82ba98e3 0x9544b082fd1799 0x151a4b0ce2d0c02 0x1e2628987890b9a) (w 0x2f360cf89ed18a5 0x79a629ce2d1939 0x8bc48e4ca583da 0x123c63582c6923b)) (q (w 0x16ac4ed85ab12c2 0x283461f496182b2 0x30fe0dc800d0176 0x21440fd80611bed) (w 0x1d5c33984bd0bce 0x3aac749821313aa 0x2a0c61f82790342 0x314c09a8cc501d2)))) (q (q (q (w 0x4044b0848f02b2 0x5540a78c2103ea 0x11bc4c04c6b8202 0x227c21a82f70c72) (w 0x1a045d386a504f2 0xcdc383847b0cd2 0x15a454983d10796 0x5640a7813501d2)) (q (w 0x11c4080896102aa 0x31ac32b85a503ea 0x4040aa814f1842 0x16ac3b6463995f6) (w 0x283460f8904913f 0x101a473c0e911ce 0x3ad42548bc71882 0x2ed413b89ed179a))) (q (q (w 0x5540a780e904e6 0x147432b8cd51242 0x25863b683b30936 0x12a42038c1f0811) (w 0x25841428c3f04f2 0x195c1d98a830652 0x18e444f851d0eda 0x3314074847103ea)) (q (w 0xa16080815502b2 0x2c94194c86b0c19 0x1c61f460d81d2 0x9cc662860d0372) (w 0x1c8c62980e9051e 0xa14147863702b2 0x404568810103ea 0xa160b287128203)))))) (q (q (q (q (q (w 0x31c40f78e1712f9 0x16ac6d58c0b056e 0x18362d581c9177a 0x1d8a31bcafb1031) (w 0x3944b6463995d6 0x1b6409b86b690d7 0x120c2168ab892c3 0x120c4ba8d72885b)) (q (w 0x25f64e4888e92db 0xae24389870055 0x336416581ed1cbd 0x114c24249878ece) (w 0x694293890c93db 0x2ae61248186921b 0x2ed60d6852b1959 0x6b429589350a7d))) (q (q (w 0x2f1e7128712977b 0x206a5e6c5270b9d 0x307e0ac815d107a 0x2942610c1370dad) (w 0x29e2528c2db05ea 0x6546cc4a798606 0x3a1c0dd8d58987f 0x310629488511742)) (q (w 0x10fa635c28b1bad 0xc02655c3d10b5e 0x271c5d14a47948e 0xc12659c911080e) (w 0x30fa1c5c6470716 0xf545514cbd8516 0xb7404483829547 0x32fe00582db0022)))) (q (q (q (w 0x248a448c8910e71 0x158a491c5a507a2 0x170c66e849d0d76 0x1bfa3c2c5a50f0a) (w 0x3164101496192c2 0x33c06685de98b3 0x5740b48e329993 0x276c57d860c999f)) (q (w 0x184447460d8b56 0xc0808d3699a3 0x18468e854499a7 0x1b3465d83d119d3) (w 0x3a40ac8c1f0ad2 0x307e29487f91036 0x23640fc82851079 0x15a406581270c0a))) (q (q (w 0x19c08a880707a2 0x14a43fc8c1f0e66 0x73466986570c46 0x40440d86370f6a) (w 0x307e09a860d0006 0xb245e8828b130d 0x36e2145c7670596 0xf442b449878202)) (q (w 0x45409388070196 0x2f4629487f900ce 0x24743898e531a55 0x18843038bd11a46) (w 0x1fe40338a63111e 0x195c31185290de2 0x207c5688733130e 0xc08086370f6a))))) (q (q (q (q (w 0x2bec60f87670516 0x188c0b48bf48c47 0xf44229843e8c6f 0x151419c833d0e62) (w 0x1cec3978caf19fe 0x5740b78be30b4a 0x330c0b481cd1a32 0x169454987071246)) (q (w 0x5a430680030c6e 0x10fe3118afb02ba 0x2fd4234896d0595 0x183621f87670c46) (w 0x12142e3836b134d 0x1ebc38384690906 0x364a31bc5a50f72 0x1ae467f87310722))) (q (q (w 0x34645f1873b0e5e 0x18dc4918cc3039a 0x10fc145800315a2 0x16943118a9315f6) (w 0x15ac2e3428b8c1a 0x18de23484850596 0xa2c48e8b671a41 0x1d9c30685a50c6e)) (q (w 0xa2e57d8623087e 0x2c942478cbd1769 0x2bec145852b0cae 0xc0808bca8517) (w 0x24843da8807110a 0x147459280030202 0x2c944908ccf0516 0x2af221fc28b0a3a)))) (q (q (q (w 0x24cc695819f11a6 0xc080843f0ece 0xecc262849b19aa 0x1aa221fc28b0eda) (w 0x57405d84c58082 0xde4071808b04f2 0xd40c7828d0132 0x82463489330f12)) (q (w 0x300449a84bb18ce 0x10fc11281ad193a 0xecc66a848f0936 0x14743b68657164a) (w 0x3402145cafb0516 0xb7c528428d8492 0x9045fd43b385e2 0x6b4138853f0492))) (q (q (w 0x15941f586a8887f 0xf54584824d01c6 0x188e07189068c1b 0x1aa671d8e3f0e51) (w 0x7f23c4c1450d85 0x1b92483c1f71b76 0x238a48ec7ab028e 0x3744854923829a)) (q (w 0x9e405d8a7e92db 0x29465cb8b94930f 0xdfa531c07502f1 0xff447783a5874a) (w 0x1b41a68447088a 0x2f2e12488b2972f 0x2f4660581d71bc9 0x2bba5cbc011172d))))))) (q (q (q (q (q (q (w 0x9240c24aef860e 0x21f25fac2b9056e 0x2c4c29b4c1f8c62 0x19cc2c58c1e9627) (w 0x307e108847b1626 0x163429b85e310f9 0x1b9a2f1c2110b12 0x11c6f34c9d8f12)) (q (w 0x52c38c4caf8182 0x330e2968382997b 0x333e161858b0a6d 0x1b7a669c0e31501) (w 0x3bc154496d92da 0x25b46da818d0322 0x1bfa1d9c3b312db 0x1cba675c7090282))) (q (q (w 0x1a3a678c7c70282 0x218a67ac74f0282 0x16942b34cf98826 0x33f60a589708acf) (w 0x1bdc35a820f111d 0x8840d282029a03 0x243c3e74d2d8a42 0x28f605d8a3c9a67)) (q (w 0x1ad269bc39d06f9 0x46269cc149028e 0x16a44bb4d41826a 0x3536701870892ef) (w 0x356639b81410f99 0x356e36b814d0e39 0x35ce4cb804f112d 0x27926ccc0cb0501)))) (q (q (q (w 0x18da6cdc34b1706 0x14b44af463782d2 0x26a2042c1ab010a 0x6ae0038b9f07b2) (w 0x9d24d4c00716f5 0x14a42af84b90b7e 0x21c52842759742 0x1441c04a518a5a)) (q (w 0x2e7e1068c6696f7 0x23a65fb88e9001d 0x264233bc24d0ced 0x26464c98015186a) (w 0x264e16d82dd06f9 0x30d616f82db07fd 0x36d413c80d70551 0x6440c68183030e))) (q (q (w 0x126c24e85429b47 0x21f410888da9b73 0x286e7538a1a91b7 0x368c17882db10d1) (w 0x2e82248c1890922 0xc442e48b6f0312 0x371e1e4861a9b77 0x375a6e7c3cb14b1)) (q (w 0x68425b4dd79482 0xb7419f89a69bcb 0x34a61068d289bcf 0x107c41687f50601) (w 0x108461a4e018842 0x38161158d129c07 0x2c3a21ec43d06fd 0x2a3270bc8cd06ca))))) (q (q (q (q (w 0x23845394a8d81ce 0x1b62470c5b30832 0x25a2712c6b70286 0x50c37c496981c2) (w 0x1c544da4e2b8da6 0x6346564e4388aa 0xc342004e4f8306 0x20ec61a8ba29cb7)) (q (w 0x1afc6b087a49747 0xa942d14e5f8f32 0x292451f84c30af6 0x21bc1644e618a3a) (w 0x398e0ae848290df 0x2962734c9a71195 0x2a5a736c42107c6 0x39d610a8e7384fa))) (q (q (w 0x39de41287ed0601 0xb8416f80151709 0x3a0604181329cf7 0x9740644e8381ce) (w 0x1e4a742c109021a 0x7342a2427f84fe 0xc42034e87867a 0x4f435b4e8d806a)) (q (w 0x25942c086be9d1f 0x19942f3888f00c2 0x1cca332c33d0876 0x348e73586f11a46) (w 0x1f3a678ccf10ff1 0x1f22735c8190282 0x16044194e9f8282 0x3a7c3984ea38f46)))) (q (q (q (w 0x39ae73587389d3f 0x1f22752c1390db1 0x8545304b9d973a 0x3a9e030854494c3) (w 0x3a8a755c299196d 0x4e43e24eb38516 0x3ade29085ce9d6b 0xe3c0308c2908f1)) (q (w 0x1bc40a186cc9853 0x8c46244d399a72 0x3aee74f88069d73 0x6b456e8c670765) (w 0x3afe2688af09d7b 0x121a523c939148d 0xf541284ec1876a 0x12cc2958af89d87))) (q (q (w 0x2dc3574af98b46 0x335e14a8cd68d5f 0x3b162cd84a30ac1 0x15842b182991d85) (w 0xa761ca650b3e 0x5a46be4ec780ce 0x3b2e76283fe9d93 0x1ce2128c28b04a1)) (q (w 0x238c25646638cc6 0x3b3e145891a9d9b 0x3b463fb838d101d 0x2e12769c2570591) (w 0x3b564b4840301d2 0x19966fd86651d45 0xc203884101d2 0x291c63e830b0786)))))) (q (q (q (q (q (w 0x199276bc15b0e1e 0x31f400146659082 0xf0c38786651db3 0xc9444e83ff01d2) (w 0x237476b848718aa 0x22c41928ac08ccb 0x112451586649583 0x2374469846108ca)) (q (w 0x38c2332c5a508d2 0x121a332c66508d2 0x3b6e1da8ed782da 0xea186c30d1119) (w 0x223624c81970936 0xecc0bc8069112d 0x11644b48dc515a2 0x3b762f18c1e8767))) (q (q (w 0x1c4c19b871d0e32 0xc56881530e12 0xece1d98dc518fa 0xecc09a8ad11b89) (w 0xece51586650b4a 0xc2c20380e911c9 0x19a276fc7fd155a 0x246c19e85eb0a76)) (q (w 0x1bd2770ce451d46 0x1f346e0828312a6 0x2ab473b8817105a 0x31f420380030616) (w 0x11ac2248ee101d2 0x160437e4ee388da 0x101c06c8b331dcb 0x193423a88430606)))) (q (q (q (w 0x10ec29d86610cd2 0x246c1c6833d028e 0x2b4472289171d46 0xf0c2248ee3026a) (w 0x3b7c236846b148e 0x101c0748dfa9667 0x2ccc4058aad0616 0xecc51586650b4a)) (q (w 0x2cce67587128767 0x198a675c3b31c61 0x2adc73b4663822a 0x19a473385eb01ba) (w 0x3a6477086630cba 0x11ac52383c3110a 0x2ade22485a508da 0x4e41858a9b0de1))) (q (q (w 0x246c3e58733155a 0x50448b4e77902e 0xc2c20380dd11f2 0x39dc6ac86a9155a) (w 0x33ac1d98665156e 0x14ac75e4ceb9456 0x333c10682110006 0x37ec31889491612)) (q (w 0xe342f586730cda 0x1f24403880f1d3e 0x28ac67587f71026 0xece22486650766) (w 0x422332c227076d 0xeca584c0c101aa 0x10e423743b39346 0x11be057848d06da))))) (q (q (q (q (w 0x1cea554c2f71551 0x22da675c72f071a 0x389438448b781d6 0x3a7e26488d29cef) (w 0x3af62b6859b1aa2 0x3b2c76fc3e3174d 0xecc75e856d1d97 0x13245564ee18b4a)) (q (w 0x15b42cd8d511dc2 0x32743e543b38766 0x31b40014c9d9a72 0x158c1ea82509dc3) (w 0x234c0ce84991272 0xffc2558ed484a3 0x195c2d282ab1dbe 0xecc15582511c62))) (q (q (w 0x3a415345638b4a 0x389c0ae8ac1025a 0x2aa471882fb05ee 0x16941d98a2b0ac6) (w 0xb3c711894c8ac7 0x101c6258ab7026a 0x170c24e8aad0616 0x11a414586011622)) (q (w 0x16941d98a2b0ac6 0xb3e1d9828b1bf6 0x158e09680d9054d 0x25361d9828b1b89) (w 0x2fb255bc14f0ac5 0x391419e8c7d1d8e 0x19347678eb311f2 0x3a646fd86630cc2)))) (q (q (q (w 0xf0c2aa8ab7150a 0x16941d98449148e 0x11b423485750ae6 0xb3c24f894d155a) (w 0xc02167c3b30516 0x11842328251093e 0x31544dd856284a3 0x11845e6815d090e)) (q (w 0xb3c73f825105f6 0x158e2d282ab0766 0x2a9420380371735 0x15ce291848d0616) (w 0x38c22bac16f1d81 0x158e167846f0ac6 0x6740cb849f0f09 0x19842b983008cc3))) (q (q (w 0x31b42b1846d08d6 0xb3e1d9828b059e 0x45c5f685d7153d 0x1c7c39c833d1856) (w 0x158e1c6866305ae 0x128c18083e307fd 0x3b0c35e836d0992 0xb3c2b68d510b36)) (q (w 0xb3e15585a50766 0x12e21d9c41f11a5 0xc9c542820d1b2a 0x211455689450666) (w 0x14740e6833d111a 0x175e0018ea311ca 0x1c4c330c8dd0765 0x30e2331c5a5059e)))))))) (q (q (q (q (q (q (q (w 0x122444b86b70cee 0xcf40e684e51852 0x19de23b86690d02 0x327c33b813512e1) (w 0x1c3c63e80030e2e 0x102c22486631b8a 0x19841f48aa9086a 0x198423782cf0b4a)) (q (w 0x11be38882cf0b4a 0x16461c8cbb0a89 0x73444287f9112e 0x183432780030422) (w 0x169440c8d1d1236 0x215c19983270b82 0x205c3e5881b155a 0x11b42348a2b059e))) (q (q (w 0x5fc272466188de 0x45c32085d50302 0x2a7c16980230c86 0x19a449286811086) (w 0xcf41c689fb08ea 0x8e75188e51c8a 0x193c23b8dbf0005 0x200437681470506)) (q (w 0x240a08bc7c7100a 0x210419b8475055a 0x112444b80591872 0x4542b18864855b) (w 0x11dc33489250cba 0xab622482ad1c7e 0x27ec02c889717dd 0xab43e787d1067a)))) (q (q (q (w 0x183408b864f0006 0xc6419983270046 0x16942a68449086a 0x356208bc3e90816) (w 0xcf44648135025a 0x24e441083c307f2 0x112408b88570ffa 0x28ac167840b0b4a)) (q (w 0x1984237846d08d2 0xfa42e08434822f 0x215c24e80ae855b 0x11a41678117055a) (w 0x37ea057c46f08da 0xa0c6e080030c9e 0xccc1938b9d0dde 0x201c4078aad10ae))) (q (q (w 0x202c3fb88130f92 0x11bc234846d015e 0x2be16784491456 0x94208bcb310585) (w 0xaac2d28ecf083e 0x175a128c0af059e 0x11bc1678eb70516 0x8a156c5a5015e)) (q (w 0xc64156828b0a9a 0x112423788dd155a 0x2bc167840b0b4a 0x37ea011c9a304a2) (w 0x8e01180af0516 0x10841f485a5174d 0x2be011856d059e 0x169405788dd1559))))) (q (q (q (q (w 0x8e1678023084a 0x1cb2057c22f1891 0x1f7473d8cc5022a 0x8e2d282ab0046) (w 0x9463848ea50dfd 0x3a9a156c0230e0d 0x354c62742cf8722 0x11be06d83528633)) (q (w 0x1d3a038c1af00e1 0x2bac0978b8700de 0x158e211848688eb 0x2d822eac14f16e1) (w 0x69c36445d7867a 0x6bc25d460d8a56 0x2afa0d7c52b062e 0x276c62146418a56))) (q (q (w 0x198e06882808cc3 0x343a33bcbe303f1 0xf8c1f7874113ce 0x1d060118dd48d93) (w 0x121a2b9c5c10ae5 0x21961da878582b6 0x17c442c21510a5 0xccc6f281f6911b)) (q (w 0x155c3148a4710b2 0x228c67b81170ab2 0xadc0a681cb192e 0xc2c4a98b710572) (w 0x3702464cc7d0006 0x20dc39f82111be2 0x2d0446489190b02 0x11ac23684491b86)))) (q (q (q (w 0x371446e8aad08d2 0x16943a08c7d0006 0xe342f18e9c9207 0x1db446487a50e4a) (w 0x1ea43ce87a3067a 0xc481879b0f32 0x11a4235846d18fa 0x16943a088dd155a)) (q (w 0x31b42b948c99b8a 0x169446e8aad1192 0x50439f45739b8a 0x50439248c9903e) (w 0x23242c089038f3a 0x16942b9813516e2 0x245c6e284690e82 0x312c3008c988ae7))) (q (q (w 0xccc4ce84b69233 0x15642b4831901da 0x246444082b70aae 0x1db418584690cae) (w 0x101c0f686608633 0x109c5f382cb115e 0xc2c18c81611402 0x371446e8aad0baa)) (q (w 0x148c3a085a50ae6 0x8c470243198cae 0xcce2108ebc8463 0x155e0968a630265) (w 0x1d045d383e90d91 0x169418c83330ada 0x15642148eca8ab3 0xc642b685a50666)))))) (q (q (q (q (q (w 0xa646388c0a8667 0xdb456c88fd13ce 0x16941998cf711ba 0xcce18c856d0e82) (w 0x2b642cd84cf1639 0x33722acc56d11ba 0xc3c28784ed1686 0x15b423684d30ab2)) (q (w 0xccc35e88dd155a 0xc3e2d287410632 0x11e41858a9b1239 0xc661c6853b0cd2) (w 0x24741418dc11db1 0x1ef418c84270dca 0x1ed43d587c10eda 0x11a455687bb067a))) (q (q (w 0x1ee43d987b1055a 0xc3c01185a50892 0x1f1c429872e8633 0xc64649830e8667) (w 0xc66187828b1346 0x2ab456c84c90b35 0xc642b682ad08da 0xc3c4ed80230f72)) (q (w 0x16043a342ad8b4a 0x2c008801513d6 0x15b43fa82e105be 0xb8416f87af0ac2) (w 0x8e2d28023055a 0x20e2156ce8f0dfd 0x1ea2187c5810b06 0xc6618787a70afe)))) (q (q (q (w 0x134e59f8cdb158d 0x9e460c80e30309 0x14ee39188348a1f 0x39c22acc2991495) (w 0x4dc3614569848a 0x19861128a7c8ae7 0x1b2614f82991801 0x29923a0c33d0f45)) (q (w 0x49a48ec28f17d6 0x84c4be494d80be 0x14a441a878d1062 0x24428e852b0a46) (w 0x25f64ab853692e3 0x20c24cec1650e35 0x6844ddc4db1876 0x276e0fc8535097a))) (q (q (w 0x1b44f3cad91b75 0x27ae4cc88cd073e 0x1c6c09b8ae70df5 0x1a641338609024e) (w 0x20d4109853716ea 0x6cc25c84bd0986 0x317418885290f1a 0x266402c88cd070a)) (q (w 0xc3c13089eb0daa 0x26a225cc8290fe2 0x2f742e749a98062 0xdc1c084bb06c6) (w 0xc4429481ab0062 0x2dbc5d049fb800a 0xcfc1a58ad9091e 0x291e18887f11052))))) (q (q (q (q (w 0x27ee187800513f6 0x317436a80d11109 0x123c5cd8b5d00f2 0x1640a3827d106a) (w 0x15f437d8b0b0682 0x10a456c881d1aee 0x1fc441484210836 0x9841888529061e)) (q (w 0x122c270488593f6 0x2eec54b448b841a 0x214425e8b9b0916 0x292441a8811091e) (w 0x1dc41c2830f1d5e 0x27ec3f88dbb069e 0xc444428a7705fa 0x1c6a245c2610a52))) (q (q (w 0x26cc24581350236 0xf9c1878c951052 0x221452c831114ee 0x4d41068e728917) (w 0x36447d82070df6 0x1dc41c2848b0e7a 0x3abc17e8a49106a 0x14c203830f14ee)) (q (w 0x14a41888b9b00a2 0xd3c2478851097a 0x27ec3f888851b76 0x22146dd834d04c2) (w 0x291a103c9fb0fe2 0x30cc62f448b869a 0xd042478b9b1742 0x36ec20d8ad91aee)))) (q (q (q (w 0x14a43f888290d2a 0x156447444e18622 0x2b641808b9b0c82 0xd3c1a18051091e) (w 0x1f4c2458c9509c2 0x1fc441489fb040e 0x9841888529061e 0x169c6428ad8840f)) (q (w 0x1fc441484b914f6 0x13c03e88cd061e 0x2d3c5d2848f1332 0x1429482070622) (w 0x3b4506448b84c2 0x12e620d842907b2 0xf045e7827b0865 0xbf452480cb01da))) (q (q (w 0x12e453b8eaf080e 0x317436a848b0fa6 0x2d3c03e806d0f1a 0xc442948005001a) (w 0x9841038999119a 0x36ea219c30f192a 0x28140fd448b9d1a 0x21c3c682131626)) (q (w 0x179c30488a10e7a 0x1b540a2888b0ce6 0x34dc37d839f106a 0x106c2148ad9103a) (w 0x1fc4414840b0842 0xe141888529061e 0x81c4cc8059119a 0x4fc0d0893c8973))))))) (q (q (q (q (q (q (w 0x20d440e89f10426 0x34dc30d89f51b36 0x2e9462e83c9091e 0x1f421986d50f1a) (w 0x122c06589eb169e 0x29642e484071d1a 0x23344cc80590972 0x20a42948311040e)) (q (w 0x81e130830f0fe2 0x10ce1088df310f9 0x10ca25cc9b7061d 0x10ce03382111be2) (w 0x99c34c86090501 0x33941098b750a6e 0x81c40180670daa 0xe34243881c84cf))) (q (q (w 0x58438d44e1870a 0x36452f44b98972 0x1824492894d0e7a 0x2a5c34c869104ca) (w 0x1b5467282151ac2 0x12e43e982071006 0x10a46ee8835026a 0x57c38d4559861e)) (q (w 0x10a42d184bd0ab2 0x24fc1804559861e 0x101c201830b0792 0x1fc441481151022) (w 0x300a442c30f0852 0x1efc0e882b3178a 0xc3c2148261110a 0x1c6c130814b18ba)))) (q (q (q (w 0xa6c07f81031c26 0x98458d88290ab2 0x1942081c30f0852 0xe3c10783751b5e) (w 0x1b544e4881d0606 0x3640a98157080e 0xc3c21482071006 0x156609a84b90fa6)) (q (w 0x37d22f4c5e90585 0x384c28588c5041a 0x349412f827b091e 0x10cc41a8a491bba) (w 0x1e342ac8c5d00ce 0x9844148b1b0206 0xc3c21482071006 0x40e09a84b90fa6))) (q (q (w 0x32ca25cca7906e9 0x114c562450b87c6 0x120c24388d30ab3 0x1c6a442c7f11052) (w 0xc3c2148ac708be 0x23a62d58c7c9117 0x20a44458aad0e35 0x123c692488b8fe2)) (q (w 0x23142e3821b0b4e 0x15dc70983010a2e 0x1fc44148a490af2 0x1c6a4d9c261061e) (w 0x40e4458103023e 0x20a4269c45509a5 0x211c1ba488b8fe2 0x2924631864d07ca))))) (q (q (q (q (w 0x22344a688350c0a 0x59c1c286d500be 0x20a444584830902 0x34410388030fe2) (w 0x40c37d813904fa 0x211e38d830f0842 0xc044dbc5771491 0x23142a4836b15b2)) (q (w 0x1474261820d076e 0x2f3c41a88530daa 0x1fc4414843300ce 0x3441038803061e) (w 0x40c37d813904fa 0x1c6c04c811e93f7 0xa9427681a7040a 0xfbc730857b091e))) (q (q (w 0x2b641808a491bba 0x89c462854906d6 0x1fc441484c30cca 0x14ac08182c1061e) (w 0x98462e89fb0006 0x2f4090871a840b 0x11ec33985fd01ee 0x1fc4414840b108a)) (q (w 0x1bec09c827d01a2 0x103c67c40bd8206 0x103c209863e87df 0x194055895a8ccb) (w 0x18242fe88a101ee 0x196068847b0ce6 0x211c40e876f07dd 0x209c3f781030df6)))) (q (q (q (w 0x2a7c1af8a168157 0x19a433689251292 0x28bc54f435f871a 0xd7c2f5835d06c2) (w 0xe34323867f0982 0x20d43b781390bc2 0x40c37d8847103a 0x209c2c082071006)) (q (w 0x211c40e84130156 0xe3403281030df6 0x1fbc4138205106a 0x9f410388030ede) (w 0x207408186fb0272 0x1961308c5d108e 0x1834055c25f0549 0x2f41818a491bba))) (q (q (w 0x130c326854906ea 0x214c41a8605041a 0x3a5c02f888d129a 0xc29580650daa) (w 0x4e4423881d13f6 0x200c18782c104fa 0x98462e80d1040e 0xc3a032c1030df6)) (q (w 0x1c404f40bd8e46 0x19c001852b17e2 0x1f4a038c6d500b2 0x20fa04fc065133a) (w 0x36842608a1709b6 0xb3447586c8840b 0x814001852b17e2 0x1a2c32183050052)))))) (q (q (q (q (q (w 0x104c31e860b0cfa 0x17ac23d835d081e 0x1934334837506e6 0x4ec30285ff1292) (w 0x1384038881d1142 0x20a453d809f110a 0x160418787ef104e 0x1bec06882071006)) (q (w 0x1f4c05e88350206 0x1b541308c5d00ca 0x69c4ce80708053 0xc2958bf10412) (w 0x1824450828100b2 0x4ec1c6847b0ce6 0xa42058421103a 0x81c401830f0daa))) (q (q (w 0x20d408186fb01a2 0x317403287d3017a 0x17b402b402984c2 0x103c209835d0c7e) (w 0x209c40e847b0bd6 0x15e1c886fb0fde 0x27d4076848f035d 0xffc2038bad0172)) (q (w 0x15c29584210b9e 0x17fc3348091061e 0x19341ba830306e6 0x34409b81270c0a) (w 0xe4402f81030df6 0x1f4c05e88350052 0x200c1308c5d00ca 0x276c6a54057840e)))) (q (q (q (w 0x15c3c6821304ce 0x19341ba83730606 0x49c302894911b2 0x24402f8391026e) (w 0x1f4c05e88350052 0x344103880300ca 0x40c37d826118ba 0x15e0a6871a8053)) (q (w 0x196014812f0052 0x174c25e8e750fa5 0x30ac181871b0966 0x123c41885a91022) (w 0xc2958c6d18fa 0xe3403286d51392 0x40c37d82071006 0x29da038c0590052))) (q (q (w 0x234c1818481146e 0x20c44088c911856 0x1fc44148c6d0b52 0xc63e84211006) (w 0x200c048839100c2 0x1c440e852f040e 0x56c4424091861e 0x108404886d5013f)) (q (w 0xa41878071103a 0x24602b812e80e3 0x19636a805900c9 0x29843e985d30e35) (w 0x1c4328863100ca 0xa408186fb00b2 0x204474387be80cb 0x1e346728a9d1816))))) (q (q (q (q (w 0x384c4758b6703da 0x20c4588829f041a 0x1c6c7558afb196e 0x81c40182611052) (w 0x1c618780650052 0xa4038814f0e35 0x1b5403a809080e3 0xa45d98a610006)) (q (w 0x40c37d80710fa6 0x7c05f80f48123 0x17dc31983050002 0x209c1ae866511ee) (w 0x1bec209840f0fde 0xc0c20380cb0206 0x9f423d85eb0816 0x40c37d80710fa6))) (q (q (w 0x18bc45e862b0bf6 0x18a4492837306ea 0x19410388030122 0x358425e8af88003) (w 0x2e434a89d30daa 0x11641ff8407091e 0x440e842115c6 0x200c18783750606)) (q (w 0x1f4c0328029040e 0x2524314892500e2 0x1e12000c0910c5a 0x33941c6881d0842) (w 0x27a00fc803070a 0x27e014830f0842 0xdd42cd83031605 0x18a454b8925097a)))) (q (q (q (w 0x27c36a8a61042a 0x9f403288030842 0x40c37d80710fa6 0x81c014801f0002) (w 0x2b7c53b4071861e 0xdd423d83030816 0x18a43178925117a 0x7c00080651006)) (q (w 0x207418782070052 0x104c281409f80e2 0x17ac23d833d0896 0x22f425e8373142e) (w 0x18bc04f89251292 0x1fbc04886290c5a 0x40c37d80651006 0xa400f80011022))) (q (q (w 0x1c440e830f040e 0x108444584828003 0x51c40e801f8e36 0x4d400f4065826a) (w 0x384a00fc30f0002 0x1c6c7558e651ca6 0x7c40e81450daa 0x20a400080650fa6)) (q (w 0x40c37d8261061e 0xc3c29d80018052 0x284c2888d74803f 0x26ca032c40b15b2) (w 0xc0c0328a490b76 0x2044542878b067a 0x2bec2d4848f1062 0x81c40187f11052))))))))) (q (q (q (q (q (q (q (q (w 0x173c00f87d3028e 0xc3c00088350a3a 0x192038c1030df6 0x1e2c51f833d0606) (w 0x16a424788311022 0x200c3f8882915f6 0x7c3e98147040e 0x441a851d0b9e)) (q (w 0x1c408186fb061e 0x19645f847a803f 0x15dc15281bd1849 0x29246ee825f0e46) (w 0x130c00f881d0842 0x40c00088350a3a 0x1fc44148261061e 0x7e1d68e0e8003))) (q (q (w 0x1c613d84bd152d 0x1c6a048ce6d0c35 0x178431d409f82ce 0x2f6000876f104e) (w 0x38c5e240bf8b0e 0x319c10186950a1e 0x3d600087a70fe2 0x40e1448baf0b3d)) (q (w 0xa5454b81430df5 0x85400087a704f6 0x1e344e48b74840b 0x81413b8b910342) (w 0x1b5400087a7042a 0x27240fd420599ca 0x1e9c0d081ad0f1a 0xc0c4dd42078002)))) (q (q (q (w 0x27240fc837506e6 0x14d425e82071006 0x216449289491ac2 0x339440186290c5a) (w 0x1c6a133c6d5042a 0x123c25d429f82a2 0x3a414f812c859b 0x3b3214fc0010f4e)) (q (w 0x18540fd430f82b6 0x18a406680cf10b2 0x17410782c3179e 0x2434247435f827a) (w 0x26bc66f81bd1482 0x6b42958b9104f2 0x24bc02c885287df 0x1a5463381dd041a))) (q (q (w 0xfbc06580eb01c6 0xd7c001852b035a 0x1fbc41486fb0506 0x1f4c09e88390ede) (w 0x43d380bf0516 0x1c6a1afc29f0e7a 0x3a4c1af83ef82c6 0x26bc62c44e1817e)) (q (w 0xc29f81ad15f6 0x25c4161894f041a 0x18142ff88d90c52 0xa7c39e813d0fe2) (w 0x1f4c37d82830f7e 0x20e400087a70516 0x22c6d3453b817e 0x1c0068a0d0552))))) (q (q (q (q (w 0x9e453f898704ae 0x16ee29581ad1722 0x261c2d9800d16ed 0x223c0d0883114fe) (w 0x2044314885903f6 0x1741078115129e 0x4f441485bb0f1a 0xa0c3df829f0e7a)) (q (w 0x1e9c14587d30df6 0x2fc74988390002 0x20441a689988b77 0x45434a880300b2) (w 0x3ac071894d024e 0x14ec2dd85ed8196 0x4f427087bf07de 0x2fc14587d31d26))) (q (q (w 0xa7c39e80010f4e 0x120c285840287df 0x1efa270c0dd0846 0xd7c29d85bb0bda) (w 0xa2c3e98e93027a 0x1cf400087a7017e 0x20a41f784e1053e 0x13821afc0010f4e)) (q (w 0x43d3835f02da 0x357441a416d9052 0x19c4a8820d0422 0xc4425884a91006) (w 0xa7c39e813906be 0x20e414587d30506 0x2fc0d6878d0342 0x22521f7c0010f4e)))) (q (q (q (w 0x16403388030a52 0x142e036838089c3 0x20d41dc809f0055 0x13844a8820d0422) (w 0x6b40d4878d07de 0x1cf409c835f0342 0x5b437d8283053e 0x43d3828b0fa6)) (q (w 0x2af2015c0bf1072 0x20a438d81671116 0x121204fc35f0fe2 0x1c6c1af81671116) (w 0x14ee25c812687df 0x3d22ddc5ff124a 0x18a443e80030a56 0x10644018e8d0b76))) (q (q (w 0xe1462a83a90136 0x16404f883507de 0x4e41af87f11052 0x1bec141829f0e7a) (w 0x1e9c14587d302da 0xac05f88390002 0xc29582088137 0x18a4161887d041a)) (q (w 0xea420c88030b76 0xfbc41a838518aa 0xd7c3f88829013e 0xa0c14f873d0272) (w 0xa2c3e9816d0df6 0x2fc41c80010f4e 0x200a04fc09b0056 0x3d603384e10622)))))) (q (q (q (q (q (w 0x3a2c75082430a1d 0xfcc24785d903c2 0x8241138219195a 0xc295821f125e) (w 0xac04d809f01ea 0x2fc00087a70fe2 0xae1af829f0e7a 0x164033892b1005)) (q (w 0xa544fe80a28137 0x100c20383e50b3e 0x28a04fc0010f4e 0x27c06e80eb1532) (w 0x1fc44148ad90602 0x152426780010f4e 0xb412d8cd6813f 0x2fe14481030b3e))) (q (q (w 0x10a454c802d1a0d 0x28c1f98289017e 0x43d3809f0a2a 0x152426884cf0a8e) (w 0x27e0718940805b 0x1e9c08082110fa5 0x28e015881d0002 0x14d205fcd6b0571)) (q (w 0x19a4348847906c2 0x2b406940f58726 0x34e09381fb004a 0x3bc20b85850cb1) (w 0x22620b6c5870002 0x5ce189830702e6 0x2b5a10fc0eb165d 0x200c02c829f9052)))) (q (q (q (w 0x2e5a189c73d00ce 0x4541afc8110b52 0x200c02e86d51052 0x14c4f543ef80ce) (w 0x204220bc7f11052 0x11e422682b90b6e 0x20741c98697117a 0x25fc41844e18056)) (q (w 0x105c27085350a02 0x105e015881d0726 0x2dcc44c83fd0749 0x1c6c40885b7069a) (w 0x105c47b85d10226 0x38c34a83ef0f7e 0x1fbc41388290626 0x4043e981410ede))) (q (q (w 0x18c02c802b103a 0x200c10f805d0daa 0x43d3873d00ce 0x209c07a88628227) (w 0xac40e876f0fde 0x13041c98cec81eb 0xb0c33d88f70c5a 0x33406780f10ba2)) (q (w 0x3d42ff8113024e 0x209c2c3816d0df6 0x504205876f0fde 0x43d381010fa6) (w 0x3d6015881d0e7a 0x1bec40180dd1d61 0x20e42f18415071a 0x1f4c0a0840b01ea))))) (q (q (q (q (w 0x1cf400087a70202 0x17e207ac02b103a 0xddc06985bb06b6 0xc0c188880300ce) (w 0x101c2ff8859124a 0x1bec16180dd0c52 0x209c41c84150b1a 0x1f4c0a0840b0fde)) (q (w 0x1cf400087a70202 0x29aa069c02b103a 0x44e2d1859f099e 0x113421d835b08f1) (w 0x19c1c385ba82db 0xf2418083071006 0x197445e816d1022 0x9ec16186290c5e))) (q (q (w 0x1fc441483590226 0x1e9c08087d30282 0x101c015881d0002 0xdd20b6c4030786) (w 0x209c2f0431380ce 0x1cf40b6863f0ede 0x3d441a80d30816 0xb20b6c8270fde)) (q (w 0x8b4401851f0756 0xfcc36a805900ce 0x9ec1448bcf10a6 0x1e9c08087d30282) (w 0x32c015881d0002 0x3afc39e816d1bba 0x3d441a80d30816 0x11e2016c0010f4e)))) (q (q (q (w 0xfca069c387089a 0xc139825b18ca 0xa3c015881d0202 0x167207ac0010f4e) (w 0x272c12d81351ba2 0x9c41068bf118d2 0x20a40d6853f087e 0x207408080030fe2)) (q (w 0x1e9c3e9828f0056 0xb1a0b6c40b0002 0x40400180e317f2 0x1e9c147802b103a) (w 0x69407a422d8002 0x2074080800304ee 0x43d3828f0056 0x43d38a65045a))) (q (q (w 0x3d40d6810281eb 0xac40e81010006 0x5b400087a70fa6 0x1e9c14587d281eb) (w 0x3d607a816d8002 0x5b20d2c1d50405 0x3d441a822514fa 0x1e9c3e981010006)) (q (w 0x3d6015881d0002 0x1fc4000853f0f4d 0x896071869482db 0x19a404a80f308f5) (w 0x17fc10a888d0be2 0x1b5474b88030c0a 0x164035807f024e 0x8b607a802b103a))))))) (q (q (q (q (q (q (w 0x2fb21adc93f0e35 0x80444b43939262 0x3a400087a704ee 0x5b60b680010f4e) (w 0x8921d2c3fb0b45 0x43d3822581d6 0x37741fd864e87df 0xfec08144178986)) (q (w 0x6e424784bb087f 0x8b449781dd03c2 0x6b41388417106a 0x3d439e81410a56) (w 0x1bec006802b103a 0x5b406583ef01ba 0x1e9c5c880010f4e 0x2b64201416d8002))) (q (q (w 0x9a44c387f11052 0x43d3816d04d6 0xa240dc80b306b6 0x8b600087a702da) (w 0x43d3822504f1 0x43d3822d035a 0xa4c14483f30c22 0x8b600087a702da)) (q (w 0x1ac0bb8e6f0e35 0xa2407a82c10056 0x43d3816d052a 0x1e9a134c07b001a) (w 0x74c1348001125e 0xa4c14483f3045a 0x5b600087a702da 0x214a0e9c1bd187d)))) (q (q (q (w 0x1cf435486fb0506 0x2e4468480cb01ba 0x3d4160802b103a 0x83449780591072) (w 0x5b40d6852b0406 0x214a116c0010f4e 0x3a406e873d0d52 0x207400087a70196)) (q (w 0x9a607a82c10056 0x18bc2c488bd08f5 0x5241cc82c3152e 0x86c10c88350daa) (w 0x9e40de825707e6 0x834116827b04d2 0x2074497820300b2 0x14ac41c80f50056))) (q (q (w 0x43d3816d035a 0x1c6c5568120845b 0x29fc24780b3154a 0x2aba134c1d103aa) (w 0x193c38d84ed0616 0x29040e2848f09e6 0x14ac11687f11052 0x43d381ad04ee)) (q (w 0xd6c13483f286b7 0x8b429587f11052 0x6b413b827904ae 0x1b52134c0010f4e) (w 0x2ed4401805f044e 0x8344cc828310a6 0x1bec35481d3091e 0x78463380530e7a))))) (q (q (q (q (w 0x3a406e804f03ba 0x8b413480cb044a 0x5b441c852b035a 0xac40e80010f4e) (w 0x49a0b6c0f50582 0x8b602e81dd9b16 0x9a61448baf1a35 0x51c39e80d70df5)) (q (w 0x207400087a70282 0x1cf206bc0f50056 0xd6e00087a701d2 0x2074209840f0059) (w 0xfbe0b6878d0056 0x1fbc4148b3d06bd 0x1dbc413860f0ede 0x19c4018063044a))) (q (q (w 0x43d3816d0f1a 0x28c1f7435f86b6 0xe141d5847b106a 0x1b429483110702) (w 0x5b43c6802b103a 0x37437d8225024a 0x17fc33480010f4e 0x35c065835f024e)) (q (w 0x103c177422586b6 0xd7420a841305df 0x105e1b9847b08f2 0x183a177c41505dd) (w 0x3772267c8270ede 0xa0c41c897707f2 0x204438d80f704f6 0x133c31e844b07be)))) (q (q (q (w 0xe1c41a82ef08ee 0x200c20b838d0712 0x20743f78827044a 0x37437d80f50056) (w 0x180c2fd80010f4e 0x17fc33486050c9a 0x35c065835f024e 0x2bbc40840f786b6)) (q (w 0x18fc30f83db0896 0xe1474b83970a3e 0x1bec1f7847b08ee 0x1fc441480eb01ba) (w 0x207400087a70fde 0x1dbc2f081250056 0x19a441380f5041e 0x1b5402e81270bfe))) (q (q (w 0x32c0b6878d01ee 0x72112c35b01ae 0x209c4ea839907de 0x8b4092802b103a) (w 0x17c407a820f127a 0x49c2ff86690c0a 0x1e3407b86d500ba 0xd6c06b80cb02da)) (q (w 0xe54016847a803b 0x20d411282e905da 0x49c2ff8669003a 0x3dc36a820f00ba) (w 0x32c06b835b024a 0x1e3407a802b103a 0x6c4ad401d82da 0x1740938095015a)))))) (q (q (q (q (q (w 0x2b4012895a8037 0x18242f3812703f6 0x16dc0b9838081af 0x1efc05488110e36) (w 0x183c08885d1167a 0x200c28f83ab0bb6 0x35c02c806300ce 0xb0c13d801b0daa)) (q (w 0x1dbc3f788271052 0x1e3407a80010f4e 0x17d4304863102da 0xac40e847b0ce6) (w 0x1b44fc86948037 0x5b43c6805900e6 0x2b5c00087a7003a 0x83c36a801d1052))) (q (q (w 0x2a607a816d0f1a 0xdea07bc01d053d 0x147c1e98623128a 0x8961e98a0c82e7) (w 0x45434a81731021 0x1efc07b807300da 0x1e9c3f883ab0152 0x1b54106801d0002)) (q (w 0x3d40b6878d041e 0x2b4013895a8153 0x2a440182810626 0x179c30489250036) (w 0x209c23d86730cd2 0xac40e876f0fde 0x27fa00dc16d0f1a 0xf6c43141738a3a)))) (q (q (q (w 0x151c1db85110602 0x1fc4414851d045b 0xe143b787ef104e 0x200c1c383891d2e) (w 0x834015881d0036 0x1fc4414822c853f 0x8343b787ef104e 0x16a4547422d8a3a)) (q (w 0x112c15f881109c6 0xac40e85e10c7e 0x1dbc0b6878d0892 0x1e3403388270fde) (w 0x13fc283883102da 0x2b401285de85db 0x17fc42c828103f6 0xe24176402580ce))) (q (q (w 0x207400d8803070e 0x154a176c29f0056 0x151c1398db10486 0x171c2e585cd0b56) (w 0x20a4161827b05df 0x7407a80010f4e 0x11cc408435b8892 0x18a4012863f0896)) (q (w 0x209c22482ed06b6 0x3a5c1c2876f0fde 0xe1c1c4816d0f1a 0xac40e801b1006) (w 0x35c33942ed853e 0x19c14f82ed08ee 0x1dbc3f788271006 0x5b43c6802b103a))))) (q (q (q (q (w 0x1efc5c08810853f 0x176c3078111167a 0x179c05480d700c6 0x1fbc41384770ce6) (w 0x1e34015881d0ede 0x2a614f851f02da 0x141c288848f1a9d 0x296c68d8ddd07d6)) (q (w 0xb0c13d87f11052 0xbbc30f42ed81ea 0x215c1b3833f0356 0xc4414184070df6) (w 0x20a41768839119a 0x5b400087a70fe2 0x147c00d8385003a 0x1cf40548449053e))) (q (q (w 0x2a607a82c304f6 0x2bf42478a4307e5 0x296c26185070a26 0x13c456a830085db) (w 0xf845d08683091e 0x7e420381a10396 0x2834466831103f6 0x1e343f888290136)) (q (w 0x216428f801d02da 0x6c1c280a90c52 0xcd204dc73d053e 0x1a5400e82251b06) (w 0x3dc36a806d00e6 0xa7c04d820d041e 0x1e3407a801b070a 0x3ac200dc73d02da)))) (q (q (q (w 0x26e00d840b003a 0x147400082ed0f4d 0x1044206802c8153 0xac40e80a91072) (w 0x112016c16d0f1a 0x1160d484c70522 0xc043df83c91a5d 0xa1c2a385111a0a)) (q (w 0x1cf43f8882907e6 0x101c18584030a3a 0x1bec022840b003a 0x20740b98839082a) (w 0x1e3410786d50056 0xb410680f502da 0x36b400087a70036 0x6c28e802d041a))) (q (q (w 0xc4c06b8650805b 0x1fbc41384070606 0x19c205801d0ede 0x11639e816d0f1a) (w 0x204430780d30c79 0x100c2dd83c90cd2 0x209c4db88390822 0xac40e876f0fde)) (q (w 0x1cf4033840b003a 0x83c36a83b107b6 0x26c4018385008a 0x3d40b6878d0036) (w 0x6e41487f1005a 0xec41ec800d1209 0x1fc441482ed136e 0x248400e840302da)))))))) (q (q (q (q (q (w 0x1e9c3b685ab0a3a 0x52c38d402d8002 0xb441c84150df6 0xac40e840b025a) (w 0x3a5a016c01b003a 0xcf4509871b029a 0xc4441888111006 0x243c490812d0606)) (q (w 0x74015881d080e 0x26e00d851d005a 0x2a652d81f102e5 0x3a1a032c065129d) (w 0xec441888111392 0xbb44878921070a 0x43d387f11052 0x200c28e816d0f1a))) (q (q (w 0x1db444d8b0b041a 0x20a42618ad90836 0x364a069c09b0fe2 0x239c4018e971392) (w 0x1c6c568814d0296 0x1e9c015881d1052 0x5b43c681cd0002 0xe1c11640f78f7e)) (q (w 0xcf450983850712 0x283420488030606 0x1b5400e802b103a 0x123c54280f7041e) (w 0x20c428e89211022 0xb43df80d3121e 0x3d40b6878d0036 0x4b40a98434805b)))) (q (q (q (w 0x83c36a802d07c2 0x20c44088a8501ee 0x34c4878921091e 0x1e3407a802b0f7e) (w 0x147404d801d02da 0x534096401b8036 0x6e44f801a805b 0xba404dc1cd107d)) (q (w 0x255c0d187bf0d12 0xb0c13d8d050316 0x1e0c33986310bce 0x209c41489d50eae) (w 0x207400087a70ede 0x28c00e80f50056 0x5b43c6801b106a 0x3de2058eb081a7))) (q (q (w 0x52e2c3801d01a6 0x13fc2f381f30345 0x54e4ea87830ce6 0x1dbc413814b01ee) (w 0x74015881d0002 0x1b543c688350146 0x6c07a82c10476 0x1a444be40f782da)) (q (w 0x814103832110b2 0x43d3876f04ee 0x99c161827b003a 0xe6476e883901ee) (w 0x28c015881d0daa 0x5b43c6801b106a 0x54c06940f781ea 0x8ec1cc8edd01ee))))) (q (q (q (q (w 0x43b788270daa 0x3d4160802b103a 0x1e3400d88350146 0x6844a840d382da) (w 0x1bec341828301ef 0x2c3442b83e10602 0xc44758848f00b2 0x200c6208ad7141a)) (q (w 0x161c60f8385071a 0x20743f88829017a 0x28c00e80f50056 0x5b43c6801b106a) (w 0x7402b812c817b 0x1e34051804501a6 0x20741c680bd02da 0x6e00d88350056))) (q (q (w 0x102c00d8eb11005 0x376a00dc01d017a 0x1c6a00ec6310bce 0x51c39e86fb19fa) (w 0x207407a801b0282 0x600087a70056 0x49a00dc8550515 0x1434677402b8c12)) (q (w 0x96408280c6808b 0xadc090811f07da 0x53408f4057801a 0x2f61c689288147) (w 0x19b44a4897b1465 0x4b2069c38d08f6 0xd0402240f582aa 0xc9c4f240458b4e)))) (w 0x105865a 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1982578),(1,1425454),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(13,127557845917879),(14,1072111387911702669827462397966),(15,136905372737741),(16,11143157508501051662378),(17,133605495619790),(18,8377647825138995449960361045000223),(20,133051511095351),(21,1950076232918024206),(22,87421711728785),(28,14497235079),(29,8781695138456325701800),(32,1008923428546789520),(34,129206509478058),(37,1049431081818857606),(43,9224362948082359574667),(45,673463562802440916150167601159),(50,240186966941167111731060932625),(56,70426754796810164681179168),(66,70729798237272470224715911),(72,75264044999739703901675714),(77,13429720619805338624043),(79,118761551487123),(81,120956950651025),(83,8597119583838906024081),(84,136905372598445),(85,9039769388963176186008),(87,1121502421430042769),(88,534854176828936409132123234440),(94,34155733468823776454246414),(95,137453718954157),(97,99516541018265),(105,41543324320949685054863558494808039456),(107,8782530966338077492384473463119886),(122,106113543643286),(123,50475051297868320851886094),(126,8117544761522809675927),(128,106115153797167),(129,1121515066753458342),(130,1058466323519627465),(135,6715326495144419672203),(136,14351864159359312584710),(137,616566985757439349450776002744),(139,96723215973969593341706272),(142,990909026748571801),(145,990893634995093661),(181,106114684493969),(185,136905372598448),(189,80273610948643),(192,23757471843),(193,873790146729820294),(194,873792345753075846),(195,873796743799586950),(196,124804368777350),(198,873791246241448070),(199,873793445264703622),(200,873797843311214726),(207,107214464712872),(209,91277588972940015912173602),(210,8781708621766947348646),(213,1089990970483851399),(215,15168036999),(217,819750800968704134),(220,1089973376486105234),(228,137451504328885),(231,136903694680245),(233,8929061901823307538601),(237,86869069873182),(238,14508844018487257410486286),(239,986391134476787871),(242,837765199746654346),(243,1053937981860438154),(244,1053944578930204810),(245,1053944579064422538),(271,118761148833927),(274,120410416005267),(280,8892357570357997478059),(283,7084382987553988771984),(284,12282224655),(285,1080969475564880016),(286,137455262728411),(295,8965991420966902775942),(296,864778000343957537),(297,1089971177462849682),(298,1117027414004367540),(308,1121528810648805542),(314,4929219810498224067997858599846038),(319,9150449851754151936057),(320,10551893420373096783894),(322,1008912430208786528),(325,16644579511),(326,102816686727315),(331,869296444452053046),(334,1117027414004105366),(339,9150454355355659141272),(342,711654512695713825),(349,1026923531458674856),(351,6711361570),(358,1090001967412461734),(359,34155069322969684153548817),(373,133606502392010),(386,179225227747334),(388,9003074067446503940253),(390,1026932878716641415),(391,123707340349585),(393,12322785372643577421855),(396,16644980918),(401,932325396946477086),(404,8818412964777934905494),(405,7158165463546727645322),(409,4178651795082777512440015679045646),(410,8892384605701536342192),(411,1080977169931051089),(413,824246703410520199),(425,14496743559),(426,9224425999578198294666),(427,1053962173263995018),(453,15052907999152285294598),(457,10588940058398791647246),(462,8892357580805304344770),(465,132505044336841),(466,1121523863920246935),(472,8892357580805304238225),(473,1026944424931434690),(478,8265136755452319170704),(482,1089990971155439762),(483,8412710713539151020189),(487,16712098027),(492,1089990970819895442),(506,16309387484),(534,72846193360509894789431449),(537,34155069282441135797829663),(540,16309305557),(542,66801232157986431163744398),(543,9187374865650665439383),(544,589328375552210345581478461579),(556,14496817287),(567,14496768135),(570,7084270387666558787648),(581,972891331985793162),(583,16242262243),(584,5030631864862641888711763043631238),(587,204517216788564),(598,824246703410528401),(599,9187528012229667905686),(604,12323397862743259406350),(607,132506923630800),(608,197920146923592),(610,614085967080020912123780710544),(614,136904365957321),(617,8929251076100354228381),(618,1117024664621220008),(622,8855504605810728960144),(627,9187573048775831920834),(629,9224471044371705987275),(631,136905506963634),(633,138004951490731),(634,619041959399944847107890200714),(635,9224435015574619807914),(641,4021867640762111950914),(642,200118633341004),(645,8781587041620981850251),(647,58639654561377445085495434),(652,1080994218401956012),(664,34156139369260888915304480),(668,1121528809910419486),(669,827030392408090240864179445774),(674,24181431311148993462222862),(679,75264413966149124732862617),(681,1130538209128112274),(683,67706930236360894685839510),(684,1089994819714556105),(689,123709018079385),(691,133605831098546),(692,73449032767664997121982584),(693,130307833077937),(697,7084198277837396107289),(698,1013428676904624273),(702,1026940026280878283),(711,14094360711),(712,1121528812863496375),(732,74055119180119577168830658),(735,131957033476281),(736,133606435135689),(740,14497210515),(745,106113543676046),(746,9224245841297908424861),(747,279806791223248859707182678030),(750,1823994135250616326),(751,1842008533760098310),(752,27448344610),(754,750253929316182053738829234190),(755,3547439),(756,160949132097932087276167421966),(757,12987016787981905813536),(761,1126032409604898846),(762,3547409),(765,3449113),(767,3383583),(768,1126034063369257137),(771,3514655),(772,3547423),(773,14499591248083033849922),(775,27112800290),(777,114363102011527),(779,3350823),(780,14765236257),(781,8412728724089973891266),(783,589322330480304826479157575814),(786,13356568712084076642378),(787,80273610948675),(792,3547457),(793,3187015),(794,8892402627796627103889),(795,1126028564804149405),(796,67705712670180088998838368),(797,224308426063926),(798,14942313105852063088706),(799,15052993570294320398402),(800,136904365695145),(802,981868285610156056),(804,3023183),(806,3481935),(807,127556637876399),(809,123708011438230),(810,10738704477),(811,1990894),(813,297135835857880420980431011864),(815,3416411),(816,1121528811319910575),(817,86441110935733452277014553),(818,123314123386405014953541657),(819,80273610948709),(821,1925307),(823,586850375942205011821372760096),(824,1121502422369714342),(826,3252597),(827,91281500151110780208930858),(832,3383659),(834,2974031),(839,711649014735487006),(841,136905037152437),(845,3416435),(846,1080944184179867760),(847,85771705991302),(848,1116972981198831736),(849,136901547188377),(850,136355885244595),(851,1058442130840871051),(852,864778000075071521),(853,1013428677374484683),(854,1117024664621293736),(855,102266997989527),(856,3416427),(857,8781582520977380950155),(861,1026919683100868776),(862,16712098028),(871,810742502202146832),(879,684627416971264024),(896,137455128510669),(897,9224435011725188202690),(912,1126020867820200075),(913,16712081601),(928,8633895931661332865078),(929,1071980968410489001),(931,819735405792378934),(933,837749804301860922),(935,864771402066083904),(938,137455262720205),(941,927821796849270862),(943,981864992377716826),(945,1008886590141939808),(946,137455262728405),(947,106115154485408),(948,1597596),(952,71939720325196013834436806),(954,1630361895557636173),(958,619045284278035233156659552450),(959,9187505493131415535776),(960,100067437764751),(963,1085487371528036553),(964,7084198295981418356761),(967,990878239953158289),(1010,14094033031),(1053,133605361385670),(1054,8264925050529462878257),(1056,1080969473349263407),(1057,12322934001327489499206),(1058,1026942225639678146),(1060,1445681871819456526),(1061,136349643333656),(1062,1116994970223075359),(1063,6420237140058287759494),(1064,15571108047),(1065,19647110820264355939139598),(1066,1121523865061171383),(1067,1026940025743884441),(1068,3383599),(1069,12986944725439260139551),(1070,279803768576604364068803043350),(1071,10671562894),(1072,8855148803293056737310),(1074,1013428676904345745),(1075,1126030764565946563),(1076,74962256325244460224544966),(1077,932345738918355079),(1078,1071975472530317447),(1079,7121280982050149761170),(1080,71939498959765728715653262),(1081,134156593750236),(1082,8412670175645416308881),(1083,990879889489076371),(1084,68916594069877852527411339),(1085,34156139369243293977493518),(1086,11806425149669892284448),(1087,10671472673),(1088,16308986003),(1089,2482463),(1091,1008926173902405691),(1092,133605965389974),(1094,279798327561762279809043578897),(1095,11142315338119512449038),(1096,747786512751789650465547075598),(1097,1008911880251637793),(1099,12282224782),(1100,9224398977979897151645),(1102,14027399318),(1103,1974459),(1104,10551974489564368805902),(1105,1080959577744744497),(1106,995401077208334400),(1107,9187577545775973195927),(1108,127558516924591),(1109,68311392898444385069744174),(1110,136904768422041),(1111,869297544836251801),(1112,1013424278857834649),(1113,1532082),(1114,10738720921),(1115,118760746180743),(1116,113811198836895),(1117,7416311780993062305928),(1118,3514721),(1119,2892097),(1120,1085473625350676640),(1121,1085491219751575712),(1122,136905372827824),(1123,1008912431752405088),(1124,9150593953745940783137),(1125,8412728726288862822560),(1126,13960339658),(1127,8412728721340187803801),(1128,1022417731398590602),(1129,1026944424931295426),(1130,1126020866075107488),(1131,14698537165),(1133,34154552733070276633559054),(1134,2048229),(1135,137453719216323),(1136,71032693928104962421227714),(1137,100616052662419),(1138,136353267761230),(1140,1532079),(1141,106114617548960),(1142,100617260753046),(1143,1026942225773822146),(1144,136905573728409),(1145,113810192195723),(1146,8781582520977380950175),(1147,14315123807345938333762),(1148,136351656951838),(1149,96218006151307),(1150,136905506881720),(1151,16309248150),(1152,137455262802098),(1153,8264961087019841667105),(1155,747778050492341194612722188326),(1156,7084265876919165763648),(1157,824241204979908742),(1159,1974507),(1160,1597590),(1161,113811198828694),(1162,136355683762240),(1163,136352328237120),(1164,619044982046598344995037954200),(1165,136354475720800),(1166,75263602214816145382760598),(1167,133606502391978),(1168,1949915),(1169,824246153520504977),(1170,3383631),(1171,2892111),(1174,136905507012824),(1175,100617059385486),(1176,2744607),(1177,132504104575136),(1178,15973507238),(1179,783706608773414958),(1180,137455262802130),(1181,15772377293),(1182,14508844000472858901004302),(1183,13758603412),(1185,16711983288),(1187,594283158208368342341235376270),(1188,3481969),(1189,1080987070167130256),(1190,10551893412126692392977),(1191,11806208971939372072977),(1192,19647110820272602746191886),(1193,10671595673),(1194,16779010243),(1195,65977744687138),(1196,137451504345269),(1198,8781587041617827709063),(1199,71939720181062681064751242),(1200,711654513233231905),(1201,137451504066707),(1202,9150512881256066572303),(1203,9150422825756194070571),(1204,133605159592083),(1205,137453114974355),(1206,74960559017599351705911430),(1207,1058466322848465038),(1209,8412701701392228221122),(1210,1117027414004408500),(1211,14698561693),(1212,109411771653779054783848495),(1215,1925327),(1216,16779018349),(1217,134704335896755),(1218,1085491220020134095),(1219,8929174493463661822102),(1220,75567051231404705787216066),(1221,123708816728209),(1222,1080943079768596527),(1223,136905573990505),(1224,8412728721340858810515),(1225,130855844044995),(1226,16309248202),(1227,14698373290),(1228,13893189774),(1229,8412728729038447386818),(1231,133605361328329),(1232,1026942225169916054),(1233,1990891),(1234,129207717552333),(1235,1026944424662892738),(1236,133055537864839),(1237,1013430876397363357),(1238,9187505493132019597506),(1239,1116998273120706712),(1240,7084387452663326171179),(1242,8412728729038447247554),(1243,136905372664021),(1244,8855450584058294812829),(1246,932356186829086879),(1247,1085491219147604166),(1248,87971601719435),(1249,8892357587952331268290),(1250,10738720903),(1251,123709555318944),(1253,136902151168160),(1254,123709823721632),(1255,8892389114799325806786),(1256,123705729622158),(1257,123705729622155),(1258,12987016787981636993041),(1259,932333094467453067),(1260,113810192195729),(1262,133605361385622),(1263,16309297365),(1264,1053937981860438159),(1265,15772115083),(1266,1058466322915647686),(1267,75264044918665563752972422),(1268,137453652033741),(1270,123709756670112),(1271,1013430876196315281),(1272,130855911104678),(1273,136904298872982),(1275,123709890822338),(1280,106115221397657),(1281,8412728726838417309849),(1283,16309403835),(1284,68916557171886655438127242),(1285,134156727976156),(1286,14094557334),(1287,589322330480304826479761670288),(1288,1071985919098839245),(1289,29319698112943136233275424),(1290,36271648855100501573304386),(1292,132506319249577),(1293,9150666055327558607046),(1294,14765744338),(1295,16376365275),(1296,5866749245605387747352),(1297,16779141327),(1298,16309379279),(1299,113810125013131),(1300,1121526614444441805),(1301,1990897),(1302,16376496363),(1304,34156139369260888311283782),(1305,111225344855148633803726895),(1306,136904298954960),(1308,130307229155533),(1309,137455329779923),(1310,116010826260627),(1311,1121527164267331753),(1312,1071980968544755881),(1314,1071980970021150855),(1316,136905574195416),(1318,136905507045596),(1319,66498742309027761852973202),(1320,7637740263871517638790),(1321,1013428677173059743),(1322,133606502260949),(1323,29319845686895725909377038),(1324,14497235151),(1325,136905372827856),(1326,8781708638810920853643),(1327,12323397906178733899855),(1330,1121530462130938039),(1331,16712098012),(1332,137453719101643),(1334,1121529912979316941),(1335,14094090375),(1336,9187582055974079889602),(1337,8670996659067816575170),(1338,1026941125658214594),(1339,1089990971088339142),(1341,136903694753961),(1342,136902151168176),(1343,8929061901822569136274),(1344,842273746773524627),(1345,1089973376687267975),(1346,16175087817),(1347,136905171419337),(1348,1089990971088298185),(1349,129207382008015),(1350,87971601719431),(1351,137453719216203),(1352,9187523508080217759918),(1353,2048207),(1354,137455665381557),(1355,34155991687204313848217632),(1358,14698152093),(1359,12323893258702270578760),(1360,2048235),(1361,133604555808915),(1362,130857051955366),(1363,932341339932188702),(1365,118761349963929),(1366,1026942224498704541),(1368,133606435012778),(1369,2744641),(1370,70427898814747242860322966),(1372,7158178974346951868550),(1373,137454725587117),(1374,8892357587952868016288),(1377,12953518113),(1378,133055538405577),(1379,133055538462921),(1380,15772385453),(1381,819750800968704143),(1382,137454725857485),(1383,133606435012781),(1384,12282232991),(1385,16711753878),(1387,125358218330254),(1388,1121521666105114818),(1389,16309256405),(1390,14497013895),(1391,136904768684245),(1392,16779190507),(1393,1925339),(1394,137454725857453),(1396,1121523865061171353),(1397,87421711687819),(1398,136903694672025),(1400,1121523865061089449),(1401,136903694672041),(1402,137453719101613),(1403,14765744237),(1405,235),(1406,136904768413877),(1407,1121528814138753193),(1408,1117024664621359281),(1410,1026942225639629000),(1411,869297543158374545),(1412,7969714102104837218440),(1413,136905372590285),(1414,1058460275534569670),(1415,1053962173532463308),(1417,34155991763778153507848224),(1418,136905372745935),(1419,74962330121231250234966188),(1420,1071984268556034183),(1421,136903694557337),(1423,1589832797848731696),(1424,1121523862846480534),(1425,9224466518229405220998),(1426,1949883),(1427,1657452763560935472),(1428,74962367014719950161510598),(1429,116009685147786),(1430,10671472775),(1432,1116992773347090489),(1433,1008911880251736097),(1434,1085491218744606873),(1435,8781677113610308010119),(1436,8043600130098720235574),(1437,6752310067928769839134),(1439,8412728729037172129949),(1442,819754099772031030),(1443,837769596852985910),(1444,133604555538579),(1445,1126033512673779925),(1446,15772115119),(1447,8781582535272575656075),(1448,981884778284761119),(1449,981886985562406943),(1450,14765744330),(1451,8892402596457726746766),(1452,1071984269831037097),(1453,123705729720462),(1454,936862535235526815),(1455,589330188904001239532652576906),(1457,106114214731921),(1458,106115020038177),(1459,106114483224721),(1460,7637771781922016583734),(1461,96768768688297),(1462,16779190479),(1463,972886384183664778),(1464,1126006572021186719),(1466,34155991687194967395319822),(1467,9224398977980433612938),(1468,824246152782233734),(1469,8781587041621317828747),(1470,8264857500385557954656),(1471,873796744135131270),(1473,9224398977980366930120),(1474,75566829861463123251609746),(1475,10738720915),(1476,133605831172274),(1477,8966135553747634798738),(1478,74961665934849711506137249),(1479,11745353863),(1480,101167352111254),(1481,16309403867),(1482,71938244391981243870298246),(1484,114363102257291),(1485,8781668101465398689926),(1486,8043645190835213647905),(1487,1071952929722818609),(1488,15168299174),(1489,8966144560948903051468),(1490,1017927327454445702),(1491,9224471038323787989148),(1492,8855274904080005603375),(1493,15369437304),(1494,8855450582408893153424),(1496,1876175),(1497,96718234826095207838384153),(1498,9150666048727602815144),(1499,1630414672719790122),(1500,130857454657702),(1502,101167352119471),(1503,16175030477),(1504,133605360787595),(1505,130857051480199),(1506,118759269515411),(1507,1008893188419747873),(1508,14698496157),(1509,12550856851),(1510,16779141295),(1511,2398328957001978265617),(1512,1026923531659968651),(1513,8117522254519789093010),(1514,5801308950768048777592174132060182),(1515,1121528814340161702),(1516,68917073725758364242411677),(1517,68917073725761113894174880),(1518,9261287961978067312778),(1519,8412728729037641932994),(1520,711647911263723535),(1521,927828394320977935),(1522,13577312602188029493265),(1523,106115020071065),(1524,160949132097932079029763121166),(1526,12322934001327489499150),(1527,7600923336362504347663),(1529,15839494331),(1530,9224245837999104934022),(1531,71939498851661743459262606),(1533,564559297937638673671957897362),(1534,837768498281513018),(1535,96768768688270),(1538,810742502202261534),(1539,5866767257255587995782),(1540,864790096045736000),(1541,1532074),(1542,7084337941660231131200),(1543,1085464278964977830),(1544,864779649812734016),(1545,1094505567106941094),(1546,1094505567107219622),(1547,1071958427885191337),(1548,100617260753031),(1549,122407096840666035289055247),(1550,537324012315302589081849135248),(1552,9150233644879191466009),(1553,9150566928848098377817),(1555,869294794446463030),(1557,12322906976431257542726),(1558,12322906976431257542670),(1559,101716973584541),(1560,96218006151313),(1561,1121520565922242707),(1562,1769667),(1563,8744783635362990350530),(1564,824246152782291087),(1566,62266099893245867210129542),(1567,8929061902373466005673),(1568,1117025764602822863),(1569,842273197957398679),(1570,6715263404610951700495),(1571,101167351849095),(1574,36574175493945280184918033),(1575,7969939295830436675730),(1576,1071980967940710535),(1577,8855306450726129352848),(1578,8412728724089973784721),(1579,1071953480082710663),(1580,71939720181063231424790694),(1581,100066162270238),(1582,133053122068510),(1584,132506722107568),(1585,72846193360509896266252482),(1586,106115221545133),(1587,1071953480082833547),(1588,8929061902373466046630),(1589,1089977225179488425),(1590,1925295),(1591,941344690761965702),(1593,1026944424931295388),(1594,9187347845151808798750),(1595,129203220398110),(1596,1071984816164249742),(1597,9224245837998568169606),(1598,2048175),(1599,136905507012792),(1600,8855364996965891448886),(1601,7121262966551994310710),(1603,68917073743778261182726304),(1604,8412728721890614984864),(1605,4624946526731039330177480918401192),(1606,7600878300365559554063),(1607,121510733201462),(1609,16308986039),(1611,1080994218401956011),(1613,73146875099735434166681735),(1614,1008911879848984609),(1616,4929100957977402469016370397888576),(1617,125359426871496),(1618,1053939631262097546),(1619,1094475325906346131),(1620,100615985455246),(1621,133605428519114),(1622,9150666055327558205606),(1623,564559296720049967720033296521),(1624,932345739924988051),(1626,106113543577742),(1627,106115221414045),(1628,123708011438222),(1629,8265069165717538734161),(1630,1080952431926517872),(1631,8781582531422674206864),(1632,136354072518746),(1633,932356186829086862),(1634,13087727775),(1635,13355924648408021327914),(1636,15089733908563597926423),(1637,589321724873593299405102047376),(1638,8892389086209204658342),(1639,911220587444230069240163860512),(1640,91277847339953085911261201),(1641,102816619479187),(1642,132504104657065),(1643,136901480038553),(1644,133603213631658),(1645,8412728729038312980637),(1646,124806650757288),(1647,8412557571359201657000),(1648,1026919682631073959),(1649,8412526040113757872262),(1651,133605361385607),(1652,304929226402487328758542961326874851360785),(1653,8855364983771751915550),(1655,1126029664986939562),(1656,8265069192108837552161),(1657,102816619511955),(1658,58034269170230913495998497),(1661,824245603361079320),(1662,100615985537177),(1663,8855148803289835233310),(1664,6125867102185684126416274194628622),(1665,101167352135855),(1666,8412557571909225906326),(1667,101167352037511),(1668,101167352111263),(1669,1121521114201645228),(1670,133605361016971),(1672,810742502202212376),(1673,1026919682631098536),(1674,927840490828922958),(1675,828762948898177171),(1676,119857236893727),(1677,136905574195384),(1678,8265123242997524987979),(1679,819754099772031091),(1680,98967590600860),(1681,1008893188151312417),(1682,9187564040474582171816),(1683,9187564040474582122543),(1684,1071952929722081323),(1685,1008905284121591904),(1686,1085468127255675049),(1688,8633913996085943459883),(1689,132504036917312),(1690,136354475171936),(1691,596759038434490537482842063042),(1692,1008889889078911009),(1693,102265185861723),(1694,827014676003959742973000204302),(1695,702645114417979425),(1696,10537304097),(1697,106114483216529),(1698,9187311814154826997899),(1699,1008926169741352991),(1700,8265069139324829949967),(1702,864776900026572833),(1704,16711983320),(1706,6863017558368784269427),(1707,2656650938473884303366),(1709,1116981228945211408),(1711,68917073725751215135105169),(1712,13577312602188029632529),(1713,1071953480082833423),(1714,87971467567251),(1715,68917073743777711762563266),(1716,136905372819632),(1718,120958292828307),(1719,75264524628598618993475744),(1720,8412728728487013326993),(1721,986391135013560459),(1723,1026940026280861838),(1724,3689646084755191750662),(1725,136902151151776),(1726,75264044999732556069077149),(1727,1360184397399375886),(1728,950361788171845811),(1730,123709823377565),(1731,8412728726288393060512),(1732,133056477839526),(1734,9224444022772263690413),(1735,9187573048774153928861),(1736,13577312602189237706800),(1739,123706803478673),(1740,10552217697139460145183),(1741,75566534722570092365283526),(1742,75264044999739153810210976),(1743,11142189240628413808657),(1745,614076899472173896322188918918),(1746,1121524412534620214),(1748,8781492448434943303822),(1749,1876155),(1753,137454323122290),(1754,7158165463545855164550),(1755,7600923328665922953231),(1756,132507124932816),(1757,972891331985752198),(1758,10537304157),(1760,279803768724178326555694850080),(1762,16644489372),(1763,68917073739271363154796738),(1764,119859250954271),(1765,981890284366577728),(1766,981886983012081680),(1767,133605160034511),(1768,70424098393610353373347857),(1769,702640711069474863),(1770,1523770),(1771,8929296112644034846889),(1772,1008926175781453855),(1774,136905372663992),(1775,1094477526137757865),(1776,15973810371),(1777,12550848566),(1779,8412728727938801459403),(1780,136903694917816),(1781,125908711596063),(1782,1117012566838542367),(1783,9150639005139001606187),(1787,136355683876942),(1788,16107659376),(1789,136354073067610),(1790,837769594369957919),(1791,12482994207),(1792,1013429227398725752),(1793,16711950531),(1795,137454792958109),(1796,1080962878159519856),(1797,981890284365807647),(1798,1126036812148326581),(1799,136905372598477),(1800,1026919682966642856),(1801,8929251052458102587560),(1802,1531947),(1803,1053963823471001807),(1804,58337533795946528882434106),(1805,12215091315),(1806,123157517066336),(1807,927828390764462139),(1808,9150639005135377129515),(1810,702645114417717281),(1811,1126034063369257141),(1812,8855491099955487432747),(1813,8855121781696299016225),(1814,1080963428250927248),(1815,7600896314764337471503),(1817,119859250970780),(1818,136351925583930),(1819,1008926175781961824),(1820,1126033513613443253),(1821,864774697848676383),(1822,837753099681783832),(1823,711652310518341665),(1824,711652310115639320),(1825,1013431426891710658),(1826,136355549462640),(1827,981883686357368922),(1828,702645111263338527),(1829,711654513232846881),(1830,1080966172667240479),(1831,614090803816393593364407206022),(1832,1080949678986109007),(1833,106114483200145),(1834,1080983769819512863),(1835,8043591158639565955103),(1836,9150422813660022513722),(1837,972892981723054215),(1838,136903694672053),(1839,911196412064095052748571549750),(1841,1013430876934512799),(1842,1121502421430018193),(1843,871584749913088801011032358944),(1844,8412728721340859170976),(1845,8634085138376321482785),(1847,810735904394248338),(1848,6789212565475876470904),(1851,864776900563828769),(1852,131405733748886),(1853,1126033510593151158),(1854,16309248207),(1856,113810125013127),(1857,13892837511),(1858,534854175943384603354314457224),(1859,264946674421302480245042307086),(1860,9150593986187239162008),(1861,124806851911818),(1862,14496686215),(1864,136349106462736),(1866,1121528810715914419),(1869,981897980947972174),(1871,9187528012779960901826),(1873,136355146809450),(1874,702645109115854879),(1876,136355548913776),(1877,1121502422235340957),(1878,8929273590249864986791),(1880,14497210518),(1881,136355146899562),(1882,878307482668359705),(1883,16779190447),(1884,1121528811319795872),(1885,8265123235304366096417),(1887,1121528812863414441),(1890,75567051303474945014251719),(1892,75264044999732556069347485),(1894,100616052662417),(1895,136354475810912),(1896,8855419053355559501905),(1897,106115020251296),(1899,1013428677374058641),(1900,2048046),(1901,1013428676904296593),(1902,36574175444396339576037408),(1904,1925166),(1906,136349642842136)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577967 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x61a0a5c06b1b51 0x2d7c661415380fe 0x16dc05c835482ab 0x62e075874e82db) (w 0xd520f9c64906e5 0x6b425d420592d6 0x8b604e83c0840f 0x96607380e10e9d)) (q (w 0xb32133c33d1065 0x28b2143c2010cae 0x115c2e2429f8a0e 0x1582174c5a90aee) (w 0x23bc50f42ed8b4a 0x130c28e8de085df 0x9fe598827e864f 0xcfe0ad8c550909))) (q (q (w 0x120a1a0c5a71599 0x361a1adc46902ce 0x31a21afc15b10ca 0x544241437b8b2a) (w 0x230c6c3438788d2 0x296c24f89c28713 0x28fc57f848e872b 0xe5e268892d0a3a)) (q (w 0xe5652489b70729 0xede28388670e05 0xf6e00380e514fd 0x14d21efc211152d) (w 0x2bd468a43ed842a 0xfce1818d8887df 0xae2206c34b088d 0x272c14544119c22)))) (q (q (q (w 0x10462d58410882f 0x10b659a8b3f0859 0x318221ac62910f9 0xfc40644473898e) (w 0x99613285e88193 0x2ae2cd80ab0b45 0x84443e80671091 0x133e1cc847887e3)) (q (w 0x234c268c4311db5 0xe3423d44e19ae2 0x10b60b1842c89c7 0x1e4a28ac7810701) (w 0x11a4382453f9cbe 0x158665b87048a93 0x38422c2c3b30b8d 0x162616582c9037a))) (q (q (w 0x24ba2c6c41f11c1 0x8fa2ddc52b1786 0x1746633820b00d6 0x176607180eb0d39) (w 0x2ffa2edce3b0f95 0x21444cc854100a6 0x7da2f1c07b1732 0xcb41e041f78422)) (q (w 0xb6426f87e6865b 0x7cc29a45e985aa 0x17b6295892083e7 0xeea102c00d0409) (w 0x396427145f19372 0x9f613e8be88bef 0x17e623481630909 0xdda2fec5891815))))) (q (q (q (q (w 0x17449e460d80ce 0x185610d86ba8c23 0x24d4294852b011d 0x3a4124818704de) (w 0x24dc09d885c811f 0x1a743ad852b0ec6 0x24d436f840b1c02 0x37461a83271332)) (q (w 0x9bc06585870d1e 0x61c17982dd05ea 0x23e074808f0492 0x176a17ac8410ced) (w 0x1aa437887330272 0x23e075808e8bb7 0x2cfc4c581671b39 0x11942d58af48c47))) (q (q (w 0x191e28e8bd68c57 0x1966137824b091e 0x33bc1a489cf1bb9 0x16ac32c81e30a0e) (w 0x9ac4a1808f0022 0xe0423f89468693 0x19761f283d88cb3 0x2bcc56c846d00ad)) (q (w 0x16ac4a1801117a2 0x19de2c98d8880af 0xbf42d5845b174e 0x19fc33b85c48cff) (w 0x16ac0088ad907f6 0x19dc5798bd08cef 0x23c137824b00ae 0x325a02bc26b1286)))) (q (q (q (w 0x2fcc1a481e31452 0x16ac15c808f00ae 0x10bc26485a28497 0x4402b824b11a6) (w 0x15e1358943011e 0x23e1e2865d0b3d 0x167a125c42b1bd1 0x24c4306426b8842)) (q (w 0x32ec40d43498502 0xd3c2474337866e 0x29f2217cba11332 0x264c3ec4677842e) (w 0x1a0e1498dde8cff 0x255a345c39106e9 0x2564689431f863e 0x1640154695836e))) (q (q (w 0x1a5e19387ec8057 0x2e42354c9ad0b45 0xa2a364c28b051e 0x4a470f46778cee) (w 0x13cc2d9892f0fee 0x14ac25d85cf091e 0x15a408189cb07f6 0x250c2c3821d17f6)) (q (w 0x19c405b87d9051e 0x19dc0d682c70516 0x1b24145828f0f62 0x1b5653e828a8cef) (w 0x1bee29683110cb1 0x24d437d803102a5 0x31a405b89cb0206 0xa2c14781ad0ce2)))))) (q (q (q (q (q (w 0x19c20a9c2230a5a 0x85c0a98569035a 0x1b2433b86d5043a 0x54e145828f0b0e) (w 0x87616d82dd0705 0xd8e1c183630701 0x29942ce84a90cb1 0x35da2b4c28b051e)) (q (w 0xf9452c43eb87d6 0x132425483630602 0x272c2b483eb0036 0x250c0da8ce30452) (w 0x87401b828b051e 0x6e145828f058e 0x40420b816f0509 0xc00d8c53050b))) (q (q (w 0x20f449e87328037 0x16e452c43eb9036 0xfac210826b119a 0x4a4044801100a2) (w 0xa3c4a182c9026a 0x16401b81a10196 0x272a20bc0030202 0x6c20b8a7d012e)) (q (w 0x180200dc28b0a52 0x289404bc5a50ada 0xa3c53e8e2d18d2 0xc00d82850516) (w 0x108448e84028037 0x1c4a142c01b0516 0xa3c46344178202 0xc08082850516)))) (q (q (q (w 0x272c0b284168ad3 0x59600182850516 0x29f471682250371 0x59408a88071112) (w 0xa143da85690e66 0xa3c4a1801b04e6 0x6e00181010516 0x1fe40b2c1690e1d)) (q (w 0x54c001801b0202 0x29f200dc28b1396 0x154c68d41538452 0xa3c3388277016e) (w 0xa1600d8b6d0516 0x187a20bc28f1d29 0xe7428f80e907f6 0x346c2bd828f1286))) (q (q (w 0x9cc01b86970b22 0xa3c2978235082e 0x8ac670423594fa 0x8d4147894314fa) (w 0x335400d82850516 0x1e1c46942358036 0x36e446589ed090a 0x2242142c51f074e)) (q (w 0x59220bc5e71a32 0x1d9c68a4165846a 0x6c0b288c11266 0x4043fc4165846a) (w 0x1984001823502ca 0x72200dc01b0516 0x2c9400d41658b56 0x8d602b82768393))))) (q (q (q (q (w 0xca22a9c28f0ce2 0xa2c0e4828f00ae 0x7242e682b70036 0x79c605401b8036) (w 0x171435282bc8393 0x114c221844500a6 0x34141fd8d888653 0x64c57984cb0352)) (q (w 0x8d413845698526 0xbe41e48a74846b 0xc0456c88b68af7 0x167628f8d368b23) (w 0x187a2dcc9630265 0x844714450b8a16 0x196615687088c03 0x3802014c5830051))) (q (q (w 0x15b417646618832 0x19de29688f485db 0x103234bc5231829 0x14b45a7440d8b66) (w 0x1bee22887208d93 0x2d62381c4691355 0x30d45b7471b8a56 0xc3617b830c8e7b)) (q (w 0x5b2215c42b15bd 0xc9c1ca416d801a 0x9f609c827c872b 0x2f5217fc2ff0af5) (w 0x16cc6cd457b824a 0x55629681548eaf 0x812089c2df0225 0x1428542058b6e)))) (q (q (q (w 0x1db62d589188a17 0x17c23b7c5b11645 0x9d450645f185f2 0x15a6341856884eb) (w 0x9dc25b83fb15e1 0x1a0e26581a90526 0x2232186c2fb0619 0x169c1db4781827a)) (q (w 0x17c617e85f0876f 0xa1a13ac31104e9 0x102c27142878a56 0xe4e1c981268f07) (w 0x1cf23c2c20d1ac5 0x2f0c18880051aee 0x63a3c3cba51742 0x1e2e4f0804f1d1a))) (q (q (w 0x114c2c28c370889 0x5a424145858b52 0xaee6d582ba8f1b 0x31aa32ac6550875) (w 0xa2c14784cb18fe 0x39c467082708f4f 0xa2c14785871756 0x29dc253892084e3)) (q (w 0x397447e8c690952 0xa3c12584210b46 0x57436647bf8516 0x54c001806117c2) (w 0xa2c147801b18ca 0x200e03086d28fdf 0x31a416384dd0d79 0x6640c98c6502a6))))))) (q (q (q (q (q (q (w 0xb1e1458553051e 0x154c16387a704e1 0x14ac16642c78516 0x19c40e7824507f6) (w 0x154e145828f04ee 0x2c94338c4a70b45 0x5bc26e85c708fa 0x272c2d581b5035a)) (q (w 0x1efc145828f046a 0x9c20b7c28b14fa 0x31940d68c6d0aa6 0x11f63d3828b051e) (w 0x13240ac82ef110d 0x15e457e876718a6 0xa2c14785871756 0xc08087b50fc2))) (q (q (w 0x2b62177c16f08fa 0x16a442a85c708b6 0x3a1c5ba8807097a 0x6844e58cbb0fde) (w 0xb1c0a981f11032 0x1ed4177827115f6 0xc080881b0fc2 0x6c1b787a708fa)) (q (w 0xa2c14785871756 0x6e36a820d02de 0x8d40da81650821 0x161c5d586d50036) (w 0xa2c391828b051e 0x4060288b828037 0x44e0088ad90225 0x63a0a9c6af0ac9)))) (q (q (q (w 0x1aca0b2c0eb01c6 0x15bc762416f8a5a 0xa2e725871284e3 0x1e6a147c2b91709) (w 0x1f02163c6ef01a2 0x22a177c6e50506 0x1b8a111cbf70446 0x11f637e84118b02)) (q (w 0x137638d81c116d5 0x22a2a9c859111d 0x1e6a2b2c007001a 0x47c59946b39a7a) (w 0x23243ea46d5826a 0x1fe41f8881a8e37 0x9f437847678e66 0x137c342837284fb))) (q (q (w 0x37f44268dfa8d0b 0x85435c47a79bf6 0x2c223dfc7290e76 0x9f43ce415f82be) (w 0x1fbe6a4873284fb 0x391475185d71bf5 0x19c40045d79236 0xb0c48b48118e76)) (q (w 0xb2a40ec6730c62 0x88430a4827826a 0x30d45ef83fe8c2b 0xcee0a6833a9053) (w 0x1c4a418cbe7178d 0xe343e348359a9a 0x7842e848398fa2 0x1b6c141873e8ba3))))) (q (q (q (q (w 0x211e0748cfa907f 0xc1c1ce8b7b0745 0xed431143078a3e 0xee42f843a39afa) (w 0x32244d383a918aa 0x16f42a143b59316 0x2dec466451f8b9a 0xc4452c83e30c36)) (q (w 0x28e428c45438a52 0x16542e545bd8b4e 0x14ac52982228be3 0x315430d8c8b047e) (w 0x126c004800f033e 0x67c1808a350382 0x328c2f881cf0496 0x132426181c10936))) (q (q (w 0x19441ba8e1e833f 0x1c443838be3082e 0x1e3452982170006 0x120c04e8385041a) (w 0xdec45442178902 0xbf412a848f035a 0x313a111c23b0332 0x3ab410585650cba)) (q (w 0x38cc0b182230156 0xbf412a81ed0326 0x27411d839b0332 0x92e70d80008447) (w 0x92c45485951a11 0x2fcc11d8223070e 0x27424785a90b9a 0x172c17e82550906)))) (q (q (q (w 0x169c24081990b4a 0x1cc2111c1f10b8e 0x29da125c7391d0e 0xe6c11182170606) (w 0x169c2d48bf305fa 0x7c42e384810b4a 0xcbc53886ac842f 0xc62111c19b0326)) (q (w 0x172c10b82230856 0x7c42e384810b4a 0x58c0ab8e3286f7 0x95435482c5054a) (w 0x66c0c9819906f6 0x120c2d485a517e6 0x171c24082170446 0x8ea12ac1f10b96))) (q (q (w 0x88c12a801b1152 0x169c24785cb042e 0x1204241809d0b4a 0x7ea10bc1f10b8e) (w 0x32c0748be30bca 0xec18181a1053a 0x10ac00184b3096a 0x318c2a0821b074e)) (q (w 0x64c0cc820d042e 0x123c2e685cb0336 0x4d41c285a50b4e 0x171c2408483013a) (w 0x234a01dcc3503e2 0x1af461a8a770616 0x114c23081f10336 0x114c56342178076)))))) (q (q (q (q (q (w 0xec0cd8c3511a6 0x155427b8e168447 0x8c2e1861b1052 0x66c61a82230b4a) (w 0x114c23081ed03e2 0x974084403b8076 0x1c546394223821a 0x34ec3d9423b88d2)) (q (w 0x6c15342559a32 0xa762e2825f04bb 0xa963e4813d0d95 0x2104369813d01ad) (w 0x1f443b588230fd6 0xb161c883ec854f 0x2fa1bdc2110a69 0x269c56340bf8b56))) (q (q (w 0x1fc42bf866087db 0xfb44694417986a 0x114c315819b082e 0x36ea05fcc93017e) (w 0x21b4466838100a2 0x105e4ca802287db 0xadc15c82470b11 0xdac0b942478b62)) (q (w 0x1074201442b918a 0x11ac3b244f78796 0x51c38445898b4a 0x12022e1c6d90e26) (w 0x10dc3e288a50b1a 0x2cfc4d5458d8f96 0x17c62c187928bcb 0x188e2da81d90d29)))) (q (q (q (w 0x1f140278bcb0309 0x10dc2a685f11352 0x6a45e846958266 0x1f340198cf30e9e) (w 0x15fc3ea46a9912e 0x1d3c5e882930e0f 0x265c3e987cd1352 0x225c3548a8104ee)) (q (w 0x1d3a354c0e91926 0x2aec66f476580a2 0x381a3b5c5b50f9a 0x11c4626817909fe) (w 0x2104180889d0b1a 0x34cc49d82ff0fa2 0xa4c14887d50dce 0x4b43e287cd0ed6))) (q (q (w 0x9dc13c85b509ae 0x30e43618c0d0006 0x163644b80e91502 0x1dae3e486950571) (w 0x3a464987d30b1a 0x1dac3e9458d8b6a 0x35cc2da80e91926 0x92431182bc8ed7)) (q (w 0xcc3b5874f051a 0x225c3e685b50b1a 0x164422e81208b1b 0x30741f089af018e) (w 0x1e2c3f28c47020e 0x9040c98c390e9e 0x77c15b89e10492 0x13c34a87c90b6e))))) (q (q (q (q (w 0x4b43e9858d0d52 0x1f3407488971926 0x96444440c78f8a 0x148c60941df8f9a) (w 0x77e5e081de8483 0x191c46281b51a49 0x12e0e3804a8b1b 0xc440e3c34f0d91)) (q (w 0xedc25f46239b76 0x14a458c46958a36 0x1dae231811c8d53 0x35a3c5c5291489) (w 0x1cc202ec20f00ba 0x71466f42a5854a 0x1f4e24d827704f2 0x123a3f8c4c30d51))) (q (q (w 0x1e2c18a8e7d0eae 0xc56354849b0992 0x3a2c1a982750355 0xc543c581b1000a) (w 0x1c64d43158fe2 0x1d5e018895c8d53 0x2c4a042c0050109 0x138459947f18422)) (q (w 0x1c5416082ad1d4a 0x2a5a156c6ff0e1a 0x71465642c1842a 0xab43844829896a) (w 0x21f445f84e2855b 0x39c07086a09093 0xf442d7828e909b 0x34342d782b8851f)))) (q (q (q (w 0x16044168889109a 0x259a42ac5830002 0x1a04272886398fa 0xd4441983390cd2) (w 0x384686828f0912 0xf442d7844710aa 0x44168889109a 0x21562c082610b06)) (q (w 0x219e2c18b930001 0x399c41d86611235 0x2154433851d0956 0x27a406c812f026a) (w 0xd3402884430892 0xa3c1e885af088e 0x2224070884d1a1a 0x160c0008581105a))) (q (q (w 0x1a4095428f84c2 0x215603b8ad68957 0x160c433c9a30001 0x356c10982ce90db) (w 0x14740018def106e 0x21b4419833d0a56 0x9841478dfb0b02 0x221632b8000859f)) (q (w 0xb3e16788878b06 0x2e6463c85e30d59 0x39c2948851174a 0x201450382ce8d5b) (w 0x984099884d0d5a 0x222e2c085830002 0x30b2446c5811ab5 0x2494446839100c2)))))))) (q (q (q (q (q (q (q (w 0xa3c6fd8bb30c52 0x1604436883304c2 0x17546e2488d826a 0xc41b888d122e) (w 0x16c4445852b0a3a 0x1fd42c18001059e 0x1ab440280d90dfa 0x9842c08133109a)) (q (w 0x28ac00042cf825e 0x3712445c5830d5b 0x2852446c26102a2 0x1a041ee84130eea) (w 0x2074314847b099e 0xe6410a8a97022e 0x20ac37e827f1ab6 0x122443688330fe6))) (q (q (w 0x4d44458837059e 0x1f54130888d1236 0x53c6e242cf8b02 0x4bc42f8261059e) (w 0xe444c08684859f 0x8c19e833f0dae 0x1fd44ef8a93100a 0x9841478dfb105a)) (q (w 0x1642c0886d1066 0x160c00085a5059e 0x1ac470a8cc6899f 0x201419e8bed0c96) (w 0x21b4419828f1bf6 0x246c16780590b02 0x1dba342c261099e 0x4342808300fa)))) (q (q (q (w 0xb3c2c087f50b06 0x21345a486a08d0b 0x331a3bac08300fa 0x2fb432586b110c6) (w 0x164267891b0d0a 0xb3c3ba8805067a 0x37ec2c0886d1066 0x42d28261051e)) (q (w 0x31f404644cf8b06 0x4b409a85d7067e 0x213435089690816 0x164436882d0fea) (w 0xb3c3ba8023100a 0x14bc2d2828f0b02 0x98426784890872 0x151219fc5830002))) (q (q (w 0xe4410981f309b2 0x1ec21cc6d70006 0x10e226cc05900d2 0x136419f81af00de) (w 0xcf402c84cf0912 0x41678775100a 0x160443688330b06 0xa3e130828f1bf6)) (q (w 0x41478a2b1c89 0x3d2147c2610b06 0xa3c39f40f581b2 0x28d419b433f8b02) (w 0x299c0004439870a 0x10dc0118583099f 0x10de1b785830002 0x426cc02314cd))))) (q (q (q (q (w 0xcfa342c5830baf 0x33743234437886e 0x150428a477599c2 0x147418888511742) (w 0x2b2c01b8b368a2b 0xc022a0cba1174a 0x1704582481d86c6 0xc441be83ed1c2e)) (q (w 0x21146e7437d8046 0x1474011837d073a 0x213621084868b83 0x15bc20181530b3d) (w 0x384506485f8796 0x22362d2800090c7 0x136419f48918b06 0x22562c18001024a))) (q (q (w 0x1f40c483d510c5 0x218e24c8d770106 0x22543aac5af0ea9 0x218c170849915b2) (w 0x4092833f0836 0xf5417648958b06 0x49419f85830002 0x21c6bb489b912a)) (q (w 0x2e2c26c88a59762 0xaac2c180011136 0x984092833f0836 0x3845bb489b912a) (w 0xf445c58939001a 0x14a43c348b78b5e 0x22dc26c88bf9762 0x160c00088951136)))) (q (q (q (w 0x49419f841b0556 0x2ec440e489584c2 0x29641e5881d8622 0x54e0a985a09137) (w 0x2b64180827107fd 0x81e295820684e3 0x16410083f306e9 0xfce0a78b868403)) (q (w 0x16a324c64917c9 0x2c7c23c403d807a 0xed60b383b480b7 0x192460c5b315c1) (w 0x1960a38283082a 0x110c19c844914ad 0x5346184447888e 0x14862908b56918f))) (q (q (w 0x552464c25711d9 0x2c3246cccc300a6 0x15ac0cf48e18736 0xa1c2108381042e) (w 0x14ac18888511882 0x67c26a4217891e 0x16a401d8ac70b7a 0x67c2108b00833f)) (q (w 0x31e00d80c6833f 0x6c6c68eb7047d 0x340c60b81ad0406 0x24bc028806b0a56) (w 0x38c00d874f0b4e 0x784287428791da 0x6c0d687c5050e 0xa7c2e842879832)))))) (q (q (q (q (q (w 0x31440e28ca089ab 0x6b400d8bbd0406 0x7c448f41c58a56 0x7140e08e111812) (w 0x1f3434b848d048a 0x71614381ad0036 0x6e435785bf1789 0x15ae0cc821b18d2)) (q (w 0x1744028853d09f1 0x15ac35d82430322 0x1f343e288a9035e 0xa1c29581ad0036) (w 0x24bc5a681c503a6 0x311c26a8b7e835f 0x90c12d825714fe 0x6b43e687c50d76))) (q (q (w 0x2d340e282870a56 0x16fc20244d58036 0x2f43e544058946 0x4d448a840b0842) (w 0x193c47183030806 0x2834202808b0f8e 0x1abc003800d0176 0x86463481b90fa2)) (q (w 0x6bc26a81990436 0xa1c0d6892f00b2 0x2d340e281d30036 0x90c0c58a7e8117) (w 0x74c04581e11c22 0x2d340d6801b0f9a 0x2452045c1c5050e 0x95c0ea86bb0526)))) (q (q (q (w 0x7140458bbd0406 0x14ac0d687cd050e 0x100a045c01b0ef2 0x2ec48a818b8b32) (w 0x2ef40f4818f16fe 0x1f140ff804f1786 0x14ac045848f1152 0x39720d7c01b0ef2)) (q (w 0x22c247820707f6 0x25320e2c01b0ef2 0x71448a41d3826e 0x257c708800d14fe) (w 0x1f346eb81af0412 0x22c247852b035a 0x315a0d7c01b0ef2 0x337c3e98c7b0e86))) (q (q (w 0x1f140d781d10562 0x22a429581ad0f9a 0x6c3bc808b091e 0x71600d8914835f) (w 0xa247088c670a1d 0x29040d687cd0f8a 0x22c24781af1a06 0x71400d87790a56)) (q (w 0x746324868a835f 0x1fc03587c70d86 0x161c45580e30e9e 0x22a425e8261038a) (w 0x123c2dd82070606 0x83449780590116 0x14ac0d681af0406 0x1f1a0e2c01b0ef2))))) (q (q (q (q (w 0x1f4436181d11742 0x95c60486150432 0x8340e28b9111da 0x24bc10184dd00b2) (w 0x81c25e8303035e 0x6b43e6848f1152 0x6c04587790a56 0x22c29586568117)) (q (w 0x1852045c01b0ef2 0x6be6818bbd048a 0x2ee20e2c9311859 0x1bd453941d58a52) (w 0x7a620c841f0dd6 0x20ffc4211095 0xd9c0ff824387ea 0x186c4d388cd06ca))) (q (q (w 0x106437a86eb0dda 0x7cc19e86ee83ff 0x84c1c8806112e6 0xd9c15b86b50d4a) (w 0x1db45f989ef09fe 0x1bac37a801b11a6 0x91637c86e10dee 0xe44030898103e5)) (q (w 0x262c36c41f38422 0x1b9c19e81f30d6a 0xa1e2bf800083e7 0x7cc37783290391) (w 0x1b8437b88d30c56 0x173c28e82450df2 0x269c0ff81e918fa 0x108420f86f50dd6)))) (q (q (q (w 0x1bac2c241c98b56 0x6c20841f38dea 0xa1a122c4210dfa 0xa1e21086fd0b4a) (w 0x31542a280610d69 0xac637586f5070a 0x1bac37a85e50db1 0x73410882b11c82)) (q (w 0x1b9420c8c7d0dc2 0x7cc377833d0392 0x107c0f486f703fe 0x72614382450dce) (w 0xa1c0e487010df1 0x1bac4d3841f11a6 0xbe418341c98dea 0x7ce18883ec83d3))) (q (q (w 0x1b620ffc51d074e 0xe1c36c424588d2 0x114c17f8c62850f 0xac60e486eb0dea) (w 0x234c63189b71095 0x72437586f5158e 0xac651582b10002 0x3a3448585c90119)) (q (w 0xa1e0e4828685ff 0xc1e5338e9f1259 0x150c011844f1745 0xd964cf89b48653) (w 0x4d412884d30905 0xa1c0e486eb0dea 0x171c2d4864487eb 0xa1c36d853509fe))))))) (q (q (q (q (q (q (w 0x1b9c15886f9042a 0xc13d8bbc880b 0x1a64318805d0586 0x120410a8385080a) (w 0x1b741da84690d6a 0x1bac37a86f30dd2 0x1b6c37382b10df2 0x344401d83f5050e)) (q (w 0x1b640e48af31cba 0x160c2bf86e30dfa 0x1ad201dc6e50002 0x72436d813d06b6) (w 0xfd6373828704a2 0xea202cce70c89 0x8a208c52b0cae 0x119422983291b76))) (q (q (w 0xbac42c8d008653 0xdec19c862909fe 0x194434c8373199e 0x1bb435a8be100ba) (w 0x12046b3838518aa 0xc1c4ef86fd0652 0x1bd437986e90dba 0xec1fa84050dd6)) (q (w 0x72414386db0dca 0x1b9c20886e10422 0x11f201dc2b10df2 0x325a175c24514ce) (w 0x33642e38a3909d2 0x16ac15882eb164a 0xbae12281c90076 0x171c51c866b0a31)))) (q (q (q (w 0x9140e485ab0562 0x1b8a01dc03b017e 0xa1c175803b0052 0xee1b280228053) (w 0x91602f84b91299 0xec143c78d0db1 0xa40e486eb0dea 0xa40e4828685d7)) (q (w 0xda42ac83be8653 0xd941da86d886cb 0x1bac37a82eb0652 0x3b2436c42b18562) (w 0x1bac37a82b105d7 0x14a40f942b18052 0x1bac37a82ea83e7 0x24414342eb8052))) (q (q (w 0x1bd437582b105d6 0x1b8c77280290392 0x2048c0290036 0x113447b41c98482) (w 0x2e1c36f42418896 0xac65758287951a 0x1bc436c8e3f026a 0x2e2400042eb9a72)) (q (w 0x17342d982cc8653 0xfd609a8a9c859b 0x392c69f89c1050d 0xa1e378813507ea) (w 0x39947298d7b1a21 0x10461438644880b 0xb24202895904b9 0x1bc409a8e491a46))))) (q (q (q (q (w 0x1e62202c5ab024a 0xdd2225c6bf00be 0x20f4674447d8ca2 0x2064366881b0ff2) (w 0x207a25cc003066e 0x135639f86d7027e 0x35f226ec67313a9 0x2af2231c4631386)) (q (w 0x21c4c3890766 0x3465243b38b62 0x13e64c1840289d3 0xb6c16e89bf0fb1) (w 0x14f656d80008a33 0x237a2a1cdab0f71 0x25c000455988a6 0x16162d28e388ad7))) (q (q (w 0x29322ccc455023d 0xa640e745a58046 0x1e646418c448b63 0xbac37345bb8036) (w 0x17260a286de8b7b 0x17463a78149002d 0x7160e9805f0389 0x74e35c81390d69)) (q (w 0x74c0a1813d0db5 0x18ae10d8ccc83a7 0x13a615c84e904a5 0x302c1188097067d) (w 0x13a409285430b76 0x7d400d85ab1166 0x8a411782ba812f 0x1b0204bc09717c6)))) (q (q (q (w 0x1ec4717806102b2 0x8c433580968463 0x1b046a18e18812f 0x17f43d88e2f00c2) (w 0x25e1558543012e 0x15aa118c8031001 0x16ec02c82cf0b06 0x8a41158be30332)) (q (w 0x160c48f80008457 0x6642dd81ed03e2 0x6f463f41ed8456 0x268c2c241c18382) (w 0x7c614c85711a36 0x6c47281c11a2a 0x32d435f422b83da 0x6c0f8833f11f2))) (q (q (w 0x8ac033806100b2 0x7b40e086ce83e3 0x8ac033833f00c2 0x13620e0c1f10b76) (w 0x337404b8c05116e 0x16ec19f81c1045e 0x6c115806703e2 0x158462e409783da)) (q (w 0x1e642dd80670532 0x25c00083190b06 0xf4400040978036 0x6e62a681b88383) (w 0x20f6c5af0001 0x123400041f18b5a 0x93e12780008457 0x2167c54d091d)))))) (q (q (q (q (q (w 0x156c00043d18abe 0x123e2ae8000891b 0x94a26cc5550001 0x15341ec42538a9a) (w 0x13a62b6800087b3 0x21e5c3cb0001 0xf5400043d787ae 0x150e2b7800087ab)) (q (w 0x25d2126c24d0001 0x293400045558a9a 0x157650580008ab7 0x29da2afca6d0001) (w 0x295400045618a9a 0x15be35e80008adb 0x22b8c54d158d 0x153454145ad9076))) (q (q (w 0x139e27380008b5f 0x2a222ddc54d1589 0x2ca400045fd8a9a 0x19265a580008c8b) (w 0x29fa32bcb8b0001 0x2204000466b8a9a 0x13be27780008d2f 0x2c5a279c54d09e5)) (q (w 0x31fc00046a58a9a 0x1ad65c280008d5f 0x235ecd0d0001 0x23f400046cf9112) (w 0x1b7e6c780008dbb 0x21e7c3cf0001 0x153470946e19562 0x1bd656780008de7)))) (q (q (q (w 0x37da380c54d1881 0x23fc00047438a9a 0x1de62a68c3e8edb 0x26a22b3c5670001) (w 0x15344c347b98a9a 0x6ae2a681aa8f9b 0x375a13ac2750001 0x153418c47d38a9a)) (q (w 0x8e01180008633 0x2401ccab0001 0x2e8c000483b9926 0x212e73d8000907b) (w 0x2440c9690001 0x15341ed476f8ede 0x22262a68d8887b7 0x2176c2ed0001))) (q (q (w 0x153404748ab925a 0xf162a683c4811f 0x2217c54d085d 0x153432e48b79202) (w 0x237e55180008cbb 0x211ec23d0001 0x91c0004417882e 0x17062e08000848f)) (q (w 0x22c4c5890001 0x218c000437d86fa 0x9c6138800090c7 0x1aa2100c54d0401) (w 0x54c00046a98a9a 0x226e44d800082a7 0x242fc85f0001 0x13dc00048e793ba))))) (q (q (q (q (w 0x1d563aa800089ef 0x20efc1df0001 0x153410b48f5994e 0x67e2a6819e842f) (w 0x2269c54d09a5 0x39f400041af835e 0xc1e183800091ef 0xd9201dc03b0001)) (q (w 0x153416643658a9a 0x15362c28000859b 0x7da000c5a50001 0x1ecc407880d039a) (w 0x161614a86a283ef 0x335c06e842909f1 0x1e2227cc29511e2 0x37c5c845a5828e))) (q (q (w 0x206040807b0ec6 0x100c2ab893f15b1 0x5447680bb0166 0xa5440b801b01be) (w 0x279a040cca90102 0x2ce0068015000e 0xd5205dcbad07b1 0x164c2b043558382)) (q (w 0x1a8e29588848aaf 0x2de43a347898b06 0x2944029867691fb 0x1ad233bc0871332) (w 0x85c1e046b5911a 0xd3c1a685bb013a 0xd8c33b85e311e6 0x14ac188899916ba)))) (q (q (q (w 0x1ee03d800d000a 0x14d204ecaad0e09 0x85e39d873310c2 0x22322f1c5cd1735) (w 0xa47fc5a91982 0x6c0d687c903ee 0xc7c29941f78342 0xe8c365431f8a6a)) (q (w 0x2e740a188070e22 0x1f243ee880b026a 0x5945e245358dde 0x80c633850f0ebe) (w 0x2a5a287c7dd0b9a 0x83410c819f066e 0xc442df84bd0a1e 0xa5429a84b5062e))) (q (q (w 0x1f4c47f82891c8e 0x1e6c00d87c904f6 0x12ec2d5880f1122 0x17342d3888d059e) (w 0x1f34201419f8b52 0x7341f8873101d2 0xc443fb819f0006 0x203425a84bb0b7e)) (q (w 0x9ec3e4880f0f66 0x223416785cd0b56 0x6c14a85350b4e 0x16a447f88910f36) (w 0x216421a8002833f 0x14d40cf81f7035a 0x169c2d5827b052a 0x6c3e488ff101e))))))))) (q (q (q (q (q (q (q (q (w 0x67e2d488910f36 0x201a10cc4a90aad 0x1fdc205842109c6 0x15dc10c88510b46) (w 0x1c4427f8aad0b96 0x2a1c27c8535063e 0xc45e86910422 0x7dc0d6862110b2)) (q (w 0x202c44682cf0b9a 0x169c40787dd0eba 0x1f2447f85870b56 0x16a4448879b0036) (w 0x10fc6aa41f7833e 0x67c0fb84bb04ee 0x173447f88910f36 0x223416785a90b56))) (q (q (w 0x145c184419f8b4e 0x8660a382ea83ef 0x864175ca8d0c71 0x10d609a8b871a72) (w 0xcf421fc38d1425 0x14d62c187908a1f 0xe3450985830e81 0x155e44887a50f32)) (q (w 0x38742d3819f111a 0x17c231ccac3111a 0x10d42e145f18432 0x22342ed85f10f96) (w 0x155c70e888c886b 0xfec13b8639086a 0x12ec5d085bf0606 0x102c2148421096a)))) (q (q (q (w 0x169c44682cf0b9a 0x39a44dc4435833e 0x3a221c4c2fd0712 0x108418c44b585ee) (w 0x15262a4879c8aaf 0x22ec20080b51d09 0x234c23083250662 0x100606c8845070e)) (q (w 0x1d1a04ec7a10139 0x1c1454683f315d6 0x51439287930d7e 0x152409a813b028e) (w 0x22d439241458dc6 0x1e740a28135027e 0x1d1a0a3c70508d2 0x109c0af84ab061a))) (q (q (w 0x1e5c556804701b2 0x394c14b40478f42 0x11c48187930592 0x1c1423481470d7e) (w 0x1c1430c8135028a 0x5160b38d5e808f 0x5142ab858918a9 0x12120a2c7a10f2e)) (q (w 0x5160b3814508d2 0x51e0b48c870f19 0x2cfc23383a11911 0x186a0a3c169028e) (w 0xffc1f6815f8796 0x13642e242978a52 0x1d1c3c88bc30766 0x12ae29483d5022a))))) (q (q (q (q (w 0x83410a83350f49 0x12ac20480cb10a6 0x1c946f383430f36 0x2c3402c85e5119a) (w 0x107c20c8d770736 0x9fc14b89a719b6 0xc6418881470f26 0x1afc02387970f42)) (q (w 0x15940764147828a 0x1aca255c7e51b0a 0xd9c28480931006 0x14ac1d6854701f2) (w 0x1e9410685fb0c9a 0x214c30186050006 0x112c4a68bcf0f02 0x1e4c13f8b5b0e4a))) (q (q (w 0x1b8c0a286bf008e 0x155c20581470f32 0x1e843cb8cdb134e 0x2d6c39240938196) (w 0x200c3d1879b038a 0x2af41c2857d0c8a 0x12ac0498169090a 0x51435f84090196)) (q (w 0x155c0a387990dc6 0x107c3d0879719b6 0x18474340938832 0x4c60a8813081f3) (w 0xcf4325865f0ca9 0x19143d18d3d038b 0x1e641c283ad08fe 0x1e843cb89a70aae)))) (q (q (q (w 0x2acc08b43ad883e 0x19141c882151a7a 0x1e6402387a10f4a 0x34f41c58376822f) (w 0x18a40678651004a 0x83c4a78bcf00ba 0x1e441d98c7d0eee 0x1e7c3d1833d022a)) (q (w 0x1e6402387950e8a 0x5a43c9827f10ce 0x1afc22583ad090a 0x336c0a386e3028a) (w 0x1e6c1e187a10f2e 0x962ab80930382 0x16408b86530f25 0x1c940a88131157a))) (q (q (w 0x7041fc879b004a 0x51c0a286bf0126 0x1e843cb8cdb0aae 0x6043124025883e) (w 0x1e442ef83b30cf2 0x253408a80ad019e 0x18243588d850e4a 0x1d141bb86510c96)) (q (w 0x51435f80470f2a 0x1e5c66d85570dc6 0xcf401283030f42 0x1c9202ec1470f32) (w 0x24e02c805f0262 0x1e6c08bc1ed0885 0x336c2ab87a300ba 0x24c1fb87a10f2e)))))) (q (q (q (q (q (w 0x51c3cc802507f6 0x2b32012c1450d7e 0x269c66d802503e2 0x962ab87970f42) (w 0x47a02ec3190045 0xe1c0128a0308ce 0x960a887970f42 0x26b4422836b0ab5)) (q (w 0x1e5c0a880251afa 0xe1a012c3870f42 0x1c2012c0250aae 0x1e942cf859b042a) (w 0x29640ff8d6707ca 0xe1402387970f42 0x24941224071946a 0x130c29f40938bfe))) (q (q (w 0xe5c3d24131897a 0x2ac13d82c3042a 0x18a434881310b46 0x58c03887990126) (w 0x1e3424183850f26 0x5142698a350d7e 0x11c3cb87a10632 0x1c62ab80250e4a)) (q (w 0x2d420a2c4550045 0x943928791047a 0x96038888d08d2 0x51e2fc836b17e5) (w 0x172a012cde30049 0x86c69241818476 0x1f820c9c193118a 0x7fe005801119ea)))) (q (q (q (w 0x5a1c3c583008d 0x37aa09fc763027e 0x1c5415d8bfd08be 0x6740cb819b0e6e) (w 0xe1e00d83868717 0xcfc56c84c91155 0x6c02383870e5a 0x11ac236872d0602)) (q (w 0x3154644438b8716 0x118423287150e1a 0x49409a89610516 0x11a41c385da875b) (w 0x16921d6c125075a 0x176c2de87cb08ea 0x39ba225c469026a 0x4d41f98cb7185e))) (q (q (w 0x2df21c5c3ad0716 0x3b3402343ad81c2 0x176c2258d390b06 0xe2e09a84690716) (w 0x269c1af43f38e12 0x11941f98e250e2a 0xe2c128870d0b86 0x4d45c3438b870e)) (q (w 0x112e1c3883487e7 0x232c14882a300b9 0x10c402480b105e2 0x4d469081970476) (w 0x112c22984610716 0x4d417884008093 0x1240ce823b1162 0x22c2024c38b0896))))) (q (q (q (q (w 0x66c11d82f10802 0x112c1c581350092 0x1241c386588093 0xe2c268823a8093) (w 0x10dc3e440498092 0x1e4c092858303be 0x1b3a02ec909018e 0x2c632b8329016e)) (q (w 0x45a05bc0250e09 0x77e64781178382 0x1e843cb8ad90631 0x16a43d088988477) (w 0xa8c2368a688547 0x16a411d82f70e0a 0x11ec4938d3c8547 0x22fc3cc838f00c2))) (q (q (w 0xca63bb8047059e 0xbf4194846d0681 0x4540518c5a8653 0xa8c3cd83290d7e) (w 0x155c3ce840b0f22 0x378c11d870508da 0xa8e5a388e90147 0x1bca194cbbf0475)) (q (w 0x19042e38e0d0a2e 0x1c1422e87a1059e 0x1e6c2d4823b0652 0x8ec49d80a30546) (w 0xa8e18c82a30f36 0xa8a194c9530969 0x1521a0c0a3171e 0x12cc16784f309e2)))) (q (q (q (w 0x4cc07083fb11fa 0x14fc18e895680ab 0x16410083750856 0x24944a4813100aa) (w 0xe3c23d86690cda 0x22942958c7d0f32 0x1e7402387450816 0x28c194858705fa)) (q (w 0x1afc1a085570476 0xa8c382814f029a 0x23ec5c388fc80ab 0x28c151834100aa) (w 0x28e2cb855480ab 0x53e6bd8d431a41 0x5c3b181490e9d 0x292412f87748403))) (q (q (w 0x86e110821b1bba 0x602110c3970155 0x60624e849f05f6 0x2aaa11dc88d11b9) (w 0x36046d942a38846 0x284a17dc19d116e 0xe2c3fe8303067a 0xa545d884b30816)) (q (w 0x1e844168bab1492 0x127c24c85830afe 0x208440583850936 0x1c5422f85cd0a3e) (w 0x127c2e588dd053e 0x60440b849d0936 0x223417d429f8476 0xca607586a885f7))))))) (q (q (q (q (q (q (w 0x143a1a0c4490bd5 0x1ff420582190606 0x2ec46a882950966 0x15fc3d0882d1756) (w 0x302424d84990b06 0x205c0cd819d032e 0x208414f88250302 0x23742e685a7033e)) (q (w 0x22b20c0c29f0476 0x160c17d423b852a 0x66c0cb819d0576 0x6060c0801b0f42) (w 0x68439d84bd16e9 0x65e5d08b1510a2 0x1cfc0cb8afb059d 0x23341c2884700ca))) (q (q (w 0x83c018868f00a2 0xc35c801b0e52 0x221402c80b9154e 0xfe414b41978a52) (w 0x66e0c082df0622 0x60417e81131295 0xb7c30d81f28227 0x20fa0cec18107f2)) (q (w 0x1cfa14ac27b04d6 0xa542bf8a97131e 0xe141d481d30f7e 0xf8c4c2873b0902) (w 0x1ca40ce83cb07ca 0x6761fc80dd0036 0x1b414ac8a7085d 0x1cfc0f98a490782)))) (q (q (q (w 0xbf41e583e50afe 0x87c347819d05f2 0xa5e16f83f90172 0x6040f488790b39) (w 0x60443a81f283d3 0x22ac76e873e853f 0x7cc497832f0006 0xc041ec829f10c2)) (q (w 0xd0c1a6805300a2 0x6742ed87330e52 0x7a439d80dd0036 0xfe410f868f052e) (w 0x60416f83fd0172 0x1ccc0cb899883d3 0xdfa0cbc1e9033a 0x7a40cb806d10ea))) (q (q (w 0x87c1fe868f052e 0x60405c82df07f2 0x26640368dba832f 0x6761fc821f05be) (w 0x6340b2823f0405 0x14b403f8b2b030a 0x87c00d80b905be 0x2c9c0ea41e987f2)) (q (w 0x6847148949047f 0x49c49e81dd0c0a 0x7cc37085db070a 0x374065883b0336) (w 0xfe410f884f00b2 0x6c0f480031082 0xb7c2ce8197033a 0x27c45c1419b8302))))) (q (q (q (q (w 0x60429481f3059a 0x224a14bc93d0342 0xa5c0c0813517b6 0xc420819b0ac2) (w 0xb7c065859d03d2 0x65c0ce83f90036 0x1c720cdc18100b2 0x214c13d812104d6)) (q (w 0x1f42090c0cb032e 0x6c4df8121047e 0x68409386051292 0x1b242bf8003127a) (w 0x65c1f383e507c6 0x66c1e580cb00b2 0x8fe1678ba08243 0xe1409083c110e6))) (q (q (w 0xf8c49e81a10796 0x66c17c82fd07ca 0x1b2400180cb033a 0xb7c0f98059032e) (w 0x46c32c412187f2 0x374c3844297826a 0x21044df81770236 0x1b2400182970242)) (q (w 0xf9c0ce80dd0036 0x214a090c19b07c6 0x303c13d819b841a 0x2240e981e91b6a) (w 0x48459581850e9e 0x2e416f80cb00b2 0x3741fc821f0036 0x4864cc8197033a)))) (q (q (q (w 0x224c0e985730121 0x9b41358112833b 0x158432e842f0e0e 0x1f2408a87ab1076) (w 0xe0400d8dbb069a 0xb7c05c81970a52 0x44e09083f9043e 0x7a621789f11135)) (q (w 0x3732135c20f0c21 0x684137826b0566 0xd34029811303d2 0x6c0ce82df1b76) (w 0x37409085290702 0x32c0cb83f9043e 0x2e54029892e8227 0xfe410f852905be))) (q (q (w 0x48408980030172 0x9ec0cd82028227 0x6143a780891b6a 0x44c02c80511656) (w 0xb7c0658529033a 0x87c0cb801b0172 0x44e09080dd07f2 0xfe410f82df1b75)) (q (w 0x66e24385da832f 0xb7c29481e90701 0x44c036826d07f2 0xa543804197832e) (w 0xf2c16783e507f2 0xb7c1c088750756 0x4841a7811300da 0x65c6da85290302)))))) (q (q (q (q (q (w 0x2e416f83f9043e 0x48621e84808227 0x46a089c3fd0225 0x604123411b87c6) (w 0x188c1158b9a832f 0xfe41fe80db0a4a 0x7220cec2df0226 0x67407683fd006e)) (q (w 0x7ca0cec0b90226 0x4fc34741c99296 0xb7c43981c883d3 0x15841f180b90cba) (w 0x7261fc83fd033a 0x6340c781910de5 0x2e408982df01b6 0x2e820c8c181033a))) (q (q (w 0xc41c185a709d6 0x1494089819101da 0x15841f180b90cba 0x2cac1fc83fd033a) (w 0x1c9c09d86e48323 0x72452e8190833b 0x85a0c8c52507fa 0x18244a4812719fe)) (q (w 0xfac23c86730cda 0x13fc0d0845f178e 0x111427d89f10892 0x71c02781010006) (w 0x1642d9834b0a4a 0x6044f2838512de 0x6140c484fc8393 0xc42ce88750392)))) (q (q (q (w 0x25bc1a585b313ca 0x32c29281910792 0x6041fe80b905be 0x7265958ba08323) (w 0x80e0c881c1059e 0x44c10186c9117d 0x70416783c907fa 0xd340e442038322)) (q (w 0x6440e082cf0406 0x122c4f8881c8393 0xff41fc83ed1656 0xcfa101c2df0a52) (w 0x14a440e832f1156 0xcfa10bc2df0796 0x6cc25281b70b42 0xda42ad833e836f))) (q (q (w 0x6dc4f8830106d6 0x85c5538ba509b2 0x2e41e58203000a 0xfe41f681130e4a) (w 0x60416f852907fa 0x26242d58e32836f 0x17f4380894b0f1e 0x85e0c082fd059e)) (q (w 0x236410b851502dd 0xdc0768ba5154e 0xf9c1f18ba10e7a 0xfb40db8561059e) (w 0x44c05c82df0a52 0x7240c883fd07f2 0x1fc46c816e836f 0x1cf41678ba50a2a))))) (q (q (q (q (w 0x3c6a288f082df 0x14a40d3814b0e02 0x9540c08037174a 0x1dc40b7894b0f1e) (w 0x1cf401b80ed0a52 0x2e432e81b70226 0xf9c17e8191059e 0xfe41fe856107c6)) (q (w 0x6441678ba10392 0x52e1e882bc806f 0x226c029832f10a2 0x14a41f683b30706) (w 0x52c5d2405385be 0x14029807f009e 0xff401b83f90766 0x22ac3d340538226))) (q (q (w 0xfb41b48301065e 0x60416f83cb0a52 0x52c2678dfa8297 0x7240db803700a6) (w 0x5be08983f907fa 0x5bc08a84cf1c69 0x6dc01b80530296 0x44c1fc83fd0392)) (q (w 0x46407d8a0080a7 0xf2c029820281f7 0xb7c2454037806e 0x371c1c0405387f2) (w 0xb7c296805302aa 0x4660c0803707fa 0xb7c1e4861b0241 0x1aac1ab41218302)))) (q (q (q (w 0xd5c4cc414b86fe 0x486090814b0736 0x3b404483a91dad 0x2e408c81210062) (w 0xdc1fe83f90226 0x2e845ee8aa08113 0x14c4b7838306c6 0xff459580890a4a)) (q (w 0x186c18c83ca80a7 0xb7c0f9818105be 0x2261fc80370226 0x46616f83f903e5) (w 0xf8c04780ff0905 0x46430d83c90796 0xdc1fc82df0112 0x44c029800501da))) (q (q (w 0x1ea01bc1810172 0xff45ca81c7059e 0x14b416f80b901ce 0x186c1e58037010e) (w 0x57a029c18105be 0x2e9203dc18105be 0x13c42f14089859e 0x39c1fe8a230706)) (q (w 0xdc09480530a4a 0x2240738036811f 0x120c03d8053011e 0xb7c30d83e107c6) (w 0xdc07481190302 0x1ee074803680a7 0xcbc33b822d11f5 0x1ea2044c851174a)))))))) (q (q (q (q (q (q (q (w 0xd34101408f9dba 0xe7404440ff8792 0x4a41b1838106ae 0x1ec02980b905be) (w 0x158424685cd01ce 0x60401b83f907fa 0x44c4798dba8227 0xdc1fc80e705be)) (q (w 0x222089ca9301fe 0xb3c18c81f31492 0xbf41f283cb06ae 0x2e416f80ff0226) (w 0xdc073807b00a6 0x2e6a029c97f07f2 0x22603d83830062 0xe0c018807d0311))) (q (q (w 0x26f405c85290112 0xde01b805307fa 0x174a029c16101f5 0x1074438408980fa) (w 0x3b205cc18107f6 0x14e00d800500a6 0x310a07dc3d90045 0x6041da40ff8036)) (q (w 0x36c61a818e8227 0xbf422e80fa8233 0x4a60b489c68243 0x233a0a5c1810601) (w 0x60442b41558302 0x5be0c089a082bf 0x186a0c8c18111dd 0x6044d341a78302)))) (q (q (q (w 0x71e0c08a08836f 0x21c20e4c18110d1 0x6044d641f38302 0x4e0c080128407) (w 0x22007c181001d 0x60456c40098302 0x87e0c08988842f 0x139a116c1811579)) (q (w 0x60442242478302 0x9ae0c083c684ab 0x1dfa136c1810ef9 0x604556426f8302) (w 0xa5e0c08440852b 0x1aea14fc18115ad 0x60453a42bb8302 0xb360c08c54857b))) (q (q (w 0x1b7a17dc18119bd 0x6046bb43018302 0xd0e0c08898865f 0x26421abc18117a1) (w 0x6046f3437f8302 0xe760c0883c870f 0x39a21d9c18119b5 0x60459f43b58302)) (q (w 0xec60c083b08783 0xd7a1dbc181076d 0x604216435f8302 0xf2e0c08c88878f) (w 0x38421f0c18109c1 0x60443a43e58302 0xfae0c0856887cf 0x4021f6c18119c1))))) (q (q (q (q (w 0x6043c341018302 0x10060c0859087f7 0x18521d1c1810745 0x6042e0441d8302) (w 0xdf60c0837c885b 0x1a52218c1810a81 0x60413844378302 0x10f60c0877484e3)) (q (w 0x2152220c1810bc9 0x6046b7444b8302 0xc1e0c0830688a7 0xea22ec18109a5) (w 0x6040d7403b8302 0x11860c08462835f 0x32ba059c1810165 0x6041c444638302))) (q (q (w 0x11ae0c08bd88713 0x266a058c1810161 0x60410d44758302 0x86e22484ce8303) (w 0x73423fcc0b0f59 0x187435884e50396 0x11fa245c2d905aa 0x122c0fc81cb111e)) (q (w 0x122e08a87da88ff 0xde52c80371d61 0x1266585848d842e 0x9ba24dc1150e55) (w 0x1f7c1c286c502b6 0x210c1b8872b00c2 0xb54169860d06ee 0x91c1ce426f85a2)))) (q (q (q (w 0x1574000856d08b6 0x192c35884df09fe 0xb4416a84e904de 0x148c3f387d705b2) (w 0x160c2c087f30a52 0x222c3f5877b110e 0x9be21080368003 0x8ac01b864907f5)) (q (w 0x1c2a0f8c1f10a4a 0x23840db445b88be 0x127e4f48216893b 0x1e52000c7890001) (w 0x1fca252c0011076 0x115c10f44ab899e 0x7b422d844288af 0x3a43b6445b8382))) (q (q (w 0x12d603e849a8967 0x126a268c8970e55 0x43ca829f01d2 0x116c3ed84a50f5a) (w 0x116c3ed84b50fae 0x12d63eb84a50f5a 0x12943d6845b0915 0x20c46f86268917)) (q (w 0x43ca848b0e56 0x1e5225ac4b50fae 0x126c25a8001112e 0x12943d6845b0fb6) (w 0x1e5424584d0896b 0x544568448b8002 0x454395870b09a3 0x12943d6845b0fb6)))))) (q (q (q (q (q (w 0x12aa269c0010f2a 0x1ba410c843f082a 0x1c2c26987df12a6 0x10ec08a84490e56) (w 0x1641bb864b0cbe 0x12943d684b50916 0x116c3ed86ad0fd6 0x1f0c16b82d505a6)) (q (w 0x10ee00087950036 0x85404a80f30585 0x43ca801b0f86 0xddc32885f50c62) (w 0x1542079c2d505a6 0x1a241578675092e 0x72c60585050f5a 0xb6416a85e909ca))) (q (q (w 0x10ec17382d705ca 0x3cc3f5890f0fce 0xddc325869b0d62 0xe3c50982d505a6) (w 0x1ba409a814d0d8a 0x225c4a9812d00b2 0x1e5407482d505a6 0x105450940f38002)) (q (w 0xb5416980f3071e 0x1b1409a89530dd2 0x1e54074812d029a 0x27543f540f38002) (w 0xdc059840b1616 0x74339857f0fe6 0x20c3bd8627041e 0x3cc3eb808700fa)))) (q (q (q (w 0x16421d801b0f86 0x5343628135112e 0x43ca80e9025a 0x227c3d640b38fbe) (w 0x2cc38540f38fd6 0x189a0e5c49b0167 0x89446681050202 0x1fcc18a80371332)) (q (w 0x10ec00087950afe 0x72c3ed85b30696 0x40403d840c8203 0x72c3ed80010f2a) (w 0x71c22141018f5a 0xd0c1358351068a 0x1f6c38585b315a6 0x15fc06581150fe6))) (q (q (w 0x1eb408087d70692 0x10ec16882d505a6 0x1f0c059872b0282 0x43ca87df0036) (w 0x84446087ea8203 0x18340338651003a 0x1cac0a082d505a6 0x1f7c00d87c30166)) (q (w 0x2332082c0010f2a 0x11140e3c03704aa 0x1f5c1a585b505a2 0x2fd2082c101020a) (w 0x28340d583c5001a 0x1e5421d82d1006e 0x35a43f541ab8002 0x1fcc00e820d0422))))) (q (q (q (q (w 0x1834033857f0ca2 0x50421d82d505a6 0x6c3e180b30e56 0x72e00087950fbe) (w 0x4140e581ab0fad 0xcb2082c1010b6a 0xe0c285889f00da 0xdc188834f008a)) (q (w 0x1160f185230166 0x50416a82d30691 0x6c3e180b30e56 0x1b63ef80010f2a) (w 0x3ac07180450c4d 0x4040fa80010f2a 0x414065806d0fae 0x1fc408a80f2808b))) (q (q (w 0x12f414b83850fb6 0x2144313840b0a16 0x1ec07180370622 0x1f0c059872b0282) (w 0x14a40fa87df0036 0xb3c00087950f16 0x11fa036c43b008a 0x1e5400d87c30422)) (q (w 0x15fc3f9407b8002 0x1ec3f58b1501e7 0xb3c3f3829f00b2 0x1b6022806d0876) (w 0x13fc0d08d7f1189 0x1ac43f585e90c8e 0x192c03d87f30bce 0x1834033857f0ca2)))) (q (q (q (w 0x1f9c167806d0fae 0x10ec16a82d3008a 0x14da022c0b30e56 0x1ac434884e51a52) (w 0x210c1c6864b124a 0x191c18887eb0fae 0xb54169857f0fe6 0x14ac0d687df05b2)) (q (w 0xb3c45484bd040e 0x43ca843b09ae 0x12ba036c0450ef6 0x1e14093407b9d16) (w 0x40631886090586 0x16403f83770fad 0xb5416981e1125e 0x752082c0010f2a))) (q (q (w 0x6b45d0803700f6 0x1fac5ab86c480f7 0x210c02f81ab80b2 0x41403d87d706ee) (w 0xb4c328857f0fe6 0x1cac3ef843b05aa 0x43ca81ad0166 0x1f9c022877b0a56)) (q (w 0xe3c0d5407b80da 0xb4c1b883771086 0x255c6c8410585aa 0x1b141068b570fd6) (w 0x1d4402c805f0412 0x2494348872b05c6 0x6b429581050afe 0x2cc3ef80450ef6))))))) (q (q (w 0x17e21d80010f2a 0xb0c15d820d0349 0x2e4413d82570526 0x17c09380cb11da) (w 0x50421d857f0fe6 0x6c3e180b30e56 0x43ca81ad0fbe 0x1f9c022877b0a56)) (w 0x1ec304863100da 0xbf 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,548919),(1,1425454),(4,98967590600839),(7,98967590600843),(9,98967590600851),(11,657604719695413264),(13,1581239),(14,1072111387911702669827462397966),(15,136905372737741),(16,11143157508501051662378),(17,121510666289266),(18,123707273224246),(20,123707944271896),(21,1950137255880548374),(22,87421711728785),(27,1769679),(28,14497235079),(29,8302030243599738224754),(30,673463562802440916150704545799),(32,1008923428546789520),(34,15032934447),(35,12214255649),(36,1013431422663155745),(37,128102769434758),(41,7121154867514808877195),(42,119309226369078),(43,1121499123834839191),(45,34155991763780352531103776),(46,7084391984855759577152),(47,15033032771),(50,36573585072016539659739153),(54,15033262147),(56,1013409982253522998),(61,28992864323),(64,75263897236610637752328288),(66,8634008573885799587975),(68,932351236409368715),(69,12281446446),(71,5030488226035647576346263380418592),(72,15100739608),(73,124829560228981707861385233),(75,927847637989056527),(77,13429720619805338624043),(78,995405481832267830),(79,118761551487123),(81,1103501218133999731),(83,8597119583838906024081),(84,136905372598445),(85,75264192533143952200892568),(87,1121502421430042769),(88,1017933924792713330),(89,15033688131),(91,15100985398),(92,8781627574014608334990),(93,594279228978066643760893263987),(94,34155733468823776454246414),(95,123707608981677),(97,99516541018265),(99,102816619421760),(100,995394484165582994),(105,41543324320949685054863558494808039456),(107,8782530966338077492384473463119886),(121,16643940419),(122,12953313433),(123,50475051297868320851886094),(124,264946674421302480245042307089),(125,8154442781860782784658),(126,8117544761522809675927),(127,869297544500691095),(128,8782872670736502354517274006904854),(129,1121515066753458342),(135,6715326495144419672203),(136,14351864159359312584710),(137,123708078530705),(139,14765744242),(140,7969772646700835553418),(141,959382729845350548),(142,990909026748571801),(144,8154411253364453253266),(145,990893634995093661),(148,1013428677173059741),(152,911199133143421478429101522998),(159,67705232996282978609143839),(162,1013431426018943090),(163,8302025737799812227225),(165,116561924391106),(167,75262753470915827012436113),(169,5071218968805516983999274190823538),(170,1013423728632266905),(175,119310703411353),(178,873798944634888330),(181,106114684493969),(182,8634062628076712550547),(183,121510129442966),(185,136905372598448),(189,80273610948643),(192,1121528812863365295),(193,873790146729820294),(194,873792345753075846),(195,873796743799586950),(196,124804368777350),(197,1121524414414266518),(198,873791246241448070),(199,873793445264703622),(200,121510733349058),(201,9187564045975093166253),(203,106115422748786),(205,65289668969503738597408801),(206,6862900447730471485473),(207,16846291034),(209,91277588972940015912173602),(211,1013426478418354370),(215,1085468677548400754),(217,819750800968704134),(219,123709622419650),(220,837768498751094899),(224,14698569842),(226,101253441057952751914991695),(227,121509928059074),(228,9150666055327558467782),(231,136903694680245),(232,34155991682703462462791694),(233,711652313672458273),(234,15570952358),(237,86869069873182),(238,14508844018487257410486286),(239,120408737988662),(242,837765199746654346),(243,1053937981860438154),(244,67705675727151245697269793),(245,1053944579064422538),(246,16846119026),(248,1058459724100780146),(249,8781627576767011668110),(251,9002934455858055454877),(255,8265019652512937033761),(256,67706930105748257946779681),(257,1121520016837673154),(258,1053962723153895571),(259,124258102993071),(267,136903761952962),(268,1008889885924794401),(269,16711041117),(270,130855776837774),(271,9224493554121961963714),(272,75264524646608067821486232),(273,7969808679346279465096),(274,120410416005267),(277,15772442738),(278,1085491220019953824),(280,8855364976076176875535),(282,1121499123901980838),(283,7084382987553988771984),(284,12282224655),(285,136904768413849),(286,137453719216242),(287,128656753344627),(288,117269494288334069109948482),(289,15839494258),(290,827030392408090240864179445777),(291,1121516718302707826),(293,38884340833215619192012538881155252238),(294,100617327632498),(295,7158178972145177116786),(296,864778000343957537),(297,819754100241612915),(298,121510599205058),(300,864778549764112448),(302,1116998822540869784),(306,19647073926784454924361742),(307,9150638968849547518027),(308,1121528810648805542),(310,75567051303471097797288130),(311,16711950543),(312,75567051150331116133040242),(314,72543555996151479748706418),(318,554652149332885408491537424398),(319,1116998272919207993),(320,10551893420373096783894),(322,1085491219147538592),(323,1008926723255050264),(325,1008893188419813409),(326,102816686727315),(327,16644300855),(330,121509458231453),(334,75567014301872916666777752),(335,13892763790),(337,123709152288921),(338,8043645194136902647841),(339,1072128616654514500039738646542),(342,105563720744993),(344,5903674262249672941592),(350,120410617741506),(351,6711361570),(352,34155991687204313848086545),(354,13577312604387052888081),(355,8043600154838469697559),(358,1013426478418247825),(359,15705333875),(372,16711901397),(373,67705749572681483053834336),(374,136904365981810),(375,9150422813657874776121),(378,747788326878469900157426458666),(381,842273747646120104),(383,65288746551229761329422474),(384,1121502972192465010),(386,179225227747334),(387,1121520016770482290),(388,9003074067446503940253),(390,13490135175),(391,123707340349585),(393,12322785372643577421855),(394,136903090692231),(396,16644489331),(399,13577344132335169568802),(401,932325396946477086),(403,16712081603),(404,837770147750010995),(405,7158165463546727645322),(406,8855446081008154804368),(407,119311240388750),(409,4178651795082777512440015679045646),(410,8892384605701536342192),(411,1080987069696835665),(413,824246153520488583),(415,16643448862),(416,12987503185538090393632),(417,1126020316923494557),(420,23879015370789649801011222),(425,14496743559),(426,9224425999577929302130),(427,102816619495563),(429,123709554925713),(431,1013428676434583697),(433,1071970524526592142),(434,72543851207121350220185715),(445,13577312604387119996975),(446,8781645594464123109490),(447,1013423729303273619),(451,1013430327245922507),(452,8302007727799819042973),(453,121506236358689),(457,279803768244540444497489870862),(458,1121528814205935832),(459,136905372663977),(462,986407079878688882),(465,9187491965286881665169),(466,1121523863920246935),(470,1008893737839968352),(472,1085484072456175761),(473,1013431426757443741),(474,1013423729303634080),(475,1085498367852290248),(478,8265136755452319170704),(480,1013431425616593053),(482,981904029939548275),(483,1085491218274820249),(485,1013424279059447968),(487,16712032370),(488,124808731189362),(490,14161174642),(491,120410684416114),(492,981901281160478835),(493,6863013045421898522739),(495,34155991687204313848209440),(496,123708078497937),(498,98967926169768),(499,954878033860771985),(501,136901748514985),(502,98967590600871),(503,75565981221160990882988110),(504,279798327561762288056119066655),(505,10671513633),(506,14698127393),(509,8781668109163657871534),(512,9187433423991565901959),(514,67706967183888381087309848),(520,8264825924603047305240),(523,121509860950130),(526,1085466478256726191),(533,136905372573872),(534,1085489020862480498),(535,932336391861395571),(536,8781668106413201014952),(537,34155069282441135797829663),(538,1130540411775557798),(539,132506923630792),(540,9187559533578030284881),(541,933955),(542,1121528810447405224),(544,8301971691855974490269),(547,619036216079383442504510865422),(549,113810125013137),(553,9187564039927376658592),(555,75567051190868460850184386),(556,14496817287),(558,1013431425213636723),(560,75264524615085619342999709),(561,58638805916562366032650377),(565,8302007724501284159645),(567,14496768135),(569,132505111232681),(570,1013431426891849922),(574,1945599024791339022),(582,136903090864322),(583,138003944464498),(584,5030631864862641888711763043631238),(588,136905372590274),(590,8670983143870552391874),(591,9224493553573078646978),(598,824246703410528401),(599,9187528012229667905686),(601,120408805466226),(604,4868357728522676066388554661232682),(607,132506923630800),(608,197920146923592),(610,614085967080020912123780710544),(614,136904365957321),(615,16711909490),(616,123707340349597),(618,9150593953747551846433),(622,15938495839775165251601),(625,12987016787981637378080),(628,16712114290),(631,136904365719666),(633,138003944398963),(634,619041959399944847107890200714),(635,117108257243250),(636,136901681406105),(641,4021867640762111950914),(645,71938761044959085263569035),(652,132506252238926),(656,1085463728604979342),(664,34156139369260888915304480),(666,102266796138554),(668,1121528809910419486),(669,827030392408090240864179445774),(670,14765695090),(673,136905641074802),(674,24181431311148993462222862),(678,131957100290162),(679,75264413966149124732862617),(681,15237492522483032907790),(684,137454054760643),(685,136905037152370),(687,1121520016971898994),(688,981903480251269235),(689,123709018079385),(690,927828394523099279),(691,124258908258418),(693,1121528264315510898),(695,16712040562),(696,119861264588915),(698,1013428676904624273),(701,708167596529302768272017711126),(706,16711606425),(710,9187564045975093166254),(711,14094360711),(716,123709756276893),(726,120411020378226),(727,837770146676269171),(728,136903694753973),(732,1126002721851334798),(733,119860794826867),(735,131957033476281),(737,1008911880117485601),(740,45944568216195854193926161),(744,58033826439365945212018721),(746,9224245841297908424861),(747,136903829078130),(748,1080964526017429616),(749,1008911880251703329),(750,1823994135250616326),(752,27448344610),(755,3547439),(757,12987016787981905813536),(758,1794223),(761,1126032409604898846),(763,7140022254965532469084536254709792),(767,3383583),(768,72544183090809514660061227),(771,3514655),(772,3547423),(773,14499591248083033849922),(774,12322780866295170981919),(775,27112800290),(777,114363102011527),(779,3350823),(780,14765236257),(783,589322330480304826479157575814),(785,8670942605975475314822),(789,1085496714558021798),(792,3547457),(793,3187015),(794,8892402627796627103889),(795,1126028564804149405),(797,224308426063926),(798,14942313105852063088706),(799,15052993570294320398402),(800,136904365695145),(803,136905372745894),(806,3481935),(807,127556637876399),(809,123708011438230),(812,864778000343892001),(813,297135835857880420980431011864),(814,1103501769634365555),(816,123709622419576),(817,86441110935733452277014553),(818,123314123386405014953541657),(819,80273610948709),(821,6863013045421294633075),(823,586850375942205011821372760096),(824,1121527713351794855),(831,130855843946574),(832,3383659),(833,136904365760681),(834,136903829078071),(837,12322933991431280402446),(839,711649014735487006),(841,136905037152437),(843,12550561906),(846,1080944184179867760),(847,85771705991302),(848,1116972981198831736),(849,1433714),(850,74962256307207518639456371),(851,1058442130840871051),(854,1974386),(855,136904768422002),(858,8338874179505261527154),(862,120407999996018),(874,1008927275696242721),(878,136903694680178),(890,129206173671538),(893,1126023616599269515),(896,1117024664151515251),(897,123709018071197),(899,136352327688256),(909,9150593972440189042721),(912,1126020867820200075),(913,16712081601),(929,136353267212366),(931,819735405792378934),(933,837749804301860922),(935,864771402066083904),(938,14698520690),(939,1071971074416238727),(941,927821796849270862),(943,981864992377716826),(945,1008886590141939808),(946,7490242865328479584320),(947,39881383643377746458808254021031510048),(948,1597596),(949,1013427024885424281),(950,14698070130),(951,873801141309194354),(956,6863017558368448749683),(961,12987485171139580911648),(964,1433655),(965,124258706972807),(979,1117012566839050271),(988,119856365101171),(998,7785363769252576936051),(1001,8781668094868395991155),(1010,14094033031),(1015,8265069173412978876431),(1016,279805884528870633537433624608),(1025,120960977551474),(1032,8855364983772758269967),(1038,8781605056019625951374),(1043,12953452577),(1044,9150666055327558344870),(1048,67706967156870089911959585),(1050,1008911880117420065),(1052,8855365002463449587776),(1053,12550856818),(1056,1080969473349263407),(1060,279803768576604373966018437152),(1061,1126007121710071922),(1062,136904298856608),(1064,15571108047),(1065,19647110820264355939139598),(1068,3383599),(1069,12986944725439260139551),(1070,279803768576604364068803043350),(1071,9224493551923542573170),(1072,8855148803293056737310),(1073,8375799207145401213042),(1074,1013428676904345745),(1075,1925234),(1077,932345738918355079),(1078,1925175),(1079,7121280982050149761170),(1081,134156593750236),(1083,990879889489076371),(1085,34156139369243293977493518),(1086,11806425149669892284448),(1087,10671472673),(1088,118757927313522),(1089,2482463),(1090,1949810),(1092,127556637737075),(1093,1974327),(1094,2056306),(1095,11142315338119512449038),(1097,1008911880251637793),(1098,119307682406455),(1099,12282224782),(1102,14027399318),(1103,1974459),(1104,10551974489564368805902),(1105,1080959577744744497),(1108,127558516924591),(1109,136904768684146),(1111,869297544836251801),(1113,1532082),(1114,10738720921),(1116,113811198836895),(1118,3514721),(1121,1085491219751575712),(1122,136905372827824),(1123,96217939026065),(1124,833266548525621398),(1126,13960339658),(1128,1022417731398590602),(1130,1126020866075107488),(1131,14698537165),(1132,70730204160225930347110542),(1133,34154552733070276633559054),(1135,113811735601266),(1136,1058469621383405766),(1137,100616052662419),(1138,136353267761230),(1139,120411019985010),(1140,1532079),(1141,106114617548960),(1142,100617260753046),(1145,113810192195723),(1146,824250001945419890),(1147,14698537074),(1148,136351656951838),(1150,716152614362857526),(1155,747778050492341194612722188326),(1157,824241204979908742),(1159,1974507),(1160,1597590),(1161,113811198828694),(1163,136352328237120),(1165,136354475720800),(1168,1949915),(1169,824246153520504977),(1170,3383631),(1175,100617059385486),(1177,132504104575136),(1178,15973507238),(1182,14508844000472858901004302),(1188,3481969),(1192,19647110820272602746191886),(1193,10671595673),(1194,16779010243),(1195,65977744687138),(1196,137451504345269),(1199,71939720181062681064751242),(1200,711654513233231905),(1202,9150512881256066572303),(1205,137453114974355),(1206,74960559017599351705911430),(1211,14698561693),(1212,109411771653779054783848495),(1215,1925327),(1222,1080943079768596527),(1225,130855844044995),(1228,13893189774),(1234,129207717552333),(1239,1116998273120706712),(1240,7084387452663326171179),(1243,136905372664021),(1248,87971601719435),(1250,10738720903),(1254,123709823721632),(1256,123705729622158),(1257,123705729622155),(1259,932333094467453067),(1260,113810192195729),(1265,15772115083),(1268,137453652033741),(1271,1013430876196315281),(1272,130855911104678),(1273,136904298872982),(1275,123709890822338),(1286,14094557334),(1287,589322330480304826479761670288),(1288,1071985919098839245),(1292,132506319249577),(1293,9150666055327558607046),(1294,14765744338),(1295,16376365275),(1296,5866749245605387747352),(1299,113810125013131),(1304,34156139369260888311283782),(1305,111225344855148633803726895),(1306,136904298954960),(1309,137455329779923),(1310,116010826260627),(1316,136905574195416),(1319,66498742309027761852973202),(1320,7637740263871517638790),(1327,12323397906178733899855),(1335,14094090375),(1341,136903694753961),(1344,842273746773524627),(1346,16175087817),(1347,136905171419337),(1349,129207382008015),(1350,87971601719431),(1351,137453719216203),(1352,9187523508080217759918),(1354,137455665381557),(1355,34155991687204313848217632),(1359,12323893258702270578760),(1362,130857051955366),(1370,70427898814747242860322966),(1372,7158178974346951868550),(1380,15772385453),(1384,12282232991),(1385,16711753878),(1390,14497013895),(1393,1925339),(1394,137454725857453),(1396,1121523865061171353),(1397,87421711687819),(1398,136903694672025),(1401,136903694672041),(1402,137453719101613),(1403,14765744237),(1405,235),(1406,136904768413877),(1411,869297543158374545),(1412,7969714102104837218440),(1414,1058460275534569670),(1415,1053962173532463308),(1417,34155991763778153507848224),(1421,136903694557337),(1424,1121523862846480534),(1426,1949883),(1430,10671472775),(1433,1008911880251736097),(1436,8043600130098720235574),(1437,6752310067928769839134),(1442,819754099772031030),(1446,15772115119),(1448,981884778284761119),(1449,981886985562406943),(1450,14765744330),(1457,106114214731921),(1458,106115020038177),(1459,106114483224721),(1460,7637771781922016583734),(1464,1126006572021186719),(1466,34155991687194967395319822),(1468,824246152782233734),(1471,873796744135131270),(1475,10738720915),(1478,74961665934849711506137249),(1480,101167352111254),(1487,1071952929722818609),(1488,15168299174),(1490,1017927327454445702),(1492,8855274904080005603375),(1498,9150666048727602815144),(1499,1630414672719790122),(1503,16175030477),(1505,130857051480199),(1507,1008893188419747873),(1508,14698496157),(1509,12550856851),(1510,16779141295),(1513,8117522254519789093010),(1521,927828394320977935),(1522,13577312602188029493265),(1527,7600923336362504347663),(1529,15839494331),(1530,9224245837999104934022),(1534,837768498281513018),(1538,810742502202261534),(1539,5866767257255587995782),(1541,1532074),(1544,864779649812734016),(1547,1071958427885191337),(1549,122407096840666035289055247),(1552,9150233644879191466009),(1553,9150566928848098377817),(1555,869294794446463030),(1557,12322906976431257542726),(1558,12322906976431257542670),(1559,101716973584541),(1561,1121520565922242707),(1562,1769667),(1564,824246152782291087),(1566,62266099893245867210129542),(1580,71939720181063231424790694),(1590,1925295),(1591,941344690761965702),(1594,9187347845151808798750),(1595,129203220398110),(1598,2048175),(1600,8855364996965891448886),(1606,7600878300365559554063),(1607,121510733201462),(1614,1008911879848984609),(1624,932345739924988051),(1627,106115221414045),(1628,123708011438222),(1630,1080952431926517872),(1631,8781582531422674206864),(1634,13087727775),(1636,15089733908563597926423),(1637,589321724873593299405102047376),(1640,91277847339953085911261201),(1641,102816619479187),(1646,124806650757288),(1653,8855364983771751915550),(1656,8265069192108837552161),(1662,100615985537177),(1667,101167352037511),(1668,101167352111263),(1669,1121521114201645228),(1675,828762948898177171),(1678,8265123242997524987979),(1679,819754099772031091),(1680,98967590600860),(1681,1008893188151312417),(1682,9187564040474582171816),(1683,9187564040474582122543),(1685,1008905284121591904),(1686,1085468127255675049),(1688,8633913996085943459883),(1690,136354475171936),(1695,702645114417979425),(1696,10537304097),(1697,106114483216529),(1699,1008926169741352991),(1706,6863017558368784269427),(1707,2656650938473884303366),(1712,13577312602188029632529),(1714,87971467567251),(1718,120958292828307),(1724,3689646084755191750662),(1725,136902151151776),(1728,950361788171845811),(1739,123706803478673),(1740,10552217697139460145183),(1743,11142189240628413808657),(1745,614076899472173896322188918918),(1746,1121524412534620214),(1754,7158165463545855164550),(1755,7600923328665922953231),(1758,10537304157),(1760,279803768724178326555694850080),(1762,16644489372),(1764,119859250954271),(1765,981890284366577728),(1766,981886983012081680),(1768,70424098393610353373347857),(1770,1523770),(1772,1008926175781453855),(1774,136905372663992),(1782,1117012566838542367),(1783,9150639005139001606187),(1788,16107659376),(1789,136354073067610),(1791,12482994207),(1793,16711950531),(1796,1080962878159519856),(1797,981890284365807647),(1798,1126036812148326581),(1799,136905372598477),(1803,1053963823471001807),(1805,12215091315),(1808,9150639005135377129515),(1810,702645114417717281),(1811,1126034063369257141),(1812,8855491099955487432747),(1813,8855121781696299016225),(1815,7600896314764337471503),(1817,119859250970780),(1818,136351925583930),(1819,1008926175781961824),(1822,837753099681783832),(1825,1013431426891710658),(1826,136355549462640),(1829,711654513232846881),(1830,1080966172667240479),(1831,614090803816393593364407206022),(1832,1080949678986109007),(1833,106114483200145),(1834,1080983769819512863),(1835,8043591158639565955103),(1837,972892981723054215),(1838,136903694672053),(1841,1013430876934512799),(1845,8634085138376321482785),(1847,810735904394248338),(1851,864776900563828769),(1852,131405733748886),(1856,113810125013127),(1857,13892837511),(1859,264946674421302480245042307086),(1861,124806851911818),(1862,14496686215),(1864,136349106462736),(1869,981897980947972174),(1873,136355146809450),(1876,136355548913776),(1877,1121502422235340957),(1881,136355146899562),(1882,878307482668359705),(1884,1121528811319795872),(1885,8265123235304366096417),(1887,1121528812863414441),(1894,100616052662417),(1895,136354475810912),(1896,8855419053355559501905),(1897,106115020251296),(1900,2048046),(1902,36574175444396339576037408),(1904,1925166)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577967 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10ec5a687cd1419 0x1e54022877b035a 0x1f5c03687e70002 0x10bc745406d80be) (w 0x32c09380591742 0x182402f87d700da 0x1143bd81ad00f6 0x2cc39581410876)) (q (w 0x43ca801b0f86 0x5cc07940458fbe 0x84436287eb0772 0x1f0c00e820d041e) (w 0x1e5400d80450876 0xd24065805f8002 0xb5416983770ca2 0x1cac074805e80db))) (q (q (w 0xb4c1bb865100da 0x17e000879505aa 0x18439589d10d89 0x11402f805900ce) (w 0xdc20c81f280bf 0x3ca036c5290622 0x17c3eb80370842 0x1c2a02fc0450876)) (q (w 0xb44210848308ba 0x3cc02281350876 0x17e3bd805f0876 0x1b1203dc0f30875) (w 0x83410a82090132 0x4d46aa827b152e 0x12042418103070a 0x12f44fb87eb086a)))) (q (q (q (w 0xb3c4548aa50c8e 0x6c3e182d115f6 0x173c0d680450876 0x17c29580010f2a) (w 0x23a402f400180f6 0xf1c1df40018002 0xf840aa8147090a 0x52a022c469139a)) (q (w 0x4664405f8616 0xcec575874e80f7 0xc746ab40999246 0x217405e80ad004e) (w 0x52a013c00100ce 0x1bc09940ad8792 0x2ce2bf873e80df 0x1ca2079c14d1d99))) (q (q (w 0x74c37386c3026e 0x1cb475a86ea820b 0x51e00a81fe826f 0x1f843e281490d8d) (w 0x55607182248293 0x3400389231879 0x27bc0db41a581be 0x460d81268357)) (q (w 0x74e68b8d548397 0x42a0f1c3111435 0x108c0b18b090386 0xf4c4bb410b8182) (w 0x225444041c38e32 0x32f46b2871883e7 0x95e0d688f483ff 0x32c4135c5830f49))))) (q (q (q (q (w 0x3de13d80f6852f 0x1f3471588a300b2 0x2834225829f147a 0x6c3e882970006) (w 0x7fe15581ff04d6 0x7fc135c3d51419 0x160c0f941ff81c2 0x85c05181f683e7)) (q (w 0xa2414984031c12 0x2b4c0d68d090f9a 0x540d282571d52 0x7cc3d280df0556) (w 0x1a5a051c71903fe 0x7ce05187bd0b06 0x254442089230e31 0x334c063827b0342))) (q (q (w 0x7cc3d2801b051a 0x4cc001813500b2 0x1ef407088e9170e 0x119424240a38146) (w 0x42ee40c78796 0x7de000863c83e7 0x182a0ffc0010c7d 0x408842578002)) (q (w 0xa5e00085028223 0x199206bc00101ad 0x46bc42af8002 0xb46000865a8577) (w 0x194a000c0010481 0x16a42ac424181ce 0x3402942d387c2 0x866238821880a7)))) (q (q (q (w 0x26216ac51b076d 0x6c43740998036 0xb66230845285af 0x1242171c01b1b45) (w 0x14a440e42e58036 0xc760068e6e85cf 0xcee01b83c51419 0xd1659082890749)) (q (w 0xd342228011038d 0xf442c741c78b52 0x7fe2f081fe8693 0x19aa134c1ad04d1) (w 0x7dc33e40eb81d6 0x95458641f78982 0xd364d887ce8697 0x1c9a1a8c5c9002d))) (q (q (w 0x1ad20a0c7ab0282 0xdc60c282df0312 0x7ac29185a709e9 0x6242c18797040e) (w 0xdde0c282dd05b6 0x81c0f586f503c9 0xb6c0c4837706e2 0xafa0f2c18505ba)) (q (w 0x5ee155866702f6 0xe3422341e583ca 0x30d421180ec83d7 0xc844ab43719222) (w 0x2e421bbc66909c6 0x8cc23943839192 0xdde1bb85368467 0x8863d28da50441)))))) (q (q (q (q (q (w 0x28cc2078413052d 0x19cc34c84e308f2 0xe34033821101ae 0xe963278002852f) (w 0xede0d883170975 0x9721dcc01b0631 0x4d41c58cb70246 0x11c09d833e8247)) (q (w 0x394c63a43bf8036 0xf4620d885e878f 0x392c16483c71a45 0x2e1c7558e6e878f) (w 0x53a206c3bf026a 0x103409a83bf015e 0x53e18e8350815f 0x27140a7440d8f72))) (q (q (w 0x2bc69f8eab170e 0xefc1e383bf026a 0x2be23881350276 0x2bc36d84710821) (w 0x4ec202819c8277 0x4ee23880af0db6 0xa1c0918eab0819 0xac443f8b8708e2)) (q (w 0x4ec05786d9026a 0x2e1c746814e8247 0x3aac09a82b110fe 0x53e057813b0db2) (w 0x226044808306a1 0x3aac0a7841b149d 0x11c414381230046 0xac45c3887f0112)))) (q (q (q (w 0x2bc09d81350db2 0x32dc446829c829f 0x48c0448023029e 0x1b645c382b110fe) (w 0x11c405782870276 0x2443784089826a 0x2be5c382ea8123 0x4b41d68c2f0639)) (q (w 0x1c4c0448135196e 0xfe42b341238112 0x160c03b80231cc6 0x38416b8a8d0312) (w 0x53e2c180b08277 0x4bc07081890276 0x48c00d80470ca6 0x5ea09dc135151a))) (q (q (w 0x4ec546817b970e 0x4ee09189d3026a 0x398c0cec421067d 0x1f40288125082e) (w 0x6c0238123025e 0xecc08f407d826a 0x11c2c1807c850f 0xe6c1da407d8036)) (q (w 0xa760918135018e 0xa7465c82410119 0x1f409d81f50246 0x4ee2c0804680fb) (w 0x198461a42418036 0x90403e829d85e6 0x160414e407d8246 0x906091801b008e))))) (q (q (q (q (w 0x121c120838b0075 0x22e40918e63026a 0x1f603e8003026a 0x11c03e81250339) (w 0x244203ec1230036 0x44c005801501da 0xa6418041238036 0x34ac2c18ecf0fc2)) (q (w 0x209c11782290246 0x1f4044801b008e 0x67620f85748247 0x1c344fb81ab0905) (w 0x48c145819d026a 0x11a44b0412380fa 0x67603e81231a46 0x10842c08c210e7d))) (q (q (w 0x48c691819d0906 0x4d4044809100fa 0x51203ec01b008e 0x120a044c3c10b76) (w 0x48e211809188d2 0x48c21180490905 0xea024c13500fa 0x108c2438483006e)) (q (w 0x1f409187690092 0x14c0c6403b826a 0x2d8c03e404981b6 0x5160b5807c8247) (w 0x5ae03e8135160d 0x337400d814f008d 0x30c5fe8c051cae 0x48c09a807d02d6)))) (q (q (q (w 0x2d9a061c1450452 0x1f45b18d21026a 0x30e03e8b650186 0x48e03e803b1062) (w 0x2e614f80b9006d 0x4400a813f0e59 0x35045e3413f8016 0x7a20a2c03b0186)) (q (w 0x2ad2004c009001e 0x10a457482a10092 0x101c017804a801f 0x14c08c402f821a) (w 0x2ba40078009005e 0x4fc09a84290542 0x1f40a280c10246 0x2601d80c3178e))) (q (q (w 0x1352007c3470685 0x30c00d80470b02 0x1f407a80090076 0xbe09a89c48013) (w 0x102201dc121023d 0x4b2024c407078a 0xe44743404b826a 0x10c74680a080a7)) (q (w 0x121c449407d826a 0xbc004813500fa 0xbc00481350336 0x1cc01d87e480fb) (w 0x4d402180a1000e 0x224c599800b02be 0x24017807d0846 0x3060a087b48077))))))) (q (q (q (q (q (q (w 0xec2ed828704a1 0x2c004813500fa 0xf04241403b805e 0x41444986590846) (w 0xbc0058009026a 0x94203ec03b0662 0x1f402185db0226 0x10e017800b0012)) (q (w 0x41416684190711 0x2c004813504a2 0xf9203ec03b005e 0x30e104820b037a) (w 0x11541e080fb1cb5 0x1c06281a70906 0x36c084803b0016 0x10c09a807d0846))) (q (q (w 0x4340648482821b 0x36c21182230212 0x10c003813500fa 0x1f400486d480fb) (w 0xe40a58121005e 0x3141f38007061a 0x10c09a80db0212 0x1f44498b330bb6)) (q (w 0xec0058009005e 0x2c12a86d48073 0x1f401780390076 0xfd4599402f8012) (w 0x115430c40398012 0xb4c32c403b8072 0xe4004803b04a2 0x2e1c017869e8073)))) (q (q (q (w 0x2704712403b826a 0x1c2409a803b116a 0xee09a85990012 0x20d406c8c070255) (w 0xbc00483f50b86 0xe401d8135170e 0x170c06c804a8073 0x4d4057403b8012)) (q (w 0x86412c40438076 0x10c025800901b2 0x132021c03b15d6 0x12e05080a5037e) (w 0xf54167834b02bd 0x28345d280370622 0x52464e802f04c2 0x238c023404d8012))) (q (q (w 0x22e40178763009a 0x2464e80d913ae 0x2e1c2e8404d826a 0xbc09a89d7009a) (w 0x1360048c9d01b2 0x2401783f30401 0x124185829480fb 0x134011807d001a)) (q (w 0x2464e80d90292 0x4d40218039023e 0x224241403b8076 0x2882021c1b708d6) (w 0x1b1c48882a30286 0x2416f80110f8a 0xf8c0a5404d805e 0x39dc06c82a3113a))))) (q (q (q (q (w 0x6dc24180090086 0x39da026c135009a 0x4d403ec8b50012 0x119c02640898e06) (w 0x1f40448135023e 0x13601d8039026a 0x1a7a03ec135090d 0x22601783f30e06)) (q (w 0xd7a025c41f0095 0x12b409d40a1986a 0x2840db8661002a 0xec09a8089075e) (w 0x6dc1af4089809a 0x1340448011075e 0x12c24340a18076 0x4d4034802f0ac6))) (q (q (w 0xec02680890142 0x241ad82508077 0xebc00881b70076 0xb3409a876a8097) (w 0x2415680110096 0x24156404b8076 0x27c4b6404d8076 0x4d416681b70746)) (q (w 0x1a61d7802f0012 0x1a409b84231869 0x541b840698012 0x134034802f0226) (w 0x31ba025c03b0096 0x4d406a8b090216 0x1d3a026c423005e 0x5e3478017027a)))) (q (q (q (w 0x196421181350121 0x2401d804b020a 0xda443b83d88097 0x21cc1dd406985fa) (w 0x2261ec865d05fa 0x219a048c4631611 0x71461540898112 0xa5404880891cd6)) (q (w 0xe1409a83c307ee 0xe475d88931666 0xc9416d830319e2 0x2401d804b0bb6) (w 0x2401d86d48113 0x176c06e808902de 0x22601d80090096 0x16042c184cf0e35))) (q (q (w 0x2ccc16d82950012 0x2401d8089008e 0x90a044c04b064a 0x2ccc09a840900d2) (w 0x176c0af836b04aa 0xe409a80fd0012 0x176c12a80891666 0x1a6004803b0096)) (q (w 0x24609a811b07fd 0x1a41ff80fb0da9 0x2401d804b028e 0x24204fc0390112) (w 0x1a4599809f018a 0x12c2ed8089028e 0x101a048c0090076 0x224034809101aa)))))) (q (q (q (q (q (w 0xec02581470bb6 0x57c01b404b8012 0x176c4498147073e 0x1a6025803b0012) (w 0x440d383c10239 0x41432c804d002e 0x12c03483a90742 0xec0178009026a)) (q (w 0x31a00bc07d0023 0xa52017c5db026e 0x2ccc61a80230ae2 0xdc00480170072) (w 0x2400b86d50076 0xa5436a40178076 0x108c5998147084e 0xbc004803b002e))) (q (q (w 0x2409a803b0022 0x94408981048013 0x5e02183ca8023 0xb4073814d02f5) (w 0x29445d2402d95d6 0x175a017ca8d0312 0x1d1c14785830162 0x2e1c575802f0312)) (q (w 0xb4079814d151a 0x10a415086dc805b 0x6c3d185831d46 0xe60338446805f) (w 0xee1e980e10805 0x1e8a021c1ed18f9 0x156a025c01b0f12 0x11241c288cd06ce)))) (q (q (q (w 0x17fc334847708f6 0x218c39c80d1024e 0xd8c1fd8059059e 0xc44246840b0836) (w 0x1e8c00487e9006e 0x12c01786f70036 0xbe41ce402f8a52 0x27a4026c21704e2)) (q (w 0x1fa42c180698382 0x1f62db801b0f46 0x160c44a87550739 0x22401c87388113) (w 0x70441783d1071a 0x1eec2c1888b03da 0x6c3d1800900fa 0x12c001802f0ffe))) (q (q (w 0x6c34287a28073 0xbe7598039005e 0x87a01cc44d03fd 0x642025c5c70a2e) (w 0x1f626788ab0992 0x1fc2044c20d18b1 0x15ac1654091897a 0x2863e98bb4813f)) (q (w 0x2960bf817d03f9 0x7ea057c0c31721 0x2ba062c1fd0c02 0x37b2057c1ad0706) (w 0x147444280c98afe 0x3f62b2866a81f7 0x32fa082c1831741 0x24ba084c9930756))))) (q (q (q (q (w 0x81c0c4807f11b2 0x81c0844085810a 0x212084c2e105b6 0x3a2a042c31111be) (w 0x1c0414f8999069e 0x198447082ce8217 0x15fc01b83110e02 0x46607d8e54821b)) (q (w 0x46e01b83110939 0x1b92038c0710e09 0x1bba08ec6c107c2 0x2e2090c2a507c2) (w 0x404339412380b2 0x4ae17785f70203 0x23b4414848f18f9 0x6b429581379722))) (q (q (w 0x32c06e812a8277 0xc29581ad0276 0x1f043da838d1dba 0xe341bb412b8f62) (w 0x2be29580ae8277 0x38d2095c1150255 0x138a095c12b022a 0x1bbc61182830202)) (q (w 0x2e7c42941019026 0x20a41268349030e 0x2e44476805904f6 0x14ac08080dd015e) (w 0x4da06ec7dd035a 0x14ac0d680dd0196 0x37ec7688edd0006 0x4ac3fb8813100e)))) (q (q (q (w 0x37608c80c901f6 0x162c5f281130d95 0x35c1f886991b92 0xc1088067039a) (w 0x1ecc409880d0d46 0x1d7440487dd0fee 0x37443381191bfe 0x1cc3a540dd8192)) (q (w 0xe641c0850b0d82 0x2140018edd070a 0xc4446f8a1b0456 0x14a43e087b5006e) (w 0x4660f180368203 0x49472a81150201 0x40606e80c901f6 0x214c0d080cb04e9))) (q (q (w 0xc17788db0422 0x1b4042842300b2 0x393408a8867006e 0x37406480fb0202) (w 0x1b2c039875e8203 0xe141cc850b0702 0x2eda039c0031dba 0x69c06b88cd0d0e)) (q (w 0x201c036841900b2 0xc10881cd00e6 0x1224115880d010a 0xdc18888df1436) (w 0x1f743d98813101e 0x494080875d1012 0x37429480c901f6 0x14a408c40738f4e)))))))) (q (q (q (q (q (q (q (w 0x1ce0398e0a8193 0x4943d7811d0181 0x4540398139027a 0x1f740908eba8183) (w 0x1cc09c81250182 0x3f405740739c16 0x1a4409d40c1835a 0x3ee2d985ce81bb)) (q (w 0xa07ec52300e6 0x15fc38e41018142 0x4661038002822b 0x476039845f0229) (w 0x2efc50e8a850159 0x48616785a912aa 0x3e221800f0159 0x482095c3fd0f99))) (q (q (w 0x47603980fd023a 0x25545df80ad0885 0x14ac05040ad8b52 0x37442c81f88143) (w 0x20dc6f780670422 0xc3b98805103e 0xb3c050857f0243 0x2418c811d01fa)) (q (w 0x4de2958002823b 0x1a8208ec11d0e0d 0x71c167878b02aa 0x4e618c80fd00e6) (w 0x71c5d081550305 0x15fc09c413b8f16 0x74c6da411d823a 0x4743564139835a)))) (q (q (q (w 0x4f40218120827b 0x49438d811d00e6 0x3a2c506412181fa 0x4fe0e381c10276) (w 0x4840a0c5291109 0x117c11e4121823a 0x1af44af414383da 0xc29581ad125e)) (q (w 0x70422380591c5e 0xe343d881ed024a 0x1ec43da813d0f7a 0x516039811d01fa) (w 0x111a0a3c0cb0ed9 0x50c38780671ca2 0x10c00181ed0382 0x50e09e811d00e6))) (q (q (w 0x734108814703b9 0xa0a3c1250fde 0x206c0a381498086 0x51409e81431032) (w 0x2408e80fd00e6 0x51628e89208287 0x1cc0a3c58103bd 0x4860a18121023a)) (q (w 0x47409088f700e5 0x50e0f689548243 0x4f441c81c1088d 0x1f2c039811d03da) (w 0x22c0928bef0f8e 0x50c09f80090242 0x48448b8073023a 0x2a1472180ac823b))))) (q (q (q (q (w 0x2b62bf87f5059e 0x35c34c8af7063d 0x1c74033821108ba 0x2b441b80a10006) (w 0x1d0c41587730fea 0x47403982cf0afe 0xe72056c70701fa 0x486227845108ea)) (q (w 0x47409ec143022e 0x2403980ad029b 0x14a4084813a815b 0x1cc05680fd059e) (w 0x43408e40fd824a 0x4fa07ec0fd015a 0x1cc07e80ad0286 0x1ce039814d0632))) (q (q (w 0xdc09083871005 0x33e06782ba815b 0xb0207ecb551c15 0x7ac40f41098732) (w 0x16ec16a411d906e 0x48603984c3097e 0x12fc13685770761 0x52a09fc5070b4e)) (q (w 0x5361938217136e 0x8ec0bb811f1b91 0x6d434983ed0326 0x10ac707851106d2) (w 0x14740928a87029a 0xb3c03986470986 0x2bf4692411f8242 0x5cc119843d044e)))) (q (q (q (w 0x26da0a6c4c30152 0xc9c0a683b10836 0x484167811f029b 0x1a2a08fc6ad00e6) (w 0x25240984121924a 0x53e23c85830cda 0x1afc3cc80930d21 0x12a42c18d550262)) (q (w 0x73c2bb80730ac2 0x3732098c0730b3e 0x12f4098827b0212 0x4ac20141099caa) (w 0x236c42981a10196 0x22a400188a317c6 0x2d4a098c27b024a 0x158409881558b06))) (q (q (w 0x168c2cd8577059e 0x2bec71b8e550212 0x1cc08f8337024a 0x4c65898e548213) (w 0x206c06b86991ac1 0x1d8440a87f90d9a 0xc4518be30262 0x31f2098c337024a)) (q (w 0x1540afc1ad086a 0x47c25e81310b06 0x5ae084840b00e6 0x2962f380a501ad) (w 0x294339885b1bb1 0x228c0988be30926 0x31b419b81250006 0x5be084840b023e)))))) (q (q (q (q (q (w 0x19cc5f184930149 0x216c00188a30262 0x5bc1678e371152 0x102c0b5858300aa) (w 0x47c19b81250212 0x4c616788a88213 0x49472a838d1d35 0x4c20b5cdd9023e)) (q (w 0x224429413198da 0x1ac20180cb02ca 0x12ec095827b00b2 0x6b41678d550186) (w 0x22661a852b18da 0xa5c07881cd03b9 0x203c3f883df0422 0x1ecc3ae88090dde))) (q (q (w 0x3c657680671bfe 0x104c207803900b5 0x1d6437687f10422 0x3c43fb87fb1002) (w 0x21f472a403995da 0x3a6c18986510c62 0x9ec2bb85610606 0xe425e85a30b36)) (q (w 0x2240018dd9024a 0x1a3404d40399cba 0x1d64376807b0346 0x124c0528e2f00ce) (w 0x395410887f106f6 0x32c488821706b2 0x179c30489490af6 0x49442d86730cda)))) (q (q (q (w 0xc6ec84290816 0x554130803902be 0x47c039810902d6 0x14ea01cc0730bae) (w 0x19a449286730c12 0x1ee0a2803880b7 0x29a04dcae30071 0x774007820d02ea)) (q (w 0x129c33580cb0bb2 0xe340e18e291242 0x19c2c28385066e 0x13240c88c7d0006) (w 0x1cc09285a912aa 0x29e390869c801f 0x68413b83fd0975 0x8441ef8b7504f6))) (q (q (w 0x31f400183b7014e 0x16a44aa8191043e 0x29e01c83d300e6 0x40c6aa8595143d) (w 0x29c253866b07f2 0x644007844707a6 0x19c4aa84bd0992 0xe42d48c7d0006)) (q (w 0x1cc03d809b059e 0x29e2128a90801f 0x12e1c6804b1c11 0xfb2078c4b10255) (w 0x173c07884b715ea 0x64410f804b088e 0x1a0c0078afd014e 0xc033809b059e))))) (q (q (q (q (w 0xe42d4895518fa 0x12ea007c07b00e6 0x38341f7404b8256 0x1f640c8821f0137) (w 0x3c62d482cf0d06 0x31f407884c9014d 0x3c57d82cf0b52 0x3e01c807300f6)) (q (w 0x2554078c24700f9 0x3c039810983da 0xa4c3bc400f8072 0x13a41238a48823f) (w 0x73406781dc82ab 0x8443788ae31032 0x31f400185850fde 0x20543b081250b52))) (q (q (w 0xe4039807b1036 0x532007c00f0f6a 0xc9c261813f059e 0x23142898b44819f) (w 0x37740c080ab0536 0x4fe2618055072e 0x244461a842901d9 0x52a005c00b002a)) (q (w 0x3c29a401585d2 0x59657182ce829b 0x148c5088a870029 0x2a5457a8d1e802b) (w 0x19045438191043e 0x16a44aa81650a56 0x154c06e416b80e6 0x5ac001821100ce)))) (q (q (q (w 0x1e940b280150f46 0x161c2c187990e8a 0x5342d4895500e6 0x5601c807b001e) (w 0x54c2a189e90739 0x7b447385ad0946 0x212c24f80b10382 0x3c01c81c103da)) (q (w 0x5a03dc073002a 0x30d46e481690252 0x2c62c08dec802f 0x4f2094c01b0f4d) (w 0x5a094c1290772 0x13200bc1290842 0x25540f681c10abe 0x5e00b812903da))) (q (q (w 0x6c00b80710b06 0x2d4c2eb80b0802f 0x1afa026c5830036 0xe3c28e84c30c6a) (w 0x6c3cc83851902 0x6c0268b5280e3 0x18340c88a8e809b 0x4a62d483030616)) (q (w 0x100c20383c900bd 0x10e021804c80bf 0x51c44581c10239 0x6c021800300ce) (w 0x1342c181ed002e 0x1a2021c01b11ca 0x1340f6801b1096 0x2d52021c5830086))))))) (q (q (q (q (q (q (w 0x323402d84790892 0x1d1c1a385ed0006 0xd4c02f840307a6 0x6c3cc8797024a) (w 0x134065806980e2 0x5c3ce83b900aa 0x3b208ec0430036 0x190c07783050032)) (q (w 0xffc12b82d107a6 0xdcc181831b06ba 0x11ec32683dd0626 0xa0402d860508f2) (w 0x1a42f68003191a 0x1e7c3cc804d024a 0xee4038858700aa 0x10c00d80170f3a))) (q (q (w 0x13402181df023a 0x62408240178036 0x10a471e82c68033 0xb9a021c0d1006e) (w 0x14a410e80370836 0x16e02a8036809b 0x5c00d80698b06 0x1c447b801680e3)) (q (w 0x6c3c88b5101db 0xcbc015867281df 0x45c22483e908ee 0x283406580370816) (w 0x50c0568ecf0382 0x3ba015c071002e 0x3ba015c02b0162 0xac00d80ed0086)))) (q (q (q (w 0x86c23b4043802e 0x49c056c5ff0cd2 0xdc20580710086 0x2c246836300b2) (w 0x14a4092802b0036 0x10846a380170622 0x5c01580ed006e 0x1b9405688a08087)) (q (w 0xd8c02c80430f6a 0x123420584210852 0xac01b83110016 0x5c294807101de) (w 0x62005c1250036 0x5e0e382251222 0xae06a80db0031 0x266446680790659))) (q (q (w 0xb6c0e44043806e 0x1262038c2e105e2 0xc0c4444079864e 0x1a2c0d084bd015b) (w 0x2ea436081fb17ca 0x2400540b18f7a 0xbe01788188017 0x133c123836906f9)) (q (w 0x160c294848d006e 0x221206ac00b067e 0x6c076c52900b6 0x1ee459640d581aa) (w 0x24cc6bd843c81df 0x18cc54f41059d72 0x153445a825c822f 0x2c04f833e823b))))) (q (q (q (q (w 0xcfa0a1c86d0b06 0x1c8c19f414d8016 0x50c082814c82a7 0x22f41a088d4820b) (w 0x223c7438621033e 0xb2c0018213012e 0x2d145b388eb0d7e 0x320418c85b114f6)) (q (w 0x1e643ce87910f4a 0x25e00d8055005e 0x2bec04b87230631 0x25e00d80d5020a) (w 0x2c392809f0239 0x2bec04b86ad0036 0xf3c19f4097820a 0xbb204fc5830016))) (q (q (w 0x85a06ac4ef1b02 0x22ac267856f06da 0x212c06a88850942 0x27c00d888d0a9a) (w 0x2c0a98583029a 0xecc46183c0813f 0x6247274105845a 0x50e0fa81b2823b)) (q (w 0xa0a6c5270005 0x7d4046415383c2 0x5961048002811b 0xa0b4c1f503cd) (w 0x1d4001416b835a 0x1fe03f800280eb 0xa043c0870005 0x14b4001406b80d6)))) (q (q (q (w 0x5ce0fa861e82df 0xa0bac1f5046d 0x7d450741778d4e 0x5f60fa854e82f7) (w 0xa0bfc1f51749 0x244c0014181982e 0x6264978002830f 0xa0c6c8a90005)) (q (w 0x2cec00141939a12 0x67669680028337 0xa0d1cbcd0005 0x23b400141a78c82) (w 0x6b60fa850a8357 0xa0d9c1f507f5 0x7d42c641b5883a 0x6fe0fa8430837b))) (q (q (w 0xa0e1c5210005 0x365c00141c58c46 0x73e0fa84b88393 0xa0d7c1af0005) (w 0x7d417f41d38c56 0x206040800283bb 0x7c20f0c8e90005 0x1a8c00141e383ea)) (q (w 0x6960fa81a483cf 0xa0f4c8c70005 0x30c00141f184d2 0x7f61c180028187) (w 0xa053c1f5014d 0x4c4001415f82be 0x22604480028263 0xa060c0c10005)))))) (q (q (q (q (q (w 0x332c001411f823e 0x2be057800283eb 0xa09cc1390005 0x21400140438086) (w 0x2860508002810b 0xa0ffc3290005 0x309c04b4003827e 0x27c3cb80470e4a)) (q (w 0x502005c00b0036 0x160c0f340978b06 0x2c04f80b6827f 0x2f2438e400b8036) (w 0x59e0b383a2813f 0x14ca103c00b1b95 0x5439342098422 0x82e00587ab0f6a))) (q (q (w 0x10e24682dd0085 0x115a056c1a10159 0x2c705421985f2 0x31c1d781b68437) (w 0x87a063c15b06be 0x8762d488d70322 0x21b41308e0d01a9 0x10a06ac583111a)) (q (w 0x4dc043831106c6 0x21e43180368087 0x88e267866f0add 0x1841c884db06e5) (w 0xcfa112cd9f058a 0x3342113c00b00e6 0x42470542138426 0x424005807a8213)))) (q (q (q (w 0x89c00588850a52 0x7343b341098b06 0x9ec08487cb1032 0x221429484a10d5e) (w 0x37542c1800b024a 0x4fc436822701aa 0x1cec111872e81ab 0x8a084c7290e66)) (q (w 0x42444a84cf00fa 0x375400580d5012e 0x160c44682611096 0x1f6004813f044e) (w 0xa7404bc421060d 0x1f411385830b0e 0x144410b839680fb 0x175a06ac1bd1a4e))) (q (q (w 0x222c03e413f82aa 0x5560a882d880fb 0xc620c3c0e9030d 0x221477082cf0142) (w 0x323c54541bd82de 0x876266821c844f 0x2d4c3cb8227059e 0x89e03e81bd0e4a)) (q (w 0x54c1f282890271 0x24d408f818902ca 0x38c257415382d6 0x7145d0801903aa) (w 0x5bc0b58935062a 0x89c18a815300fe 0x8fa03fc1bd02de 0x1fc11f415382d6))))) (q (q (q (q (w 0x6f4021822702d6 0x123417b804c8087 0x59617e821880ff 0x10e021816f1109) (w 0x2da042c1490109 0x10e021814980fa 0x54a080c2cf0201 0x79c021815392fe)) (q (w 0x10c03486ac8087 0x31da0a9c15300d3 0x2c0398085030e 0x2a2042c06902a6) (w 0x342c1d280c306f2 0x21426181f10c8e 0x1a40b58153035e 0xd32021c04302de))) (q (q (w 0x6b400c40698016 0x3b741c288610c26 0xc4439d872d0a52 0x5cc3ab82748033) (w 0x6dc191839b02f6 0x237c00c873300da 0x14a42bf8311006e 0x66392872d0e7e)) (q (w 0x6439f857f0d59 0x10c00580730e52 0x78a00cc00900fa 0x216021807d00b6) (w 0x1b5a0a9c0990e11 0x1dc205801d09ba 0x42c01b80e900b2 0x3aa42bf8211103e)))) (q (q (q (w 0x2c04288670e0e 0x16a03bc0190086 0x243c03b405b80fa 0xe1417e8b0e80ef) (w 0x1e940648edd010e 0x21c0d940858f52 0x51c042842d0a7a 0x1e5c3d4879d00b6)) (q (w 0x10c03e800b0f26 0x16e03b80190a52 0x28f41e68b8d11c5 0x2a1409d84090676) (w 0xc4401b80e90e02 0x1dc167857f0fea 0x242a03bc01900b6 0x237c513829f0106))) (q (q (w 0x16c03b808581d2 0x110438e405b8032 0x21c042817e80ef 0xdc03684190106) (w 0x16c00c80430afe 0x1fd408d805a80db 0x434042408380da 0xb3c54280768193)) (q (w 0x32404283a70fea 0x16c03687a90106 0x47202dc01900fa 0x21ac29488e311e6) (w 0xb8c1d5867e80db 0x238c479820105ca 0x4d4435852906de 0x14a4038806c80ef))))))))) (q (q (q (q (q (q (q (q (w 0x16c0238019026a 0x1464142406d80fa 0x4d4023807700da 0x1f4005801900b6) (w 0x1f4076401986de 0xb3c10e8206808f 0x644bf800b0f8a 0x1d3c1eb897680b7)) (q (w 0x16c10d81c70e12 0x2c00c8047062a 0x2d46de847680b7 0xcec5068dc91bb2) (w 0x22f409380cb002e 0x16406286210c0e 0x2e84026840b0342 0xc5416784cd006e))) (q (q (w 0x25fc02d80430032 0x172a00bc141008e 0x21ec1c284ff1c2e 0x102c2c980591626) (w 0xdc03f813b097a 0x84439682cf10a2 0x1ccc39c81cd0282 0x5c39387290e76)) (q (w 0x25fc02380190016 0x9bc00c40178086 0x6200bc009002e 0x283200bc01700f2) (w 0x3a419d404381d2 0x14a444285cf0b52 0x28f2026c017008e 0x21402182cf1866)))) (q (q (q (w 0x2bec023804d00b7 0x1c1200bc019002e 0x543ce401980fa 0x1f400587930e4a) (w 0x77c01c4015802e 0x1f400587930e4a 0xa545644039802e 0x2c5718e0a808f)) (q (w 0xdd2026c00b0e52 0x3012036c1fb015a 0xa542058ac91cba 0x12f426484cb1626) (w 0x11b42e340718e5a 0x1de2d382170a1a 0x2bcc2b880471809 0x1cb40388afd00ee))) (q (q (w 0x2b8c37f8211071a 0x1cbc1c68edd0e7e 0x134007873b0e66 0x5400580171dc2) (w 0x1360e081ea808f 0x29a023c04710cd 0xd1c07e40718992 0x1f440f583d30e9e)) (q (w 0x5c3e387cb17de 0x16a40b2814b0322 0x2c3e2872900e6 0x1dc0d880ea80ef) (w 0x1f1c2d481eb07a6 0x22c3e8807117de 0x1cc00a80170f96 0x11c167800b0e52))))) (q (q (q (q (w 0x9e013853080ef 0x2c39480770435 0x100c5bf819a80ef 0x28c427f830880f3) (w 0x355419e86ff0b2a 0x12f40cf8303180a 0x4640af8a870206 0x4dc0b581311db2)) (q (w 0x1ce439d872f0e5a 0x3c39980a1023e 0x54005801700ee 0x1e2041c047059e) (w 0x5ac09b81ff0096 0xabc30b802080f3 0x3552042c21100fa 0x2124069827b0af2))) (q (q (w 0x64410f8359010a 0x242053c1a10b52 0xc0c28084b7010a 0x29c3988c2b12f2) (w 0x1a0436d89070342 0x16140388859124a 0x3b74108873f01ba 0x1ce41c68083039a)) (q (w 0x1cb4397873b0e66 0x1dc007871f0e6a 0x2c16780150416 0x79c00ac017008e) (w 0x86c0f6804c808f 0x1f443e387cb17de 0xe400b800b001e 0x1cfa01cc047002a)))) (q (q (q (w 0x1ccc1c68edd0212 0xe4394872f0e76 0x5c0058015008e 0x2c0458792802b) (w 0x2f43a1403980fa 0x1024051840b0606 0x1f3433580590806 0x5c074816b015e)) (q (w 0x45a023c0150632 0x53c06e8001124a 0x1b8c05582150826 0x1c1401689530d7e) (w 0x1d142c3800b067a 0x15400b87990f3e 0x8546e8400180fa 0xb44a986bf0156))) (q (q (w 0x69c0cf80010e0a 0x154023800b1db2 0x320477087a3059e 0x5401c87a5002e) (w 0x12c0c5400180fa 0x4dc0b58193031a 0x11c000801501d2 0x19aa000cee1059e)) (q (w 0x34d201cc0e902d6 0x1f43ce80390102 0x1c12000c001002a 0x34c46cf86bf005a) (w 0x1d1406e885915f6 0x3b741088799002a 0x1e4c00b80011902 0x11e03e87a50016)))))) (q (q (q (q (q (w 0x2bec710823903f1 0x1dcc10880dd10b2 0x2c3a1857f0e0e 0x11c00a80170002) (w 0x11141e98764809b 0x16a40c88897057a 0x36dc2a24077998a 0xcf438480991082)) (q (w 0x1f3c03480770f92 0x5c41c87c715f6 0x16bc0748ad30016 0x13402380150002) (w 0xf4c02888fc80d3 0x16a40c882bd088a 0x20603e8077912e 0x13456985af198a))) (q (q (w 0x20e023801501d2 0x9cc13d823911b5 0x68425483450372 0x216074866b0092) (w 0x297a048c0170e1d 0x194433980a78f06 0xe3444b8059003a 0x5c04281a50122)) (q (w 0x11f2042c21101d2 0x20c04240ab803a 0x11c000804d00d2 0x210400e404d802a) (w 0x1a607480591872 0x202041c04d1d51 0x30e444b40818fda 0x28c3e8898d010b)))) (q (q (q (w 0xcdc11880aa815b 0xc0c05680851002 0x16bc56980810092 0x2c3e8800101d2) (w 0x13400b80150146 0x1da023c0470106 0x13603e879d0fc2 0xcdc36680610155)) (q (w 0xc0c40d82110ff2 0x1c4c0d280f30092 0x207c2d78ad3009a 0x1e7400b80e90afe) (w 0x2c3e5801500fa 0x79c000c001008e 0x1b9c6088ad0808f 0x54c361404d882a))) (q (q (w 0x138c33985e70426 0x1f5443387cf009a 0x2c3d587c70f26 0x23a026c01700fa) (w 0x5c03e80779902 0xcdc07980908103 0x20400b88051dba 0x400a8047009a)) (q (w 0x185c42c80208103 0x1dcc31d8e2101ba 0x219c040838d1dba 0x5403e804d0422) (w 0x3a1a010c0470002 0x1c2404c88411b6e 0x1f3c25987c9009b 0x1f1c3c9883910ce))))) (q (q (q (q (w 0x5c03e800b0f56 0x1f411187988103 0x11c0408021002e 0x175a040c0150002) (w 0x5401080810966 0x1eaa010c001002e 0x1e4c00b87c7009a 0x3a1a026c07d0016)) (q (w 0x3cc19b88410462 0x219c407882f0e32 0x2c03e87a50966 0x11c00b88010f7a) (w 0x8600080150042 0x7340e780f30e25 0x11c25988671032 0x8403e879d0f6a))) (q (q (w 0x600b80150002 0x3ea00ac1130dfd 0x9ec2d14021829a 0x5240004047897a) (w 0x4dc77081008103 0x2c039807d0e4a 0x13cc0d1408383ce 0x7f40ab82a90302)) (q (w 0x47409c88d111c6 0xf6c050810102ee 0x2040b581370016 0x20e0f380010106) (w 0x22403c806b0185 0x10d416781031aaa 0x5ac09b8ee1110a 0xdca035ced90116)))) (q (q (q (w 0xe44030801d0ca2 0x84400b87b10d82 0x1e60b3871880c3 0x545f180530d71) (w 0x4f410881db0e62 0x1c9c394872f0afe 0x400b873f0e76 0x56041800b00e6)) (q (w 0x1f24433804d0f9d 0x54c36183910966 0x5c00587c70e0e 0x404180150292) (w 0xce404f8812809b 0x25941c885451d0e 0x31c71088331d22 0x15fc3a187c115f6))) (q (q (w 0x182029c211002e 0x219c3dd833d061e 0x1ec425980e90f66 0x219a030c149002e) (w 0x20c00a804d00a6 0xc3c0a440858002 0x3e2044c001002a 0x1c5c35b87110722)) (q (w 0x12cc26882110122 0x18404280890002 0x40a4804d00a6 0x1c62026c0150106) (w 0x5402687a509a2 0x20200ac00100fa 0x1ae2026c01500d6 0xccc18186290242))))))) (q (q (q (q (q (q (w 0x8341ff82c310a6 0x159406581f50176 0x2c010804d0182 0x16413d808b002e) (w 0x40c09b8d550186 0x5ac00080150842 0x1ac00a40218102 0xccc0e886b8809b)) (q (w 0x1340fa820d10a6 0x12f418189f30196 0xb3c0c681190096 0x9ec06180590042) (w 0x2c21081031aaa 0x4dc0008015002e 0x79c040808b02d6 0x27dc5728d208043))) (q (q (w 0x2b8c2b88e5d0b4e 0x5240b3842115e6 0xb341e48a1c8097 0x400a8e43146a) (w 0x12c16780711c66 0x400a802102ce 0x1304088867a8097 0x25401e8be5007e)) (q (w 0xe4404985ef0d22 0x1d3439487c70d86 0xf600b800b0f56 0x1a6412288830161) (w 0x1b0406b83910ca2 0x1d243db87270f62 0x5c5f1800b1082 0x21341b28482807f)))) (q (q (q (w 0x11c29b404d8842 0x11e314869110fa 0x1ce436880930ffd 0x11c42c888f15f6) (w 0x1340b8845d0872 0x21045f1803d007e 0x108457680290096 0x542c380170016)) (q (w 0x8600080210292 0xa600080970029 0x16a476c40218042 0xf6010873b1caa) (w 0x8400a80790001 0x18843038244807f 0x1b4c15382f50ca2 0x390c51a8385007e))) (q (q (w 0x2bec71482cf00e2 0x200400080150016 0x8401e88110e76 0x540008307002e) (w 0x542108000807b 0xfc01e8e54807f 0x27ca010c0210e76 0x64074816b0f9a)) (q (w 0x5c0e4804d02a2 0xf600080150042 0x56c4328e430905 0x17c2d486fa807f) (w 0x54400c80e916f2 0x5c01d803f009a 0x400a842108b2 0x31c010403b8042))))) (q (q (q (q (w 0x23444b403f8002 0x3a44f980bb001a 0xfc02681510032 0x108422c803d0076) (w 0x840008015002e 0x331439640158052 0x1e5c005802180e6 0x54701807d002a)) (q (w 0xb8a000c0090002 0x2ca00ac92315d6 0x2014c00b00e6 0xa014c0290d5a) (w 0x130c03e800b0262 0x51410340038002 0x3c3ce403b8002 0x5c03e800b00f6))) (q (q (w 0x144c21e400f8076 0x7c1018ebf072a 0x52400fc4c315fa 0x3e0148001001e) (w 0x83c2d385a90495 0x1ae45f183850be6 0x429c80cf0152 0x1cbc00587290e4e)) (q (w 0x3c0148003002e 0x3e00480010d5a 0x70c0f4816b0e09 0x403e800f00ea) (w 0xee08382a88053 0x286427684c50a95 0x6d40ce84c70522 0x7f40d587cd0026)))) (q (q (q (w 0x5dc09c82e301be 0x16bc000801703a6 0x238a009c16b001e 0x4ac20181fd0076) (w 0x12ec07480390326 0x5ac00982cf1432 0x3c00580290632 0x1c1a009c0010a3a)) (q (w 0x51400040298016 0x16bc00a81148073 0x2aa00ac00f0632 0xe3c0d280490606) (w 0x4544b280e9041e 0xa42bf87431d22 0xc6401c8013002e 0x4e69a8015001e))) (q (q (w 0x3c00081510209 0x242bf871d0026 0x10da001c0030027 0x50c16780a913e2) (w 0x130c58d817d087a 0x3774524825f0a3a 0x884000807d00aa 0x4c001852f0016)) (q (w 0x5603e80550002 0x3c03e805508b1 0xef45e94015802a 0x2c8421e80a90082) (w 0x19ac2618ad30352 0x694000802d01d2 0x40aa8cfd002e 0xc00780150026)))))) (q (q (q (q (q (w 0x2c0bc8ad08007 0x4c0678000802b 0x5c00f8014802f 0x4c007801909f2) (w 0x147444280030002 0xc9c01040038002 0x1f400080030f2e 0xe15580018016)) (q (w 0x2005c2b90001 0x2c94000400f9816 0x562da80008027 0x200bc1d90001) (w 0xad40004019849e 0x8615b8000803f 0x2014c5ab0001 0x16dc000402d8566))) (q (q (w 0xee12480008073 0x201ec1d70001 0x25ac000403f915e 0x11e4f180008083) (w 0x2025cbf30001 0x2a04000404d9166 0x17e5b8800080a7 0x2030c9590001)) (q (w 0x1a94000406b85f6 0xe00182be80e7 0x203ac3570001 0x2fd40004079851a) (w 0x1f641d800080f7 0x2040c5d50001 0x227c00040838ede 0x2266698000810b)))) (q (q (q (w 0x2045c16d0001 0x814000408f9796 0x24e1f580008123 0x204ac2350001) (w 0x16e4000405780ae 0x27e05f80008133 0x2050c1970001 0x78400040a981fe)) (q (w 0x17602e80008157 0x2056cab90001 0x37e40004045808a 0x1ae03580208003) (w 0x389a057c88d00bd 0x2c6014804d04b6 0x1c0205aced30059 0x2f0c0bf407f80fe))) (q (q (w 0x1fe055852900fe 0xc0c0948b390c19 0xc6205dc0ab080e 0x2f605582cf01aa) (w 0x1e643d180550175 0x27dc2e340bb8ca2 0x37418f879d09fe 0x2ec06581270bfe)) (q (w 0xa410880d70d32 0x1c42bf879f0e8a 0x1e6418c80ab059e 0x27402540bb8f4a) (w 0x29ec5a2800b03de 0x1c405d87930162 0xb3c01480ab0632 0xb3c05e807f00aa))))) (q (q (q (q (w 0x323203fc5830e4a 0x160c02a807f006e 0x249403640558156 0xf7c31484bd10b2) (w 0x152036c21110fa 0x6ec0df405595f6 0x1fe2948ba110a2 0x1840d4801707d9)) (q (w 0x541398279003e 0x14c07b8078802f 0x16fc444405381c6 0x6c418b8add1a0e) (w 0x6c04780750e9e 0x184049870680c3 0x19c404a40618036 0x138c036840b04f6))) (q (q (w 0x145c025406d871a 0x5940c887630802 0xa47068d2b00ea 0x158432e8a3a813b) (w 0x7a05dc02907fe 0x10240c78057007a 0xc0c05d83c50b1e 0x34ac04e8d1d0c1a)) (q (w 0x19cc03688191c1a 0x1c404980290ca2 0x8440298013059e 0x7201ec0ab00ce) (w 0x19c01e86091b32 0x100201ec0ab0422 0x5940c8875b0136 0x1d6a02bc02900ea)))) (q (q (q (w 0x26a036cadd00ea 0x102c10b84770892 0x14c339806d80da 0x24c1088029014a) (w 0x15a029c7fb0156 0xa40364057811e 0x15457d80930ff2 0x10473c808880db)) (q (w 0x3340e5404181c6 0x19cc304860f03e6 0x15c3fb804100da 0x1fe4376805300c6) (w 0x1c401e87fb0eb2 0x24c03080290b0a 0x2ac02a8013059e 0xc840fb403d95f6))) (q (q (w 0xdec29b83dd0a02 0x19cc34c847b08f2 0x20ac40f80a5071a 0x844033857f1066) (w 0x1d643fd800280a7 0x154030803d00a6 0x2a01ecafb0156 0x1c6414a804b03de)) (q (w 0xa47068e0900e2 0x15416780ab0126 0xf4754803d15f6 0x6c418b8888807b) (w 0xa404f806a80a7 0x15401e809300af 0x15c0ca807280c3 0xf457d8055013e)))))))) (q (q (q (q (q (q (w 0x13fc025403d80c2 0x1a642f58a330892 0x15e00d87290ce6 0x2540d880750305) (w 0x15c318887d04f6 0x2ac01480130082 0x24c39d801b0e52 0x33ac76e873f00aa)) (q (w 0x6c394872f0e66 0x2ac01e873b00aa 0x27c7068c0480af 0xf457d80930052) (w 0xf4059805700aa 0x824411403d810a 0x1ea02ac493092a 0x4a02bc039038e))) (q (q (w 0xf6004803d0a52 0x3a030c1850015 0x94c0264063809e 0xa546b6825280d7) (w 0x2ac0388e1b009a 0xa457d8e0d059e 0x2b742df832a809b 0x1d40208b7900a6)) (q (w 0xf42e7804d0126 0x2dfc09940298052 0x5a2020c0ab011a 0x8400582530332) (w 0x860208020809b 0x7403482110145 0x16a00ec05901d2 0x289c5bc80ad002e)))) (q (q (q (w 0xc62020c31501d2 0xa438340538052 0x207c1c680a680b3 0x15fc3a186510ce6) (w 0x760748897003a 0x164014803d0156 0x1660148ea900a6 0xb3c1e2803b002d)) (q (w 0x10c380803701d2 0xa401e805900ae 0x3a0400e401780a6 0x1c072813300ba) (w 0x1be467e8718803b 0x206c41b86d300ca 0x1bc19b805d003a 0x1c0728e810266))) (q (q (w 0xa401e80ab002e 0x2aa00bc00900a6 0x11c030401d81aa 0x5a40054029802a) (w 0xe601c80ee8077 0x5a016c1690059 0x13c0054017810a 0x540ac805e8017)) (q (w 0xf400a80470042 0x2c40354021802e 0x35ec05440438036 0x840214053825a) (w 0x7418c4043802e 0x84167801b0086 0x13c029401d802e 0x5640464021825e))))) (q (q (q (q (w 0x340708b870266 0x5c01e80ab003a 0xe457d804c803b 0x5c00d803d0156) (w 0x7600e8007000a 0xb3c0bf404392fe 0x3a0c021801b0156 0x5e01e8017003a)) (q (w 0x17a00ec01500bd 0xf400a801702b6 0x10c04680988087 0xf40558029008e) (w 0x2340994015802a 0x10e0ad89d88053 0x5600a811b002d 0x5c70d85830049))) (q (q (w 0x3840ad8028804b 0x242a006c00d170e 0x225c00680e900c6 0x2e0058132801b) (w 0xf400b800d0049 0x1fc055400d8156 0x960068015059e 0x1c044d781750669)) (q (w 0x242c1bf80790736 0x2ac0748041144e 0xf400b8043059e 0x54006802500ae) (w 0x562108e8c801b 0xf407381330632 0x2a32012c00d002e 0x54099402982b6)))) (q (q (q (w 0x26940db401581ca 0x5c05581dd0092 0x1c002803d0266 0x39409980350052) (w 0xf400b800d004a 0x341c4d7803a800f 0x4cc01980050072 0x9400a800701ca)) (q (w 0x5c01e80ab001a 0x5c0ab88b4800b 0x72002c005007a 0x1e00b803d02ba) (w 0x274c6a18b7f0059 0x194c65c80310156 0x360038017007a 0x8402780b504b9))) (q (q (w 0x194c018815d011a 0x6c055817f1972 0xf43298cb90062 0x3400382cf002e) (w 0x16002803d01ea 0x216449289490449 0x360028866800f 0x1f2200ac00500f9)) (q (w 0x30b4181840b0b5a 0x4fc41c831308f6 0x343e78005122e 0x19a4302864d17de) (w 0x1e4c39486630bfe 0x1f2c05586e70f8e 0x88c13e40178bb6 0x1409f80010422)))))) (q (q (q (q (q (w 0x246a00ec0ab00ce 0x74219802180ee 0x3c200ec0010156 0x2394012c5d7000a) (w 0x143568005003a 0x43a00bc0170bb6 0x22343b683550116 0xa600286ac803b)) (q (w 0x14055813f0211 0x5e00b85db11f2 0x5c0028097122d 0x10cc3568000805b) (w 0xc605b80050156 0xb4018809711c9 0x5c0088017000a 0x1404b88f88023))) (q (q (w 0x5400b8011005b 0x5e00280248023 0x99a012c015122e 0xce45aa8c231dba) (w 0xc8412b8643153e 0x2a5c224836107ba 0xe346e08a3309c6 0x22f431489250422)) (q (w 0x18b44a480550c5e 0x246c472800910fa 0x9fc00680ab004a 0xc60148001002e) (w 0x4d4019c005015d 0x18b400386be806b 0xa3c75188e50c52 0x2ac00080c710fa)))) (q (q (q (w 0x3401880250022 0x4401a801704fe 0x2212003c0150052 0x1e0038529000a) (w 0x14003801b0039 0x1bf406883928023 0x16046fd8067067a 0x6c76788f911ca)) (q (w 0x1054013401d805e 0x1e6437187a90f3a 0x13fc00e87250e8a 0x5c00880230096) (w 0x6c055851d0002 0x2bec00380050026 0x18dc00b8dc48023 0x14003801b111a))) (q (q (w 0x140a08afb0022 0x173c29480168023 0x42009c005111a 0x2043828013051e) (w 0x6c002888d0022 0x140504011800e 0x1e0038011026a 0x99449e826310a5)) (q (w 0x5e00989168023 0x239400885290245 0x5c72284330422 0x760558013000e) (w 0x1445b4802b04d5 0x1c00288cd0172 0x32041cc86bf0a52 0x1ea43d28edd070a))))) (q (w 0x4c00e87930f3a 0x4c47c80290156 0x11200ac009002a 0x1c2400ec00702c6) (w 0x25802a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1966192),(1,819234),(2,1589363),(3,1589400),(4,33),(5,137449625010315),(6,1925314),(7,170),(8,19647073926784454924427278),(9,2040002),(10,123158323003550),(11,106665514287168),(12,873796743262683250),(13,1581239),(14,15101083805),(15,16778674346),(16,41210936202296672455604068092226166816),(17,121510666289266),(18,106665514090560),(22,1013416581001363486),(25,13020430495),(27,1769679),(31,106115288629401),(34,1013416579524960409),(62,1499250),(63,124258706964527),(65,106661890015346),(67,1022433677538484338),(72,128657558978707),(85,46),(160,1695858),(224,14698569842),(242,94018043199622),(342,105563720744993),(415,16643448862),(496,123708078497937),(567,14496768135),(635,117108257243250),(854,1974386),(862,120407999996018),(1056,1080969473349263407),(1094,2056306),(1130,1126020866075107488),(1335,14094090375),(1521,927828394320977935),(1762,16644489372)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577967 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (w 0x1ab45f188410021 0x140558423006e 0x9400a800707c2 0xb400a801d0e0a) (w 0x1141564011802a 0x540038011026a 0x20a008c00500fa 0x364214846f0016)) (q (w 0x440038005111a 0x56043807e8017 0x13dc00a833f0041 0x1405580d90002) (w 0x2c0088125000e 0x2400286ad002e 0x40ab80328003 0x7a000c0070022))) (q (q (w 0x1444681e50032 0x1403e80008013 0x1435e800e8003 0x2406d8a6e8017) (w 0x1c04881c10016 0xfa004c005001a 0x1444682c911aa 0x3712005c001000e)) (q (w 0x24011800b02c2 0x14003801b0026 0x600281410002 0x1f8c00040058ea6) (w 0x400280028003 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1716 := (m.upC 33 0 [32, 41] (by decide))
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
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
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
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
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
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2937 := (m.lowC 56 0 [57, 60, 48, 40, 24] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h6 h13 h20 h22 h26 h30 h59 h62 h95 h107 h111 h115 h126 h128
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u13 (R u6 (R u1 Z199 1) 6) 13)
  have u70 := (R u6 Z247 6)
  have u77 := (R u13 Z618 13)
  have u14 := (R u30 (R u13 (R u6 Z679 6) 13) 30)
  have u18 := Z883
  have u82 := Z884
  have u94 := (R u30 Z1500 30)
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u51 := (R u115 Z2594 115)
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2577967 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4110,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1161,(R (R u107 Z2218 107) u111 111),Z3462⟩,⟨Z343,Z1404,(R (R Z2482 u111 111) u128 128),Z3801⟩,⟨Z598,(R u98 (R Z1745 u66 66) 98),Z2756,(R Z3942 u14 14)⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z2009 u111 111),(R u63 (R u59 Z3025 59) 63),Z4024⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4144,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1215,(R u107 Z2255 107),Z3542⟩,⟨(R Z401 u70 70),Z1439,(R u115 Z2621 115),Z3854⟩,⟨(R (R (R Z722 u70 70) u77 77) u94 94),(R u34 Z1813 34),(R u127 Z2841 127),Z3962⟩,⟨Z917,Z2042,(R Z3121 u123 123),Z4043⟩⟩,⟨⟨(R (R Z165 u2 2) u20 20),Z1262,(R (R Z2324 u77 77) u111 111),Z3642⟩,⟨Z486,Z1606,(R (R Z2671 u20 20) u51 51),Z3902⟩,⟨Z787,Z1881,Z2904,Z3981⟩,⟨(R u82 Z1009 82),Z2063,(R (R u126 Z3224 126) u128 128),Z4063⟩⟩,⟨⟨Z310,Z1341,(R u126 Z2367 126),Z3738⟩,⟨(R u107 Z551 107),(R u98 (R u65 Z1695 65) 98),(R (R Z2722 u55 55) u61 61),Z3922⟩,⟨Z815,(R u34 Z1922 34),(R Z2959 u123 123),Z3999⟩,⟨Z1065,(R u98 Z2145 98),Z3328,Z4086⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4125,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1180 u95 95),(R (R (R u107 Z2222 107) u111 111) u123 123),Z3467⟩,⟨Z347,Z1424,Z2488,Z3813⟩,⟨Z613,(R u115 Z1778 115),Z2782,(R Z3946 u14 14)⟩,⟨(R u82 (R u65 Z866 65) 82),Z2016,(R u59 Z3079 59),Z4029⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4148,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1222,(R u107 Z2259 107),Z3614⟩,⟨Z406,Z1446,(R u115 Z2630 115),Z3860⟩,⟨Z755,(R u98 Z1828 98),(R u127 (R u115 Z2849 115) 127),Z3966⟩,⟨(R u115 Z952 115),Z2046,(R u127 (R u126 Z3153 126) 127),Z4048⟩⟩,⟨⟨Z187,Z1273,Z2329,Z3680⟩,⟨(R Z510 u66 66),(R (R (R Z1655 u94 94) u95 95) u128 128),(R u115 Z2681 115),Z3906⟩,⟨Z797,Z1888,(R Z2910 u128 128),Z3985⟩,⟨Z1021,(R u107 Z2091 107),(R u126 (R Z3228 u94 94) 126),Z4069⟩⟩,⟨⟨Z328,Z1369,(R u126 Z2371 126),Z3758⟩,⟨(R u107 Z557 107),(R u34 Z1719 34),Z2730,Z3926⟩,⟨Z819,(R u98 Z1942 98),Z2965,Z4008⟩,⟨Z1074,(R u98 Z2154 98),Z3341,Z4094⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4130,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1191,Z2240,Z3496⟩,⟨Z353,Z1428,(R u34 (R u18 Z2551 18) 34),Z3826⟩,⟨(R u13 Z630 13),(R u115 (R u107 Z1789 107) 115),(R u126 Z2793 126),(R Z3951 u14 14)⟩,⟨(R u82 Z903 82),Z2021,(R Z3097 u64 64),Z4034⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4159,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1226,Z2267,Z3619⟩,⟨(R u65 Z434 65),Z1491,(R u115 Z2639 115),Z3875⟩,⟨(R (R Z775 u95 95) u111 111),(R u98 Z1838 98),(R (R Z2880 u55 55) u64 64),Z3971⟩,⟨(R u115 Z963 115),Z2053,(R u127 Z3163 127),Z4053⟩⟩,⟨⟨(R u65 Z233 65),Z1282,Z2357,Z3688⟩,⟨Z518,Z1659,Z2691,Z3913⟩,⟨Z807,Z1898,(R Z2937 u61 61),Z3989⟩,⟨Z1051,(R u107 Z2102 107),Z3317,Z4075⟩⟩,⟨⟨Z332,(R (R Z1389 u95 95) u123 123),Z2435,Z3763⟩,⟨Z575,(R u98 Z1730 98),Z2743,Z3931⟩,⟨Z824,(R (R Z1979 u47 47) u55 55),Z2995,Z4012⟩,⟨(R u82 Z1115 82),(R u98 Z2161 98),Z3395,Z4098⟩⟩⟩,⟨⟨⟨⟨Z88,Z4136,Z88,Z88⟩,Z1211,(R u107 Z2250 107),Z3524⟩,⟨Z388,Z1433,(R u98 (R u82 Z2577 82) 98),Z3832⟩,⟨(R (R (R Z718 u70 70) u77 77) u94 94),Z1799,Z2802,(R Z3957 u14 14)⟩,⟨(R u82 Z910 82),Z2031,Z3117,Z4038⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4165,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1231,(R u13 Z2285 13),Z3635⟩,⟨(R u65 Z447 65),(R (R (R Z1497 u77 77) u94 94) u95 95),(R (R u115 Z2645 115) u123 123),Z3897⟩,⟨Z783,Z1852,Z2888,Z3976⟩,⟨(R u82 Z999 82),Z2057,(R u126 Z3208 126),Z4058⟩⟩,⟨⟨Z300,(R u82 Z1322 82),Z2362,Z3725⟩,⟨(R u107 Z545 107),(R u34 (R u1 Z1669 1) 34),Z2707,(R Z3918 u14 14)⟩,⟨Z811,Z1905,Z2948,Z3993⟩,⟨Z1058,Z2115,Z3322,Z4080⟩⟩,⟨⟨Z336,(R (R Z1393 u95 95) u123 123),(R (R Z2459 u47 47) u64 64),Z3774⟩,⟨Z590,(R u98 Z1736 98),Z2749,Z3936⟩,⟨Z829,Z1991,(R u126 Z3004 126),Z4019⟩,⟨(R (R Z1153 u31 31) u55 55),(R u107 Z2200 107),Z3422,Z4105⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z4111,(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,(R Z1177 u95 95),(R (R (R u107 Z2219 107) u111 111) u123 123),Z3463⟩,⟨Z344,Z1413,(R (R Z2484 u111 111) u128 128),Z3803⟩,⟨Z603,Z1746,(R (R Z2778 u22 22) u62 62),(R Z3943 u14 14)⟩,⟨(R u82 (R u65 Z859 65) 82),(R Z2010 u111 111),(R u63 (R u59 Z3031 59) 63),Z4025⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4145,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1216,(R u107 Z2256 107),Z3543⟩,⟨(R Z402 u70 70),Z1440,(R u115 Z2623 115),Z3855⟩,⟨(R (R Z723 u70 70) u94 94),(R u34 Z1814 34),(R u127 (R u115 Z2843 115) 127),Z3963⟩,⟨(R (R Z941 u20 20) u51 51),Z2043,(R (R Z3122 u123 123) u128 128),Z4045⟩⟩,⟨⟨Z172,Z1264,(R (R Z2325 u77 77) u111 111),Z3644⟩,⟨Z497,(R (R Z1631 u31 31) u64 64),(R u115 Z2678 115),Z3903⟩,⟨Z794,Z1882,(R Z2906 u128 128),Z3982⟩,⟨(R u82 Z1010 82),Z2064,(R (R u126 (R Z3225 u94 94) 126) u128 128),Z4065⟩⟩,⟨⟨Z317,(R u59 Z1350 59),Z2368,Z3739⟩,⟨(R u107 Z554 107),(R u34 Z1714 34),(R (R Z2724 u55 55) u61 61),Z3923⟩,⟨Z816,(R u98 Z1932 98),(R Z2960 u123 123),Z4000⟩,⟨Z1069,(R u98 Z2148 98),Z3335,Z4089⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4126,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1181 u95 95),Z2223,Z3488⟩,⟨Z348,Z1425,(R Z2512 u51 51),Z3816⟩,⟨Z614,(R u115 (R u107 Z1780 107) 115),Z2783,(R Z3947 u14 14)⟩,⟨(R (R (R (R u18 (R Z900 u2 2) 18) u20 20) u22 22) u26 26),Z2018,(R u59 Z3080 59),Z4030⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4149,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1223,Z2261,Z3616⟩,⟨(R u13 (R u1 Z411 1) 13),Z1447,(R u115 Z2632 115),Z3861⟩,⟨(R (R Z772 u77 77) u111 111),(R u98 Z1829 98),(R u127 (R u115 Z2850 115) 127),Z3967⟩,⟨Z960,Z2047,(R u127 (R u126 Z3154 126) 127),Z4050⟩⟩,⟨⟨(R Z190 u66 66),Z1274,Z2330,Z3682⟩,⟨Z512,(R (R (R Z1656 u94 94) u95 95) u128 128),(R u115 Z2682 115),Z3908⟩,⟨Z804,Z1892,(R Z2911 u128 128),Z3986⟩,⟨Z1023,(R u107 Z2093 107),(R (R u126 (R Z3229 u94 94) 126) u128 128),Z4070⟩⟩,⟨⟨Z329,Z1370,(R u126 Z2374 126),Z3759⟩,⟨(R u107 Z558 107),(R u34 Z1720 34),Z2732,Z3927⟩,⟨Z820,(R u98 Z1943 98),(R (R Z2991 u26 26) u62 62),Z4009⟩,⟨Z1075,(R u98 Z2157 98),Z3357,Z4095⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4131,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1192,Z2241,Z3498⟩,⟨Z372,Z1429,(R u34 (R u18 Z2557 18) 34),Z3829⟩,⟨(R u13 Z631 13),(R u107 Z1790 107),(R u126 Z2794 126),(R Z3952 u14 14)⟩,⟨(R u82 Z906 82),Z2025,Z3111,Z4035⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4160,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1227,Z2268,Z3620⟩,⟨(R u65 Z440 65),(R (R (R Z1494 u77 77) u94 94) u95 95),(R (R u115 Z2641 115) u123 123),Z3881⟩,⟨(R (R (R Z776 u77 77) u95 95) u111 111),(R u98 Z1839 98),(R (R Z2881 u55 55) u64 64),Z3972⟩,⟨Z964,Z2054,(R u127 Z3164 127),Z4055⟩⟩,⟨⟨(R u65 Z239 65),Z1285,(R u126 Z2358 126),Z3697⟩,⟨(R Z536 u43 43),(R u34 (R u1 Z1663 1) 34),Z2693,Z3914⟩,⟨Z808,Z1900,Z2945,Z3990⟩,⟨Z1052,(R u107 Z2103 107),Z3318,Z4076⟩⟩,⟨⟨Z333,(R (R Z1390 u95 95) u123 123),Z2446,Z3764⟩,⟨Z585,(R u98 Z1731 98),Z2744,Z3932⟩,⟨Z825,(R (R Z1982 u47 47) u55 55),(R u126 Z2997 126),Z4013⟩,⟨(R (R Z1126 u70 70) u94 94),(R u98 Z2163 98),Z3397,Z4099⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z4137,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1212,(R u107 Z2252 107),Z3536⟩,⟨Z389,Z1436,(R u98 (R u82 Z2583 82) 98),Z3835⟩,⟨(R (R Z719 u70 70) u77 77),(R u34 Z1801 34),(R u127 Z2834 127),(R Z3958 u14 14)⟩,⟨(R u82 Z912 82),Z2039,(R (R Z3118 u123 123) u128 128),Z4040⟩⟩,⟨⟨(R u65 Z130 65),Z1232,(R (R Z2297 u47 47) u61 61),Z3637⟩,⟨(R u65 Z452 65),(R (R Z1498 u77 77) u94 94),(R (R u115 Z2646 115) u123 123),Z3899⟩,⟨Z784,Z1855,Z2897,Z3977⟩,⟨(R u82 Z1000 82),Z2058,(R u126 Z3209 126),Z4060⟩⟩,⟨⟨Z307,(R u82 Z1323 82),(R u126 Z2363 126),Z3726⟩,⟨(R u107 Z547 107),(R u98 (R u65 Z1689 65) 98),Z2710,Z3919⟩,⟨Z812,(R u34 Z1906 34),Z2955,Z3994⟩,⟨Z1059,Z2117,Z3323,Z4083⟩⟩,⟨⟨Z340,Z1394,(R (R Z2460 u47 47) u64 64),Z3793⟩,⟨Z594,(R u98 Z1737 98),Z2750,Z3937⟩,⟨Z830,Z1997,Z3007,Z4020⟩,⟨(R (R Z1154 u31 31) u55 55),(R u107 Z2205 107),Z3434,Z4106⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4112,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1178,(R (R u107 Z2220 107) u123 123),Z3464⟩,⟨Z345,Z1421,(R (R Z2485 u111 111) u128 128),Z3808⟩,⟨Z604,(R (R Z1770 u43 43) u51 51),(R (R Z2779 u22 22) u62 62),(R Z3944 u14 14)⟩,⟨(R u82 (R u65 Z862 65) 82),Z2011,(R u59 (R (R Z3042 u43 43) u51 51) 59),Z4026⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4146,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1217,(R u107 Z2257 107),Z3601⟩,⟨(R Z403 u70 70),Z1441,(R u115 Z2624 115),Z3856⟩,⟨Z724,(R u98 Z1826 98),(R u127 Z2846 127),Z3964⟩,⟨Z948,Z2044,(R u127 (R u126 Z3151 126) 127),Z4046⟩⟩,⟨⟨Z184,Z1265,(R (R Z2326 u77 77) u111 111),Z3649⟩,⟨Z498,Z1649,(R u115 Z2679 115),Z3904⟩,⟨Z795,Z1886,(R Z2907 u128 128),Z3983⟩,⟨(R u82 Z1011 82),Z2083,(R (R u126 (R Z3226 u94 94) 126) u128 128),Z4066⟩⟩,⟨⟨Z318,(R u59 Z1351 59),(R u126 Z2369 126),Z3741⟩,⟨Z555,(R u34 Z1715 34),(R (R Z2726 u55 55) u61 61),Z3924⟩,⟨Z817,(R u98 Z1936 98),(R Z2961 u123 123),Z4003⟩,⟨Z1070,(R u98 Z2151 98),Z3337,Z4090⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4128,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1182,Z2235,Z3491⟩,⟨Z349,Z1426,(R u115 Z2525 115),Z3817⟩,⟨Z616,(R u107 Z1781 107),(R u126 Z2787 126),(R Z3948 u14 14)⟩,⟨(R u82 Z901 82),Z2019,(R u59 Z3081 59),Z4031⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4150,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1224,Z2262,Z3617⟩,⟨(R u13 (R u1 Z417 1) 13),(R u30 (R u13 Z1455 13) 30),(R u115 Z2633 115),Z3866⟩,⟨(R (R (R Z773 u77 77) u95 95) u111 111),(R u98 Z1836 98),(R u127 Z2852 127),Z3968⟩,⟨(R u115 Z961 115),Z2051,(R u127 Z3161 127),Z4051⟩⟩,⟨⟨(R Z191 u66 66),Z1277,Z2331,Z3684⟩,⟨Z513,(R (R Z1657 u95 95) u128 128),(R u115 Z2683 115),Z3909⟩,⟨Z805,Z1893,Z2912,Z3987⟩,⟨Z1038,(R u107 Z2094 107),(R u127 Z3254 127),Z4072⟩⟩,⟨⟨Z330,Z1375,(R u126 Z2375 126),Z3761⟩,⟨Z559,(R u34 Z1723 34),Z2733,Z3928⟩,⟨Z821,(R u98 Z1948 98),(R u126 Z2992 126),Z4010⟩,⟨(R u82 Z1103 82),(R u98 Z2158 98),Z3380,Z4096⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4133,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1202,Z2242,Z3500⟩,⟨Z378,Z1430,(R u34 (R u18 Z2560 18) 34),Z3830⟩,⟨(R u13 Z634 13),(R u115 Z1791 115),Z2795,(R Z3954 u14 14)⟩,⟨(R u82 Z907 82),Z2026,Z3112,Z4036⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4162,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1228,Z2275,Z3632⟩,⟨(R u65 Z441 65),(R (R Z1495 u94 94) u95 95),(R (R u115 Z2642 115) u123 123),Z3895⟩,⟨Z777,(R u98 Z1840 98),(R (R Z2883 u55 55) u64 64),Z3973⟩,⟨(R u82 Z997 82),Z2055,(R u127 Z3165 127),Z4056⟩⟩,⟨⟨(R (R Z244 u70 70) u77 77),Z1286,Z2359,Z3703⟩,⟨(R u107 Z542 107),(R u34 (R u1 Z1666 1) 34),Z2699,Z3915⟩,⟨Z809,Z1901,Z2946,Z3991⟩,⟨Z1053,(R u107 Z2106 107),Z3319,Z4077⟩⟩,⟨⟨Z334,(R Z1391 u123 123),(R (R Z2456 u47 47) u64 64),Z3767⟩,⟨Z586,(R u98 Z1732 98),Z2747,Z3933⟩,⟨Z826,(R (R Z1983 u47 47) u55 55),(R u126 Z2998 126),Z4014⟩,⟨Z1129,Z2166,Z3399,Z4100⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4138,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1213,(R u107 Z2253 107),Z3538⟩,⟨Z399,Z1437,(R u98 (R u82 Z2586 82) 98),Z3845⟩,⟨(R (R Z720 u77 77) u94 94),(R u34 Z1802 34),(R u127 (R u115 Z2837 115) 127),(R Z3959 u14 14)⟩,⟨(R u82 Z914 82),Z2040,(R (R Z3119 u123 123) u128 128),Z4041⟩⟩,⟨⟨Z146,Z1233,Z2307,Z3639⟩,⟨Z459,(R (R Z1499 u77 77) u95 95),Z2647,Z3900⟩,⟨Z785,Z1866,Z2898,Z3978⟩,⟨(R u82 Z1007 82),Z2059,(R u126 Z3211 126),Z4061⟩⟩,⟨⟨Z308,(R u82 Z1328 82),Z2364,Z3733⟩,⟨(R u107 Z548 107),(R u98 (R u65 Z1692 65) 98),Z2719,Z3920⟩,⟨Z813,(R u34 Z1910 34),Z2956,Z3997⟩,⟨Z1063,(R u34 Z2128 34),Z3325,Z4084⟩⟩,⟨⟨Z341,Z1400,Z2474,Z3799⟩,⟨Z595,(R u98 Z1739 98),Z2752,Z3938⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z2005 u111 111),Z3015,Z4021⟩,⟨(R (R Z1155 u31 31) u55 55),(R u107 Z2211 107),Z3439,Z4107⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4124,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1179 u95 95),(R (R (R u107 Z2221 107) u111 111) u123 123),Z3465⟩,⟨Z346,Z1423,(R (R Z2486 u111 111) u128 128),Z3809⟩,⟨Z610,(R u107 Z1777 107),(R u126 Z2781 126),(R Z3945 u14 14)⟩,⟨(R u82 (R u65 Z864 65) 82),Z2013,Z3071,Z4027⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4147,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1218,(R u107 Z2258 107),Z3613⟩,⟨(R Z405 u70 70),Z1444,(R u115 Z2627 115),Z3857⟩,⟨(R (R Z749 u31 31) u47 47),(R u98 Z1827 98),(R u127 Z2847 127),Z3965⟩,⟨(R u115 Z950 115),Z2045,(R u127 (R u126 Z3152 126) 127),Z4047⟩⟩,⟨⟨Z185,Z1268,(R (R Z2328 u77 77) u111 111),Z3651⟩,⟨(R Z509 u66 66),(R (R (R Z1654 u94 94) u95 95) u128 128),(R u115 Z2680 115),Z3905⟩,⟨Z796,Z1887,(R Z2909 u128 128),Z3984⟩,⟨(R u82 Z1012 82),(R Z2088 u43 43),(R (R u126 (R Z3227 u94 94) 126) u128 128),Z4067⟩⟩,⟨⟨Z320,(R u59 Z1361 59),Z2370,Z3756⟩,⟨(R u107 Z556 107),(R u34 Z1716 34),Z2727,Z3925⟩,⟨Z818,(R u98 Z1937 98),(R Z2964 u123 123),Z4004⟩,⟨Z1072,(R u98 Z2152 98),Z3339,Z4093⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4129,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1190,Z2236,Z3495⟩,⟨Z352,Z1427,Z2539,Z3823⟩,⟨Z617,(R u115 Z1782 115),(R u126 Z2788 126),(R Z3949 u14 14)⟩,⟨(R u82 Z902 82),Z2020,Z3091,Z4032⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4158,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1225,Z2266,Z3618⟩,⟨(R u13 (R u1 Z424 1) 13),(R u13 Z1464 13),(R u115 Z2636 115),Z3868⟩,⟨(R (R (R Z774 u77 77) u95 95) u111 111),(R u98 Z1837 98),Z2859,Z3969⟩,⟨(R u115 Z962 115),Z2052,(R u127 Z3162 127),Z4052⟩⟩,⟨⟨(R u65 Z232 65),Z1280,Z2356,Z3686⟩,⟨Z517,(R (R Z1658 u94 94) u128 128),Z2690,Z3911⟩,⟨Z806,Z1894,(R u59 Z2926 59),Z3988⟩,⟨(R (R Z1044 u5 5) u22 22),Z2096,(R (R u127 (R (R (R Z3263 u95 95) u111 111) u123 123) 127) u128 128),Z4074⟩⟩,⟨⟨Z331,Z1381,Z2377,Z3762⟩,⟨Z565,(R u34 (R Z1729 u2 2) 34),Z2736,Z3930⟩,⟨Z823,Z1958,Z2994,Z4011⟩,⟨(R u82 Z1109 82),(R u98 Z2160 98),Z3392,Z4097⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4134,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1210,(R Z2247 u43 43),Z3506⟩,⟨Z387,Z1432,(R u34 (R u18 Z2561 18) 34),Z3831⟩,⟨(R u13 Z637 13),(R u115 (R u107 Z1792 107) 115),(R u126 Z2799 126),(R Z3956 u14 14)⟩,⟨(R u82 Z909 82),Z2029,Z3113,Z4037⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4163,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1229,Z2276,Z3633⟩,⟨(R u65 Z446 65),(R (R (R Z1496 u77 77) u94 94) u95 95),(R (R u115 Z2644 115) u123 123),(R Z3896 u14 14)⟩,⟨Z782,(R u98 Z1841 98),(R (R Z2884 u55 55) u64 64),Z3974⟩,⟨(R u82 Z998 82),Z2056,(R u127 Z3166 127),Z4057⟩⟩,⟨⟨(R (R (R u6 (R (R Z272 u2 2) u5 5) 6) u14 14) u22 22),(R u82 Z1316 82),(R u126 Z2361 126),Z3706⟩,⟨Z544,(R u34 (R u1 Z1668 1) 34),Z2700,Z3916⟩,⟨Z810,Z1903,Z2947,Z3992⟩,⟨Z1057,Z2109,Z3320,Z4079⟩⟩,⟨⟨Z335,(R (R Z1392 u95 95) u123 123),(R (R Z2458 u47 47) u64 64),Z3773⟩,⟨Z588,(R u98 Z1735 98),Z2748,Z3935⟩,⟨Z828,(R (R Z1984 u47 47) u55 55),(R u126 Z3003 126),Z4017⟩,⟨(R (R Z1151 u31 31) u55 55),(R u107 Z2198 107),Z3420,Z4104⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4139,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1214,(R u107 Z2254 107),Z3540⟩,⟨(R Z400 u70 70),Z1438,(R u98 (R u82 Z2587 82) 98),Z3850⟩,⟨(R (R (R Z721 u70 70) u77 77) u94 94),(R u34 Z1811 34),(R u127 Z2840 127),Z3961⟩,⟨(R u82 (R Z916 u66 66) 82),Z2041,(R (R Z3120 u123 123) u128 128),Z4042⟩⟩,⟨⟨Z159,Z1234,(R Z2323 u111 111),Z3641⟩,⟨(R (R (R Z484 u2 2) u14 14) u26 26),(R (R u30 (R (R (R Z1525 u14 14) u22 22) u26 26) 30) u62 62),Z2664,Z3901⟩,⟨Z786,Z1880,Z2901,Z3979⟩,⟨(R u82 Z1008 82),Z2060,(R u126 Z3220 126),Z4062⟩⟩,⟨⟨Z309,(R u82 Z1329 82),(R u126 Z2365 126),Z3735⟩,⟨Z550,(R u98 (R u65 Z1694 65) 98),(R (R Z2721 u55 55) u61 61),Z3921⟩,⟨Z814,(R u34 Z1911 34),Z2958,Z3998⟩,⟨Z1064,(R u34 Z2135 34),Z3327,Z4085⟩⟩,⟨⟨Z342,Z1401,Z2479,Z3800⟩,⟨Z597,(R u98 Z1742 98),Z2753,(R Z3940 u14 14)⟩,⟨(R u18 (R u1 Z836 1) 18),(R Z2006 u111 111),(R u63 (R u59 Z3019 59) 63),Z4022⟩,⟨Z1158,(R (R (R u107 Z2217 107) u111 111) u123 123),Z3460,Z4109⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
