import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s2479382 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 3408225) (lf 548875) (lf 548875)) (node (lf 1318945) (lf 15436914790) (lf 1318945) (lf 1318945)) (lf 1135011022429913244) (lf 827491)) (node (node (lf 112711552966797) (lf 86871619387416) (lf 112711552966797) (lf 112711552966797)) (lf 127005338427527) (lf 6241787981) (lf 132507057873101)) (node (node (lf 10182981059645553156114) (lf 639011) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 96218744414351) (lf 7852433491) (lf 9298276040562678857908)) (node (node (lf 7969714099905612644488) (lf 136351925076026) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1396146674501828646) (lf 9150593986187708924056) (lf 3195173))) (node (node (node (lf 11208417415) (lf 3309933) (lf 11208417415) (lf 11208417415)) (node (lf 53330676293661) (lf 131957099724906) (lf 53330676293661) (lf 53330676293661)) (lf 1679561) (lf 128108608413863)) (node (node (lf 96216999387275) (lf 136349643374616) (lf 96216999387275) (lf 96216999387275)) (lf 11879653513) (lf 5436465227) (lf 843823)) (node (node (lf 30238650343447) (lf 16241680498) (lf 30238650343447) (lf 30238650343447)) (lf 132503030849709) (lf 1540279456911474758) (lf 2072763)) (node (node (lf 50031738707987) (lf 14362001475) (lf 50031738707987) (lf 50031738707987)) (lf 35737953558553) (lf 68725987057755) (lf 3408183))) (node (node (node (lf 1138699) (lf 3506553) (lf 1138699) (lf 1138699)) (lf 725166411895472272) (lf 117661167575174) (lf 136904835915945)) (node (node (lf 97317584773263) (lf 131951865233436) (lf 97317584773263) (lf 97317584773263)) (lf 129204361715851) (lf 101553901283135817486237712) (lf 1990771)) (node (node (lf 87421443301511) (lf 128654538260526) (lf 87421443301511) (lf 87421443301511)) (lf 92487031301390908245950482) (lf 66526426882133) (lf 16980484285)) (node (node (lf 8043618172539944263826) (lf 15704342606) (lf 8043618172539944263826) (lf 8043618172539944263826)) (lf 833265998702641304) (lf 123709890928797) (lf 3547567))) (node (node (node (lf 13624270987) (lf 100065222246416) (lf 13624270987) (lf 13624270987)) (lf 1417379) (lf 15638012041) (lf 13355929156955920744490)) (node (node (lf 5570256915) (lf 15369224222) (lf 5570256915) (lf 5570256915)) (lf 15906218155) (lf 63228026183699) (lf 66528306159669)) (node (node (lf 7896026205551422750854) (lf 131953610063926) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 7852204085) (lf 123709622509769) (lf 3277077)) (node (node (lf 8117414157133615890572) (lf 14630559834) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 1548349) (lf 12986944727638820388896) (lf 3162451)))) (node (node (node (node (lf 1335431) (lf 3539297) (lf 1335431) (lf 1335431)) (node (lf 53328528793629) (lf 16108003440) (lf 53328528793629) (lf 53328528793629)) (lf 11806208974138999439392) (lf 1876195)) (node (node (lf 1171471) (lf 102264782405656) (lf 1171471) (lf 1171471)) (lf 8486322021408760414342) (lf 7315496973) (lf 132507057627309)) (node (node (lf 99516339658901) (lf 14630469667) (lf 99516339658901) (lf 99516339658901)) (lf 96768768655502) (lf 14564368595) (lf 1693419988130267192)) (node (node (lf 1269787) (lf 14362001472) (lf 1269787) (lf 1269787)) (lf 101717107957911) (lf 51133398212635) (lf 3326245))) (node (node (node (lf 13745036271623) (lf 3359091) (lf 13745036271623) (lf 13745036271623)) (node (lf 53330676293649) (lf 133057014022256) (lf 53330676293649) (lf 53330676293649)) (lf 1876173) (lf 1044962122311188646)) (node (node (lf 96217938911371) (lf 95667980976156) (lf 96217938911371) (lf 96217938911371)) (lf 15637749897) (lf 5302214671) (lf 7584161873)) (node (node (lf 47832447000599) (lf 16912769148) (lf 47832447000599) (lf 47832447000599)) (lf 132503030833297) (lf 119311441748167) (lf 1925339)) (node (node (lf 102815008792731) (lf 15435874371) (lf 102815008792731) (lf 102815008792731)) (lf 35737953542169) (lf 68725718605853) (lf 3359035))) (node (node (node (lf 5033271307) (lf 3375485) (lf 5033271307) (lf 5033271307)) (lf 319523) (lf 5973352521) (lf 8855486620552901755048)) (node (node (lf 97317584773257) (lf 10603487262) (lf 97317584773257) (lf 97317584773257)) (lf 8633913990596238000266) (lf 132506252353737) (lf 1666395641519685682)) (node (node (lf 118207768879239) (lf 138550143057966) (lf 118207768879239) (lf 118207768879239)) (lf 102816485367955) (lf 66526426882121) (lf 3195139)) (node (node (lf 1286173) (lf 16912449614) (lf 1286173) (lf 1286173)) (lf 1116994424494424216) (lf 139103053717661) (lf 3293509))) (node (node (node (lf 7453250302387237781643) (lf 9664315408) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 1876137) (lf 58829979639883) (lf 130307900137643)) (node (node (lf 12013707411) (lf 133051511095326) (lf 12013707411) (lf 12013707411)) (lf 12684992653) (lf 133605092925651) (lf 68727597867061)) (node (node (lf 84628054252200188107210772) (lf 12482773050) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 12685058227) (lf 119311441666201) (lf 3522841)) (node (node (lf 1288047087694561294) (lf 131956025983066) (lf 1288047087694561294) (lf 1288047087694561294)) (lf 68723839311931) (lf 123709622460577) (lf 3408215)))) (node (node (node (node (lf 89070240874630) (lf 3309923) (lf 89070240874630) (lf 89070240874630)) (node (lf 35736342749201) (lf 16644874360) (lf 35736342749201) (lf 35736342749201)) (lf 1441187618644951072) (lf 1892455)) (node (node (lf 43431850270727) (lf 117657945423896) (lf 43431850270727) (lf 43431850270727)) (lf 7046766631) (lf 13758980237) (lf 925803)) (node (node (lf 954862087250813074) (lf 1876131) (lf 954862087250813074) (lf 954862087250813074)) (lf 62126769446959) (lf 14832836821) (lf 136904835801273)) (node (node (lf 50029725442067) (lf 1876032) (lf 50029725442067) (lf 50029725442067)) (lf 101167352135830) (lf 1558296054712582170) (lf 3309867))) (node (node (node (lf 84122371432583) (lf 3539315) (lf 84122371432583) (lf 84122371432583)) (node (lf 123705863954589) (lf 138554706460786) (lf 123705863954589) (lf 123705863954589)) (lf 47834058006599) (lf 66527500755017)) (node (node (lf 783713206178758790) (lf 10469531676) (lf 783713206178758790) (lf 783713206178758790)) (lf 58827831894059) (lf 53331750412365) (lf 132507057856721)) (node (node (lf 30238650327047) (lf 11677491246) (lf 30238650327047) (lf 30238650327047)) (lf 1080961228892078224) (lf 118761685926086) (lf 2072701)) (node (node (lf 102814874558603) (lf 16643981379) (lf 102814874558603) (lf 102814874558603)) (lf 66524816023577) (lf 105180088500219139439820828) (lf 3522875))) (node (node (node (lf 5033385995) (lf 3506557) (lf 5033385995) (lf 5033385995)) (lf 1368227) (lf 14027399367) (lf 7315742819)) (node (node (lf 7674638256168252850312) (lf 102265185058846) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 3020251149) (lf 1080987069898653896) (lf 134706483585203)) (node (node (lf 118209782145171) (lf 12214452278) (lf 118209782145171) (lf 118209782145171)) (lf 6863008549520194945170) (lf 66526426865689) (lf 3350935)) (node (node (lf 121506572230805) (lf 15369683030) (lf 121506572230805) (lf 121506572230805)) (lf 1414163272302936090) (lf 9298167940976811278492) (lf 3424585))) (node (node (node (lf 42333143965709) (lf 15369109520) (lf 42333143965709) (lf 42333143965709)) (lf 1026919682631073954) (lf 128657491853515) (lf 68727060930667)) (node (node (lf 14161207443) (lf 11678277678) (lf 14161207443) (lf 14161207443)) (lf 26941189349415) (lf 133605092909203) (lf 136905641320661)) (node (node (lf 101715094462613) (lf 119859250413626) (lf 101715094462613) (lf 101715094462613)) (lf 12416622741) (lf 136903762026649) (lf 3359007)) (node (node (lf 88521357582479) (lf 15033213024) (lf 88521357582479) (lf 88521357582479)) (lf 68723839311925) (lf 123709823778976) (lf 3359067)))) (node (node (node (node (lf 9597689991) (lf 3342697) (lf 9597689991) (lf 9597689991)) (node (lf 35736342732825) (lf 131956831289446) (lf 35736342732825) (lf 35736342732825)) (lf 680003) (lf 7047274535)) (node (node (lf 43432789794827) (lf 126454038577176) (lf 43432789794827) (lf 43432789794827)) (lf 11879653543) (lf 15906611405) (lf 876647)) (node (node (lf 17044108140563) (lf 15704809578) (lf 17044108140563) (lf 17044108140563)) (lf 62126769446953) (lf 14832803989) (lf 136904768684216)) (node (node (lf 32437673615379) (lf 16241279040) (lf 32437673615379) (lf 32437673615379)) (lf 35737953558581) (lf 990912328639266970) (lf 3162419))) (node (node (node (lf 110512261177481) (lf 3375481) (lf 110512261177481) (lf 110512261177481)) (lf 88521223381137) (lf 98531217785703672605851654) (lf 136905372803303)) (node (node (lf 82209907429036952849072136) (lf 123155772080156) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 96218878664843) (lf 62128917192783) (lf 132506990739632)) (node (node (lf 84023517546404981246148614) (lf 123156980039726) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 63225878454323) (lf 118761685827734) (lf 1711436585126035516)) (node (node (lf 102815008776331) (lf 15033172046) (lf 102815008776331) (lf 102815008776331)) (lf 136901614297257) (lf 123709890977949) (lf 3440961))) (node (node (node (lf 11476770955) (lf 85771570872336) (lf 11476770955) (lf 11476770955)) (lf 368681) (lf 15638077641) (lf 59930564976683)) (node (node (lf 1812127763) (lf 117658348077086) (lf 1812127763) (lf 1812127763)) (lf 7315234829) (lf 50033618231379) (lf 1099011914909499570)) (node (node (lf 118209782145159) (lf 12214640694) (lf 118209782145159) (lf 118209782145159)) (lf 1482805) (lf 66526426767385) (lf 3383707)) (node (node (lf 8117288054694580748428) (lf 133055269191766) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 12685107371) (lf 1585320401323098192) (lf 3359055))) (node (node (node (lf 95118293049483) (lf 133050571571216) (lf 95118293049483) (lf 95118293049483)) (lf 127005338443943) (lf 1679437) (lf 68727060930605)) (node (node (lf 7748434236364146507923) (lf 12483584058) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3154468903) (lf 1089990970819895442) (lf 136905641074869)) (node (node (lf 119309428007061) (lf 126456320278586) (lf 119309428007061) (lf 119309428007061)) (lf 16443154581) (lf 136903761928345) (lf 3490079)) (node (node (lf 87971601793174) (lf 131956428636256) (lf 87971601793174) (lf 87971601793174)) (lf 103916399599773) (lf 133606435250403) (lf 3539291))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 3440993) (lf 9518817198302440800262) (lf 9518817198302440800262)) (node (lf 18144022470681) (lf 15704342629) (lf 18144022470681) (lf 18144022470681)) (lf 1135011022429847708) (lf 860261)) (node (node (lf 918828891648401546) (lf 10939990040) (lf 918828891648401546) (lf 918828891648401546)) (lf 127005875298439) (lf 7315529805) (lf 132507057873069)) (node (node (lf 86321931657363) (lf 1335374) (lf 86321931657363) (lf 86321931657363)) (lf 96768768688294) (lf 6241853525) (lf 2039929)) (node (node (lf 7969822190145161576596) (lf 138550948364346) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 1396146674501828630) (lf 1794139) (lf 3227941))) (node (node (node (lf 13355901063) (lf 3342701) (lf 13355901063) (lf 13355901063)) (node (lf 35736342700049) (lf 133056611369066) (lf 35736342700049) (lf 35736342700049)) (lf 1745097) (lf 127008828350631)) (node (node (lf 87420906365063) (lf 138548666662936) (lf 87420906365063) (lf 87420906365063)) (lf 15637815465) (lf 5436465223) (lf 647215)) (node (node (lf 47830836387863) (lf 16643981347) (lf 47830836387863) (lf 47830836387863)) (lf 97318524493969) (lf 1540279456911474710) (lf 1990891)) (node (node (lf 50031738707979) (lf 14630469699) (lf 50031738707979) (lf 50031738707979)) (lf 66524816023607) (lf 53332555816989) (lf 3424567))) (node (node (node (lf 1006739467) (lf 3539321) (lf 1006739467) (lf 1006739467)) (lf 1008894837821505680) (lf 126457260597382) (lf 136905372803273)) (node (node (lf 114909770817679) (lf 133051376877596) (lf 114909770817679) (lf 114909770817679)) (lf 6862972516324592599178) (lf 132506252353741) (lf 64329148424243)) (node (node (lf 100615985504407) (lf 131953073193006) (lf 100615985504407) (lf 100615985504407)) (lf 102816619602099) (lf 53332287348809) (lf 1139544861982818492)) (node (node (lf 8043618172539944263818) (lf 16107044942) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 1116994424628740264) (lf 139103322218701) (lf 3178821))) (node (node (node (lf 11476885643) (lf 102264245534736) (lf 11476885643) (lf 11476885643)) (lf 1482915) (lf 8560262142083443769480) (lf 15906726115)) (node (node (lf 5570453523) (lf 126454441230366) (lf 5570453523) (lf 5570453523)) (lf 12685025453) (lf 102157552558725185994768402) (lf 68727329415253)) (node (node (lf 1253401) (lf 133053121708086) (lf 1253401) (lf 1253401)) (lf 7852171285) (lf 136904298930391) (lf 3211543)) (node (node (lf 1302559) (lf 15369715802) (lf 1302559) (lf 1302559)) (lf 35738222026805) (lf 123709890961617) (lf 3277139)))) (node (node (node (node (lf 1204363) (lf 3162467) (lf 1204363) (lf 1204363)) (node (lf 18144022437905) (lf 16241279077) (lf 18144022437905) (lf 18144022437905)) (lf 1441187618913452080) (lf 1908965)) (node (node (lf 17043571204107) (lf 10201071640) (lf 17043571204107) (lf 17043571204107)) (lf 1384489) (lf 14027432139) (lf 9298240007368016167084)) (node (node (lf 117108525703317) (lf 14631067738) (lf 117108525703317) (lf 117108525703317)) (lf 96218677297294) (lf 14832804051) (lf 1693419988130136120)) (node (node (lf 32437673631771) (lf 14630469696) (lf 32437673631771) (lf 32437673631771)) (lf 101717107859607) (lf 50033349713947) (lf 3162407))) (node (node (node (lf 22541666230281) (lf 3391859) (lf 22541666230281) (lf 22541666230281)) (node (lf 87045020344130017658339344) (lf 136355548954736) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 1876181) (lf 127558852591782)) (node (node (lf 96217938911367) (lf 100066027552796) (lf 96217938911367) (lf 96217938911367)) (lf 8560118009301034123400) (lf 5302181903) (lf 7584161841)) (node (node (lf 30238650327059) (lf 100067235512366) (lf 30238650327059) (lf 30238650327059)) (lf 132503030800529) (lf 119311441748119) (lf 1925307)) (node (node (lf 120407194837147) (lf 15704342595) (lf 120407194837147) (lf 120407194837147)) (lf 66524816023605) (lf 68725987057749) (lf 3391803))) (node (node (node (lf 2885804043) (lf 3391869) (lf 2885804043) (lf 2885804043)) (lf 352291) (lf 7047094345) (lf 9150634525732254580904)) (node (node (lf 6493974569610265067656) (lf 10940039198) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1417261) (lf 123709085524113) (lf 1666395090623021106)) (node (node (lf 118209782161559) (lf 102266795671606) (lf 118209782161559) (lf 118209782161559)) (lf 102816619585683) (lf 66526426882073) (lf 3260675)) (node (node (lf 85837127663781805736280084) (lf 119861129461846) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 1531963) (lf 139103053652125) (lf 3342661))) (node (node (node (lf 1155085) (lf 117657408552976) (lf 1155085) (lf 1155085)) (lf 1482925) (lf 50033081278475) (lf 15772442795)) (node (node (lf 14161191059) (lf 136350046027806) (lf 14161191059) (lf 14161191059)) (lf 15906349229) (lf 118211795902611) (lf 112434528969722038816768052)) (node (node (lf 84628054252200188107210760) (lf 12482797626) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 12148170901) (lf 136903762043033) (lf 3391773)) (node (node (lf 1288046537603203086) (lf 133055537627226) (lf 1288046537603203086) (lf 1288046537603203086)) (lf 33539064504349) (lf 123709823844560) (lf 3424599)))) (node (node (node (node (lf 1543626759) (lf 3342691) (lf 1543626759) (lf 1543626759)) (node (lf 53328528793617) (lf 16912449637) (lf 53328528793617) (lf 53328528793617)) (lf 11806208974138999439392) (lf 7047274595)) (node (node (lf 25840603766799) (lf 119856968712216) (lf 25840603766799) (lf 25840603766799)) (lf 3825606697) (lf 14832771277) (lf 925799)) (node (node (lf 954862087519248530) (lf 15435874339) (lf 954862087519248530) (lf 954862087519248530)) (lf 62125695688721) (lf 16443449557) (lf 136905574121688)) (node (node (lf 32437539397643) (lf 15435874368) (lf 32437539397643) (lf 32437539397643)) (lf 101167352037526) (lf 1558295504352788506) (lf 3326251))) (node (node (node (lf 110511187370119) (lf 3309941) (lf 110511187370119) (lf 110511187370119)) (node (lf 88521357598865) (lf 138555109113976) (lf 88521357598865) (lf 88521357598865)) (lf 56630687899719) (lf 66527500754985)) (node (node (lf 1187857) (lf 10469621788) (lf 1187857) (lf 1187857)) (lf 58827831861259) (lf 44535523155985) (lf 132507057856689)) (node (node (lf 47830836371463) (lf 11677581358) (lf 47830836371463) (lf 47830836371463)) (lf 1466419) (lf 972895731106496662) (lf 1711436585663037532)) (node (node (lf 120407060603019) (lf 16912449603) (lf 120407060603019) (lf 120407060603019)) (lf 101717107974297) (lf 123709890978005) (lf 3350935))) (node (node (node (lf 5033517067) (lf 3539325) (lf 5033517067) (lf 5033517067)) (lf 1400995) (lf 14564270279) (lf 7315742795)) (node (node (lf 7674638256168252833928) (lf 10603724830) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 7315234859) (lf 1008921229187940496) (lf 16309313747)) (node (node (lf 100615985488007) (lf 117659958689846) (lf 100615985488007) (lf 100615985488007)) (lf 8929043885775664726162) (lf 66526963769417) (lf 3449251)) (node (node (lf 103914654638229) (lf 126458199326806) (lf 103914654638229) (lf 103914654638229)) (lf 1414162721943142426) (lf 9298154428528259072156) (lf 3457353))) (node (node (node (lf 86321394720907) (lf 126453501706256) (lf 86321394720907) (lf 86321394720907)) (lf 1368103) (lf 119860459298954) (lf 68726792478797)) (node (node (lf 12013756563) (lf 12214255651) (lf 12013756563) (lf 12013756563)) (lf 3288719403) (lf 1089990970954121427) (lf 136905641320629)) (node (node (lf 101715631349911) (lf 123157785346106) (lf 101715631349911) (lf 101715631349911)) (lf 16443187381) (lf 136904298930377) (lf 3408159)) (node (node (lf 87421577519247) (lf 15369764960) (lf 87421577519247) (lf 87421577519247)) (lf 68723839311917) (lf 123709555343520) (lf 3391835)))) (node (node (node (node (lf 10134610055) (lf 3359083) (lf 10134610055) (lf 10134610055)) (node (lf 53328528777241) (lf 133056342933606) (lf 53328528777241) (lf 53328528777241)) (lf 811075) (lf 6913024071)) (node (node (lf 43432789794823) (lf 128653061865496) (lf 43432789794823) (lf 43432789794823)) (lf 12416524455) (lf 14832738445) (lf 876623)) (node (node (lf 30238247673875) (lf 16107044899) (lf 30238247673875) (lf 30238247673875)) (lf 62126769446929) (lf 16443416725) (lf 2072819)) (node (node (lf 32437673615371) (lf 16643981376) (lf 32437673615371) (lf 32437673615371)) (lf 31339772813337) (lf 1810525) (lf 3277107))) (node (node (node (lf 900812294115631238) (lf 3408249) (lf 900812294115631238) (lf 900812294115631238)) (lf 123705863938201) (lf 127008023060679) (lf 132506789404873)) (node (node (lf 82209907429036952849055752) (lf 15369207836) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 129204361732267) (lf 53331750412305) (lf 1085497268139327664)) (node (node (lf 87421443301523) (lf 11677769774) (lf 87421443301523) (lf 87421443301523)) (lf 32439284424723) (lf 118211594469526) (lf 16980549869)) (node (node (lf 120407194820747) (lf 827470) (lf 120407194820747) (lf 120407194820747)) (lf 136901614297241) (lf 121510733455517) (lf 3473729))) (node (node (node (lf 13624254603) (lf 86871082516496) (lf 13624254603) (lf 13624254603)) (lf 434221) (lf 14027399305) (lf 7181459531)) (node (node (lf 3422740499) (lf 119857371365406) (lf 3422740499) (lf 3422740499)) (lf 11879686315) (lf 63228026200147) (lf 2007157)) (node (node (lf 6715326495144419672198) (lf 15369420854) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 3825639475) (lf 123709622509781) (lf 3457297)) (node (node (lf 8117414157133615939732) (lf 136353804124246) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 12550824107) (lf 1585320401323098144) (lf 3457359))) (node (node (node (lf 112710479093899) (lf 136349106503696) (lf 112710479093899) (lf 112710479093899)) (lf 127005875314855) (lf 6241755211) (lf 68726792233005)) (node (node (lf 1220629) (lf 524323) (lf 1220629) (lf 1220629)) (lf 3154468879) (lf 1089990970954113170) (lf 9298276040563618513108)) (node (node (lf 119307817394313) (lf 128655343566906) (lf 119307817394313) (lf 119307817394313)) (lf 9002857885867424759956) (lf 9150593986187843240136) (lf 3522847)) (node (node (lf 87971601793166) (lf 133055940280416) (lf 87971601793166) (lf 87971601793166)) (lf 139100905971869) (lf 1053968771944571042) (lf 3244381))))) (node (node (node (node (node (lf 1138823) (lf 3490145) (lf 1138823) (lf 1138823)) (node (lf 18144022470673) (lf 15705350250) (lf 18144022470673) (lf 18144022470673)) (lf 1135011022027194524) (lf 893029)) (node (node (lf 918828892453707914) (lf 95667712540696) (lf 918828892453707914) (lf 918828892453707914)) (lf 6715398561535624495238) (lf 5436448781) (lf 139104396091597)) (node (node (lf 117108257235091) (lf 14362001443) (lf 117108257235091) (lf 117108257235091)) (lf 792729753094504590) (lf 7852466261) (lf 66528305946681)) (node (node (lf 7969822190145161576584) (lf 548928) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1396146674501730326) (lf 51133398278219) (lf 3260709))) (node (node (node (lf 13356032135) (lf 3285391) (lf 13356032135) (lf 13356032135)) (node (lf 53328528744465) (lf 136355146301546) (lf 53328528744465) (lf 53328528744465)) (lf 1876169) (lf 127558852821190)) (node (node (lf 96216999387271) (lf 86871887822876) (lf 96216999387271) (lf 96216999387271)) (lf 12416524425) (lf 5436465167) (lf 1974385)) (node (node (lf 30238247673863) (lf 16644333688) (lf 30238247673863) (lf 30238247673863)) (lf 132503030849705) (lf 1540279456911376406) (lf 1990875)) (node (node (lf 87421711769747) (lf 15033172035) (lf 87421711769747) (lf 87421711769747)) (lf 66524279136297) (lf 68725718605909) (lf 3506487))) (node (node (node (lf 1812045835) (lf 3187075) (lf 1812045835) (lf 1812045835)) (lf 1008894837821472912) (lf 1646665) (lf 136905372803241)) (node (node (lf 114909770817677) (lf 136349911810076) (lf 114909770817677) (lf 114909770817677)) (lf 8633913991695816810658) (lf 123709085556881) (lf 1666395641519816786)) (node (node (lf 118208171548823) (lf 133052584837166) (lf 118208171548823) (lf 118208171548823)) (lf 100617462112403) (lf 66526963769431) (lf 3162371)) (node (node (lf 8043618171440365453450) (lf 16241279054) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 1116994424628740248) (lf 123709890863261) (lf 3195205))) (node (node (node (lf 13624369291) (lf 9664200720) (lf 13624369291) (lf 13624369291)) (lf 1417385) (lf 1663051) (lf 130307900334251)) (node (node (lf 10134659219) (lf 128653464518686) (lf 10134659219) (lf 10134659219)) (lf 11879686285) (lf 102158438002440724053245970) (lf 68727329415221)) (node (node (lf 48929945346057) (lf 136351656640566) (lf 48929945346057) (lf 48929945346057)) (lf 93091568025198314593337364) (lf 123709622509721) (lf 3424537)) (node (node (lf 1288047087694594070) (lf 126458467762266) (lf 1288047087694594070) (lf 1288047087694594070)) (lf 35738222026797) (lf 123709890961569) (lf 3342675)))) (node (node (node (node (lf 1335435) (lf 3228003) (lf 1335435) (lf 1335435)) (node (lf 35736342749209) (lf 16242221170) (lf 35736342749209) (lf 35736342749209)) (lf 1441187618913452064) (lf 1941733)) (node (node (lf 43431850270731) (lf 10201096216) (lf 43431850270731) (lf 43431850270731)) (lf 3288670247) (lf 14832738507) (lf 9298226494919463764140)) (node (node (lf 117110136348821) (lf 15033172003) (lf 117110136348821) (lf 117110136348821)) (lf 1450033) (lf 16443416787) (lf 1693419987324829752)) (node (node (lf 50029859676187) (lf 15033172032) (lf 50029859676187) (lf 50029859676187)) (lf 100617327796375) (lf 1558296054712647754) (lf 3309863))) (node (node (node (lf 40133852274697) (lf 3424627) (lf 40133852274697) (lf 40133852274697)) (node (lf 88521357631641) (lf 138554572243056) (lf 88521357631641) (lf 88521357631641)) (lf 125358554317000) (lf 127008761233574)) (node (node (lf 711647915559436422) (lf 102265050841116) (lf 711647915559436422) (lf 711647915559436422)) (lf 1400875) (lf 12322785372643846045710) (lf 7583965233)) (node (node (lf 47830836371475) (lf 102266258800686) (lf 47830836371475) (lf 47830836371475)) (lf 797232803100295312) (lf 119311441649815) (lf 1794235)) (node (node (lf 102814874558611) (lf 16107044931) (lf 102814874558611) (lf 102814874558611)) (lf 35737953443865) (lf 68725987057741) (lf 3440955))) (node (node (node (lf 5033287691) (lf 3416479) (lf 5033287691) (lf 5033287691)) (lf 417827) (lf 7047159881) (lf 9150666052578913616040)) (node (node (lf 7674566190327676371080) (lf 95668115193886) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 3288703019) (lf 132505178546321) (lf 16443662547)) (node (node (lf 100615985488019) (lf 12214337590) (lf 100615985488019) (lf 100615985488019)) (lf 133603213631667) (lf 66526963769429) (lf 3293443)) (node (node (lf 85837127663781805736280076) (lf 123159664394326) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 1414163272303001642) (lf 9298167940976811344076) (lf 3211591))) (node (node (node (lf 15944059559947) (lf 119856431841296) (lf 15944059559947) (lf 15944059559947)) (lf 1876141) (lf 99740291179273090748661770) (lf 1062978719843958954)) (node (node (lf 10403111059) (lf 138549069316126) (lf 10403111059) (lf 10403111059)) (lf 8707709976289488486540) (lf 133605361377491) (lf 112434676557187076642734132)) (node (node (lf 88520954929301) (lf 12482887738) (lf 88520954929301) (lf 88520954929301)) (lf 16443154611) (lf 136904298930389) (lf 3490077)) (node (node (lf 88521357615255) (lf 136354072559706) (lf 88521357615255) (lf 88521357615255)) (lf 68723570860077) (lf 1013430876934635680) (lf 3490135)))) (node (node (node (node (lf 2617434119) (lf 3211625) (lf 2617434119) (lf 2617434119)) (node (lf 53330676293663) (lf 16913309820) (lf 53330676293663) (lf 53330676293663)) (lf 581699) (lf 57731273482279)) (node (node (lf 43432789811215) (lf 123155503644696) (lf 43432789811215) (lf 43432789811215)) (lf 7046832169) (lf 15906513101) (lf 925775)) (node (node (lf 954862087519273109) (lf 15436374118) (lf 954862087519273109) (lf 954862087519273109)) (lf 35737416605713) (lf 14564368533) (lf 136905574121656)) (node (node (lf 50029725442059) (lf 15704342592) (lf 50029725442059) (lf 50029725442059)) (lf 100617260679318) (lf 121510733439179) (lf 3211569))) (node (node (node (lf 92919001391241) (lf 3342709) (lf 92919001391241) (lf 92919001391241)) (lf 123705863954585) (lf 56630687948871) (lf 66527500509225)) (node (node (lf 44533509398537) (lf 117658213859356) (lf 44533509398537) (lf 44533509398537)) (lf 90068884478223274941366282) (lf 53331750412361) (lf 132506789224625)) (node (node (lf 47832447049751) (lf 117659421818926) (lf 47832447049751) (lf 47832447049751)) (lf 32439284441139) (lf 118761685926038) (lf 1711436585663037500)) (node (node (lf 102815008776339) (lf 14362001486) (lf 102815008776339) (lf 102815008776339)) (lf 136901614297269) (lf 123709890977997) (lf 3375425))) (node (node (node (lf 9597722763) (lf 3383707) (lf 9597722763) (lf 9597722763)) (lf 1466531) (lf 15638012103) (lf 7315742763)) (node (node (lf 1204243) (lf 10603749406) (lf 1204243) (lf 1204243)) (lf 7315267629) (lf 1080978823225868432) (lf 16309182643)) (node (node (lf 118208171532423) (lf 119858981978166) (lf 118208171532423) (lf 118208171532423)) (lf 8929061900174174208146) (lf 53332287234073) (lf 3514795)) (node (node (lf 121506572181645) (lf 128657222615126) (lf 121506572181645) (lf 121506572181645)) (lf 12685107379) (lf 1843297) (lf 3162443))) (node (node (node (lf 95117487743115) (lf 128652524994576) (lf 95117487743115) (lf 95117487743115)) (lf 88859811084653856798556166) (lf 128656552321162) (lf 68726792478765)) (node (node (lf 14161240211) (lf 12215148598) (lf 14161240211) (lf 14161240211)) (lf 3288719399) (lf 981902380739747986) (lf 139104933028053)) (node (node (lf 119307817394325) (lf 12483076154) (lf 119307817394325) (lf 119307817394325)) (lf 12685058197) (lf 123709622395033) (lf 3440927)) (node (node (lf 720663361889681550) (lf 126458870415456) (lf 720663361889681550) (lf 720663361889681550)) (lf 68723839311901) (lf 1859683) (lf 3440987)))) (node (node (node (node (lf 11208351879) (lf 3244397) (lf 11208351879) (lf 11208351879)) (node (lf 35736342732817) (lf 136354877866086) (lf 35736342732817) (lf 35736342732817)) (lf 630857) (lf 128108608643271)) (node (node (lf 43433863667727) (lf 131951596797976) (lf 43433863667727) (lf 43433863667727)) (lf 15637749927) (lf 15906480269) (lf 876591)) (node (node (lf 47830433718291) (lf 16107462768) (lf 47830433718291) (lf 47830433718291)) (lf 91882494582086001678942224) (lf 1761367) (lf 2072811)) (node (node (lf 50029859659787) (lf 16912449600) (lf 50029859659787) (lf 50029859659787)) (lf 66524279136309) (lf 53332555817045) (lf 3391797))) (node (node (node (lf 900812294652502150) (lf 3424633) (lf 900812294652502150) (lf 900812294652502150)) (lf 123705863938193) (lf 118210990497927) (lf 132506789404841)) (node (node (lf 114908697059469) (lf 126454307012636) (lf 114908697059469) (lf 114908697059469)) (lf 102816082649227) (lf 62127843434513) (lf 132506990543024)) (node (node (lf 100615582834835) (lf 15369355310) (lf 100615582834835) (lf 100615582834835)) (lf 63225878470707) (lf 1777753) (lf 16980549853)) (node (node (lf 120409073868947) (lf 1876046) (lf 120409073868947) (lf 120409073868947)) (lf 136901614280857) (lf 121510733389981) (lf 3506497))) (node (node (node (lf 10403045515) (lf 10939924496) (lf 10403045515) (lf 10403045515)) (lf 10773348927599370633250) (lf 15638143177) (lf 7181459499)) (node (node (lf 5570224147) (lf 123155906297886) (lf 5570224147) (lf 5570224147)) (lf 12684992683) (lf 63228026216531) (lf 68727597867123)) (node (node (lf 7895918115861830975622) (lf 126456051843126) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 7852171315) (lf 136903762043093) (lf 3522833)) (node (node (lf 8117414157133615939724) (lf 138552827412566) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 12550758555) (lf 1585320401323032608) (lf 3539279))) (node (node (node (lf 95118293082253) (lf 138548129792016) (lf 95118293082253) (lf 95118293082253)) (lf 100617059360903) (lf 7315497035) (lf 110016382146554406048989228)) (node (node (lf 15944596496403) (lf 1335360) (lf 15944596496403) (lf 15944596496403)) (lf 97318524510375) (lf 1744981) (lf 9150688575524852891828)) (node (node (lf 119309428072601) (lf 131953878499386) (lf 119309428072601) (lf 119309428072601)) (lf 1499191) (lf 8265118743802991411352) (lf 3244321)) (node (node (lf 87971601760398) (lf 136354475212896) (lf 87971601760398) (lf 87971601760398)) (lf 139100905906333) (lf 1089997568963535010) (lf 3318163))))) (node (node (node (node (node (lf 1204359) (lf 3514795) (lf 1204359) (lf 1204359)) (node (lf 35736342749213) (lf 16107044965) (lf 35736342749213) (lf 35736342749213)) (lf 35738222010417) (lf 958565)) (node (node (lf 918828892453732493) (lf 100065759117336) (lf 918828892453732493) (lf 918828892453732493)) (lf 8486285992611741450374) (lf 7315628109) (lf 139104396091565)) (node (node (lf 99516339626131) (lf 14362632278) (lf 99516339626131) (lf 99516339626131)) (lf 96768768688270) (lf 7852433429) (lf 1693419988130267224)) (node (node (lf 7969822190145161560200) (lf 639040) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 1396146124410372118) (lf 51133398278171) (lf 3309861))) (node (node (node (lf 7305658333200028598407) (lf 3482023) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 53330676293657) (lf 138554169589866) (lf 53330676293657) (lf 53330676293657)) (lf 1745101) (lf 127558852821158)) (node (node (lf 96217938927759) (lf 10940022812) (lf 96217938927759) (lf 96217938927759)) (lf 15637881001) (lf 5302214727) (lf 7584194609)) (node (node (lf 47830433718279) (lf 16912449571) (lf 47830433718279) (lf 47830433718279)) (lf 132503030849681) (lf 1540278906820018198) (lf 1990843)) (node (node (lf 87421711769739) (lf 827459) (lf 87421711769739) (lf 87421711769739)) (lf 66524279136281) (lf 68725718605901) (lf 3522871))) (node (node (node (lf 2885787659) (lf 3219847) (lf 2885787659) (lf 2885787659)) (lf 1008894837687255184) (lf 4899528713) (lf 132506789159081)) (node (node (lf 114910844559501) (lf 138548935098396) (lf 114910844559501) (lf 114910844559501)) (lf 8633859947400709554314) (lf 132505178579089) (lf 1666395641519816754)) (node (node (lf 100615582834823) (lf 136351119769646) (lf 100615582834823) (lf 100615582834823)) (lf 133602945179827) (lf 53332287348761) (lf 3187075)) (node (node (lf 8043618172539877081226) (lf 16643981390) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 1116994424628641944) (lf 139103322218653) (lf 3227973))) (node (node (node (lf 13624500363) (lf 9664225296) (lf 13624500363) (lf 13624500363)) (lf 1482921) (lf 50033081294923) (lf 15906726059)) (node (node (lf 10403094675) (lf 131951999451166) (lf 10403094675) (lf 10403094675)) (lf 15906250925) (lf 120410953392339) (lf 68727597867093)) (node (node (lf 84628054144109948558278664) (lf 138550679928886) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 12416622771) (lf 136903762043081) (lf 3490073)) (node (node (lf 1288047087694594062) (lf 128657491050586) (lf 1288047087694594062) (lf 1288047087694594062)) (lf 35738222026781) (lf 123709890896033) (lf 3359063)))) (node (node (node (node (lf 1335443) (lf 3260771) (lf 1335443) (lf 1335443)) (node (lf 53328528793625) (lf 16643981413) (lf 53328528793625) (lf 53328528793625)) (lf 1441187618913386528) (lf 2007269)) (node (node (lf 17043571204103) (lf 10201186328) (lf 17043571204103) (lf 17043571204103)) (lf 3825541159) (lf 15906480331) (lf 9298240007367613317292)) (node (node (lf 954848893111279762) (lf 15033720928) (lf 954848893111279762) (lf 954848893111279762)) (lf 35737416622097) (lf 14295916693) (lf 136905641238745)) (node (node (lf 32437539397651) (lf 827456) (lf 32437539397651) (lf 32437539397651)) (lf 101167352135846) (lf 1558296054712647706) (lf 3244331))) (node (node (node (lf 40134926016521) (lf 3506547) (lf 40134926016521) (lf 40134926016521)) (node (lf 88521357631633) (lf 136355683172466) (lf 88521357631633) (lf 88521357631633)) (lf 1630279) (lf 1908841)) (node (node (lf 783705509597364358) (lf 10469507100) (lf 783705509597364358) (lf 783705509597364358)) (lf 32438747504683) (lf 1712209) (lf 62129722695729)) (node (node (lf 47832446984211) (lf 11677466670) (lf 47832446984211) (lf 47832446984211)) (lf 1080961229026328744) (lf 118211661586583) (lf 1135040162709586106)) (node (node (lf 120407060603027) (lf 16241279043) (lf 120407060603027) (lf 120407060603027)) (lf 66524816023593) (lf 68725987057693) (lf 3506491))) (node (node (node (lf 2885902347) (lf 3441021) (lf 2885902347) (lf 2885902347)) (lf 811043) (lf 99135754527527676485877768) (lf 1925227)) (node (node (lf 7674638256168252850316) (lf 100066161770526) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 4094009387) (lf 132506252353681) (lf 134706483716307)) (node (node (lf 118208171532435) (lf 12214362166) (lf 118208171532435) (lf 118208171532435)) (lf 133602945163411) (lf 53332287332377) (lf 3326211)) (node (node (lf 86322065875085) (lf 14362124374) (lf 86322065875085) (lf 86322065875085)) (lf 1414163272303001626) (lf 9298167940976811344028) (lf 3342663))) (node (node (node (lf 24740957921293) (lf 123154966773776) (lf 24740957921293) (lf 24740957921293)) (lf 1876149) (lf 120410282221707) (lf 1941613)) (node (node (lf 12013723795) (lf 11677319203) (lf 12013723795) (lf 12013723795)) (lf 1433647) (lf 120410953375891) (lf 139104933028083)) (node (node (lf 84122774184073) (lf 117660227125306) (lf 84122774184073) (lf 84122774184073)) (lf 12685090997) (lf 123709622493337) (lf 3522845)) (node (node (lf 88521357615247) (lf 138553095848026) (lf 88521357615247) (lf 88521357615247)) (lf 68723570860061) (lf 123709823844512) (lf 3539287)))) (node (node (node (node (lf 4764917767) (lf 3309929) (lf 4764917767) (lf 4764917767)) (node (lf 18143888220177) (lf 128658296356966) (lf 18143888220177) (lf 18143888220177)) (lf 614467) (lf 7047274567)) (node (node (lf 43433863553039) (lf 15369175064) (lf 43433863553039) (lf 43433863553039)) (lf 7046897705) (lf 14027432077) (lf 925743)) (node (node (lf 1237015) (lf 15704342563) (lf 1237015) (lf 1237015)) (lf 35737416572945) (lf 16443482325) (lf 136905573990584)) (node (node (lf 50031738724379) (lf 16107044928) (lf 50031738724379) (lf 50031738724379)) (lf 1515577) (lf 121510733439131) (lf 3244337))) (node (node (node (lf 110511187435657) (lf 3252619) (lf 110511187435657) (lf 110511187435657)) (lf 123705863954577) (lf 47834057990151) (lf 108807456308923179341512744)) (node (node (lf 82209907429036952849072140) (lf 119857237147676) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 102816082665643) (lf 44535523123217) (lf 132506990739664)) (node (node (lf 47832446984199) (lf 119858445107246) (lf 47832446984199) (lf 47832446984199)) (lf 63225610018867) (lf 972895731106496662) (lf 1711436585662906428)) (node (node (lf 120407194820755) (lf 14630469710) (lf 120407194820755) (lf 120407194820755)) (lf 101717107875993) (lf 139103322218715) (lf 3408193))) (node (node (node (lf 10403029131) (lf 83572547584016) (lf 10403029131) (lf 10403029131)) (lf 1859747) (lf 14564335817) (lf 59930565173323)) (node (node (lf 1543675923) (lf 10603839518) (lf 1543675923) (lf 1543675923)) (lf 7315365933) (lf 1728595) (lf 133605898215603)) (node (node (lf 118209782210711) (lf 123157516910646) (lf 118209782210711) (lf 118209782210711)) (lf 8929061901273685835922) (lf 66526963769369) (lf 3547567)) (node (node (lf 6936696433977169445004) (lf 131955757547606) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 103916399583387) (lf 53332287299617) (lf 3342667))) (node (node (node (lf 112709673787531) (lf 131951059927056) (lf 112709673787531) (lf 112709673787531)) (lf 100617059377319) (lf 128657491845258) (lf 68727060930637)) (node (node (lf 14161436819) (lf 12482723875) (lf 14161436819) (lf 14161436819)) (lf 3288719375) (lf 1089988771796639890) (lf 139104933028021)) (node (node (lf 119307280490633) (lf 15369453626) (lf 119307280490633) (lf 119307280490633)) (lf 16443220149) (lf 136904298930329) (lf 3473695)) (node (node (lf 720663361889681550) (lf 128657893703776) (lf 720663361889681550) (lf 720663361889681550)) (lf 103916399665309) (lf 106993846205060452603936802) (lf 3490139)))) (node (node (node (node (lf 13355835527) (lf 3260781) (lf 13355835527) (lf 13355835527)) (node (lf 53328528777233) (lf 138553901154406) (lf 53328528777233) (lf 53328528777233)) (lf 11953940565911115726914) (lf 128108608643239)) (node (node (lf 87420906365067) (lf 133051108442136) (lf 87420906365067) (lf 87420906365067)) (lf 12416589993) (lf 8707854109071898132620) (lf 843855)) (node (node (lf 17044108140551) (lf 16241279011) (lf 17044108140551) (lf 17044108140551)) (lf 97318524526737) (lf 48934106587159) (lf 2072795)) (node (node (lf 50031738740763) (lf 639043) (lf 50031738740763) (lf 50031738740763)) (lf 35737953558569) (lf 53332555817037) (lf 3359031))) (node (node (node (lf 900812294652559497) (lf 3449251) (lf 900812294652559497) (lf 900812294652559497)) (lf 123705863905425) (lf 127008023044231) (lf 136904835915977)) (node (node (lf 114908697059465) (lf 128653330300956) (lf 114908697059465) (lf 114908697059465)) (lf 129205167055019) (lf 62128917192721) (lf 132506722107568)) (node (node (lf 118207768879251) (lf 126455514972206) (lf 118207768879251) (lf 118207768879251)) (lf 92484965266054652776169490) (lf 53332287348821) (lf 16980484317)) (node (node (lf 120409073868939) (lf 15435874382) (lf 120409073868939) (lf 120409073868939)) (lf 136901614182553) (lf 139103322218709) (lf 3522881))) (node (node (node (lf 11476787339) (lf 95667175669776) (lf 11476787339) (lf 11476787339)) (lf 1384611) (lf 14564270217) (lf 7181262891)) (node (node (lf 3422773267) (lf 10604027934) (lf 3422773267) (lf 3422773267)) (lf 11611234445) (lf 63227757748243) (lf 66528306159701)) (node (node (lf 7896026202252887867526) (lf 128655075131446) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 4094107701) (lf 119311441764505) (lf 3195157)) (node (node (lf 8117414155484147122316) (lf 123159932829786) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 846779546229620890) (lf 1585320401054597152) (lf 3244369))) (node (node (node (lf 112710479126669) (lf 85772107743256) (lf 112710479126669) (lf 112710479126669)) (lf 127005875364007) (lf 5167996941) (lf 139104396091627)) (node (node (lf 29139004497941) (lf 1335363) (lf 29139004497941) (lf 29139004497941)) (lf 97318524477583) (lf 6241820755) (lf 9298262528114529304756)) (node (node (lf 6789122479188201341064) (lf 133053390143546) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 11437233557518980268054) (lf 9150562459341049888920) (lf 3178789)) (node (node (lf 87421510402190) (lf 138553498501216) (lf 87421510402190) (lf 87421510402190)) (lf 1135011022429913260) (lf 1089999767986790562) (lf 3375457))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xc4e189831b125d 0xc4c42f831110c9 0x28ac34a89c68627 0x1a4c34a89be946b) (w 0x28e622b842c946f 0x1ed451dc8550ee1 0x226251fc1e5147b 0x21543da4a418aae)) (q (w 0x291651e840e9487 0x28ac4fc85571139 0x29260cf81e4948f 0x10443dfc7570f7d) (w 0x287452089f49497 0x10443aa87bc9483 0x20fc41e4a4d8ef2 0x1c24528c7b9149f))) (q (q (w 0x15a42164a538822 0x295e41f880294ab 0x1c2c2ef8a59907a 0x297610a85de94b7) (w 0x20e252fca3b0ffd 0xec43854a6190aa 0x1ea642a87a894c7 0x1ff43c34a658ffe)) (q (w 0x1e1e20f825d0f92 0xe42530ca610f3d 0x122c51c4a67872e 0x1dee3ab877a94d3) (w 0x1042535c2bf0615 0x168c4604a6d8622 0x4d45244a6f93d2 0x29ce1f388c094e3)))) (q (q (q (w 0x264a53ac1170721 0x14e253bc9970d26 0x67c0f34a798292 0x854108886e94f7) (w 0x29fe11b81fc94fb 0xd043bf88450f31 0x55c0ff479984ba 0x2a0e1d183809503)) (q (w 0x2a1622a86210c95 0x1ae2543c3e90815 0x14e2544c6bf092a 0x110a545c45108ae) (w 0xd9c1a84a8d88a2 0x2a3e3d487b486a3 0xfa42068a91879a 0x19fc35b4a93842a))) (q (q (w 0x1fec41b87c6952b 0x189a2d8c5b1083e 0x15ac38c47fb84fe 0x103c51e81e8952f) (w 0x2a6e2ba85f29533 0x2a76425884d1001 0x5140fe4a9f8bba 0x2a8e0a281f89543)) (q (w 0x42552c8cd126a 0x2aa60548aa7920e 0x2aae2b281450301 0x24ac47a80a90021) (w 0x2abe3ac8848955b 0x2ac60a285690301 0x1ef4559c8071009 0x1f6a55bc5dd156b))))) (q (q (q (q (w 0x13242f947db904e 0x1e8e3a987a29573 0x17723b8caaf0ee1 0x21343db4abb94be) (w 0x2afe2078abd9096 0x1ffc560c8550fe1 0x2b163aa87ae9587 0x1dcc3d5c84d0f55)) (q (w 0x2b1656287f6958f 0x2122485c90b0021 0x2adc2074ac99582 0x24a649480109597) (w 0x4247ec8fd0021 0x23e4008490f921e 0x2b360d281a711f3 0x2b3e2e185bf0859))) (q (q (w 0xc0a52ac55f14a9 0x13b42984ad184fe 0x2b5655a840e95a7 0x702555c2351555) (w 0x420e0c1c30016 0x244621681c39222 0xe123cfc8550f3d 0x29443854ad794c2)) (q (w 0x2b6e3df840e95b3 0xe1456ec79f0f69 0x2b863aa87a495bf 0x1dd4571c83f0fd5) (w 0x2b9e42a87e695cb 0x1e8c3ba4ae99072 0x23d647a801095d7 0x276a576c2b9060d)))) (q (q (q (w 0x2bbe4c489530746 0x1ffa578c27f0729 0x21344254af395ce 0x1de63aa87789097) (w 0x9c257ac56b0e2d 0x290c3f34af7853a 0x26341d189fc8fcf 0x20142ee4a4392ae)) (q (w 0x241c13847558eaa 0x1f0c20f490793a2 0x239c34a88d695f3 0x265c34a898695f7) (w 0x9743a8878895fb 0x1e2605481fa8ea3 0x6d457fc13b03f1 0x2c0e4b488fd1603))) (q (q (w 0x1c6430786f315ed 0x14d257bc2510e2e 0x9541ca4b0589de 0x2a40ff4b0784a2) (w 0x1e82585c1b91613 0xe1c1e78b0d8f56 0x2c460db81f8961f 0x2b3a3ecc8550fb1)) (q (w 0x21343f94b138992 0x1d7a58bc7e9162b 0x13742c7475f908e 0x259c58989609633) (w 0x1bbc3894b1b92b6 0x275c31c89d28ddf 0x9e431e862a963b 0x24fc31c8942963f)))))) (q (q (q (q (q (w 0x16d40e080689643 0x1a6c4a04b23891a 0x2392593c933164b 0x18aa594c8e70d22) (w 0x9fc1854b2b84fe 0x238c34f88d6965b 0x235c34d88e4965f 0xfa41f388c69663)) (q (w 0x230c1f3897e9667 0x262c26e8998966b 0x252259bc72d0e4e 0x289a59cc8a907ea) (w 0x261a59dc8bf07ea 0x2cfe4978b3d8d46 0x425a0ca4d03d1 0x2c1c0084b4391e2))) (q (q (w 0x14640e88112960f 0x1a7c4c94b4581ce 0x1a7c4e94b47930e 0x240c0084b49936a) (w 0x2d2e1b581129207 0x2a225a6c2bd060d 0xff40ef4b4f8642 0x13ac29a4b518b96)) (q (w 0xa1a5aac55f16a7 0x1164325428784a2 0x22f25abc6bd0d72 0x2d664bc88e30316) (w 0x2d6e305860f0e29 0x2d7622b845d0d7d 0x2d7e510869d1285 0x2d7c34b86911281)))) (q (q (q (w 0x24d42a2894696bf 0x24e434e89f696c3 0x27fc2d489de96c7 0x12543474b659172) (w 0x215440d468f8c1a 0xfbc15883d09037 0xf1c13383c496cf 0xf1e41f882c878b)) (q (w 0x2154414482d8f5a 0x2da633786b890ab 0x5145b5c22d03f1 0x99413583c296db) (w 0x2dc614f832c96df 0x1cdc5b9cabd0819 0x2dde55e873696eb 0x2de6415884d0f41))) (q (q (w 0x1782414caaf1051 0x6940fc45e194b2 0x2dee1538462955f 0x20f439b8753109d) (w 0x5540a780108ea7 0x2df6306868c907b 0xf3a5bfc84b1075 0x2e0e2068b81951e)) (q (w 0x1dfc5c2c8450e89 0x1c225c3c25d0006 0x1b7c3854b898c5e 0x2e2e2ab870a8dbf) (w 0x20aa5c6c6dd11d5 0xc3435e482b909a 0x2e460db88fc971f 0x28945c9c3a31329))))) (q (q (q (q (w 0x2e365c688ec972b 0x1d163a387450005 0x243a3a3c6dd0d91 0x29843864b97836e) (w 0xb6c1644b99870a 0xc2a5cdc30b0612 0x2e6e5cd825104a6 0x2e761d083a31141)) (q (w 0x10345cfca8f07a1 0x24ac1d1892e9743 0x2e961d0894a9747 0x1cda3abc7570f61) (w 0x2e744c347b18dba 0x2e2e1d38b8a974f 0x17f22f0c5570bc2 0x21222fec2570c12))) (q (q (w 0x11642694ba98f52 0x10425d5c6b90d7a 0xf9c4c34bad8746 0x2ec6156830a975f) (w 0xafc1834bb384e6 0x2ede5868380976b 0x1b2a5dcc3a311a5 0x144c37e4bbb867a)) (q (w 0x103456e8382977b 0x2f0614c8306977f 0x1ada5e1c33d079d 0x19bc35b4bc58c76) (w 0x1f0c42287e0978f 0x1f5642287d48fc3 0x1c325e4c6dd1391 0x18bc3144bcb8c5e)))) (q (q (q (w 0x250c1878876979b 0x2f461778311179f 0xe125e7c313179d 0x19c439c4bd384e6) (w 0x2f5e1d3899a97ab 0x14ec29a84530885 0x2f6e2da842c97b3 0x1c225eec3ef115d)) (q (w 0x18c0fd4ad795ae 0x84012853a97bf 0x2f8e288842c97c3 0x2f962498a8b0a6a) (w 0x1adc35e82a30c95 0x156c2b0842c97cf 0x25325f5c53517d3 0x2fb61cb83a70726))) (q (q (w 0x10b25f7c2310be1 0x19bc5c74bf18ae6 0x2fce13283c8971f 0x1bfa5fac50b0859) (w 0x2fde389871906e6 0x1c2a5fcc5b317b5 0x2ff636e8bfb8a96 0x1c4c38b82a70c91)) (q (w 0xa7c15187188c93 0xc2418582b90662 0x3006160830a97ff 0xe541c8829b050d) (w 0x220e44180109807 0x1d64602c8490e71 0xc5c287c28eb3 0x142c2f747c3883e))))))) (q (q (q (q (q (q (w 0x97c0084b858a6a 0x301e264842c84bf 0x3026389860f17ed 0x17ba605c09f03f5) (w 0x15fc606c5f30926 0x17ba607c421084e 0x22d2608c5f108ae 0x7ea609c9cb032e)) (q (w 0x17ea60ac09f046e 0xe421645fb8c12 0x114c220403984d2 0x2b5656a85da982f) (w 0x173e2e784270ba1 0x29e22e8c4bf0bbd 0x8d45804a7994aa 0x306e56e84109833))) (q (q (w 0x2f3a60ecae50a45 0x176a60fc30d060e 0x48c0f24c2194be 0x309631185fc9847) (w 0x1dca613c3450721 0x2b1c0f34c29909a 0x30ae1f48211079e 0x30b6233846b0f85)) (q (w 0x30be22c84510c55 0x14d2618cac707a1 0x2bac0f44c338ac6 0xfd42064c358706) (w 0x2b6656c840c986f 0x17ac2f7823d09a9 0x218261cc4270846 0x89c1118957099e)))) (q (q (q (w 0x1a3624c868c9877 0x1d662c687590fe1 0x177a3f8c6390d7d 0x1fca61ec52515e6) (w 0x164452487f39852 0x15bc2164c29833e 0x18bc35f4c3f8aea 0x310e3868c41861a)) (q (w 0x2fc2622c3b10822 0x130c6034bf18ada 0x11a40c68590980f 0x1adc173868c988f) (w 0xae41384c498d7e 0x312e14082790022 0x2d7435c86890859 0x10b424a866c989b))) (q (q (w 0x177a534c45714d2 0x31460f38c4f94be 0x792629c0950976 0x81443f4c558316) (w 0x16842c84c5790ae 0x2f065e0830a98b3 0x2b0e2c78ac30bb5 0x1fdc3628807105d)) (q (w 0x3176152803a98b7 0x11b43a787b30fad 0x8cc0fe4c5f8006 0x318e34a894298c3) (w 0x319604f823303e9 0x24fa570cae10fd9 0x2bac1c14c678d3e 0x24ca634c1e515d7))))) (q (q (q (q (w 0x176a635c93f0d3e 0x7a23f5c7eb14ae 0x189a52bc52315ca 0x177a636c27b0c7a) (w 0x89c4974c6f896a 0x1f2e3e5841e98e3 0x1ce2639c14b1109 0x89c2068c75957a)) (q (w 0x12bc2ee4c7787d2 0x31ee1f4892c98f3 0x14c23f6c8070fd9 0x1efc61b4c7d8886) (w 0x1f043d34c7f9012 0x32061f788a88f4f 0x320e29880230a69 0x201440388510e71))) (q (q (w 0x32161f783ce900b 0x31f2643c7a7070d 0x297c0f34c7d9906 0x14f42ed4a5f8bba) (w 0x19262b186489913 0x792645c5630bd5 0x12542f54c8d826a 0xa7c1c94c8f8932)) (q (w 0x324e07883909923 0x1904313829b0e31 0x325e13d8626992b 0x32664a186951265) (w 0x11023e3c7c7083d 0x326e3128627004a 0x18e43894c9d8c5e 0x328659c892e993f)))) (q (q (q (w 0x1642651c6db0e6d 0x2bcc2ec4ca5833e 0x1f263e4841e994f 0x31f2654ca590e0d) (w 0x28c0084cab8ac6 0x69c41e81fd034a 0x2a9446688a910be 0x80410a82210452)) (q (w 0x107a41ec51d11e2 0x201c3fb47e18fc2 0x23c663f85da8fef 0x24bc5d183b118e5) (w 0x31ce528840c9747 0x31fe2f885110be5 0x177a656c62f0e0d 0x2ea439b4caf895e))) (q (q (w 0x32ce31c86b69963 0x2b6265ac1ff1199 0x2540f34cb78762 0x2d2e0748b4a9973) (w 0xd522fdc2570bf5 0x944142435584aa 0x1bee30786fa850b 0x1bfa37ec60f0df9)) (q (w 0x95c2ff46ff8c1e 0xd4e12a83528bff 0xb12161c2530585 0x94c16442c584a6) (w 0xb1e12982c68593 0xd5a144c2510511 0x182c542435784aa 0x1c063078700950b)))))) (q (q (q (q (q (w 0x1a2a326c60b0c99 0x182c325468b8c1a 0xd4612a83508c97 0xad25dec60f1779) (w 0x180c31b42b58496 0x11b620b846c8c6f 0x1baa376c6070dd9 0x9341a046eb8c0e)) (q (w 0xcfe126833e8683 0x138a33ec6050cf9 0x106427244e38832 0x9d6124827489cb) (w 0x17da21cc4150871 0x4fc5aa45f7849e 0x2d460408b5096ab 0x1e62600c0a91801))) (q (q (w 0xec45f64799849a 0x30e62e08c3897db 0x317a625c2531895 0x17145914c5f882e) (w 0x30b620b8c2c9647 0xa5ffc0a917fd 0x1d3c001474d8e9a 0x1d263a480028e9f)) (q (w 0x972001c74b0005 0x1e0412e474b8efe 0x1e063c1825c8eff 0xd9212ec78504b9) (w 0x1f1420f43658f3a 0x1e0e3e9844e883f 0x1daa227c7d1089d 0x21341b2476b909a)))) (q (q (q (w 0x1d9641f876486cb 0x1d6a227c83f089d 0x209c3c1475b904e 0x1d9e40387668f07) (w 0x1d723b6c8070ed9 0x1f043b4475d8f82 0x1dbe3e0876e8ed3 0x1e2a3c2c8451015)) (q (w 0x211c3a4478b908a 0x1dfe423877e8e93 0x203220fc847083d 0x20dc3c0479d906e) (w 0x1f0641b87c68f03 0x207a3e2c825101d 0x209400147c7904a 0x976412825c8007))) (q (q (w 0x1f223a6c7fd0e99 0x1ecc3c947c98ffa 0x1d3e3d9874e8f27 0x42128c2510021) (w 0x95c008426384c6 0x94e129801084af 0x4212ac2550021 0x23fc008426184c2)) (q (w 0x1f4646580108f67 0x423e9c9150021 0x247400847fd9242 0x202e4538010900f) (w 0x42406c9250021 0x2174008480f9232 0x2600482708023 0x9c2006c00d04e1))))) (q (q (q (q (w 0x106c2fb400f801e 0x18242ff42718c02 0x17fe14e8a848bef 0x314a40fc49b1645) (w 0x15043e448258426 0x65c64248278a92 0x20fe0ab892a906f 0x110a422c38906a1)) (q (w 0x2412a4847803e 0x67c611484d801a 0x8ec1188885119a 0xf9c206485d8402) (w 0x232e1d88c36914f 0x104247fc4990d79 0x18cc3c349158762 0x320439b46318c62))) (q (q (w 0x300a319c59b0b8a 0x148a48cc00701e2 0xe0a48ec70b15d2 0xb9c5be49218f4e) (w 0x2c9a492c6b70d7e 0x1fcc2c94a858e46 0x1ce456485909647 0x300e1f785a9032e)) (q (w 0x2332629c6f1193d 0x10c43e1483f907e 0x53412b4c81886e 0xec42064c8582a6) (w 0x31d42074cbb87d2 0x32762fa8c9c997b 0x44227ac0f109e9 0x7640ee80e506ea)))) (q (q (q (w 0x1d3c4094cbf83f2 0x330e11e85f09983 0x79a662c5c5098a 0x103a3b8c7390ee2) (w 0x29443864cc7861a 0xc343178cc98822 0x2922665c6bd0d6e 0x2d0a522c3e9148a)) (q (w 0x2d0e006800f0012 0x10bc31782730c55 0x333e00381c4999b 0xe4256dc30d15b5) (w 0x3122668c34f029a 0xccc5334cd38c72 0x19bc1868cbc94cf 0x32f631c86b70d7e))) (q (q (w 0x314a66ac43f0a75 0x13846164cd78ada 0x336e2c7859119b3 0x247266ecac90b1d) (w 0x327c635491d8252 0x337e3f9858e98d7 0xc3439c866f0d79 0x65c66e873699c3)) (q (w 0x1cac5af4cdd87de 0x1b1432b873299c7 0x163a32bc84b0b1a 0x1cac5934ce59582) (w 0x137466e8ce7925a 0x1704454859b126a 0x251c36e85b3126e 0x16fc4a48a85128a)))))))) (q (q (q (q (q (q (q (w 0x20fa674c93d085a 0x20dc254833d03d6 0x1dec3ab8ac10b22 0x65c39b88531092) (w 0x45c36e892d07de 0x33ae3958b24907f 0x33a429a8933107e 0x22a428585110b36)) (q (w 0x251c2d989370b82 0x16fc4a48a85128a 0x24ba674c93d085a 0x212439c86a70816) (w 0x163c3fc8ac10f7e 0xe5c49683ef032e 0x1efc2094ced89ba 0x338c676441390a6))) (q (q (w 0x22a44a4859b1286 0x17042df893518d6 0x2a144a285b3126e 0x144428b8ce90e2e) (w 0x163a635c93d085a 0x338e39b88370d86 0x31ac64c8c9f1955 0x144428b8ce90a16)) (q (w 0x1042635c93d085a 0xec409185230fce 0x24bc44288cd0a96 0x8f411d82310626) (w 0xcf463447e78402 0x2afe55f873699d3 0x33b636e85a907ea 0x8fc3df88cb1109)))) (q (q (q (w 0x33b439b831310a6 0x1b7449785a907ea 0x4a429148cb8402 0x33c600e825099df) (w 0x247253ac33314e9 0x1d4c385491d874e 0x1d4e36e85a907ea 0x152c091820b14ad)) (q (w 0x1b1464e870699e7 0x4cc0968c2c993b 0x2b8c2c984a70a4e 0x79c3b98775162a) (w 0x23344548095031a 0x8fc11a823b10be 0x24ec2a58549110a 0x148267ac20111de))) (q (q (w 0x2c545718593094e 0x6340f387730eea 0x217c46688a9012a 0x80411f82350476) (w 0x48c2914cf599ea 0x208267bcae7119a 0xb5c67cc67d0f92 0x33f604a81e899f7)) (q (w 0x1dfc67fc8150c6d 0xc5418b83f11a03 0x20e4208840d0e12 0x33041384d038f6a) (w 0x1b1408f8119033a 0x28ec42a81e903ce 0x25434f869b1a06 0x2dda08cc6dd0762))))) (q (q (q (q (w 0x2ce408fcc370b52 0x46446682311152 0x24c449d87310dba 0x4661d8820111de) (w 0x2ce6290861b0d89 0x33ca5bbc0a303f9 0x82c6114cc1812a 0x293c3da8c4499e7)) (q (w 0x2a82622c7751476 0x232c4544d03846a 0x341e38e8b249a0b 0x342e3a98d099292) (w 0x8c442f8cc11199 0xec468588a9047a 0x24bc67a88850a96 0x16a441f4cf589ba))) (q (q (w 0x20fe38e872b1292 0x1c743958c7b1291 0x1a6c3da8941081a 0x339a63dc1e51476) (w 0x8044668c7b033e 0x20fc5924c7b9266 0x2e8c63d82311152 0x24d429a8117125e)) (q (w 0x2d7a41fc93319ea 0x22a446589490e3a 0x1f9e4a184dd0fce 0x341241fc83f0bdd) (w 0x19b2465c9431872 0xab423285f50cde 0xf442c986c50e6a 0x1eac58a882b1096)))) (q (q (q (w 0x133c42f8cb90ee6 0x1b740cf83e91196 0x1c743958949125a 0x233449789330402) (w 0x3422465c933164a 0x1a9468585590232 0x221442f84d50762 0x8c411a82371152)) (q (w 0x17bc499892f1196 0x251c41f84d70bd6 0x24f421684fd18d6 0x2c9a08cca85128a) (w 0x46441fc9370e52 0x232e2d48cdc8233 0x327438e86dd1291 0x1a6c49f8b279282))) (q (q (w 0x2b9c41588390d3e 0x2c9a5d1c9330fd2 0x1fd41e38a4f0d36 0x30b40fc81890b26) (w 0x48c08e893f119a 0x10dc21a8431022e 0x23bc49d85210a46 0x2e8c499893509ba)) (q (w 0x221429e894709fa 0x156c49a84dd0ade 0x251449e842d0232 0x19dc3c3411d950a) (w 0x47441f44fd8cf2 0x20e41188cf6823b 0x1b743a9870b1152 0x164a33bc3b109ba)))))) (q (q (q (q (q (w 0x1ea456083d10cbe 0xf9c0cb840d0f6a 0x1f9c622885d1152 0x1c743908941125a) (w 0x24bc1d886771292 0x2b6233bc20109ba 0x24bc33cc3b107d2 0x1c7c49689490dba)) (q (w 0x17a433b89370e5a 0x24d4442811d0402 0x46429e855b0ade 0x25144a3893d085a) (w 0x18e464d4119950a 0x23340cf8cb8823b 0x1cdc2d488a90462 0x1ed43db8a3b1096))) (q (q (w 0xe5c49783e9081a 0x327c31c86db0e32 0x1cac4968c670402 0x133c42f85ef1266) (w 0x15b463585eb1932 0x46608c893d085a 0x19de1cb86db0e2d 0x342449981191649)) (q (w 0x65c67141199266 0x139c29a47538b52 0x1f9e3948b248f0f 0x163a08cc119107d) (w 0x46241fc18d0b52 0x3dc48c485d981a 0xc34676892e9233 0x217c6608884964f)))) (q (q (q (w 0x22a25d1c23d0476 0x12642e286bd164e 0x1a544a184c30bd6 0x46442e8d090402) (w 0x25144a389371266 0x316c2c6485d950a 0x316e31786b6964f 0x31ae3fa8a4f0e0e)) (q (w 0x163440885a50f91 0x1b14253843104e2 0x20e457388550a42 0x2f9c31786110e0e) (w 0x193c3408c6b0d6e 0x31ee26e86dd08f2 0x24b43838b7f0c65 0x250435b872b0c5e))) (q (q (w 0x124c34a869b1286 0x3262319c6dd0932 0x46431985f10986 0x2a144a289471266) (w 0x21744998d090a7a 0x2d0e49e8b428c67 0x148464cc4a30bb1 0x1fd458a8ae31002)) (q (w 0x17645798520993b 0x32742c684a1094e 0x14d2660c4dd193b 0x172c2164cdd828a) (w 0x20f44974ce38b92 0x339e2fa86ca907b 0x211e29c884703f9 0x103267ac3291685))))) (q (q (q (q (w 0x34244994cf7844e 0x14c407884f89a0b 0xb5c33e4d0b8a72 0x336a686c7330e6e) (w 0x19f266dc1e70026 0x18ec3124d0f903a 0x2f1a689c43b1a23 0x345638387330c5e)) (q (w 0x163a68bc71d1291 0x2a9466e818909ae 0x336c5244aa5919a 0x1cac4964cdb833e) (w 0x24ec5528cdb99b6 0x1ffc3bd8ac111de 0x250441e85dd1012 0x2b0466d483d8d36))) (q (q (w 0x343442988490ef6 0x2c9c26b8cdd119a 0x1f2440e881104e2 0x175c25084b10f82) (w 0x250447789311276 0x175e34f853d0d36 0x2332552c22d1941 0x212c39b8aa519b6)) (q (w 0x1ffc400877b1582 0x20f410085dd1012 0x342439886dd0bae 0x250434a88ef1276) (w 0x15142a9853d0d36 0x155c4428b610a9a 0x107c67f45d7928e 0x1c1c38584db052e)))) (q (q (q (w 0x213c5608a4f0b1a 0x136c2c6483d9092 0x19bc40e8c6b0f82 0x12c441e87331a1a) (w 0x1a7c25784a1096a 0x343241ec6dd0d36 0x20644118637083a 0xb5c14b835f0ea2)) (q (w 0x1ccc39b87070e16 0x2004401884b149e 0x341436e883d0bb2 0x251c47789311276) (w 0x1a6c34f86951286 0x168468442978bae 0x10ec3124297852e 0x115422886b68baf))) (q (q (w 0x1af422c86b89033 0x1a6c3918940907b 0xa5e14b8945154b 0x11d2593c30d0821) (w 0x1f9c49b4475891e 0x138a14bc29716c3 0x31ae36386c501c6 0x3352248c4910199)) (q (w 0x2a742ed4ca182b2 0x176a66dc73719ab 0x31aa67fc40d156a 0xd415547e18fc2) (w 0x18b422a862698d7 0x342625786b69a0b 0x79268cc43f0a71 0x1ed42084d1b9576))))))) (q (q (q (q (q (q (w 0x347e07983909a3b 0x2e8e1188ba31199 0x2492690cc070be1 0x114c3124d2388ba) (w 0x301c35b85f30cc6 0x1a5449f89430c76 0x2e8c31984230d3e 0x1cbc26e88cb1152)) (q (w 0x251436e87e7126e 0xa5c49c8947127a 0x2a1449689351292 0xc6420548a999d6) (w 0x1ba437384fd075e 0x17ba18cc7390e6e 0x2e8e69084fd8ab6 0x17ac26484c30231))) (q (q (w 0x25043408cca99d7 0x1594442869b0762 0x80429e85e917d2 0x22a449e8ba319d6) (w 0x251e4a382971272 0x33ae21184511a15 0x251e497894718c5 0x18ce31985611571)) (q (w 0x3496211843b1a15 0x18cc2f2885d18ce 0x318c14b89391152 0x249214bc7e7128e) (w 0xa5a2f2c4210c76 0x293c68a4297950a 0x341c14b46339096 0x1ce41868b68852f)))) (q (q (q (w 0x20043df884b081e 0x32f425785dd1012 0x16f42dd842c8fcf 0x1e043c782b490bb) (w 0x251e0aa8d189153 0x17723f3c6390fcd 0x16bc1f78805900a 0x1894012828496d3)) (q (w 0xd9c1aa4cbd8c4e 0xa0c683c3950726 0x159c29c4d1582a6 0x33d42694d278876) (w 0x33d635c86b7053e 0x4b626f812d0a4d 0x10b226fc6430859 0x175a694c5670aba))) (q (q (w 0x114c64d45d78c7e 0x15c42164d2b8c4a 0x145c5fb45718af2 0x34be31c8c9f1a5b) (w 0x28e628884931471 0x34c6211864317ed 0x1032699c6810d6d 0x19de1f487370cee)) (q (w 0x103a69ac3e90819 0xed438a4d3787d2 0x11645fb4d398dee 0x52c1204d3b8846) (w 0xefc3418b429a7b 0x2fdc38c86f919ea 0x250c31c8c9f1a62 0x24f434f8695127e))))) (q (q (q (q (w 0x109c31c8bf69a7f 0x1a5469f893f1286 0xa5c69fc93d0d3e 0x16846608547110a) (w 0x24e44a28b611292 0x2acc63c86be9a83 0x1ccc5a18851053e 0x109c67a866f0d06)) (q (w 0x2fdc38c86db0df2 0x349431c8c9f18e2 0x34fc49f8943110a 0x24e449e869f0d2a) (w 0x16846a089351292 0x2d842c189391292 0xd2c1ca4583852e 0x25261da8716927f))) (q (q (w 0x160a5a1c3770dfd 0xee438c45838e3a 0x1c6263cc64118e3 0x19fc32286b9053e) (w 0x2fdc31c8c6699eb 0x24f46988119084e 0x4625fbc2970b06 0x318a08cc423084e)) (q (w 0x1a545904bf797ee 0x2a52590c2970d3e 0x2fdc5908c63180e 0x2c9449e85830232) (w 0x65c08081668b07 0x7fc49686e5022e 0x1d843958d0d005a 0xc46688230f96)))) (q (q (q (w 0x24404680950e9e 0x23bc498893b0112 0x24f469484790d2a 0x15ac44282251282) (w 0x168429e8cc1126a 0x160c14b894516c2 0x1143e140038312 0x12b405b8029088e)) (q (w 0x136c27080030172 0x24c449d8c590b1a 0x24f4694847911de 0x24d42b58885044a) (w 0x1d7414b89451982 0x2b043ec88090ed2 0x1764400884b0ffe 0x160c29e8b610b42))) (q (q (w 0x11626d8cd88007 0x24b402f819f1969 0x1cac29682db0586 0x62449e862514d2) (w 0x1b8c06f8c2c811b 0x2de02286c50d96 0x163c05b85f50119 0x2e4014802d008a)) (q (w 0x2b0442a80030952 0x20243ff82250eba 0x131c18685d910be 0x1a0435b86b9095e) (w 0x23bc49d869b1282 0x34a434a89430c72 0x15ac442855d127a 0x168429e8cc1126a)))))) (q (q (q (q (q (w 0x160c14b894516c2 0x2361f48ad48007 0x1afa001c0031a2d 0xc59240b7895e) (w 0x34ca001cc671272 0x4646318167980e 0xa5c001893d17e2 0xe5928b210b06)) (q (w 0x1f9a08cc6f31291 0x4840f2429787d2 0xe55280028587 0x176439984af178d) (w 0x160e2d087ff1092 0x1d4a2ebc5f90bad 0x1a0421646e587de 0x1f3c20e84388ea7))) (q (q (w 0x14406c874f18be 0x14842c6858f002e 0x1dfc3ca441d8a46 0x14342164761863a) (w 0x2be43ea846c8ed3 0x1f3e19486bc8f2b 0x10e2466c54719dd 0x10e62918521002e)) (q (w 0x160a20ec4dd0839 0x18cc4014583995a 0x23be2ed86339002 0x2ce22c1c8390b05) (w 0x1b742c18ae710aa 0x1aac208492d89ba 0xccc1c849398e1a 0x2a7439b493b8d8e)))) (q (q (q (w 0x41608280f8927b 0x1f324a0ca590bb5 0x4d40f447cd883e 0x25261ad87989287) (w 0x1baa52cc01d0509 0x14d2375c7c91066 0x1ada419c4f102a2 0x13c429a448f891e)) (q (w 0x292e525880894d3 0x2a7621084270af5 0x2a9639c866f0d75 0x34da2bdc45d0af5) (w 0x123c4924b21861a 0x2c962468bf4891f 0x1ffc5738ac10839 0x15142ef4b398bb6))) (q (q (w 0xfa419e8bbe96c3 0x2f1e28484f8977f 0x20ba5fbc2990c55 0xefc38c4c638fda) (w 0xa641424c678c82 0x336626e8522996b 0x1482677c1a503ed 0x1b7456c4d0d89ba)) (q (w 0x48c26e8a569a2f 0x34fe0a681f894af 0xf4218cc3e90631 0xc346764d41958a) (w 0x35161d88cca9a87 0x10b2001c0031265 0x15cc5674d478a2e 0x30d26a4c5f30be2))))) (q (q (q (q (w 0x126435b4d4b8242 0x18e43124d4d885a 0x354628986fe9a9f 0x16bc66d4d538e2a) (w 0x35560a181fc99b7 0x9426abc1970b1d 0x2afa078c02101e2 0x1a544a84abf8dba)) (q (w 0x1a544b04d5992c2 0x257c34d89509ab7 0x357e35189509abb 0x16840464aad955a) (w 0x292e52585de811b 0x14e26b0c1a511e9 0x1a8c4954d638aca 0x23c26b3c9511acb))) (q (q (w 0x16bc56a48f18b5e 0xec44b24d6987ea 0x35b603182529ad7 0x35be2d08ab71a6d) (w 0xc1a6b8c3ef0e71 0x35d61e88d73855a 0x25446bbc69f12b9 0x174655985d09af3)) (q (w 0x34da6b0c1a71ac1 0x88c4a64d7b98ea 0x22ac10e894c9afb 0x3606348895e9aff) (w 0x33fe2ab83b119fd 0x1d3a6c1c69d12bd 0x10326c2c1990336 0x1cda6c3c3ab07e2)))) (q (q (q (w 0xd861f8840d06c2 0x36261f48b9f1a6d 0x362e2e285c10859 0xea42064d8d8bd6) (w 0x3447a4d8f87c6 0x1f326c8c95b001e 0x107421c85a70b4a 0x107626e8ac115ce)) (q (w 0x1b1221cc6630d6d 0x10e431247cd8dba 0x258434f895d08a6 0x115c34d895f0d2a) (w 0x1ca44aa443988ba 0x7417f8cb49b27 0x10e621c8950996b 0x23be36e85a111dd))) (q (q (w 0x36426cac5a31585 0x18e44ae4d918012 0x2fc44a881670d3e 0x34cc6944d978ada) (w 0x33044ae89530c72 0x254429e895b0d3e 0x2542699c9570b42 0x10726ccc5a11982)) (q (w 0x160c2d0892d1982 0x89c4a6441d8dba 0x254c52a88870b07 0x293c383844b083a) (w 0x18cc39985d9109e 0x253c4ad85a111de 0x1b7429e895911e6 0x16342538950883b))))))))) (q (q (q (q (q (q (q (q (w 0x21245738ac11a1a 0x2542319c4dd0e66 0x233c52b88ef812a 0x22ac11e823110c2) (w 0x254c10086330b52 0x30fc5f485f1110e 0x144436e841d12ae 0x1a0433f842d12ce)) (q (w 0x10e429e895b0cde 0x10764b18d5d0c9e 0x80444389151299 0x16844ab85f10aca) (w 0xfa44a646338b36 0x1efc42586330e6e 0xc3438388431076 0x1b7435b86bd0c5e))) (q (q (w 0x259c4b1853d083a 0x3574395894b0e3a 0x25942b18d328c67 0x1c744b389630c66) (w 0x36644b346339aba 0x365c4ab49158e3a 0x357429e895b122a 0x2456319895312c6)) (q (w 0x68c4a884a70b25 0x9c406d88110e9a 0x148c36286c9002e 0x2b9c56088551a1a) (w 0x18bc30887071072 0x107436e86b717ce 0x254c26e891512ca 0x1cac4b3894b0c66)))) (q (q (q (w 0x23cc4a7895b0e3a 0x357432784390a7a 0x1c8c6ae8d9312c6 0x168459c40179aba) (w 0x5e00b8d58883b 0x2532319c0a50611 0x22ac1168581052e 0x1cac4b1894b0dca)) (q (w 0x10e40fc87230402 0x163c0c4869512c2 0x254c295869f12ba 0x255c2d084d7193a) (w 0x67c41249158a7a 0x23d41608068925b 0x5540a78d61155a 0x1b944a988ab0a76))) (q (q (w 0x2b0442589151982 0x20243ff88010eae 0x125c25785a10bb2 0x24b4467872312c6) (w 0x252c213872912aa 0x130c4ab848b0e56 0x1a544b084c710c2 0x1a8c495853d002e)) (q (w 0x2ab638e8966922b 0xfa43d84915922a 0x189433186b89673 0x33062d08cc0993b) (w 0x30fc52a895712a6 0x19e2699c53d12b6 0x259436e894d1876 0x221c34a89610a7a))))) (q (q (q (q (w 0x30ee19384d28cf3 0x19e431c856d193a 0x252c4b189551a66 0x1cac391872912ce) (w 0x1a7c4ae80170e3a 0x1a8c495869512c2 0x256c21c8915085a 0x245636e8cac802f)) (q (w 0x254264ec327060d 0x30745244017802e 0xc841834c1d89ba 0x5e00b8d5c995b) (w 0x364e5e082890615 0x17d43304d978582 0x16846538d0c8cc3 0x17662d085d8994f))) (q (q (w 0x25944438cbb1299 0x15b42b782011977 0x103a6ccc5110be2 0x1cd25c7c739171e) (w 0x14445ed4d9b8caa 0x24f636e893c97b7 0x36762b6816717e1 0x20243df8d371559)) (q (w 0x25344a582290bbe 0x131c186872b10c2 0x1a0465986b9095e 0x18e46ce89570a7a) (w 0x1a544b0869f12ba 0x256c4a8869b12be 0x368619383089b3f 0x19941854da389a6)))) (q (q (q (w 0x7c0128da31966 0x367c69484411936 0x10e44ad86391b3a 0x257434d895f002e) (w 0x24ac34a89610d3e 0x252a6cfc9510d46 0x1efc69b8da38e56 0x12ec11485df1012)) (q (w 0xc34193894d10c2 0x2a544b386bf1b4b 0x258434d895f0a7a 0x2544351892b0d2a) (w 0x369e13c8626952b 0x258c4aa8d330cf1 0x1cac39187291296 0x257c38e89671b3e))) (q (q (w 0x2a5654a89510d36 0x2954391867912c5 0x29415f8c171296 0x24ac00b83090606) (w 0x1c744b38d9f0d46 0x254434d895f12b6 0x259c6d285d509a6 0x1a8c49584390e3a)) (q (w 0x188429e869b12be 0x1a7c4ae8a95002e 0x305e4a8869512c2 0x345a699c6670d79) (w 0x34cc1814da987d2 0x2a546d28621182e 0x5c29e871d12ce 0x1a7c4ae869b12be)))))) (q (q (q (q (q (w 0x1a8c495869512c2 0x1a0435e4a9592a2 0x1a6c4af869512c2 0x34ce6d28aac982f) (w 0x2584351892b182e 0x369634d895f0d2a 0x258c2ec86dd1951 0x255438e872312ce)) (q (w 0x259435c87290c5e 0x1a046d28d33095e 0x1a8c4958d9f152a 0x1a6c4af869512c2) (w 0x345a2ecc53d12a2 0xfa44438bed0446 0x253443085650a5a 0x59c19389530c42))) (q (q (w 0x109c2618c1718f6 0x14f44ac894f12b6 0x1a7c4ae80170872 0x367c4b286a31256) (w 0x1a544b085d912ae 0x1cac4a5871d12ce 0x1ca44aa872312c6 0x25664a8869b12be)) (q (w 0x1fbc3df86791b31 0x2fa461f89531a1a 0x258c4aa8959085a 0x1c8c39489671296) (w 0x14f44ad871d0e56 0x257c00b842f0872 0x17644ab8d9f0d36 0x8c40fd401792a2)))) (q (q (q (w 0x13d22ecc1a90873 0x256c6c844f58a12 0x77407381e08cf3 0x2a5614e828892b3) (w 0x2fb60fe801f0a71 0x1af260bc2790605 0xba40414c7b85c6 0x79a654c1d903b6)) (q (w 0x2ea45ea4d33831a 0x1c4a5b3c3ef16ce 0xdb41a94d2d9a5a 0x14c407885389b23) (w 0x18bc1398b989b33 0x2d5a6cfc6250c5a 0x134a6d2c2650642 0x2e7c2074dab8916))) (q (q (w 0x2b7e56f84109b5b 0x9526d7cbc70a71 0x18c5cd4db181de 0x36d60a78b109b67) (w 0xe4a6dbc4ef17b1 0x9441854db984fe 0x5f41234dbb84a6 0x2b7e1d08ade9b7b)) (q (w 0x36fe0aa814f1215 0x37061f3821d081d 0xf3a5cbc1bb172d 0x53c0fc4bb7976e) (w 0x22440a788829b87 0x371e21d842c9b8b 0x99c14d83550721 0x14ea143cd07050e))))) (q (q (q (q (w 0xcf43644daf9b5e 0x372e19e83809b93 0x373622e84550a71 0x373e3da879f0701) (w 0x3746143801d1a0d 0x374e00e801f0c59 0x375627585110a69 0x375e0a9814d154d)) (q (w 0x3766002800b02bd 0x36c2531c54b14c5 0x376e1c9838f02a6 0x18b25bfcb7f0e69) (w 0x18e43134ddd8bee 0x37861d0898a9bbf 0x323a9cb5d0ea5 0x3f40e54de385da))) (q (q (w 0x1a544b640fd8322 0x25c04e885a8323 0x235c04988689bcb 0x4d429140939bca) (w 0x234c10988649bcb 0x62c4594de7931a 0x26e26f4c96d11ae 0x176a6f5c9f90d2a)) (q (w 0x1d343c84ded8b5e 0x3400487fc9bdf 0x2447c4df1941a 0x7f26f9c977001a) (w 0x37de0a08df58156 0x2412982510605 0x1746784df9801a 0x2b0a678c3070606)))) (q (q (q (w 0x3c6f94dfb89ba 0xf7c39383529be7 0x37e60078df89bfb 0x165e2cb850b09f1) (w 0x2384004800d0fa1 0x2f526ffc8e1001e 0xfd410e85a90826 0x2dfe5bf87089c03)) (q (w 0x24006800f11f9 0xc846784e039322 0x381e05588fc9c0b 0x1ae435f849516f9) (w 0x4ec0da81fe9c13 0x2a405582629c17 0x381e0548e069c1b 0xc2415c80ab04a5))) (q (q (w 0x1772707c3210606 0x25043854e118976 0x6d40dc88fc9283 0x385668284409c27) (w 0xc0a70bc5f90c59 0x2dda70cc29f0536 0x36cc1854e1b8466 0xce01981809b67)) (q (w 0x2e6a70ec0f30729 0x369270fc30b0576 0x12fc4e14e218d0e 0x168c4634e238976) (w 0x6d44874e258b42 0x300a713c9730372 0x155c43f4c0388d2 0x155c4494e29918a))))))) (q (q (q (q (q (q (w 0x301c35f4e2b93da 0x104e20987b09c5b 0x370a717c67f0d71 0x6d46e14e31834a) (w 0x29c05480109b87 0x2ac0ff4e338156 0x250271bc1551c6b 0x55c5834e398dba)) (q (w 0x38f613e83949c77 0x2c1a71fc5a11585 0x39060ab809f0146 0x27ba721c0af03fd) (w 0x389671288b70b5e 0x2712722c4bb10f5 0x1b744f54bc99792 0x36be3938dae9c8f))) (q (q (w 0x39262f78c0d0ba5 0x392e1ef80ef1bf9 0xc2a3f5c7eb19b1 0x182c64d4e4d87ba) (w 0x108c2e94e4f884a 0x38945b24e518842 0x394e7288c1096cb 0x395629a8c8302b5)) (q (w 0x395e6e982810611 0x396605280a10fa1 0x1cac39385f70c4d 0x1314265842c9cb7) (w 0x6c01083089cbb 0x37fa730cdb11cbf 0x17f2731c3250642 0x134a732c66d0e46)))) (q (q (q (w 0xbf41c74e67884e 0x39ae25c85dc9cd3 0x39b6184805f0591 0xa7c14d82651c32) (w 0x39c601b81809cdf 0x17962118c070bc9 0x17aa739c6390d71 0xdbc38a4e75980e)) (q (w 0x164273bc6f70e86 0x13342164e7988d2 0x17bc28b8e489cf7 0x342c00384429cfb) (w 0x11743264e7f89f2 0x3a0e38882a71d03 0x189a742c5a111b5 0x152c48e4e878c82))) (q (q (w 0x10041358402923b 0x338c1fe87428803 0x25942a588868807 0x3a2e0128d989d13) (w 0x3a362a2854b1129 0x3a34450854713f9 0x27342ab88909d1f 0x3a4e2ab88809d23)) (q (w 0x38760a68e1d1a7d 0x30342f784591a8d 0x3dc1aa4d478be6 0x1352368c36d0da2) (w 0x94274ac423084e 0x276a74bc1b70376 0x26d2747ce8f1d22 0xe3a74cc88f0a8e))))) (q (q (q (q (w 0x11bc2cc4e9b86da 0x115463e4e9d8b6a 0x151c4fd4e9f8a62 0x17c1814ea1913e) (w 0xe3c07783549d47 0x2a41284ea58726 0x3a8e75183089d4f 0x3aa62108c3f1571)) (q (w 0x1d4a755c72311d1 0x1c6470487150a26 0x336463186ca8ea7 0xa741844c6389ba) (w 0x53c6dd429d8546 0x3abe3228e089d5b 0x1c62161c2030585 0x2d3222ac53108aa))) (q (q (w 0x9e46fc4b4d8152 0x1f5a758c6090bf6 0x8a446e47d78f26 0x17ca53eca7d10b6) (w 0x1b6c1bd4eb397d2 0xf3c39b80fb0666 0x1dac3d5884b0396 0x8845654eb587de)) (q (w 0x15845ed4acb87ce 0x4ec0a088f497b7 0x13d629584f49d6f 0x1a32295c0f50b2d) (w 0x55c6eb45978c1a 0x29f653e8de68d1b 0x3ada6ebce8d1d21 0x3c4264de78286)))) (q (q (q (w 0x386e0a08e1a909b 0x38f2710c26d1c41 0x115c6754e3d82b2 0x34c62128d3099d7) (w 0x345222ac56708a9 0x181c3754d15800e 0x1e5620b87948dd7 0x35a26a3c60b1a8d)) (q (w 0x9b42014d698442 0x3a361328eae8807 0x18c2626c26d1899 0x1cb46d746318c06) (w 0x36961368da49b5f 0x380267fc22719fd 0x25dc6f94e018636 0x3a4613e8d069be7))) (q (q (w 0x333a757c3f516e9 0x188454a4ccf800a 0x12ec43e4eb7804a 0xb841644eb99392) (w 0x2df275dc3031d46 0x5346134ebd8842 0x3afe2458472984f 0x3b06305860d0d71)) (q (w 0x3b0e36d84d70db1 0x2d5a762c4430a71 0x192a763c27f04ee 0x69469f4ebd9d7a) (w 0x5341a783949d93 0x3b3610d88ae9d97 0x17da767c06319e1 0x34143264ed18cd6)))))) (q (q (q (q (q (w 0x309c0074ed38c4e 0x53468f8d3e984f 0x3b560d381fa9a3f 0x7e276bcac90f61) (w 0x24405c4ed98286 0x376c13e82508123 0x5340a98dba9db7 0x3b7e1bb87149dbb)) (q (w 0x12f643784bd1371 0x78253fc0a714fd 0xdb41c84ee18212 0xfbc3d84ee38e2a) (w 0x3b9e0078dba9dcb 0x24006800f1019 0x38543164ee99422 0x276436e89dc9c2b))) (q (q (w 0x3bb628685349dd7 0xc24751801b0159 0x3bc615d83029ddf 0x2b2641f8ac90e6d) (w 0xe42779c4610079 0x17145f44ef58296 0x283436e8a149def 0x1b746f84ef99422)) (q (w 0x34007880d1252 0x95a77ccef90012 0x1824004800d001e 0x3bf613f8ed29df7) (w 0x94277fc3431099 0x143437f4f01801e 0x28b436e8a289e07 0x23142d489ec9e0b)))) (q (q (q (w 0x230c2d489ea9e0f 0x143c286837a9e13 0x3c3636e89649e17 0x732744ce8912a5) (w 0x234a036c05100da 0x58c1e44f0f87ea 0x3c4e02e87d09e23 0x14d429d845317c5)) (q (w 0x3c5e2a58cd89e2b 0xe4a5e6c42f1799 0x1c6278cc01d0036 0xc2a78dc45908ae) (w 0x6c7894f1d84fa 0x3c7e0a588809e27 0x3822790c2a31da5 0x5441c84ebd9d7a))) (q (q (w 0x3c9613f838e9e47 0x176a414c8290f61 0x139c73a493d927a 0x23a439188e49e4f) (w 0x3cae6a887189e53 0xe9c2a581291731 0x3cb60ab8db89733 0x3cbe68a827f1c29)) (q (w 0xcf41c14f318bee 0xed41dc8efa9e67 0x3cde1fa888a9e6b 0x371628e81551b89) (w 0x203a79cc695111d 0x2814007800d0012 0x3c00482529e77 0x3400489029e7b))))) (q (q (q (q (w 0xe3a79fc9bd001e 0x1a7450b4f41868a 0x62c45b4f438d42 0x3d1e0f38a7b1e8b) (w 0x1dd27a4c6391979 0x3d127a5c6c7078e 0x11a46144f45833e 0x9cc15683029e9b)) (q (w 0x2fd65fa8c829e9f 0x320e09a81211121 0x7840ed80570105 0x3a2e0028e8a9ea3) (w 0x3d4e0cb819f1149 0x25ba7aac18d1159 0x3d5e44488d10246 0x320c443812312a5))) (q (q (w 0x3d6e00680109eb3 0x3400780090fa5 0x3c6f84f5d9402 0x114422b8ad29be3) (w 0x3d8609a83849ebf 0x103a7b1c18b0585 0x8342064f658622 0x13c15a4f678742)) (q (w 0x26e27b4c3cd079e 0x1fcc41f4f6b8d46 0x75c03f85cc9edb 0x113431b4f6f83b6) (w 0x372626e8dc89ee3 0xf3c36485870e6d 0x161e3d5882b1096 0x15dc38b8d470e31)))) (q (q (q (w 0xea7b9c2351a8f 0x1c4a7bac45b017e 0x378a7bbc60f0c16 0x265a6f1c05f00aa) (w 0x2652189cbd10626 0x39f27bcca27150e 0x2a1a39ec5ef0e7a 0x1a744e04c7598ea)) (q (w 0xa7c1974e7d8d46 0xfd42d48ac8865f 0xef41df8f3e9593 0x3df67518dda9ef7) (w 0x2a6a7bfc0a71939 0x9ac5f94a9b846a 0x35066a0859097e7 0x3e064ea869b1369))) (q (q (w 0x2d22410c8210cf9 0x16ac3e44f838c22 0x3e1e1d88cf69f0b 0x37dc7c4c1a7154d) (w 0x3e267c481fa9f17 0x3e362d685ab0f95 0x3e3e4eb86951369 0x3e12637c55318dd)) (q (w 0x1a8c4da4f858b5a 0x3e4e34b89d69f23 0x3a927cacf911269 0x9fc7904f978d82) (w 0x29c2ec4f218ff6 0x3da412c82749f33 0x3ccc19e8dcb002a 0x9d27cdc7a90f3e)))))))) (q (q (q (q (q (q (q (w 0x69457f4275802a 0x3e7e08b81e49f3b 0xc1a7d0c0a703f5 0x374c70a4fa38582) (w 0x3e962d788b49ba7 0x3e9e49a86a113a5 0x274a7d4c2991979 0x3eb64ea8fab8d32)) (q (w 0x13027d7c1a71815 0x1f043a887df062e 0xb5433985530f96 0x17742ed86e90dce) (w 0x1edc4258b750e72 0x130620687bd1566 0x16842d688550fc1 0x2dd43da854d0aa6))) (q (q (w 0x1c52339c40d1a2e 0x15dc38b47518c72 0x1f7e13c8e868f83 0x1e0468747e18bf2) (w 0x39cc1708e089a1f 0x3ec61868a869d0f 0x1afa7d9c69513ad 0x1e447cd4fb5899e)) (q (w 0x3e6e027874d0f1a 0x17cc2f785c11cb9 0x3ee66628c3f1f6f 0x138a7ddc86b116a) (w 0x1b1c36587e50dc6 0x4c432e819f1b0a 0x3ccc1e683cf0256 0x1ed43cf87a910aa)))) (q (q (q (w 0x138e19e83e9081a 0x8441038fbb1399 0x1b8e4e88201042a 0x3d623f2c7231f01) (w 0x1ed4799840d0dc6 0x254c3d687a90f46 0x83437188909f77 0x67c39489ca8dc7)) (q (w 0x3eec27183cf13aa 0xcf41f489051342 0x2364371895313b2 0x39cc7c744e39312) (w 0xc3418386671692 0x1ed453d840f0112 0xf3c3d787a90ef2 0xfa439489cb033e))) (q (q (w 0xcf446c8f810dc6 0x1f942718aef13b2 0x138e4a9898912de 0xf3406c80151f35) (w 0x1ea47998dcb079e 0xcf420687b50f3e 0x22447ce88b49f37 0x21ac5538223043a)) (q (w 0x80405380ab0152 0x3ef60318aa69f77 0x33ba7dfcdf71121 0x397c7de4cef8276) (w 0x16427dec0ed060e 0x22d232cc7390cb2 0x88c10e88911f16 0x8040fe81fb01da))))) (q (q (q (q (w 0x1a7c7cd4f8b9f76 0x24144d089b50d36 0x3e6e4ec83e905de 0x16845a487e71f1d) (w 0x3e027e0c3e91396 0x3dcc4e68fc10e52 0xe5c57783a11122 0x2bbe4a989891f36)) (q (w 0x18c1d08fbf154d 0x9cc3d1830b1e66 0x3b41e78b0f0f5a 0x7f40fd81170312) (w 0xcf457782011f76 0xfa427187e513b2 0x138e4b789531312 0x35ca3f2ccd7180d))) (q (q (w 0x254e0f383d10112 0x254a577c0890611 0x7aa4a9c77b0eae 0x39742f94d73958e) (w 0x3efe09887449f37 0x7f443583271f79 0x8047dd8f8b03f6 0x4c22487c29f17)) (q (w 0x1214021850701ae 0x7942ed85dd0e6e 0x21240e681cb03ce 0x1ea43b687791566) (w 0x62c2d783cf0f5e 0x168468d404387de 0xd9c48340d7833e 0x12fc55b8410890b)))) (q (q (q (w 0x141e36d8b88897f 0x1186230845b0d7d 0x2a520b0c10302c1 0x168c6ab4a95803a) (w 0x1bb628086ec9a37 0x27527dec78b0e95 0x3f064da869b0e3a 0x167c2ee4fc393ba)) (q (w 0x138e2718fc29f8b 0x2aa27e1cf4f0799 0x2aa60fc81fb0276 0x15b6690856d0bdd) (w 0x3e266778df71f11 0x2aa405481a5154d 0x2aa61168df71f12 0x31c7c4c51503c1))) (q (q (w 0x31e2f785f11cba 0x17bc2f8856f1cb9 0x3f0e7e18dca9f8f 0x19c5cd4fc9867a) (w 0x1ed43d48bc29f97 0x3f3e3d58bc29f9b 0x297433784af1965 0x1c6436d853d0e6a)) (q (w 0x274c4eb8b1d0ea2 0x1b6c29e8c9e9fa3 0x19bc257873514ba 0x275c58e8e730d7e) (w 0x144c6264fd393a6 0x39cc3a887530e32 0x274c4e889d7163a 0x138e2718f94989b)))))) (q (q (q (q (q (w 0x1af45ae84990859 0x3efe0958fbe9fab 0x2fc27ebcbf11571 0x3f662f885f30b8a) (w 0x1b2a7edca910815 0x20d413886c70dda 0x20d634e89d48ddb 0x1bb27eecc2f1789)) (q (w 0x19fc35e46ed9026 0x3f7e26785f09027 0x133c6614fe1846e 0x3f8e7ac88d89987) (w 0x17aa7eac5111fa9 0x2b3c2f74fe58a7a 0x130432c8d889fcf 0x1a6c34885a1033e))) (q (q (w 0x1c8c39289d51396 0x2b0448289cf1342 0x10343db884b0f6a 0x27344b783e9042a) (w 0x19544ea44c193b6 0x212c39183d10e72 0x30dc3da87b70f52 0x2aa445a8c130442)) (q (w 0x272c2d08cff1122 0x1c944b783e9139a 0x8047dd8d54920b 0x24144ed4c139122) (w 0x27747ca84c111b2 0x194430982708983 0x3e1439a87091022 0x1ee42a9884b149e)))) (q (q (q (w 0x2dd468b86730f6e 0x2dd2339c215081a 0xfa44e68cff1826 0x345a482c4e312de) (w 0x27344488e8f044e 0x2aa47d24c1393b6 0x19cc46c89cd120a 0x25bc4e683e913b2)) (q (w 0x304c7ca89a1139e 0xfa426089d91dd6 0x13064ed896f13ba 0x27540a385f91c29) (w 0x2d2434d827f1b72 0x22441cb84e3136a 0x13047ca89db0762 0x50c6dc8b488ce7))) (q (q (w 0x254a482cf9509c6 0x1ec455f8853061a 0x8541f485a1033e 0x1ca42fb8e1492a7) (w 0x2d2413f8db9028e 0x276c4b789531396 0x3e5427189cd13b2 0x254c48288d892a7)) (q (w 0xe5c1d888910ce6 0x13064ee89db0982 0x2c744ea85f90ff5 0x2d2434a869f0d36) (w 0x13047ca8673936a 0x19641e8490589c6 0x2aa62348ca492a7 0x2afe1da83b9120d))))) (q (q (q (q (w 0x1af435f868909bd 0x1a262638e7a89bf 0xac41e64c1389be 0x1bac12d835d19f2) (w 0x1ce439b84830a0a 0x1edc22487a91096 0x103c6b7808d0f6a 0x241a1aec5a107d2)) (q (w 0x252273dc32b0652 0x25261e883cd01be 0x3f427c2c1a71db5 0x1ef44258ab31f06) (w 0xc842078abf0f6e 0x27741f489cd061a 0x1a9427184c112de 0x2acc7c18fd29f4b))) (q (q (w 0x27343db87bd1096 0x31327ddc6a507d2 0x3eec20683971f06 0x25bc4ee83e91f4a) (w 0x313635289350982 0x3b6c600827f1691 0xc841928abf184e 0x3e0e27184c113a2)) (q (w 0x1af441e8dab1cc9 0xaec3418f7f1ce6 0x38347d18eda9f4b 0x3df413b8907184e) (w 0x27447c18fa5157e 0x3eaa483c4e30982 0x275448284e31e62 0x24d462688d9120e)))) (q (q (q (w 0xab459649059f1e 0x1f406749078112 0xe3c7518e60984f 0x2412626c27f1b72) (w 0x7d2482c9891f22 0x50c0538cef1f0a 0x224443583bb1f2a 0x89c11488d9116a)) (q (w 0x241410082150442 0x27344c484e30982 0x29ec48383d08983 0x29d41e74905833e) (w 0x1ed451d87a91492 0x1302483c19f081e 0x4f455344c19f82 0x325e1538c9694eb))) (q (q (w 0x33be31d84cd0d7d 0xeec31f85790e31 0x398635189348af3 0x3df61b4836f071d) (w 0x23641ca8c010d19 0x25bc2c389050666 0x28ec3db84e304fe 0x31322c3c7b50f52)) (q (w 0x10347c1c30d072e 0x272a7c2c3e91a6e 0x1ca44ec8eeb0b0e 0x3e044ed89dd0e46) (w 0x27741f48b491f0a 0x24d4271898912de 0x138c33985879f22 0x23640038e0e8ce7))))))) (q (q (q (q (q (q (w 0x1c644828abf0882 0x2cac51d87a91a62 0x18e43da89cb1b3a 0x2d2413f8f850e52) (w 0x27741f484c113a2 0x138c2c3898912de 0x300455349db8ce6 0x23641188ec91a2a)) (q (w 0x272c3728905116a 0x1ea4560884b0e52 0x3e143da87b71476 0x275c34989d304fe) (w 0x130433989d913b6 0x26244b789dd07d2 0x27453d467389c6 0x24163398fa68d27))) (q (q (w 0x33e404b802d0171 0xc344da873510d6 0x212c3ad84af099e 0x1edc3dd8cb30d72) (w 0xb2c34185a50b4e 0x2afc5ba840d1122 0x1c6436d83970776 0x18e44e58d9d0e26)) (q (w 0x268435289050e52 0xfa426089d1139e 0x161c4c4896f13ba 0x19cc49a864f09c6) (w 0x3e0433989351f26 0x12122c3c71d012f 0xc241ca8e6f05b6 0x3eac13f8db9165a)))) (q (q (q (w 0x29ec5248089022e 0x2754271896f1476 0x1acc1b68742890b 0x31341c78ea51e42) (w 0x103c20883e1072e 0xc22339c7fb04fe 0x2b3c339830d1ba6 0x3eac2fb827f1a0a)) (q (w 0x275424287b50e36 0x130427189d10b0e 0x12164c489cb012e 0x236434c8f2f13a5) (w 0x161c2fb89d5090a 0x1c7c27180970e36 0x161c41a4485812e 0x1fea242c485126a))) (q (q (w 0x1a4434c89d3163a 0x275404b871b0bee 0x3e5427184850b0e 0x11ce0308472812f) (w 0x17ba242c2771d49 0x8fc7e344c197e2 0x1b8c7c588d88b0f 0x26d44c480971cc2)) (q (w 0x1d4c35c40979f1e 0x230c36e88c68ce7 0x289434d89c68ea7 0x24161d1840c906b) (w 0x24d6511869b1389 0x26524e7c695132d 0x2afe4c389db8d36 0x272258ec4dd0e8d))))) (q (q (q (q (w 0x16844f64b498d46 0xfe433c4e619466 0x12ec4e34eeb87ee 0x3cbe26e86c89e43) (w 0x203a7c2c095138d 0xa7c5c7d30d32 0x22454c4f918d46 0x3e5635188689f27)) (q (w 0x17443de485f90be 0x22fc34888c08ba3 0x3e9e35188b29f4b 0x10642934fab8006) (w 0xc240014fbb882a 0x3f1e34889e89f83 0xa6c1cd830005 0xc0c0014fd199e2))) (q (q (w 0x3fa618b84109fa7 0x1a840014feb873e 0x3fbe3918b289fdb 0x32327f8c69d0005) (w 0x77a575c13515d6 0x168439b4ff380b2 0x3fde1fa88b29feb 0x177a7fcc7231661)) (q (w 0xb8c7394ffb894a 0x1a444cb4ffd85d6 0x1a6c34889c29fff 0x257431c8960a003) (w 0x21a425c8876a007 0x137441f4e239c46 0x1a8c35089bea00b 0x326c34f8a00a00f)))) (q (q (q (w 0x1824212860b137a 0x1906320862aa013 0xa805c69d1329 0x12ec4db500da00e) (w 0x403e2ed85df0b42 0x1faa808ce7d0005 0xc7c18350138b42 0x1a5c4e15015856e)) (q (w 0x406600190178d46 0x35ae5ce8d6b110d 0x2f5e5ce8bd71115 0x223c80dc69b1135) (w 0x3d640948880a03b 0x1a8c447501f8a3a 0x408e5968002a043 0x3cf2812c69b101d))) (q (q (w 0x1a1c35e4f3d801a 0x21dc33f8874a04f 0x37c65068df08cff 0x40a643d83a310c1) (w 0x11d205bc62f016d 0xe3a033c0670cd2 0x1a8c481447584a2 0x21f42d0886c8cd3)) (q (w 0x40b624984d2a057 0x28b2742ce8511d9 0x27a2817c8c107ea 0x103a818c8c1031a) (w 0x1eac3da83d105e6 0x25b2819c7731476 0x20b46e450358d46 0x12bc665482d9786)))))) (q (q (q (q (q (w 0x26dc0cb88b2a06f 0x40ee13d8ea4a073 0x29ec17b82fb1b11 0xbee1f4819f2066) (w 0x40ce30386030e0d 0x1c62644c5a11911 0x4d44aa503d8c72 0x120c67d503f9396)) (q (w 0x3d8267dc7330e6e 0x321c3f74f6195ba 0x309e1948c26990f 0x3d6e004800f1eb5) (w 0x41060028007038d 0x762821c07f03b1 0x11d2822c5bb0216 0x18f435f447584aa))) (q (q (w 0x34263178d08a08f 0x2c9a09cc7630271 0x11a445f47638f6a 0x8841148858964f) (w 0x412e09e87d0a093 0x41361d185450e19 0x413e28885190301 0x7d60a080a303e9)) (q (w 0x41461fc83f71bfd 0x414e4e086711385 0x271a82aca3903b1 0x3ba282bc9510746) (w 0x202a82cc6790746 0x416e0068009001e 0x201a632c1a718c9 0x41760068009001e)))) (q (q (q (w 0x1b2a82fc2211165 0x3822830c33d09ba 0x279a831c6b905d6 0x762832ca270b42) (w 0x1cda174c3ff05d2 0x68c3a6506790a6 0x1a844c941a18342 0x41ae1998bb6a0d3)) (q (w 0x1e5462f84330259 0x163c2c9859d0b3e 0x824457412d89ba 0x41b62d188ae8867) (w 0x23f2837c6851965 0xb6c79e50718362 0x25f41588a20a0e7 0x260c53d88eca0eb))) (q (q (w 0x41e64248bd4a0ef 0x41ee44e8227132d 0x41f610a820f1115 0x41fe10a82271101) (w 0x3c00680091215 0x4176504905ca103 0x420e4478557138d 0x2602840c9e32101)) (q (w 0x155c42b50858aae 0x177484184bb10f6 0x21c47ad50878bb6 0x228c2ab8a329eb7) (w 0x42168428888a113 0x3ae2845c5af1189 0x42362ef85db0b42 0x423e84385a12111))))) (q (q (q (q (w 0x4246451854713b9 0x4232845d08b1465 0x274699508fa11e 0x2262849c8c71392) (w 0x86c46050958a8e 0x3df47525097913a 0x27248298738a133 0x16846108a48a137)) (q (w 0x286a610c96d136e 0x287c48989a9083a 0x38ac807441d93ca 0x421c847902b13de) (w 0x40ae83b89eea01f 0x30864e490831841 0x41de4c1819f13dd 0x21e2847c4930b99))) (q (q (w 0x40ea84ec9c50976 0x24780503b84ce 0x114c2c04f01801a 0x1bf284fc5350a76) (w 0x3822776cbbd1dda 0x6344b850a18c7a 0x3bd436a8534a147 0x143c5a550a58296)) (q (w 0x52c77a85350306 0x315452488b69697 0x42a61518626a14f 0x22ec82d50ab84f6) (w 0x1a84351841ca0b7 0x22742a389d6a15b 0x42c65ea89e8a15f 0x42ce444854712dd)))) (q (q (q (w 0x7f40d38f1908e9 0x54c23a50b583f2 0x7ea668ccd1216a 0x376a85ac09f0376) (w 0x2dda85bc4750506 0x55c0fe50b982a6 0x6dc69f4e419c82 0x33c22d803ca177)) (q (w 0x1ffc80750bd8196 0xaa61548ef2a17f 0xc4a779c0191ee9 0x7cc789431385de) (w 0x37160a28dc483e7 0x1792789c37d203d 0x8bc7d745e5884a 0x59e21481669eeb))) (q (q (w 0x2d5a771c3b51dc5 0x109469d4b579d82 0x33e63028cf89a77 0x3ee2687c6051a1d) (w 0x8240214faf8472 0x137e13684de8087 0x19ca609c26d1825 0x3b40f946739d82)) (q (w 0x3aa62128ea883e7 0x31d269dc4571a75 0x3b047ea4c7587d2 0x304e1948c129f73) (w 0x399a478c22111e1 0x5341294e678846 0x34344d04fd582a6 0x3cf280fc415135e)))))))))) (q (q (q (q (q (q (w 0x65c6ca50c185c2 0x430e3ab83ce9b2b 0x195a862c2d30799 0x42da32bcb151056) (w 0x62467250b79a3e 0x431e7ba890e99cb 0x15fe2f98c7f0afd 0x231a864cc0f09aa)) (q (w 0x16a445650cb832e 0x3e242f750cd92e2 0x82c42c50cf8b82 0x315e62b8880a1a3) (w 0x434e4768203118d 0x435647382031181 0x434662b820321a1 0x17bc86bc56f1a41))) (q (q (w 0x336421a89e4a1b3 0x3eec4d050db8a4a 0x43760cb8b669f77 0x3400782511c29) (w 0x152c44d50df8012 0x65c4f249d593aa 0xd2c12a50e1917a 0x25bc2a28972a1c7)) (q (w 0x286434f89c292df 0x152c44c4a19946e 0x1a6450f4a3793a6 0x1a6450d50e5944e) (w 0x3af45ab50e79446 0x27d434f89b89d7b 0x43ae34f89c8a1d3 0x1d4a230c4610075)))) (q (q (q (w 0x391c39c87350b52 0x1a7c43947538e6a 0x15144ee4e47812a 0x1a644bc49dd93fe) (w 0x1a6445f50ed92f6 0x1a644f350ef917a 0x435444e50f193ca 0x434e86988a2a1ab)) (q (w 0x22e2879c5a113c9 0x99c2424e299c52 0xfbc0c583ce890b 0x236c2d490dca1eb) (w 0x437646888e5114a 0x131472e8be91709 0x437686e88e6970b 0x371e29c8c0d1b8d))) (q (q (w 0x10b2772c5a91dc9 0x1ca42d985b50bca 0x19f43e3879aa1ef 0xabc24483630682) (w 0x72c07e87390e6e 0x43d42d483d1039a 0x289c45f889b07de 0x72e34d89be81fb)) (q (w 0x216a157d0eb143d 0x434462b88a5042e 0xd8e15683cc8683 0x26023e3ce6d0605) (w 0xd2c791496f92de 0x39b67068ed498af 0x3c8a868c2771d45 0x2847d150eb869e))))) (q (q (q (q (w 0x2c160a88b049f47 0x234a16fc2df2179 0x219287cd07d20fe 0x8a47194225844a) (w 0x89c44150fb9c0e 0x25a41138888a1fb 0x44061178d3ea1ff 0x8040a190fb03f9)) (q (w 0x44161198b00a207 0x3182883c14b160d 0x33547fa4c61814e 0x3dc6834cd58b42) (w 0x29c1235109872a 0x22bc0d69070a217 0x82670988d30412 0x412a53ac14b14e9))) (q (q (w 0x6a44054e138286 0x894445504b836a 0x80476c8c0b20e3 0x40c11c817ea21b) (w 0x1f4470981f8a21f 0x86c4454e139106 0x69c0fe88af0286 0x234a888c05d0402)) (q (w 0x14d404b44338866 0x2c1a889c53d0a8a 0x220a346c1b70d1a 0x21fa53ac0ed14ea) (w 0x1e5288ac1a70286 0x1e562c8858f0a02 0x22048428a491c55 0x220a88bc1170296)))) (q (q (q (w 0x8e40eb5107a20e 0x1efc5278938a233 0x332249cc8091006 0x24e42ef86ad0d52) (w 0x97c1318f108d53 0x262a49cd10708ea 0x8544524cc9a0da 0x235a219c4330442)) (q (w 0x238a788c987042a 0x384a836c993042a 0x8543e84e13844e 0x10cc10481ad2237) (w 0x446e88d88fca23b 0x43f647e910321f9 0x2a026bac7571ae9 0x5e41e451038152))) (q (q (w 0xe5407c827706e2 0xd3c27890eb1066 0x1a644ca50eb82a2 0x44861168ed8a23f) (w 0x2712891cf430005 0x1a8449b4435886a 0x108c2848ec4926f 0x447c4c94ec589f2)) (q (w 0x93412786caa23f 0x270434c89bea24b 0x2b04686858d094e 0x13742ed87ff15ce) (w 0x279434f89b6a24f 0x1a6434f89c0a253 0x72e0e58a16a257 0x28464e512da256)))))) (q (q (q (q (w 0x44c634c8f3aa25f 0x285a899c72b2259 0x195c68686c50c36 0x1ffc4008ae710aa) (w 0x168436e84dd0bb6 0x186e7d690e521ce 0x186c32bc5451f59 0x439c2d08e388c37)) (q (w 0x24dc4f24e39a1ca 0x149421a8a1a926f 0x55c88b443599b2 0x3b167628bd89f5b) (w 0x287c0ab82fb11c5 0x25e4001871d050e 0x3fa2471c6a11326 0x67c0964fe9875e))) (q (q (w 0x1a7c4b689c51202 0x10744968872825b 0x2cbc099812d12f2 0x40cc21a81171612) (w 0x200c5738ac1149e 0x25c2a2908d0ffe 0x7a2096c64f0082 0x2024610877b1c8e)) (q (w 0x420a099d08d165e 0x52c0998a410d3e 0x4b48818ec5022e 0x44b4160871d225e) (w 0x44cc50c85d5201a 0x1954454412d8016 0xebc16a89490496 0x103439c8d872066)))) (w 0x1efc3ab884b149e 0x2004401808d07d2 0x16842ed911f1012 0x10761be854521ca))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1425454),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(11,14564114486),(25,65289410570967669760229511),(28,954875282531164297),(33,2535548817783202240660741470543901),(34,2332724719933924086383570313297926),(51,15906463915),(54,703177750375228977241928114187),(70,309514329630174497402702397472),(72,673463562802440916150167601159),(73,86871082655759),(75,14362820694),(91,132502963167313),(99,564568668108900894724743995537),(107,309514329630138465305336471574),(120,116009685147786),(126,156338702766177389933906664359743356802802478619771968406117670938),(130,64383048328715367900954771),(140,1121529912375042229),(142,9187564043226314358984),(143,309520072027714081350872203293),(150,2765621836168703635225592173868009466802954272),(153,23021416393462341562045533164307657105418465050646),(156,118477903405421912725274630),(176,529893348768813499840763961478),(179,8892389116998885998797),(200,12483174458),(208,122407096840672632358789126),(224,981886983952629915),(225,125903880405126),(229,15705358438),(249,85222285762590),(250,5903674260600472608903),(260,6899780415183403876385),(274,648571676950536217),(296,91819019944070),(297,94018043199622),(298,98416089710726),(299,124804368777350),(302,14794739135668052885538),(303,92918531571846),(304,95117554827398),(305,99515601338502),(312,194620672491619),(314,10847144907794660253719),(322,819750800968704134),(323,599232499111764944048062873734),(324,1035927981128999046),(331,5050916748228279694518374927654944),(334,128104850071694),(340,128103306305670),(343,16913318012),(346,10994736874783114616842),(353,10551785325185745502233),(354,1053944579064430763),(355,1053937981860438154),(356,1053944578930204810),(367,3570132469184064351383507946291334),(372,5111711970866114490478215791067284),(381,37782289463144991374442527),(393,131951059410991),(396,4237577169922119083631047376055497164277112866),(407,1080965627274182828),(415,11289668611578937106450),(416,711654513233231905),(424,837771247731761298),(425,1089971177462849682),(426,1089973376486105234),(427,1089973376620322962),(430,11419319741546961422224856298497859665496098856992),(432,114859759342597481028821024),(433,1414224295265525810),(434,126034796609696959604080660),(482,136351858475160),(483,3449203),(512,138551150198940),(513,9335151509361906786461),(521,2535600816705977672617048215519264),(526,23021260288240135156736403821834683763681097154570),(527,14499591248083033849922),(537,86871888371745),(540,1013397337870123150),(551,127243279833567804797796360),(554,1121514518809747640),(560,8892123369431062618246),(566,12175328513094859710474),(569,119860459298959),(570,828762946549137542),(578,8929061902373466005673),(583,9298244509318241714379),(584,62871706699349633019265160),(606,1008885488952279121),(607,279803768724115271212572344337),(608,9187505493132220924064),(623,9187564032779745624237),(625,117660227911766),(626,12470512451469814947858),(634,119861331779735),(638,1013430876867567776),(643,1693488165703065656),(661,133055739748507),(694,9187564041576979857568),(696,1121521666105114777),(700,1121523314298642585),(701,9150634522432981614804),(703,74961702814824861019668632),(705,819708462119526425),(707,1026944424863801489),(715,1135037413930541228),(728,2028478672963555933725056765018140),(743,1135030266232520860),(744,11843318655411644792849),(747,9187573052624927908041),(748,1013412731167154318),(752,299616551934913576221182001177),(754,9298244509318174744777),(763,16242262243),(765,15705358563),(766,16242229475),(767,136355079839911),(781,5111766453829881984454318835327008),(792,2454431560583041301546289728946210),(793,792729752825897095),(795,13282160193960348811304),(800,1121523314097201318),(804,616567892894588977933727752392),(805,1117020816129196200),(806,1117024664621220008),(811,8634112172066230509657),(812,7708172341677700124820318760296474),(816,13356465085861937627178),(820,80273610948655),(825,76171514199765411257778348),(827,7708108006276379231926934898696224),(828,819754099772031030),(830,13429734148749316948012),(831,9335119933581074186256),(836,1085492868750647441),(837,1135039063399415980),(838,66195440848389487176237142),(839,1135039063399211180),(841,86441553765684210439553055),(852,36574175444400737622622240),(872,134704335896755),(879,13872496542212319518776),(881,963817603619627039),(882,940939013525403965817992208413),(885,297140974714950986839901093940),(886,8276139231400080858977336694308914),(887,1139547611231748312),(893,1135043461982863572),(894,1117027414004367540),(895,1135041812513849524),(896,1135043461982617780),(926,9039918025895102906524),(930,14351864145614343323654),(931,13651153631026661179442),(932,14499438098204019736582),(933,14315123789751604543522),(934,14942159955973048975366),(935,15089733908562725388294),(936,1121530463808970936),(937,7707939644315490162489976549113916),(938,1932097572630560800),(939,3547451),(940,37782916774058281973399612),(941,3481873),(942,3547409),(943,3219733),(944,2271877479334687806636249575604240),(945,1855580357618237472),(946,3449113),(947,3514649),(948,1103507267192979656),(949,3416349),(950,3514653),(951,3547421),(952,309517654212945806846964482062),(956,3514655),(957,3547423),(959,14499591230488700059682),(960,14647165183078376472610),(961,128452205653182433972502536),(962,3187043),(963,986407080080089238),(964,788217906391629963),(965,3186983),(969,3350827),(970,470970237928200221631537325737655631298570),(972,282280554095039643588122443794),(974,3252579),(975,3383607),(977,3449143),(979,3547447),(980,3383611),(981,3416379),(984,14020088512500852293692),(985,80273610948675),(991,3547457),(992,1121530462734844057),(993,2028448957264014187361744988487686),(994,3285347),(995,8633913992795529773222),(996,14942313105852063088706),(997,15052993570294320398402),(998,13651153631026661310546),(999,1085497266528428177),(1000,711649014735487006),(1001,1035908187906162790),(1002,3187019),(1003,2711851),(1004,3383631),(1005,3481935),(1007,1121523315976298665),(1008,9187573052624927580329),(1010,75264598474125008059506897),(1011,5050916748228279694518374927663136),(1013,284755528881373903497283764246),(1014,3514711),(1016,1121528813870252208),(1017,2842911),(1019,3514715),(1021,1044962122311065775),(1022,1089951383434608754),(1026,37782916796576829731733536),(1027,1080944184179867760),(1029,702641815480746012),(1030,1116972981198831736),(1031,1053922586415644778),(1033,1139543212648169648),(1036,132506990485703),(1037,3383659),(1039,557139818393957665187208216715),(1040,14905473674646081077292),(1042,3579064710499651502097),(1043,122408203798455938494070850),(1044,13688047119174080364604),(1045,3416435),(1046,287236849089221411937397956634),(1049,1094493471136735379),(1050,16644915320),(1051,11585118278274758623261),(1054,132506990485680),(1055,12765709898993713274909),(1058,837771247530205330),(1059,69521204589664901858058390),(1061,3416445),(1062,1026919683100868776),(1066,3383667),(1070,1026942225773822109),(1071,11678122000),(1089,684627416971264024),(1107,11806208973589243494429),(1108,2150183021712667094620374800023562),(1125,4612208486017445355549),(1126,12618009843415447429145),(1137,2698710072666777139731603328780407663552225312),(1143,819684821075894287),(1144,4612122915974116999197),(1146,819735405792378934),(1148,837749804301860922),(1150,80273610948672),(1151,1085489020191482032),(1153,80273610948686),(1154,11806461178467179749408),(1155,3732416480631746550397719739105311),(1157,981864992377716826),(1159,1008886590141939808),(1160,7822338331537795268742),(1162,13873000950870357991512),(1164,1035943925054292115),(1166,4464634531228745654297),(1168,1950089428668399638),(1170,9298244509318241714380),(1172,1134987379708313724),(1174,29319808829436374502596625),(1178,16242262130),(1179,126458468352090),(1180,9150553435094935224454),(1181,111832427540413526741770338),(1182,309521584070576447957808676896),(1183,842273746773524627),(1184,36574286124867380446691360),(1185,10551929453568162258958),(1187,1040450275608092807),(1188,52174511276858908223245567086349860904),(1193,63145348290970494991996903881989120026),(1196,8117414157133615882380),(1207,9150593984536695742522),(1255,16106774592),(1258,8634040080387332194393),(1261,15704121408),(1262,9298167937122211668057),(1292,1966310),(1306,16644964472),(1307,8486466127797655748697),(1308,125359158403281),(1309,3383583),(1310,2629919),(1311,1445673074652561430),(1312,9150621011629736509529),(1313,1117015865104793657),(1314,309512515282083769889188995094),(1315,9150666047626010296409),(1316,10551947470165694996502),(1317,29319698112935438443741216),(1318,1292568830941724704),(1319,3449209),(1320,3088705),(1321,36574286156377732283760672),(1322,1026940026482163865),(1323,284753715345052483775252078606),(1324,819750800968704143),(1325,36574286124865180886564896),(1326,12986944725439260139551),(1327,29319845686869884500393998),(1328,3088695),(1329,13872496542762008059929),(1330,2892091),(1331,100615380738099),(1332,1094493471136465043),(1333,1058448728514674830),(1334,11806425149669892284448),(1335,8855419025868775497821),(1336,86441553801713007995387935),(1337,8855139778499468304443),(1338,55314075418151553732362264),(1339,16108011584),(1340,8412683683694915035271),(1341,10551947470165694996494),(1342,123155906691105),(1343,1013406134097330321),(1344,968374535870169230),(1345,11437526296992653131814),(1346,16308879406),(1347,11806479192865622130736),(1348,132506722082992),(1349,118211527385238),(1350,126457864577158),(1351,2629947),(1352,1445688469694595114),(1353,309514328670813196232205615135),(1354,1049465169229701263),(1355,1121523864993988761),(1356,19647258394216945615552526),(1357,1013424278857834649),(1358,1117015867454570701),(1359,1715924790516776992),(1360,968361891486441614),(1361,968361891486449817),(1362,940907276197746886020248076348),(1363,963850593868234838),(1364,104576031414278396255363103),(1365,8302003194510626160776),(1366,129204831092790),(1367,720663362091008147),(1368,64987179116067311202762888),(1369,3514721),(1370,2892097),(1371,1445708812874547232),(1372,1085491219751575712),(1373,1292586425543950368),(1374,3121473),(1375,1916992),(1376,3383643),(1377,29319845736440270149648410),(1378,2842939),(1379,2580767),(1380,37783211917454912755327005),(1381,29319845686888028321480733),(1382,6862904954082770862138),(1383,1139536065151606984),(1384,1040432131049119914),(1385,1094495120471548102),(1386,29319845722916825407553568),(1387,36574286156372784414244886),(1388,36574286084320138514333728),(1389,1950155949793050656),(1390,2629943),(1391,19647073926779507122053142),(1392,2810167),(1393,3449175),(1394,2810143),(1395,3383639),(1396,3088727),(1397,26296202859679909463449626),(1398,792729753295634571),(1399,96768768655375),(1400,1040432131183337622),(1401,2892119),(1402,1121530462063755417),(1403,9187573042176412975271),(1404,14315123807345938333762),(1405,16107421726),(1406,1966144),(1407,720663361889706131),(1408,842261101920067731),(1409,48362899538327224908775482),(1410,986407080079843475),(1411,824241204979908742),(1412,788217356300238987),(1413,842269348257251467),(1414,2580791),(1415,18136064257745605194104854),(1416,986376289995899027),(1417,9335137994166656278737),(1418,3416411),(1419,2842967),(1420,12765664863547799822362),(1421,68010231755555856700014646),(1422,111830250545370408986271794),(1423,1085494517078286505),(1424,11806713413031996907552),(1425,1292583126337929242),(1426,1026942225236975816),(1427,8633778838071021232156),(1428,131957100101662),(1429,1044962120432017583),(1430,1040432130981970062),(1431,15436333086),(1432,15704768542),(1433,1134992872366907451),(1434,8929061886975671803965),(1435,102810176348224),(1436,114852565094406981989965883),(1437,9298212941231439749181),(1438,524335),(1439,1425472),(1440,19647110820264355939139598),(1441,1135041812513849533),(1442,121508115734677),(1443,1884224),(1444,16912449583),(1445,65289927187904618030137497),(1446,842269899086880907),(1447,1085495067303862445),(1448,9334975834338937225364),(1449,972895731307430035),(1450,118211795427475),(1451,9150670557827942449320),(1452,8486340030308973068315),(1453,16711983288),(1454,132505715417264),(1455,16108044462),(1456,12987052816778589241376),(1457,128657894260832),(1458,1135030266030686301),(1459,309519165923766777377276010522),(1460,37782916796570231252451357),(1461,716158662750707862),(1462,968361341596418201),(1463,136351858475181),(1464,833263249520951440),(1465,1715907196183052320),(1466,37783211921949166198521888),(1467,720663361621205127),(1468,3039543),(1469,65289669010057027776749704),(1470,1135037413930401964),(1471,37783396497499936803749944),(1472,1445688469694595098),(1473,19647258443769736931311642),(1474,68917073721255861844885649),(1475,2028404384168011861222355525255174),(1476,1693481561117065272),(1477,13872496542762679066649),(1478,9298275992726473170974),(1479,7708108003858232444792497196466208),(1480,8080390061846948790336),(1481,1053908840372183095),(1482,1117021357562339383),(1483,8265127720761850642528),(1484,4464580488031405129753),(1485,8633913992245169733770),(1486,1116976274834137143),(1487,1445688469694529562),(1488,19647258443769736394440730),(1489,8892357587952868188320),(1490,6863008486290155315225),(1491,1116976275706552375),(1492,3121467),(1493,8892393616199057277072),(1494,11806461178466844147744),(1495,42885047607325),(1496,96218408665131),(1497,96216797241383),(1498,1058448728581857422),(1499,18136064262251954405949466),(1500,711635265403674654),(1501,13651108582383788974135),(1502,1117027414004408500),(1503,309519768837001462063827255318),(1504,96218677321870),(1505,11585073225236054728730),(1506,1085497268072218825),(1507,1089990971155439762),(1508,1135040155125456974),(1509,1693481561116835896),(1510,1040455769877454919),(1511,1080959577744744497),(1512,1080943079768596527),(1513,1396207697464320022),(1514,14020088508102268911676),(1515,136349642858551),(1516,1035946125889290374),(1517,8412728729038447386839),(1518,702630265642000443),(1519,770203507882049675),(1520,118211594215559),(1521,1026942225639637192),(1522,8412710711340798976150),(1523,74962293209726508034818248),(1524,1026944424662982860),(1525,8412728725739308417174),(1526,7969961801734012715143),(1527,1013430876397363357),(1528,1121521666642092236),(1529,136351858401432),(1530,68916926151810173283926151),(1531,1044962120431968425),(1532,1026944424931451080),(1533,13872496542762007986201),(1534,113643639274792352479641625),(1535,616566683083077915697698963595),(1536,1058442130840871051),(1537,37782916841612276182507549),(1538,1855551773201891388),(1539,1085492869623087313),(1540,9298280542513307254996),(1541,720663361889640587),(1542,123709555318944),(1543,9150598488137598763160),(1544,123709823721632),(1545,1121528812594897041),(1546,1013397337668722827),(1547,1040428282691272873),(1548,1013412731167121555),(1549,1400655221998616608),(1550,284753715345052498618726211606),(1551,8855202846491604951089),(1553,10551929440923711389721),(1554,133056142303399),(1555,72845455256526777952116878),(1556,27808651491856696322809878),(1557,309504657042854804172140847118),(1558,2028466290842674116885172300431366),(1559,127007620407462),(1560,1292566082363932698),(1561,1121520016703504534),(1562,16926990841650492131688462),(1563,11806479192865420607517),(1564,1080987620124303517),(1565,72846045714490915384860847),(1566,29319698144468883111936022),(1567,1026944424662892697),(1568,132505110650929),(1569,113647919311233919278841905),(1570,710650428004830577800832614425),(1571,104576031414278396255133725),(1572,76171219020335037466517712),(1573,69823878608786598065922194),(1574,1040432681274704047),(1575,1292586425275514912),(1576,29319698112917294823981070),(1577,9187573055923462799573),(1578,10551803340134145040406),(1579,968376736571383955),(1580,12765709902292852490266),(1581,132506990542953),(1582,900821639964467334),(1583,262466865186225991416331452422),(1584,788217356233130129),(1585,34760233285634986286137366),(1586,5866771764703841624203),(1587,1121523315305160857),(1588,16926990841650492131721238),(1589,70124486732194071539032209),(1590,1085494518957400233),(1591,12987052816778052313120),(1592,1121523865061089449),(1593,1697892797673570336),(1594,37782916774043986778587184),(1595,309517654397557380915957006361),(1596,1121523315305275561),(1597,1085497266528559277),(1598,1035946675981140168),(1599,123709354016928),(1600,16617114724944771795730637837180223498),(1601,963853886832238615),(1602,1022417731398590602),(1603,1544764912113598486),(1604,12987485177736650776608),(1605,1121520017039089872),(1606,10551929453568162258970),(1607,130307229155533),(1608,824256049930616982),(1609,950360688727310483),(1610,1121523315976634537),(1611,1040455771153162409),(1612,12986944727638820380743),(1613,1044962122311319752),(1614,1085463728873414798),(1615,1121530463808970968),(1616,1040449725516931207),(1617,1711502556964552764),(1618,12765561280205473407007),(1619,309519770017737215563648335942),(1620,544755278406032920444406988938),(1621,9187514500331140169928),(1622,1085463729074946190),(1623,1585381974309797920),(1624,1418702609883824188),(1625,1121528814205984976),(1626,100067437764751),(1627,36574286084320138514137113),(1628,10551893412126692425745),(1629,792356585258758941641344991264),(1630,8560329705972183711912),(1631,544757696257681158551681302668),(1632,37783175050993312446734415),(1633,1085491220019650705),(1634,123708816728209),(1635,1441249191900184608),(1636,981870487184056384),(1637,596758433233301074223644999712),(1638,127000640020519),(1639,981886983818403975),(1640,73449032767654550889013386),(1641,623997044324487282064988283088),(1642,37783211944481459865616416),(1643,9187573055923462873301),(1644,12618090910408166268950),(1645,37783211944479808718897181),(1646,972895731106177177),(1647,1292583676697788442),(1648,114856845130850747745271857),(1649,1139536064882999453),(1650,1860071864429928530),(1651,1666456664415027250),(1652,284744042757759830836367278102),(1653,1089990971021205705),(1654,309521584070549411513952895005),(1655,1085494517279621265),(1656,792729753094414482),(1657,10551929440373620023313),(1658,9335174030111171870889),(1659,11806353092076122865689),(1660,277331515939597768003812868140),(1661,517249969260297448407461202620828797698114),(1662,10551893412126692392977),(1663,4464548965583463874585),(1664,2271889873848535090615370251567138),(1665,1013428124329910414),(1666,127008761258150),(1667,8929061901822569136274),(1668,132506989699153),(1669,8929206035155875692742),(1670,12618090910408166268998),(1671,277331515939561726010775109666),(1672,1085494518957547718),(1673,1085494518957662409),(1674,8929264565456209174663),(1675,309521584070535900715876286496),(1676,1040450275608019079),(1677,12765583798204147130397),(1678,1855518784363036704),(1679,828762947488833683),(1680,8892357587952868163744),(1681,76171219020326789786992841),(1682,8929264583050610270409),(1683,1121523315238314134),(1684,1121521666105204940),(1685,1044962122311344342),(1686,76171514204269013838307544),(1687,623997044361412295409798979800),(1688,9298280542513911234761),(1689,10551947455322220896270),(1690,11806479192865622130720),(1691,11806479192865622065184),(1692,1139547610493149365),(1693,1135044011537080521),(1694,64986515037783707731812496),(1695,824246703410593939),(1696,27808651491857247890653210),(1697,438268557303517604303000043549),(1698,596758433233301074223644803097),(1699,1121520014622720153),(1700,9335174022963675136160),(1701,16926990841650492131713038),(1702,72846340947973834312122568),(1703,1121528813870399686),(1704,1135041812513890484),(1705,76171514204269013099806900),(1706,824246703410585742),(1707,12765561280206010277917),(1708,16107618358),(1709,131953609793590),(1710,15704965174),(1711,12214255663),(1712,6715331001493094449206),(1713,1013428126947156118),(1714,100067235717174),(1715,12215238710),(1716,4612122915974116933661),(1717,1116992773347090489),(1718,94018647244934),(1719,309514329630138468605683433504),(1720,14020088505352482938909),(1721,1418650926796947470),(1722,130872714015405558066536474),(1723,126456051654710),(1724,15436529718),(1725,309517654212968340240143351840),(1726,819684821210177553),(1727,819740897712545809),(1728,128655075188790),(1729,128655075688502),(1730,123615100291544634567647238),(1732,37781330205425513064038426),(1733,1026944424931295389),(1734,8412728726288929980573),(1735,11806208973589042167833),(1736,1103514961828012178),(1737,8486322025257252274310),(1738,29319808829438023770046493),(1739,71032878224384719387189382),(1740,972895730300936330),(1741,14020088509751536091179),(1742,75264524660127665212891353),(1743,571996609764109550677930729494),(1744,1085463728604979342),(1745,129204830552118),(1746,9150670557827942441133),(1747,1044962122311000233),(1748,309521584070535900715809177632),(1749,1008921229120831632),(1750,19647258443765338347929626),(1751,968382784086392978),(1752,98416425255046),(1753,8633913992245169840270),(1754,986406526632845459),(1755,8486488680432355401862),(1756,1040432681274695830),(1757,788210208669253766),(1758,8265118727856649896080),(1759,8043748777478558138458),(1760,11806208973588706598929),(1761,968376734960574611),(1762,968361341193633816),(1763,571997215223571449766892273814),(1764,111829918476942290041921591),(1765,11437499272096421175334),(1766,128107534688406),(1767,1445686270402904102),(1768,599232499111764944048062873743),(1769,1040455773099180175),(1770,995413729444282515),(1771,1008923974476701785),(1772,963870386017198219),(1773,828762947891486858),(1774,1089999768187879590),(1775,1121528813870399654),(1776,981834200615673881),(1777,584376614251204040031361687691),(1778,12617969311018801094687),(1779,716156463526002742),(1780,837756402579128347),(1781,16107962464),(1782,12987070831177165439005),(1783,11031450212346624032774),(1784,1089970077414260850),(1785,837768498281513018),(1786,788217906391597191),(1787,788217906391621767),(1788,8412526042313250930856),(1789,284755528881373903497283764250),(1790,56826413423925238221193362),(1791,810742502202261534),(1792,309519165923762277076787503121),(1793,98967590600768),(1794,8892118868581959295122),(1795,788217355763310656),(1796,9298244509318241452204),(1797,842260551761551502),(1798,815247750492995727),(1799,8892118868581690892434),(1800,12986944727638216015889),(1801,30409335970446197844160376722505867294),(1802,1040455773099180166),(1803,1094503917571063974),(1804,101716571013289),(1805,87421443252359),(1806,824250002012627091),(1807,6862977020473640075402),(1808,9335169526511208620205),(1809,131951059804241),(1810,1135026963334570077),(1811,8264857502583775559738),(1812,9150593952648576835612),(1813,9150566928848098377817),(1814,8892375604000980631728),(1815,1139543212648366256),(1816,968361891486474387),(1817,788217355763310608),(1818,788217356300238983),(1819,968370137823658119),(1820,41875590789774389785447292499229343776),(1821,7932924197847889428614),(1822,968374537145409671),(1823,37782510941183411468107802),(1824,7932924198398517723281),(1825,52594139911488624389079174),(1826,9150233644883486842959),(1827,1035907084434268175),(1828,76170628652458287555674268),(1829,56826413423925238221193367),(1830,842269348727054478),(1831,127008962789590),(1832,1135028616763613340),(1833,9298172442926029996188),(1834,65289927304997658451706002),(1835,1040455770549117063),(1836,6457072074813548388382),(1837,127558852501670),(1838,1026944424327389329),(1839,96768768532615),(1840,9298276025712023183453),(1841,8892141388779454971934),(1842,1062978720112394410),(1843,123159598211216),(1844,6789226075725338370219),(1845,12987016787981905813536),(1846,54710350418651130589495435),(1847,1053944579802652841),(1848,65289410570967669760229521),(1849,1121528814205984944),(1850,8892357587952868196564),(1851,9335174027362191507637),(1852,12765628834750780792858),(1853,8892294512816187121750),(1854,1916975),(1855,599232500292505206097327055048),(1856,1117024664621359272),(1857,131957033476281),(1858,9298140884736309698590),(1859,623997044324487282614945054891),(1860,9150548930945954291766),(1861,118761685573767),(1862,9298280541963685331113),(1863,1117015867252736089),(1864,73146875099735434166681735),(1865,5829855740962542395422),(1866,131955691233424),(1867,986380138286637190),(1868,963853889651286094),(1869,1103483076057931942),(1870,8302021236950171861131),(1871,1049465171511795922),(1872,8929233021562488823895),(1873,96768768655499),(1874,8929061902373466046630),(1875,6457112614357087412358),(1876,1085491218744606873),(1877,129203220398110),(1878,64986219880867479893917830),(1879,37783211921949165929889821),(1880,70730536080009972552138919),(1881,8412728725739174199456),(1882,69289822828910869351608530264234631194),(1883,128106460790951),(1884,1134986279256858705),(1885,8744810635517526139046),(1886,623996742093032377854448730280),(1887,119860794843274),(1888,16175112368),(1889,1094498966211305555),(1890,73148498570861897797746822),(1891,614091105974070521880817033383),(1892,824246703410618515),(1893,1094475325906346131),(1894,702614872478982169),(1895,792729752087707787),(1896,16242204843),(1897,9150666051479267508390),(1898,720663362090942603),(1899,12802603403636021887036),(1900,824246703410593945),(1901,6789226074074862731402),(1902,6752296548333794738314),(1903,1121523863249158325),(1904,66497856869815823421874316),(1905,1121523862846480534),(1906,114852565094406981922807837),(1907,564555066033151200969620537478),(1908,1116991675178483832),(1909,6973711533059362496566),(1910,9150688575523980214422),(1911,6494042135150621548688),(1912,1058442681200779430),(1913,114910240563337),(1914,968375087236792473),(1915,8412728729038313152669),(1916,76171477310752275358351477),(1917,124806650757288),(1918,74962256293718160435437736),(1919,8412557571359201657000),(1920,1026919682631073959),(1921,1135041812513841332),(1922,9298249016208954138736),(1923,9150566931049000927325),(1924,8929206002164486258781),(1925,7859263338288086687922),(1926,9150404784419448447030),(1927,711637464695160861),(1928,86867928793121),(1929,711652309847171095),(1930,8412710711340798935190),(1931,103367622207080622914215958),(1932,101167351849095),(1933,136903225057464),(1934,824254950485901447),(1935,7932924197298468274200),(1936,1116958684795772945),(1937,968375087236792467),(1938,1040432681274720431),(1939,596756016009297071862676381907),(1940,86869069873182),(1941,76171514217785310546690228),(1942,8523364137141049614495),(1943,13651113095329869389874),(1944,599233709697931143498830307487),(1945,11437499272096421175318),(1946,1121521114201645228),(1947,684615866930929688),(1948,10201473048),(1949,1053941280395296874),(1950,1026919682631098536),(1951,98967590600782),(1952,828762948898177171),(1953,15705358383),(1954,981870484633411611),(1955,86446239585456102966550542),(1956,75264524642109965081100456),(1957,1292596872448065586),(1958,264946977058585753522872246294),(1959,96768767647783),(1960,544755279439118145865691332752),(1961,711654509138894875),(1962,6862891406993494630427),(1963,7896044219949998620695),(1964,963870386016215063),(1965,810742502202146832),(1966,1035926881885814886),(1967,1094495120404390089),(1968,11843201539279130247199),(1969,10551803352778528759833),(1970,11806425149670160719904),(1971,11806208974138932191257),(1972,777516413555760094553181634604),(1973,15033172015),(1974,10588994098295986184221),(1975,41875225666782005104206695762565955729),(1976,13282160193960348950568),(1977,1121520014622711961),(1978,87421711687819),(1979,16711983320),(1980,96723363782084074471358512),(1981,1121498023584800846),(1982,103916131229862),(1983,1085463728873529489),(1984,15705227350),(1985,1040432130981044273),(1986,1116958680366063631),(1987,11806461196059701379097),(1988,66498926925102680015872140),(1989,1053968766440915078),(1990,123315045737123898500644930),(1991,16107880534),(1992,1425487),(1993,43221496398194943306489878),(1994,9664061456),(1995,6863017558368784269427),(1996,8301877102517555536017),(1997,8412728726289198088337),(1998,720663362091032723),(1999,1288112508703596570),(2000,788217906391629969),(2001,1058442681200550027),(2002,131957100085276),(2003,10469367836),(2004,70126220951324129169359015),(2005,11678220316),(2006,389324238247520598628920235367629267927064),(2007,1026944420635943057),(2008,11806713413031996907576),(2009,131955757334607),(2010,1085495068646047889),(2011,8412728726285708402833),(2012,1085489020795486384),(2013,188030850195478),(2014,10884029392041627942946),(2015,117570471175457090184601610),(2016,96768164479022),(2017,52178486817342868605389232924977979442),(2018,12986944727088527679520),(2019,131956025942106),(2020,6369444191570174390306302847287351),(2021,70729650663315482233585806),(2022,11843327642267988451354),(2023,15385102504420222361626),(2024,792727003308638254),(2025,96768433111086),(2026,824252750724522122),(2027,75264524628598617919791264),(2028,9187505493131415257245),(2029,19647258443769736931442730),(2030,1085497268072161446),(2031,1085491220019675281),(2032,1085491220019667089),(2033,7896026205551489368087),(2034,123709823778905),(2035,9335079445721628868768),(2036,11806461178465904492561),(2037,11806208971389213605905),(2038,1425511),(2039,133606770196510),(2040,1425515),(2041,66497856824778177679360139),(2042,14020088509750865256508),(2043,702630266581557309),(2044,16308748318),(2045,12986944725439192760335),(2046,1121528813870096557),(2047,16107003968),(2048,1966187),(2049,9187527987483609186358),(2050,104576695600647841765384221),(2051,1884207),(2052,1876182),(2053,15703998511),(2055,871585959134110364018242494496),(2056,1917102),(2057,309519770017737215563647942678),(2058,842269349196734606),(2059,1966127),(2060,1966254),(2061,128653061644312),(2062,15704719384),(2063,12618662935181008764995),(2064,10200932376),(2065,1040432130646196270),(2066,1053922586415644751),(2067,1139543210835968173),(2068,9150404794861318774800),(2069,708177872841491411418101317646),(2070,1008927826593251472),(2071,9298239962829606625341),(2072,8855419025868774957083),(2074,12482723887),(2075,596758430023418982762189094944),(2076,981870485908709403),(2077,8929264565456276480169),(2078,1121528813870317752),(2079,8043744286519219970071),(2080,981886983952621703),(2081,66498483964537087903039633),(2082,66196547657538609962229900),(2083,1085494517749383337),(2084,702640713217089569),(2085,6899798441129537486876),(2086,113643491624268673533354039),(2087,8154420235271450837128),(2088,6973711525362110013470),(2089,1080992561818869838),(2090,564566249851307184059699069068),(2091,1116992768381034553),(2092,74960116241692341310070841),(2093,810742502202245148),(2094,1080962878159519856),(2095,702614873418768417),(2096,111829881506892948957519927),(2097,9298244509318241558704),(2098,9298212975316300472413),(2099,1945623766286172220),(2100,15435563055),(2101,54101644302786668746031130),(2102,1035914782559707169),(2103,9335174030110903369933),(2104,684626314707599393),(2105,1026919682966642856),(2106,8855491099955487432747),(2107,9298140900131283918875),(2108,15200680128819680215100),(2109,1080947480969617441),(2110,83569393541151),(2111,711652310518341665),(2112,981883686357368922),(2113,1116976276981882958),(2114,9150422813660022513722),(2115,106394622395774242019573792),(2116,9298275989428407902297),(2117,9298275991627162722397),(2119,9298167940976811344081),(2120,9298122867041077305433),(2121,708177870553815886262413033503),(2122,8486186877131357364311),(2123,8855139800492855271457),(2124,8929075414271926919334),(2125,114857251103395480815124540),(2126,1089950282312065105),(2127,74961665925842512922214550),(2128,76171219020334484220641449),(2129,8043618117555973234715),(2130,8966090515552203628697),(2131,86446239585456102966550550),(2132,1040455770616176806),(2133,1040455771018895529),(2134,41875590779867242140303082551891058720),(2135,8855401009271242760281),(2136,940906973449409311594649436220),(2137,7896044216647773003834),(2138,986376289995858059),(2139,8523224525001301680266),(2140,824246703410520199),(2141,986388934446801043),(2142,435805674616520401644369838214),(2143,1020138763848355997006137401376),(2144,1067478468093370536),(2145,1950091627960090650),(2146,11585046203638290464813),(2147,67705712670180088998838368),(2148,614090803336724207551904940176),(2149,9297861642867312123931),(2150,8043618171438351753274),(2151,8301994203254759858316),(2152,824255500577480843),(2153,9297870667662847082529),(2154,8855148809893817745441),(2155,72846193360509896332935321),(2156,8892357587952867737753),(2157,846820508149126327687409426454),(2158,4868357726708106529163214493966366),(2159,69823878815973622005727400),(2160,8486484144393913065499),(2161,842273747645841542),(2162,138554170458236),(2163,133056612319346),(2164,15436873824),(2165,74962366902101368617779347),(2166,128658297012282),(2167,128658296766492),(2168,128658297274458),(2169,8486484127351483146333),(2170,11585118260681968443421),(2171,76171219006822039359824091),(2172,86871619936289),(2173,6457076578413041164321),(2174,453138950749779537500002066465),(2175,837753100084658209),(2176,6752224489640446550161),(2177,7932924206644854997131),(2178,842260551761551505),(2179,7932924190700526944280),(2180,8929174493463661822102),(2181,67706302984011993777897615),(2182,55314223005615489563492385),(2183,55616380669045303061651592),(2184,55314223010119089190862881),(2185,7748470262960195641433),(2186,55314223010125689078906904),(2188,56825306493165181198278796),(2189,5829828728713110102049),(2190,56523111936245023673950241),(2191,15705358400),(2192,824246153520562329),(2193,15705358510),(2194,203417369329699),(2195,4746653334432758550782198227329056),(2196,15436824666),(2197,1917031),(2198,1917158),(2199,1085463728873414795),(2200,1053941280395296871),(2201,1884347)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2479382,get4 s2479382 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2479382 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10d652086991135 0x30864bc869f12d9 0x223a6c3c32521a1 0x1c8c896500d8d3e) (w 0x42b2096c12d2067 0xfa466a508d8a8a 0x287c868c6dd215b 0x264c4bc8a1b222f)) (q (w 0x444a89ac0030d42 0x1a843e981511232 0x1c748468097226a 0x193c8998003025a) (w 0x246689187232246 0x23e43fe90d11251 0x185c38350d191fa 0x200c5738a4f1a1a))) (q (q (w 0x1b742d085db0ffe 0x15144bc897f1306 0x2f248568986a26b 0x44de34f90ad9392) (w 0x44cc04b91350a8a 0x44e488b8992a273 0x44cc04b91350a8a 0x286c34f89c4a22f)) (q (w 0x44b438e91172273 0x184c1cb893aa22f 0x215452787070e16 0x1b742ed87ff1006) (w 0x25e44bf89830b42 0x264c59c8a1e8c27 0x176c400884b226e 0x287a49dc1510c26)))) (q (q (q (w 0x24ec2d08b39a26e 0x184e89c81510c26 0x1c740e5871d2255 0x24e489986130397) (w 0x1aea309d117025a 0x25ec6f983210d06 0x421454686990766 0xfa45ba493b92f2)) (q (w 0x27246f9c5a10dba 0x287a895c397130e 0x44ac34f89931be6 0x212c5524df3872e) (w 0x10346f887b70642 0x2a342d083e90766 0x37cc4cc8a31113e 0x14f429c85571432))) (q (q (w 0x3d72546c39702a2 0x1c7421a83b32262 0x17fc49d8a8d1c42 0x3dc8848f2304ee) (w 0x14f42ab91130a72 0x445c49c81510c26 0x246409691330baa 0x1c8c87646139432)) (q (w 0x2a363918f8a9277 0x2b0a552c69f130d 0xfa40d18cd51d86 0x17ec872841d20ca) (w 0x2c8c53d4df38d82 0x1a643918df29d87 0xd3c5a3809705de 0x44cc096893b151a))))) (q (q (q (q (w 0x1a6648c86130e36 0x1d5c0d182b307a1 0x1c8c404841d1be6 0x287c2d083e90bb6) (w 0x2a341a78b470d32 0x1c6c36082ef012e 0x4b448c86131276 0x43ac49c42b3a266)) (q (w 0x25c2a282b2883b 0x4b448c8613083a 0xda43a1412da266 0xc0a159c35506da) (w 0x44a220ec32504ee 0x24f4872412d825a 0x1a845204613a1ce 0x218a34cc2870296))) (q (q (w 0x3dc64949198976 0x4b4394912c9277 0x191c01c8462825b 0x447c1fa90ee8073) (w 0x6c4712861321ca 0x186c8784613825a 0xe5c71c90f08c8f 0x184c323893918ae)) (q (w 0x2906676888a8c27 0x224c844889f1c52 0xc3432b85350296 0x2c03181b119e2) (w 0x14f4891812d0baa 0x14d232bc6130aae 0x4b432b864714ea 0x184c2ab85450a7a)))) (q (q (q (w 0x439467690ee8c8f 0xc3488f90f121ce 0x17403181b1060e 0x191c07a84fb220e) (w 0x448c09686130aae 0x168489390e689f7 0x13ec04b912921ca 0x79409988da8c27)) (q (w 0x52c80788090ef6 0x184c762811702ae 0x44bc00584fb0312 0x286409680632246) (w 0x52c51d90be8c27 0x25c323cec51f5a 0x44bc30985450aae 0x448c096800b00c6))) (q (q (w 0x242a309c4fb1432 0xe5c7914657a1a2 0x3cc8788e390c36 0x184c27d812d0cae) (w 0x29d407a91128c37 0x15142ab8097220e 0x4b427d86130c36 0x6f40df8f8a89f7)) (q (w 0x447c6b490ee837b 0xc678830d21ca 0x2c03181b31e86 0x1b745998cda837f) (w 0x4394876911f21de 0x6fc7c581af21ce 0xe5c5a541bf837a 0x16bc8978b750486)))))) (q (q (q (q (q (w 0x10d400186dd07d2 0x4394876911f21de 0x6ec0d98f4321ce 0x25c2ab85d500c6) (w 0x2c147c5853d0a8a 0x6fc29e8545012e 0x4b450c84fb037a 0x6fe26e8e3e837b)) (q (w 0x287a121c72b0379 0x42b434f8993011a 0xc183830d226a 0x193c04b9129211a) (w 0x4b40de806300ba 0x238c00144358486 0x90c0de800b126e 0x4cc89444fb886a))) (q (q (w 0x3b1408b81570296 0x90c21a84fb225e 0x4b450c80630016 0x175434c80028267) (w 0x4cc2a280970016 0x44bc32344358486 0x15142ab8097086a 0x4b400580630266)) (q (w 0x2672099c2431432 0x1e620dfc999037e 0xf3c1e883af059a 0x20243df8757081a) (w 0x176c49e86070dd2 0x2341f485a119aa 0x62489a81bf1672 0xdf4894809701aa)))) (q (q (q (w 0x4b412181330cae 0x195c07a80ed17b2 0x6fe09682430266 0x29d488980f51271) (w 0x6fc2a28557012e 0x4b6121812d0266 0x4ce3e9869f1205 0x22ca0dfc3ef1279)) (q (w 0x4b2121c8bd0d3e 0x4b60e581bd0e52 0x6f628e81bb0d19 0x4b221ac51118f9) (w 0x89c42b412da066 0x50c60584fb8452 0x2d1a309c201221a 0x23f230dcb2f042a))) (q (q (w 0x34fc0fc86131c26 0x41b2309c20103c6 0xc30986478d42 0x8848254657825a) (w 0x4452346c2090372 0x44440fe8221044e 0x4cc34cc20100ba 0x41a411082428267)) (q (w 0xc0968133034a 0x6c488e41338cae 0x191c00146578866 0x202a099c12d0266) (w 0x2a9483646478442 0x2cba471c12d0c26 0x4b430988e3042a 0x22bc10f88648c27))))) (q (q (q (q (w 0x7f4053821fa092 0x1a6487e80ed034a 0x4b4309861b0402 0x1a7c4e3412d8266) (w 0x299c1e74133943a 0x184e3de87af081a 0x1ca4683801b1735 0x1c00287250e5a)) (q (w 0x1a661588d888c37 0x223a471cb9f1b81 0x8744054937841a 0x192637886489273) (w 0x6024c9c11103bd 0x50c1e44a1d8a1e 0x94412a8475072a 0x1352533c26304be))) (q (q (w 0x183435b4a759a76 0x5446db4a8d8c16 0x1b543108394954b 0x40ea582c5350a72) (w 0x2dcc39a4b39992e 0x56e0b9815a9697 0x3cca5b9cf131fc5 0x36044b04a6194c2)) (q (w 0x324e01687c298af 0x2dda66ac21d10ad 0x5146304b7782aa 0x36062a5888e99b7) (w 0x36de10c822310b1 0x21fa534c14f14d1 0x88c44e4cd599aa 0x97c7694df390ee)))) (q (q (q (w 0x1b745ba4e1384a2 0xb940424e2587ea 0x2f52042c0cd01a2 0x88c0084e2987ea) (w 0xe5c36d8b749c73 0x1b6271fc7190e26 0x1bc4274871706a2 0x9a41e08b5a86a3)) (q (w 0x1a544be46f184de 0x38a44c14f1392da 0x38a6456897b12fa 0x17ba746c2991d19) (w 0x13a46554f8b846a 0x1c627d6c56318a6 0x325431c86f90782 0x145c36c4fe3993e))) (q (q (w 0x6e440350338a16 0x5545f6503b836a 0x412e504842c97db 0x3fe07f833506c9) (w 0x44a1b2c1b91829 0x42360c0818506e2 0x312475b830b2021 0x3f1c4f350ad86fa)) (q (w 0x1ed4560858f1f8f 0x2f5c8568c1f0822 0xc2c6c14c1f8b36 0x1c6c6248b051d6e) (w 0x40626c1c5390e46 0x307c6c18c57165a 0x10a426b85390e46 0x1c6c29a850b0ba6))))))) (q (q (q (q (q (q (w 0x360e34d8986983f 0x307e3918c1f157d 0x2b042c7869d13cd 0x40bc20450ad8f6a) (w 0x265a204d0ad14da 0x22bc4ca899d16ce 0xc189840912d2 0xe5c5828eb717fe)) (q (w 0x307c64f87170e26 0x71400280630886 0x14e426b84f10d9a 0x7bc0f68e510a6a) (w 0x8041188235046e 0x1c8c38d859b0be6 0x37520f6c1890e4e 0x7be72481c5029e))) (q (q (w 0x1324189c69120b9 0x97c1318261101e 0x2442204c1551222 0x14e40fe8911803e) (w 0x17040d284091516 0x102624985e703de 0x25544a588371155 0x1e7c3d4837f1636)) (q (w 0xdec19984110f6a 0x2f04185800d04e6 0x174031800b1c0a 0x404435281a70802) (w 0x29b61f48d4086ff 0x21f443184690562 0xc3c434887510da 0x2c6e18683070006)))) (q (q (q (w 0xdfc60fcdb719a9 0x6242cd84cf1636 0xf1402e8063034e 0xc2c5af437f9ad6) (w 0x335619990330c46 0x212c7148b33079e 0x10443da87b70f52 0x1c9c391871b0b36)) (q (w 0xc341838b5e9bab 0x2ccc5c0840aa15b 0x222410c88aca17f 0x434466a90bea1a3) (w 0x35ac1bf90ad1baa 0x45c0ab8c7d0a62 0x340c215850b0a32 0x3944724873d03fa))) (q (q (w 0x10240d3806300ba 0x62439387230e36 0x23f21bfc1ed0bce 0x14e2204c1fd02aa) (w 0x10240f98a8b1222 0x78c0f785c1034a 0x41aa0f9c4930bce 0x2534200837b07de)) (q (w 0x25a4457899d078a 0x2f04185800d04e6 0x69c00581891c0a 0x25ea204c05d00c6) (w 0x33564b689118d36 0x2532204c4092021 0x10262048dd597ae 0x2582702cfff1329))))) (q (q (q (q (w 0x259c4af88ab16ce 0x272473c89ee96cf 0x10247024fff944e 0x340c215851902ae) (w 0x174724873d03fa 0x1c6c1bf81f3034e 0x7b42f387270e46 0x1c4c366853083e7)) (q (w 0xd421bfc45908a2 0x2f94298861d02ae 0x3eb432487130016 0x10b439e81ef0a16) (w 0x7cc7bb837f1b16 0x1c6c0f685e70926 0x2c6c34c41ed8e4e 0x203c49481970006))) (q (q (w 0x94c4058dbb11fa 0x53c0aa8dbf11f2 0x240a0f7c20103e2 0x13c400f81f3a04a) (w 0x7bc29a853903fe 0x8dc39387230e36 0x36c412b903283df 0x39240a7815506a3)) (q (w 0x166c0f7871b03f2 0x301c18941ef83da 0x97c1318261101e 0x7e40a781550386) (w 0x7bc11885c10be6 0x2e7a0f7c1ed0e46 0x1a41868411055a 0x323c24d848d0d7a)))) (q (q (q (w 0xc4e59985e70402 0xccc1868b810821 0x18742ff90331d46 0xc4c2e9850b0a62) (w 0x804728829d0c96 0x179c3918a8d1892 0x4044189c71b1666 0x1c9c3918cd50e46)) (q (w 0x192686589ee8813 0xdec034833306c5 0x43c24d848d0c97 0x192a087c00b0ba6) (w 0x109c28c8471010e 0xa74190800d021e 0x43e2468470810f 0xcb417282db00d1))) (q (q (w 0x19bc35e82a3010e 0x1edc3d4884b0e72 0x2dd420686db0f6a 0x43c2cd8b330c92) (w 0x102466a8a8d1892 0x179c10087231ad6 0xf14393871b0802 0x400434a8a20810f)) (q (w 0x1edc425909b053b 0xb6e2cd8b33081a 0x260c4568e0112f9 0x10264b8897b10c6) (w 0x2afc6b5808705b6 0x1c8c38d815703e2 0x8d41008c150e4e 0x7c673e8a84810f)))))) (q (q (q (q (q (w 0x21e39180871612 0x1c8c16dccd32259 0x21c7bb85e70e36 0xcc2238c1ed03de) (w 0x1a41838bc105ca 0x1a6685889e68c97 0x1a642c68197164d 0x1ed43db8ac11096)) (q (w 0x192429884d7081a 0x1c4c5d086212072 0xa6c1e082890de6 0x192c15682b915ee) (w 0x1886599800517fe 0x22fc035c06b0399 0x2e8415682b100d2 0x2f54460464b9666))) (q (q (w 0x192434c8197117e 0x1edc3b5884b0c96 0x18845428bcf0816 0x30542048c151666) (w 0x1886348889c8813 0x315c20483a11136 0x43c393859b08e2 0x8d4100871b0e46)) (q (w 0x10260f681ef010e 0xab43b7806b00d1 0x11a473c8d410ff2 0x261c4ce819707de) (w 0x25a44c588af132a 0x1c9c38d859b0812 0x7bc0f68723021e 0x2a40f8406b8402)))) (q (q (q (w 0x1ae0f7872300d6 0x1b342218b050e25 0x1ac0ab85350a72 0x7bc00281ed010e) (w 0x7c2035c71b1ca2 0x7bc391806b0f12 0x1a8c4de406b83da 0x43e2c78698810f)) (q (w 0x7c64258b151ffe 0x1ac11887892021 0x1ae39181ed03de 0x2f9a0f6ceb71b31) (w 0x1b4c2e9862d191e 0x1c6c72885310a16 0x1c8c80841ef951a 0x2f9c68c81f28813))) (q (q (w 0x13c428585d3191e 0x1c6c72887230a6a 0x3aec35e4471951a 0x2e6c05680c10c97) (w 0x7bc23880230812 0x31240f6872700d6 0x179c391871b151a 0x1c6c3918a8d05b6)) (q (w 0x2b7c45140c18bce 0x35ac5998b7512ce 0xb24183830d157e 0x40cc36d870104d6) (w 0x45c6d8813f0db2 0x110c27886230a6a 0x9cc6cc8e8b04a2 0x3944391859b1736))))) (q (q (q (q (w 0x2d7c39382010e36 0x25b20f7c0c10e46 0xa4c12e4409853a 0xd8416686070fc6) (w 0x1cdc28084e51a6e 0x9347ff825d881a 0x1ed41e783d101c6 0x1eac58a884b03e2)) (q (w 0x3d147a387731476 0x10243608b331ff2 0x11c638d87230e4e 0x139600f801b0a71) (w 0x1a660448471157d 0x166c28e840903de 0x80403587270e46 0x1a4c4e041ef8182))) (q (q (w 0x1ed41588a3b13ce 0x2e82204c40f1b12 0x8fc44e90750742 0x2d9c2048bd10622) (w 0x2e6c00190dd1e8a 0x2ccc1008e3f03da 0x289c34d89c88813 0x300a204c4090e03)) (q (w 0x261c4ce86718ce2 0x265c457898b132a 0x22dc73c88be8e7b 0x2c541e883ef1166) (w 0x3d1485387730f56 0x229433888e68fc7 0x2a1646d88d711ca 0x1c8c38d84090e79)))) (q (q (q (w 0x38c12e44098e4e 0xf440f883cf0496 0x1ed442587ab1666 0x3d1c12ec7731476) (w 0x40aa57bca851e8a 0x2c163248fff0fe6 0x1024044873d15ee 0x1c8c38d86c10a3a)) (q (w 0x7bc78987270402 0x1c9c035859b0182 0x34dc1568b1a8183 0x28ec3d587b507a2) (w 0x32e481441ef8ee6 0x24c001831320ae 0x1c8c2cd81ef1e8e 0x3fe47a287270382))) (q (q (w 0xc4e100871b1666 0x1026156881f0ba5 0x35ac72a8ba10a16 0x3fe47a28313047e) (w 0x1c9c100871b1666 0x1c6c55f87010016 0x1ed45c743138e46 0x3d1c3b98a3b1096)) (q (w 0x2c1438d8b331ff2 0x166c1898089157e 0x1c8c38d82010e4e 0x56c38b43138bce) (w 0x31f422186cd0a72 0x2a34391871b19a6 0x56c1898cd482b7 0x179c38d8e510e46)))))))) (q (q (q (q (q (q (q (w 0x2c002872700d6 0x25481443138182 0x7c43db840d20ae 0x429c08b853509ae) (w 0x174e5998f4503de 0x103426b81f10f6d 0x174c11f8d6b1caa 0x1c6c28e8b3308e2)) (q (w 0x2a147a287270402 0x212408741f18e46 0xf443d787a90fee 0x166c0f88abe821f) (w 0x147434c87230016 0x1c0410087230b36 0x43a0f8c7230e36 0x14e426b8eb71762))) (q (q (w 0x429c00181170a6a 0x2a147a281ef0126 0x102408741ef9666 0x3954087c4d70a16) (w 0x2bdc71f81ef047e 0x1b042cd851d1666 0x2c39382010e36 0x1c8c5428f4503e2)) (q (w 0x147439e8af70112 0x1c8c38d86c10b36 0x1a5451641ef8402 0x7bc204c9c903e3) (w 0x3041898f130e36 0xe52060c06b0e4e 0x14d429c86d50bfe 0x240c7a6890a83df)))) (q (q (q (w 0x45c0ac87d1101e 0x11c674583948627 0xc4c29a8b070daa 0x279a189c8330e46) (w 0x3d1400182b101fa 0x3f4897824081fb 0xab43b587ab1096 0x3fe485387e30ee6)) (q (w 0x1b040f781170296 0xc4c1be87230e36 0x34f207ec6a50402 0x110c00685391826) (w 0x3eb466981190c8a 0x1c6c5468c49000a 0x27ba158c5e70e46 0x23b451389c91e9a))) (q (q (w 0x7bc07e81170ba7 0x1c8c5468c490562 0xc4c2f3871b1ca2 0x166c03582010182) (w 0x45c087853481fb 0x2bdc044825d214e 0x1b042cd851d1666 0x2a147a287270e36)) (q (w 0x1c8c38d873d0e46 0x43e2cd82010626 0xc36a8af10885 0x45c84985350a72) (w 0x11a43fc8c290ef6 0x27244f786491ffe 0x3f408788ed144e 0x1c8c2cd8313000a))))) (q (q (q (q (w 0x80438d8e5100d6 0x3e7c0f740fd8182 0x11c2087c72711a2 0x31f447c86d502b2) (w 0x31240878cd30562 0x179c10087230e36 0x43e39389771066 0x21240878e2912d1)) (q (w 0x311c3fc8ac10ef6 0x25b44bd88ad031a 0x30407e88d112e2 0x1ac39387230b36) (w 0x39f2060c71b1ca2 0x188c81940fd8e46 0x1c8c6d880ad1736 0x11840c3410f8e4e))) (q (q (w 0x10341868397182e 0x1ed455f8b331a6e 0x429c3f18a3b055a 0xc087800b1caa) (w 0x1464391859b01fa 0x31f4606842b17ea 0x3fe42678535022e 0x392428585311ca2)) (q (w 0x1ac06085f30e36 0x8441038858821f 0x3fe40878abf0563 0x17cc267806b0e46) (w 0x1c6c39187010182 0x429c12e873c821f 0x9762e98a851e8a 0x226c44786711125)))) (q (q (q (w 0x1186542820321aa 0x9747d282070e79 0x166c360871b022e 0x1c043918a850a3a) (w 0x14d40358723021e 0x1c6c0608e490a16 0xc3469b8abe821f 0xab413f83030f6a)) (q (w 0x429c3f180031476 0x1c9c66a8ff901fa 0x133c1a087010e46 0x22fa07ec7230e36) (w 0x11c645983418d36 0x3f412e90d308c2 0x45c66a810f0296 0x39242858c7d0a6a))) (q (q (w 0x147472880c10be6 0x1c8c38d86c10b36 0x44b2060c06b0e4e 0x179c5468d8b0bca) (w 0x304391871b01fb 0x97634d8a04821f 0x174e6038461937a 0x1704391810f0be6)) (q (w 0xe8463a410f8182 0x21a44c3888f0636 0xa744a890531386 0x1c8c11d823d0b36) (w 0x163a2ffc10f0182 0x18948964623833e 0x116422885310da6 0xa744de44598e46)))))) (q (q (q (q (q (w 0x17fc2f984591b16 0x43e08780c10e46 0x1c0222cc09510f9 0x43e391871b021e) (w 0x33522ffc69b12d9 0x43e3938723021e 0x192652487f30c45 0x17042e980fd0be5)) (q (w 0x412c3488a0481fb 0xec463a45d39b1a 0x271c4c3888f0636 0x19c682989c310d2) (w 0x265451283191441 0x212c3da89171406 0x1dcc51d841908d2 0xc6652486491852))) (q (q (w 0x21dc43283e917a9 0x1dec4248cb910ea 0x135c31187f91582 0x67c18c81170a6a) (w 0x241a18cc6711f8e 0xfa418d8c75072e 0x270c4db8869130e 0xc6c7bc4699a0a6)) (q (w 0x1ed44ca8a2110ea 0x29246148a3b08d2 0x14d422a8117072e 0x1c4c08b8dcc88ab) (w 0x115426b86cd0c92 0x1a647e387230e36 0x2ca42e984450632 0x8042f3823b047a)))) (q (q (q (w 0x43c2e285c10b36 0x1c8c03580c101fa 0xa7433843198e36 0x1354545837f0296) (w 0xfa483c437f8e46 0x67c73c89911582 0x278c4de8a051412 0x17cc7f7837f1cba)) (q (w 0x17142e0859b0632 0x1ac06080fd021e 0x1c6c380871b0e46 0x1c9c3918cd50e46) (w 0x1bac1ac8f3e80d7 0xc2aa854f0642 0x2dd4186835d011a 0x124c24c83970d7a))) (q (q (w 0x1b342e6871708f2 0xa5c3228e9f0a16 0xfa467f89c71c7e 0x267c4db8987111e) (w 0x1b042cd89b91376 0x306352806b0e36 0x226c07ec3e919fd 0x43e4fb8995144a)) (q (w 0x43a18cc15703dd 0x1116391837f8d36 0x2a0429c84e50885 0xb6c222445582ae) (w 0x304391859b151a 0x1c6c03585cf045a 0x399c84745d38402 0x173c11785d30bcf))))) (q (q (q (q (w 0x33922e9c71b00d6 0x33743da81f909ae 0x415c060840d028a 0x21a44c3822907d2) (w 0x174c2cd89b9136e 0x69c812467180d6 0x7f40fc84f109ca 0x1a66391814519ba)) (q (w 0x19bc3df8fb10d79 0xfa42c687590ff2 0x21246708a868da7 0xdfa39ec3e90f6a) (w 0xc6433886998d32 0x31242e985cf0b36 0x1ac38d8723151a 0x7f40788b9a8633))) (q (q (w 0x9ac1968e0d1cda 0x69c745825081e3 0x19c60ab8455072a 0x19c41e08145108d) (w 0x1c5c24c86bd01e2 0x142c36a86cd0b9a 0x19143218e9f09e2 0x173c393831919a6)) (q (w 0x2a3462485d300d6 0xa078c7230e36 0x223c73e831998c2 0x271c1f48cff1b8a) (w 0x1a64338c9b9130e 0x1b4a34ccf750e46 0xb6c34c46d388d2 0x1c8c2cd8a8d01e2)))) (q (q (q (w 0x174c38d806b0b9e 0x14d40a7835081e3 0x1734733850b1eea 0x174c5f680f10926) (w 0x3c638d806b0b9e 0x1c021a8c69b144d 0x3c638d872301e2 0x2e84560865f1949)) (q (w 0x67c4e090570e7a 0x166c16d83e9136e 0xeec0f745d3951a 0x261a34cc14b214a) (w 0x1cf22e9c8d70ba6 0x67c1d18cb91476 0x257c4ca8a2510ea 0x279a36ac69b11ca))) (q (q (w 0xb6c36a873d8d36 0x179c546859b0ba6 0x3f444046d594fa 0x1d6646e88d311d6) (w 0x234a222c6990889 0x237446f88d506ba 0x2d044c5435d8c92 0xe5c049835d11b6)) (q (w 0x1c5c08b830d0006 0x1b3429c84df0642 0x110c00684d70a16 0x191432181191d3e) (w 0x304222870319a6 0x1b541898699000a 0x1a94360859b14fa 0x179c5468c4901e2))))))) (q (q (q (q (q (q (w 0x1c04391871b00d6 0x285a049c7230e36 0x3274001869b0d42 0x304c00284e50592) (w 0x3a7c278850b02b6 0x8e41bf8cd30c86 0x24c2e787270b36 0x312403580f10ba6)) (q (w 0x56e391871b151a 0x71c02e82a90199 0xdc41b78f6f2082 0x173438b849b0782) (w 0x3a7c278850b0d9a 0x166c1bf8cd30c8a 0x174c04985cf0e4e 0x2a34624806b01e2))) (q (q (w 0x56e0ad87230e36 0x44bc19381ed0605 0x2e8417d82ad0006 0x265451283e90746) (w 0x1cf40cf869b12be 0x42020f6c7231ff2 0xef47018f3b0da6 0x1b346098717072e)) (q (w 0x191474f84d70a16 0x174c0ad81ed19a6 0x1c8c2cd8a8d1892 0x56e38d809301e2) (w 0x7b64dc80d7136d 0x1cf47a680d713ed 0x14d408b8ff903da 0x12bc24985cd0a16)))) (q (q (q (w 0x3c4391859b02b6 0x26e206bc06b0e36 0x8544ca415b9e22 0x8544c541ed93ee) (w 0xd7634d81ec8553 0xdfe0ad87231ff2 0x35e03580f101ae 0x37fc222c50b1825)) (q (w 0x334c32281191d3e 0x312434c859b0eb2 0x126e391871b151a 0x27b44c580fd1125) (w 0x43c08b8f4d13be 0x3f634c872303de 0x46474f84450019 0x30407e8cd30c8a))) (q (q (w 0x312434c859b0626 0x126c391871b151a 0x1ac078809301ae 0x2634106889481fb) (w 0x1a6424d80fd21f2 0x1c8c38d8a8d1892 0x35c04980f100d6 0x1a6c0ad80c081fb)) (q (w 0x31f40a58c9f021e 0x173428585170a6a 0x35c07e8493099a 0x1ac391871b0b36) (w 0x23fa060c09301e2 0xc25785cd064e 0x14d434985dd0a16 0x2b0408b877b0ffe))))) (q (q (q (q (w 0x8546528c290ff2 0x27244f7899d08d2 0x3044ff88ed144e 0x1c8c2cd80f10126) (w 0x2702035c71b00d6 0x8a44344093a002 0x21d2060c9b9130e 0x1fdc30940d78452)) (q (w 0x24e14e809281e3 0xaa446d40fd8e46 0x7b60f688e4821f 0x3fc2035c06b01f9) (w 0x270448181a70f12 0x7be3918cd481fb 0x1962035c72700d6 0x1ed43db8ac11096))) (q (q (w 0xec481c8ba11a6a 0xfa44e3888f1b16 0x261c2b185650ac2 0x27044e489bd136e) (w 0x1a6c154c59b1372 0xc4e38d872300d6 0x289444d84991a89 0x178c2b1856517d2)) (q (w 0x1c8c4fb8a05132a 0xc4e03583130a7a 0x111618687bf1a6d 0x1ac15487230539) (w 0xaa6189871b0e46 0x362c44782191165 0x26f44c385650ac2 0x86445f43139372)))) (q (q (q (w 0x362c55f869b1136 0x178c2b28561151a 0x27da24dc06b0e46 0x1c8c24d85d38d36) (w 0xa7403582a90626 0x1ac15483130e46 0x236c10388b68553 0x222c10188d28627)) (q (w 0x83443f4203915e 0x65c1f78d408937 0x15ac33845e788d2 0x3041138f75111e) (w 0x27244db8987011a 0x1c6c2ea853d0e46 0x34dc4ed4659861a 0x166c2ed88090f7e))) (q (q (w 0x386c43a46718a7a 0x1a744ca880f0452 0x69c0d290fb0006 0x8040a281fd03f2) (w 0x2654113889a8d27 0x1a4c16d85808d33 0x10a421085cf0ce2 0x14442ea85cd0926)) (q (w 0x3ee4186865906a2 0x124c2e787230b36 0x1ac28885d50b9a 0x3f216dc71b0552) (w 0x371470d81f9034a 0x3041138f75111e 0x214455985db0402 0x27244c383e92136)))))) (q (q (q (q (q (w 0x166c16d829d0baa 0x17542e7853d0e46 0x3f638d82a900d6 0x26dc4c3815b0119) (w 0x234a16dc5d51392 0x34dc4c589951552 0x20243ff87bf1582 0x1754391837f0bb6)) (q (w 0x1c6c29e830d05b6 0x3ee418682db06a2 0x124c29e87230b36 0x1ac28885d50b9a) (w 0x24c07e871b0552 0x1ae39381ef0e46 0x2ae207ec3a71b3d 0x188a0f7cd8b0462))) (q (q (w 0x48451f40f181e2 0x108c2e642a99ece 0x35c4fb42db8842 0xd463798c9e81af) (w 0x13ec44a822310dd 0x13ee113890e86ff 0x16064f3869b136d 0x23fa087c10f13bd)) (q (w 0x191463845cf8926 0x19c61f489948cb3 0x1a4e4f48695136d 0x3bd2077c0ef1089) (w 0x81c24d46cd8776 0x1b4e34a8a2a8937 0x1b56265823f0be5 0x261c46b821110d1)))) (q (q (q (w 0x1d6621e8a788e7b 0x33234cc69913ed 0x81c46e47d1813e 0x1f8e219898d1172) (w 0x33ba2e9c5d31371 0x4fc0c047f3864e 0x1a544fc481f8206 0x211610e886c9067)) (q (w 0x2632423c0a12235 0x288242cc37f20e2 0x2b3a436c6970d3a 0x417c4c348ff8ac2) (w 0x242e5398996920f 0x29ce4de86951411 0x104253ccb2b0005 0x8644524a859ad6))) (q (q (w 0x80e101849b1102 0x267224dcff71391 0x4282554c8c7040e 0x2a346694af784ca) (w 0x18ce1408632960b 0x2db258dc69b1e75 0x9e43204b278352 0x10fc140862c8c83)) (q (w 0x2d7e15e82529653 0x32e221ac50b0869 0x8dc2f94b678422 0x87442d4b818996) (w 0x241c4dc4b8f914a 0x230411089f8920f 0x1e763ce881c9737 0x20764fe821511d5))))) (q (q (q (q (w 0x2e864ab8215119d 0x2ec60fc910b03fd 0x2e3a27ac4f50721 0x17cc26782b18562) (w 0x10d473f4b8f8402 0x271a21ac06b18fa 0x2ea441b4bc99792 0x3bdc6924bcf9dca)) (q (w 0x2ea43d84bd19b16 0x128452f4ba9879e 0x12942ee4a5f8952 0x2b043bd87ff03ce) (w 0x297e52f85910ff2 0xe5471e815104a5 0xe5c1998b8297cb 0x2e0e13f8db9072a))) (q (q (w 0x1d4431c86871e55 0x6c78e4bed9ce6 0x10d65fc843497eb 0x233a5ffc3070005) (w 0x22ba5b9cf5916e6 0x13d436c4c038462 0x1b661f78b0e89eb 0x149a587cb250a61)) (q (w 0xfbc4bc4ae595ca 0x741444b25917a 0x30a65628d568513 0x2a561818a95060d) (w 0x311e0f28a491ea9 0x3c0a62bc50b1b8d 0x323e64f903d06e6 0x2f4264ec07303b1)))) (q (q (q (w 0xdcc1e04bd18b72 0x1cac7468e5a994b 0x130c8374cd38c72 0x29ec51e8d3499c3) (w 0x33be626800299cb 0x3d942068397061a 0x3a6c38b4d3d881e 0xaec2fb4d41876a)) (q (w 0xc7c31983031c2a 0x36e401184409b1b 0x31e41dc86410ae6 0x17bc62b85348ae7) (w 0x8fc320c14b0aca 0x31e67dc85f298af 0x2d4a6cfc3451e45 0x190c3b44dbf82a2))) (q (q (w 0x3f123b4c7190e2e 0x62c0f34dc78962 0x380614f84849b9b 0x1d42702c32710f1) (w 0x572714c3b51d36 0x1f0a0aec0050016 0x772070c4ff01c2 0x1a1c63d44ff85d6)) (q (w 0x18f41db8c6a8f87 0x1bd464f4c6b84f6 0x32cc17387f098f7 0x39b63f38a2e9c93) (w 0x1ff273cc6831ce5 0x386c745c1f9034a 0x1a8c4e24c6598ca 0x3a6e34480cc9d1b))))))))) (q (q (q (q (q (q (q (q (w 0x230c1148c6510f1 0x23a4113889f0442 0x3a6a632c201042a 0x1ff274dc16f0216) (w 0x319409d81411eea 0x23a444f88c310f2 0x85411382210452 0x50409d87fc98cb)) (q (w 0x60451c80d29e23 0x319663289989e3b 0x602791c0a91959 0x21e25a2c5ef168a) (w 0x230c2ba821d0daa 0x27ec50685c7159e 0x2712795c99918ca 0x3d365148f478d2a))) (q (q (w 0x8744618d8b1d52 0x31944fd8201141a 0x2f9a7aac8791332 0x50c0fe805d216e) (w 0xe5c1d189631db2 0x28bc61f84991d52 0x133c10085f30aee 0x3ebc461820711d2)) (q (w 0x31944fd8f471452 0x2f9e7aa8999141a 0x1ee45278c5b0e19 0x2f9c35e830d0816) (w 0x30fc1fa8a2f0932 0x17cc461853d0aee 0x3d1c51484cf1f5e 0x28347958a311eaa)))) (q (q (q (w 0x266463289fb0402 0x316e0058ece97cf 0x283461f84c31e99 0x27ec5f382010bde) (w 0x27ec10085f118ca 0x25125f3cbe718ca 0x397c3fe4ecf9d1a 0x80453f8fa101da)) (q (w 0x8344748c6513f6 0x2f9c44f822310f2 0x7ba795c999061a 0x28a42678fe11f72) (w 0xc3479589450622 0x27ec10688e9141a 0x230c111887918ca 0x26645f3889f0432))) (q (q (w 0x171c1fd80c683df 0xfa45cf8a86818f 0xab46f880c71462 0xe841858e1f0646) (w 0x1ff44b180211cbe 0x3b476e897f0312 0x29c53f8f991f42 0x28340f78e8d0006)) (q (w 0x21e410c88c30402 0x227c10688e90446 0x31944fd899917ce 0x17bc5c08d8a83df) (w 0x7bc03987d08623 0xc446c585e308be 0x88c43c82191186 0x2f9c44f820d11d2))))) (q (q (q (q (w 0x80463289fb1332 0x69c0ec45e3941a 0x14540f787d180e6 0xc442f185f11cba) (w 0x86447488791186 0x2f9c44f820d0446 0x80463289fb1332 0x28480a41ef941a)) (q (w 0x2516105888a8bc7 0x2fea5cfc15911f9 0x2ba678b86dd15d2 0x16844c685a91805) (w 0x300e193899697cf 0x7fa632c27f0c59 0x53c47e4e4d9c9a 0x2b940f54e8d82aa))) (q (q (w 0x3cae3f68d0c95cb 0xa7aac4dd0b25 0x367464f4f59864a 0x18e46954f658c72) (w 0x340048ee69edf 0x3b9c15d8cac9dcf 0x1a1c16e87429f33 0x1d0c3878a889f3f)) (q (w 0x222c094894c9f4b 0xb5c16983d09f5b 0x37566b58dd485af 0x3ec611b8e5d0be1) (w 0x17ba7e2c33d176d 0x23f27e3c5c7047a 0x1fec0014ff781da 0x8dc5c08fe69fff)))) (q (q (q (w 0x44e08981809703 0x40562e382310bdd 0x13ca7f3cab91fcd 0x183c60344f39cfe) (w 0x840b04e7f9966 0x2a5c1558187030a 0x196419583bf006a 0x33d42fb41618c8a)) (q (w 0xaae32286ef192a 0x1a1c20186f51825 0x33d60cf8ec2877f 0x39fe64f8c7b1cfd) (w 0x24cc761c71d1cf9 0x3cfc3438e730642 0x24ce64f86f70556 0x311e8538c4712e1))) (q (q (w 0x409600381531a0d 0xaa2499c9330395 0x114431242a9841a 0xaec79e502b9936) (w 0x410682b8986a067 0x11ec23687d70569 0x188c2c982cf00a6 0x1d5c3fb83d3079e)) (q (w 0x67c3658831105e 0x1f5e10388b288f7 0x342161c18d0585 0x3f82825c0a50062) (w 0x273446c84cf18f2 0x804113820d20a7 0x4414553505f9312 0x2362835ce1b1eea)))))) (q (q (q (q (q (w 0x262404b906b0dc6 0x414a371d05f1122 0x1b8c45a8221040e 0x2a9a371c9890402) (w 0x236460c8e1b06ca 0x25c1108207139a 0x1cac69143659312 0x3f6466280c70afe)) (q (w 0x27442678faf0be6 0x25c3718e7b0402 0x224483588d8818f 0x31c4e68227042a) (w 0x2242063c989012e 0x31c45a821906ca 0x2622063cf8f1312 0x31c43589cd0452))) (q (q (w 0x1b8e74a8cbe86cb 0x27367548d8b21b1 0x224445a89b51f66 0xd944c48223043a) (w 0x274410080c710d6 0xd962d085da818f 0x79a435c6850125 0x2f482a4891949a)) (q (w 0x1fc26380d2916b 0x274608181d8936b 0x44e21184570225 0x1102526c36f1dbd) (w 0x329438c4aa7803e 0x42a460b4ca58e26 0xa241814d2384f2 0x3dc1a94289860e)))) (q (q (q (w 0x1b562ba86d49cf7 0x164276fc587159e 0xa546804f8f8b46 0x18a42288aa6852b) (w 0x18f413c90470612 0x3e0439584e28c53 0x273611d89cc89c7 0x1adc186862f14a5)) (q (w 0x354481e4a538d7a 0x1f143cd4d018ea2 0x1ce432985908f37 0xc246178aa68f8b) (w 0x2a9e6fc8eb1163e 0x35461fc83f71bf1 0x379479987051b91 0x2b8c3fc87a7026a))) (q (q (w 0x1c1626e87f5078e 0x14fe29f85430f95 0x33622a1c5470bbd 0x2bce2a385df15e6) (w 0x3e3a471c3e711c5 0x13744654eb1832e 0x3e3e36e88ca9f03 0x2fe27d9cd6103f1)) (q (w 0x158c21a44c98992 0x8544cb4c8b9916 0x229a82ac9f920a7 0x1cac049505f840e) (w 0x41be14f8ea2a0d7 0x3a8c18580a10661 0x28fe51f840ca0e3 0x1cac510869b1385))))) (q (q (q (q (w 0x354e6a98718a0eb 0x41e60a88159100d 0x22fa189c3131315 0x25a2847ca270b52) (w 0x250a849c9810746 0x426e4b188e903de 0x42864f4819f12f9 0xf3283ed07d1319)) (q (w 0x366e3d5884b1b36 0x2d5e132868716ad 0x43d2161cf6d0585 0xc9460b4f6d958e) (w 0x42965708f32982f 0x35ca853c1290a4a 0x14926b9d0f50316 0x15c481e50a98956))) (q (q (w 0xe841d1889f145e 0x149a856ca0d072e 0x122c24850b1826a 0x124611c8e708917) (w 0x1342738c27f12c5 0xc2c00150cb9872 0x43561188c10a1a7 0x2d0286ec3a31bcd)) (q (w 0x29aa872c3a10242 0x439e15f83070532 0x43ae1d0820d1a95 0x5fc0c1845f17c5) (w 0x43b60308ebe97c7 0x4202877c1ad03ad 0xa840c3b70766 0x28e47dc50f1857e)))) (q (q (q (w 0x43f6190884c9f73 0x44161a1841d0606 0x41f2883c3db0615 0x43e444a88dd041a) (w 0x103c55e8ff4a0fb 0x1cac6ee8a16957b 0x8c1c686a10d3a 0xa350d0e3069a)) (q (w 0x3c641c686a1220e 0x1302350d0e30712 0x13066c58cc5047a 0x3d0a871c2bd2209) (w 0x1c8468080030e56 0x2d6c8718343069a 0xd0e1c686a10712 0x13e21a6d0af13f1))) (q (q (w 0xd0c83543898a1a 0x265c817840e8687 0x2f1c1c48716871b 0x1a8674288dc8713) (w 0x12f671184bd13f1 0x340600280752179 0x3e6a742c7eb13d1 0x1f947244f9b9eee)) (q (w 0x1bcc3a847e584da 0x13d408c50af876a 0x4661da83470de6 0x144c5ae8c070af9) (w 0x3b043a8903d0fe2 0x144e094852489eb 0x3db462a4b5d8a8e 0x188c3618ff49edb))))))) (q (q (q (q (q (q (w 0x2c5442583cf0c47 0x29ec0cf87730f56 0xd0c1c946c38b42 0x24de49b88d68687) (w 0x1afa1a1c343071d 0x183486046458c8a 0x234c1028864a17b 0x27fa860c2b1115e)) (q (w 0x59a871c99d042a 0x6948804167884e 0x2a960038aa4a203 0x3c8a635c32b18d5) (w 0x8bc3e84f238572 0x179e2d485e68fa3 0x334a3acc4210eb1 0x8348724cd38e42))) (q (q (w 0x41be14d906ea1cb 0x34027dccec11f71 0x2a346244d0184ca 0x31267bb8d2c951b) (w 0x186a2dbc5b721ed 0xfac07f461b84fa 0xfae12588a881ff 0x44a14ac6030529)) (q (w 0x108c01c411388b6 0x58611c81608073 0x382454c6851f49 0x8bc18840e18832) (w 0x18a619286288623 0x3a6a696c4232195 0x181c3ca4e9b8472 0x4b6381812c8f2b)))) (q (q (q (w 0x3fa3acc4250eb1 0x9ac5f640ff8736 0xe626680388737 0x2daa5f6c4271a59) (w 0x15144a04d2d8356 0x2ee65dc88ce9f4b 0x14c2577c30d15dd 0x33cc44f46cf8d9e)) (q (w 0x23aa679c8e910f2 0x428a58ec8db163a 0x116447650a39e8a 0x432e34a88c088b3) (w 0x151c84885a11125 0x424628e85df0bba 0x27d287bd0ff12e5 0x1f40ef506da0da))) (q (q (w 0x70402b81e0a1ff 0xba40ed41c1838e 0x22241d8898085d3 0x18b40108536a20f) (w 0x67c4b64537887e 0xa22885c8d7136e 0xa64648510d8576 0x444602e81c69923)) (q (w 0x4456003800b0159 0x266a82ad05511cd 0x2ee4475481d903a 0x424e849894aa22f) (w 0x25844cb83a31455 0x1a2422884d2a23b 0x447e35c86bf0d0a 0xaa2893c3a31a69))))) (q (q (q (q (w 0x4fc887512b87d2 0x44c652a881ea21f 0x270a89ac5a11391 0x3e204ec8e7013a) (w 0xfd44c15137827e 0x77a599cb33115a 0x76a89dc0552222 0x44d44db41c18382)) (q (w 0x43f619290fca26b 0x35ea89ec22f2171 0x6ec5c84d7b87d2 0x44fe1998af09723) (w 0x1b042fa85fd0d96 0x3c267848a30a283 0x35362888a391a99 0x22e44c6821d10dd))) (q (q (w 0x2ccc4b4421f843e 0x1916192864490df 0x3e32838c2c120e1 0x450e2ed85df096a) (w 0x1ce41b082d50e95 0x4516207840d0526 0x13c8a3c2cd07d5 0x23aa8a4c3cf079a)) (q (w 0x55c8a5c8810762 0x3bd61cb83911dea 0x2e1a78fc1571e3d 0x4be1d28137025e) (w 0x16c25c3c72b1661 0x132c26045b1890e 0x40c87744c19fb2 0x39742678bec8997)))) (q (q (q (w 0x43be6628eb317d2 0x2a324a9c3ef12a5 0x1cba546c6b70e7e 0x80c61b514d80d6) (w 0x37fa8a7c8d3114a 0x18e43f28d4d18e2 0x31c64708fef215e 0x37fe31c8d4d1a5d)) (q (w 0x23845678c7115f6 0x22041d8914e98e3 0xc3c676514f91a6 0x36e4100885b0006) (w 0x23840a5864118ae 0x1e6c19f464191a6 0x1b1406f865b04e2 0x2c747c7858f0b1a))) (q (q (w 0x37e47588db09ba 0xeac06f864111b1 0xdf430888db072e 0x1ec442488551582) (w 0x37e46983f511d6 0x1aac1588fb511cd 0x102c206862f061a 0x453c06f82b18e12)) (q (w 0x214c42787bf149e 0x234c1fa8b8d0f62 0x37e47588ed114a 0x37c19fcff911d1) (w 0x2fe45678d8b18e2 0x2f0a06fc59b11c2 0xcf45e74641958a 0x2e3415888d28d57)))))) (q (q (q (q (q (w 0x293c42987bf1b16 0x166c47487b1109e 0x2bec7fc8dff11d6 0xac64708acf11da) (w 0xac23cdc4dd1239 0x2bec6ff91171e1e 0x2b3c47680df1ff2 0x2cbc4708d8b114a)) (q (w 0xac61dd87c081bf 0x1f0645d82071321 0x1f0447048d981be 0x2c7638e80928f83) (w 0x26544af8bad1449 0x315e1909010975b 0x257a638c71d163a 0xdc40c04f0f8746))) (q (q (w 0x1a545144fb5830a 0x3cec34d8f3ea29f 0x6347a988aca2a3 0x45564c88acea2a7) (w 0x455e2e388bb159d 0x455606f9155040e 0x3d167a2915312e1 0x22ca66fccdf03c9)) (q (w 0x2a9c35f4baf975e 0xc31e8da7064a 0x9941338e7d225a 0x37844494aa78126) (w 0x253410888609bc3 0x27b45318892a2a7 0x22aa4e5c9cb1316 0x2302699cd331286)))) (q (q (q (w 0x18b28acc8e7040e 0x24dc4c3515b9da2 0x14942518a5c926f 0x28ec3ff877515c6) (w 0x336458b8d5694bb 0x3b7c4fe4b1789ba 0x87411088a110f6 0x21ea8aeca110432)) (q (w 0x34c28afc9fd0452 0x12543f84d318d82 0x88444551619ce6 0x22e28b1c87f112a) (w 0x32c41e851658432 0x2fbe6c58bee9963 0x3dfc6fb813b1ad9 0x302a6b6cc611f42))) (q (q (w 0x25a41008b030412 0x2c0e3958abe8413 0x3d228b3c6d517f1 0xa666ef8e730532) (w 0x45a60fc81a511f9 0x265c43b821111cd 0x454e8a988cea2d7 0x264443289cd1289)) (q (w 0x215c43889cc928b 0x21c64a2820d0422 0xc224a2c6dd1b91 0xdd40ee4ec79d8e) (w 0x44600580730222 0x164a8b6cda10005 0x45c626e916f833e 0x1482284c5090301))))) (q (q (q (q (w 0xa9c77f51738a8a 0xe4e3058393072a 0x45d669a8a3d1491 0x308a748c0071d21) (w 0x45de45188ed20ee 0x32da284c50f0a11 0x2e142f94cb79bae 0x23645c24dd79eee)) (q (w 0x80436a85f30bde 0x1f8c10185652182 0x45e634a88b291b3 0x3012865d0cb1165) (w 0x52c6dc4c058d4e 0x45f634d88b2a2f7 0x3b4a8bfc4a10bb9 0x2862769c627054e))) (q (q (w 0x21543a351819a32 0x147e5df87b50a3e 0x1abe20586af0e69 0x20128c1c1471d21) (w 0x7da353c6a70d5a 0x2032356c1a7013e 0x34d2402c1a7034a 0x1b3c6894ab5956a)) (q (w 0x175c492842d08a2 0x314c64f86ef085a 0x18e476091611a52 0x3c0477d8dde8baf) (w 0x1bbe11786ac8d9f 0x8bc7ba8ead03f9 0xf6c1ca4925814e 0x385400380231a0e)))) (q (q (q (w 0x27d21caced122b6 0x393468a49f5a12a 0x319470a801f0046 0x35ac2094ead84fe) (w 0x8c4764441392ca 0x425611b8fa09ad7 0x218a8adc2351db1 0x8d411989731c22)) (q (w 0x3ff454a4e118402 0xa40484a9585ba 0x24608b81fe8053 0x43ba8c2c71d1cc1) (w 0x132475950ef847a 0x38c43fe44c99746 0x3c228c3cb771eea 0x11ac15a51898e52))) (q (q (w 0x1e041e885910f1e 0x1ed437487a91582 0xfd41d88c371d5e 0x367471f518b832e) (w 0x286c14b863913f6 0x3c248c5869f145e 0x282c48f872913d6 0xfd40e48a23141a)) (q (w 0xbbc4bf8a311332 0x288e8a7889f03de 0x453e05580a90ff9 0x177a8c5c3a7145d) (w 0x2fe486c518d9d42 0x3f5c5fc50d99d52 0x5aa2dac56d0b6a 0x101c4a440b5816a)))))))) (q (q (q (q (q (q (w 0x31e663c85f09293 0x3a2a7ebc1d5030d 0x69c3c44e8b9e22 0x8b46fb8e8b231f) (w 0x1cac49a4e8b9d9e 0x464e2078998a323 0x28a28cac2fd1c11 0x33f44745197864e)) (q (w 0x466e1d38384a333 0x23a267fccff1331 0x2bc408b8fd503d2 0x28ec3d483cd0666) (w 0x224156840d0f6a 0xc241818ea3072e 0x3b3c2fe827f189a 0x43d45638dcca33b))) (q (q (w 0x27ec2d785dca1eb 0x129404a8879047e 0x37347b1889f138a 0x258c3d787791566) (w 0xc24156827f07a2 0xfbc1008ecf060e 0x230c47491390316 0x28a27b1c97f1462)) (q (w 0x27147a38cb91c0a 0x3b3c20787b51476 0x2664186818b07de 0x23a451882011ec6) (w 0x464a702c97f1186 0x230c1f78201061a 0x1e4c4114f479462 0x19543c9c2b50cfa)))) (q (q (q (w 0x1ce4168804700e2 0x1040564047839a 0x1a6c18e82b50166 0x3b3c17789c50d2a) (w 0x1e043c78797059a 0x1034166835b0526 0xc0c00e8999081e 0x1ed41e882ad1e8e)) (q (w 0x43d43b98a3b0f56 0x62c70280891b9a 0x3b3c505891f11d2 0x25fc46183ef0402) (w 0x212c023401d9462 0x39cc8c5838485a3 0x2da4404866f0f4e 0x464a18eca310bba))) (q (q (w 0x1baa1adc2010f6e 0x14142ab8cf904b6 0x1cdc39c84b50962 0x1ffc42485dd1bda) (w 0xc9c6de425b8b5e 0x28bc7398751193e 0x1ce436d866f19fe 0x27ec2d78ecf0e6e)) (q (w 0x1fc451744b59186 0x12bc84e8557064e 0x214455985dd1bda 0x28a434f8a1b096a) (w 0x16bc4e282011d9e 0x12d644f88c313f6 0x30da282c3a31291 0x28bc3d485050f7a))))) (q (q (q (q (w 0xc1c50d82ad052e 0xc5c34f87ff1566 0x2b2c2ee830d062a 0x8cc4cc8879213a) (w 0x16bc34a8a29096a 0x8047678a0b13f6 0x12d64e288c307de 0x33e431a85590f05)) (q (w 0x2e405d84ab00e2 0x26bc51183170056 0x1eec3ad86951d9e 0x266444f83b1186e) (w 0x324c05d402b9462 0x19ec0148193031e 0xac18a82d700de 0x1ea4425875b0e72))) (q (q (w 0x1ed43db87bb0dce 0x247c1d88c3716ea 0x25fc1f78a0b135e 0xae4cc889f1462) (w 0x28a439b86db1ec9 0x1a7c34a884b1436 0x288a037ca0d06b6 0x26647678315062e)) (q (w 0xac0378a2e80e3 0x8dc43c80710402 0x7449a864f046a 0x2714518897f07de) (w 0x152c289402b9186 0x24d48c4802a80df 0x2fe40cb89ea8057 0x14f467c85eb05ae)))) (q (q (q (w 0x28bc1d88ccb0dce 0x1cdc3378cb3178a 0x12dc25991891af6 0x1ea4425802b095e) (w 0x1ed43db8a1b1452 0x1c4207869f0d2a 0x8dc44f899910f2 0x80450689af046a)) (q (w 0x7449a864f138a 0x230c518897f07de 0xe8c3cc91488057 0xbbc50586e91fd2) (w 0x103473683151d9e 0x212c39b89991596 0x200450d87bf0eae 0x3542ee869f1012))) (q (q (w 0x453c5148879213a 0x12d42d78695014e 0x24d4327802b13f6 0x230c1f7801d138a) (w 0x28c4100897f1d9e 0xad406d8dee803b 0xae1e883cf05ae 0x42b41d19161145d)) (q (w 0x28a450d8c4d12c6 0xe5c4e286950d3e 0xf443d487b5081a 0x26646c483e9061a) (w 0x1c7449a40719d9e 0x36e0388a310177 0x25fa15ac3bb0721 0x1c44bf435b81b6)))))) (q (q (q (q (q (w 0x1c676782ad057e 0xafe72486392055 0x36e21c8c36715e1 0x461c4ec44b38286) (w 0x12d6745822f1d42 0x7bc3958d3512fd 0x144e4cc83a30a0b 0x24fa32ac6391d0d)) (q (w 0x9fc096467b84fe 0x12e48cb478384fa 0x28c225ccecf213a 0x1ca44f5478f8e3a) (w 0x2ec5188d6f0f2f 0x24d44e284b91332 0x46444bf830d03de 0x1e668c689d88973))) (q (q (w 0x176c2ee84b52139 0x1e5a25ac5d503de 0x24d440484b50b42 0x12d649a87bf0f1e) (w 0xe8425a85050f1d 0x12d649a889f1332 0xd9c8ce8c971be1 0x3f545188af107d2)) (q (w 0xc0c751871d0576 0x3b3c13f8c4d1332 0x286c49a84b903de 0x1e62282c9c50d3e) (w 0x1ff4053814f213a 0xe141398ea30612 0x1ef408b879f1566 0xe844538bb10f6a)))) (q (q (q (w 0x12e42ea81ef1d9e 0x258c25a88c3113e 0x38d225ac9990a0a 0x12e476784b51cbe) (w 0xac3b7806c896b 0x2b04092880918b2 0x2da418e85dd0f52 0x27ac78483ef04b6)) (q (w 0x6940db8a311186 0x9cc38e8879213a 0xab41818f7f19e2 0x258c25a818901b6) (w 0xbbc4d7891f0a0a 0x227c25c81ef1d9e 0x1a54514869b126a 0xae4e2869f1436))) (q (q (w 0xac036c72b12fd 0xe8c478402b926a 0x20043b782d084b7 0x3c241f785dd1012) (w 0x33c438e81b71462 0x427434a80db055a 0x318443c8935138a 0xbbc0c48c5b1e22)) (q (w 0x230c25c81ef1d9e 0x46444bf802b1d16 0x4ec00e81f8836f 0x3b3c183914f0e3a) (w 0x1c7c00e42d19d16 0x3c440cb81f913d6 0xb4415682c101b6 0x230c25c81ef1d9e))))) (q (q (q (q (w 0x46444bf802b1d16 0x313a015c935036e 0x67c3cb41b78a8a 0x2ed4156835a85a3) (w 0x67c036431d860e 0x1ca44f585a114be 0x7bc4e2871d1462 0xae49a802b11d2)) (q (w 0x1b60f7831d1d9d 0x332c29e8b0f0bd5 0x28bc49a866d0746 0xbf44b186b50d66) (w 0x18b463286251a9e 0x26640f78a0d1a26 0x3b3c4ec802b13f6 0x23a4118801c863b))) (q (q (w 0x45c2858cfd1746 0x283429c85311a16 0xd6e01589fb03de 0x227c2618d45145d) (w 0x14f42b28be90ac6 0x34dc3da8a3b06b6 0x1cac518897f138a 0x17dc331871d0e52)) (q (w 0xac4fd81ef141a 0x21e44cc830d063a 0xc7676789d9064e 0xec44b1917b113d) (w 0xd6e1cb8ecf0746 0xd6c51785632079 0xd6e01589fb072e 0x158c7b283732079)))) (q (q (q (w 0x45c0ab9198896b 0x12e60f78ecf15e2 0x3d4c784804711c5 0xf144e68aab1186) (w 0x28341b883670972 0xac4fd86a505de 0x1dac3da8a3b1d9e 0xd6c20887b71096)) (q (w 0x26641f489eb03de 0x25467244b99462 0x3c240cb8eb48a0b 0x28c40f788c30802) (w 0x2e8a3b7c97f13d6 0x23a43b782311b16 0x25fc25a84b90a0a 0x1ca43958a3113d6))) (q (w 0x104449a87b70e3a 0x10fc01d89c506b6 0x37c443c831d0876 0xc9419083271332) (w 0x27ec0f78ecf141a 0xc7618689d90056 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1425454),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(11,14564114486),(14,9298248986524824862834),(20,673463562802440916150704545799),(21,16241279073),(25,65289410570967669760229511),(28,72845750544066088493457553),(33,2535548817783202240660741470543901),(34,2332724719933924086383570313297926),(35,4237528169261099874800303179665015762296455185),(51,15906463915),(53,133605495619799),(54,8929282574354408685594),(55,12618117929805699014681),(56,73148682826583971966746650),(66,515044717463179285298995609736),(67,1876015),(70,309514329630174497402702397472),(72,87421510336535),(73,1966314),(75,14362820694),(78,1080950779504091151),(90,5679292590952196048860084468629521),(91,132502963167313),(93,16980525170),(96,123154966626337),(99,14362001441),(107,8634085111984552419361),(109,8928737574471355072538),(111,1013431425616298014),(112,2028471242300489109506482273075206),(119,102266997989527),(120,249111617477254935836288426313509052342298),(126,571996609764109550677863374870),(127,126034796605192810220724249),(130,64383048328715367900954771),(135,1008926173902356513),(136,4462655047742850250367179798225035),(137,517519691585273118271856623762),(140,9187573047676252905653),(142,9187564043226314358984),(143,309520072027714081350872203293),(150,1035928528602734689),(151,164713282704414588596787910232872816140298),(153,16644882552),(156,118477903405421912725274630),(173,123155906150433),(174,963857191877664907),(176,616566985314505793359047762065),(179,1085496718383653069),(200,12483174458),(208,122407096840672632358789126),(219,10588976087196347531296),(222,8080642278820653785222),(223,2535600816706162261670368614023197),(224,4462669911486872350414054800654482),(225,125903880405126),(229,2072806),(246,1053965468711075873),(247,16241279009),(248,138554572243023),(249,128652659474566),(250,5903674260600472608903),(257,86871888822305),(260,393711179255510504040301019169),(271,123155772473377),(274,648571676950536217),(289,15436316700),(296,91819019944070),(297,94018043199622),(298,98416089710726),(299,124804368777350),(301,37783396411920546150146077),(302,15705350223),(303,92918531571846),(304,95117554827398),(305,99515601338502),(312,194620672491619),(314,10847144907794660253719),(322,819750800968704134),(323,599232499111764944048062873734),(324,8486322025807343861928),(330,277330306866150144393750085666),(331,5050916748228279694518374927654944),(332,75264524664630714949877934),(334,16108044367),(340,2398346975798534291481),(341,9335174030110903435433),(343,16913318012),(344,1121530462734835865),(345,76473487377727441545355410),(346,1121496924475826326),(351,9187564043226314358957),(353,37782289539703984942719001),(354,1053944579064430763),(355,1053937981860438154),(356,1053944578930204810),(360,8929282540263977508891),(363,1414190210337841178),(365,1135030266232520905),(367,3570132469184064351383507946291334),(372,623988277582909994478114914452),(381,37782289463144991374442527),(392,8412728726285641293969),(393,981871590655082529),(396,716156463458951214),(398,8929309626191091482710),(407,1080965627274182828),(415,10604134430),(416,128653330079772),(417,1121499123901980838),(422,8855446079355061403737),(424,9187573055923462799541),(425,1089971177462849682),(426,1089973376486105234),(427,1089973376620322962),(429,73148904457778312147116089),(430,1053965463408877599),(432,114859759342597481028821024),(433,1414224295265525810),(434,12987070831177367224352),(447,1008889889078911009),(452,9187568539678109270162),(454,96723363809133163582980128),(456,8523229028602338467990),(457,8597025012095827361942),(458,8929264580849372061862),(461,75264561580636857687212205),(479,76473745654651475627057297),(482,136351858475160),(483,3449203),(501,262473513392659557448776220682),(512,138551150198940),(513,9335151509361906786461),(516,16913399932),(521,337590351005710842116663229288758502621216),(526,1085468127255675049),(527,14499591248083033849922),(537,86871888371745),(538,69521647356570215791648968),(540,1013397337870123150),(546,15975677573690355572768),(551,127243279833567804797796360),(554,69521204589664903401562266),(556,9297870661063897899023),(560,1917157),(566,12175328513094859710474),(568,15704752156),(569,119860459298959),(570,828762946549137542),(573,19109802617489906538005272892369387551),(578,8929061902373466005673),(581,7564079388915934544008),(583,9298244509318241714379),(584,65289410557456870878118033),(589,1134992873239355453),(601,8523224525002308313241),(602,616566986015761329824378577077),(606,131956428898385),(607,279803768724115271212572344337),(608,9187505493128194007185),(612,72846193360509346443264160),(613,56826413324833400894414988),(623,9187564032779745624237),(625,14362787926),(626,118761685377159),(633,73148498570862451714842824),(634,75264524642103368145567896),(637,67705232969259177191153689),(638,1013430876867567776),(639,71636972158769917806723212),(642,2535526529422292022065112981692433),(643,1693488165703065656),(644,7859263322892843270280),(649,96722994851716649429385271),(655,3579439765654531617179110517549393493321203744),(661,133055739748507),(667,8523413694331284504711),(671,123314123386405015691821122),(673,12986944724889504055321),(694,9187564041576979857568),(696,1121521666105114777),(697,75264155680200296123195561),(700,1121523314298642585),(701,9150634522432981614804),(703,74961702814824861019668632),(704,15705260122),(705,819708462119526425),(707,1026944424863801489),(715,1135037413930541228),(728,2211030263823540322784191168659484),(730,9187564041576979849376),(731,8892371100401353335003),(743,132505983885488),(744,11843318655411644792849),(745,15705309280),(747,9187573055923462791344),(748,1013412731167154318),(752,299616551934913576221182001177),(753,842269349196734603),(754,9298244509318174744777),(755,37782879876059936313393181),(763,16242262243),(765,15705358563),(766,16242229475),(767,12483125306),(777,1059731987518848873676346228762),(781,120408805597319),(784,131951596757016),(785,517286689366230118061172669833153459150879),(788,8892371099301103132841),(792,2454431560583041301546289728946210),(793,1040428282691068039),(795,13282160193960348811304),(800,12802558334100885135386),(802,1121528812326477993),(803,47153494035810483368894497),(804,27808651527885493341773846),(805,72846414644858892733243558),(806,1117024664621220008),(810,76171514199766513923522731),(811,6899793937529641377825),(812,1121528812863414441),(816,13356465085861937627178),(820,80273610948655),(824,1053911039395471419),(825,76171514199765411257778348),(827,7708108006276379231926934898696224),(828,819754099772031030),(829,8523238035801190350995),(830,13429734148749316948012),(831,9335119933581074186256),(836,1085492868750647441),(837,1135039063399415980),(838,6899798441129268748321),(839,1135039063399211180),(841,16107913306),(844,1053965468308422689),(848,9298167939323516395550),(851,37783101264017565484982304),(852,36574175444400737622622240),(853,37783396492986988307603485),(854,5903674262249538723979),(855,7708107968795989421022639869624376),(865,2535585955985303143781221217329166),(870,1121514516997619865),(871,75264524642111064458494120),(872,134704335896755),(873,136355548954703),(874,123708548259985),(876,309502843506551433487194472470),(879,13872496542212319518776),(881,39881302521167578875452785532247081100),(882,940939013525403965817992208413),(885,297140974714950986839901093940),(886,8276139231400080858977336694308914),(887,716158662482206859),(888,136904567079064),(893,1135043461982863572),(894,1117027414004367540),(895,1135041812513849524),(896,16913350780),(898,859166961513258265664530341919),(926,86871082909729),(930,14351864145614343323654),(931,13651153631026661179442),(932,14499438098204019736582),(933,14315123789751604543522),(934,14942159955973048975366),(935,15089733908562725388294),(936,1121530463808970936),(937,7707939644315490162489976549113916),(938,1932097572630560800),(939,3547451),(940,118210990121095),(941,3481873),(942,3547409),(943,3219733),(944,2271877479334687806636249575604240),(945,1855580357618237472),(946,3449113),(947,3514649),(948,75264524628593670587252920),(949,3416349),(950,3514653),(952,309517654212945806846964482062),(956,3514655),(957,3547423),(959,14499591230488700059682),(960,14647165183078376472610),(961,824254950284402785),(962,3187043),(963,986407080080089238),(964,788217906391629963),(965,3186983),(969,277331515939561722712240250890),(970,57491484122092335728539755907505143818),(971,133056678477914),(973,36574286205931623916429337),(974,2990435),(975,3383607),(977,3449143),(979,3547447),(980,3383611),(981,3416379),(984,14020088512500852293692),(985,80273610948675),(991,3547457),(992,125904685858849),(993,1139543210836074669),(994,940939006552453628518105317402),(995,8633913992795529773222),(996,14942313105852063088706),(997,15052993570294320398402),(998,13651153631026661310546),(999,1085497266528428177),(1000,8117283551094550700171),(1001,1035908187906162790),(1002,3187019),(1003,702604427185627167),(1004,3383631),(1005,3481935),(1007,1121523315976298665),(1008,9187573052624927580329),(1009,123155906789409),(1010,9187573055923462873261),(1011,5050916748228279694518374927663136),(1013,284755528881373903497283764246),(1014,3514711),(1016,1121528813870252208),(1017,1085494517279613073),(1019,3514715),(1021,1044962122311065775),(1026,9150301219222755262584),(1027,1080944184179867760),(1029,702641815480746012),(1030,1116972981198831736),(1031,1053922586415644778),(1033,1139543212648169648),(1036,132506990485703),(1037,3383659),(1038,1117015863494377505),(1039,65289927079803932852248712),(1040,14905473674646081077292),(1042,3579064710499651502097),(1043,122408203798455938494070850),(1044,13688047119174080364604),(1045,3416435),(1046,287236849089221411937397956634),(1049,131956428505167),(1050,16644915320),(1051,11585118278274758623261),(1054,132506990485680),(1055,12765709898993713274909),(1058,8043428983966091452445),(1059,433326771706860244160326934561),(1061,3416445),(1062,1026919683100868776),(1066,3383667),(1068,123155504037921),(1070,1026942225773822109),(1071,11678122000),(1077,139104127631565),(1078,16108044335),(1079,1135009371148230714),(1080,8892344039765488967711),(1089,684627416971264024),(1096,19647110820264355939172366),(1107,11806208973589243494429),(1108,626472924402994984521878175920),(1114,4624926718781908451817054773846159),(1125,4612208486017445355549),(1126,12618009843415447429145),(1132,968360791773462561),(1143,819684821075894287),(1144,4612122915974116999197),(1146,819735405792378934),(1148,837749804301860922),(1150,80273610948672),(1151,9335079445721964552407),(1153,80273610948686),(1154,11806461178467179749408),(1155,123155771932705),(1157,1080949679992578107),(1159,1008886590141939808),(1160,128655343345722),(1162,13873000950870357991512),(1164,6862837367098044964922),(1166,4464634531228745654297),(1168,1950089428668399638),(1170,7932888169051608719494),(1172,1134987379708313724),(1174,29319808829436374502596625),(1177,1139547611097399374),(1178,16242262130),(1179,86871619780641),(1180,47153494035810481221148689),(1181,116010826260627),(1182,309521584070576447957808676896),(1184,36574286124867380446691360),(1185,10551929453568162258958),(1186,916113412467674390415538610231),(1187,1040450275608092807),(1193,63145348290970494991996903881921765402),(1196,8117414157133615882380),(1207,9150593984536695742522),(1225,4462655056206179551408873255616652),(1242,72845344589573134576918664),(1253,113648177610738079072419930),(1254,1085492869622636697),(1255,16106774592),(1256,66496823744058005826723980),(1258,8634040080387332194393),(1261,15704121408),(1262,9298167937122211668057),(1274,8486511163792654278743),(1292,1966310),(1294,65289853522512868277403784),(1306,16644964472),(1307,8486466127797655748697),(1308,125359158403281),(1309,3383583),(1310,2629919),(1311,19647258430245742634549270),(1312,3083235781339124453842149225766936),(1313,1117015865104793657),(1314,309512515282083769889188995094),(1315,9150666047626010296409),(1316,10551947470165694996502),(1317,29319698112935438443741216),(1318,136904768463029),(1319,3449209),(1320,3088705),(1321,596758433233301089616807788576),(1322,1026940026482163865),(1323,284753715345052483775252078606),(1324,819750800968704143),(1325,36574286124865180886564896),(1326,710606902247952746125117874198),(1327,29319845736435318991872026),(1328,13909362977973501091862),(1329,13872496542762008059929),(1330,2892091),(1331,9150409306712719835270),(1332,1094493471136538771),(1333,1058448728514674830),(1334,309512818472836928721450778650),(1335,8855419025868775497821),(1336,86441553801713007995387935),(1337,1966309),(1338,76171514204273410609610896),(1339,16108011584),(1340,1044962120432017454),(1341,10551947470165694996494),(1342,123155906691105),(1343,1013406134097330321),(1344,968374535870169230),(1345,11437526296992653131814),(1346,96723215973969593341706272),(1347,11806479192865622130736),(1348,132506722082992),(1349,118211527385238),(1350,1085496168627806416),(1351,2629947),(1352,1445688469694595114),(1353,309514328670813196232205615135),(1354,616566985941785177053134708909),(1355,1121523864993988761),(1356,19647258394216945615552526),(1357,1013424278857834649),(1358,1117015867454570701),(1359,1715924790516776992),(1360,968361891486441614),(1361,968361891486449817),(1362,1035948325248360595),(1363,128658163024041),(1364,1134992876326101023),(1366,129204831092790),(1367,720663362091008147),(1368,64987179116067311202762888),(1369,3514721),(1370,13023964301730452537376),(1371,1445708812874547232),(1372,1085491219751575712),(1373,1292586425543950368),(1374,309520072249192106574746091552),(1375,1916992),(1376,3383643),(1377,29319845736440270149648410),(1378,2842939),(1379,2580767),(1380,37783211917454912755327005),(1381,29319845686888028321480733),(1382,6862904954082770862138),(1383,1139536065151606984),(1384,1040432131049119914),(1385,1094495120471548102),(1386,29319845722916825407553568),(1387,36574286156372784414244886),(1388,36574286084320138514333728),(1389,1950155949793050656),(1390,2629943),(1391,19647073926779507122053142),(1392,2810167),(1393,3449175),(1394,26297162157915291007500302),(1395,3383639),(1396,309521584070549423609117614102),(1397,26296202859679909463449626),(1398,792729753295634571),(1399,96218407903247),(1400,1040432131183337622),(1401,284755528844462396549617623062),(1402,1121530462063755417),(1403,9298244509318174343337),(1404,14315123807345938333762),(1405,16107421726),(1406,1966144),(1407,720663361889706131),(1408,842261101920067731),(1409,1531968),(1410,76171514199766513923891408),(1411,824241204979908742),(1412,788217356300238987),(1413,842269348257251467),(1414,2580791),(1416,986376289995899027),(1417,9335137994166656278737),(1418,3416411),(1419,284754017687192385712879280150),(1420,12765664863547799822362),(1421,1053941280395296847),(1422,2072816),(1423,1085494517078286505),(1424,11806713413031996907552),(1425,1292583126337929242),(1426,8486340029207381065789),(1427,968376734893449369),(1428,1040455773166362759),(1429,1044962120432017583),(1430,1040432130981970062),(1431,15436333086),(1432,15704768542),(1433,1135009371148263485),(1434,8929061886975671803965),(1435,102810176348224),(1436,8929264587446643253417),(1437,9298212941231439749181),(1438,524335),(1439,1425472),(1440,19647110820264355939139598),(1441,1135041812513849533),(1442,557138306314228841378277933192),(1443,1884224),(1444,16912449583),(1445,37783211994006760236449824),(1446,842269899086880907),(1447,1085495067303862445),(1448,9334975834338937225364),(1449,972895731307430035),(1450,118211795427475),(1451,9335169526511208628397),(1452,8486340030308973068315),(1453,16711983288),(1454,12618009843414642122777),(1455,842269349062525062),(1456,12987052816778589241376),(1457,128657894260832),(1458,1135030266030686301),(1459,10551893430268634284049),(1461,716158662750707862),(1462,968361341596418201),(1463,136351858475181),(1464,833263249520951440),(1465,963870386419859479),(1466,37783211921949166198521888),(1467,968361891486376071),(1468,3039543),(1469,65289669010057027776749704),(1470,1135037413930401964),(1471,37783396497499936803749944),(1472,9335079445721628532881),(1473,4685689757393953241241532473016346),(1474,68917073721255861844885649),(1475,12550651934),(1476,1693481561117065272),(1477,13872496542762679066649),(1478,9298275992726473170974),(1479,72846082639478968474411041),(1480,986375739971518528),(1481,1053908840372183095),(1482,1117021357562339383),(1483,8265127720761850642528),(1484,4464580488031405129753),(1485,8855446047466539458593),(1486,1116976274834137143),(1487,7932924193449842917440),(1488,8264961087019841667105),(1489,8892357587952868188320),(1490,6863008486290155315225),(1491,1116976275706552375),(1492,309521584070553912365539541018),(1493,8892393616199057277072),(1494,96723216208173269390852128),(1495,85767141957691),(1496,67706302975003145121497238),(1497,96216797241383),(1499,18136064262251954405949466),(1500,819742001720664094),(1501,13651108582383788974135),(1502,1117027414004408500),(1503,309519768837001462063827255318),(1504,96218677321870),(1505,11585073225236054728730),(1507,1089990971155439762),(1508,1135043461780512846),(1509,1693481561116835896),(1510,1040455769877454919),(1511,37783396492986988307562525),(1512,73148535509391543813988509),(1513,1396207697464320022),(1514,14020088508102268911676),(1515,136349642858551),(1516,1035946125889290374),(1517,8412728729038447386839),(1518,702630265642000443),(1519,770203507882049675),(1520,118211594215559),(1521,564567458592767445992035500180),(1522,64986515114354248252702858),(1523,5940567732800946135104),(1524,1026944424662982860),(1525,8412728725739308417174),(1526,1080982672120619165),(1527,8412728721890346262685),(1528,1121521666642092236),(1529,136351858401432),(1530,824254950485975175),(1531,1044962120431968425),(1532,1026944424931451080),(1533,13872496542762007986201),(1534,113643639274792352479641625),(1535,96768432914478),(1536,1058442130840871051),(1537,797233351043711040),(1538,15200680128818673319985),(1539,1085492869623087313),(1540,9298280542513307254996),(1541,720663361889640587),(1542,123709555318944),(1543,9150598488137598763160),(1544,123709823721632),(1545,1121528812594897041),(1546,1013397337668722827),(1547,1085494515534741673),(1548,1013412731167121555),(1549,1400655221998616608),(1550,284753715345052498618726211606),(1551,702645114417717281),(1552,15436562490),(1553,10551929440923711389721),(1554,133056142303399),(1555,72845455256526777952116878),(1556,11621863147636018077725),(1557,309504657042854804172140847118),(1558,2028466290842674116885172300431366),(1559,127007620407462),(1560,1292566082363932698),(1561,1121520016703504534),(1562,16926990841650492131688462),(1563,11806479192865420607517),(1564,1080987620124303517),(1565,72846045714490915384860847),(1566,29319698144468883111936022),(1567,1026944424662892697),(1568,132505110650929),(1569,113647919311233919278841905),(1570,710650428004830577800832614425),(1571,86446239720617418101612566),(1572,9298280542513307295960),(1573,69823878608786598065922194),(1574,1040432681274704047),(1576,29319698112917294823981070),(1577,9187573055923462799573),(1578,10551803340134145040406),(1579,132506856071341),(1581,96768768565387),(1582,900821639964467334),(1583,262466865186225991416331452422),(1584,788217356233130129),(1585,34760233285634986286137366),(1586,1040455772025577647),(1587,1121523315305160857),(1588,16926990841650492131721238),(1589,8892371075658583056529),(1590,1085494518957400233),(1591,12987052816778052313120),(1592,16979992749),(1593,1697892797673570336),(1594,37782916774043986778587184),(1595,309517654397557380915957006361),(1596,1085491219214500000),(1597,9335174030110903435477),(1598,1035946675981140168),(1599,123709354016928),(1600,16617114724944771795730637837180223498),(1601,963853886832238615),(1602,1022417731398590602),(1603,1544764912113598486),(1604,12987485177736650776608),(1605,75264118800228997047910600),(1606,10551929453568162258970),(1607,76171514204273961841918163),(1608,100617193595030),(1610,1121523315976634537),(1611,1040455771153162409),(1612,12986944727638820380743),(1613,1044962122311319752),(1614,66496823744058005491163275),(1615,1121530463808970968),(1616,1040449725516931207),(1617,1711502556964552764),(1618,9187523502580377649304),(1619,309519770017737215563648335942),(1620,544755278406032920444406988938),(1621,9187514500331140169928),(1622,1085463729074946190),(1623,1585381974309797920),(1624,37783211921946417352228890),(1625,1121528814205984976),(1626,100067437764751),(1627,4543789635498434097596882393235481),(1628,10551893412126692425745),(1629,792356585258758941641344991264),(1630,8560329705972183711912),(1631,544757696257681158551681302668),(1632,37783175050993312446734415),(1633,1085491220019650705),(1634,123708816728209),(1635,1441249191900184608),(1636,981870487184056384),(1638,127000640020519),(1639,981886983818403975),(1640,73449032767654550889013386),(1641,1121528813870080169),(1642,15704997946),(1643,9187573055923462873301),(1644,12618090910408166268950),(1645,968370137823649937),(1646,972895731106177177),(1647,27808651527870649867649046),(1648,9335174030110903509197),(1649,1139536064882999453),(1650,309512515282083774287235506190),(1651,1666456664415027250),(1652,284744042757759830836367278102),(1653,1089990971021205705),(1654,309521584070549411513952895005),(1655,1040432681274703918),(1656,792729753094414482),(1657,708174848313179955915435728922),(1658,27506087995559712257204238),(1659,11806353092076122865689),(1660,277331515939597768003812868140),(1661,517249969260297448407461202620828797698114),(1662,10551893412126692392977),(1664,53199119357152700186869899),(1665,1013428124329910414),(1666,127008761258150),(1667,8929061901822569136274),(1668,132506989699153),(1669,8929206035155875692742),(1670,12618090910408166268998),(1671,277331515939561726010775109666),(1672,1085494518957547718),(1673,1085494518957662409),(1674,8929264565456209174663),(1675,309521584070535900715876286496),(1676,1040450275608019079),(1677,12765583798204147130397),(1678,1855518784363036704),(1679,828762947488833683),(1680,8892357587952868163744),(1681,1040455770481967273),(1682,8929264583050610270409),(1683,1121523315238314134),(1684,1121521666105204940),(1685,1044962122311344342),(1686,986375740105891990),(1687,623997044361412295409798979800),(1688,9298280541962477576307),(1689,708156714351824009264122552334),(1690,11806479192865622130720),(1691,11806479192865622065184),(1692,1139547610493149365),(1693,1135044011537080521),(1694,96722588789153246367678496),(1695,824246703410593939),(1696,1121515066753458342),(1697,438268557303517604303000043549),(1699,1121520014622720153),(1700,9335174022963675136160),(1701,16926990841650492131713038),(1702,8892375604000712237256),(1703,1121528813870399686),(1704,68915745429563624255717533),(1705,9298280542513306992820),(1706,824246703410585742),(1707,12765561280206010277917),(1708,16107618358),(1709,131953609793590),(1710,15704965174),(1711,12214255663),(1712,6715331001493094449206),(1713,1013428126947156118),(1714,100067235717174),(1715,12215238710),(1716,4612122915974116933661),(1717,1013410532143898771),(1718,8892118861434395500689),(1719,309514329630138468605683433504),(1720,14020088505352482938909),(1721,37781108803954885181751310),(1722,130872714015405558066536474),(1723,126456051654710),(1724,15436529718),(1725,37782916774043986778521632),(1726,819684821210177553),(1727,819740897712545809),(1728,684613669787197518),(1729,876608),(1730,123615100291544634567647238),(1731,1085468127255666827),(1732,37781330205425513064038426),(1733,1026944424931295389),(1734,73148535446313658018480273),(1735,11806208973589042167833),(1736,1103514961828012178),(1737,8486322025257252274310),(1738,29319808829438023770046493),(1739,71032878224384719387189382),(1740,972895730300936330),(1741,126035128903319903525101618),(1742,75264524660127665212891353),(1743,968375087236817043),(1744,1085463728604979342),(1745,129204830552118),(1746,9150670557827942441133),(1747,1044962122311000233),(1748,309521584070535900715809177632),(1749,1008921229120831632),(1750,19647258443765338347929626),(1751,968382784086392978),(1752,98416425255046),(1753,8633913992245169840270),(1754,986406526632845459),(1755,702640711069343769),(1756,1040432681274695830),(1757,788210208669253766),(1759,972895731307700371),(1760,11806208973588706598929),(1761,968376734960574611),(1762,968361341193633816),(1763,12986944727088460570656),(1764,111829918476942290041921591),(1765,11437499272096421175334),(1766,10551803340134145040398),(1767,1445686270402904102),(1768,599232499111764944048062873743),(1769,1040455773099180175),(1770,136351656902713),(1771,75263934278739563174346897),(1772,963870386017198219),(1773,828762947891486858),(1774,1089999768187879590),(1775,1121528813870399654),(1776,981868287690743863),(1777,584376614251204040031361687691),(1778,12617969311018801094687),(1779,716156463526002742),(1780,837756402579128347),(1781,16107962464),(1785,8855121781696299016225),(1786,788217906391597191),(1787,788217906391621767),(1788,8412526042313250930856),(1789,284755528881373903497283764250),(1790,56826413423925238221193362),(1791,623997044361412295409798979784),(1792,8929061901823307538601),(1793,98967590600768),(1795,788217355763310656),(1796,9298244509318241452204),(1797,842260551761551502),(1798,815247750492995727),(1799,8892118868581690892434),(1800,871566008648087541979649007674),(1801,74962256293718157952106630),(1802,1040455773099180166),(1803,1094503917571063974),(1804,101716571013289),(1805,87421443252359),(1806,824250002012627091),(1807,6862977020473640075402),(1808,9335169526511208620205),(1809,131951059804241),(1810,309521584070553915114117136413),(1811,8264857502583775559738),(1812,9187564043223428407462),(1813,9150566928848098377817),(1814,8892375604000980631728),(1815,1139543212648366256),(1816,968361891486474387),(1817,788217355763310608),(1819,968370137823658119),(1820,44131105699797613446176793),(1821,7932924197847889428614),(1822,968374537145409671),(1823,616564265231213465769741877280),(1824,7932924198398517723281),(1825,52594139911488624389079174),(1826,9150233644883486842959),(1827,1035907084434268175),(1828,1121528813870252205),(1829,56826413423925238221193367),(1830,6899870504772298784910),(1831,127008962789590),(1832,1135028616763613340),(1833,9298172442926029996188),(1834,65289927304997658451706002),(1835,1040455770549117063),(1836,6457072074813548388382),(1837,127558852501670),(1838,1026944424327389329),(1839,96768768532615),(1840,9298276025712023183453),(1841,8892141388779454971934),(1842,1062978720112394410),(1843,123159598211216),(1844,6789226075725338370219),(1845,12987016787981905813536),(1847,1053944579802652841),(1848,8929264559407821111350),(1849,1121528814205984944),(1850,8892357587952868196564),(1851,9335174027362191507637),(1852,9187564045425672847533),(1853,1089987120515678387),(1854,1916975),(1855,76473745654671270729228504),(1856,1117024664621359272),(1857,131957033476281),(1858,39881261723601134788936035002602487830),(1860,9150548930945954291766),(1862,968361341193633856),(1863,1117015867252736089),(1864,8929061901823173116039),(1865,5829855740962542395422),(1866,131955691233424),(1867,986380138286637190),(1868,963853889651286094),(1869,4888625262593950509262858871750796),(1870,8302021236950171861131),(1871,1049465171511795922),(1873,96768768655499),(1874,8929061902373466046630),(1875,6457112614357087412358),(1876,1085491218744606873),(1877,129203220398110),(1878,73148535500378294694830239),(1879,37783211921949165929889821),(1880,12765583798203610259485),(1881,8412728725739174199456),(1883,128106460790951),(1884,1134986279256858705),(1885,8744810635517526139046),(1886,623996742093032377854448730280),(1887,119860794843274),(1888,16175112368),(1889,2072623),(1890,73148498570861897797746822),(1891,614091105974070521880817033358),(1892,824246703410618515),(1893,1094475325906346131),(1894,702614872478982169),(1895,16241770610),(1896,16242204843),(1897,9150666051479267647654),(1898,720663362090942603),(1899,12802603403636021887036),(1900,824246703410593945),(1901,6789226074074862731402),(1902,6752296548333794738314),(1903,1139536065151049873),(1904,66497856869815823421874316),(1905,1121523862846480534),(1906,114852565094406981922807837),(1907,8412526041763293757582),(1908,1116991675178483832),(1909,6973711533059362496566),(1910,9150688575523980214422),(1911,6494042135150621548688),(1912,1058442681200779430),(1913,114910240563337),(1914,74961333740315296645193758),(1915,8412728729038313152669),(1916,76171477310752275358351477),(1917,124806650757288),(1918,74962256293718160435437736),(1919,8412557571359201657000),(1920,1026919682631073959),(1921,1135041812513841332),(1922,9298249016208954138736),(1923,9150566931049000927325),(1924,9298249004116675018845),(1925,7859263338288086687922),(1926,9150404784419448447030),(1927,8633895948155819139129),(1929,16107651130),(1930,8412710711340798935190),(1931,103367622207080622914215958),(1932,101167351849095),(1933,136903225057464),(1934,37887480728195765903539943364824760456),(1935,968374535332282392),(1936,1116958684795772945),(1937,1085463729074856075),(1938,1040432681274720431),(1939,596756016009297071862676381907),(1940,86869069873182),(1941,15827824379233628250182),(1942,8523364137141049614495),(1943,13651113095329869389874),(1944,599233709697931143498830307487),(1945,11437499272096421175318),(1946,1121521114201645228),(1947,684615866930929688),(1948,10201473048),(1949,1053941280395296874),(1950,1026919682631098536),(1951,98967590600782),(1952,828762948898177171),(1953,15705358383),(1954,8043618172539943247899),(1956,75264524642109965081100456),(1957,1292596872448065586),(1958,16242311282),(1959,96768767647783),(1960,544755279439118145865691332752),(1962,12765664862997775466522),(1963,7896044219949998620695),(1964,132503030800430),(1965,810742502202146832),(1966,1035926881885814886),(1967,1094495120404390089),(1968,11843201539279130247199),(1970,75264635367615354703216865),(1971,11806208974138932191257),(1972,777516413555760094553181634604),(1973,15033172015),(1974,37781108803955435071840278),(1975,9187564043226314383574),(1976,13282160193960348950568),(1977,1121520014622711961),(1978,87421711687819),(1979,16711983320),(1980,96723363782084074471358512),(1981,1121498023584800846),(1982,103916131229862),(1983,1085463728873529489),(1984,37783212025546253091168285),(1985,1040432130981044273),(1986,1116958680366063631),(1987,11806461196059701379097),(1988,66498926925102680015872140),(1989,1013430876934234265),(1990,123315045737123898500644930),(1991,37783396492986989851140125),(1992,1425487),(1993,43221496398194943306489878),(1994,9664061456),(1995,6863017558368784269427),(1996,72846451628415734097707150),(1997,9187491977384999256209),(1998,720663362091032723),(1999,9335151512112028033195),(2000,788217906391629969),(2001,1058442681200550027),(2002,36574286124867380379582496),(2003,10469367836),(2004,70126220951324129169359015),(2005,11678220316),(2006,819738700904136727),(2007,1026944420635943057),(2008,8412728728488221335697),(2009,55012028466727876987764790),(2010,7969808679346279465096),(2011,8412728726285708402833),(2012,132505983983792),(2013,188030850195478),(2014,10884029392041627942946),(2015,117570471175457090184601610),(2016,96768164479022),(2017,52178486817342868605389232924977979442),(2018,34758831188952601950732314),(2019,1139534415279661201),(2020,6369444191570174390306302847287351),(2021,70729650663315482233585806),(2022,11843327642267988451354),(2023,15385102504420222361626),(2024,792727003308638254),(2025,96768433111086),(2027,547234786147519752868272906376),(2028,9187505493131415257245),(2029,19647258443769736931442730),(2030,1085497268072161446),(2031,1085491220019675281),(2032,1085491220019667089),(2033,616566985868164852638689968280),(2034,123709823778905),(2035,9335137994166656237728),(2036,11806461178465904492561),(2037,11806208971389213605905),(2038,1425511),(2039,133606770196510),(2040,1425515),(2041,66497856824778177679360139),(2042,14020088509750865256508),(2043,698140964632444992),(2044,16308748318),(2045,12986944725439192760335),(2046,1121528813870096557),(2047,1044962122311065646),(2048,1966187),(2049,9187527987483609186358),(2050,104576695600647841765384221),(2051,1884207),(2052,1876182),(2053,15703998511),(2054,10201391128),(2055,871585959134110364018242494496),(2056,1917102),(2057,309519770017737215563647942678),(2058,1139534415279677597),(2059,1966127),(2060,1966254),(2061,128653061644312),(2062,15704719384),(2063,12618662935181008764995),(2064,10200932376),(2065,1040432130646196270),(2066,8929061901822569209991),(2067,1139543210835968173),(2068,9150404794861318774800),(2069,1044962122311319761),(2070,1008927826593251472),(2071,9298239962829606625341),(2072,8855419025868774957083),(2073,8670996634326321684648),(2074,12482723887),(2075,596758430023418982762189094944),(2076,981870485908709403),(2077,8855279415932480438384),(2078,1121528813870317752),(2079,8043744286519219970071),(2080,136351656296505),(2081,66498483964537087903039633),(2082,66196547657538609962229900),(2083,1085494517749383337),(2084,702640713217089569),(2085,62870636662092568835793031),(2086,113643491624268673533354039),(2087,8154420235271450837128),(2088,6973711525362110013470),(2089,1080925489729904671),(2090,1080987066475348001),(2091,1116992768381034553),(2092,74960116241692341310070841),(2093,810742502202245148),(2094,1080962878159519856),(2095,11806208973589243486237),(2096,111829881506892948957519927),(2097,9298244509318241558704),(2098,9298212975316300472413),(2099,1945623766286172220),(2100,15435563055),(2101,1966267),(2102,1035951070201561121),(2103,101716571005067),(2104,72544219934816898037104779),(2105,1026919682966642856),(2106,16107659376),(2107,9298140900131283918875),(2108,8855405529915917942896),(2109,1080947480969617441),(2110,123155906756641),(2111,711652310518341665),(2112,8043613682685285965914),(2113,1116976276981882958),(2114,9150422813660022513722),(2115,106394622395774242019573792),(2116,9298275989428407902297),(2117,9298275991627162722397),(2118,534854175943384603354314457224),(2119,9298212941231439978587),(2120,871585958027008451779867836448),(2121,1116994974383554617),(2122,1013406134097363089),(2123,8855139800492855271457),(2124,8929075414271926919334),(2125,86447125146319662665621518),(2127,74961665925842512922214550),(2128,8855419042361449373723),(2129,8043618171432042995739),(2130,12654984380961251581974),(2131,284752808613717738307371589657),(2132,12617969311018599497743),(2133,1040455771018895529),(2134,599235825318070393513273925687),(2135,9187573055923462529205),(2136,12617964804669589348383),(2137,7896044216647773003834),(2138,986376289995858059),(2139,8523224525001301680266),(2140,824246703410520199),(2141,986388934446801043),(2142,130304208887976),(2143,623968930305139101836910133274),(2144,86871888756769),(2145,1950091627960090650),(2146,11585046203638290464813),(2147,67705712670180088998838368),(2148,614090803336724207551904940176),(2149,16107405340),(2150,8043618171438351753274),(2151,8301994203254759858316),(2152,6862891440529069260833),(2153,93469629595694),(2154,1013430875927601309),(2155,72846193360509896332935321),(2156,8892357587952800628889),(2157,846820508149126327687409426454),(2158,48060446713487482973331513),(2159,69823878815973622005727400),(2160,8486484144393913065499),(2161,1135030259721445407),(2162,2398324453952106733582),(2163,1058448728514699406),(2164,15436873824),(2165,2398324455051618361358),(2166,119860794843279),(2167,1026944424528289937),(2168,129205167022126),(2169,8486484127351483146333),(2171,1008908581313396769),(2172,86871619936289),(2173,6457076578413041164321),(2174,8892357563211104788655),(2175,66497856833785376934101137),(2176,824246153520504977),(2177,7932924206644854997131),(2178,596756014607177867081553363110),(2179,9150422813657874776121),(2180,8929174493463661822102),(2181,981886983951990811),(2182,71032878224385271357874344),(2183,64986551913254707258335368),(2184,8043618172539877081231),(2185,7748470262960195641433),(2186,86871284777103),(2187,1116992773749678110),(2188,56825306493165181198278796),(2189,5829828728713110102049),(2190,1117024661197946937),(2191,626470506219350394582536347824),(2192,824246153520562329),(2193,15705358510),(2194,203417369329699),(2195,96718677800160054364004384),(2196,15436824666),(2197,37781330205429360616488985),(2198,1917158),(2199,1085463728873414795),(2200,564565645203929936007949082760),(2201,1884347),(2202,1135026959375114318),(2203,64987511238522682488291475),(2204,16242229362),(2205,36558191914900458220800452084559372427),(2206,824246153520488583),(2207,1040432130981806131),(2208,111834013960417611940257874),(2209,8276094665860160089353458796740640),(2210,64475265903537215234865257122017591328),(2211,262473513392673069347169959946),(2212,52174349017582079009859655311515041832),(2213,9150296712868308394014),(2214,9298212976973085073594),(2215,8929012349031186292850),(2216,128654941454504),(2217,819742003264143393),(2218,9335065932722649415713),(2219,1139534415615557660),(2220,8855148809891133005857),(2221,1013410532143874201),(2222,9335169459979681013789),(2223,9150593946049359388705),(2224,1121528813870227632),(2225,1008892088638775320),(2226,8264843959344669401113),(2227,8412728729038446862481),(2228,48362899556348220757033024),(2229,1080950781652107297),(2230,1085458779393343534),(2231,12765556771658043711519),(2232,104576326557677776622018591),(2233,12618117935304398225478),(2234,309512515282083774287235506198),(2235,5801393134317497642352485331558432),(2236,10469908508),(2238,10469859356),(2239,12986944727638216368160),(2240,1080982672254353543),(2241,8929061901823173140615),(2242,9150643526327190954077),(2247,788217906391654539),(2248,16241877106),(2250,623994626214584597785366323367),(2253,11437526291493953937430)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2479382 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3d32151c2a317ed 0x158c740431d863a 0x1af434089348973 0xc745068be90bd2) (w 0x1dbe4ec802b13f6 0x8c41ad850511d1 0x25fc00e89eb1332 0x28c40f7872b0e52)) (q (w 0x133c43c89c50176 0x27645d1876f0bd6 0x24d401589fb141a 0x214c3df851286b7) (w 0x19b44b1866f0ea6 0xc0c876827f184a 0xfbc2f9807100da 0x25fc00e872f032e))) (q (q (w 0x142c46185312322 0x34942168a2f1b16 0x173c7dc8d2f13d6 0x7bc506835b0b6e) (w 0x2764767802b13f6 0x3d3405d8a31063a 0x8c438e801c8177 0x6240fd802b13f6)) (q (w 0x25fc0f782ad01b6 0x2fbc2618ca8863b 0x7e47ee80e51b16 0x453c70a81a50cc6) (w 0x147450680a70156 0x23a4118918f1e9a 0x25fc39489eb14e2 0x2ec0f789630e56)))) (q (q (q (w 0xd6e767802b13f6 0x9cc1ad831d0615 0x1e7c538838511d2 0xe8420687b51476) (w 0x27ac4e6889f0252 0x258c38e87290802 0xac4fd81ef141a 0x25fc7a680bb1d9e)) (q (w 0xc764cc83e10e56 0xffc4e68ffd17e5 0x1c7484c8f7d0802 0x3b3c506831d04fe) (w 0x1cac01589fb1e9a 0x19b43948472863b 0x1ae435e861f0986 0x45c5888f088803))) (q (q (w 0x426c1c28739229e 0x1edc51d879f1096 0x1a04856840d0f6a 0x2244b184010cde) (w 0xc0c183827304fe 0x28c41f780bb03de 0x744cc88c312fe 0x27ec7a6872b0e3a)) (q (w 0x1e5a00ececf0056 0x28c400e8071032e 0x1cac4bf81ef0e3a 0x11c06d401d9186) (w 0x1ca44f58f09032e 0x1dac425871d1462 0x21e459a840f0f6e 0x7418683271332))))) (q (q (q (q (w 0x7bc76782ef1186 0x1cac4bf8f4d0d4a 0x14c23e8792803b 0x2b046bd859105a6) (w 0x433a239cd370f6a 0x166c69084270106 0x36c679918f08e6 0x28344e686a505de)) (q (w 0xc9c190802b13f6 0x266469b87b51476 0x36e0f7830d1d9e 0x453c17f814d06b5) (w 0x67c47481fb03f2 0x1ed451d80db0312 0x7bc18689991a6e 0xc744bf864f0176))) (q (q (w 0x1c74518872b003a 0x1ca44f58ecf1e9a 0x3ee455c8d8a81b7 0x1b4200830286b7) (w 0x3d440c482bb0d06 0x109c28a84cf03b6 0xd6c69085f10bde 0x27ec7a68ecf141a)) (q (w 0x36c00e831d0056 0x28c452289ea80db 0x25fc0f7871d0e52 0x23a409189990e56) (w 0x227c05d806d0462 0x3d34506801d139a 0xc0a05dc02b13f6 0x7bc03882a91ce2)))) (q (q (q (w 0x8c447489cd113e 0xc3438e8a3107d2 0x28347678f4d0176 0x1b44cc872b12fe) (w 0xb4401589fb003a 0x74036823111d2 0xac4fd872b12fe 0x18e481587f0803b)) (q (w 0x44e400e89348057 0x1b602e8ff6803b 0x75c89d8bd10489 0xecc7be837102ba) (w 0x3c94578827f1322 0x1c602a80a11c0e 0x1c47018321139d 0x2c5442586e5115e))) (q (q (w 0x67c0f587730f56 0x1c74394899d1316 0x234c4c38723003a 0x1cac4b48e0711fa) (w 0x2247928e19022e 0x2cb4036827f0606 0xc9c4e7407195e2 0x5344c380ad0177)) (q (w 0x2cb418180710016 0xe52038caf104fe 0xb0413f8be50e46 0x2ec432407180e2) (w 0x219410581e88177 0x265c29283270956 0x20e434a877b15ce 0x266c2a5870d1086)))))) (q (q (q (q (q (w 0x26243178f35130e 0x18ac31688d31116 0x6c0a38e3d1c3e 0x1472f802302a6) (w 0x3c9408b839700e2 0x1c6395827f15e2 0x341c47e839517e9 0x386206dc72b04fe)) (q (w 0x3a941e48c970cd6 0x1c4395827f068a 0x57406d41ef82c6 0x9fc0f181ef1a0e) (w 0x36e38181630e56 0x110422886bb139d 0x38644c386651656 0xf2464b8c91054e))) (q (q (w 0x30046d88ddb06ce 0x1c0c06d88d31a2a 0x58c395807104fe 0x57687e8afc81b7) (w 0xee470182bb0606 0x9fc4c883451d4a 0x36c4cd872b00e2 0xd547148afc83df)) (q (w 0x9fc06d899b03de 0x57206dc72b00e2 0x24bc0388991068a 0x1dec1008cfc82bb) (w 0x1b1c457883103ae 0x26742fa86dd1ae6 0x1b402a88651336 0x1c744c38e150112)))) (q (q (q (w 0x234c59683271c52 0x45c0a182c120e2 0x954135836906d6 0x38040ae83551a0e) (w 0x1c4199896904fe 0x36c4459183003a 0x40ca036c92f0e56 0x31341818367076e)) (q (w 0x264406d888b00da 0x1b6497807104fe 0x3bc74180f70a69 0x9ac1908ea506aa) (w 0x184359866c81b7 0x21341a2826320e2 0x26443fd8b2901b6 0x1c8c700807104fe))) (q (q (w 0x3d2a06dcb2d0e56 0x266c4ce81e90dba 0x38a438e88650416 0x52c83880a11116) (w 0x3c6446981171b62 0xd141b38e0d1a0e 0xccc13f8991109a 0x1cac391801d00e2)) (q (w 0xc8457e40ef8112 0x2cb406d85f501de 0x36e39587231c02 0x41cc1a28b9f1a0d) (w 0x264470080db0582 0x1c8c038872b04fe 0x21343358c9681b7 0x313418183670576))))) (q (q (q (q (w 0x1c4391806d01b6 0x1b6497827f1322 0x82c67e4071957e 0x98409e8bf281b7) (w 0xd1c87e40ef8592 0x29da0aecf25189a 0x7be352869700e2 0x223c122c6951139)) (q (w 0xaee3958888854f 0x1a6c44d888b07d2 0x403444c42d1911e 0x222469b888a863b) (w 0x1c1c42187bf0e56 0x7438e88a30dba 0x14f45d182010e46 0x59c31785631142))) (q (q (w 0x2fa434086bd061a 0xd1644b855b180e 0x20ec42582d10f61 0x1ac00e86dd0e0e) (w 0x166c5678bf91146 0x14f40b3862f068a 0x228444b8be90ac2 0x59e44782450ac6)) (q (w 0x1d0a122c7250039 0x406a168c3e10db6 0x222a0b3c88f02ce 0xd1610087bf186e) (w 0x342a1aacad300d5 0x14c428583550b6e 0xc3452043558bd6 0xdaa200c6bf06d7)))) (q (q (q (w 0x31346ea436b8402 0x293c3848513872e 0x1ccc351884f0006 0x18bc1b586bd0cde) (w 0x34bc45086dd0802 0x21fc449806b003a 0xd5421d8d8b17f2 0x17ac2f9859b0402)) (q (w 0xc7444788a3112e 0x144c757435582ce 0x16a410086dd1116 0xc74450801d06d6) (w 0x1a8c442436b9146 0x3c921b5c88f06d6 0x375461584018666 0x22240cf8505072e))) (q (q (w 0x226c35180030e56 0x222c44080950d36 0x8041b5887f0462 0x133c42b831d111e) (w 0x31521b5c8a306aa 0x1dec0388f1f043a 0x3b943558853110e 0x226c35182bb022e)) (q (w 0x142c43f85350d36 0x22841b58ba30b82 0x301c0b3831d111e 0xd542678857112e) (w 0x419a1b5c8a3003a 0xd162d483451e6e 0x222c44085050575 0x223c1a2887f0462))))))) (q (q (q (q (q (q (w 0x228c1aa84cf10ae 0x406c0b385ef0402 0x327c69783970db6 0x223c44b836b207a) (w 0x395215dc167063a 0xe2c65e86cf1e46 0x327c6ef8c9506e6 0xd1629a8639207a)) (q (w 0xaec44987292039 0xaec391901c8577 0x1a6c38e889a8577 0x226a15dc88f0576) (w 0xaec44e872b0d22 0xdae7af8bf886ab 0x17ba15dc2bb054d 0xfac1e8438b8b8e))) (q (q (w 0xdae1b5806a8a0b 0xcf43d387571f85 0x173e38e901c8a27 0xa9a30fd0211109) (w 0x3b44418e5f064e 0x463c7d080a703fa 0x385c00e47258c3e 0x69c0d282528ea7)) (q (w 0x1e3e0d288828edf 0x2be23c9c5a114d9 0x458a3cbc59d0b3e 0xdfc44a907f0e4a) (w 0x4443e847258402 0x372c17883cc8f33 0x1c9444542f1867a 0x208e3948ddc8ffb)))) (q (q (q (w 0x21ea428c8ef10c1 0x31444dc48799f0a 0x504089487f91ae 0x227409489608227) (w 0x224c2a589ec910b 0x227e292852709ba 0x27e44428a6f1d09 0x17046038fd89187)) (q (w 0x3f9c47f8ba291c7 0x3f9c56790d691d3 0x1c9c00e48ef9d52 0x23fe09082ba8e4f) (w 0x14d248fc6850e85 0x1c6c00e46d18da2 0x24be7d486268e37 0x1e2247fc8ff1905))) (q (q (w 0x1cac41a49358376 0x4ac3a786ec927f 0x258e3918abe9293 0x25344bfc6ab1335) (w 0x1a8c19380710fe2 0x26744c38b47167e 0x43644c584cf1dbe 0x80c86087c10402)) (q (w 0x7457e88af0fc6 0x45e48ac496392c6 0x261a4c4cafd040e 0x26247f747d78fae) (w 0x3aa406f85869313 0x1af41938faa9333 0x161c5c78c3f0932 0x80c3e08ff9040e))))) (q (q (q (q (w 0x43043f18989099e 0x1af41938b3e935f 0x161c2f98c3f0932 0x1f044c48201099e) (w 0x26bc3f182032182 0x2b9c85489428f83 0x4d440487ff0ef6 0x1b60368b469313)) (q (w 0x1f1658a884b0f89 0x27244db82fb12d9 0x1c947d649af8d46 0x258c4b449c58252) (w 0x216c106885692c7 0x88c108888090af 0x129c572485790ae 0x27ae26e8ac893b3))) (q (q (w 0xf3a4fdc071168d 0xaba505c19f07d2 0xe648a44a0d8e3a 0x30f250dc293067a) (w 0x29740f484ab094a 0x3bc2511c1230a8e 0x2aec67e4a298642 0x1c8c00e4a2f8976)) (q (w 0x28c658683d28e47 0x72520ce9311d5 0xd1c00e44ed89da 0x1bce379801c868f) (w 0x1bea2fcc5f90039 0x1b0437e46fb8d82 0x1bfe36086fe8dfb 0x722fbc6c10bed)))) (q (q (q (w 0x1b041a946d78dae 0x13e636084f886a7 0x13da274c4e90039 0x13c400e44f78d82) (w 0x1cbe360872e89e3 0x721abc6c106ad 0x1b042fe434f869e 0x29163608bbc8bfb)) (q (w 0x342a536c6c11811 0x314c00e4a778d82 0x2aee66b801c9557 0x3492569c6c11a5d) (w 0x1b0468a4ae58d82 0x2c3e3608d3a961b 0xa1a588c6c119d5 0x1b0468342878d82))) (q (q (w 0x2cd63608b429657 0x31225a1c6c11ba1 0x1b042954b698d82 0x2e7e3608f048a57) (w 0x3b425dac6c11df1 0x1b047984bbd8d82 0x1f863f0801c978b 0x725fbc6c11dd9)) (q (w 0x1b0480f4c0999a2 0x12163608484984b 0x442253ac6c114e9 0x1b047624c2b8d82) (w 0xace36082b2987b 0x7259cc6c11671 0xd4400e406b80d6 0x29a6534801c86a3)))))) (q (q (q (q (q (w 0x323a5e4c6c11791 0x1b048124c498d82 0xe6e360839a989f 0x13ca628c6c11c01) (w 0x1b046c644f38d82 0x31563608d9098a7 0x7262cc6c11e05 0x1b046a94c83a15e)) (q (w 0xe263608388991f 0x2f1a3f2c7e50039 0x46400e4bc78d82 0x32463608dfe8233) (w 0x3ab2649c6c11d21 0x1b048c14c958d82 0x332e3608e7a992f 0xe522ebc5d70039))) (q (q (w 0x3b2c00e43958d82 0x2f463608bd099a3 0x720aec15d0039 0x1b04411436b86d6) (w 0x763e0801c8d83 0x161a3e0d02910c9 0xb342074823a2ce 0x33ae485897c99af)) (q (w 0x1b340a5856b0da1 0x892366c3bb15ea 0x946d74225844e 0x2ac0aa80071c9a) (w 0x10ac7858f008da3 0x1a6c481442b89f2 0x6d439581f299e7 0x33ca67fc1b90da2)))) (q (q (q (w 0x1cac4074cf38da2 0x452679c6d119e6 0x5d428a81d306ea 0x24fa07cc53501f2) (w 0x91c1d085631a2e 0x14f44ca82011136 0x24fc1d18d16822b 0x80429e81150ad6)) (q (w 0x1ae40494115932a 0xc0c08a8d991d6e 0xdf479d82e305d6 0x53c0ff80a71b86) (w 0xf84513872719fe 0x456395872107b2 0x91a0bac3a31c49 0x1c5457a87170972))) (q (q (w 0xdbc0ba8a250ea2 0x80484788bf022a 0x1cb44f381ff014e 0x13ac59a8a27132a) (w 0x53c6e183d501f2 0x17dc691872119fe 0x3e61ec87270e56 0x3e41fb83f91e75)) (q (w 0x1c9c39585f71a46 0x1cac679912d07b2 0x134c07b8bea81f3 0xc0454486bf07be) (w 0x7fc0538e5b196a 0x17dc6898cff029e 0x27da08ac7270e56 0x2cec5938231201e))))) (q (q (q (q (w 0x21043df8ab3081a 0xe8c36e87091086 0x26540538201127e 0x4543178639144e) (w 0x281407c912d0126 0x1cb4393872b0e42 0x53c0ff8dc306fa 0x44b207cccff19e6)) (q (w 0x193c0e9c0930c72 0x415c5e4870886eb 0x403c2e944b9930e 0x103424d8b270462) (w 0x210c42087bf1566 0x24fc1d1869b0972 0x370c100862f06ea 0x1cb432781ff014e))) (q (q (w 0x53c58187210e4e 0x418a1baccff06fa 0x44b43138115196a 0x33fc0a781ff0126) (w 0x26f439385f70e42 0x1a6c1ba837d0c9e 0x14d42758a6c822b 0x33cc08a80f886eb)) (q (w 0x2bd671d88f4822b 0x44ca59ac72b1ab9 0x2bd40a78b350cf6 0x407208ac6d1022a) (w 0x51408b8abf15be 0x1cac3c482011616 0x9cc5a6830d19fe 0x45405482bd0616)))) (q (q (q (w 0x1f9c5ea89608cf7 0x16843db84131096 0x25544b38957081e 0x51433d894d12be) (w 0x1c9c3c482011616 0xaf40548d930e56 0x33fc88187210da2 0x4545a6830d0e5a)) (q (w 0x2f548018ca48827 0x1edc4b2884b0ac6 0x22ac2078ced0b52 0x25344af895512ce) (w 0x19ec56f8abe8cf7 0x45c209843906aa 0x1e241008b0b028a 0x1c84393872b1782))) (q (q (w 0x18445a6830d0e5a 0x1b4467f91031b26 0x2a415e830b04e6 0x440c59a4355822a) (w 0x1882209c11519fe 0x2b7c542889b0ea2 0xe1c3cf87b5157e 0xccc62a83670826)) (q (w 0xd541f083df1bfa 0x364c185830d04e6 0x804393872b169a 0x440c3c48117028a) (w 0x2c15e80a91616 0x4563688cff022a 0xd560cb85a912a5 0xc7e191831f0019)))))))) (q (q (q (q (q (q (q (w 0x222c2f086dd0e45 0x339a191c99b131a 0xa4313802d008a 0x2a2418682ff0172) (w 0x222c19186391a52 0x1b9425688af16da 0x1f6456088551096 0x20044cb875d0eae)) (q (w 0x12ec34a88090ffe 0x23ec4c7898d0bb6 0x2f9c0448991130e 0x7fc053886503f2) (w 0x14d429e853b085e 0x4544b48723067a 0x158c4bf88ae8053 0x14d439180290462))) (q (q (w 0x7e408a8969133a 0xb661488368053 0x266c64f85291a9d 0x1b2c3a386db0bea) (w 0x1a5442a89970d92 0x263425d85dd0ffe 0xcf401688af0462 0x219401484d709e2)) (q (w 0x7fc0fc80a717ce 0x261c08a8969133a 0x30cc1b2898c8053 0x14f43d7899b1566) (w 0xcf429a88370d56 0x69439180f5115e 0x2674394898b0052 0xa6746811512d2)))) (q (q (q (w 0xa8c0bd80c9007d 0xc24013862b08ba 0xa0421f894703fa 0x3a3401488fd1c0e) (w 0x265c6518750804f 0x266c34a83971092 0x20dc3558bb70f52 0x262c4578be707de)) (q (w 0x6240dd81a7130e 0xcf40548b0903fa 0x262a014c11512d2 0x22bc41b803f8e52) (w 0x11608a8969133a 0x2f9c2ee84bb130d 0x21944c687291316 0x26740228f750462))) (q (q (w 0x62436c88ae808b 0x1eac0228789231e 0xe1c3d287a11566 0x267419e8029022e) (w 0x3004139811512d2 0x9e55f8723004e 0xa600280a91b2d 0x2c22022c027168d)) (q (w 0x159415d40c9834e 0x22bc10f8535042e 0x381c4328e3101ea 0x8040fc81fd014e) (w 0x85c05d898682f7 0x1e2462d888b115e 0x5ec7468145231e 0x458a022c0450402))))) (q (q (q (q (w 0xdac27e40bb8576 0x42fc066833d1cba 0x6245e0830d007a 0x15c0318c5b1ca6) (w 0x22e405390b51f42 0xe8411388bb1016 0x434405d82191b6e 0x5140a78201022a)) (q (w 0x249400840bb82aa 0x2ec8c78dc50446 0x2ee100814f02aa 0x243c19889cd1105) (w 0x98412f8cf10446 0x1dbc71990fb0386 0x2a405382011c62 0x24e4719417b8156))) (q (q (w 0xaec2b2853501ea 0x2ac0bd821f1b6e 0x7e40fe80a70152 0xcc205dc2010176) (w 0x7146fc8bf91e4e 0x38340e1826104be 0x7e421d853501ea 0x358c2b280a90156)) (q (w 0x29fc15d8d03046a 0x1f9c4be417b822a 0x103c206831b2126 0x16bc70888090f7e) (w 0x25cc4c1886312da 0x346c4f08a1a8387 0x29a426b84ef2002 0xe5c2b58535207a)))) (q (q (q (w 0x1a6c50d87228547 0xa8c82b8a0f106a 0x1d5c560840d0746 0xa8e40487ff0f7e) (w 0x176c1868d751011 0x15ac444432395aa 0x14f447883a12126 0x135c66e888887df)) (q (w 0x104e4788ac30742 0x51466d81c303f9 0x11fc3ca41c3822a 0x7345ea8e6b0092) (w 0x1dac4258ab30b22 0x1ed43db87bd1582 0x1f9c67b8eaf12fa 0x222484283a10aaa))) (q (q (w 0x25c41f784130386 0x2ec4b98983115a 0x2d9408a80451666 0x70e1a08bae8093) (w 0xd0619e8bb707ce 0x77c07e8d4f1189 0x1c0438d8fb90bee 0x36ec16080590126)) (q (w 0x14f4296816901f6 0x3ee18381ff1c6e 0x14c46a783c50855 0xdec08681c281fb) (w 0x2a241e2873b085a 0x14bc75b83450d72 0x17dc7608c4b01fa 0x1c0438d835715ca)))))) (q (q (q (q (q (w 0x36ec16082b90126 0x34d445383e101f6 0x1d9c3da8307081a 0x2b7c3d2879f061a) (w 0x4540ff8091070a 0x9cc71b83a102c6 0x24671b8ea704f2 0x3ee71b8b0904a1)) (q (w 0x2efc4c086dd14a5 0x1c040e986b50d66 0x300475186270126 0x222436e8b8a81fb) (w 0x1c0432a8d351302 0x10e416085d30126 0x10341868b33060e 0x1e7c3da88390822))) (q (q (w 0x2a407e8273070a 0x4545848117028a 0x12d47cc40fd8176 0x33b44be897b1302) (w 0x12445686950d36 0x25dc4b6898312e2 0x9cc3da879f1b96 0xc2c5e0830d081a)) (q (w 0x69c0318c5b1666 0x2ec07e81890376 0x3f61be80a9022a 0x25b40e1c71d1221) (w 0x10443da879f1b96 0x3354048901c83a7 0x2c2416081450e3e 0x74c1868c5b060e)))) (q (q (q (w 0xdf4054800b022a 0xd02048c27301fa 0x5140c490d10e3a 0x8040fe81fb231e) (w 0x3f405481150122 0x1e7c799409184e6 0x104466a80fd8f6a 0x1e245848201022e)) (q (w 0x3a8c185830d00c6 0x2a408a80911802 0x316c5998cc68123 0x40f415341d3834e) (w 0xdf40a2852d1baa 0x19b40494345872e 0xa9c66d833105ce 0x1c7454b883485cf))) (q (q (w 0x1247e681d287df 0x44bc12383ef1666 0x18c62d820105ce 0x5ec0c481bb00ca) (w 0xd140ff81fd0192 0x369c1cb83a30742 0xdf405480910c4a 0x51479c4049822a)) (q (w 0x220c0248639113a 0x53c59483a11baa 0x2efa024c157028a 0x203c38e89290176) (w 0x24447c89030d36 0x53c08b8b290092 0x247c2164049822a 0x246671810d06f2))))) (q (q (q (q (w 0xe520bdc0631fe5 0x13cc63e41d384fe 0x166421384f6848f 0x199c38f859716fa) (w 0xb9e031800b05c2 0x257a1a2c6672259 0x17dc58491030092 0xd64098894886f3)) (q (w 0x9cc62583871506 0xf1c5b3867f1b42 0x1ebc3d687790f46 0xcf434a809307a6) (w 0xd1430882ad0c1a 0x2c4e089171356 0xb14398805f0082 0x199c390897b05c2))) (q (q (w 0x1acc6a08efc870f 0xc24595852d217a 0x9fc3fd8c651672 0xb1402f800b0bee) (w 0x257a1f7c66705c2 0x23940cf83ef070e 0xb14031834506f2 0x199c390897b05c2)) (q (w 0x25ec0cf83868827 0xd1420981d312be 0x199c1708721058a 0x5b40b9837a870f) (w 0x23943c48b091bb2 0x38541ab8c4b070e 0x17dc306841303a6 0x18c0058005068a)))) (q (q (q (w 0x1c84162873b0e82 0x279c4ca866705c2 0xaf4808416d8cce 0x199c0b6872f070f) (w 0x9fc5f281d282db 0x10ae08381de8827 0x26541d18b7f1676 0x42f472b86dd04a6)) (q (w 0x18bc31e86b3144a 0x17dc33786271bbe 0x1a2c2cb83d907ba 0x1c845be849d144e) (w 0xb241ed841312be 0xd140b682e1058e 0x2e4c384443f8cce 0x423c399884f149e))) (q (q (w 0x289431786dd0856 0x94432a8e09217a 0x10fc17e82790502 0x289c24e841312be) (w 0xf6c2cb8b7d0d16 0xb1c39083dd07b2 0x19bc4f3816d0592 0x5b6333834505c2)) (q (w 0x20d444d856b1891 0xf1c3da87471ece 0xf3447287ad0f52 0xcf44ca83e906f2) (w 0x16641f784d712be 0x1a2c513806305ce 0xb24162897b0b2e 0xab40b6872d0e3e))))))) (q (q (q (q (q (q (w 0xd1403382e10cce 0x377c17e865482db 0x2dfc1f48cd486f3 0x11fe34d9040887f) (w 0x10fa25ad1950c4d 0x1c0441a86dd08fe 0xde425a862f157e 0x1cbc34582e707de)) (q (w 0xd142fb80670cde 0x199c17082c502da 0xb9e6c1816c80cf 0xfbe75d86b30c4d) (w 0xd0221fc10d03bd 0x1a6c4a890572072 0x344c5cc80968683 0x77c0848091111e))) (q (q (w 0x1a6c1a08951138e 0x18c0b682e70bfe 0x1cfc3a0871f00b2 0x312c13f827300ce) (w 0xb1430685f707de 0x2c1a2866705c2 0x327c694902a80b3 0xbf402c86390fe2)) (q (w 0x17dc306868507de 0x199c17082c5068a 0x199c04980670e76 0x17fc1a08abe80b3) (w 0x34ac4358d288123 0xdc40bd80910e26 0x1cec39f871f02da 0x2c3068c4b04e6)))) (q (q (q (w 0x17dc1a287fb0c4e 0x199c17082c50e82 0xb9e03380590c5e 0x4340498e2d223d) (w 0xb9c38a837b0122 0xd5c13982fd1896 0x18bc3fd86250c4e 0x1c7c3a0873b00b2)) (q (w 0xb8430682c500ce 0x5b41a286670bee 0x16633383870016 0x1b74820849b16fd) (w 0x1c0434d8835157e 0x104c1bc816d0cde 0x94c215862f07b6 0x18f485e86b31cae))) (q (q (w 0xd142fb82c7096a 0x165c5be849d0d16 0xb241ee83d90e42 0x166170866700b2) (w 0x26544c385e7115d 0x16a48be908e80cf 0x8040fd801c8123 0x1ce442987bf081a)) (q (w 0x33540338b330122 0xdbc2cb837102f6 0xb1438d8e6f217a 0xb84164806300be) (w 0xab433380590e4e 0x199c38d87010cde 0x914333858100b2 0xd1c734405f80b2))))) (q (q (q (q (w 0x361c0ae90bd1d7a 0x1c9c16282c90c1a 0xb84333871b0d16 0x914333858080cf) (w 0xfa455f410d80b2 0x174c2d0873902db 0x1c04386853d0bd6 0x165c337862f19aa)) (q (w 0x1c6c5be84950e4e 0x43402c866705c2 0x261a0bdc8491072 0x3de434d89c9150e) (w 0x382418682c799aa 0x1a2c39387b502f6 0x16417086670e36 0x31d42c483d082f7))) (q (q (w 0xb9e1868abf07d2 0x2c24885816d07a1 0xab41398385022e 0x19820b6ccd500c6) (w 0x5b475d83ef05ce 0xb24156866f0d36 0x914170868b058a 0x1c6c380872719aa)) (q (w 0x3ca20b6c66700b2 0x423c0cf89f717de 0xfa463a83d10b42 0x19bc306830d157e) (w 0x2df424a8421055a 0x1c043938cd505c2 0xb9e33380590e36 0x2cc40cf867107a1)))) (q (q (q (w 0x9cc1c281171612 0x1c040b682e71d46 0x1ea440d8d5d19aa 0xb14156817b0f3e) (w 0xb8433382c900c6 0x17c03387270e36 0x199c896810d00b2 0xe8c4ed904080bf)) (q (w 0xe5c03386671aba 0x199c41a805900be 0x320c2fd811880bf 0x206c0b682e680cf) (w 0xb1c3da879f0f52 0x19543a8830d072e 0x42f40338d5d0de6 0x2df424a82c50c8a))) (q (q (w 0x1c6c170868b00be 0x199c02c8727048a 0x9142c08667225a 0x77202cc66700b2) (w 0x1f1a02fc959038e 0x1d0a086c71d0e42 0x89c39241199472 0x5ee5bb90c682db)) (q (w 0x3dd470d8de71f65 0xb162e18a9c838f 0x2182163c2191299 0x16c439a42c99dbe) (w 0x32fa170c6dd0f62 0xd0621682e7892e 0x14546ec88b51951 0x7e41a084270ab6)))))) (q (q (q (q (q (w 0x16e486a85f10872 0x257a1a2c2310356 0x146c37e43478e56 0x14cc075908c86af) (w 0x16fc228845b1562 0x51451c9015159e 0xb1e16388aa81d7 0x88410e82c912ad)) (q (w 0x379a164c94d12b6 0xdc60fb80cd00e6 0x3b7c1c3cba11299 0x1a246ad441392b6) (w 0x12d6085849d92a2 0x71e10081c70825 0x71e0e382c91155 0xb1e0e382c7110d))) (q (q (w 0x89c4ab80171f8d 0xb1c0e38887129a 0xb1e106894c838f 0x4052164c1c722a5) (w 0x25341148957002e 0x35fc0e388610592 0x356a0e3c1c710c2 0x254400b85f3099e)) (q (w 0x255c10e88610402 0xb26455894d0442 0x104e61f8fd70bd9 0xe1a1b8c371070d) (w 0xe1e100817f1bce 0x104c1c381cf06e1 0x256c066807f00e6 0x379a1b8c2c90402)))) (q (q (q (w 0x28e44a68ba10fa2 0x8044ad818702fe 0xdc47d784b50592 0x23d21b8c2c912b6) (w 0x23d21c3c09f0146 0x5c0c344138036 0x2846b244b58402 0x40c4a8801b11ea)) (q (w 0xdc61b882c9096a 0x8041b880170309 0x334344832e86e3 0xdbc33c432f8196) (w 0x7d447a44b5853e 0x379c0c08103039e 0xb2403980170402 0x7d64e68d58839f))) (q (q (w 0x256c4a681cf1742 0x104c06541cf8592 0x19e41ff829f0362 0x7640f080ed06de) (w 0x256c26085c116de 0x71e16481c70402 0x379a209c2e307fd 0xb240e38ba11eea)) (q (w 0x71e1b88171039e 0x44645b784b501a5 0x2e8407684c11cba 0x8044ad8de711ea) (w 0x25340e381710592 0x359a25ac371039e 0x12d600d84b50142 0x463c88c82e3065d))))) (q (q (q (q (w 0x2e846f381411ac2 0x12d406580cd1cba 0x256c0b8894d038e 0x73c1b882c90402) (w 0x256c24e80cc82e3 0x5c40c0810b039e 0x71e16480170402 0x39741e1829f01a5)) (q (w 0x71c1c38ba10982 0x3ed40e7837112b6 0x5c40c081030216 0x253416480170402) (w 0x2e840538d6682e3 0x5c2f641c7929a 0x256c05f81c71b16 0x5c401b82c90402))) (q (q (w 0x256c7d782c8817f 0x2e846b081fa838f 0xc41648201129a 0x2fe0e380bf02e2) (w 0x253411481f512ad 0x2fc43082c912b6 0x5c66be8860817f 0x71e05f82c7110d)) (q (w 0x71c467831102e1 0x2fc44382c912b6 0x160c4ab4171802e 0x2fe05f888702e2) (w 0x5c0b8c23d1f6d 0x2fc65d41c792b6 0x17046038d58839f 0x8c44ad85ef0be6)))) (q (q (q (w 0x34d44b341f5802e 0x2fc81e8c7b072e 0xb1c0e78aac858f 0x1e1c4aa42c7929a) (w 0x28ec67e8a7b022e 0x39d44a582c70f6a 0x5c05f8bd10e56 0x218434d895f1af2)) (q (w 0x7d446781c710a2 0x254434a8961139a 0xb1c6d142c992b6 0x257c6bc80171cea) (w 0x1a544b089cd0d36 0x3a2452b42c792b6 0x171c2dc8ad312aa 0x33f451d87b5058e))) (q (q (w 0x221c16484e316e6 0x5c05f895b139a 0x71c42888611af2 0x233c4a8869512c2) (w 0x1f8433c42c783ea 0x257c49587e506a2 0x1a7c34d86a312ba 0x35641638951002e)) (q (w 0x29ec0e388508593 0x252c0fa88cf017e 0x7d61638244838f 0x2552188c9cd1ab5) (w 0xc420e3c1c703ea 0x1ed40e7895112b6 0x252c16481c71476 0x259c163871a838f))))))))) (q (q (q (q (q (q (q (q (w 0x15942f741c7838e 0x1a6c1a341cf8476 0x11c20e3c951038e 0x1aea0fac5810b46) (w 0x4102164c4cd0652 0x241a188c0030d46 0x2de4799432f8d46 0x45c2c08cd51b92)) (q (w 0x9ac1e184e30306 0x272a1a3c26506fa 0x1e7c3f6883919b2 0x3a3c4e28f330f4a) (w 0x138c100834721ee 0x315c41e435186fa 0x1c7c1a843718d0e 0xd46100826d1fce))) (q (q (w 0x7ec52c8fdd1e85 0x29f4001874303a2 0xca419082e3043e 0xdf421186fd107a) (w 0x804343826504d6 0x87c26387ce83a3 0x9ac37e842d0806 0x23121c3c68704da)) (q (w 0x404224ec99b22ba 0x87c3f184b59efe 0x146428d8f9f0806 0x1a1c1a881d1070e) (w 0x746100826d1fce 0xb7a1a8cf9f0969 0x35b47bf8633014e 0xca473e80031b4a)))) (q (q (q (w 0x994201821f0fc6 0x8041368fe70d0e 0x7461b881d10db6 0x117422b8a8d0e85) (w 0x2914343840307fa 0x117454642df84d6 0x28e428882c5085a 0x301c2bd42c584da)) (q (w 0x87c1a887e286e3 0x2afc6db85ce86a3 0x109c1a884cf187e 0xb8c35c87c306e2) (w 0x291416f82c50e86 0x1a1c136826b03a2 0xb16197800283a3 0x746390871d03a1))) (q (q (w 0x1f8c171cf7f0589 0xd461fe82dd043e 0x266a1b8c3211f21 0x170c2164403a2be) (w 0x7460e8871a88af 0x80413688e906a1 0x11768ab874286a3 0x744100826d11d1)) (q (w 0x338c40c8a76896b 0xd5c0f044c78b92 0x1c7416f84c70e86 0x9ac19482e5043e) (w 0x1a1c38d820104da 0x9846f18d0086af 0x9941358cdd029e 0x25640e044c784da))))) (q (q (q (q (w 0x399c26387e300fa 0x146c2868bf70a6e 0x8041358743148a 0x14dc2638534899b) (w 0x3ee4285821f0fc6 0x17dc1c384cd0b92 0x409c38e883d16ae 0x1a1c38d83570e42)) (q (w 0xd4425a83578402 0xd5a0e8c71f03a2 0xd46100826d11d2 0x80424e86ad0805) (w 0x1c6c6648b1686af 0x2cc37782090456 0x7e2104c1e302c6 0x82410f422b834e))) (q (q (w 0x4bc3be822b1316 0x263c4c288fb0f02 0xe8c1d2839d0a8a 0xb2c130804106ae) (w 0x1c7c1a884e317ae 0xdf410081d11486 0x2f5c6b683108083 0x4be1be820103a2)) (q (w 0x6945a88be303b5 0x9b4097821f0206 0x8040e88bd7072e 0x1f041148b3e825f) (w 0x8045eb8df71486 0x10470d81d106fa 0x1060e88bd7025e 0x27c03a8bdf05d9)))) (q (q (q (w 0x41a203ac6870652 0x1e40ee8ce31fba 0x1f0410f8229034e 0x3c8c001828500ea) (w 0x1040a0813b04c2 0x2f5c343826d04ca 0xdf410081d11486 0x1d638e8abe8083)) (q (w 0x7445219117042a 0x2f5c477804106fa 0x1060e8820104da 0xe8c03ccd6d167d) (w 0x23bc24e821f0fc6 0x2f5c1fe820104da 0x25ca020c04103a2 0x4be4b488ad0442))) (q (q (w 0xb741fe82e3043d 0x15b45898d4883a3 0x7443f142098402 0x10413683fd0412) (w 0x1c74739912c83a3 0x10410f83290457 0x190c16442858d0e 0xa164c687077e)) (q (w 0x1a7413082cb9bee 0xb8e4ac81dd034e 0xb8c17280811755 0x804343871d01ae) (w 0x8aa040c2c914fa 0x172c2b8893306e2 0x89c3fe80818102 0xa140e8868704da)))))) (q (q (q (q (q (w 0xc8459f42e38082 0x10434382e30456 0x2634040837e8457 0x9b414282c90456) (w 0x824020868703a2 0x3d22020c26d0082 0x2061328e730642 0xdf438e85f7225a)) (q (w 0xb7a0e8c6870e36 0x3442104c1d10e3a 0x9b4671422b9032 0x1a1c38e85f70456) (w 0xc0248b30850b 0x1e943bc8e7d1492 0x17dc55f83a31e66 0x14d42c08cd5022e))) (q (q (w 0x25cc4b78a5a8593 0x222452989cd095e 0x1c1a16fc9692126 0x2acc2a285df1a12) (w 0xb8e42a8839105e 0x290c44a822d068d 0x2cc2176c37d11ba 0x29c417182ed202a)) (q (w 0xb7c6e488310ef6 0x104136837d0f36 0x1c7410487210e3e 0x9ac37e851b0db6) (w 0xff4142874303a2 0x1c7c2c0851d0d0e 0xb2427142df8e3a 0x10438f837d05be)))) (q (q (q (w 0x1434104871d0e42 0x1d0c0e8826b0dfa 0x20d434383fd050a 0x448a104c1d10e3a) (w 0x74438e82091c42 0x826190800283a3 0x20d20e8c1d10e35 0x229a142c8430e1a)) (q (w 0x2ebc81c82c99f9a 0xf9c7e642df9166 0x26544bd8197114e 0x2eba171c9e7117e) (w 0xc847f842ed8d36 0x1c743908cd48623 0x11fc34d82de868f 0x10438f837d00ea))) (q (q (w 0xb7e1a3871b03a2 0x1c7c16f8b9505c5 0x1c6c39081d10082 0xb7445442df8e3a) (w 0xc8414485711f72 0x3d0c34f80031266 0xb8c50b83a11136 0x1c7c1368265132a)) (q (w 0x20439081d10082 0x1c7438d85f705be 0x462020c37d0d0e 0x2a5434d89330e1e) (w 0x1041be82df04da 0x3fc434386b90d7a 0x10602083110082 0xe8c08ccc730e11))))) (q (q (q (q (w 0x60c62e904e83a3 0x9d41c042898a32 0xd7459842758706 0xa188c15b05bf) (w 0x1a8c4fc83478fe6 0xdfc4dc90e90d2a 0x5b44f9898d085a 0x1d42e385c90b96)) (q (w 0x3dd45bb88fc86a3 0x463c7c843579c62 0xdc6113916486bb 0x1ff41b88ecd1319) (w 0x225c10c88ba86e3 0xe1e0538faa86ff 0x214066805703f5 0xe1c10c861e80af))) (q (q (w 0x39741008057014e 0x80c1bf8b8108be 0xdfc5678c1f06e2 0xdc42df85c300ea) (w 0x87482d405786a2 0x2a9a042ce031eb6 0x7e21a8c2690e3a 0xd421bfc13b168a)) (q (w 0x9a422b8a9b01d6 0x16fc02b8201010a 0x3aa458e40eb843e 0x16fc13784570402) (w 0x3ae02b821f01d6 0xd46135837f04c1 0x2bb2089c0070225 0x31c480b80030152)))) (q (q (q (w 0x3aa422d811306a2 0x9b422b85751536 0x15c10080eb04d6 0x3ae860821f0b7e) (w 0x3ac02b86d522a9 0x87446241138fc6 0xe5c69a435190f6 0xe1e193916086ff)) (q (w 0x2a405590fb121d 0xe9636e891c873b 0x2b8c3ff8c991a19 0x329a1dfc7f51582) (w 0xefc2c684a1094e 0x20a44a243bf89ba 0x241408e0e87fb 0x29ac2fb4457800e))) (q (q (w 0x11fe32388fc88bf 0x44487822911f9 0x12d63aa882e893b 0x131e4be8d951181) (w 0x5c66c833d190d 0x182472744cd8a7a 0x174c2a2883489e3 0x2ac140830a89e7)) (q (w 0x33ac3208d1a89ef 0x13f64be88c112c2 0x1b3a28ace991371 0xc8481e8c9f06e6) (w 0x13744664321864a 0x14761558ca48a33 0x437a296ce6113f9 0x13c41dc83b51e6a))))))) (q (q (q (q (q (q (w 0x24c19291508a67 0x7ce0da81f2864b 0x7fa29bc4270df5 0x1cac2fb455583e6) (w 0x15ee0558e150aeb 0x9422c1c6dd1711 0x1cac0f983df0692 0x162618080a90156)) (q (w 0xdbc1bb87510125 0x246048870086ef 0x12e438484691e1d 0x213c5608a4f0b1a) (w 0x18bc04887b11092 0x160483186dd09ba 0xf8455f80930e02 0x1cb43958377127e))) (q (q (w 0x13c478085891aa2 0x9e413f82ff09c6 0x98a17fc7210af6 0xc1a1bbcdd51c16) (w 0x13dc6dd446987b2 0x6d60da81b907ae 0x2441ebc72d0b01 0x103c3db884b0f62)) (q (w 0x2c0c39588350e02 0xf841fb8469061a 0x11a60da81fb0402 0x3ba47738cb7112d) (w 0xc22278ce03176a 0x15ee8738279064a 0x10142ec822d09e2 0x6d40fd820108d2)))) (q (q (q (w 0x1cac58d41b587c2 0xf5a202c57b1e7e 0x11a636283d789ba 0x12e4385844d0529) (w 0x21543df88390816 0x19d432884691062 0x1b7404986a5157e 0x410448088350e02)) (q (w 0xc3470444b98d36 0x214c31787bf0816 0x12e4278c73516fe 0x2afc049869b2082) (w 0x12e641a87010dba 0x1c0404984f11069 0x14f47c584f289e3 0x1b745fe870b1136))) (q (q (w 0x1e7433e457b906a 0x102c23482d504e2 0x210c41c87bf10aa 0x1a942cd84870af6) (w 0x11a641a86dd0126 0x1c2416a85490529 0x1efc527840b0e16 0x11a43d88853109e)) (q (w 0x257c48b8b9509e2 0x2afc35286dd0972 0x184441a80930e02 0x1cac271840506b2) (w 0x1c241c28964880b 0x22aa234ca4f0f46 0x174c56b83f50bb2 0x424441a8701157e))))) (q (q (q (q (w 0x1af425784691006 0x108c64d862f0c9a 0xbf402c86db0df6 0x3941e283df06f6) (w 0x94470583490e5a 0x7cc08b81fb0402 0x17dc271855506ee 0xa0413982670e56)) (q (w 0x174c27987ea83e7 0x8b411a8b650b02 0x376439681170402 0x7cc58581b90f12) (w 0x1c220f9c72b09c6 0x2b9c5278527179a 0x99e20887b50f72 0x99a17ed0dd1ba9))) (q (q (w 0x99e2fb820107ae 0xdde59d869b0935 0x7ec17e811704cd 0x1b741bb81a903fe) (w 0xc3441a8701157e 0x7cc1858309057a 0x45420f9c72b09c6 0x10140f980930c52)) (q (w 0xbfc0da872b0bee 0x3dbc69841b58e42 0x17dc04981f3823a 0x99e39081b50e56) (w 0x99c13f845f1929 0x2672133c00305fe 0x26f217ecb3317ba 0xf5e7ae82ff8d3e)))) (q (q (q (w 0x28221facf911379 0x117450a44058d2e 0x10941f083e907ce 0x1182211c60d0c1e) (w 0x1fec1eb445d8e46 0x9bc134860b0c12 0x21e043800304da 0x1adc76084cf0659)) (q (w 0x1834305826d04d2 0x3f12196c003080a 0x25dc3918423033e 0x41621ebc9e30e56) (w 0x9a4137839716b6 0x15dc7bb440584da 0xf5c12e445f8de2 0x9a47018405137a))) (q (q (w 0x21c4ad826d04de 0xbfc3138a0087af 0x9cc230c60b0c12 0x159466e43d787ae) (w 0x26f438e825c88d3 0x9b41378e030176 0xbfc5008cbd12b6 0x9a404386090c16)) (q (w 0x97680483d711c2 0x108c6e58add1209 0x256c22e81b512ee 0x9b41378e03080a) (w 0xf5c470845f1422 0x280465e846104e6 0x21c304860b05fe 0x372a0dac25d04d2)))))) (q (q (q (q (q (w 0x24143da87230f3e 0x25dc34d8423140a 0x9740da8115137a 0x11845008273197a) (w 0x28441eb88e105fe 0x21c4ad840508be 0x9a4701860b0c12 0xc92043c26d04de)) (q (w 0xcb45398ec10e52 0x21e043826d04de 0x3b020dac3271f21 0x10a421286b71876) (w 0xfd4043860d0c16 0xe8c2a286a8810f 0x9a60ac8c9284bb 0x3b7c043c08714e5))) (q (q (w 0x9be88d890e84db 0xbfe524819f1645 0x16e02d806503b1 0x28ca032c2391939) (w 0xbf4437432d93ba 0x80402d87e285fb 0xf5e348880e80b7 0x434a1fac7bf1a69)) (q (w 0x8b48c7440584e6 0x1c3436e832c8847 0x21c216432d8e12 0x10a60438ace884b) (w 0x2fa2216c08714a9 0x21c625445d810e 0x11860438c0688bf 0x30fa25cc08717e1)))) (q (q (q (w 0x21c00744f1810e 0x36043800c801f 0x2b4a004c0870011 0x21c6944555810e) (w 0x16260438ba28af7 0x21722cbc0871a41 0x21c2b845b1810e 0x16fe0438d9c8ae3)) (q (w 0x21322e0c08719c5 0x21c72e45c3810e 0x172e0438e748b93 0x37e22e7c0871c59) (w 0x21c77f45d9810e 0x179e0438f148bc3 0x3f622c3c0870b0d 0x21c7d745ff810e))) (q (q (w 0x182e0438f3c8c13 0x16da306c0871709 0x21c5fc45b7810e 0x187e0438ef68c1f) (w 0x3d92310c0871b15 0x21c3444629810e 0x19060438f1c8c57 0x3a6a321c0871dcd)) (q (w 0x21c5c04645810e 0x19360438fb08c8f 0x3f9a21ac0870869 0x21c3b44661810e) (w 0x19c60438d508ccf 0x3aca33ac0871399 0x21c839467b810e 0x19fe0438c8a8cfb))))) (q (q (q (q (w 0x4412344c0871e01 0x21c6a6468b810e 0x130604384c08d5b 0x43ba35cc08721f9) (w 0x21c64846d1810e 0x1b3e04386ce8dab 0x2fba36cc0871d8d 0x21c86c46f1810e)) (q (w 0x16d604385b48de7 0x15b2264c0870991 0x21c474456d810e 0x1bf604388228df7) (w 0x2662387c08717a1 0x21c1ad4715810e 0xdae043836a86b7 0x238a0aec08702b9))) (q (q (w 0x21c18f473b810e 0xd060438340863f 0x5c21a2c0870689 0x21c8984171810e) (w 0x1d060438bda8e7f 0xc8222bc08708ad 0x18842cb4087810e 0x466a190c4270842)) (q (w 0x1abc38447558252 0x106420d87cc8d5f 0x1d9e34d899e8ebb 0x31e23b4c2151309) (w 0x133c11e877d864e 0xe8429e80b48f03 0x16e44c285eb21ca 0x25ac2578cf51346)))) (q (q (q (w 0x1d943ed872b095a 0x82c06d87750eee 0x23fc3c08867012a 0x105c20a8675111a) (w 0x2d63b389ab0832 0xf9c18a83990a09 0x26146e08feb20be 0x1dcc51d87ab0f6a)) (q (w 0x1cac4b5818b1b9a 0x44d38095040a 0x268a000c2ef1356 0x223416180db8e52) (w 0x31e4409823f1366 0x443384cf064e 0x26ac20c80b51162 0x34d44b540018ece))) (q (q (w 0x286c69b40b58e56 0x1d5c4c283e91a6a 0xcf436588310f7e 0x10644d3841b0e46) (w 0x26ac395896b05de 0x1c744d942c38ece 0xb0e3b389ab0586 0x141620c841b1775)) (q (w 0x44d287690585 0x1a8c4cf4001933e 0x106420b916e8587 0x1e0616189308ed3) (w 0x1c8c4d540018002 0x14f461247878ece 0x269411885890bde 0x1634458859b0b42)))))))) (q (q (q (q (q (q (w 0x1ca44d989a3106e 0x1d5c3f687f70e3a 0xcf42828831105e 0x1d9c4d58419082e) (w 0x600088d50f0e 0x26ac000872b12d5 0x1a7c4cf40018ece 0x26123c4c9a90a0b)) (q (w 0x18bc35f830d0822 0x20e42ef870d095e 0x1fbc57387bf0ffe 0x106420a85450a42) (w 0x106420a91728d7f 0x26b434b89308f2b 0x1e8e34a899e8f3b 0x6240cb84391161))) (q (q (w 0x105c3b4859311aa 0x1e8c4d644398832 0x1a444d640018002 0x1f0e3b389aa8f83) (w 0x14e23e6cc890ced 0x1ecc5f08025178e 0x6a40d381a51656 0x253c0ab87870356)) (q (w 0xfd44b540258002 0x4543ee89b3072e 0x24c4256871d1e5a 0x1a8c25d89a91356) (w 0x219c4cf869f0d36 0x7e40448201045e 0x10540ab80251502 0x44a78985082e)))) (q (q (q (w 0x387410086be804b 0x32141cb8b2b1362 0x30046ed82671e6a 0x24c413f8c951452) (w 0x1a8c4d689a91356 0x1e1c34a869f0d36 0x267c4d08001129e 0x964d280250353)) (q (w 0x253c0ab8af10f01 0x26a44d281a90002 0x40f43ce41a98a0a 0x26c444683bb1b72) (w 0x1e5408b853d0a8e 0x10544d08fbb0a42 0xfd6000894f0832 0x36e44d983970169))) (q (q (w 0x1a8c4d589310e3a 0xfd40ab899f0d36 0x1e24000894f130a 0x20c441787bf0fda) (w 0x8840d483330d96 0x106420d80251162 0x964d28787130a 0x17844b5876901b5)) (q (w 0x28a401288d50c7a 0x1e2413f87671356 0x44a782c31262 0xc9c67e886681b7) (w 0x8546dc8c4d022e 0x253c4c2802511aa 0x6a63c489a50002 0x2d435c8e2f1365))))) (q (q (q (q (w 0x36c0d4839706ce 0x235410a8695135a 0x24c44d28985004a 0x267c3b389ab0586) (w 0x20bc3df877b0fee 0x106c19986cb1062 0x7a205ac7870832 0x1efc3bd841115de)) (q (w 0xc340448b4081b7 0x1ecc1608ea3165a 0x1fbc1fa8e3d02a2 0x3c9408b839701b6) (w 0x235410a80b515e2 0x9fc4d28985004a 0xb0c4988001129e 0x963b389ab0f12))) (q (q (w 0x387205ac72b0f85 0x2ac45887b30462 0x10e47c788d50152 0x44a784190ed2) (w 0x20bc3fb8781004a 0x1f0a012c7870eba 0x9fc01289a30e52 0x96000894f0f02)) (q (w 0x944d9871d0f85 0x26c43c480b512d6 0x17dc6ef87c0804b 0x1e1c38e80b59356) (w 0x1e04000894f04fe 0x9fc05a878682a3 0x2d6000894f0f02 0x18e47148f35191d)))) (q (q (q (w 0x1e8c4d68ddf1452 0x943c38151016a 0x1e04000894f04fe 0x6740f340018f12) (w 0x15d439340258132 0x44f47ba88fc816b 0x18ac35e4151a202 0xb0e1d9860a8353)) (q (w 0xfd64df8b6710e5 0xa5220ad06b12f9 0x105e386870b0dc2 0x17b220cc2151339) (w 0x28c0ff441b8b92 0x1416106899c8873 0x14860aa814f1251 0x41f410186d110ad))) (q (q (w 0x41627581048a8f 0x15d62e6850b0bcd 0x7922f3c2652219 0x82c46946bf9862) (w 0x1d7642b888b10ca 0x222235fc19f0d7d 0x1efc0468411174a 0x12fa046c3651012)) (q (w 0x440472144bf8452 0x5340d2800b000e 0x141628288ec8ecf 0x274a3b4c219114d) (w 0x399c536478193ea 0x16bc0df47878fe2 0x1e260008c80837f 0x265a3cacf411f2d)))))) (q (q (q (w 0x18244fc479d841a 0x265c473916b042a 0x207c15281828f47 0xa9608185650476) (w 0x239c8ac902f0ee1 0x12246874771945a 0x246c3b881cd06c2 0x1dcc425876b205e)) (q (w 0x23045168c370526 0x79c51d87b5071a 0xe343b882d511ce 0x239c0f38a3b0f6a) (w 0xb643a688208527 0x374009847d009a 0x20fc2c881cd0e72 0x2b043b5884b03ca))) (q (q (w 0x16a43da87b71476 0x2bc400140dd8002 0xe36391809286c3 0x406223ed159132d) (w 0x4474385477198c2 0x1f065c18a188f67 0x22723e1c7290125 0x1cac14e47cf841a)) (w 0x53b 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,67),(1,1425454),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(11,14564114486),(14,86871888511009),(18,10551947481160811274251),(19,623991603198802572429364748320),(20,8671005642625087955083),(21,9187564043226314358960),(22,37782326473739374294351901),(25,65289410570967669760229511),(28,72845750544066088493457553),(31,15771320384),(32,139104395567159),(33,2535548817783202240660741470543901),(34,9298127383287436935223),(35,4237528169261099874800303179665015762296455185),(36,4685796232327512740683547532599351),(43,139103053217825),(44,1941675),(45,67707963380129261694312481),(47,4462669911486872350414054800588938),(50,66496713050082214595928203),(51,75264524655616365983866994),(53,121510666362994),(54,129204897710126),(55,12618117929805699014681),(56,127005874454574),(58,2072640),(60,8892051306889826410560),(64,75264524664630714949877933),(66,6641602578040793202721),(67,9187564043225642967215),(70,30908242676918713102727459530913218592),(72,1135035759427559515),(73,1966314),(75,14362820694),(78,1080950779504091151),(90,1859771),(91,132502963167313),(93,76170259523890683440455713),(95,12214255649),(96,123154966626337),(99,14362001441),(100,788217356501565579),(107,8634085111984552419361),(109,1072108970650359255324858507286),(110,3579439764158967585178246059538173872339894287),(111,1013431425616298014),(112,2028471242300489109506482273075206),(117,1139532212229767201),(119,5030616993865876554747850454548614),(120,249111617477254935836288426313509052342298),(124,64986662674787240738897975),(125,64986219916900675764797586),(126,11843327641718031310870),(127,126034796605192810220724249),(130,64987621918987124745617555),(134,1139507474493440166),(135,1008926173902356513),(136,4462655047742850250367179798225035),(137,1139532212364083233),(138,118210050777247),(140,36574286156377732552261664),(142,9187564043226314358984),(143,309520072027714081350872203293),(150,1035928528602734689),(151,1008908581581832225),(153,16644882552),(156,118477903405421912725274630),(168,824246153520488512),(173,123155906150433),(174,8892371076209278574706),(176,616566985314505793359047762065),(179,1013429227599626264),(182,1008889885924794401),(184,123709554925713),(186,309521584070553915114050027549),(189,554662123266328911722218397792),(200,12483174458),(208,122407096840672632358789126),(212,1085497266796888209),(218,132503030603855),(219,10588976087196347531296),(222,8080642278820653785222),(223,309521584070576445756839034909),(224,4462669911486872350414054800654482),(225,139100703809594),(227,123707273224246),(229,2072806),(231,1013430876867109017),(232,36574286156377732552253472),(233,8523359632991129526387),(246,1053965468711075873),(247,12281847872),(248,138554572243023),(249,76171514199764864320847987),(250,1053962170041901149),(257,86871888822305),(260,132503030833198),(271,123155772473377),(274,79171347030041),(277,1085497268072366281),(289,15436316700),(290,1794162),(291,69521278381153046150840435),(296,91819019944070),(297,94018043199622),(298,98416089710726),(299,124804368777350),(301,37783396411920546150146077),(302,36574175444400187866800160),(303,92918531571846),(304,95117554827398),(305,99515601338502),(307,69823362131476081516896302),(308,7932937721842857205875),(310,139103321661585),(311,8264852994036614610977),(312,194620672491619),(314,767611684168065468537604784168),(322,15939103901042480971832),(323,569508639874179046496250413171),(324,4482947376886669760739649415938182),(329,343044505901186507170323757452610307833870),(330,277330306866150144393750085666),(331,5050916748228279694518374927654944),(332,75264524664630714949877934),(334,16107659343),(337,145227378585685796044843792122630632208734439462724380928128581661),(338,68010010214469245141696659),(339,16107372568),(340,2398346975798534291481),(341,9335174030110903435433),(343,16913318012),(344,1121530462734835865),(345,76473265944722270825103475),(346,1121496924475826326),(349,123709487775768),(351,9187564043226314358957),(353,6826119560573819879577),(354,123156980531233),(355,1013409982253522998),(356,2332638054761113460441623981957146),(357,720663361822449710),(360,1139540462861721661),(363,1414190210337841178),(365,1135030266232520905),(367,1053965468710854689),(368,4237311749011185027091816076414821594164592668),(369,4746623645332425819207001845456928),(371,4462655062553962455102909897195672),(372,623988277582909994478114914452),(374,85769088114747),(376,6369444173129812637842476311650351),(381,37782289463144991374442527),(382,138550948626493),(383,27506087995559712257204246),(392,128657894129697),(393,981871590655082529),(396,716156463458951214),(398,15436283928),(399,810745251450986635),(400,1085491219013042333),(401,29079742750146929419105613692732178458),(402,1053941280730898604),(406,7626810007714493832351594782195768),(407,123155771678753),(415,10604134430),(416,4462655062553777987662172801679512),(417,1121499123901980838),(418,68010158004608361229951128),(419,1085494517279367214),(422,8855446079355061403737),(423,100617327632498),(424,9150287701274698194977),(425,819754100241612915),(426,940939013525403961419945697309),(427,7932820615057198161984),(429,8892344074952009580701),(430,720663362090917967),(432,1040432131183132718),(433,1414224295265525810),(434,12987070831177367224352),(437,1013431426623348850),(440,123155772538913),(442,623997043992364815143595565171),(443,1135035759427330109),(444,623997044324487282064853688491),(447,11806749441829015871520),(451,9187564043224904753297),(452,9187460449436949430387),(453,1139534415279685789),(454,1966194),(456,8523229028602338467990),(457,8597025012095827361942),(458,8523359632990861049971),(461,75264524642086874934255731),(462,8264929562377642434593),(466,37783396492984790827851801),(479,309519770017741720812610314319),(482,136351858475160),(483,3449203),(491,1053922586415644785),(501,262473513392659557448776220682),(503,596758736424482141547269578918),(506,86446682253294318181933082),(510,2535600816705977789725482202652727),(512,1040432681274695731),(513,1117015862554853409),(514,93468018196519),(516,16913399932),(521,1135011022429913265),(522,16107044922),(523,511804786755282129721090455014657052999714),(524,1134975282328117279),(525,8302025743848803926161),(526,1085468127255675049),(527,14499591248083033849922),(529,788217356501590155),(530,14228750536),(532,139103322218696),(533,66497856869814173953056908),(534,119311441690777),(537,86871888371745),(538,8486515705333084250312),(540,716157013214765191),(543,66498779238556251163148428),(546,15975677573690355572768),(551,127243279833567804797796360),(554,69521204589664903401562266),(555,72846303838287613058605191),(556,9297870661063897899023),(558,123709622509772),(559,8523206506205483950226),(560,132506252378321),(564,1013428127752511641),(566,12175328513094859710474),(568,15704752156),(569,1393949039022681677936019624959045249339228186),(570,828762946549137542),(573,19109802617489906538005272892369387551),(574,1080950782457413665),(575,5756041752418271895585),(578,6863017558368448749683),(581,7564079388915934544008),(583,9298244509318241714379),(584,65289410557456870878118033),(589,1134992873239355453),(590,8264798949741574537249),(601,8523224525002308313241),(602,1670888794243072032),(604,136904298930380),(606,131956428898385),(607,34155733486830477442940945),(608,1121520013012082833),(611,4868238865723254535751849076211744),(612,8892344073855115559072),(613,56826413324833400894414988),(614,537320987417808517285672173590),(623,9187564032779745624237),(625,14362787926),(626,118761685377159),(628,118211795902578),(630,120410953375858),(632,123709622419609),(633,1117021365481447511),(634,75264524642103368145567896),(635,1040427732599824519),(636,981901281160478835),(637,67705232969259177191153689),(638,39880612852391082047912050042128187418),(639,71636972158769917806723212),(642,1134993975837728793),(643,1693488165703065656),(644,7859263322892843270280),(649,1072109273214080734491128037431),(650,1008923974476439630),(652,103367400765086945107173401),(654,626472924403049035414726164632),(655,3579439765654531617179110517549393493321203744),(656,9298127374490807648380),(661,121510196109427),(662,9298276029017134923869),(665,9187518997881440100524),(667,1135043461982560371),(671,123314123386405015691821122),(673,12986944724889504055321),(675,968360791504330785),(682,76171514199764863985320051),(694,1121528813467697312),(696,136903761952921),(697,75264155680200296123195561),(698,76170591772482038731997334),(700,1121523314298642585),(701,136903762043084),(703,74961702814824861019668632),(704,15705260122),(705,13873000950870357991480),(707,123709823328401),(708,1085491220020125856),(715,1085491220020101280),(728,121510733349021),(730,1121528813467689120),(731,1085494518890602715),(735,9187564045425740357849),(736,139103053611165),(737,98968060395688),(740,123709286916241),(741,1085491220020134100),(743,1085495068646342832),(744,11843318655411644792849),(745,15705309280),(747,9187564043225575850098),(748,810744701695393960),(752,842273747646120104),(753,842269349196734603),(754,9298244509318174744777),(755,8671005642625155195053),(763,15705333875),(764,129208120270962),(765,15705358563),(766,15436898419),(767,1121520016233332893),(772,123705595469969),(773,98967590625448),(774,8302003221998886633617),(775,123709890977992),(777,1059731987518848873676346228762),(781,120408805597319),(783,1013431426757615773),(784,123709890822301),(785,517286689366230118061172669833153459150879),(788,9187577559523358728417),(789,132505379938449),(792,2454431560583041301546289728946210),(793,1040428282691068039),(795,13282160193960348811304),(800,4482848325663525781442146834940040),(801,810744151738220686),(802,596734554919356978718689050764),(803,1139534415279677585),(804,27808651527885493341773846),(805,72846414644858892733243558),(806,1013430876665798801),(810,76171514199766513923522731),(811,6899793937529641377825),(812,1121528812863414441),(816,1139543211977146528),(819,9187564034978970435768),(820,80273610948655),(824,6973711529761297465501),(825,76171514199765411257778348),(826,132506251927705),(827,7708108006276379231926934898696224),(828,819754099772031030),(829,1013428127618662560),(830,98967926169768),(831,9187514500331140153544),(836,98967590600871),(837,72844680538322124993282214),(838,6899798441129268748321),(839,1135039063399211180),(841,16107913306),(844,1053965468308422689),(848,9298167939323516395550),(851,37783101264017565484982304),(852,36574175444400737622622240),(853,37783396492986988307603485),(854,1085495068377948360),(855,63145956778113885530151118148204986424),(860,1085466478256726191),(863,27505276271257128777539606),(864,1040451923734741107),(865,2535585955985303143781221217329166),(870,1121514517198987417),(871,9187564043223227007144),(872,123709487816849),(873,136355548954703),(874,76171514199764863985188979),(875,124808731189362),(876,74962293209700666021634190),(879,13872496542212319518776),(881,39881302521167578875452785532247081100),(882,940939013525403965817992208413),(885,297140974714950986839901093940),(886,8276139231400080858977336694308914),(887,716158662482206859),(888,1013424278790725789),(889,1085491219952566425),(893,1139543211977138336),(894,123709756219537),(895,1135041810500321395),(896,16913350780),(898,859166961513258265664530341919),(903,8523409193480435769459),(906,72846082387277389140992030),(909,2072690),(913,1925234),(914,1008889883777048600),(915,1532018),(919,1135035763589070963),(925,9187564039927443488925),(926,86871082909729),(927,64987289796530653948436616),(928,1013431426891849943),(930,14351864145614343323654),(931,13651153631026661179442),(932,14499438098204019736582),(933,14315123789751604543522),(934,14942159955973048975366),(935,15089733908562725388294),(936,1121530463808970936),(937,1058472919313989746),(938,11437526309087280939033),(939,3547451),(940,118210990121095),(941,3481873),(942,86871620321313),(943,3219733),(944,2271877479334687806636249575604240),(945,1855580357618237472),(946,3449113),(947,824254399992012947),(948,11806208973589243469849),(949,3416349),(950,3514653),(951,770202957992124550),(952,1080951332012212369),(956,3514655),(957,3547423),(958,8892344067805116891281),(959,14499591230488700059682),(960,8486511197880870289497),(961,824254950284402785),(962,3187043),(963,41875732783973384418901113387323883635),(964,2028456387322359838346022978994186),(965,3186983),(967,48060594305462168882036760),(969,309514329630111447007919161370),(970,6863017558367844589683),(971,117269494288334069109948482),(972,4462655047742924050855373231497355),(973,36574286205931623916429337),(974,1080925485434920985),(975,3383607),(977,8855148810443640668193),(979,3547447),(980,3383611),(981,3416379),(984,14020088512500852293692),(985,931005871798678950773978431576),(991,3547457),(992,4868231443826818275057057734590490),(993,1966299),(994,126035128862779262621941786),(995,8633913992795529773222),(996,14942313105852063088706),(997,15052993570294320398402),(998,517287690242628605853346771535619414253600),(999,8855121764100958593055),(1001,1035908187906162790),(1002,3187019),(1003,85767141728287),(1004,3383631),(1005,3481935),(1007,1121523315976298665),(1009,123155906789409),(1010,9187564043226246914162),(1011,5050916748228279694518374927663136),(1013,284755528881373903497283764246),(1014,3514711),(1016,1121528813870252208),(1019,3514715),(1021,1044962122311065775),(1022,123155503128600),(1026,9150301219222755262584),(1027,1080944184179867760),(1029,702641815480746012),(1030,1116972981198831736),(1031,1053922586415644778),(1033,1139543212648169648),(1038,1117015863494377505),(1039,65289927079803932852248712),(1042,3579064710499651502097),(1043,122408203798455938494070850),(1045,3416435),(1046,287236849089221411937397956634),(1049,131956428505167),(1050,16644915320),(1051,11585118278274758623261),(1055,12765709898993713274909),(1058,8043428983966091452445),(1059,433326771706860244160326934561),(1061,3416445),(1064,819734300642762767),(1066,3383667),(1067,711652313672458273),(1068,123155504037921),(1071,11678122000),(1078,16108044335),(1080,8892344039765488967711),(1084,1116971880478400527),(1087,554644893416712428833380450318),(1089,684627416971264024),(1090,8855256894083166822423),(1096,19647110820264355939172366),(1103,846825948315481241548315213846),(1107,11806208973589243494429),(1121,326708295049998853493360253717230616502304),(1125,4612208486017445355549),(1132,968360791773462561),(1150,80273610948672),(1151,1013393482733314071),(1153,80273610948686),(1154,11806461178467179749408),(1155,123155771932705),(1157,1080949679992578107),(1159,1008886590141939808),(1162,13873000950870357991512),(1164,6862837367098044964922),(1168,1950089428668399638),(1170,7932888169051608719494),(1172,1134987379708313724),(1174,29319808829436374502596625),(1175,8560329705972183736494),(1178,986384536400289931),(1179,86871619780641),(1181,116010826260627),(1182,309521584070576447957808676896),(1183,16644530296),(1184,36574286124867380446691360),(1185,10551929453568162258958),(1186,916113412467674390415538610231),(1201,837756402579013665),(1207,9150593984536695742522),(1220,106690950599804599530684447),(1225,4462655056206179551408873255616652),(1239,76170370253843043344187423),(1242,72845344589573134576918664),(1253,113648177610738079072419930),(1255,16106774592),(1256,66496823744058005826723980),(1258,8634040080387332194393),(1260,215426352729881618392866275342),(1262,9298167937122211668057),(1269,309520072913274905323253260317),(1277,12281446446),(1285,94905288935630121780789279),(1286,15772467324),(1292,1966310),(1293,427413762655321143917864083924467887513646),(1294,65289853522512868277403784),(1297,29319661214943689786515481),(1300,1085496714558021798),(1303,29319845682366284872990737),(1304,1400651923061030938),(1306,16644964472),(1307,8486466127797655748697),(1309,3383583),(1310,2629919),(1311,19647258430245742634549270),(1312,9150296712870456139806),(1313,1117015865104793657),(1315,9150666047626010296409),(1316,10551947470165694996502),(1317,29319698112935438443741216),(1318,136904768463029),(1319,3449209),(1320,3088705),(1321,596758433233301089616807788576),(1323,284753715345052483775252078606),(1325,36574286124865180886564896),(1326,710606902247952746125117874198),(1327,29319845736435318991872026),(1328,13909362977973501091862),(1329,13872496542762008059929),(1330,2892091),(1331,9150409306712719835270),(1333,1058448728514674830),(1334,9298280537014675341427),(1335,8855419025868775497821),(1336,86441553801713007995387935),(1338,76171514195249168588603507),(1340,1044962120432017454),(1341,10551947470165694996494),(1342,123155906691105),(1343,1013406134097330321),(1344,968374535870169230),(1345,11437526296992653131814),(1346,96723215973969593341706272),(1347,11806479192865622130736),(1349,118211527385238),(1351,2629947),(1352,1445688469694595114),(1353,309514328670813196232205615135),(1355,1121523864993988761),(1356,19647258394216945615552526),(1359,1715924790516776992),(1360,968361891486441614),(1361,968361891486449817),(1362,1035948325248360595),(1364,1134992876326101023),(1365,9187564043225643262066),(1367,720663362091008147),(1369,3514721),(1370,13023964301730452537376),(1371,1445708812874547232),(1372,1085491219751575712),(1373,9187564043226247241842),(1374,309520072249192106574746091552),(1375,1916992),(1376,3383643),(1377,29319845736440270149648410),(1378,2842939),(1379,2580767),(1380,37783211917454912755327005),(1381,29319845686888028321480733),(1382,6862904954082770862138),(1384,1040432131049119914),(1386,29319845722916825407553568),(1388,36574286084320138514333728),(1389,1950155949793050656),(1392,2810167),(1394,8523377665534265466995),(1395,3383639),(1396,309521584070549423609117614102),(1397,26296202859679909463449626),(1400,1040432131183337622),(1401,284755528844462396549617623062),(1403,9298244509318174343337),(1404,14315123807345938333762),(1405,16107421726),(1406,1966144),(1407,720663361889706131),(1408,842261101920067731),(1410,76171514199766513923891408),(1411,824241204979908742),(1414,8523233532200489115763),(1415,1135044009322422387),(1416,981902930294153331),(1418,3416411),(1420,12765664863547799822362),(1422,2072816),(1423,1085494517078286505),(1424,11806713413031996907552),(1426,8486340029207381065789),(1427,968376734893449369),(1428,1040455773166362759),(1429,6863013045421294633075),(1430,1040432130981970062),(1431,15436333086),(1432,15704768542),(1433,1135009371148263485),(1435,102810176348224),(1436,8523413677836462268531),(1438,524335),(1439,1425472),(1440,19647110820264355939139598),(1441,569508639874179046496250486899),(1442,557138306314228841378277933192),(1443,1884224),(1444,16912449583),(1445,37783211994006760236449824),(1447,1085495067303862445),(1449,972895731307430035),(1450,118211795427475),(1452,8486340030308973068315),(1454,12618009843414642122777),(1455,842269349062525062),(1456,12987052816778589241376),(1457,128657894260832),(1458,1135030266030686301),(1460,9298280537015010918515),(1461,716158662750707862),(1462,968361341596418201),(1464,833263249520951440),(1466,37783211921949166198521888),(1467,968361891486376071),(1469,65289669010057027776749704),(1473,4685689757393953241241532473016346),(1475,12550651934),(1478,9298275992726473170974),(1479,72846082639478968474411041),(1480,986375739971518528),(1482,1117021357562339383),(1483,8265127720761850642528),(1485,8855446047466539458593),(1486,1116976274834137143),(1487,9298239943588489093232),(1491,1116976275706552375),(1492,309521584070553912365539541018),(1494,96723216208173269390852128),(1495,85767141957691),(1496,67706302975003145121497238),(1497,96216797241383),(1500,819742001720664094),(1502,15235113075),(1503,309519768837001462063827255318),(1505,11585073225236054728730),(1506,579425761747684947183067717747),(1508,1135043453391888462),(1509,1693481561116835896),(1511,37783396492986988307562525),(1513,1396207697464320022),(1516,1035946125889290374),(1522,64986515114354248252702858),(1526,1080982672120619165),(1529,136351858401432),(1530,824254950485975175),(1531,9150688560678224183411),(1533,13872496542762007986201),(1534,113643639274792352479641625),(1535,96768432914478),(1536,1058442130840871051),(1537,797233351043711040),(1538,15200680128818673319985),(1540,55617339931267281823285362),(1541,720663361889640587),(1542,123709555318944),(1543,9150598488137598763160),(1544,123709823721632),(1545,1121528812594897041),(1546,1013397337668722827),(1547,1085494515534741673),(1548,1013412731167121555),(1549,1400655221998616608),(1550,284753715345052498618726211606),(1551,702645114417717281),(1552,15436562490),(1553,10551929440923711389721),(1555,72845455256526777952116878),(1557,7785363769252576936051),(1558,2028466290842674116885172300431366),(1559,127007620407462),(1561,1121520016703504534),(1562,16926990841650492131688462),(1564,1080987620124303517),(1566,69521278376613707965841523),(1568,132505110650929),(1569,113647919311233919278841905),(1570,710650428004830577800832614425),(1571,86446239720617418101612566),(1572,76171514199764863649734771),(1574,1040432681274704047),(1575,6863013045421898522739),(1576,6863013051470286495859),(1577,69823362077433436214272115),(1580,1135041810433212531),(1583,262466865186225991416331452422),(1584,788217356233130129),(1585,34760233285634986286137366),(1586,1040455772025577647),(1587,1121523315305160857),(1588,16926990841650492131721238),(1589,8892371075658583056529),(1590,1085494518957400233),(1591,12987052816778052313120),(1595,309517654397557380915957006361),(1596,1085491219214500000),(1597,9335174030110903435477),(1599,123709354016928),(1601,9187564043223428407410),(1602,1022417731398590602),(1606,10551929453568162258970),(1607,9298280537012527595635),(1609,6863013050369096867955),(1610,69823804974937088873193587),(1611,6863013050369298194547),(1613,1044962122311319752),(1615,1121530463808970968),(1616,1040449725516931207),(1618,9187523502580377649304),(1620,544755278406032920444406988938),(1621,9187514500331140169928),(1622,1085463729074946190),(1623,1585381974309797920),(1624,37783211921946417352228890),(1625,1121528814205984976),(1627,4543789635498434097596882393235481),(1628,10551893412126692425745),(1631,544757696257681158551681302668),(1632,37783175050993312446734415),(1633,1085491220019650705),(1634,123708816728209),(1637,950359589014364275),(1638,127000640020519),(1639,981886983818403975),(1640,824250001945419890),(1641,1121528813870080169),(1642,15704997946),(1643,11806208974138261200928),(1644,12618090910408166268950),(1645,968370137823649937),(1646,972895731106177177),(1647,27808651527870649867649046),(1648,9335174030110903509197),(1650,309512515282083774287235506190),(1652,284744042757759830836367278102),(1653,1080966175620202557),(1654,309521584070549411513952895005),(1655,1040432681274703918),(1658,27506087995559712257204238),(1660,277331515939597768003812868140),(1661,517249969260297448407461202620828797698114),(1662,10551893412126692392977),(1665,1013428124329910414),(1666,127008761258150),(1670,12618090910408166268998),(1671,277331515939561726010775109666),(1673,1085494518957662409),(1675,309521584070535900715876286496),(1676,1040450275608019079),(1678,1855518784363036704),(1679,828762947488833683),(1683,1121523315238314134),(1686,986375740105891990),(1688,9298280541962477576307),(1689,708156714351824009264122552334),(1690,11806479192865622130720),(1691,11806479192865622065184),(1692,1139547610493149365),(1694,96722588789153246367678496),(1695,824246703410593939),(1696,1121515066753458342),(1697,438268557303517604303000043549),(1699,1121520014622720153),(1701,16926990841650492131713038),(1706,824246703410585742),(1707,12765561280206010277917),(1708,16107618358),(1710,15704965174),(1711,12214255663),(1716,4612122915974116933661),(1717,1013410532143898771),(1718,8892118861434395500689),(1719,309514329630138468605683433504),(1720,14020088505352482938909),(1723,126456051654710),(1724,15436529718),(1728,684613669787197518),(1730,123615100291544634567647238),(1732,37781330205425513064038426),(1735,11806208973589042167833),(1741,126035128903319903525101618),(1743,968375087236817043),(1744,1085463728604979342),(1747,1044962122311000233),(1748,309521584070535900715809177632),(1749,1008921229120831632),(1750,19647258443765338347929626),(1751,968382784086392978),(1753,8633913992245169840270),(1754,986406526632845459),(1756,1040432681274695830),(1757,788210208669253766),(1759,972895731307700371),(1761,968376734960574611),(1762,968361341193633816),(1763,12986944727088460570656),(1765,11437499272096421175334),(1767,1445686270402904102),(1769,1040455773099180175),(1770,136351656902713),(1771,75263934278739563174346897),(1772,963870386017198219),(1775,1121528813870399654),(1776,981868287690743863),(1778,12617969311018801094687),(1780,837756402579128347),(1781,16107962464),(1785,8855121781696299016225),(1786,788217906391597191),(1787,788217906391621767),(1789,284755528881373903497283764250),(1793,98967590600768),(1796,9298244509318241452204),(1798,815247750492995727),(1799,8892118868581690892434),(1801,74962256293718157952106630),(1802,1040455773099180166),(1804,101716571013289),(1805,87421443252359),(1806,824250002012627091),(1807,6862977020473640075402),(1809,131951059804241),(1811,8264857502583775559738),(1812,9187564043223428407462),(1813,9150566928848098377817),(1816,968361891486474387),(1817,788217355763310608),(1820,44131105699797613446176793),(1821,7932924197847889428614),(1823,616564265231213465769741877280),(1824,7932924198398517723281),(1826,9150233644883486842959),(1827,1035907084434268175),(1828,1121528813870252205),(1829,56826413423925238221193367),(1832,1135028616763613340),(1833,9298172442926029996188),(1836,6457072074813548388382),(1837,127558852501670),(1839,96768768532615),(1841,8892141388779454971934),(1842,1062978720112394410),(1843,123159598211216),(1849,1121528814205984944),(1851,9335174027362191507637),(1852,9187564045425672847533),(1854,1916975),(1855,76473745654671270729228504),(1857,131957033476281),(1862,968361341193633856),(1866,131955691233424),(1867,986380138286637190),(1870,8302021236950171861131),(1871,1049465171511795922),(1873,96768768655499),(1876,1085491218744606873),(1877,129203220398110),(1879,37783211921949165929889821),(1880,12765583798203610259485),(1883,128106460790951),(1884,1134986279256858705),(1885,8744810635517526139046),(1887,119860794843274),(1889,2072623),(1892,824246703410618515),(1897,9150666051479267647654),(1898,720663362090942603),(1899,12802603403636021887036),(1900,824246703410593945),(1901,6789226074074862731402),(1902,6752296548333794738314),(1904,66497856869815823421874316),(1905,1121523862846480534),(1906,114852565094406981922807837),(1909,6973711533059362496566),(1911,6494042135150621548688),(1913,114910240563337),(1914,74961333740315296645193758),(1917,124806650757288),(1918,74962256293718160435437736),(1923,9150566931049000927325),(1926,9150404784419448447030),(1929,16107651130),(1931,103367622207080622914215958),(1932,101167351849095),(1933,136903225057464),(1936,1116958684795772945),(1937,1085463729074856075),(1938,1040432681274720431),(1941,15827824379233628250182),(1942,8523364137141049614495),(1943,13651113095329869389874),(1945,11437499272096421175318),(1949,1053941280395296874),(1951,98967590600782),(1952,828762948898177171),(1954,8043618172539943247899),(1956,75264524642109965081100456),(1959,96768767647783),(1962,12765664862997775466522),(1963,7896044219949998620695),(1964,132503030800430),(1968,11843201539279130247199),(1972,777516413555760094553181634604),(1973,15033172015),(1974,37781108803955435071840278),(1975,9187564043226314383574),(1976,13282160193960348950568),(1977,1121520014622711961),(1978,87421711687819),(1981,1121498023584800846),(1983,1085463728873529489),(1984,37783212025546253091168285),(1985,1040432130981044273),(1987,11806461196059701379097),(1988,66498926925102680015872140),(1989,1013430876934234265),(1990,123315045737123898500644930),(1991,37783396492986989851140125),(1992,1425487),(1993,43221496398194943306489878),(1994,9664061456),(1995,6863017558368784269427),(1997,9187491977384999256209),(1998,720663362091032723),(2000,788217906391629969),(2001,1058442681200550027),(2002,36574286124867380379582496),(2003,10469367836),(2006,819738700904136727),(2010,7969808679346279465096),(2012,132505983983792),(2014,10884029392041627942946),(2015,117570471175457090184601610),(2016,96768164479022),(2018,34758831188952601950732314),(2020,6369444191570174390306302847287351),(2021,70729650663315482233585806),(2022,11843327642267988451354),(2023,15385102504420222361626),(2024,792727003308638254),(2025,96768433111086),(2029,19647258443769736931442730),(2031,1085491220019675281),(2032,1085491220019667089),(2033,616566985868164852638689968280),(2034,123709823778905),(2036,11806461178465904492561),(2038,1425511),(2040,1425515),(2042,14020088509750865256508),(2045,12986944725439192760335),(2046,1121528813870096557),(2047,1044962122311065646),(2048,1966187),(2050,104576695600647841765384221),(2051,1884207),(2053,15703998511),(2055,871585959134110364018242494496),(2057,309519770017737215563647942678),(2058,1139534415279677597),(2059,1966127),(2060,1966254),(2061,128653061644312),(2062,15704719384),(2065,1040432130646196270),(2069,1044962122311319761),(2070,1008927826593251472),(2071,9298239962829606625341),(2072,8855419025868774957083),(2074,12482723887),(2075,596758430023418982762189094944),(2076,981870485908709403),(2077,8855279415932480438384),(2078,1121528813870317752),(2079,8043744286519219970071),(2080,136351656296505),(2081,66498483964537087903039633),(2082,66196547657538609962229900),(2083,1085494517749383337),(2084,702640713217089569),(2085,62870636662092568835793031),(2086,113643491624268673533354039),(2088,6973711525362110013470),(2089,1080925489729904671),(2090,1080987066475348001),(2094,1080962878159519856),(2096,111829881506892948957519927),(2098,9298212975316300472413),(2101,1966267),(2102,1035951070201561121),(2103,101716571005067),(2104,72544219934816898037104779),(2106,16107659376),(2107,9298140900131283918875),(2108,8855405529915917942896),(2109,1080947480969617441),(2110,123155906756641),(2112,8043613682685285965914),(2113,1116976276981882958),(2114,9150422813660022513722),(2115,106394622395774242019573792),(2116,9298275989428407902297),(2117,9298275991627162722397),(2118,534854175943384603354314457224),(2121,1116994974383554617),(2122,1013406134097363089),(2123,8855139800492855271457),(2127,74961665925842512922214550),(2128,8855419042361449373723),(2129,8043618171432042995739),(2130,12654984380961251581974),(2131,284752808613717738307371589657),(2133,1040455771018895529),(2136,12617964804669589348383),(2137,7896044216647773003834),(2138,986376289995858059),(2139,8523224525001301680266),(2140,824246703410520199),(2141,986388934446801043),(2144,86871888756769),(2145,1950091627960090650),(2146,11585046203638290464813),(2148,614090803336724207551904940176),(2149,16107405340),(2150,8043618171438351753274),(2152,6862891440529069260833),(2153,93469629595694),(2154,1013430875927601309),(2157,846820508149126327687409426454),(2160,8486484144393913065499),(2161,1135030259721445407),(2164,15436873824),(2165,2398324455051618361358),(2168,129205167022126),(2169,8486484127351483146333),(2171,1008908581313396769),(2172,86871619936289),(2175,66497856833785376934101137),(2176,824246153520504977),(2179,9150422813657874776121),(2181,981886983951990811),(2183,64986551913254707258335368),(2184,8043618172539877081231),(2185,7748470262960195641433),(2186,86871284777103),(2187,1116992773749678110),(2189,5829828728713110102049),(2190,1117024661197946937),(2192,824246153520562329),(2194,203417369329699),(2195,96718677800160054364004384),(2196,15436824666),(2197,37781330205429360616488985),(2198,1917158),(2199,1085463728873414795),(2202,1135026959375114318),(2203,64987511238522682488291475),(2206,824246153520488583),(2207,1040432130981806131),(2208,111834013960417611940257874),(2209,8276094665860160089353458796740640),(2210,64475265903537215234865257122017591328),(2211,262473513392673069347169959946),(2213,9150296712868308394014),(2214,9298212976973085073594),(2220,8855148809891133005857),(2221,1013410532143874201),(2224,1121528813870227632),(2228,48362899556348220757033024),(2229,1080950781652107297),(2230,1085458779393343534),(2232,104576326557677776622018591),(2234,309512515282083774287235506198),(2235,5801393134317497642352485331558432),(2238,10469859356),(2239,12986944727638216368160),(2240,1080982672254353543),(2242,9150643526327190954077),(2247,788217906391654539)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2479382 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x28aa3e8d05311cd 0x8345df47dd973e 0x28fa3f0c3a10242 0x405c1b047f3872e) (w 0x2bc450c47f59432 0x3f607e88a69033 0x23044fc819709f9 0x7e41e5822d046a)) (q (w 0x27a44eb84dd0276 0x1dc471144fd8f86 0x265c53782210bba 0x8d40fc47719182) (w 0x4ec3e1877113f2 0x270a3b8c13b16d6 0x27e4537858d094e 0x25f45808c19045a))) (q (q (w 0xe3426e84fd0a4e 0x1dc43ff8ae71582 0x13f64eb87c313d2 0x119c3a7853f1a19) (w 0x2c642c68195094e 0xe345738ac109ba 0x12f453785dd0ffe 0x8b411a88c113f2)) (q (w 0x31844e181f90402 0x275c27e81372032 0x27a4503891b01aa 0x44b0813b0f86) (w 0x2b2c1518a18826f 0x27e425e8a6f0bba 0x242c10082351182 0x31844be81f916da)))) (q (q (q (w 0x265c3e182ef022a 0x406409b89610276 0x65c19990c2826f 0x105440c880919d6) (w 0x12f405785dd20d6 0x7fc4fc88c114de 0x456c89082010466 0x2c00381371a7e)) (q (w 0x4de09d87c313d2 0x4ec09b80f30fe9 0xa8e58e8a2c832b 0x23043e189e90b52) (w 0x28b2253c137034a 0x137401684fd8e3a 0x275a293c33d13d2 0x24c391852708d2))) (q (q (w 0x1c81d897d01ea 0x4dc0d288c10f86 0x149e253819512c2 0x1fdc559917f1d61) (w 0xe3429fcbc30f5e 0x270c4cb8ceb1736 0x2584253852713f2 0x6944be88c1032a)) (q (w 0x1c09b81892076 0x334209bc7c313d2 0x8bc7d0419584fe 0x21548a08c94894f) (w 0x2bcc3ff8117110a 0xc25384bd0a86 0x137444e90171432 0x4dc83d89d70baa))))) (q (q (q (q (w 0x6943e189e9071a 0x28b42e38ca88a4f 0x275c38183a5181e 0x124c17343a5913a) (w 0x17fc38e8e9514ea 0x7e407283a51456 0x34fc4b0800b0126 0x149c4fc81a50462)) (q (w 0x275c3e189e909ba 0x4062072c137071a 0x27e407282e7a12a 0x4062072c1a50a4e) (w 0xb9e17380ed14fe 0x45c1a5c34b0fe9 0x425c3f584c71186 0xb9c4fc834d14de))) (q (q (w 0xe344eb84dd026e 0xb9e07287c313d2 0x65c50c8b83015d 0x7fc1a5897d19d6) (w 0x2c003814d132e 0x21dc10b87c313d2 0xb9c4608137113a 0xe8407e40af81ca)) (q (w 0x258443b8217132e 0x221446084150697 0x275c17380e5015e 0x2be09b889d071a) (w 0xd2e1be81290695 0x25f41a587f512c1 0x2bc07680f32076 0x275c07288c105ce)))) (q (q (q (w 0xe3409b889d000e 0x162c1f583d2815f 0x450418b831508d6 0x21546c78411095a) (w 0x1ffc3df87570fb2 0x27e425e85df1012 0x10544e18997140e 0x28b2072c8770006)) (q (w 0x28ac38e88c1179e 0x1fec0728c330462 0x29c100853d085e 0x14ec1cb8e830112) (w 0x36e45408d3f0a6a 0xccc07980f7082a 0x24c80087f50006 0x1f0c4f490171432))) (q (q (w 0x53c1c68137113a 0x65c16440e5815e 0x265c4608ceb0742 0xb264be82010462) (w 0x28ac38e86ab1459 0x7e446080f51866 0x1f0c4f482c91c62 0x53c1c68137113a)) (q (w 0x400407c897d0126 0x3944b080af0016 0x14fa164d0170006 0x425c0c482e799d6) (w 0x38c40fc88c114de 0xe3409b87c313d2 0x3e44be89c3029e 0x2584057800b2002)))))) (q (q (q (q (q (w 0x27e480b800301ca 0x65c173434b8592 0x25f44f488c114de 0x168455b8d3485cf) (w 0x12f41d084fd069b 0x8041738925132e 0x25f416489f90696 0x24c800800301f2)) (q (w 0x2c00389c3202e 0x4dc44e87c313d2 0x3944b080af071a 0x3961d08768815f) (w 0x3e64828a3d1285 0x44aa09bc0951385 0x1f02164c97d2142 0x42844cb800b20f2))) (q (q (w 0x25f43e180af11ce 0xbec3e080028697 0x27a405788e72142 0x265c4be83e90f86) (w 0x1ed466b83ea874b 0x14c32f83ad0752 0x28fc17f889d1476 0x45c09e81e50d7e)) (q (w 0xd2c4eb84dd074a 0xbec001838d140e 0x2bc47390a107d2 0x1f0c4f4899712fa) (w 0x45aa029c2a320d6 0x14c106889d0c12 0x14e4cb80af11ce 0x254045865b18bd)))) (q (q (q (w 0x41840f58f55011e 0x27a448d897d2142 0x2e7c3d9408f826a 0x20ac41c808f0e42) (w 0x1fa4573877b162a 0x11e426e8de50fde 0x15dc27889d71456 0x27a406a853d0aca)) (q (w 0x258405788e70f86 0x182443b838d00a6 0x166c8b58648811f 0x27a41c684dd0c12) (w 0x25f40298961026a 0x1f0c05788e720ea 0x356047823b0bde 0xec210845b0cf5))) (q (q (w 0x4fc09ec81f054a 0x182404780d513ae 0x25f2047c0070476 0x352c510833d0e56) (w 0xe9c4e180950d36 0x35610585631456 0x17bc11dc70f1431 0x14c4b0838d01aa)) (q (w 0x239c047889d10ee 0x192420a40d5815e 0x14c4b088ff0b36 0x23c44e88770416) (w 0x275c26e80af11ce 0x1f0c4f4838d01aa 0x14f409b8a56854b 0x3544eb82a50bde))))) (q (q (q (q (w 0x1f0c4f488770416 0x239c047889d071a 0x41ac85040d5815e 0x1dec3ce88e71846) (w 0x23fc29e8cd90fde 0x14c4b080af11ce 0x27a41c6808f113a 0x4de06a81710f86)) (q (w 0x35409b86d113ad 0x1f0c83a82c881ab 0x4de05788e712c2 0x82e4be90a119d1) (w 0x82c39081371459 0x80444e89970742 0x258404788ff01aa 0x2bc473838d00a6))) (q (q (w 0x242c5e140538f86 0x14c818872112fa 0x23e3e180af11ce 0x40c40f287730f56) (w 0x2bc47387c300a6 0x194c3958a2081ab 0x1ce48178996826f 0x1b942c8897d026e)) (q (w 0x27a406a8a2d0b52 0x212c58a87ab1182 0x14c81881e50ee6 0x11f405788e70f86) (w 0x17ca06ac0af00a6 0x45c11f85650c1a 0x35409a89d711fe 0x28b209bc0af11ce)))) (q (q (q (w 0x14d426b883f011e 0x32e43b987ab162a 0x270c09b8877040a 0x14c81888c113d2) (w 0x275c2b281170f86 0x239c06a88ff026a 0x24ec5ec408f815e 0xc69a8b83072e)) (q (w 0x1c149809d01ba 0x456447390311236 0x16a44cb902f015e 0x23043e189e9145a) (w 0x270c34d800b20f2 0x2584029906b12fa 0xac4515409d811e 0x48c36d8b9f113a))) (q (q (w 0x275c26e8cdf1592 0x27a451685a9013a 0x1f0c47390311182 0x23c4b0899722b2) (w 0xe3458e80af00a6 0x23e09f853480a7 0x1d3204ec001104d 0x43a740d58002)) (q (w 0x81600087c8826f 0x1f2a105c00115f1 0x420f42938002 0xb260008744854b) (w 0x1baa1a5c0010e91 0x46c243a58002 0x105600086308753 0x3e3220fc00119f1))))))) (q (q (q (q (q (q (w 0x4021447d8002 0x13c60008fbe8087 0x682293c00119f5 0x48a141a18002) (w 0x14fe00087968a77 0x4512000c00105c1 0x87446042c98592 0x162e0e490a285c3)) (q (w 0x5b2306c1e31e89 0x1a3432b416d8baa 0x84e1098a2e8c63 0x288a32bc73b0ad9) (w 0xa0c595420f841e 0x29f443890c08cb7 0x1a362d78b748cbf 0x1bae7518eb71c11))) (q (q (w 0x1a615c82e500d1 0x26544bd91271449 0x23b215cca2712be 0x21f220cc9ff0832) (w 0x2aa410886210836 0x14144518565133a 0x109c21088ed0402 0x27fa20dc8ed21c6)) (q (w 0x2674554821502e2 0x1414451842d11da 0x8444ce41718836 0x5c6476817110fa) (w 0x106e2fd86d71941 0x292a210c27f1c51 0x14160598eb90452 0x1e1a2fdc2350de5)))) (q (q (q (w 0x192a36bc639010e 0x3682325c27f064e 0x1cac64946f3814a 0x37a200dc7230036) (w 0x36b4387cb590d3e 0x1c8a39dcb471842 0x6c53580071656 0xe54610474584fa)) (q (w 0x1ca44f6474984fa 0x2ff439491768e9b 0x1d3c39488928e9f 0x25c08b8a490e9a) (w 0x23ac5fe88ec8e9b 0x1d3604b874d1102 0x362429e90db2215 0x190c8bb83951a82))) (q (q (w 0x293c3a68c510c36 0x1ed43dc8a3b15ce 0xab40028e1f0822 0xc2418680970e92) (w 0x45c0a98159028e 0x6c535830b0e8a 0x2a4469b400584fa 0xccc1ca82af07d2)) (q (w 0x141cb82ad071e 0x1d140ac830b0e92 0x6c5358309061a 0x1617789fb04fa) (w 0x27ec57d86950f9d 0x143ae8da1126e 0x1d140a3815305de 0x1c8c38e827d0036))))) (q (q (q (q (w 0xf3402783ce800b 0x27e4304889c8037 0x45648b58215041a 0xc2a027c99711ce) (w 0x3f3420741478112 0x1e4c6198dea82b3 0x4dc2c986ed09ae 0xcf434f80250952)) (q (w 0x4ac08b81e70026 0x246c16689c303ca 0x1eb41e387f713d2 0x44746468097120a) (w 0x1ed4206839906fa 0x2f0c3d787790f52 0x4e850897d02b2 0x1d2c3b0808b09e1))) (q (q (w 0xbdc1cf83990026 0x1ed40f381e5081a 0x5643d787a90ef2 0x25f448d8a071786) (w 0xb5c39c4013a142 0x1c8c73e41e587da 0xbde053886884fb 0x2d1c319876f03f5)) (q (w 0x89c10080a7060e 0x1a5460188af044a 0x261c11282270436 0x58c2ea907d044e) (w 0x86c1138b3e8437 0x240c34a88068437 0x37dc7ce8010844b 0x87c53e82010846)))) (q (q (q (w 0x175410d87fd10be 0xe566fb9168871f 0x29f41008b3f0846 0x108c59f4399843e) (w 0xe640a0813b11fa 0x29f410f838f0452 0x50610d85d50ffa 0x318203cc07915f9)) (q (w 0x2abc459438f8276 0x4ec1c780030d46 0xc0538dba8733 0x22ca1cfc9030d46) (w 0x35b400186a31eea 0x8041cc839f0402 0x1e41108e1b0ffa 0x5042ea821b0ffa))) (q (q (w 0x1a5448343998402 0x463c11243c79736 0xc1c783c71bee 0x80403c8399202e) (w 0x175410d87fd0282 0xe3e052884680f3 0x1f441938fa32235 0x1a8c00181410d2a)) (q (w 0x18cc03c85d502b6 0x1a5400187d1064e 0x17540a0815b0d46 0x854468439980f2) (w 0x1cc88d43c792d2 0x43e410080cf2096 0x175453e838f0866 0x58437c86ce871f)))))) (q (q (q (q (q (w 0x18ac1c74161993e 0x2c621c7c5d514fa 0x1f721f6c3d1158a 0x1b1a207cbc90d2a) (w 0x15ec64f44338c2a 0xe6c3394615a2c2 0x297c4c3439b8c72 0x40f2321c3e9033e)) (q (w 0x31a2339d1610af6 0x1a7c87941218242 0x1852376d135055e 0x44d2339c67306e6) (w 0x1be634985a103e2 0x36e23a2c3a70241 0x2ecc1e943918722 0x214419e87499506))) (q (q (w 0x1ea40f3808910f2 0x410468e8a3b0f3e 0x224448474b930e 0x3e5c33e8397165a) (w 0x1d3613f8c51061a 0x24123a2c33d0e89 0x14fa3a7cbc3151e 0x94637876989e2)) (q (w 0x249c50987791566 0x3d3c1e947718b42 0x1e1e3d287af1506 0x9cc1568a311b95) (w 0x79c0448309060e 0x41044c387870ef2 0xc1e4a8833d138e 0x82c25284f103d1)))) (q (q (q (w 0x1de45598dc70bba 0x104414a8708894b 0x129625287bd1082 0x25a23c3c32b208d) (w 0x4e23c9c98b033e 0x29ec524809b0696 0xc47da4025804a 0xc9c1c7409b8292)) (q (w 0xd2e2d087b08273 0x243a0bdce3102f5 0xf2c6e18e271816 0x187c65f438f96ee) (w 0xb4c68743cb8ab6 0x423450e85348f2f 0x15a40a480328f3b 0x1ece2b28b448067))) (q (q (w 0xc3e0c6a30181 0x28e05182011bee 0x5540fc80190f66 0x159405147b38402) (w 0x55410087b31f6a 0x125c06540198032 0x640fe40a381a2 0x3e5200cc1550402)) (q (w 0xaec0018b3d0446 0x2ddc0fe88590156 0x6600c81550402 0x307c4328217115d) (w 0xc351815a81a3 0x1fc06680a50f67 0xc43f18201085a 0x10f45bd40a594fa))))) (q (q (q (q (w 0x1fc03e84250012 0xc427280cc887b 0x17cc53e47c98402 0x1f2600c82010f92) (w 0x1f243e5c5f320f9 0x1f2a3e4c0190402 0xca3e5c0190402 0xce2f6862103aa)) (q (w 0x6140c0810b0879 0xcc53e80310136 0x8043e487cb0292 0x17cc3f140338032) (w 0xce00c82010066 0x2920eac3c712e5 0xce00c80330aca 0x41f4052c6d10eb9))) (q (q (w 0x6401983c78406 0x159431085ee8067 0x8043ae8a7d2182 0x10f6019845b0032) (w 0x41f422dc6d10405 0xc600c843d0062 0x64052c0a50405 0xc2c14f867c887b)) (q (w 0x5248c0430b8612 0x1e7421e86750aca 0x80421e81490aca 0x7b2003c031000e) (w 0x122c68c86911cca 0x61414f867d092a 0x1d6421280a30136 0x42c315804f09ca)))) (q (q (q (w 0x41f401881490302 0x80453e80330fc6 0x13a018c019000e 0x28e0ad809b8d2a) (w 0x29f4018855f0c56 0x64019800720fa 0x13bc0d78598800f 0x6a4348804e8033)) (q (w 0x42420983ff05d6 0x7b4032904503ba 0x9bc03987290366 0x41f400382010032) (w 0xc63988a7d0fc6 0x18ec21d862b08c5 0xdc34a90e913f2 0xce0ad8a7d20fa))) (q (q (w 0x1a8c3e881390005 0x56c53e80330d2a 0x16c42de842d0b76 0xce3f1803120fa) (w 0x40c2d8842d0921 0xc42de8033027e 0xc653e87e320fa 0x1062019c71f02e1)) (q (w 0x104a018c0310e3e 0x1cc03281dd0212 0x4e42ca85308273 0xdc06680cb08a2) (w 0x11bc822842d084a 0x41f4100807300c2 0x1863988a7d0fc6 0x16f42d880370e7d)))))))) (q (q (q (q (q (q (q (w 0x76c1b482e8806f 0x40c2779137006e 0x1c100806104de 0x1cc453e87e320fa) (w 0x6cc0d7826e806f 0x1f8c0188033006e 0x16240494031800e 0xc42dc87290402)) (q (w 0x80c37e90c08067 0x17ba018c0310066 0x2bf2019c5b9068a 0x16cc26485c9183e) (w 0x8042f78c0d0be6 0x3a7460f88fc806f 0x156c22e87410c9a 0xcc6da8007006e))) (q (q (w 0x8040fc814502ae 0x86423482ba8067 0x6ec0d58b911016 0x8046da80070066) (w 0x14ac2c482248067 0x8046da80070376 0x7e201bc03309da 0x1c40582191b8a)) (q (w 0x307a030c2011b6a 0x8040308aa3216a 0x85c85a886480c3 0x22bc47e8aa30576) (w 0x8046da800700c2 0x43541a086f080c3 0xdc0308aa30b72 0xce100803309ce)))) (q (q (q (w 0x371463086690005 0x8a411380110ffa 0x36d4003890f11fa 0xde01880330402) (w 0xc0a286ef0f81 0x3daa030c201231e 0x463c00187fd0436 0xcc01b80610402)) (q (w 0x11fc48740378062 0x87c0a281f7013e 0x36d4003803706e2 0xde01880330402) (w 0x6ec0d5847f172d 0xc46da8033006e 0xb12018c0070402 0xdc40a2821f18c2))) (q (q (w 0xde100817b0067 0x1860a2816d1d19 0xc66e84eb0cd1 0x1840038c610abe) (w 0x32c0b683568197 0x32e01b80330402 0x1bbc0a2821b0ff9 0xde01b80330196)) (q (w 0x33406782a10079 0x32e0d38798807b 0x173416d84930079 0x27c03980cb00ae) (w 0x1c100814500c2 0x1861008e3080af 0x3e42065c0070cd1 0x23f4481816d18c2))))) (q (q (q (q (w 0x15c377800700c2 0x5ec0198031006e 0x127201bc0330402 0x30202bc00700c2) (w 0x80401b805706ba 0x2c4431040338066 0xde22e85ef00d6 0x11a4545850b0849)) (q (w 0x34415d4057828a 0x17bc01b805700c3 0x19ea02bc20108ba 0x1ec1e541398402) (w 0x23f203dc565034e 0x15940b3807b1c72 0x8042e28e310bda 0x3440b3407b800e))) (q (q (w 0x52610085f30aca 0x1ee0a4807b0271 0x2db46818ef31689 0x88c15d8dc50aca) (w 0x23f4008826304be 0x461008e31000e 0x4e65b685890dc5 0x15409c85c500ad)) (q (w 0x80400881a71daa 0x3d4234401180f6 0x340c0fc805d038a 0x8040088061028a) (w 0xf0a008c0330062 0x60c01a8e4104c6 0x3374287850909d6 0x8046eb80070b92)))) (q (q (q (w 0x15942f981450aca 0x8042f940578402 0x4e67bf800280f7 0x526003814f073d) (w 0x3e9a0b3cfe1202d 0x59c30f8b3f0432 0x1ec0a48a7f0006 0xf5a02bc0570576)) (q (w 0x984403868f0cda 0x133c003825704a6 0x53c0fe41498c8e 0x2d4a0a4c2010292) (w 0x19b479d4167829e 0x98412f868f0d3a 0x59c12b825304c6 0x191c0a480a70006))) (q (q (w 0x117426780070b92 0xc402b84c51d7e 0x11202bc0110066 0x117432380bf0176) (w 0x8040058e41098a 0x4426780572032 0x15942f940458066 0x117403b803c8177)) (q (w 0x1c05d85f30ac2 0x15c0228201013e 0x116c008c0330022 0x81c46840338c12) (w 0x1a543eb4045915a 0x1de8ac805795f6 0x133c008803312c6 0x52634a916a8067)))))) (q (q (q (q (q (w 0x1cf43ae90c10cea 0x13e2019c0110066 0x109c249849713a2 0x42c032826e82cf) (w 0x59c21285751b7e 0x29f43f180070402 0x3e42032d07d0296 0x9bc8888063165a)) (q (w 0x7b4391806501ea 0x56c01887310d36 0xcc22880070886 0xb7a031c5290022) (w 0x18c20c80658e3a 0x18e008803302b6 0x5b62af862b0135 0x41f40a580630a6a))) (q (q (w 0x44019815b14fa 0x29f40b6907c80c7 0x1a843d8416d82b6 0x21543ab88491416) (w 0xcf436e86c91062 0xfa429a872309ae 0x23743d58a0a82e3 0xcf479983990f42)) (q (w 0x45c09f87230746 0x43c0ea907d02e2 0x4420c80bf0062 0x1344341816082e3) (w 0x39ca0c0c495084a 0x2fb41b981c10826 0x2a5c5b487130216 0x41f4018820114da)))) (q (q (q (w 0x6a600880330fc6 0x6a431c86950f45 0x6040ad813f0e46 0x18c0b68171103a) (w 0x29f422880070886 0x44019907d0fc6 0x59c07a84f88303 0x1c8c62484d1084e)) (q (w 0x5c440e81810a6a 0x110c3f1907d0402 0x18c0b68451000e 0xb7c00880330062) (w 0x18e008803302b6 0x56a0b3c69520a9 0x18c008803300ca 0x44019816c80c7))) (q (q (w 0x290c1f08fc480cb 0x1c7462481c104e6 0x2fc274850b060a 0x19140cf862b064e) (w 0x14c446e89f9165a 0xe6416080a10a72 0x1a8c83681ed0006 0x80434a869f0d36)) (q (w 0xc408781d520fa 0x1cc032806302b6 0x29f43f1800704de 0x14e20b6c0110066) (w 0x18c032816d027e 0x18e008803320fa 0x56c53e862b139d 0x19600880630066))))) (q (q (q (q (w 0x2d540b6c399157d 0x4483e898d168e 0xce019806300ca 0xf1a031c11103b1) (w 0x80405d40658022 0x19603280330177 0x56c088c69f20d9 0x196008806502e3)) (q (w 0x5bc069831f1fd9 0x410a0b7c0730212 0x2d5429a842501ea 0xdd20c0c13f0206) (w 0x1a6c0f6866d0c3a 0x33c0588af10786 0xdbc007841305ba 0xd407a80f703ae))) (q (q (w 0x207c29a85390306 0x19401980070402 0x56c081813f0016 0xc9c7dc40b18022) (w 0x3e440ad8695009e 0x56c03580b101ef 0x109403f8499091a 0x4401886210b82)) (q (w 0x15a424840b196aa 0x56c39182de8307 0x59c34081ec8353 0x6ce0ad81af8d36) (w 0x204c35d89150831 0x1eb40b38a4f064e 0xc57880bf1786 0x6cc24f84770d46)))) (q (q (q (w 0x75440e815b0352 0x15ac0c480f307c2 0x7640f0853d0aca 0x1094058807f0302) (w 0x4401882010306 0x2d5409f800b0066 0x4f2058c10300ca 0x8040588a7d0aca)) (q (w 0x236409f8011000e 0x1ea058c011027e 0x44bc001407b8066 0x59e36a8832827b) (w 0xc05f80a11659 0x32c4351833d055a 0x59c40e86dd1752 0x43c53e8215033e))) (q (q (w 0x56c00380b104de 0x10640ea83e90b36 0xc40358ae50b82 0x4403d87e300ca) (w 0x23741cc8b3082cf 0x1ec03280b102ce 0x5b44c641678022 0x19403d80b102ce)) (q (w 0x4403d80a282cf 0x60e34a815a82db 0x309c35e911109fd 0x6d406741a98652) (w 0x32067c1d92222 0x6a406781090f0e 0x56c019820102da 0x1c058826f00e6))))))) (q (q (q (q (q (q (w 0x4403d8a7d0fc6 0xc6032803102ce 0x612032c3270005 0x33e01a80d3053e) (w 0x2c413780a10f65 0xc42b28a7d000e 0x16c24f40a18022 0x3dc53e87e300e6)) (q (w 0x3340ad8177035e 0x9bc21280730142 0x157c2b487e314fa 0x80405880310aca) (w 0xc60198011000e 0x375202dc05d00c5 0x892031c3b100e2 0x24dc02d869500a6))) (q (q (w 0x187c03f8321007a 0x1ec22e855b0ac2 0xc483e82030eba 0x1c10080110066) (w 0x4241fb81d68023 0x7b42f18ff08063 0xfe4265826f0e56 0x44003820100fa)) (q (w 0xce53e87e320fa 0x56a01ec32b1369 0x10b401ec03d053a 0xcc00680350402) (w 0x1f8c0088a7d20fa 0x41f401a803c80a7 0x1f8c53e8033001a 0x1eca01ec0110402)))) (q (q (q (w 0xd4100818720de 0x41b202dca7d20fa 0x114421d80cf02de 0xf402d810b084a) (w 0x29f4019800d00a6 0x41f43f181b10062 0xa7203dc2010022 0x10940ad807b0072)) (q (w 0x14c01e805b0216 0x6c4018800d14fa 0x804008907d0fc6 0xa7c32040398066) (w 0x7640078035221e 0x6b409f81030062 0x1c100803904de 0x29f43f1907d0022))) (q (q (w 0xd2408240318066 0x124401a8425001e 0x1cfc0d6813f0206 0x1cc03f826f085a) (w 0x1f8c53e80330062 0x44003820120fa 0xc40b180a48063 0xcc05d82ba8067)) (q (w 0x26c4c340338062 0xce0188033099e 0x234c43881490e79 0xce01990c10062) (w 0x151c2b28b8f00ed 0x8ea01ac0310066 0x17cc1b580350cea 0x8042a385650bde))))) (q (q (q (q (w 0x4062018c0330062 0xce0088031022a 0xc1008dc30195 0xd60088031022a) (w 0xc8439680370cf5 0x30540fc814500c2 0xc401980350372 0x7e2019c2010022)) (q (w 0x87c0a2838f0c62 0xc4003820106e2 0xd5a003c0330022 0x1ff442c817b044e) (w 0xc40198007164e 0xe7a003c2010022 0x8bc5bb8e311eea 0x4ec7ba880e8023))) (q (q (w 0x694407403183f2 0x22fc70d8031034e 0x7b434c80d70442 0xc610085d5132a) (w 0x65c019c04707a1 0x13bc0a78534806b 0xe65598542806f 0x1ed441c8c431759)) (q (w 0x18da01ec7030062 0x25ec6e582910c32 0x289c10288170e42 0x177c36e844b0902) (w 0x2acc385870d0dbe 0x1ee43de879f149e 0xc43548a030f6a 0x3aec0014047932a)))) (q (q (q (w 0x14e186827305ea 0x1e7c5598caf0079 0xa01ec0310f4a 0x372c13982f5021a) (w 0x1aa4510803d061a 0x9ac1be89950062 0x16c390897a80b7 0x419439682b880b7)) (q (w 0x11c5d6805b00c3 0x16e018870306fa 0x11c79d804100c1 0xc43548a210e06) (w 0x16e02d837d132a 0x2eb418690472259 0x186018870306fa 0x1c840298dcb12f5))) (q (q (w 0x1b6c36e8a270e86 0x16c03084af14b6 0x1aa4510859b007a 0xf84381837d175a) (w 0x26540188047120a 0x27bc6b489de807b 0x1e02023c8b71316 0xadc00140538d3e)) (q (w 0x186391883480b7 0x1e92039d0a519b1 0x429c79984a30072 0x1de55a83648073) (w 0x29744c48ffb03d1 0x25c4809898280f7 0x13742d086488137 0xc4d78b3e8143)))))) (q (q (q (q (q (w 0x2c660b86ce814b 0x2ee34f8cc113c9 0x3e22065cad10005 0x304c7fe8aab0a22) (w 0x26c4b940cd80fa 0x33e65680028137 0x3cfc367869520b9 0x35e2038a1a81a7)) (q (w 0x3bf207bc18d19bd 0x9744f441039672 0x25bc6608982820b 0x42e04b897112da) (w 0x23ac88b86a911cd 0x4d460e413f91a6 0x255480288aa8293 0x4d407b414f838e))) (q (q (w 0x59e4b288c51e0e 0x34cc0a784ab2161 0x20bc3bd87ed0fee 0x59c36e86c51062) (w 0x524455414f89ba 0x169c2d490cd013a 0x27476b8b18813b 0xbf430082711022)) (q (w 0x13740b3814f0c1a 0x1d3c0e388aa813b 0x20b20a4c3e91f1e 0x2470a414f87d2) (w 0x59e1858db88013 0x2bc20b6c3bb0965 0x33f2077c0ef069e 0x9d20b7c4bb036e)))) (q (q (q (w 0x2e0c00141779f7a 0x9fc1c8816682f7 0x28cc1f48bc282cf 0x23fa0c2c99b12ca) (w 0x45c5c141878cea 0x6a61688708831b 0xc4c10686751125 0x311a0d7c98b03c6)) (q (w 0x170a0d9c60d031a 0x2f945de836718da 0xc9c7d18c4d0606 0x2caa0dac27f1452) (w 0x45c0dbc167222a 0x9fc0f188630426 0x42c4c185a1036a 0x42e4b9897b0e3a))) (q (q (w 0x226c365814b227d 0x12b42ab80970b0a 0x12ec496809502de 0x1dcc41586a30006) (w 0x1e1413887770fb6 0x28ec3ff8c6f0416 0x167c501859d1492 0x1a6c308819f14be)) (q (w 0x43416e805e82df 0x2f406183031d46 0x9fc32583271b42 0x30ac889405f8e3a) (w 0x24b40b78117017b 0x166c0fa805f10ea 0x20d43168a5f085e 0x78c38e85f70ba6))))) (q (q (q (q (w 0xc085819f04fe 0x297a02fc69b0d46 0x2f2086c9fd0a5a 0x24b44ee80bd8296) (w 0x4344ff887d201e 0xe5c200416f833e 0x1dcc3d591751416 0x2f944ee41b99492)) (q (w 0xf4c1f28333082e 0xe5c156840d0822 0xc9c7d18c4d0606 0x27fc493816f18de) (w 0x293c3da87ff0372 0x1dcc3ba8a3b0f56 0x1c435286111492 0x67c02f810d04fe))) (q (q (w 0x1a6c35180030216 0x2244059876082df 0x44544938a130516 0xf8c2e18089072e) (w 0x36e459583e907ca 0x2e0c578839102ce 0x78c514816f022e 0x67c13f80710d4a)) (q (w 0x1a6c35180030216 0x419452f40b380be 0x17c059816f8ba6 0xc34d810b033e) (w 0x1534252405f8d46 0xfc41f9819d0aa6 0x16845ba8a5f1282 0x424c0e189830dba)))) (q (q (q (w 0x23dc4b489811296 0x1a94308897312ea 0x20d48c28a5e8167 0x26467a410b93fa) (w 0x14fc29a84f109ae 0x25c29e8553185a 0xf408b812b0262 0xe8c2ce8c6915d6)) (q (w 0x280c6ae8a5f067a 0x1a6c38e85d3122e 0x67c0858075033e 0x5da01ec05f0166) (w 0x1e942088dcb051a 0xf941f187710f7a 0xcf41d1874f18d2 0x16844938a1312ce))) (q (q (w 0x1d60cf86a314be 0x255c04cc3e90e9d 0x1d60cf807513fe 0x2674085c5a114bd) (w 0xf40868075131a 0x184402f80b3033e 0xc0c62982c2807b 0xc9c13f8c6b189a)) (q (w 0x164c25489d880bf 0x17c05f81350e0a 0x75440e84dd033e 0x1c063865f20fa) (w 0x1a8c00181e3007a 0x25414a8b40807b 0x1c243858863089a 0x36c04b8843036a))))))))) (q (q (q (q (q (q (q (q (w 0x9fc352861115d2 0xfcc1f886dd11ee 0x2cac0da91148167 0x9fc08b8f5702ce) (w 0x218c51d8cfc821b 0x25c20681b50f6a 0x441c0868ae90166 0x2ce4c081e31112)) (q (w 0x43346768f831d5d 0x1b740598675115a 0x26044bd871d1306 0x4360d48a3e8167) (w 0x3c947cb8f410565 0x210c086412b84fe 0x2fdc3a140db81b6 0x2e0c1c88e1507c2))) (q (q (w 0xe5c06d81171926 0xfbc31784290256 0x17dc41a87fb1a0a 0x6e206dc27f0e3a) (w 0x4360cf83e9031a 0xccc33a82fd079d 0xe5c1d88f251146 0x74c0da80ac8257)) (q (w 0x9fc18483031d46 0x1dcc3d5812a831b 0xc9c22c8a7b1122 0x434519818d061a) (w 0x67c06d872f000a 0x1a6c0f180710166 0x2ce01e86a30006 0x1c2438588151ee1)))) (q (q (q (w 0xc5418b8a4f0efe 0x43ac5a08775066e 0x1b44431809519fa 0x222447f879b012e) (w 0x23dc4ba86a50cea 0x22b48668174812b 0x1c744c186dd012a 0x26044bd894b2126)) (q (w 0xf434d861112d2 0x1c7441a40958166 0xb8c33a889a8257 0x1c746ae8b950e8a) (w 0x1642095c69b0256 0x19d453d8f070952 0x1ebc45087790fee 0x259451981850fc2))) (q (q (w 0x920cec19f1336 0x3b9427088530ef6 0x259c455809d0292 0xec41d181c711e6) (w 0x3392012c19f0d36 0x23cc4b388ab01ba 0x67c17e874f081a 0xcf40c38c68813b)) (q (w 0x1a94012809d038e 0x960ce819f0d36 0x1aac4458675115d 0x944a6899d0e8a) (w 0x2540cf812b033a 0x9601e86110166 0x80432f84cf0ef9 0xc0f1803d004a))))) (q (q (q (q (w 0x43438040258d46 0x1c438d872319aa 0x1c8c4bd403d8006 0x1c6a04ac0250d36) (w 0x1a6c0b7409d804a 0x67c04e87230167 0x22fa04ac025012a 0x339447f80dd0cea)) (q (w 0x1c0415c83e922ea 0x35745ca819f0e36 0x1c8c55f8cd5122e 0x1a6c352803d012a) (w 0x94a01ec0250d46 0x18cc181872301de 0xc9c13f815d1d46 0x27dc2678c78812b))) (q (q (w 0x276100871d0062 0x109206ec72303d9 0xc8426785e518fe 0xc9c04e80dd0e46) (w 0xf4100865f003a 0xc34d81e3004a 0xec468b40258d46 0xf64f688931c56)) (q (w 0x45c16081471531 0x36e43ca8255061a 0x420464b8f25189a 0x7240d9409d84fe) (w 0x154451d884b0002 0x2b643da87b70ab2 0x224c01e83b11a6a 0x27bc36e83e9013a)))) (q (q (q (w 0x278413f871d1452 0x201ec9ed12e2 0x212c2c583a908fa 0x4c43a7844d0a06) (w 0x74456c8b750f6e 0x1b748938bbf07d2 0x25541d1871d13de 0x25c44f08909007a)) (q (w 0x6bc087403d93da 0xf4391409d83c6 0x944c58581013a 0x2722012c6a30006) (w 0x25b44e38951224e 0x2f4841403d930e 0x52c1c8409d938e 0x311435e888f0e9a))) (q (q (w 0x78c43f8a7b095e 0x311444740bd92da 0x45c0a586b51492 0x2f404481670db2) (w 0x26e44e3896d013a 0x2fd464940bd84fe 0xfbc05e8e1503a6 0x39f4001827f0ff6)) (q (w 0x442c4c3871d0bee 0xa05ec02503c6 0x442c05e80db1d86 0x940f1898712da) (w 0xc34193874a817b 0x1c7473e8003060e 0x940f1896d2216 0x1d3c4a840bd817a)))))) (q (q (q (q (q (w 0x272405283e9021a 0x261c4b6910b138e 0x43400140db83c6 0x36a077c2fb01bb) (w 0x1c6c05ec025017a 0x261c07789c8821f 0x44d433a89b88257 0x27041aa87c51166)) (q (w 0x1c8c3d48ac11096 0xaa43da87b7111e 0xfa40958951007a 0x261c4b6910b1392) (w 0x43c05e802503c6 0x43e33a88a2817b 0x18bc69b8a510e0d 0x1b7435e86b7061a))) (q (q (w 0x34dc62087068257 0x214c42787bf149e 0xfa4095866f0e6a 0x2f44db412b8dba) (w 0x19d43eb40bd804a 0x51e0f1893702b6 0x7c2012c025017a 0x36c4d78003021a)) (q (w 0x3c4c3498b1d004a 0x143c0e040bd804a 0x14d4572818109f2 0x9458e40db8472) (w 0x9430886d300ea 0x12fc045876880eb 0x36c434831b1122 0x154c08b8ae50b82)))) (q (q (q (w 0x2ebc04b89c90a7a 0x1aa4634888f07c2 0x1d143a7825d0132 0x271c4a89041067a) (w 0x1d44e189bb1202 0x2f4789819f03c6 0x1a4c0128deb004a 0x947894075804a)) (q (w 0x24c34a84fc8117 0x2c744e440bd81de 0x9404580bd01de 0x258404c82a28117) (w 0x940458f13033e 0x2f601286d30d2a 0x272404b85c7039d 0x2645758baf111e))) (q (q (w 0x410419e874f0e8a 0x67c05e89c712a2 0x1d4012808b1e26 0x13a03ac0250d26) (w 0x22e03a802503c6 0x22c03a81e30305 0x21241cb86ae817b 0x215479287bf1072)) (q (w 0x1b141f483331062 0x17d45e489c908f6 0x24dc39e810304da 0x1a548008003138e) (w 0x78c26e81910d2e 0x1d400380c7004a 0x9434980bd0116 0x2f240a789c881b7))))) (q (q (q (q (w 0x1a5449b873d04da 0x31c0f18191033e 0x36c05f8693000e 0x1d4012808b017a) (w 0xe3203ac02515fa 0xa012c075004a 0x9fc0db407582ce 0x12c42d685dc8117)) (q (w 0x36e3948024817b 0x154c301813708f9 0x66c0cc824b0262 0x2efc68b81d116ea) (w 0xfa436e80991526 0x11d464b888e821b 0x4c61cb83b10f2a 0x271c2a2809d012d))) (q (q (w 0x12141359070813b 0x1aa41cb81311f2e 0x271c4e1827f013a 0x40e08180028263) (w 0x27220a4c2450049 0x3f7c32f414f8256 0xa0b3c20103c6 0x14bc615416f98ca)) (q (w 0x60e7e58b2c8303 0x31bc2d582d5083d 0x34dc3d88735017a 0x21043df884b1566) (w 0x1b741f488431076 0x226c0a58096817b 0xe5c1d885451b72 0x1a6c05e87090e0e)))) (q (q (q (w 0x1b742fb87fb0c5e 0x3c941998d9a817b 0x36a438383971076 0x1b7405e89c1013a) (w 0x1c7c317870107d2 0x20d42fb87fb04fe 0xc04986a519aa 0x434380409d9cfa)) (q (w 0x357419e83a30e3e 0x20d42e98cd5013a 0x78c18880db004a 0x27606d8abf01b6) (w 0x2f613f879508e9 0xa04ec09d0291 0x139c2304095812a 0x15940a585eb0a6a))) (q (q (w 0xaec0318118821b 0x183c1f486dd021a 0x34143808e150c5e 0x9fc38f861b0ff6) (w 0x20d466a8e7d0006 0x17dc04e80250126 0x91406d8abf01b6 0x17943074063804a)) (q (w 0x43638f809302ce 0x18c04e80db004a 0x46638f802480c7 0x1edc0c58d9b117d) (w 0xcf4482874f0dba 0x20d466a8d5d0e02 0x18c06d811905fa 0x33545df87008233))))))) (q (q (q (q (q (q (w 0x19d46ea88ff0e3e 0x2740128119058e 0x262031c06301b6 0x18c04941198312) (w 0x2afc012824501b6 0x36c04e810d01b6 0x324c0014025804a 0x27601281ca80c7)) (q (w 0x82a086c0251841 0x9a409641498f16 0x1e7c3d4874882cf 0x62e18d84be830f) (w 0x25c0b38d770079 0x214c1d185450f7e 0xc3d88b75127a 0xfa409986dd200e))) (q (q (w 0x1bb20b3cc21055e 0x9487481670e52 0x188c505409d813a 0x1edc3d48ac11096) (w 0x44b20c8c3e90f6a 0x4ca04ec025013a 0x19d444c4199804a 0x12c8a3419b917a)) (q (w 0x6a60128a0c833b 0x6a60d480252259 0xc720d7c66f1695 0x67c00041b38762) (w 0x90420f81c905ae 0x17ac38484cf089a 0x17bc3d4884b149e 0x166c2818605090e)))) (q (q (q (w 0x14f43da87b70f72 0x36a469a8b751696 0x1a942ea81e30366 0x61f486dd0c9e) (w 0x1e5a0d9cfe50255 0x1cdc243873b0496 0x34dc3db884b0e6a 0xeac1f486dd0d4a)) (q (w 0x26ec1f541b5875e 0xf44723804b059a 0x78c803870f03ce 0x214c025c77b0eae) (w 0x19bc2f98735047e 0x193c09586bd0a7a 0xebc1d583e90dba 0x93c363412b861a))) (q (q (w 0x121c16a8d0f049a 0x20c442987350e6e 0x6d409584cf0096 0x1b7432786a503c6) (w 0x6a4086800107d2 0xebc1d58025013a 0x10541fa404b8332 0x133c16b824d0672)) (q (w 0x6cc38783cf0e12 0x121c51d87a9149e 0x140c3da87b90b36 0x36a469a8b751696) (w 0xfa400086750096 0x78c0cc86dd021a 0x44b40d4809d004a 0x60128a19004a))))) (q (q (q (q (w 0x60008025168d 0x17742ed84490a4d 0x276224841e8097 0x43630386050e69) (w 0x4095c7232259 0x948744001804a 0x66a0ccc001042a 0x81c50c81470d3e)) (q (w 0x40128199041a 0x40f2000c025168e 0x1a042bd86d716e2 0x9672487f11966) (w 0x272443e90771049 0x21c5b8419993fe 0xafc7b787f1207a 0x3d220d4c6392056))) (q (q (w 0x1e1c36783271a72 0x6d631c8e490fe2 0x18ac815855d18f5 0x10920dac639036a) (w 0x17dc3fd41b78dea 0xed46cf41b98e3a 0x1b542b385548377 0x15ec62c85348383)) (q (w 0x34c20e1d1610c2a 0xee424241cb8ace 0x1c742fb81b4839f 0x39cc3438678836b) (w 0x40f40438ca5077a 0x74e31c80170556 0xe5c36d81af1ce5 0x40f464f808707d2)))) (q (q (q (w 0x3a7a0d7c01712ce 0x22ca0ecc7190cce 0x271a0eec9c106aa 0x1b744f641e79b02) (w 0x7720f4c6c713de 0x7764258b150f56 0xb20f6c549083d 0x19741f541f18b52)) (q (w 0x134147835f059e 0x3ccc5e183d322e2 0x1e9c3ab8b1503d6 0x1fbc3f486010ef6) (w 0x14f42668cd918c6 0xcf400380c7026a 0x2d8a026c19f017e 0x27da0f5cff10062))) (q (q (w 0x185c03740318062 0x223c5d381e70e1a 0x27220fbc133137e 0x7b20eec9b703ba) (w 0xb6404e41ed8a82 0x176c2ee8d710912 0x1db45598849039a 0xb43d787a909b6)) (q (w 0x22f459290e1106e 0xb64f285a112f2 0x25a04ec1551be9 0x15140df415599ba) (w 0xcf483081e8837f 0x23e277808e839b 0xe20eec1dd12d9 0x20dc4e44039874e)))))) (q (q (q (q (q (w 0xb450f41e99166 0x228c28c89ee840b 0x14e0298514840f 0x28cc4e481290071) (w 0x10cc38440399146 0x83619e86dd1b96 0x84e512806f1135 0x260451986e513d9)) (q (w 0x22fc41b89e6842f 0x2ae43104221944e 0x37a11dc5890c3e 0x195c2b685b51ca6) (w 0x90612b8e1281bf 0xa125c2770005 0xa04001424d8582 0x2ae055800284a7))) (q (q (w 0xa137c2bd0005 0x2a4001427784fe 0x29e05380028153 0xa13fc3010005) (w 0x2d3c001427984f2 0xa2e60080028503 0xa146c45f0005 0xbbc143428f963e)) (q (w 0xa766dd8002850f 0xa150c2ef1685 0x386400142a39cc6 0xace70780028553) (w 0xa15bc5d90005 0x3a8c00142b99c66 0xaf676d80028577 0xa15fcedd0005)))) (q (q (q (w 0x383400142c19cbe 0xb1653f80028587 0xa166cbc50005 0xbbc7a442cf9e5a) (w 0xb5677e800285a3 0xa16bc41d0005 0x2ec400142d99f46 0xb7e3ef800285b7)) (q (w 0xa174cb290005 0x2f9400142eb8c66 0xbee2b9800285eb 0xa180cfa10005) (w 0x19c400143039e46 0xc1e66d8002860b 0xa184cc170005 0x3c9400143119b4e))) (q (q (w 0xc7e34580028627 0xa190ce590005 0xbbc14c43278d72 0xcae64a80028533) (w 0xa19bcd6d0005 0x463c0014339992e 0xd3e84a80028683 0xa1aac2ef125d)) (q (w 0x57400143578a26 0xd76514800282bb 0xa1afc7830005 0x108c001436996be) (w 0x3ee07d800286d7 0xa1b7cfc90005 0x21c00143238646 0x1260248002810f))))) (q (q (q (q (w 0xa1bac3870005 0xfbc0014325864a 0xde61bc8002870f 0xa013c0270005) (w 0x115c00140298052 0xe6627b8002871f 0xa08ac1150005 0xe7400140c98192)) (q (w 0xe9e6d98002873b 0xa1d4c7c70005 0xbbc3b343ab8bce 0x6560ca8002875f) (w 0xa1e1c4a70005 0x1b5c00143c78dd6 0xf4e21080028797 0xa034c0690005))) (q (q (w 0xe54001416d82da 0xc2e1858002872b 0xa052c2ef0149 0x37d400143d78de6) (w 0xe461c8800287c7 0xa002c0050005 0xbdc00140b18162 0x27604e800285ef)) (q (w 0x7aa0dcc1b90005 0x22c00141eb85de 0x73e0e780028117 0xa0c6c18d0005) (w 0x3bbc00141838306 0x2f605e800285df 0xa02fc05f0005 0x9a400141318262)))) (q (q (q (w 0x74e0e9800284d3 0xa0d7c1af0005 0x61c00143ef926a 0x31e00380c68007) (w 0x61e31f81b70e2d 0x17e2004cefb0011 0x1d520dbc5f520c2 0xfd603783f1999a)) (q (w 0x113a035c06b0b11 0x7b431a84b7005e 0x119c6878789083e 0x7942c884d908d6) (w 0xcd40cb8d571ae2 0x88445f88750676 0x245c51289e7144e 0x4597402f9406))) (q (q (w 0x2dd41fe80c683cb 0x23b41f488db0d42 0x388c52385de83db 0xb040fe822d045e) (w 0x1ed43ff8411061a 0x8be1ce829c8443 0xb062a2903716c1 0xb2c8248f9d045d)) (q (w 0x8041138725066e 0x244c00a80e0866b 0x6c3a385ad0aa6 0x36a45df820d1b96) (w 0xe8c19e81670132 0x1ed442a87a90f3e 0x212c08687b9149e 0xcee1f491270f6e)))))))) (q (q (q (q (q (q (w 0xff625d801110e5 0x3084506833b0e45 0xcee874871d168e 0x401c1ffc0290669) (w 0x79450c833b168e 0x3e7410f433b86fa 0xb2c19b890f0803 0xcec87444078402)) (q (w 0x44c2f7433b8266 0x23f2089c2010716 0x4ee16583950276 0x138a169c2d307d5) (w 0x8c411d86751f5a 0x4043af88148717 0x1b9c37480e30c6e 0x10c41c181690522))) (q (q (w 0x1d545fd870d0a46 0x226451b806f0252 0xdf427181f70d3e 0x2b9c52787650476) (w 0x449c3da87b90f3e 0x7241188675055e 0x1c8a037c3a30d4a 0x16a401940e3841a)) (q (w 0x17ec43989e521c2 0xce45e86a5066e 0x74407f829105a5 0x372c00d83cd1696) (w 0x1e7c1d1833d0dba 0x212c08687b50f52 0x226439189050f6e 0x38c45e803301ff)))) (q (q (q (w 0x1ea43cf83a30c9e 0x212c3b587b510aa 0x24143dc8a4f0f6e 0x22f2019c06f055e) (w 0xe8c32780e301fe 0x293c3da88550f3e 0x8d415789050f72 0x30840378b330066)) (q (w 0x79438e8a19168e 0x201a019d0070676 0x19d4447406f8596 0x87443440e39166) (w 0x80433a83371166 0x3f84032835a81ff 0x86443488b30203 0x1a7c07f888f0446))) (q (q (w 0x87443940ff8402 0x8040b183370336 0x21cc08088bc82d3 0x5a444c82230432) (w 0x28645a3820101fe 0x401c19d81e50066 0x180436340338266 0x331410140ff8c0e)) (q (w 0x44c2bb84b90eba 0x44e35381588203 0xb2c4318acd0785 0x25a487b812f0452) (w 0x218a097c20112e6 0x234402282110982 0x482022c9690402 0x1ea486241218742))))) (q (q (q (q (w 0x2b1c5054169883e 0x8241d541d194e2 0x1ed442487cc83ef 0x8363d787a91566) (w 0x222485981290135 0x26e4b9837d09c6 0x1fbc1d081291241 0x282a103c2071146)) (q (w 0x44a437682af041a 0xcf45a390e9165e 0x1ca438e80331842 0x8cc19b417182e2) (w 0xe840948bbe8423 0x91c27583888453 0x138c2b58cdd0396 0xb2c7ce89028467))) (q (q (w 0x13740f888b3045a 0x4da119cf7b0466 0x120c10682930036 0x11242a7811b024a) (w 0x1dc5df834d18ee 0x2404119888f0742 0xfa419e837d1376 0xb2c7ce87d28237)) (q (w 0xff42714233845a 0x22641d08229069a 0x46c34f802d0466 0x2d1c89486ed055e) (w 0x1c74610833d21d2 0x1a94019864f0e52 0x5c40148a1903ee 0xffc5a3402986fa)))) (q (q (q (w 0xdf40b8802921d2 0xa680387231432 0x1ed43cf87a906dd 0xe5c389840d0d6a) (w 0x172c26186670a1a 0x72c21a867f1956 0x38a016c71d0ac6 0x3db2071c19b0d3e)) (q (w 0x38c2fd8b2f026a 0x7c4071411b863a 0x8a408d912909ba 0xabc1f4802d09c6) (w 0x2d1c610833d0e3a 0xa450c803306fa 0x90a016c723200e 0xcf426e81f10cae))) (q (q (w 0x46e61082af2252 0x46a0b8c11703f1 0x8042da80c70e3a 0xcc50c8029005a) (w 0x151409f40298e46 0x27b2016c8eb11ba 0x2bea019c9df020a 0x4ea082c02901b6)) (q (w 0x90208dc36b045a 0x8b41b5813b9c62 0x291a09fc22d013a 0x66e6f590830d2a) (w 0x3e1c13a83e51f79 0x22743df87a71fd2 0x1b84404891b10ee 0x296c2ef86a90c0e)))))) (q (q (q (w 0x4fc6ea819b146a 0x18441be8011097a 0x1d3a09fcdeb067a 0x1c7420441f7832e) (w 0x91e1d1834d0467 0x66c35482e71385 0xe8c12384bd060e 0x37ac349813f146a)) (q (w 0x3c4c082872915fa 0xc110413f8052 0x3dd41e1839f0312 0x28d41d18deb014e) (w 0x10c414a4003815e 0x1044686904d07ca 0x1efc5738a4f120a 0x20243ff88030dc2))) (q (q (w 0xc25e8b6114b6 0x151412e891b1386 0x18446f58a350746 0x1f0c019802d067a) (w 0x36c78984e315fa 0x131a001c37d0052 0x37ac51a854504ba 0x1f0c01984dd0006)) (q (w 0x4fc1be84e315fa 0x2741a0813a8007 0x1aac204402d8462 0xb48658693146a) (w 0x414394871d1e26 0x16c0030052 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,16644522015),(1,5030631863957128129108112092545056),(2,129204898291758),(3,1761313),(4,8523359631341660733606),(6,98967590600843),(7,98967590600851),(8,118208171581585),(9,326707297479799010224456539914513796038687),(11,14564114486),(12,8117553798961654112403),(13,1414163272303001611),(14,86871888511009),(18,41875732783974291113265823811596583027),(19,623991603198730462607920447520),(20,129208052826167),(21,9187564043226314358960),(22,5030631863956796087714785320615968),(23,173208439168541325721369560739172571808138000946700683468140404791),(24,128657893703713),(26,34714165490186653896648653771180072249391789088785),(27,986407080079646867),(28,343045835007408607208134679693736576213024),(30,96723363845178457974226976),(31,15771320384),(32,139104395567159),(33,309515236545769524621889232925),(34,9187491960888700125217),(35,76170591758937146599866416),(36,4685796232326922408824597243158574),(37,517287686287229437162144291390661566562336),(38,537320987417808501891636928543),(39,131951999451169),(41,1035951073960067161),(43,1080950782457421857),(44,1941675),(45,102815948431406),(47,596756922297666743738085302318),(48,16643981426),(49,6863013036624194723886),(50,132503030603822),(51,75264524655616365983866994),(52,61057284817148273964965934),(53,8892344073305359384690),(54,129204897710126),(55,594259581756520863574803742766),(56,127005874454574),(57,284753715345052498620337020950),(58,1040432129304018990),(59,309514329630174497402702463008),(60,10671104033),(61,1967611635298177712997310776205334),(64,75264524664630714949877933),(66,6641602578040793202721),(67,9187564043225642967086),(69,571984519952677749451876360238),(70,30908242676918713102727459530913218592),(71,986407080079597715),(72,1135035759427559515),(73,1966314),(74,614091105789413929957291081774),(75,14362820694),(76,309521584070432314625576140826),(77,41875225666782609493293474889108742176),(78,968361891486294062),(80,2535585955985303265378411156332566),(81,131956429013025),(82,9298140900126116544543),(83,87420906364974),(84,87420772114478),(85,87420772081710),(87,131952066846832),(88,75264524642084675642540078),(89,5111746643766495593509730210013210),(90,1859771),(91,132502963167313),(93,569518309140647909460374380623),(94,571984519989683820992238870574),(95,12214255649),(96,123154966626337),(99,704545),(100,716158662482157614),(101,1040432131049078830),(102,616566985867926131068355354738),(103,1085462629361762350),(104,702645114417455129),(105,1121523312889266344),(106,1823976541990764550),(107,52174531574135881825906638357912756270),(109,1117021915707818015),(110,4685689742280203780257419433869343),(111,76171514199761561356320798),(112,2028471242300489109506482273075206),(113,1085493969133207576),(114,11806208973589176360985),(117,1139532212229767201),(119,571983611118188938019704406047),(120,249111617477254935836288426313509052342298),(123,27808651527870649867673622),(124,299607786041985620508739362830),(125,64985924732963950345469998),(126,284745856257174233466464870422),(127,203417369485362),(128,1139547610023182369),(129,614090803558139171936909811758),(130,9150666053675606327351),(133,37782510941178460310331418),(134,208915598712892),(135,9298244504365405536280),(136,1035951070201372705),(137,170160293405061113285312615736215647551514),(138,118210050646062),(140,383799195574960857913384951840),(141,716158662682869806),(142,9187564043226314358984),(143,309520072027714081350872203293),(144,19647073935783407774810137),(149,1884274),(150,1035928528602734689),(151,8264979101967637135393),(152,2765619114740799443844708421445656084591525920),(153,16644882552),(155,1841990940500246534),(156,1085460979356147758),(158,1085460978416574510),(160,9664471073),(163,132496385908767),(164,1328616871293452360),(167,41875570442958960640951127182682841120),(168,824246153520488512),(170,7969939298029527048278),(172,284745856294081232413839851546),(173,123155906150433),(174,8892371076209278074926),(176,41377110001513574599895724425747832977),(179,5111781307899803830054944424599584),(180,68623667182174859123574526721586061362),(182,9187518980837264793646),(183,1040455772025577518),(184,87971601793047),(186,309521584070553915114050027549),(187,421967084667289578646179748031015021772834),(189,4685689749835030899639020742246426),(192,64987548226604016281632883),(193,579425761341856577560853463086),(194,777502516148259315945191202842),(195,76473745618639723924390072),(197,4169401060404111015953),(198,4888642616120735084696707512819758),(200,6510963002542203947807878729392159),(202,8523220008206661992494),(204,623989487689348242624156991519),(206,262473513392673069347169959951),(208,14942272559708702466054),(212,9187564043226314358928),(215,41875732783973080378949131845891375136),(217,40047557459937898337490874703765004320),(218,9335174030110902853747),(219,916146661986501892092209881143),(220,9335097463416457945134),(221,1121514516997644435),(222,8080642278820653785222),(223,309521584070576445207083221021),(224,76171514199764863985311859),(225,5111783787106089062127956420378739),(227,123707273224246),(229,9298280541962410467443),(230,7505115550092362003010017387044919),(231,9187316318854703898670),(232,2535526531840143661293822783258655),(233,76473745654668518660423726),(234,1008908581716049953),(236,75264524637600870110429368),(238,126039814907800413132783694),(242,136354878406814),(243,1116976276444995662),(244,94909974701373114712285234),(245,128657893220385),(246,2810198824240287482169650785432432612395638814),(247,12281847872),(248,4612095891077415190557),(249,76171514199764864320847987),(250,1053962170041901149),(251,2454456315756348501971657096953885),(257,86871888822305),(258,2810206991017661578817176561220803868230041632),(259,41875103808889698946974033923531006002),(260,132503030833198),(261,1747451636638908488),(262,6389575557072351248608943141249056),(263,3579060206902305873945),(264,1085454931639541806),(265,846825948905777046959218540599),(267,63145348291008883589319002928257589277),(269,6509830169),(271,123155772473377),(274,131951194357894),(276,309519769648685224554079191065),(277,1085497268072366281),(279,67705712620636094312333345),(281,16108052604),(285,1085491219684130973),(288,9150666051473898553478),(289,15436316700),(290,1794162),(293,100616656707630),(294,129204093018158),(296,91819019944070),(297,127004801294382),(298,98416089710726),(299,124804368777350),(301,37783396411920546150146077),(303,92918531571846),(304,95117554827398),(305,99515601338502),(307,69823362131476081516896302),(308,7932937721840172687406),(310,139103321661585),(311,102815813951534),(312,194620672491619),(314,767611684168065468537604784168),(315,127005875298350),(316,127004935774254),(318,933935),(319,94019452526638),(320,1085495067303845934),(322,15939103901042480971832),(323,569508639874070957905364803631),(324,4482947376886669760739649415938182),(325,1058437182568620078),(326,8523206504006192087086),(327,1085494517078237230),(330,277330306866150144393750085666),(331,5050916748228279694518374927654944),(332,75264524664630714949877807),(334,657603620183785518),(336,569508639874070957905968783407),(337,8892141388778313203742),(338,1769969634775760968),(339,16107372568),(340,101716235460654),(341,9335174030110903435433),(343,16913318012),(344,1121530462734835865),(345,8892109857533675585582),(346,1121496924475826326),(347,810744701494034478),(348,716152614697680912),(349,96768164454446),(350,6789226065277897228334),(351,6752224486341106286638),(352,7140004938915411448747889822990368),(353,815238953527533614),(354,1013397337400287278),(355,1013409982253522998),(356,4237577169921693101025309759306218522854637574),(357,720663361822449710),(358,579425761747684947181993615406),(359,8523364137141049483310),(360,75264524642109965081051183),(362,74962256293718160435380270),(363,1085468126920122414),(364,1058442679187234862),(365,67705712665680887887872046),(367,1121523315976249390),(368,8855139778499468075025),(369,4746623645332425819207001845456928),(372,1040455773166034990),(373,1040428280677720110),(374,85769088114747),(375,6494001598355458883630),(376,6369444173129812637842476311650351),(378,64986515114352048893673518),(379,716150961068163088),(381,75264155680200296123146286),(382,138550948626493),(383,27506087995559712257204246),(384,720663361889640494),(385,1085462628623540270),(386,6973711529760827613230),(387,968361341327908910),(388,1085494515199189038),(389,833264898251276334),(392,1044962122310950958),(393,1040432681274720302),(396,716156463458951214),(398,15436283928),(399,72844680538322124657705006),(400,5829828732562004361246),(401,23595764546721376950962168625197482010),(402,1053941280730873902),(403,1085466478256726062),(405,69823804974937087799091246),(406,7626810007714493832351594782195768),(407,123155771678753),(410,596754804648137877254052364321),(412,6863013038273462165550),(415,10604134430),(416,720663362090917934),(417,1121499123901980838),(418,68010158004608361229951128),(419,1085494517279367214),(421,114852565094406982325723196),(422,309514329630138468605683499040),(423,1013397337668722734),(424,9150287701274698194977),(425,819754100241612915),(426,8560329705972183736367),(427,1072109271000223747116519317550),(430,1085496714423746606),(431,824250549150687278),(432,1040432131183132718),(433,1414224295265525810),(434,12987070831177367224352),(436,842267148361449518),(437,716158662683484206),(439,6369444191567960533318928238567470),(440,123155772538913),(442,9187564043224904507438),(443,1135035759427330109),(444,623997044324487282064853655598),(447,11806749441829015871520),(451,596758736424482141547269505070),(453,72846082486357130966728727),(454,1966194),(455,72846303838283764163731502),(456,1040432131384459310),(457,8597025012095827361942),(460,1040424983082360878),(461,76171514199764861501964403),(462,8264857497636576804897),(466,36272091640008665385730100),(467,8633913987296629211182),(468,8633913992795328397358),(471,824246153520504879),(479,309519770017741720812610314319),(481,716158662750642222),(482,136351858475160),(483,5111763977948659571476252572344366),(485,5111783787106089102680142128242734),(489,9187564043223428407342),(491,1085458779393286190),(497,720663361621123118),(502,284754017687187867269845041178),(503,986376289995808814),(504,767592644287603506904402681881),(506,846844687145160997130964754457),(512,67705749572679284097679393),(513,1117015862554853409),(514,93468018196519),(515,596754804648205453790531665953),(516,16913399932),(519,1135043461646295155),(525,70730536237639808068935794),(527,33853944816845430664527916),(530,14228750536),(533,66497856869814173953056908),(540,716157013214765191),(543,66498779238556251163148428),(546,15975677573690355572768),(554,69521204589664903401562266),(560,132506252378321),(564,1013428127752511641),(566,12175328513094859710474),(568,15704752156),(569,1393949039022681677936019624959045249339228186),(570,828762946549137542),(583,9298244509318241714379),(589,1134992873239355453),(602,1670888794243072032),(604,136904298930380),(606,131956428898385),(608,1121520013012082833),(623,9187564032779745624237),(625,14362787926),(633,1117021365481447511),(634,75264524642103368145567896),(637,67705232969259177191153689),(642,623959260079304414858322509841),(643,1693488165703065656),(650,1008923974476439630),(654,626472924403049035414726164632),(655,3579439765654531617179110517549393493321203744),(656,9298127374490807648380),(665,9187518997881440100524),(667,1135043461982560371),(669,1010265462141132823407404638240),(682,76171514199764863985320051),(694,1121528813467697312),(696,136903761952921),(700,1121523314298642585),(701,136903762043084),(703,74961702814824861019668632),(704,15705260122),(705,13873000950870357991480),(707,123709823328401),(708,1085491220020125856),(715,1085491220020101280),(730,1121528813467689120),(731,1085494518890602715),(735,9187564045425740357849),(736,139103053611165),(737,98968060395688),(743,1085495068646342832),(744,11843318655411644792849),(745,15705309280),(747,9187564043225575850098),(752,842273747646120104),(754,9298244509318174744777),(763,15705333875),(764,129208120270962),(765,1085491219952558233),(766,15436898419),(767,1121520016233332893),(773,98967590625448),(777,1059731987518848873676346228762),(784,123709890822301),(788,9187577559523358728417),(795,13282160193960348811304),(801,309514329667081494149980225567),(804,27808651527885493341773846),(810,76171514199766513923522731),(811,1121528813467205789),(812,1121528812863414441),(813,69822329095781459772366963),(815,1085454381278830623),(816,1139543211977146528),(825,9187564043225575891120),(826,132506251927705),(827,7708108006276379231926934898696224),(830,98967926169768),(831,9187514500331140153544),(836,98967590600871),(838,309520072249075010235386822685),(841,16107913306),(851,37783101264017565484982304),(853,37783396492986988307603485),(854,1085495068377948360),(863,27505276271257128777539606),(864,1040451923734741107),(865,2535585955985303143781221217329166),(870,1121514517198987417),(871,9187564043223227007144),(872,123709487816849),(874,76171514199764863985188979),(879,13872496542212319518776),(882,940939013525403965817992208413),(886,1135033564565086301),(892,1135039062123225181),(893,1139543211977138336),(895,1135041810500321395),(896,16913350780),(906,72846082387277389140992030),(909,2072690),(913,1925234),(915,1532018),(919,1135035763589070963),(926,86871082909729),(931,13651153631026661179442),(935,299616248522722925113529073690),(936,1121530463808970936),(937,1058472919313989746),(939,3547451),(941,3481873),(942,86871620321313),(945,1855580357618237472),(946,3449113),(949,3416349),(951,770202957992124550),(967,48060594305462168882036760),(969,981886977643372571),(973,36574286205931623916429337),(975,3383607),(979,3547447),(980,3383611),(981,3416379),(984,14020088512500852293692),(991,3547457),(992,123154966372385),(1002,3187019),(1008,37783174906860529969782809),(1009,123155906789409),(1010,9187564043226246914162),(1011,5050916748228279694518374927663136),(1013,284755528881373903497283764246),(1014,3514711),(1016,1121528813870252208),(1017,55915217504139753480732694),(1019,3514715),(1022,123155503128600),(1026,9150301219222755262584),(1027,1080944184179867760),(1029,702641815480746012),(1030,1116972981198831736),(1033,1139543212648169648),(1045,3416435),(1050,16644915320),(1051,11585118278274758623261),(1058,8043428983966091452445),(1061,3416445),(1066,3383667),(1067,711652313672458273),(1068,123155504037921),(1078,16108044335),(1089,684627416971264024),(1090,8855256894083166822423),(1096,19647110820264355939172366),(1103,846825948315481241548315213846),(1107,11806208973589243494429),(1125,4612208486017445355549),(1150,80273610948672),(1151,1013393482733314071),(1153,80273610948686),(1154,11806461178467179749408),(1155,123155771932705),(1157,1080949679992578107),(1159,1008886590141939808),(1164,6862837367098044964922),(1172,1134987379708313724),(1181,116010826260627),(1183,16644530296),(1184,36574286124867380446691360),(1186,916113412467674390415538610231),(1207,9150593984536695742522),(1225,4462655056206179551408873255616652),(1253,113648177610738079072419930),(1258,8634040080387332194393),(1269,309520072913274905323253260317),(1285,94905288935630121780789279),(1292,1966310),(1306,16644964472),(1312,9150296712870456139806),(1318,136904768463029),(1319,3449209),(1321,596758433233301089616807788576),(1325,36574286124865180886564896),(1327,29319845736435318991872026),(1328,13909362977973501091862),(1329,13872496542762008059929),(1330,2892091),(1331,9150409306712719835270),(1334,9298280537014675341427),(1340,1044962120432017454),(1342,123155906691105),(1345,11437526296992653131814),(1346,96723215973969593341706272),(1347,11806479192865622130736),(1355,1121523864993988761),(1359,1715924790516776992),(1360,968361891486441614),(1362,1035948325248360595),(1369,3514721),(1373,9187564043226247241842),(1374,309520072249192106574746091552),(1375,1916992),(1376,3383643),(1377,29319845736440270149648410),(1381,29319845686888028321480733),(1382,6862904954082770862138),(1386,29319845722916825407553568),(1389,1950155949793050656),(1392,2810167),(1395,3383639),(1396,309521584070549423609117614102),(1403,9298244509318174343337),(1405,16107421726),(1406,1966144),(1407,720663361889706131),(1408,842261101920067731),(1410,76171514199766513923891408),(1411,824241204979908742),(1414,8523233532200489115763),(1415,1135044009322422387),(1424,11806713413031996907552),(1429,6863013045421294633075),(1431,15436333086),(1432,15704768542),(1435,102810176348224),(1438,524335),(1440,19647110820264355939139598),(1443,1884224),(1444,16912449583),(1445,37783211994006760236449824),(1454,12618009843414642122777),(1456,12987052816778589241376),(1458,1135030266030686301),(1460,9298280537015010918515),(1462,968361341596418201),(1466,37783211921949166198521888),(1475,12550651934),(1478,9298275992726473170974),(1486,1116976274834137143),(1495,85767141957691),(1500,819742001720664094),(1502,15235113075),(1503,309519768837001462063827255318),(1505,11585073225236054728730),(1508,1135043453391888462),(1509,1693481561116835896),(1511,37783396492986988307562525),(1513,1396207697464320022),(1516,1035946125889290374),(1529,136351858401432),(1534,113643639274792352479641625),(1535,96768432914478),(1538,15200680128818673319985),(1540,55617339931267281823285362),(1542,123709555318944),(1543,9150598488137598763160),(1544,123709823721632),(1548,1013412731167121555),(1549,1400655221998616608),(1550,284753715345052498618726211606),(1551,702645114417717281),(1552,15436562490),(1557,7785363769252576936051),(1559,127007620407462),(1562,16926990841650492131688462),(1564,1080987620124303517),(1566,69521278376613707965841523),(1572,76171514199764863649734771),(1575,6863013045421898522739),(1587,1121523315305160857),(1589,8892371075658583056529),(1590,1085494518957400233),(1596,1085491219214500000),(1601,9187564043223428407410),(1602,1022417731398590602),(1607,9298280537012527595635),(1613,1044962122311319752),(1615,1121530463808970968),(1618,9187523502580377649304),(1624,37783211921946417352228890),(1625,1121528814205984976),(1627,4543789635498434097596882393235481),(1631,544757696257681158551681302668),(1632,37783175050993312446734415),(1633,1085491220019650705),(1637,950359589014364275),(1639,981886983818403975),(1641,1121528813870080169),(1642,15704997946),(1646,972895731106177177),(1648,9335174030110903509197),(1654,309521584070549411513952895005),(1655,1040432681274703918),(1673,1085494518957662409),(1675,309521584070535900715876286496),(1679,828762947488833683),(1683,1121523315238314134),(1686,986375740105891990),(1688,9298280541962477576307),(1690,11806479192865622130720),(1691,11806479192865622065184),(1692,1139547610493149365),(1694,96722588789153246367678496),(1697,438268557303517604303000043549),(1699,1121520014622720153),(1706,824246703410585742),(1707,12765561280206010277917),(1708,16107618358),(1710,15704965174),(1711,12214255663),(1717,1013410532143898771),(1719,309514329630138468605683433504),(1724,15436529718),(1735,11806208973589042167833),(1748,309521584070535900715809177632),(1749,1008921229120831632),(1751,968382784086392978),(1759,972895731307700371),(1765,11437499272096421175334),(1767,1445686270402904102),(1769,1040455773099180175),(1770,136351656902713),(1772,963870386017198219),(1775,1121528813870399654),(1776,981868287690743863),(1781,16107962464),(1785,8855121781696299016225),(1789,284755528881373903497283764250),(1793,98967590600768),(1796,9298244509318241452204),(1802,1040455773099180166),(1806,824250002012627091),(1816,968361891486474387),(1821,7932924197847889428614),(1823,616564265231213465769741877280),(1826,9150233644883486842959),(1828,1121528813870252205),(1829,56826413423925238221193367),(1832,1135028616763613340),(1837,127558852501670),(1843,123159598211216),(1849,1121528814205984944),(1851,9335174027362191507637),(1852,9187564045425672847533),(1854,1916975),(1855,76473745654671270729228504),(1866,131955691233424),(1867,986380138286637190),(1876,1085491218744606873),(1877,129203220398110),(1879,37783211921949165929889821),(1884,1134986279256858705),(1889,2072623),(1892,824246703410618515),(1897,9150666051479267647654),(1898,720663362090942603),(1900,824246703410593945),(1904,66497856869815823421874316),(1905,1121523862846480534),(1909,6973711533059362496566),(1914,74961333740315296645193758),(1917,124806650757288),(1926,9150404784419448447030),(1929,16107651130),(1931,103367622207080622914215958),(1932,101167351849095),(1933,136903225057464),(1936,1116958684795772945),(1941,15827824379233628250182),(1943,13651113095329869389874),(1945,11437499272096421175318),(1964,132503030800430),(1968,11843201539279130247199),(1972,777516413555760094553181634604),(1973,15033172015),(1977,1121520014622711961),(1978,87421711687819),(1984,37783212025546253091168285),(1989,1013430876934234265),(1991,37783396492986989851140125),(1993,43221496398194943306489878),(1997,9187491977384999256209),(1998,720663362091032723),(2002,36574286124867380379582496),(2006,819738700904136727),(2012,132505983983792),(2016,96768164479022),(2023,15385102504420222361626),(2024,792727003308638254),(2025,96768433111086),(2029,19647258443769736931442730),(2032,1085491220019667089),(2033,616566985868164852638689968280),(2042,14020088509750865256508),(2046,1121528813870096557),(2047,1044962122311065646),(2051,1884207),(2053,15703998511),(2055,871585959134110364018242494496),(2058,1139534415279677597),(2059,1966127),(2061,128653061644312),(2062,15704719384),(2065,1040432130646196270),(2069,1044962122311319761),(2070,1008927826593251472),(2074,12482723887),(2076,981870485908709403),(2078,1121528813870317752),(2079,8043744286519219970071),(2088,6973711525362110013470),(2101,1966267),(2107,9298140900131283918875),(2110,123155906756641),(2113,1116976276981882958),(2114,9150422813660022513722),(2115,106394622395774242019573792),(2116,9298275989428407902297),(2117,9298275991627162722397),(2121,1116994974383554617),(2127,74961665925842512922214550),(2130,12654984380961251581974),(2131,284752808613717738307371589657),(2133,1040455771018895529),(2139,8523224525001301680266),(2140,824246703410520199),(2141,986388934446801043),(2144,86871888756769),(2148,614090803336724207551904940176),(2149,16107405340),(2150,8043618171438351753274),(2152,6862891440529069260833),(2153,93469629595694),(2164,15436873824),(2168,129205167022126),(2175,66497856833785376934101137),(2176,824246153520504977),(2186,86871284777103),(2187,1116992773749678110),(2192,824246153520562329),(2194,203417369329699),(2195,96718677800160054364004384),(2196,15436824666),(2198,1917158),(2202,1135026959375114318),(2203,64987511238522682488291475),(2206,824246153520488583),(2213,9150296712868308394014),(2214,9298212976973085073594),(2221,1013410532143874201),(2224,1121528813870227632),(2230,1085458779393343534),(2234,309512515282083774287235506198),(2238,10469859356)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2479382 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4a40fc8235111d 0x1d3c07e8189022e 0xce1d18baf1166 0xd041658f9d0449) (w 0x79c6d482328277 0x429478b413f946a 0x1a5444e88850337 0x28d4349813b027e)) (q (w 0x230209fc37d0462 0xcc34a890b03ee 0xce09f8a350d26 0x1ca401983a31469) (w 0xc0828f1315fa 0xe1be802d09c6 0x3f04156830d1fb5 0x2e340f6402da1a6))) (q (q (w 0x1e46f5403391d6 0xb1209fc003020a 0x14f48648073022e 0x7b680a85c71822) (w 0x7b4207879b054d 0x28d409d87290d26 0x376407681c483db 0x1c60f82c5069e)) (q (w 0x102446590ca83ef 0x1a4c26e871d081e 0x28d41d181ed0e52 0x41409f8f1315fa) (w 0xc06380070402 0x1c7439480328007 0x234c1be88eb1772 0x36a438e88ec8067)))) (q (q (q (w 0x15642438168820b 0x2d2c5ba87b50a06 0x2e3489383e91b52 0x19d4440871d11da) (w 0xcf447586a50c9e 0x9d412c8f68827f 0x35606a878d0f22 0x1e7c3d48a83002a)) (q (w 0x1d3c3da8193031e 0x22941f388a701fa 0x23ac308864f027e 0x15fa07ec33d1192) (w 0x80442b84cf068e 0x1c54860413f800e 0x3f4100813f0cea 0x2ee446888d30066))) (q (q (w 0xa406d837d11d6 0xb2c56640338006 0x25b207ec22d16da 0x3f48428a5b0976) (w 0x26044b9801110c6 0x246207ec37d2126 0x25c40d5896d0786 0x25bc7d28a5b0b42)) (q (w 0x26044b980fd09c6 0x22b207ec37d2126 0x1b7407e82fd0d1a 0x25a4849871d1306) (w 0x3f61be89731302 0x1b747d285a1007d 0x1c74013899d09c6 0x46c6ea413f86fa))))) (q (q (q (q (w 0x46e4cd837d027e 0x9c4ce81bf09c5 0x263408d88af0e3a 0x3f4014837d1336) (w 0x464494411b8066 0xdac5b6809d1c62 0x1e9c0bb409d845a 0x14144048315062e)) (q (w 0x21f45098927201e 0x1b8452d4119a112 0x18448448eb90232 0x2acc80741198746) (w 0x1ca408c91270f7a 0x1d1a08cc09d067a 0x2154243801b01c2 0x2dd42ac81250f52))) (q (q (w 0x36a45df87b51696 0x449c36e83e90132 0x225448689f113fe 0xcf4008809d0232) (w 0x3e74494409d8746 0x386116836b0596 0xe8c2a28da90072 0x449c28f8da88073)) (q (w 0x274271803913fe 0xe8c19e837d0e3a 0x5406c80d48073 0x372c799801b0492) (w 0x1d3c3da879f0f52 0x1c7417e809d920a 0x184432783a30072 0xcc07e833d0052)))) (q (q (q (w 0x59445040398236 0x12ec116853b0172 0x21ec0fc81370112 0x1940c480d9005a) (w 0x6141398015061a 0x2acc6e5836f0036 0x45c3cf87a90eb6 0x271c3da87bb0f7a)) (q (w 0xcf41be8d35177e 0x28cc1f48a0f1246 0x201457f880c802b 0x2e74116836b0596) (w 0x391200ac71d002a 0x2acc1b785dd00ca 0x1ed43de879f0f52 0x35a00dcd35138e))) (q (q (w 0x3c8456585dd14ca 0x6c5ce821110f6 0xf9c38e8a332116 0x283c4fe8015118a) (w 0x193c07e811b0072 0x263200ac0330006 0xbac3b7401b80f2 0x216403281390602)) (q (w 0xd0400d8335080e 0x8441b8401b8402 0x5400d8039843e 0x5601980030052) (w 0x138c36e879b12e1 0x8ec4c188890e52 0xdf4118871d0cea 0x260400a80330006)))))) (q (q (q (q (q (w 0x5d439490cc8037 0x6c456871d1306 0x262a05cc98112d2 0xe2c4ce888b15d2) (w 0x66a06acdd51336 0x3f608789ef0252 0x2645df818902e1 0x228204cc23101fa)) (q (w 0x35404c8a330452 0x8ec6ea872909c6 0xdf4118871d0cea 0x3eb45308bfc8133) (w 0x262c2fd8dd51116 0x267401386ab09c6 0x272087c37d115e 0x1c7417e810f0746))) (q (q (w 0xcf401486110c9e 0xcc00a80b90132 0x1ca410b409d8006 0x1edc3d48ac11096) (w 0x1c741f3840d0f6a 0x2744cd8099118a 0xc01980150172 0x137423484e2821f)) (q (w 0x17ec4f681f109ae 0x1c74519810f173a 0x26404e899b118a 0xc1be80b9067a) (w 0x218a04cc0150066 0x43444568211043a 0xcc00189690036 0x1ca406a401b8132)))) (q (q (q (w 0xfa04ec71d0cea 0x274457899d0d56 0xfe063837d1336 0x4a40fc83e30f1d) (w 0x272a04ec341022e 0x375407e86dd128a 0x10dc0d040b986fa 0x9c44e389ed1022)) (q (w 0x73405c8185049e 0x1eac4158839113e 0x1e943d0879f0fda 0x3754394809d1e66) (w 0x2e6327837d0cea 0x356463821d10f9 0x102a07ec845116d 0x43e3df8357061a))) (q (q (w 0x3f841a385b30849 0x80460f81f7181e 0x43c4184119800e 0x35407e83a3128a) (w 0x4642fd821106a2 0x1c7401f80b905fa 0x80400380c70036 0xdf401980150132)) (q (w 0xe00180290c22 0xbc45434015a02e 0xfa43df87a70eae 0xce59e80028037) (w 0x1ea41e682f91505 0x27243da83e90f3e 0xcf4351837d007a 0x25b438e89c70006))))) (q (q (q (q (w 0xce00186a30066 0x26e201ed0350005 0xfe351815b00f2 0x210a04cc0330006) (w 0x223c4e48bfd0036 0x26da05cc3a30bf6 0x1b7400d88311e5e 0x2cf41d180b91392)) (q (w 0x1a8c19e80c711ae 0xf435189c70e3a 0x36c00a80330132 0xe12001c0030052) (w 0xc391401595c2 0x15c40c387188007 0x25a40db898a8037 0x19426940338052))) (q (q (w 0xf66598e73161e 0x40f464f83731df5 0x1ec444853d18ce 0x23440ea820f026a) (w 0xa44b4897312da 0x4bc0ea40998006 0x35610389fe8173 0x190c009819f0225)) (q (w 0x102457e8afb0df2 0x3c4c32786931bd6 0x8b409d40db8e3a 0x85403c8afa81fb) (w 0x373a03ccdeb15fa 0xe84016840d04e6 0xb618380a7054e 0x1a9c3ab8a0701ad)))) (q (q (q (w 0x17741a68d6f1012 0x1be41f4802d097a 0x9c3498deb0812 0x3f4865402d867a) (w 0x10240f88229054e 0x138c57e869309ba 0x3c4c06d833d005a 0x1c74014864f06fa)) (q (w 0x405c3948079005b 0x77c06281da80f3 0x327c1e587f10a36 0x7042bd8425010e) (w 0x15ac04640c58396 0x4584536830d0a7a 0xf8431c80c5084e 0x2362d087e705fa))) (q (q (w 0x234271809903e5 0xdf44688a5f0312 0x25a403c80030052 0x260c4b985a112da) (w 0x26639489710e3a 0x2b34174866b0731 0x16843f382fd011a 0x2364b4898312e6)) (q (w 0x3304108853d0795 0x26404684e30136 0x25cc4c1897112da 0x1e4394871d06fa) (w 0x42a046c0290006 0x26744c589870f26 0x29b204cc8d3131a 0x26e31c83cb02c2))))))) (q (q (q (q (q (q (w 0x14f42b883750331 0x4845b288a30136 0x27244f7907714be 0xa403c88ed13fe) (w 0x1ca404c808d067a 0x1ea062c0030e3a 0x14f42b584e3207e 0x1f8445b88930136)) (q (w 0x277c48489b70086 0xcf41be89e111b6 0x1ee2d082968087 0x138c3da837f152d) (w 0x1f840e887a9112a 0x10c03d88dd1416 0x1c741be8099018a 0xa403c86390e52))) (q (q (w 0x10e046833d0006 0x198c29e80871ce5 0x261c27181f31982 0x26344ce80271316) (w 0xb64290402786fa 0x21c62483cb0a6a 0xc34282887c8133 0x228c8b083750742)) (q (w 0x26429e856b0af6 0xbf456d409993fe 0x6dc0708e731062 0x138c0f980d50cc6) (w 0xcf41be89ef0132 0x1e40218027011a 0xa4001871d0e52 0x378408788088133)))) (q (q (q (w 0x12bc29e856b0bbe 0x31600880250796 0x125c06aca4d1dc1 0x32cc01e80b1045a) (w 0x8a4331866b1126 0x2d9406284e303e6 0xdf414b807b0b36 0xf2a062c3e90c72)) (q (w 0x10aa06bc3070ad6 0x15ec1618a4d092e 0x21c86980b1004a 0x22e40c482ad00ca) (w 0x2f0c1e6836f04e6 0x1e7c3d483810dca 0x10343fc88530f6a 0x35c44a83a1021e))) (q (q (w 0xfa419e86390382 0x39cc2228830804b 0x138c0f98663036e 0x26406289df004a) (w 0xdf40468043004e 0x1e4394871d0052 0x15c404d40258006 0x29f483e87e306ea)) (q (w 0x216406a821e804f 0x2c4587902d092e 0x19ac659803d0272 0x1c0f980270cc6) (w 0x18e438e80250402 0x96001802900f2 0x40f463383bd0d9d 0x312429a40278ae2))))) (q (q (q (q (w 0x2d2201ec56b028a 0x29b2021c0250e3a 0x18e4013856b084e 0x26e489a8296811b) (w 0x10c59e90350d46 0x1ca438e80030052 0x9401f802500f2 0xcc2d084b4804b)) (q (w 0xce4c6899d1316 0xb639490170059 0xbf45b28ad51ed5 0x5e427181e10066) (w 0x1d441e0856b02fa 0x1ca453686ff0a7a 0xca417286d51cce 0x2c3c040830d0412))) (q (q (w 0x1a0c73c8ffd095e 0xdf401686391c92 0x9ac38e80290006 0x1d42016c02504ca) (w 0x78437f8a6d02f2 0x1b5442c821f1cce 0x3ff4587832905ca 0x1e431c8e491cf2)) (q (w 0x94135802d0402 0x9638e80290006 0x19dc434859b0b0d 0x15dc3da88490636) (w 0x1a5415387a902b2 0x4c3f08a0b033e 0x1a4c2048afb07d2 0x1c743278f13067a)))) (q (q (q (w 0x1ca457e8003004a 0x30342b184e28027 0xa9c58784d50452 0x8c407e85ff0982) (w 0x3012016c40906fa 0x22cc0ac87a90b52 0xcf434a903903d2 0x158c33b403387d2)) (q (w 0x13743da884909c6 0x16a441b81f10f52 0x102401680331182 0x405c19e837d0d26) (w 0x4c57e87291e26 0x4e00180250e3a 0x39cc069866305bd 0x40f41b980871cf2))) (q (q (w 0x18e401285bf0c52 0xb601480030026 0x1ca435180a511ad 0x39ca016c71d005a) (w 0x32947f1829f0cc6 0x40f4536802d1f16 0x4c31c85bf16d2 0x9438e802906fa)) (q (w 0x30e47cd40138006 0xb480b804c805b 0x2bec02b86950e7a 0x114394804f0d26) (w 0x804001802506fa 0x88c434402d8026 0x13046f982a70d2a 0x7c4865820101fa)))))) (q (q (q (q (q (w 0x1ca4349840909ba 0xb4789833d018e 0xc38e80250026 0x15b2016d01715fa) (w 0xb431c85bf16d2 0x1c7401280130402 0xe39180290006 0x22fa009c56b011d)) (q (w 0x2e32012c89b01ca 0xc04940298002 0xe742008858805b 0xe9a019c0a70402) (w 0x1ba01fc11717a6 0x7ea021c0af0682 0xc01981fd007e 0xfc4386403f8402))) (q (q (w 0x138c4ea889b0426 0x303426a404586fa 0x87445f404d9e36 0x1a6c434404f90ea) (w 0x15c10e917c80af 0x21dc02182e080af 0x2afa021c2011be6 0xc66a406f8006)) (q (w 0xc0008b3080f3 0x23e001912c8103 0xb0c12f8325056d 0x8b4718836b1542) (w 0x2ebc81c874e8133 0x26404dc2e30d36 0xb402082e90e3e 0x2661d180030bee)))) (q (q (q (w 0x2acc14280b716c1 0x9cc6e587a50f4e 0xc01680410752 0x2c603783a300f2) (w 0x112c240814904e9 0x1b7c2ed8b610522 0x2acc1428a8301fe 0x1efc3cf8855149e)) (q (w 0x10443da87b90f7a 0xcf427980b1061a 0x23c2e983a30c22 0x2c6001806f00f2) (w 0x20c34284970d79 0x170413181a50856 0x9205bc0c90022 0x10341f080b705da))) (q (q (w 0x372c15b879f0f6a 0x1041d4827304f2 0x1240168d1305d2 0x1d0a012c0030bee) (w 0xe1c31383fb0a0e 0x421c139859b03ea 0x1e7c5278ab31506 0x2a143da87b90f7a)) (q (w 0x941868065064a 0x2c427180990e3e 0x1041be83a30ba6 0xc2fb806f005a) (w 0x23c0408079067a 0x87a012c003106a 0x9440af836b0422 0x7ec07683a70042))))) (q (q (q (q (w 0x804003803303fa 0xc1be8081004a 0x2740394021805a 0x1bec29e858109c6) (w 0x19d41189015068a 0xc04d402586fa 0xe8c012871f0746 0x840408003005a)) (q (w 0xc41a806f00f2 0x15bc075859680e7 0xe8c012811904da 0x80441a912d0cc2) (w 0x1e4010808100e6 0xb4037800306fa 0xc73e40218e36 0x15ec27a40218042))) (q (q (w 0x1a14155829b0036 0x189c14c82d106aa 0xe5c3a8401b8c72 0x1b3c13986f71b96) (w 0x1042fb82df0c4e 0x545ae40258c72 0x564b988890252 0x429c3d28f2b1125)) (q (w 0x15ec2718015004a 0x1c7c3568e770d0a 0x14f42298397077a 0x1b3c37b8c9f0ea2) (w 0x18941888273085e 0xdf42fb86270036 0x8431c80410006 0x56047871b005a)))) (q (q (q (w 0x338425c80270a39 0xdf400a808f0c72 0x56010802d0082 0x137a00dc2310cad) (w 0x84420140218412 0x9601f83a3173a 0x9e267806518f1 0xb201fc6752181)) (q (w 0x5cc0e14025804a 0x173c2b186731fc6 0xae31c802b0736 0x9cc41a85830c4d) (w 0x1ee43cf8a4f1b96 0x17dc0478d350f6a 0xe8c41a40418006 0x5438080030082))) (q (q (w 0x10603c806f0006 0x86c0a082111115 0x1c02039c8d3131a 0x3f3a04cc003002a) (w 0xcc0fd87a10312 0x2641f48b31004a 0x8040f580b900e6 0x401680030082)) (q (w 0x194c250846c8137 0x1f542c7858d00a2 0x120c66e820b09ae 0x1ce429e854d0aa6) (w 0x16042d08365069a 0x1461f4810d048a 0x20d42ab901b2105 0x1dc1228580813b)))))))) (q (q (q (q (q (q (q (w 0x2acc028809d0163 0x1edc3de8ac11096 0x20d41d191270f6a 0xfd438640518ba6) (w 0x13cc1d180b0816f 0x14427185d3106a 0x1bc03c80990102 0x14604d800306fa)) (q (w 0xab476a813d043d 0x3b41e8825304a2 0x7f43d58189074e 0x9401987a103f6) (w 0x2cc405c807307d2 0x14410081eb0132 0x4016808f0006 0x22fc01a8874804b))) (q (q (w 0x8c40ee80910d36 0x1a948a6806b1fc2 0x160403783e9002a 0x1dac001802d048a) (w 0x1a6c01740359096 0x19d410881dd0122 0x9400a802d0d4a 0x212c001858100f2)) (q (w 0x79c05b888e805f 0x138c01780450d36 0x2b9c5608a4f006a 0x1edc3dc879f0f52) (w 0x20d41d191270f6a 0x204122806f0132 0xc1be804100f2 0xc73e8025011e)))) (q (q (q (w 0xd602b804e805f 0x10643a82231135 0x1164348223111d 0xd433a80410d36) (w 0x940168027157e 0x39f401782010006 0x9446ef40258006 0x8e40f0402f84ae)) (q (w 0x29b47fe807d0a36 0x15ac0468c9f0796 0xa3409e40358c72 0xd41de83cb1016) (w 0x407454b856b0026 0x1f846ef81f304a6 0x23c01286390bee 0x2cc400a8701005a))) (q (q (w 0x9140018cd5157e 0xa5c2c0859b0b5e 0x2afc2e98cd500f6 0x5401680030e02) (w 0x123a009c025011e 0xb6c07d80191b56 0x10ec024803d0272 0x7cc1bc82531d2e)) (q (w 0x9142fb8ddf0c4a 0x1ec14b85810b36 0x1c0455f85d319aa 0x18e400a80030026) (w 0x4e016808f004a 0x56c48383410669 0xc434d8abf0ba6 0xb400180130402))))) (q (q (q (q (w 0xaa009c0031cfa 0x7cc2b68563010e 0x662f285f70daa 0x149428084470749) (w 0x1d94291873502d6 0x1edc3dc8ae71096 0x8041f48d370f6a 0x138c80e83a10252)) (q (w 0x158c2bb83590cde 0x2c142f884790a7a 0xc3404383251966 0x2aec7048461084a) (w 0x2afc66a80190fca 0x4c2f28e7d0e02 0x23c01287030c72 0xdf4001802d002a))) (q (q (w 0x19f41da80bc8007 0x73c8118fc1049a 0x17dc081401384ee 0x15ec6df8424802b) (w 0x44f466740258396 0x22e2015c1530872 0xb642c890f1eea 0x2bea01ac3bb1a8d)) (q (w 0xc6ac403d8002 0x1a4a027c06d0093 0x2bec50c80ef0e52 0x12402784091e26) (w 0x13e04990170e3a 0xc4cb81ef1299 0x15e34a813080a3 0x9dc00a8b2b015e)))) (q (q (q (w 0x2862035ca1902ae 0x15e024805100ae 0x1b62fb832b1431 0xa2c4038b0d1431) (w 0x15c51580af06be 0x13c024806b00da 0xe5c0c5405780a2 0x4c16786f905ee)) (q (w 0x9a450c87290d2a 0x12438e8051009e 0x174469e406b80ae 0x4c1f4851505ee) (w 0x1a542048b0d02da 0x1c740358f131432 0x12402b8051009e 0x2a940de80fa8027))) (q (q (w 0x50c18c405182ae 0x4e009809280af 0x2cac13b80511879 0x17da028c26902ae) (w 0x2c3419588070516 0x2bc0288a1904ee 0x37ac02780490026 0x2a45834013a02e)) (q (w 0xe32027c0750156 0xc6bc40138026 0x1b6552805080d7 0xaec7e080ab100d) (w 0x54c031406f815e 0x1ce0a983e280c7 0x8c46b5834114ce 0xf245de82a880f3)))))) (q (q (q (q (q (w 0x321470e8391046a 0x541458241017a 0x286413b8c4f0206 0xe34009803d0092) (w 0x26dc06e89c8802b 0x2bec34a871d0e52 0x12403880931e26 0x3744f440819432)) (q (w 0x24c38e8729145a 0x1c4040897d11ce 0x374a040ca190092 0xd04028829d04ae) (w 0x9dc62782311ad6 0x40e40a6817a811b 0xa2c0468903175e 0x1a543918729000a))) (q (q (w 0x20400980931e26 0x2864024807104ee 0x1a41a78330811f 0x2a414583a70306) (w 0x54c0ab880705f6 0x23c057806f009e 0x54040804904ee 0x4e80b8a190026)) (q (w 0xc04811876f06e1 0x80485c803300ae 0x44047ba8a66802b 0x286480b80148067) (w 0xc00980bf007a 0xafc14583a6802b 0xb141a78277014e 0xf400a8049a02e)))) (q (q (q (w 0xc00980bf1432 0x4c34a80c0802b 0x50c0274057802a 0x1c403c8e1d183e) (w 0x402a034c20104ee 0x405c034406f8e46 0xf450c801500ae 0x560018013017e)) (q (w 0x23046aa82191139 0x42e44038033013e 0x21b201ec0af0402 0x2c34141801f0ea6) (w 0x3b646aa805d100e 0x286401e80431be6 0x544cb88e7015e 0x4c05f82010002))) (q (q (w 0x145c7cd40158006 0x80c2bb82b10b0e 0xeec026401f8982 0x43043ae85ff0aee) (w 0x2fc00a820114fa 0x4a01ec0030026 0x80401e801f0146 0xc00980bf002a)) (q (w 0x347c02e8474803f 0xf61dd8ed91aaa 0x44040a882270059 0xf43fe83710392) (w 0xa82016c2012172 0x355415e8c09216e 0x44840d383bb0286 0xb410f88591d92))))) (q (q (q (q (w 0xb600180bf0402 0xc05f80491431 0x4c00a801f005a 0x54c78c81fc8087) (w 0x125c65f81a708ea 0xd478d84d50c42 0x1262ff8e951ad6 0x7c01690170119)) (q (w 0x4c00180bf002a 0x984299404d9432 0x10202bc0730682 0x1c8c02b806f0d3a) (w 0x35ac0248a19009a 0x7c0168035000e 0x80400180bf002a 0x222a020c0130086))) (q (q (w 0x104024cc1f01a2 0x7c0168043006a 0x4c05f8201002a 0xd7c1eb40138006) (w 0x3cc07481d6802b 0xb7417a832100fa 0x3f0415d83b30c16 0x1946778fd300be)) (q (w 0x233c63588eb06be 0x1a8c00980030002 0x79433a88dd11ae 0xcfa00fc0130002) (w 0xea200fc01f0002 0x23745f98a41020a 0x1946778277012a 0x452c46888eb004e)))) (q (q (q (w 0xc00088cf11a6 0x7c0f286a30026 0x23b200fc00111ae 0x36a406183a91026) (w 0x9dc04a916d17e6 0x233c475806519de 0x234c8a588d10006 0x79435180130002)) (q (w 0x8e411e88dd1482 0x7e00088d7003e 0xaec12a841b05d1 0x22c15191151d56) (w 0x52c1c8807506c2 0xc46782770026 0xbbc59088ec806b 0x2024045871d0f7e))) (q (q (w 0x25c5b0833f1662 0x19d446e84bb006a 0x235c46988d111d6 0x9dc009801f10b6) (w 0x7940018001119e 0xbbc045871a806b 0x104469a830d11da 0x233c13b88d311a2)) (q (w 0x96431b40418006 0x1564152841f102a 0x16943848b4b0b4e 0x236c1f487b11b52) (w 0x1c7439488ed0052 0x23ac3528b310d36 0x235c46988df11a2 0xcfc00980010c22))))))) (q (q (q (q (q (q (w 0x1edc3dc884b149e 0x452c44080410053 0x79400f88d3006a 0x446b86a30002) (w 0x5600a812c803f 0x5446e823f0e29 0x23b46a188da802b 0xce438e8729031a)) (q (w 0x23ac009833f1662 0x7c45281e511a6 0xd60018001119e 0x452c4408029114d) (w 0x234c46881e5006a 0x1a8c000801f114a 0x29f200fc00111ae 0x4c00a8029807e))) (q (q (w 0xc00088cf11d6 0x9c3ae4015803e 0xd6100801320fa 0xa4009805f0129) (w 0x233c0098035002a 0x7c00380030002 0x600088d70d46 0x13740cf811701e1)) (q (w 0x1bb404b80a107d2 0x1ca436682af2252 0x43a403587230e3a 0x565a3912d1842) (w 0x1b6c89489eb012d 0xac415787290d9a 0x38c03587230e3a 0x400a8b47225a)))) (q (q (q (w 0x357a00ac1630026 0xeb40ce401f8006 0x34d469b83d11376 0x6441068a5f1b1e) (w 0x44a437686c3033e 0x1c74157872907d2 0xc74874864f0e46 0x45a3912d1842)) (q (w 0x45c3f94029802a 0x130c29c819f03b2 0xfa433f84432252 0x1c741578d310e52) (w 0x30840358723000a 0x40098563225a 0x17aa01acb470052 0x166c38c866d0d62))) (q (q (w 0x192429e839708ca 0x30748ba82ad05fe 0xfa489486bf09ba 0x48c2fe82af0e52) (w 0x308418e87230e3a 0x401a8097225a 0x2d1c01480150026 0x3bea00acb2f200e)) (q (w 0x73c66a802986ba 0x252c7ff83d304ee 0xd600986390006 0x10600180711299) (w 0x18e400181b903a5 0xa42fb40438026 0x3ffc1e98277039e 0xd40208043035e))))) (q (q (q (q (w 0xa600986390006 0xd600080151d86 0xd473e87290149 0xd600a80010052) (w 0x3d6400b83d30d9d 0x4c0018209010e 0x357432a80ca8087 0x1fc42eb902b0bf2)) (q (w 0x18e4001871b0086 0x401a827d0026 0x1a1c3674035802a 0x338425c86591cfe) (w 0xa2021c6391a72 0x235c00080150d46 0x19547e9404d806a 0x3aac13b82a30e36))) (q (q (w 0x235c02686a31906 0xc00a8035119e 0x44200ac0010026 0x51c32f8201004e) (w 0x2cbc8038013002a 0x13608080de806b 0x2934084807f03c1 0x40f464786d50ae2)) (q (w 0x41f43f183bb0af2 0xc00a80bf0402 0x4c01a81b50c72 0x16fc2aa40578002) (w 0x7cc2fb80570ada 0x540038201036a 0x4c01a80010c72 0x29f432f804c806b)))) (q (q (q (w 0x1b3a026c2010026 0x44464180cd18d6 0x7432b815b20fa 0x80405f804d006a) (w 0x4c0018001002a 0x2d1c0b390e88003 0x1dbc1e1401596ca 0xabc0df8242803b)) (q (w 0x25c610813321d2 0x1ac0a1806d1a5a 0x2014096890e806b 0x8b489082cb1d92) (w 0xd400a81430192 0x1b7465b401580d6 0x4cc157831d07d2 0x1ac0368b471842))) (q (q (w 0x1bb40b34015802a 0x1c7400a8b4721d2 0x56803912d0002 0xd600187291ab9) (w 0xdc026c17d0791 0x14416783911c3a 0x17dc636832b02ae 0x401a82770e52)) (q (w 0xc8a01bc013002a 0x155c1f385a3032e 0x25944aa88871156 0x45b413b894b12ae) (w 0x84403282eb003a 0x4c0018139014e 0x3fd200ec0410002 0x3c341f485a1153e)))))) (q (q (q (q (q (w 0x259c38e8d5c80af 0x21844aa84bb00ae 0xc4a5895712a2 0x30bc84f844080af) (w 0x31b433286bb1cce 0xb5c147863d076e 0xd84615800f064e 0x2f4533814d0722)) (q (w 0x2c34009835d0516 0x387202ec2770002 0x60429a8391009a 0xcac0ab8051059e) (w 0x1742fb8c6d0c5a 0xdc00e805704ee 0x4c00a80010082 0x39f201bc01f003b))) (q (q (w 0x15e00e804d8e52 0x2ebc65882f31579 0x27244db9039226a 0x1a8c38e896d1792) (w 0x15c00e8b3d1cfa 0x5401b8b0d0066 0x5600e8f6b0002 0x21a41f4830f1579)) (q (w 0x25b45e489c9136e 0x39f459e86a30e3a 0x3dac00a8057003a 0x2cf40134015803a) (w 0x760098001046e 0x1c744b6814f138d 0x14f400e8e7d0d46 0x8dc01384cf0be6)))) (q (q (q (w 0x7600980150002 0xaba01bc041168d 0xf9c1d8854b1a2e 0x90c18e80970e3a) (w 0x17ec036912d1842 0x5401a80790026 0x14d2020c0370002 0x16240c081570bd2)) (q (w 0xb343808cd50366 0x1ca438f85b70d82 0x4c00a804104ee 0xd601b8001006a) (w 0x13401a87291069 0x15bc1448f8a806b 0x8d47548c7908c2 0xe441e440418286))) (q (q (w 0xc03c82c680af 0x375202ec0150002 0x3abc26b84dd02aa 0x259c78685a91f1e) (w 0x25546ae88ab0e3a 0xdc001894b002e 0x137477a8096802f 0x2f3c7c78eaf0666)) (q (w 0x1c7415786dd0b52 0x44b461091290486 0x16a41cb8eae80bf 0xa2c4c180bd0dba) (w 0x33544b888ad0e3a 0x9dc0008b0d006e 0x1ea41b182d680db 0xd843da800f0666))))) (q (q (q (q (w 0xe5c0a6840d0722 0xa2c17e80bd14ce 0x9dc586871d06ba 0x78c01b805f00da) (w 0xd402e8001002e 0x8d402b406d8026 0x31b437d8157059e 0x1b42fb872f059a)) (q (w 0x540f1801700be 0xdc00080350026 0x534406401780ba 0x1413b817b0516) (w 0x4cc4f683e7032e 0x23144c08965106a 0xc01b805d002e 0x25a002c0350002))) (q (q (w 0x19d411d888f14c6 0x1ee44598a4f0462 0x2f244e48d3719da 0x26dc434871d061e) (w 0x2cf4351896d138e 0x7401a80051cfa 0x160008013002a 0xae433a82231105)) (q (w 0xd0414e822f11fa 0x2fc03980131d92 0x5610080010006 0x202c14e821d0571) (w 0x80403983ef2176 0x401c8012802f 0xecc0bf401d802a 0x714042803b01ce)))) (q (q (q (w 0x10405482091eb2 0x50c8ad8ea91aaa 0x5c00e8027183e 0x4c0398015006e) (w 0x1405f82010002 0x5e59e80158006 0x1ff485c8f7509f5 0x299a01ac20110b2)) (q (w 0xc00280bf0cb6 0x44840d390070002 0x41d780350286 0xc00280bf002a) (w 0x401c00a4035802e 0xcc35180448073 0x5c0008039161a 0x2fc01a80130cea))) (q (q (w 0x5e00a8003000a 0x27243948f81136d 0x1c744b688b31792 0x140638e7d0d46) (w 0xf2002c017002a 0x1c441404015845a 0x9422a893b001e 0x72c5ec81bb034a)) (q (w 0x1c740e7815700a2 0xa40358063225a 0x14009801b005a 0x212c16440178002) (w 0x3640d181270f7e 0x202440089011376 0x176c1df8ac30fd6 0x5c04b805309ba))))))))) (q (q (q (q (q (q (q (w 0x44a400a83e9063a 0x1ca403186ed055e 0x3084035912d0e3a 0xb401490e9006e) (w 0x1400080130036 0x264a00fc01f002f 0x39247fe8e67205a 0x7fc77180550d9e)) (q (w 0x69c31c8d2704f6 0x55c71d82871656 0x461d780130022 0x2c3c733857d14d9) (w 0x17dc331871d1966 0x18e40178f750352 0x6c00a8011200e 0x7c1d780050026))) (q (q (w 0x401a008c0170002 0x5c00f8011161a 0xa403540118002 0xf3a00ac003017e) (w 0x272481c89b7041a 0x44b438e872916ca 0x25b44dc8987175e 0x1c743948204802f)) (q (w 0x1a94896869f0d36 0x50c15a8333002e 0x4c7b9816d005a 0x1400880150776) (w 0x3dcc0b690e90002 0x400280150776 0x2f6407a82da802f 0x6e031815700a2)))) (q (q (q (w 0x2d9481c8dfb136d 0x1454896871d0e52 0x175400d809712da 0x2ec50f401f802a) (w 0x14c34f871d0e52 0x6c04b801f225a 0x4400a85d5005a 0x43a400b80050002)) (q (w 0x3c23080208037 0x1442b181bb1b7e 0x400a81cf0026 0x2a4128400f800a) (w 0x184c7e98bff029a 0xab423987f7061a 0x16a40cb83ed1aae 0x1ca4157912909ba))) (q (q (w 0x44b41f3864f0e3a 0x1a9401b82431842 0x4400a80630026 0x3c04b8001000a) (w 0x9c024400f8036 0x4c00d800f0402 0xaca007c0170022 0x80400380091c3a)) (q (w 0x3c014827707a6 0x40098015039e 0x268038007800a 0x38fa007c04d000d) (w 0x1ec2d489b90b7e 0x22cc5d789c9136e 0x2cf4351871d12da 0x2431c800f1cfa))))) (q (q (q (q (w 0x4c0028011000e 0x155472886ac800f 0xb42b680430b6a 0x18e40038201017e) (w 0xc00280110012 0xca002c0010026 0x2afa003c0010056 0x1409540098e46)) (q (w 0x143918d5c801f 0x1412240118006 0x50c04e8076802b 0x16042e9870119aa) (w 0x1c4391804f072e 0x1438d815d032a 0x40088013001e 0x143914017802a))) (q (q (w 0x2200bc0171cfa 0x9f403c4009800a 0x400280170022 0x29e42a58bca8037) (w 0x110480e8097149e 0x54c0a181570f72 0xe5c0278061081a 0x1c8c2f2815d032a)) (q (w 0x6c17e8009002e 0x4c00780050e36 0x1413e80010022 0x5400387c08013) (w 0x2400e8003017e 0x1e004801d065e 0x80401380692259 0x2fc00080070e46)))) (q (q (q (w 0x4c00280030012 0x34a001c00504fa 0x65413b83b90566 0x54033800f02ba) (w 0xc00280010e46 0x1413e80110026 0x2001c72d0003 0xfdc00040058692)) (q (w 0x263958000800f 0x2007d0f10001 0xf7400040118362 0x560d680008027) (w 0x200bc7210001 0x1c9c000401b87be 0x7e1ec8000803b 0x2010c05b0001))) (q (q (w 0xf6c000402584de 0xae1ea80008053 0x2016c3f90001 0x2cdc000402f9602) (w 0xd660c80008067 0x201bcdaf0001 0x396c00040399c96 0xf62f080008077)) (q (w 0x2020c0b50001 0x334c0004043a0a2 0x1261828000808b 0x2026ceeb0001) (w 0xd0c000404fa0d6 0x14e18f800080a3 0x202acb870001 0x24fc00040578726)))))) (q (q (q (q (q (w 0x1761b4800080b7 0x202fc1150001 0x92c028400184ce 0xe8c44840618772) (w 0x19e004912c80c7 0x1a6008801504c5 0x9fc30583b500a1 0x1d72035c0610042)) (q (w 0x9e1008027007e 0xfe01680070d11 0x2bda036cf610819 0x2443d8406f9eb2) (w 0x1edc42585810e02 0x1c02039cabf120a 0x212c2e985810696 0x1d655f89050f6e))) (q (q (w 0x10ac1bd85370105 0x1b4433a8621078a 0x1d46ae4077820e 0x1c0203cc83500eb) (w 0x449414a407b801e 0x293c26b84110e12 0x200c89b87bf10aa 0x177404e88090ffe)) (q (w 0x16042d08a5b0aa6 0xfcc52984af0ba6 0xd6435286110dba 0x8400b806f0c16) (w 0x17dc03382e900ba 0x1e41d1807b001e 0x1641158077157e 0x182c0838025003e)))) (q (q (q (w 0xba402e802100de 0x13c2fb80170006 0x357202ec00f00ce 0x17441a4077801e) (w 0x1ca02ec00f00ee 0x1e655f807786ee 0x3c00b800300ba 0x1760078d5d106a)) (q (w 0x210455982c10ba5 0x1ee55f83a3065a 0x130c2308083087d 0x1c0436e8abf14a6) (w 0x19d43108dd51986 0x1f403d8d5c80fb 0x1dc6ae407b89c6 0x18bc41a807b157e))) (q (q (w 0x7c115805d1936 0x1bc305800300b2 0x840278067002e 0xa400785f7004a) (w 0x15434d8146803f 0x7c014c0270062 0x434a00fc04f001e 0x1c368800d015a)) (q (w 0x3572006c02d007e 0xf8403a800d00e6 0x20d42fb806705d2 0x380a006c0670612) (w 0x4d418690d31f26 0x12401f8043000e 0x1e1f0804d005a 0x262c01985a901ed))))) (q (q (q (q (w 0xb6001899d115e 0x3e403680890809 0xb609a802d0746 0x25544558f0d13d5) (w 0xc016894d12ce 0x2e3408f88a4805b 0x234c88b88db11da 0xc401688348063)) (q (w 0xf8400684e3000e 0xc2400b801b0006 0x2400f8067009e 0x2b47dc90fe800f) (w 0x2c07480cf0a6a 0x332c2e183270072 0x2e033830906a6 0x22401b81171869))) (q (q (w 0x12a006cbff078e 0x1b1c399854d0ca2 0x212c559894101fe 0x1ef42d086dd10aa) (w 0x160438087b50f6e 0x3418684110ba6 0x2afc6ae86a50746 0xc3460d8abe805b)) (q (w 0x375447f800d0706 0x20d2006c675038e 0x98c598800d005a 0x5c005826b000a) (w 0xc174802b0666 0x17dc0038067003e 0x20d2002c04f0012 0x2e55f8d5d00ee)))) (q (q (q (w 0x240018017000a 0x1e7c3b18bfe800b 0xe8c61a83830112 0x2afc5988d5d026a) (w 0xccc00284e3106a 0xa4004801f000e 0x1600e804f0012 0x13cc12d40078026)) (q (w 0x20d455f87010ba6 0x2b414e400d9aba 0x3f4400a80788027 0x1c002805b1aba) (w 0x7e00b80030012 0x22402d80631ab9 0x4c12990d3157e 0x2cc400580150022))) (q (q (w 0x5c00f830d00ca 0x19c02780090006 0x2e00380050312 0x3f42008c02714f9) (w 0x443f18065002a 0x14005804f004e 0x33ba002c01d000e 0x9dc16a8ed32156)) (q (w 0x1e03380050082 0x15c01182f51c29 0x31b4313816f007a 0x3c01080250bee) (w 0x19c002800704ee 0x1ad43598a528017 0x1045a08627171a 0xc4c0088117072e))))))) (q (q (q (q (w 0x16c186806506c2 0x408c7e980530112 0x5c13b80710016 0x740338005000e) (w 0xe40768fd0800b 0x824587811d0386 0x1143678e491ffa 0x5c00e85f706f2)) (q (w 0x1d42003c0670012 0x126a005c36d06ce 0x174c56a8b310166 0x2afc0238a7d16ca) (w 0x6c0c480690032 0x21c032853d0016 0x9ac5268e09061a 0xec1bc8253000e))) (q (q (w 0x18e400485f70006 0x1400b804f003a 0x824367400b80ce 0xc2c0358fd3009e) (w 0x9dc0308051076a 0x1603380050016 0xbc006822d08e1 0x1b743cd901d006a)) (q (w 0xc6ae87010b02 0x16c00b84e30012 0x1c1c7826100be 0x413582650606) (w 0x13c002805f00ce 0x17dc6e94003803a 0x401090230012 0xc13b800500be)))) (w 0x2473e801d00ce 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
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
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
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
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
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
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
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
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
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
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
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
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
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
  intro h55 h59 h61 h95 h96 h97 h103 h125
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u128 := (R u127 (R u125 Z3248 125) 127)
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2479382 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z3759,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z777,Z4142,Z777,Z777⟩,(R Z1549 u96 96),(R u34 (R u18 Z2551 18) 34)⟩,⟨⟨Z293,Z3919,Z293,Z293⟩,Z962,(R u34 Z1916 34),Z2782⟩,⟨⟨(R Z484 u2 2),(R Z3993 u103 103),(R Z484 u2 2),(R Z484 u2 2)⟩,Z1167,(R u34 Z2125 34),Z3017⟩,⟨⟨Z613,Z4063,Z613,Z613⟩,(R (R Z1363 u31 31) u59 59),Z2275,Z3489⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3816,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z793,Z4158,Z793,Z793⟩,(R u98 Z1735 98),Z2630⟩,⟨⟨Z329,Z3938,Z329,Z329⟩,(R u82 Z1008 82),(R u55 Z1961 55),(R u63 (R u55 Z2824 55) 63)⟩,⟨⟨Z518,Z4012,Z518,Z518⟩,Z1212,(R (R Z2191 u47 47) u59 59),(R u127 (R u125 Z3154 125) 127)⟩,⟨⟨Z637,Z4081,Z637,Z637⟩,Z1400,Z2332,Z3574⟩⟩,⟨⟨⟨Z194,Z3863,Z194,Z194⟩,(R Z824 u96 96),(R (R Z1794 u97 97) u103 103),Z2682⟩,⟨⟨Z387,Z3957,Z387,Z387⟩,Z1065,Z2034,Z2912⟩,⟨⟨Z543,Z4029,Z543,Z543⟩,Z1259,Z2226,(R u125 Z3212 125)⟩,⟨⟨Z667,(R Z4109 u103 103),Z667,Z667⟩,(R Z1441 u96 96),Z2368,Z3620⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3901,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z902 82),(R u98 Z1841 98),(R Z2725 u61 61)⟩,⟨⟨(R u1 Z424 1),Z3974,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u82 Z1109 82),Z2083,Z2969⟩,⟨⟨Z564,Z4046,Z564,Z564⟩,(R u18 Z1303 18),Z2254,Z3417⟩,⟨⟨Z723,Z4125,Z723,Z723⟩,Z1500,(R Z2461 u64 64),Z3697⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3764,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z781,Z4146,Z781,Z781⟩,(R Z1627 u31 31),(R u98 (R u82 Z2577 82) 98)⟩,⟨⟨Z300,Z3924,Z300,Z300⟩,Z967,(R u34 Z1924 34),Z2795⟩,⟨⟨Z497,Z3997,Z497,Z497⟩,(R (R Z1180 u95 95) u119 119),(R u98 Z2145 98),(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z618,(R Z4068 u96 96),Z618,Z618⟩,Z1370,Z2285,Z3496⟩⟩,⟨⟨⟨Z146,Z3833,Z146,Z146⟩,⟨Z797,Z4162,Z797,Z797⟩,(R u98 Z1740 98),(R Z2643 u119 119)⟩,⟨⟨Z340,Z3943,Z340,Z340⟩,(R u82 Z1012 82),(R u55 Z1974 55),(R u55 Z2865 55)⟩,⟨⟨Z522,Z4016,Z522,Z522⟩,Z1224,Z2198,(R u127 (R u125 Z3164 125) 127)⟩,⟨⟨Z647,Z4091,Z647,Z647⟩,Z1406,Z2339,Z3589⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3873,(R u1 Z201 1),(R u1 Z201 1)⟩,(R u18 (R u1 Z833 1) 18),(R u34 Z1810 34),Z2696⟩,⟨⟨Z396,Z3961,Z396,Z396⟩,Z1074,Z2054,(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z547,Z4033,Z547,Z547⟩,Z1267,Z2231,Z3319⟩,⟨⟨Z671,(R Z4113 u103 103),Z671,Z671⟩,(R Z1446 u96 96),Z2374,Z3639⟩⟩,⟨⟨⟨Z244,(R Z3906 u103 103),Z244,Z244⟩,(R u82 Z909 82),Z1866,Z2736⟩,⟨⟨(R u65 Z440 65),Z3978,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u82 Z1119 82),Z2093,Z2978⟩,⟨⟨Z588,(R Z4050 u96 96),Z588,Z588⟩,(R u82 Z1319 82),Z2258,Z3439⟩,⟨⟨(R (R Z749 u31 31) u47 47),Z4129,(R (R Z749 u31 31) u47 47),(R (R Z749 u31 31) u47 47)⟩,Z1504,Z2479,Z3718⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3773,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨Z785,Z4150,Z785,Z785⟩,(R (R Z1631 u31 31) u64 64),Z2594⟩,⟨⟨Z307,Z3929,Z307,Z307⟩,(R u18 Z974 18),(R u98 Z1938 98),(R u63 (R u55 Z2808 55) 63)⟩,⟨⟨(R Z509 u66 66),Z4004,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1191,(R u98 Z2154 98),Z3117⟩,⟨⟨Z625,(R Z4072 u96 96),Z625,Z625⟩,(R (R Z1390 u95 95) u123 123),(R (R Z2300 u47 47) u61 61),Z3524⟩⟩,⟨⟨⟨Z172,Z3841,Z172,Z172⟩,⟨Z807,Z4166,Z807,Z807⟩,Z1751,Z2655⟩,⟨⟨(R Z352 u103 103),Z3947,(R Z352 u103 103),(R Z352 u103 103)⟩,Z1038,Z2013,Z2897⟩,⟨⟨Z529,Z4020,Z529,Z529⟩,(R Z1234 u96 96),(R (R Z2217 u111 111) u123 123),Z3177⟩,⟨⟨Z652,Z4099,Z652,Z652⟩,Z1413,Z2351,Z3596⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3878,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 (R u65 Z859 65) 82),(R u98 Z1826 98),(R u55 Z2701 55)⟩,⟨⟨Z404,Z3965,Z404,Z404⟩,(R u18 Z1082 18),(R Z2058 u103 103),Z2948⟩,⟨⟨Z554,(R Z4038 u103 103),Z554,Z554⟩,Z1282,Z2239,Z3328⟩,⟨⟨Z704,Z4117,Z704,Z704⟩,(R (R Z1471 u31 31) u61 61),Z2379,Z3654⟩⟩,⟨⟨⟨Z262,Z3911,Z262,Z262⟩,(R u82 (R Z916 u66 66) 82),(R (R Z1899 u97 97) u103 103),Z2755⟩,⟨⟨(R u65 Z447 65),Z3982,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1130,Z2106,Z2994⟩,⟨⟨Z594,Z4055,Z594,Z594⟩,(R u82 Z1328 82),Z2265,Z3460⟩,⟨⟨Z755,Z4133,Z755,Z755⟩,Z1513,(R (R Z2485 u111 111) u128 128),Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3800,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z789,Z4154,Z789,Z789⟩,(R u34 (R u1 Z1668 1) 34),(R u55 Z2601 55)⟩,⟨⟨Z315,Z3934,Z315,Z315⟩,(R u82 Z997 82),(R u98 Z1948 98),(R u63 (R u55 Z2817 55) 63)⟩,⟨⟨Z513,Z4008,Z513,Z513⟩,Z1200,(R u98 Z2161 98),(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z630,(R Z4076 u96 96),Z630,Z630⟩,Z1395,(R Z2324 u111 111),Z3553⟩⟩,⟨⟨⟨Z186,Z3858,Z186,Z186⟩,Z814,Z1769,Z2678⟩,⟨⟨Z378,Z3952,Z378,Z378⟩,Z1052,Z2019,(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z536,Z4025,Z536,Z536⟩,Z1242,(R (R Z2221 u111 111) u123 123),(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z658,(R Z4105 u103 103),Z658,Z658⟩,Z1429,Z2359,Z3616⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3896,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u18 Z890 18),(R u98 Z1837 98),Z2710⟩,⟨⟨(R u1 Z417 1),Z3970,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u18 Z1095 18),Z2065,(R Z2962 u123 123)⟩,⟨⟨Z558,Z4042,Z558,Z558⟩,Z1288,Z2243,Z3341⟩,⟨⟨Z719,Z4121,Z719,Z719⟩,(R u125 Z1482 125),(R (R Z2456 u47 47) u64 64),Z3680⟩⟩,⟨⟨⟨Z281,Z3915,Z281,Z281⟩,Z950,Z1905,Z2768⟩,⟨⟨Z455,Z3986,Z455,Z455⟩,(R u55 Z1142 55),(R Z2115 u97 97),Z3007⟩,⟨⟨Z607,Z4059,Z607,Z607⟩,(R u82 Z1334 82),Z2269,Z3465⟩,⟨⟨(R (R Z773 u95 95) u111 111),Z4137,(R (R Z773 u95 95) u111 111),(R (R Z773 u95 95) u111 111)⟩,Z1534,Z2525,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3760,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,⟨Z778,Z4143,Z778,Z778⟩,(R Z1550 u96 96),(R u34 (R u18 Z2557 18) 34)⟩,⟨⟨(R Z296 u66 66),Z3921,(R Z296 u66 66),(R Z296 u66 66)⟩,Z963,(R u34 Z1917 34),Z2783⟩,⟨⟨Z486,(R Z3994 u103 103),Z486,Z486⟩,(R (R Z1177 u95 95) u119 119),(R u34 Z2128 34),Z3071⟩,⟨⟨Z614,Z4064,Z614,Z614⟩,(R (R Z1364 u31 31) u59 59),Z2276,Z3491⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3817,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z794,Z4159,Z794,Z794⟩,(R u98 Z1736 98),Z2636⟩,⟨⟨Z331,Z3939,Z331,Z331⟩,(R u82 Z1009 82),(R u55 Z1964 55),(R u63 (R u55 Z2826 55) 63)⟩,⟨⟨Z519,Z4013,Z519,Z519⟩,Z1214,(R (R Z2193 u47 47) u59 59),(R u127 (R u125 Z3161 125) 127)⟩,⟨⟨Z638,Z4083,Z638,Z638⟩,Z1401,Z2333,Z3575⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3864,(R u1 Z195 1),(R u1 Z195 1)⟩,(R Z827 u96 96),(R (R Z1795 u97 97) u103 103),Z2690⟩,⟨⟨Z388,Z3958,Z388,Z388⟩,Z1070,Z2051,Z2922⟩,⟨⟨Z544,Z4030,Z544,Z544⟩,Z1262,Z2228,(R Z3229 u128 128)⟩,⟨⟨Z668,(R Z4110 u103 103),Z668,Z668⟩,(R Z1442 u96 96),Z2369,Z3632⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3902,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z903 82),Z1850,(R u125 Z2731 125)⟩,⟨⟨(R u1 Z426 1),Z3975,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u82 Z1113 82),Z2086,Z2971⟩,⟨⟨Z565,Z4047,Z565,Z565⟩,(R u18 Z1308 18),Z2255,Z3424⟩,⟨⟨Z724,Z4126,Z724,Z724⟩,Z1501,Z2472,Z3703⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3765,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z782,Z4147,Z782,Z782⟩,(R (R Z1628 u31 31) u64 64),(R u98 (R u82 Z2583 82) 98)⟩,⟨⟨Z302,(R Z3925 u96 96),Z302,Z302⟩,Z970,(R u98 Z1932 98),Z2801⟩,⟨⟨Z498,Z3998,Z498,Z498⟩,(R (R Z1181 u95 95) u119 119),(R u98 Z2148 98),(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z621,(R Z4069 u96 96),Z621,Z621⟩,Z1375,Z2294,Z3498⟩⟩,⟨⟨⟨Z158,Z3835,Z158,Z158⟩,⟨Z798,Z4163,Z798,Z798⟩,(R u98 Z1742 98),(R (R Z2645 u119 119) u123 123)⟩,⟨⟨Z343,Z3944,Z343,Z343⟩,Z1021,(R u55 Z1977 55),(R u55 Z2866 55)⟩,⟨⟨Z524,Z4017,Z524,Z524⟩,Z1227,Z2200,(R u127 (R u125 Z3165 125) 127)⟩,⟨⟨Z648,Z4093,Z648,Z648⟩,Z1407,Z2341,Z3591⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3874,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u18 (R u1 Z836 1) 18),(R u34 Z1811 34),Z2697⟩,⟨⟨Z400,Z3962,Z400,Z400⟩,Z1076,Z2055,(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z548,Z4034,Z548,Z548⟩,Z1273,Z2233,Z3323⟩,⟨⟨Z694,Z4114,Z694,Z694⟩,Z1447,Z2375,Z3641⟩⟩,⟨⟨⟨Z247,Z3907,Z247,Z247⟩,(R u82 Z910 82),Z1867,(R u125 Z2744 125)⟩,⟨⟨(R u65 Z441 65),Z3979,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u82 Z1120 82),Z2094,Z2989⟩,⟨⟨Z590,Z4051,Z590,Z590⟩,(R u82 Z1322 82),Z2259,Z3452⟩,⟨⟨(R (R Z750 u31 31) u47 47),Z4130,(R (R Z750 u31 31) u47 47),(R (R Z750 u31 31) u47 47)⟩,Z1506,(R (R Z2482 u111 111) u128 128),Z3719⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3774,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z786,Z4151,Z786,Z786⟩,(R Z1632 u64 64),(R u55 Z2595 55)⟩,⟨⟨Z308,Z3930,Z308,Z308⟩,(R u18 Z981 18),(R u98 Z1942 98),(R u63 (R u55 Z2811 55) 63)⟩,⟨⟨(R Z510 u66 66),Z4005,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1192,(R u98 Z2157 98),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z626,(R Z4073 u96 96),Z626,Z626⟩,(R (R Z1392 u95 95) u123 123),(R (R Z2302 u47 47) u61 61),Z3525⟩⟩,⟨⟨⟨Z176,Z3848,Z176,Z176⟩,⟨Z808,Z4167,Z808,Z808⟩,Z1754,Z2656⟩,⟨⟨Z353,(R Z3949 u103 103),Z353,Z353⟩,Z1043,Z2015,Z2898⟩,⟨⟨Z530,(R Z4022 u103 103),Z530,Z530⟩,Z1235,(R Z2218 u111 111),(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z653,Z4101,Z653,Z653⟩,Z1423,Z2356,Z3613⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3879,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 (R u65 Z862 65) 82),(R u98 Z1827 98),(R u55 Z2703 55)⟩,⟨⟨Z405,(R Z3966 u96 96),Z405,Z405⟩,(R u18 Z1083 18),(R Z2059 u103 103),(R u125 Z2955 125)⟩,⟨⟨Z555,Z4039,Z555,Z555⟩,Z1285,Z2240,Z3333⟩,⟨⟨Z709,Z4118,Z709,Z709⟩,(R (R Z1473 u31 31) u61 61),Z2380,Z3656⟩⟩,⟨⟨⟨Z275,Z3912,Z275,Z275⟩,Z917,(R (R Z1900 u97 97) u103 103),Z2761⟩,⟨⟨(R u65 Z449 65),Z3983,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u55 Z1133 55),(R Z2111 u97 97),Z2995⟩,⟨⟨Z597,Z4056,Z597,Z597⟩,(R u82 Z1329 82),Z2266,Z3462⟩,⟨⟨Z761,Z4134,Z761,Z761⟩,Z1515,(R (R Z2486 u111 111) u128 128),Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z3801,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z790,Z4155,Z790,Z790⟩,(R u34 (R u1 Z1669 1) 34),(R u55 Z2606 55)⟩,⟨⟨Z318,Z3935,Z318,Z318⟩,(R u82 Z998 82),(R u98 Z1949 98),(R u63 (R u55 Z2820 55) 63)⟩,⟨⟨Z515,Z4009,Z515,Z515⟩,Z1202,(R u98 Z2163 98),(R u127 (R u125 Z3151 125) 127)⟩,⟨⟨Z632,(R Z4077 u96 96),Z632,Z632⟩,Z1397,Z2329,Z3559⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3859,(R Z190 u66 66),(R Z190 u66 66)⟩,Z816,Z1780,Z2679⟩,⟨⟨Z379,Z3954,Z379,Z379⟩,Z1053,Z2020,(R Z2908 u119 119)⟩,⟨⟨Z539,Z4026,Z539,Z539⟩,Z1247,(R (R Z2222 u111 111) u123 123),(R u125 Z3208 125)⟩,⟨⟨Z659,(R Z4106 u103 103),Z659,Z659⟩,Z1430,Z2362,Z3617⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3897,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u18 Z894 18),(R u98 Z1838 98),(R u55 Z2712 55)⟩,⟨⟨(R u1 Z420 1),Z3971,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u82 Z1103 82),Z2070,Z2965⟩,⟨⟨Z559,Z4043,Z559,Z559⟩,(R u18 Z1290 18),Z2250,Z3395⟩,⟨⟨Z720,Z4122,Z720,Z720⟩,(R u125 Z1491 125),(R (R Z2458 u47 47) u64 64),Z3684⟩⟩,⟨⟨⟨Z282,Z3916,Z282,Z282⟩,Z952,(R u34 Z1910 34),Z2773⟩,⟨⟨Z459,(R Z3987 u96 96),Z459,Z459⟩,(R u55 Z1145 55),(R Z2116 u97 97),Z3012⟩,⟨⟨Z609,Z4060,Z609,Z609⟩,Z1337,Z2270,Z3467⟩,⟨⟨(R (R Z774 u95 95) u111 111),Z4138,(R (R Z774 u95 95) u111 111),(R (R Z774 u95 95) u111 111)⟩,Z1545,(R Z2537 u97 97),Z3745⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3762,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z779,Z4144,Z779,Z779⟩,(R Z1552 u96 96),(R u34 (R u18 Z2560 18) 34)⟩,⟨⟨(R Z298 u66 66),Z3922,(R Z298 u66 66),(R Z298 u66 66)⟩,Z964,(R u34 Z1918 34),Z2793⟩,⟨⟨Z489,Z3995,Z489,Z489⟩,(R Z1178 u119 119),(R u34 Z2131 34),Z3087⟩,⟨⟨Z616,(R Z4065 u96 96),Z616,Z616⟩,(R (R Z1366 u31 31) u59 59),Z2281,Z3493⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3823,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z795,Z4160,Z795,Z795⟩,(R u98 Z1737 98),(R (R Z2641 u119 119) u123 123)⟩,⟨⟨Z332,Z3940,Z332,Z332⟩,(R u82 Z1010 82),(R u55 Z1968 55),Z2859⟩,⟨⟨Z520,Z4014,Z520,Z520⟩,Z1215,(R (R Z2195 u47 47) u59 59),(R u127 (R u125 Z3162 125) 127)⟩,⟨⟨Z645,Z4085,Z645,Z645⟩,Z1403,Z2335,Z3578⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3866,(R u1 Z199 1),(R u1 Z199 1)⟩,(R Z828 u96 96),Z1799,Z2691⟩,⟨⟨Z394,Z3959,Z394,Z394⟩,Z1071,Z2052,(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z545,Z4031,Z545,Z545⟩,Z1264,Z2229,Z3317⟩,⟨⟨Z669,(R Z4111 u103 103),Z669,Z669⟩,(R Z1443 u96 96),Z2370,Z3633⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z3903 u96 96),(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z906 82),Z1852,Z2733⟩,⟨⟨(R u65 Z434 65),Z3976,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u82 Z1114 82),Z2088,Z2972⟩,⟨⟨Z574,Z4048,Z574,Z574⟩,Z1311,Z2256,Z3434⟩,⟨⟨(R (R Z747 u31 31) u47 47),Z4127,(R (R Z747 u31 31) u47 47),(R (R Z747 u31 31) u47 47)⟩,Z1502,Z2474,Z3706⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3769,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z783,Z4148,Z783,Z783⟩,(R (R Z1629 u31 31) u64 64),(R u98 (R u82 Z2586 82) 98)⟩,⟨⟨Z304,Z3926,Z304,Z304⟩,(R u18 Z971 18),(R u98 Z1936 98),Z2804⟩,⟨⟨Z504,Z3999,Z504,Z504⟩,Z1182,(R u98 Z2151 98),(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z622,(R Z4070 u96 96),Z622,Z622⟩,Z1381,(R (R Z2297 u47 47) u61 61),Z3505⟩⟩,⟨⟨⟨Z159,Z3837,Z159,Z159⟩,⟨Z804,Z4164,Z804,Z804⟩,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2646 u119 119) u123 123)⟩,⟨⟨(R Z348 u103 103),Z3945,(R Z348 u103 103),(R Z348 u103 103)⟩,Z1023,(R Z1980 u47 47),(R u55 Z2869 55)⟩,⟨⟨Z525,Z4018,Z525,Z525⟩,(R Z1229 u96 96),Z2205,(R u127 (R u125 Z3166 125) 127)⟩,⟨⟨Z650,Z4095,Z650,Z650⟩,Z1411,Z2343,Z3593⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3875,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 (R u1 Z838 1) 18),(R u34 Z1813 34),Z2699⟩,⟨⟨Z401,Z3963,Z401,Z401⟩,(R u18 Z1077 18),Z2056,(R u125 Z2944 125)⟩,⟨⟨Z550,(R Z4035 u96 96),Z550,Z550⟩,Z1274,Z2235,Z3325⟩,⟨⟨Z695,Z4115,Z695,Z695⟩,(R (R Z1469 u31 31) u61 61),Z2376,Z3644⟩⟩,⟨⟨⟨Z249,Z3908,Z249,Z249⟩,(R u82 Z912 82),Z1875,(R Z2749 u119 119)⟩,⟨⟨(R u65 Z443 65),Z3980,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1126,Z2102,Z2991⟩,⟨⟨Z592,(R Z4053 u103 103),Z592,Z592⟩,(R u82 Z1323 82),Z2261,Z3456⟩,⟨⟨Z751,Z4131,Z751,Z751⟩,Z1509,(R Z2483 u111 111),Z3722⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3794,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z787,Z4152,Z787,Z787⟩,(R u34 (R u1 Z1663 1) 34),Z2598⟩,⟨⟨Z309,Z3931,Z309,Z309⟩,(R u18 Z983 18),(R u98 Z1943 98),(R u63 (R u55 Z2814 55) 63)⟩,⟨⟨(R Z511 u66 66),Z4006,(R Z511 u66 66),(R Z511 u66 66)⟩,Z1196,(R u98 Z2158 98),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z627,(R Z4074 u96 96),Z627,Z627⟩,(R (R Z1393 u95 95) u123 123),Z2307,Z3546⟩⟩,⟨⟨⟨Z184,Z3849,Z184,Z184⟩,Z810,Z1763,Z2667⟩,⟨⟨Z372,Z3950,Z372,Z372⟩,Z1046,Z2016,Z2904⟩,⟨⟨Z531,Z4023,Z531,Z531⟩,Z1236,(R (R Z2219 u111 111) u123 123),(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z656,(R Z4103 u103 103),Z656,Z656⟩,Z1424,Z2357,Z3614⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3881,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u82 (R u65 Z864 65) 82),(R u98 Z1828 98),(R u55 Z2704 55)⟩,⟨⟨Z406,Z3967,Z406,Z406⟩,(R u18 Z1089 18),(R Z2060 u103 103),(R u125 Z2957 125)⟩,⟨⟨Z556,Z4040,Z556,Z556⟩,Z1286,Z2241,Z3337⟩,⟨⟨Z715,Z4119,Z715,Z715⟩,(R u125 Z1480 125),Z2435,Z3661⟩⟩,⟨⟨⟨Z276,Z3913,Z276,Z276⟩,Z940,(R (R Z1901 u97 97) u103 103),Z2762⟩,⟨⟨(R u65 Z450 65),Z3984,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u55 Z1136 55),(R Z2112 u97 97),Z3003⟩,⟨⟨Z604,Z4057,Z604,Z604⟩,(R u82 Z1331 82),Z2267,Z3463⟩,⟨⟨(R Z771 u95 95),Z4135,(R Z771 u95 95),(R Z771 u95 95)⟩,Z1516,Z2488,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z3813,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z791,Z4156,Z791,Z791⟩,(R u34 Z1719 34),Z2623⟩,⟨⟨Z320,Z3936,Z320,Z320⟩,(R u82 Z1000 82),(R u98 Z1950 98),(R u63 (R u55 Z2821 55) 63)⟩,⟨⟨Z516,Z4010,Z516,Z516⟩,Z1205,Z2170,(R u127 (R u125 Z3152 125) 127)⟩,⟨⟨Z633,(R Z4078 u96 96),Z633,Z633⟩,Z1398,Z2330,Z3564⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3860,(R Z191 u66 66),(R Z191 u66 66)⟩,Z818,Z1781,Z2680⟩,⟨⟨Z383,Z3955,Z383,Z383⟩,Z1063,Z2021,(R (R Z2909 u119 119) u128 128)⟩,⟨⟨Z541,Z4027,Z541,Z541⟩,Z1248,Z2223,(R u125 Z3209 125)⟩,⟨⟨Z663,(R Z4107 u103 103),Z663,Z663⟩,Z1436,Z2364,Z3618⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3899,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u18 (R Z900 u2 2) 18),(R u98 Z1839 98),(R u55 Z2713 55)⟩,⟨⟨(R u1 Z421 1),Z3972,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u82 Z1107 82),Z2076,Z2966⟩,⟨⟨Z560,Z4044,Z560,Z560⟩,(R u18 Z1297 18),Z2252,Z3399⟩,⟨⟨Z721,Z4123,Z721,Z721⟩,(R u125 Z1493 125),(R (R Z2459 u47 47) u64 64),Z3688⟩⟩,⟨⟨⟨Z287,Z3917,Z287,Z287⟩,Z960,(R u34 Z1911 34),Z2776⟩,⟨⟨Z460,(R Z3988 u96 96),Z460,Z460⟩,Z1156,Z2117,Z3015⟩,⟨⟨Z610,Z4061,Z610,Z610⟩,Z1341,Z2271,Z3471⟩,⟨⟨(R (R Z775 u95 95) u111 111),Z4139,(R (R Z775 u95 95) u111 111),(R (R Z775 u95 95) u111 111)⟩,Z1546,(R Z2538 u97 97),Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3763,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z780,Z4145,Z780,Z780⟩,Z1617,(R u34 (R u18 Z2561 18) 34)⟩,⟨⟨(R Z299 u66 66),Z3923,(R Z299 u66 66),(R Z299 u66 66)⟩,Z966,(R u34 Z1922 34),Z2794⟩,⟨⟨Z491,Z3996,Z491,Z491⟩,(R (R Z1179 u95 95) u119 119),(R u34 Z2137 34),(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z617,(R (R Z4067 u96 96) u103 103),Z617,Z617⟩,(R (R Z1367 u31 31) u59 59),Z2283,Z3495⟩⟩,⟨⟨⟨Z139,Z3830,Z139,Z139⟩,⟨Z796,Z4161,Z796,Z796⟩,(R u98 Z1739 98),(R (R Z2642 u119 119) u123 123)⟩,⟨⟨Z334,Z3942,Z334,Z334⟩,(R u82 Z1011 82),(R u55 Z1970 55),(R u55 Z2863 55)⟩,⟨⟨Z521,Z4015,Z521,Z521⟩,Z1218,(R (R Z2196 u47 47) u59 59),(R u127 (R u125 Z3163 125) 127)⟩,⟨⟨Z646,Z4087,Z646,Z646⟩,Z1404,Z2337,Z3579⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3868,(R u1 Z200 1),(R u1 Z200 1)⟩,(R Z829 u96 96),(R u34 Z1803 34),Z2692⟩,⟨⟨Z395,Z3960,Z395,Z395⟩,Z1072,Z2053,(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z546,Z4032,Z546,Z546⟩,Z1265,Z2230,Z3318⟩,⟨⟨Z670,(R Z4112 u103 103),Z670,Z670⟩,(R Z1445 u96 96),Z2371,Z3635⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3904,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z907 82),Z1854,(R u125 Z2735 125)⟩,⟨⟨(R u65 Z437 65),Z3977,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u82 Z1115 82),Z2091,Z2977⟩,⟨⟨Z587,Z4049,Z587,Z587⟩,(R u82 Z1316 82),Z2257,Z3437⟩,⟨⟨(R (R Z748 u31 31) u47 47),Z4128,(R (R Z748 u31 31) u47 47),(R (R Z748 u31 31) u47 47)⟩,Z1503,Z2476,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3771,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z784,Z4149,Z784,Z784⟩,(R (R Z1630 u31 31) u64 64),(R u98 (R u82 Z2587 82) 98)⟩,⟨⟨Z305,(R Z3928 u103 103),Z305,Z305⟩,(R u18 Z972 18),(R u98 Z1937 98),Z2805⟩,⟨⟨(R Z507 u66 66),Z4000,(R Z507 u66 66),(R Z507 u66 66)⟩,Z1190,(R u98 Z2152 98),Z3111⟩,⟨⟨Z624,(R Z4071 u96 96),Z624,Z624⟩,(R (R Z1389 u95 95) u123 123),(R (R Z2299 u47 47) u61 61),Z3521⟩⟩,⟨⟨⟨Z160,Z3840,Z160,Z160⟩,⟨Z805,Z4165,Z805,Z805⟩,Z1746,Z2647⟩,⟨⟨(R Z349 u103 103),(R Z3946 u96 96),(R Z349 u103 103),(R Z349 u103 103)⟩,Z1025,Z2011,Z2872⟩,⟨⟨Z528,(R Z4019 u96 96),Z528,Z528⟩,(R Z1230 u96 96),Z2211,(R u125 Z3175 125)⟩,⟨⟨Z651,Z4097,Z651,Z651⟩,Z1412,Z2345,Z3595⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3876,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 (R u1 Z840 1) 18),Z1824,Z2700⟩,⟨⟨Z403,Z3964,Z403,Z403⟩,(R u18 Z1081 18),Z2057,Z2946⟩,⟨⟨Z551,Z4036,Z551,Z551⟩,Z1277,Z2236,Z3327⟩,⟨⟨Z702,Z4116,Z702,Z702⟩,(R (R Z1470 u31 31) u61 61),Z2378,Z3651⟩⟩,⟨⟨⟨Z261,Z3909,Z261,Z261⟩,(R u82 Z914 82),Z1887,Z2753⟩,⟨⟨(R u65 Z446 65),Z3981,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1129,Z2103,Z2992⟩,⟨⟨Z593,Z4054,Z593,Z593⟩,(R u82 Z1325 82),Z2262,Z3458⟩,⟨⟨Z752,Z4132,Z752,Z752⟩,Z1510,(R (R Z2484 u111 111) u128 128),Z3724⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3799,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z788,Z4153,Z788,Z788⟩,(R u34 (R u1 Z1666 1) 34),(R u55 Z2600 55)⟩,⟨⟨Z310,Z3933,Z310,Z310⟩,(R u18 Z985 18),(R u98 Z1944 98),(R u63 (R u55 Z2815 55) 63)⟩,⟨⟨Z512,Z4007,Z512,Z512⟩,Z1199,(R u98 Z2160 98),(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z628,(R Z4075 u96 96),Z628,Z628⟩,Z1394,Z2309,Z3547⟩⟩,⟨⟨⟨Z185,Z3854,Z185,Z185⟩,Z812,Z1764,Z2670⟩,⟨⟨Z377,Z3951,Z377,Z377⟩,Z1051,Z2018,(R (R Z2906 u119 119) u128 128)⟩,⟨⟨Z532,Z4024,Z532,Z532⟩,Z1239,(R Z2220 u123 123),(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z657,(R Z4104 u103 103),Z657,Z657⟩,Z1428,Z2358,Z3615⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3895,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 (R u65 Z866 65) 82),(R u98 Z1836 98),Z2706⟩,⟨⟨(R u1 Z408 1),(R Z3969 u103 103),(R u1 Z408 1),(R u1 Z408 1)⟩,(R u18 Z1094 18),Z2064,Z2958⟩,⟨⟨Z557,Z4041,Z557,Z557⟩,Z1287,Z2242,Z3339⟩,⟨⟨Z718,Z4120,Z718,Z718⟩,Z1481,Z2453,Z3670⟩⟩,⟨⟨⟨Z277,Z3914,Z277,Z277⟩,Z948,(R (R Z1904 u97 97) u103 103),Z2767⟩,⟨⟨(R u65 Z452 65),Z3985,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u55 Z1139 55),(R Z2114 u97 97),Z3004⟩,⟨⟨Z606,Z4058,Z606,Z606⟩,(R u82 Z1332 82),Z2268,Z3464⟩,⟨⟨(R Z772 u111 111),Z4136,(R Z772 u111 111),(R Z772 u111 111)⟩,Z1532,Z2511,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),Z3814,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z792,Z4157,Z792,Z792⟩,(R u34 (R Z1729 u2 2) 34),Z2624⟩,⟨⟨Z328,Z3937,Z328,Z328⟩,(R u82 Z1007 82),Z1955,(R u63 (R u55 Z2823 55) 63)⟩,⟨⟨Z517,Z4011,Z517,Z517⟩,Z1211,Z2174,(R u127 (R u125 Z3153 125) 127)⟩,⟨⟨Z634,(R Z4079 u103 103),Z634,Z634⟩,Z1399,Z2331,Z3572⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3861,(R Z193 u66 66),(R Z193 u66 66)⟩,Z821,Z1792,Z2681⟩,⟨⟨Z386,Z3956,Z386,Z386⟩,Z1064,Z2031,(R (R Z2910 u119 119) u128 128)⟩,⟨⟨Z542,Z4028,Z542,Z542⟩,Z1256,Z2224,(R u125 Z3211 125)⟩,⟨⟨Z664,(R Z4108 u103 103),Z664,Z664⟩,Z1440,Z2367,Z3619⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3900,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z901 82),(R u98 Z1840 98),(R u55 Z2716 55)⟩,⟨⟨(R u1 Z423 1),Z3973,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u82 Z1108 82),Z2080,Z2968⟩,⟨⟨Z562,Z4045,Z562,Z562⟩,(R u18 Z1299 18),Z2253,Z3413⟩,⟨⟨Z722,Z4124,Z722,Z722⟩,(R Z1494 u95 95),(R (R Z2460 u47 47) u64 64),Z3691⟩⟩,⟨⟨⟨Z288,Z3918,Z288,Z288⟩,Z961,(R u34 Z1912 34),Z2781⟩,⟨⟨Z471,Z3991,Z471,Z471⟩,Z1161,(R u34 Z2122 34),Z3016⟩,⟨⟨Z612,Z4062,Z612,Z612⟩,(R Z1362 u31 31),Z2273,Z3488⟩,⟨⟨(R (R Z776 u95 95) u111 111),Z4140,(R (R Z776 u95 95) u111 111),(R (R Z776 u95 95) u111 111)⟩,(R Z1548 u96 96),(R Z2539 u97 97),Z3758⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
