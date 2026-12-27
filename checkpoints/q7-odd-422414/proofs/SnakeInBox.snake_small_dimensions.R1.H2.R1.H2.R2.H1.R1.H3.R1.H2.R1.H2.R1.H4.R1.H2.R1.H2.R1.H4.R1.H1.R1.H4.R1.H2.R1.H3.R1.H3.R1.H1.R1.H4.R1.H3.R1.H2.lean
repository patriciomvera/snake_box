import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H3_R1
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
private def s2568015 : Store4 := (node (node (node (node (node (lf 155659) (lf 1396146674501828646) (lf 16175177933) (lf 155659)) (node (lf 7674566190327676371080) (lf 127007486173319) (lf 3326211) (lf 7674566190327676371080)) (node (lf 10671579275) (lf 132505178579089) (lf 3457393) (lf 10671579275)) (node (lf 12416589993) (lf 136903762026649) (lf 138552290541646) (lf 12416589993))) (node (node (lf 13355901063) (lf 136901614297257) (lf 1990771) (lf 13355901063)) (node (lf 86321931657363) (lf 15638012041) (lf 3227941) (lf 86321931657363)) (node (lf 1288047087694594062) (lf 16309215443) (lf 102264245534736) (lf 1288047087694594062)) (node (lf 12684992683) (lf 68725987057749) (lf 12684992683) (lf 12684992683))) (node (node (lf 13624270987) (lf 846779546229620890) (lf 136905641320629) (lf 13624270987)) (node (lf 87421443301511) (lf 13758980237) (lf 3350935) (lf 87421443301511)) (node (lf 53328528777233) (lf 1540279456911474710) (lf 1294366) (lf 53328528777233)) (node (lf 62125695688721) (lf 1892455) (lf 62125695688721) (lf 62125695688721))) (node (node (lf 43433863536647) (lf 696397) (lf 136904768684216) (lf 43433863536647)) (node (lf 7969822190145161576596) (lf 53331750412361) (lf 3539287) (lf 7969822190145161576596)) (node (lf 1368103) (lf 66526963769429) (lf 113262180548666) (lf 1368103)) (node (lf 133603213598867) (lf 128108608430249) (lf 133603213598867) (lf 133603213598867)))) (node (node (node (lf 1204363) (lf 12416639155) (lf 139104396091597) (lf 1204363)) (node (lf 1812111379) (lf 1035945575462789254) (lf 3514795) (lf 1812111379)) (node (lf 6862900449933387776138) (lf 132506252353681) (lf 3309941) (lf 6862900449933387776138)) (node (lf 15637749897) (lf 136903761928345) (lf 126458870415456) (lf 15637749897))) (node (node (lf 84122371432583) (lf 1116994424628740264) (lf 134706483716307) (lf 84122371432583)) (node (lf 954862087250813074) (lf 13893214411) (lf 3244331) (lf 954862087250813074)) (node (lf 10671579287) (lf 1089988771796639890) (lf 131951059927056) (lf 10671579287)) (node (lf 15906250925) (lf 1585320401323098144) (lf 15906250925) (lf 15906250925))) (node (node (lf 86321394720907) (lf 139100906021037) (lf 139104933028021) (lf 86321394720907)) (node (lf 118209782161559) (lf 1695823) (lf 3342667) (lf 118209782161559)) (node (lf 123705863954585) (lf 119311441649815) (lf 131951999451166) (lf 123705863954585)) (node (lf 132503030800529) (lf 1612345298024710182) (lf 132503030800529) (lf 132503030800529))) (node (node (lf 96216999387271) (lf 1745101) (lf 207816020082746) (lf 96216999387271)) (node (lf 1269787) (lf 62128917192721) (lf 3490145) (lf 1269787)) (node (lf 127005875314855) (lf 66526963769369) (lf 138550948364346) (lf 127005875314855)) (node (lf 7852171315) (lf 136904835670185) (lf 7852171315) (lf 7852171315)))) (node (node (node (lf 1543626759) (lf 31339772813337) (lf 1657386792527921232) (lf 1543626759)) (node (lf 14161191059) (lf 14027399367) (lf 3522841) (lf 14161191059)) (node (lf 6936696433977169445004) (lf 8855446076609772716176) (lf 3449251) (lf 6936696433977169445004)) (node (lf 102815948431499) (lf 9150562459341049888920) (lf 136354877866086) (lf 102815948431499))) (node (node (lf 110511187435657) (lf 12685107379) (lf 1099011914909499570) (lf 110511187435657)) (node (lf 30238650343447) (lf 13893197963) (lf 3277107) (lf 30238650343447)) (node (lf 18144022470681) (lf 6241820693) (lf 1245208) (lf 18144022470681)) (node (lf 1360113478899384334) (lf 123709555343520) (lf 1360113478899384334) (lf 1360113478899384334))) (node (node (lf 1171471) (lf 851282596235411612) (lf 2039929) (lf 1171471)) (node (lf 6715326495144419672198) (lf 1504245711217672206) (lf 3490127) (lf 6715326495144419672198)) (node (lf 123705863905425) (lf 118761685827734) (lf 102266795671606) (lf 123705863905425)) (node (lf 63225610018867) (lf 127008761233574) (lf 63225610018867) (lf 63225610018867))) (node (node (lf 113810124955787) (lf 118211393167559) (lf 139104597409980) (lf 113810124955787)) (node (lf 10404224881745549475850) (lf 123709085573321) (lf 3359079) (lf 10404224881745549475850)) (node (lf 819750800968704134) (lf 123709622509769) (lf 1884262) (lf 819750800968704134)) (node (lf 12148170901) (lf 15906660555) (lf 12148170901) (lf 12148170901)))) (node (node (node (lf 10134610055) (lf 66524279136281) (lf 132506990739664) (lf 10134610055)) (node (lf 12013756563) (lf 14564335817) (lf 3473695) (lf 12013756563)) (node (lf 1302559) (lf 14430150867) (lf 3219847) (lf 1302559)) (node (lf 837765199746654346) (lf 1720522) (lf 138555109113976) (lf 837765199746654346))) (node (node (lf 1812062219) (lf 103916399583387) (lf 66528306159701) (lf 1812062219)) (node (lf 30238650327047) (lf 7315497035) (lf 3473719) (lf 30238650327047)) (node (lf 53328528793625) (lf 16443449557) (lf 1277980) (lf 53328528793625)) (node (lf 1450033) (lf 1859683) (lf 1450033) (lf 1450033))) (node (node (lf 25840603750411) (lf 1499311) (lf 1693419987324829752) (lf 25840603750411)) (node (lf 84628054252200188107210760) (lf 113813011087502) (lf 3359063) (lf 84628054252200188107210760)) (node (lf 1417385) (lf 53332287348809) (lf 123157516910646) (lf 1417385)) (node (lf 133602945179827) (lf 132506789404873) (lf 133602945179827) (lf 133602945179827))) (node (node (lf 7600842271574514024582) (lf 118210990497927) (lf 3187075) (lf 7600842271574514024582)) (node (lf 102814874558603) (lf 123709085573265) (lf 3539303) (lf 102814874558603)) (node (lf 11879653543) (lf 119311441666201) (lf 2064508) (lf 11879653543)) (node (lf 16443187381) (lf 15839346858) (lf 16443187381) (lf 16443187381))))) (node (node (node (node (lf 141838208024582) (lf 1396146674501828630) (lf 16175177901) (lf 141838208024582)) (node (lf 7674638247921714299016) (lf 127008023044231) (lf 3350935) (lf 7674638247921714299016)) (node (lf 12550660251) (lf 132506252353737) (lf 3482023) (lf 12550660251)) (node (lf 15637815465) (lf 136904298930377) (lf 123159664394326) (lf 15637815465))) (node (node (lf 13356032135) (lf 136901614280857) (lf 7852679219) (lf 13356032135)) (node (lf 117108257235091) (lf 8560262142083443769480) (lf 3260709) (lf 117108257235091)) (node (lf 1288047087694561294) (lf 14430134419) (lf 1179664) (lf 1288047087694561294)) (node (lf 15906218155) (lf 68725987057741) (lf 15906218155) (lf 15906218155))) (node (node (lf 11476885643) (lf 103916399665309) (lf 139104664576213) (lf 11476885643)) (node (lf 118208171548823) (lf 15906513101) (lf 3547567) (lf 118208171548823)) (node (lf 53328528744465) (lf 1540279456911376406) (lf 113260301500446) (lf 53328528744465)) (node (lf 132503030849705) (lf 1612345848116297798) (lf 132503030849705) (lf 132503030849705))) (node (node (lf 43433863667727) (lf 178126521466952) (lf 1024115) (lf 43433863667727)) (node (lf 7969822186296669536392) (lf 62128917192783) (lf 3318163) (lf 7969822186296669536392)) (node (lf 30239724216359) (lf 53332287332377) (lf 126456320278586) (lf 30239724216359)) (node (lf 837769598330101906) (lf 136905372803273) (lf 837769598330101906) (lf 837769598330101906)))) (node (node (node (lf 9799024774) (lf 12416639143) (lf 139104396091565) (lf 9799024774)) (node (lf 5570224147) (lf 7047094345) (lf 3547567) (lf 5570224147)) (node (lf 86322065875085) (lf 8855446076609906966728) (lf 3252619) (lf 86322065875085)) (node (lf 8560118009301034123400) (lf 9150593986187843240136) (lf 131956428636256) (lf 8560118009301034123400))) (node (node (lf 110510650499207) (lf 1531963) (lf 134156727894226) (lf 110510650499207)) (node (lf 954862087519248530) (lf 13893214411) (lf 3457327) (lf 954862087519248530)) (node (lf 10671579279) (lf 1744981) (lf 138548129792016) (lf 10671579279)) (node (lf 8707709976289488486540) (lf 1585320401323032608) (lf 8707709976289488486540) (lf 8707709976289488486540))) (node (node (lf 95118293082253) (lf 139100906021021) (lf 1135043461982863540) (lf 95118293082253)) (node (lf 118208171532435) (lf 1504246261309063238) (lf 3359055) (lf 118208171532435)) (node (lf 88521223381137) (lf 118211661586583) (lf 133051511095326) (lf 88521223381137)) (node (lf 797232803100295312) (lf 127558852821190) (lf 797232803100295312) (lf 797232803100295312))) (node (node (lf 113809185431687) (lf 14228750536) (lf 2072701) (lf 113809185431687)) (node (lf 32437673631771) (lf 123709085573325) (lf 3514795) (lf 32437673631771)) (node (lf 127004935774343) (lf 123709622509781) (lf 1687630) (lf 127004935774343)) (node (lf 7852204085) (lf 1080992019110232232) (lf 7852204085) (lf 7852204085)))) (node (node (node (lf 2617368583) (lf 66524279136309) (lf 1657386792527724592) (lf 2617368583)) (node (lf 10403111059) (lf 14564270279) (lf 3244315) (lf 10403111059)) (node (lf 720662262378037388) (lf 1728595) (lf 3506553) (lf 720662262378037388)) (node (lf 12550774955) (lf 9150593986187843141784) (lf 138553901154406) (lf 12550774955))) (node (node (lf 110512261243017) (lf 12685107371) (lf 133605831098546) (lf 110512261243017)) (node (lf 47830836387863) (lf 13893197963) (lf 3309875) (lf 47830836387863)) (node (lf 18144022470673) (lf 14564368595) (lf 117657945423896) (lf 18144022470673)) (node (lf 1360112928808026126) (lf 15101264032) (lf 1360112928808026126) (lf 1360112928808026126))) (node (node (lf 25840603766799) (lf 1532087) (lf 1693419988130267224) (lf 25840603766799)) (node (lf 7896026205551422750854) (lf 114363102478534) (lf 3539279) (lf 7896026205551422750854)) (node (lf 1008894837821505688) (lf 118211594469526) (lf 1490998) (lf 1008894837821505688)) (node (lf 32439284424723) (lf 1908841) (lf 32439284424723) (lf 32439284424723))) (node (node (lf 96217938911367) (lf 127007486189767) (lf 16980541628) (lf 96217938911367)) (node (lf 10671595675) (lf 132505178595529) (lf 3424615) (lf 10671595675)) (node (lf 1035927981531660455) (lf 136904298930391) (lf 1966192) (lf 1035927981531660455)) (node (lf 16443154611) (lf 15906463915) (lf 16443154611) (lf 16443154611)))) (node (node (node (lf 11208351879) (lf 11511025036863824265240) (lf 132506990739632) (lf 11208351879)) (node (lf 14161240211) (lf 15638077641) (lf 3490079) (lf 14161240211)) (node (lf 18144022454295) (lf 133605092925651) (lf 3277179) (lf 18144022454295)) (node (lf 3288703019) (lf 1720474) (lf 3288703019) (lf 3288703019))) (node (node (lf 5033287691) (lf 12550824107) (lf 13724936101522781667380) (lf 5033287691)) (node (lf 47832447049751) (lf 6241787981) (lf 3506487) (lf 47832447049751)) (node (lf 53328528793617) (lf 1761367) (lf 136349911810076) (lf 53328528793617)) (node (lf 26941189365777) (lf 23757471843) (lf 26941189365777) (lf 26941189365777))) (node (node (lf 43433863536651) (lf 1499295) (lf 136905574121688) (lf 43433863536651)) (node (lf 119307817394327) (lf 1712209) (lf 3424599) (lf 119307817394327)) (node (lf 1482921) (lf 66526963769431) (lf 131953610063926) (lf 1482921)) (node (lf 102816485367955) (lf 132506789404841) (lf 102816485367955) (lf 102816485367955))) (node (node (lf 82209907429036952849072140) (lf 127007083520135) (lf 3227907) (lf 82209907429036952849072140)) (node (lf 10537361547) (lf 132505178595473) (lf 3285391) (lf 10537361547)) (node (lf 12416524455) (lf 136903762043033) (lf 123159127523406) (lf 12416524455)) (node (lf 12685058197) (lf 15168258218) (lf 12685058197) (lf 12685058197))))) (node (node (node (node (lf 1138823) (lf 1396146674501730326) (lf 16980484301) (lf 1138823)) (node (lf 7674638256168252850312) (lf 963883583378350214) (lf 3449251) (lf 7674638256168252850312)) (node (lf 12550627475) (lf 123709085524113) (lf 3506545) (lf 12550627475)) (node (lf 12416524425) (lf 123709622395033) (lf 126458199326806) (lf 12416524425))) (node (node (lf 7305658333200028598407) (lf 136901614182553) (lf 7718199347) (lf 7305658333200028598407)) (node (lf 99516339658901) (lf 1663051) (lf 3309861) (lf 99516339658901)) (node (lf 1288046537603203086) (lf 133605092909203) (lf 113259361976336) (lf 1288046537603203086)) (node (lf 12685025453) (lf 68725987057693) (lf 12685025453) (lf 12685025453))) (node (node (lf 13624369291) (lf 139100906021045) (lf 139104664576181) (lf 13624369291)) (node (lf 100615582834823) (lf 14027432077) (lf 3178821) (lf 100615582834823)) (node (lf 123705863954589) (lf 1540278906820018198) (lf 117658348077086) (lf 123705863954589)) (node (lf 132503030849681) (lf 1612345848116297766) (lf 132503030849681) (lf 132503030849681))) (node (node (lf 113809185431691) (lf 1679561) (lf 1024059) (lf 113809185431691)) (node (lf 7969822190145161576584) (lf 53331750412305) (lf 3375457) (lf 7969822190145161576584)) (node (lf 56628540203047) (lf 66526963769417) (lf 131953878499386) (lf 56628540203047)) (node (lf 1089971177462849682) (lf 136905372803241) (lf 1089971177462849682) (lf 1089971177462849682)))) (node (node (node (lf 1105927) (lf 828762948696850582) (lf 1135039063399170220) (lf 1105927)) (node (lf 3422773267) (lf 5436416009) (lf 3293449) (lf 3422773267)) (node (lf 103914386186389) (lf 8265082710607389065360) (lf 3375481) (lf 103914386186389)) (node (lf 1400875) (lf 8265118743802991411352) (lf 136354475212896) (lf 1400875))) (node (node (lf 110511187370119) (lf 3959840795) (lf 134156727894194) (lf 110511187370119)) (node (lf 1237015) (lf 1679563) (lf 3506479) (lf 1237015)) (node (lf 720663361889681550) (lf 6241820755) (lf 86871619387416) (lf 720663361889681550)) (node (lf 1433647) (lf 1585320401054597152) (lf 1433647) (lf 1433647))) (node (node (lf 112710479126669) (lf 139100905971869) (lf 1117027414004367540) (lf 112710479126669)) (node (lf 118208171532423) (lf 1504246261309063182) (lf 3440975) (lf 118208171532423)) (node (lf 123705863938201) (lf 118761685926086) (lf 138549069316126) (lf 123705863938201)) (node (lf 1080961229026328744) (lf 127558852821158) (lf 1080961229026328744) (lf 1080961229026328744))) (node (node (lf 113811198713999) (lf 1630279) (lf 139104664527037) (lf 113811198713999)) (node (lf 32437673615379) (lf 132505178595533) (lf 3539297) (lf 32437673615379)) (node (lf 127005338427527) (lf 136903762043093) (lf 1753174) (lf 127005338427527)) (node (lf 12416622771) (lf 1117020816129196200) (lf 12416622771) (lf 12416622771)))) (node (node (node (lf 9597689991) (lf 31339772715033) (lf 1657386792259289136) (lf 9597689991)) (node (lf 12013723795) (lf 15638012103) (lf 3359007) (lf 12013723795)) (node (lf 846764701413228692) (lf 47834460741651) (lf 3539321) (lf 846764701413228692)) (node (lf 11745452171) (lf 9150593986187708924056) (lf 138554572243056) (lf 11745452171))) (node (node (lf 900812294115631238) (lf 12685107355) (lf 2007157) (lf 900812294115631238)) (node (lf 47832447000599) (lf 1663115) (lf 3359031) (lf 47832447000599)) (node (lf 53328528793629) (lf 16443416787) (lf 123155503644696) (lf 53328528793629)) (node (lf 11879702699) (lf 15101198496) (lf 11879702699) (lf 11879702699))) (node (node (lf 43432789811215) (lf 1532079) (lf 1693419988130267192) (lf 43432789811215)) (node (lf 1253401) (lf 114363102478478) (lf 3162451) (lf 1253401)) (node (lf 1008894837821505680) (lf 1777753) (lf 113261912113206) (lf 1008894837821505680)) (node (lf 63225878470707) (lf 66528037642343) (lf 63225878470707) (lf 63225878470707))) (node (node (lf 113810124955783) (lf 113812943986823) (lf 16980476092) (lf 113810124955783)) (node (lf 102814874558611) (lf 114912858284177) (lf 3457383) (lf 102814874558611)) (node (lf 1035923583082487942) (lf 123709622509721) (lf 1982578) (lf 1035923583082487942)) (node (lf 12685090997) (lf 15839543498) (lf 12685090997) (lf 12685090997)))) (node (node (node (lf 13355835527) (lf 101717107974297) (lf 132506990543024) (lf 13355835527)) (node (lf 14161436819) (lf 14027399305) (lf 3522847) (lf 14161436819)) (node (lf 17044242358287) (lf 118211795902611) (lf 3383707) (lf 17044242358287)) (node (lf 3020251149) (lf 1654938) (lf 3020251149) (lf 3020251149))) (node (node (lf 10403045515) (lf 12550824091) (lf 139104933028083) (lf 10403045515)) (node (lf 100615582834835) (lf 14027432139) (lf 3522871) (lf 100615582834835)) (node (lf 18143888220177) (lf 47834326425623) (lf 100066161770526) (lf 18143888220177)) (node (lf 62125695688749) (lf 16309346531) (lf 62125695688749) (lf 62125695688749))) (node (node (lf 25840603750407) (lf 1433759) (lf 136905574121656) (lf 25840603750407)) (node (lf 6789122479188201341064) (lf 53331750412365) (lf 3473751) (lf 6789122479188201341064)) (node (lf 1482925) (lf 53332287348761) (lf 136351656640566) (lf 1482925)) (node (lf 133603213615283) (lf 136904835915977) (lf 133603213615283) (lf 133603213615283))) (node (node (lf 82209907429036952849072136) (lf 127008023109831) (lf 3285391) (lf 82209907429036952849072136)) (node (lf 12550643867) (lf 132506252353741) (lf 3375473) (lf 12550643867)) (node (lf 11342766217) (lf 136904298930389) (lf 131955220676686) (lf 11342766217)) (node (lf 16443220149) (lf 1941613) (lf 16443220149) (lf 16443220149))))) (node (node (node (node (lf 1204359) (lf 1396146124410372118) (lf 16980484269) (lf 1204359)) (node (lf 1204243) (lf 1035941177416278150) (lf 3482023) (lf 1204243)) (node (lf 12550627467) (lf 132505178546321) (lf 3539313) (lf 12550627467)) (node (lf 15637881001) (lf 136904298930329) (lf 136353804124246) (lf 15637881001))) (node (node (lf 9740205152083657170950) (lf 833265998702641304) (lf 63228563054643) (lf 9740205152083657170950)) (node (lf 117108525703317) (lf 181424519471114) (lf 3326245) (lf 117108525703317)) (node (lf 88521357615247) (lf 16309182611) (lf 123154966773776) (lf 88521357615247)) (node (lf 11879686285) (lf 1843297) (lf 11879686285) (lf 11879686285))) (node (node (lf 13624500363) (lf 103916399599773) (lf 139104933028053) (lf 13624500363)) (node (lf 118207768879239) (lf 15906480269) (lf 3342661) (lf 118207768879239)) (node (lf 88521357598865) (lf 119311441748167) (lf 123155906297886) (lf 88521357598865)) (node (lf 132503030833297) (lf 1612345848116068390) (lf 132503030833297) (lf 132503030833297))) (node (node (lf 87420906365063) (lf 1745097) (lf 942139) (lf 87420906365063)) (node (lf 7969822190145161560200) (lf 62127843434513) (lf 3440993) (lf 7969822190145161560200)) (node (lf 127005338443943) (lf 53332287234073) (lf 133053390143546) (lf 127005338443943)) (node (lf 3825639475) (lf 132506789159081) (lf 3825639475) (lf 3825639475)))) (node (node (node (lf 2617319431) (lf 1515577) (lf 62129454063665) (lf 2617319431)) (node (lf 5570453523) (lf 5973286921) (lf 3457297) (lf 5570453523)) (node (lf 103914386186381) (lf 8855378520966094717072) (lf 3424633) (lf 103914386186381)) (node (lf 1342104577746755594) (lf 9150593986187843240088) (lf 131956831289446) (lf 1342104577746755594))) (node (node (lf 92919001391241) (lf 3959775259) (lf 134156727763122) (lf 92919001391241)) (node (lf 17044108140563) (lf 1695947) (lf 3522863) (lf 17044108140563)) (node (lf 1318945) (lf 7852433491) (lf 100065759117336) (lf 1318945)) (node (lf 1360113478899417102) (lf 15101264080) (lf 1360113478899417102) (lf 1360113478899417102))) (node (node (lf 918828892453707914) (lf 139100905906333) (lf 1135043461982617780) (lf 918828892453707914)) (node (lf 118209782145159) (lf 1504246261309030414) (lf 3457359) (lf 118209782145159)) (node (lf 123705863938193) (lf 118761685926038) (lf 1425454) (lf 123705863938193)) (node (lf 1466419) (lf 127558852591782) (lf 1466419) (lf 1466419))) (node (node (lf 96217938911371) (lf 56630687948871) (lf 16980541676) (lf 96217938911371)) (node (lf 32437673615371) (lf 114912858316945) (lf 3342691) (lf 32437673615371)) (node (lf 127005875298439) (lf 119311441764505) (lf 1835104) (lf 127005875298439)) (node (lf 12685058227) (lf 1117024664621220008) (lf 12685058227) (lf 12685058227)))) (node (node (node (lf 13355786375) (lf 66524279136297) (lf 132507057856721) (lf 13355786375)) (node (lf 14161207443) (lf 13490512009) (lf 3440927) (lf 14161207443)) (node (lf 846764701413228684) (lf 1522279351851835410) (lf 3187075) (lf 846764701413228684)) (node (lf 12550758539) (lf 14161633435) (lf 138554706460786) (lf 12550758539))) (node (node (lf 900812294652502150) (lf 103916399648923) (lf 68727597867123) (lf 900812294652502150)) (node (lf 47832446984211) (lf 6241755211) (lf 3424567) (lf 47832446984211)) (node (lf 18144022437905) (lf 14295916693) (lf 136349643374616) (lf 18144022437905)) (node (lf 96218744414351) (lf 123709555343520) (lf 96218744414351) (lf 96218744414351))) (node (node (lf 43433863553039) (lf 1532063) (lf 1693419988130136120) (lf 43433863553039)) (node (lf 84628054252200188107210772) (lf 114363102445710) (lf 3342675) (lf 84628054252200188107210772)) (node (lf 160532187676712) (lf 53332287348821) (lf 117659958689846) (lf 160532187676712)) (node (lf 11289920815357093109778) (lf 136905372803303) (lf 11289920815357093109778) (lf 11289920815357093109778))) (node (node (lf 113811198697607) (lf 127008023060679) (lf 3162371) (lf 113811198697607)) (node (lf 10537361555) (lf 132506252353743) (lf 3506535) (lf 10537361555)) (node (lf 3825606697) (lf 136903762043081) (lf 2031736) (lf 3825606697)) (node (lf 12416622741) (lf 15839543466) (lf 12416622741) (lf 12416622741)))) (node (node (node (lf 11208417415) (lf 101717107875993) (lf 132506722107568) (lf 11208417415)) (node (lf 7748434236364146507923) (lf 15638143177) (lf 3195173) (lf 7748434236364146507923)) (node (lf 1288047087694594070) (lf 16309199059) (lf 86871082516496) (lf 1288047087694594070)) (node (lf 11879686315) (lf 14094516378) (lf 11879686315) (lf 11879686315))) (node (node (lf 11476787339) (lf 12550758555) (lf 136905641320661) (lf 11476787339)) (node (lf 118207768879251) (lf 15906480331) (lf 3211577) (lf 118207768879251)) (node (lf 53328528777241) (lf 1540279456911474758) (lf 102265185058846) (lf 53328528777241)) (node (lf 62125695688745) (lf 16242229475) (lf 62125695688745) (lf 62125695688745))) (node (node (lf 43432789794823) (lf 102266796621982) (lf 136905573990584) (lf 43432789794823)) (node (lf 7969714099905612644488) (lf 62127843434573) (lf 3490135) (lf 7969714099905612644488)) (node (lf 12081004712) (lf 66526426882073) (lf 1523770) (lf 12081004712)) (node (lf 133602945163411) (lf 136904835915945) (lf 133602945163411) (lf 133602945163411))) (node (node (lf 6493974569610265067656) (lf 118211393151111) (lf 3293443) (lf 6493974569610265067656)) (node (lf 10671579283) (lf 123709085556881) (lf 3441009) (lf 10671579283)) (node (lf 15637749927) (lf 123709622493337) (lf 136353267253326) (lf 15637749927)) (node (lf 1499191) (lf 16980517101) (lf 1499191) (lf 1499191))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x153a2cdc3210699 0xb2a2cec5230382 0xa64135459f85c6 0xb6414882d48b43) (w 0x13c628e84f08b47 0x143a24ac51d0929 0xa641ca45a58a22 0x16a61de83ca8b4f)) (q (w 0x139a1bcc37904d5 0xeb4287c50f0a22 0x114a2d6c4570b57 0x125427245af87aa) (w 0x14322d9c1230b63 0x16942d745b58a3a 0xf0c278850c8b6f 0x13d22dcc3d50b5e))) (q (q (w 0x16d425a45bb890e 0x16d61578398896b 0x16822dec3210731 0x16fe16b85a1857a) (w 0x9aa2e0c51d09f9 0x1272177c2ef05ea 0x10a41fa42f58916 0x12ac2818498893b)) (q (w 0xba40a183ac8b87 0x171e06383508b8b 0x2a2dfc5bf05b1 0x7e422745c983c2) (w 0xa4414c835083f3 0x17362e181208b97 0x173e09c80b10245 0x10622e8c1ed03c5)))) (q (q (q (w 0xccc2d045d387fe 0xe6c1d983b50bab 0xdec23045d7873a 0x176e1ff83f48bb3) (w 0x133a2eec4eb09d1 0x13ac26845df8a06 0x12da256c4ad09a3 0x3ec00544b7890a)) (q (w 0x9f416945e181ee 0x9ac17583b48bc7 0x17961d9838506fe 0x12aa1bcc36f06f1) (w 0xbac13544ab890e 0x12ea2f4c56b0bcf 0x126c10284bb8912 0x136e28884da8bd7))) (q (q (w 0x17be1a185ed892e 0x143426cc51d09b1 0x17ce25b84968be3 0x141e20a848b0a0d) (w 0x12ee24d84bb040d 0x1332245c48b095d 0xd6c2ae45f589b6 0x13922fbc5590aae)) (q (w 0x122424d45f989b2 0x75c23e84b08913 0x1314131447d8946 0x55c24184a68937) (w 0x129e158839c8907 0xd3a258c43d08bd 0x1c400545fb8646 0xef41fb40718ad6))))) (q (q (q (q (w 0x147628e84ca8bfb 0x180616785ff89ca 0x1262301c4f3078d 0x121430146058bbe) (w 0x180e2f78122890b 0xf1a303c5110999 0x170c091460987aa 0xc741a7460b8362)) (q (w 0x5fc20f460d86de 0xa6c1f6460f82f2 0x1402308c41d0836 0x5741144501890e) (w 0x6040e5461382b2 0x185613f82d88397 0xb5a151c1870545 0x145c23b461785b6))) (q (q (w 0x186e1e984548c33 0x115a21cc43908ad 0x3fc005461d86d2 0x11e423b80028c3f) (w 0x11e6148828888ef 0x1162310c02105ad 0xb5225ac205096a 0x9aa23cc2d908f2)) (q (w 0x86430e462385e6 0xf260b283c88c3b 0xfea243c4870971 0xb6225cc043008a) (w 0x1041fd4625855e 0xffc1fb4627807e 0x132e2e084ca8c53 0xffc23745c1882a)))) (q (q (q (w 0x414191839e8c57 0x18be082839a8c5b 0x18c623a81fd08dd 0x11ba243c48709e9) (w 0xc7c1cc44f587fa 0x131428b84d48c67 0x145e157839e89ab 0x15da31ac44708e5)) (q (w 0xdac13546378432 0x9c61a9834f04e2 0xd3c31cc293050d 0xc841cf463b86a6) (w 0x144628884f28c7b 0x17a231fc27d05b1 0x1c22f4c56b05e2 0xd42038c56b00ea))) (q (q (w 0x60c1f645d58baa 0x9aa1f6c419083a 0x942320c36b06e2 0x9fc1a94643834a) (w 0xe0e1c1826a8c8b 0xf1e1e384870409 0x116c22f818707d5 0xbc617885e6890f)) (q (w 0x1312257c507095d 0x131613180030c32 0xeca181c30304d5 0x141e13282690722) (w 0x179e1da82990765 0xeb230cc33908dd 0x13ac282464785d2 0x1926190834e8a0b)))))) (q (q (q (q (q (w 0x171a325c2ad0739 0xc7c1cd45c786f2 0x193e15782d28c9b 0x194622d818708bd) (w 0x194e1a98293069d 0x108c23ec47d02ad 0x17b41a0465583d2 0xa441e74657823e)) (q (w 0x17cc09146598536 0x53c187465b8406 0x9a413383af0766 0x5c14b80368cbb) (w 0xd0c2fc83ac806f 0xe141bf826a8bf3 0xdf61be8382870b 0xeb2181c2fd0605))) (q (q (w 0x197e09083838b62 0xf541b485ab08b1 0x198613e83528b57 0x198e022803d05a9) (w 0x13a2332c40507e9 0xe0c08f44e98a0a 0x17be2f7811e8a0b 0x5d2333c2e10759)) (q (w 0x131c131417982f2 0x105e20b845a898f 0x12f226fc4eb09bd 0x841a744bd8986) (w 0x7416944eb869a 0x6416c466985aa 0x1042335c64504fe 0x132e171859f0996)))) (q (q (q (w 0xa1e27582870699 0xa2616986690511 0x47a336c2bf0731 0xc7c135466f8176) (w 0xf0e1ea83c28ce3 0xf7c1e6817b08c1 0x11040ec842c8ce7 0xf3401182848ceb)) (q (w 0x11ba33cc3cb0cef 0xab41cc467b887a 0xa2615582888cfb 0x10aa33fc26b05e2) (w 0x113a340c4350772 0x1a0e215843303e6 0x482287c50f08a5 0x133e26785030932))) (q (q (w 0x98a342c055059e 0x18041d6426389aa 0x13ce30384f289ab 0x167a300c44308dd) (w 0xab4135459f84de 0x1a1e13e834c8c0f 0xcfa344c3d70831 0x2fc306468b8be2)) (q (w 0x11fe23f80028c1b 0xa240c4810005 0x127c0ab400388f6 0x127e250815688f7) (w 0x55a250c4a302ad 0x146c2344157894a 0x123e281848e88d3 0x11ea248c4c30921))))) (q (q (q (q (w 0x142c001447b8a32 0x127e285849e8007 0x1232250c4fb0941 0x138c23f448d89c6) (w 0x1206260848088ff 0xfd2251c68b0b5d 0x11fc25944a5855a 0x115c2f883408983)) (q (w 0x138e2fa82d08987 0x10ca27dc40907d9 0xb42281c42d066a 0x1404209450b899e) (w 0xbfc0a783b48a33 0x133e26782cc8a37 0x195a2f8c3130735 0x2d426146578166))) (q (q (w 0x1a2e19a84728987 0xfd41fd81a30819 0x130e10c84c28d1b 0x1152347c2af0739) (w 0x12dc2d282030846 0x13ac049800a88ab 0xe6c0228691869e 0x3a434746938732)) (q (w 0x1a5e13686248d2b 0xe5c33186690015 0x1a660fa815e8cc7 0xe7234dc473080e) (w 0x1a7e152869d81d2 0x1a32350c44708dd 0x7f423a468d855e 0x1a960fe844c8d47)))) (q (q (q (w 0x11d2353c01d06a5 0xd3a352c46f0d4a 0x186435240c38186 0x1aae1ec83ca8d53) (w 0x1ab614a82910831 0x1abe20e829b0835 0x10b2341c3bd0d05 0x4424046b1888a)) (q (w 0x4616782cb0076 0xd0c045831709ae 0xde4348408b867e 0xe641cd82b5055a) (w 0x1a4620084a489af 0xa9a359c0c706a5 0x1ad616782cb0076 0x1a4a160c2c10101))) (q (q (w 0x3ec31e46938642 0x192606486488d6f 0x41c35cc2b50739 0x1ad400884c88d77) (w 0xe7402183fa8023 0xe7235fc2b50d7b 0xf32360c2b50202 0x11d2361c3d1052a)) (q (w 0x127431546c5846a 0xa0c1a8449d87fe 0x1b26356834c8d8f 0x1b2e14c829f0ba5) (w 0x10b2364c3ff0d92 0xca2366c44503ba 0xab433e839d0136 0xc0c1da46cf84d2))))))) (q (q (q (q (q (q (w 0x1b4e137833e8da3 0x1b56368836b0765 0x1a9236bc2a50739 0x8c0b846d9880a) (w 0x82c36dc3cd0796 0x82e1e6867308c2 0x9aa36ec40107e9 0x19e21b6c37706da)) (q (w 0x9aa1bbc3cb0526 0x10621c0c3890702 0x101413543898802 0x1b8607b839a8dbf) (w 0x11d2332c2ad0cc9 0x11ca371c4070492 0x1b12372c449048a 0x1322373c64b080a))) (q (q (w 0x93c23a46e98902 0x1bb611084608dd7 0x174a377c02f01c9 0xc0c1c446f18606) (w 0x1bce19384328713 0x19ec190866d06d9 0x1bd6111815e8cdb 0x19ea37bc40b08e1)) (q (w 0x10f4328845f0d36 0x82e1de820a8d37 0x9aa37cc3330b69 0x68c0cc46fb8556) (w 0x99c22384868dfb 0x1ac032800a8dff 0xcd619a85b48e03 0x9aa350c6a104d5)))) (q (q (q (w 0xfc16a46d98db2 0xe2a01fc2b307f6 0x1c0e1ff86cb0c32 0x198a36ec2ab0db9) (w 0xabc2da839d0136 0x27e051809e8cc7 0xb52051c0bb0245 0xacc16a4705855e)) (q (w 0x1c2621f842a8e0f 0x1c2e1938105073d 0x188a155c2ab05a5 0xf5c105462385da) (w 0xa2613282888417 0xffc365861904d5 0x994134838a8e1b 0x10c411b839a8e1f))) (q (q (w 0x8de221831f08e6 0xeb2218c4e90759 0x9b430b471186b6 0x1c4e14082d88c2f) (w 0x198238ac3270dc1 0xeb238bc09b0126 0x1024352450f8a1e 0x894230440984d2)) (q (w 0xb0c135471987be 0x191c27484148e37 0x9d416b44e985d2 0x191e1ea841484eb) (w 0x2a38ec0b10cb5 0x1c8600f871f812e 0xe7a391c27f06a1 0xfea392c2af064e))))) (q (q (q (q (w 0xccc2df4727877a 0x9fe322827f06a2 0x3b607680ef0901 0xce619c83330855) (w 0xce208ec11d0bf1 0x7bc2394481877a 0xe7404d839883df 0x180e05986028e53)) (q (w 0xe4a395c5ff0599 0xed21c7c38f04ce 0x6a423a439385f2 0xa7c13541a9834a) (w 0xef424083770e5b 0x774220842c8e5f 0x75c232843a83bb 0x7a60f484b30a12))) (q (q (w 0xb7c16582b90821 0x13c427e84f709a2 0xd3439083508573 0x10ee25781b085bf) (w 0x2a186c2bd0619 0x7cc0f14095812a 0xb5a257c4330856 0xc8421942d78baa)) (q (w 0x10ac0f984328967 0x78c21945098642 0x5c2284c3210a12 0x5c61e583d102fe) (w 0xfd22eac1010c3d 0xfea30fc3fb0dfa 0xb5c33046fd855e 0x18e216bc27d0c7e)))) (q (q (q (w 0x18e61a9834f003a 0x1cc600d801d07a1 0xe72399c27706a1 0x1934135473581e6) (w 0x1a2e345839a8e6f 0x57a1f1c3e30831 0x7b411d83f7080e 0x1ce622f86510ba2)) (q (w 0x10f4216823108e5 0x1744396845c8463 0x27439c82310e5b 0x8c621e842d0856) (w 0x11c239cc40508dd 0x7b40af84070492 0x1cee22f86510ba2 0x1ce439d83390461))) (q (q (w 0x10f4216842b013a 0x60420f840c8463 0xa7c22e822702b2 0xfec1c0826b0b42) (w 0x1cb411d81dd07ee 0x10b4215809d0462 0xafc1fd41dd8672 0x11942ca422787ee)) (q (w 0x11942c045658aca 0x1a1617386848b2b 0x14862b085210a7e 0x1484396c4650af1) (w 0x3a4290c12f0aca 0xe341ce8083076a 0xf441368283006e 0x19a4398816d04ba)))))) (q (q (q (q (q (w 0x5740ad800b0332 0xde04e823b03c6 0xfc0b883470509 0x37201fc005032a) (w 0x7c42e880370a42 0x20c334802104da 0x3a439881b5002e 0x2c0b683d1073a)) (q (w 0x78c0ae819904ba 0xfac01f809d0476 0xb0c15f82c70802 0x8ec0f1815b04ca) (w 0x1174252809d044e 0x774113823b0ba2 0x10b4215809d0462 0x18c28f40178672))) (q (q (w 0x14c292403780ae 0xb3a01fc0370a86 0xb9c20a408384de 0xb8c39583ac82db) (w 0x150409d8522832b 0xe941d4413b8ade 0x77620183f6836b 0x17440c982270ce1)) (q (w 0x194422f81ed02be 0x10b4215809d002e 0x8ee13784ca83e3 0x15ba15fc0bb0cb5) (w 0x15c42b5856d0476 0xa9434683af0ae6 0xf7414d832107fa 0x89c1fd83f703e2)))) (q (q (q (w 0x64c0ee83d30462 0x117c0f6815f0ba2 0x27400b845b0ca2 0xb3200bc42d0856) (w 0x10c1ce41ed85c6 0x121426641f1808e 0xb1e137859f0477 0x12162b580630a81)) (q (w 0x1be03780730015 0xf42142c6c30509 0x9bc2b644a5877a 0xef41e644cb8ae2) (w 0xf1627883c48a3f 0x112a290c40707ed 0xba42be444b88ea 0xffc20d42e985ca))) (q (q (w 0xc96192863a8a87 0x9aa2b2c43d08e1 0x57a182c2ff060a 0x3ec1ce41a38346) (w 0x3c013457d856a 0x12340ab400f851e 0x1ec03e819d001e 0x9e17183aa801f)) (q (w 0xf341e582910c1d 0xc406f407b87ce 0xcfc2fa82ca8063 0xffc351862a80fb) (w 0xa3e1eb841a833b 0x152a165c40b08e9 0xc0c1d7441b88ce 0x11240fa8472891b))))) (q (q (q (q (w 0x167e1ff84708a97 0x1126224854b08bd 0xe6a2a5c30704d5 0x93423945f581fa) (w 0xa7c14985a88c1f 0x1a8e18f85b48ce3 0x6c2395c2b50015 0x11942a6473b895a)) (q (w 0x130e1af84c28e7b 0xfba39ec73d0a7d 0xd7c29a473f8536 0xd742c6453586b6) (w 0x14ca29ac5350a6e 0xc3a29bc58306d2 0x161a2c1c26704d2 0xa1a29ac5350a6e))) (q (q (w 0x15da143c34d052a 0xa7401a453786b6 0x156c1718554806b 0x161e32083b6853b) (w 0x15522c6c0a501cd 0xb8c1d6474180c6 0x994134838c8e87 0x7a621181e88e8b)) (q (w 0xb3a179c2f307c5 0xf8e13782e500ae 0x422353c0190d4d 0x19da084c005000e) (w 0x164a33bc5a9077a 0x14e22c9c58104de 0x1b0c1f7413f827e 0x11c0cc4747879a)))) (q (q (q (w 0x11720ccc3f707ea 0xb9c2bd41fd83fa 0xa141e843f78a4e 0x141598478850b) (w 0x15ee04980d08a4f 0x1bde205844b0ded 0x13aa03bc0770e25 0x3f41ce44eb8642)) (q (w 0x112e22584708e27 0x11c614d829908c1 0x22a0b4c1690509 0x2d425a408b84de) (w 0x80a25ac21906be 0x11c31e41d583aa 0x10f422e40478086 0x2ec058853288bb))) (q (q (w 0xf1e0b283c68a67 0x14cc29780b30aad 0x14ce0b2860a8a5f 0x12b60d784ad0599) (w 0x166a2abc3210735 0x16ca31ec2910532 0xb42013c02700c6 0x1d2613785b380c6)) (q (w 0x14823a5c0bb0409 0x74c10345218326 0x1d362ce857283a7 0x131a0e6c1810399) (w 0x199a1d0c3a30742 0x84c241436586ca 0x3f43474217842e 0x1d3e157861e8ccf)))))))) (q (q (q (q (q (q (q (w 0x1ca2317c3270c5d 0x1cc41424751855e 0x1d4e15786688e63 0xfe2032c0650e0d) (w 0x1d562008707855a 0x81a3abc3850765 0xf6c2a1475982c2 0x1d7621e84728eb7)) (q (w 0x11d230dc4350c35 0x284069475f87fe 0x1d8e16183848ec3 0xc12100c1610401) (w 0x1d961d983b506fe 0x188a2d5c2e30b55 0xef41184767888e 0x17402c847e8ed3))) (q (q (w 0x1dae221847288ff 0xed23b6c3ff0839 0x14bc2a2476f8612 0xecc3b186a88a8b) (w 0x170c0d746a9876a 0x1dc61de82848ec7 0x1ac22a5c3010a95 0x11d20ecc3bd03b2)) (q (w 0xc0435047738342 0x1dd6203867a8603 0x1bca1f3c3e704d5 0xdf41d941df83be) (w 0x5460a887648de7 0x1d2a0ebc4c103ad 0x124c07844c18be6 0x170c0d940038006)))) (q (q (q (w 0x14c30540f18246 0x23604681d68927 0x11820ebc26f0791 0xea22e1c26b07d2) (w 0xb8c29445f386b6 0x107a174c2e90a4a 0xbee17d83e50392 0x14c220fc7410a79)) (q (w 0x2d429645258c6e 0x772296c33b0a5e 0x18c09141dd8326 0x156a3a0c0b30c6f) (w 0x1bec1fa47658176 0xf1427246df8dbe 0x146628c8498878b 0x1dde2b580570a45))) (q (q (w 0x14623bcc1c90eb5 0x1cec041451987fa 0x23c32a473b82ca 0x165603185948cab) (w 0x1dee127804b022d 0x1bba2b3c4630acd 0x93c2b246ef843e 0x100c0d54565880e)) (q (w 0x117a0d5c04b0326 0x22a111c2230882 0x57a045c51d09b2 0x8a40724403849a) (w 0x170e37f85c28453 0x157a37fc1350a71 0x119c2af477d88ca 0x67e0cf815e8eff))))) (q (q (q (q (w 0x1e062b080630a7d 0x165e23384650b2d 0x159e2cb85670ad1 0xe0a2b4c1390a61) (w 0x9b41e7459785c6 0x1e161ea85708f07 0xe962cc83a50a75 0xe3229dc77d0af1)) (q (w 0x1174258833907d2 0xe361ff81988673 0x113a0fcc33503f1 0x9f41a8444f866a) (w 0x13a60e084e88b33 0x1d322e6c5cd035d 0x7fc296474d835a 0x6ae0e381aa8a5b))) (q (q (w 0x10aa0e3c15d0ded 0x91c0d5442b877a 0x1bde17282cc8357 0x15862b1826f0ac1) (w 0x141e283830f0769 0x158e1d9837f0da1 0x180a3c3c7290015 0xd6c2db478980aa)) (q (w 0xbfc32083b28b6f 0x106e20d853e85ff 0x20a29fc2b50731 0x15a42a0478b85c6) (w 0x50e0a185228f1b 0x11623c7c4850365 0xeb427385a50f0a 0x159e12985668f0b)))) (q (q (q (w 0x5d23c8c3270735 0x7e4227820d02b6 0x7e6129853a82eb 0x15d220ac4310829) (w 0x50c298443188ce 0x14c406485fa8287 0xd541ad83690ada 0x119c39285748193)) (q (w 0x1c961938574889f 0x6541528467073e 0x32422784850ad6 0x2c2af854f04b6) (w 0x1dec20181148193 0x93c0884195805e 0x87410f815f0096 0x14e4050819501ba))) (q (q (w 0x4ec2a080bd026a 0x324097825b0f1a 0x94c0fc83a70016 0x1942b540bd8d72) (w 0x86a032c2db05c6 0x48423f84bf015e 0x6f417a815708f6 0x141427681eb037e)) (q (w 0xeb42878785082a 0xf54274852300ca 0x192429840658ae2 0xd541ad83690ada) (w 0x15d4080854100ca 0x3a42a781ff08ce 0xd3c2b640658abe 0x15aa064c35506b6)))))) (q (q (q (q (q (w 0xb6c171826d0c9e 0xee421a850f0b72 0x119c2ba8433085e 0x264049809b0192) (w 0xf542af80650016 0x3ec29c40658ae2 0x19412d8541026a 0x4d637f854081bb)) (q (w 0x37400580ff01ee 0xc4c1cc406580ca 0x55e18985b481bb 0x15cc12980650179) (w 0x2f607b800a80cb 0x1962bb825900c9 0x71a07bc4fb04d5 0x6561c686290342))) (q (q (w 0x18440bf81870419 0x5e40dfc3ff0a86 0x6841c64179841a 0x7cc0f741eb8c52) (w 0x7e6265856a83df 0xefc03282530329 0x15820cac2590ace 0x2a106c59308ca)) (q (w 0x6541cd83270d72 0x26404d84328437 0x136c06e833e843b 0x1e0210fc121092e) (w 0x87c127c73d0b2a 0x149c1ad820d0e7a 0xfe41ff85bd0ada 0x11401e80430202)))) (q (q (q (w 0x3a4129854f0016 0x1160ca80650436 0xcb418b82bb04c5 0xcfc1d483ad0516) (w 0x169426d84e508a6 0x93c0908497092a 0x153c0ba820d0e7a 0x6a40af420d886a)) (q (w 0x11140bc81bf0302 0x18ec106856c82f3 0x10bc064817902ea 0x24c04d810501fe) (w 0x19402280870132 0x654210821b01d2 0x10c42af404584b2 0x86a043c25300cb))) (q (q (w 0x11412d81350bc2 0x14e40a08522808b 0xbc418d82708137 0xcdc06f40c985d6) (w 0x5d615486408283 0x19f20bcc52d0a89 0xdac36c86410642 0x2140d3804e832b)) (q (w 0xf5c1bb404f8102 0x6fe0a483b2834f 0x2aa106c2810c49 0x2ae06f80e503ee) (w 0x154a10dc2c307e9 0x14cc2a9421f8a4a 0x93e2a084850ae2 0x98e00e801906a1))))) (q (q (q (q (w 0x14e429881310a81 0x9c61f286ec8263 0x15ba145c2790b8d 0x17ac08f4135826a) (w 0x28405f80de8553 0xe7e1ff86ae862f 0x16320a1c1430add 0x17320f1c1e30ba2)) (q (w 0x2c431b4403831a 0x10c61dc861e882b 0x113e2c781650ab5 0x10ea229c5eb0c6d) (w 0x148c3a682e700ae 0x2c4229447b8ae6 0xf161dc83c4897f 0x106227dc165097d))) (q (q (w 0x5e429e441987ca 0x8242e841798a5e 0x143e03186028413 0x82604c823d0411) (w 0x48a296c5ed0689 0x9742a7405580aa 0xd8c1b384c68a5f 0xd9e12c854e86c7)) (q (w 0xb3a299c0cf0e45 0xaf4185453d80c6 0x7b630281ec8a87 0x18da2a2c7630245) (w 0x22426245618b2e 0x22408f43318662 0xfe2044c0af01ae 0xb8c26a40af8586)))) (q (q (q (w 0xa64149864e898b 0x135609b85308527 0xc022b3c52d0249 0xf6c07b4301860e) (w 0x99413482fd0712 0xbf61f386f081ef 0x153a183c26d0a79 0x89437a43898362)) (q (w 0x9ac344828887b7 0x154a144c2f30c46 0xed21f3c531016a 0x53c1d9453d860a) (w 0x163e0a283b28b1b 0x133a143c28708b5 0xe641cd82a501d2 0xa94074850a88b7))) (q (q (w 0x1baa267c3990736 0x7c3b045938816 0x17640c580e701ca 0x9c40e48225005e) (w 0xf940af418b87ca 0x6a420e42718ba6 0x6a622483ff04e2 0xbb420b82f30d41)) (q (w 0x18a20d4c1a90ece 0x15aa138c40b0ee6 0xa441e541a98352 0xcf416842ed8cf2) (w 0x153a179c4d1024a 0x284089433d84aa 0xf9631b833c8797 0x17920fec1f503f9))))))) (q (q (q (q (q (q (w 0x2740f241498292 0x105e07e85d6813b 0xebc239844705e1 0x158e0a685628b2b) (w 0x165e31183350c55 0x1c4a165c2490595 0xf0c2b845b9855a 0xd5c1ac84c68ba3)) (q (w 0xd66233855086af 0xcfc13083150021 0x139428e84d90116 0x652008c26f075a) (w 0x15a42b7419586e2 0x564205861084c3 0x6a638681a8862b 0xe32144c4010511))) (q (q (w 0xd1c1cc427184e2 0xdc605d8344868f 0xe3615786bd0e9d 0xb02200c2af0d79) (w 0x17fc1d642c1857a 0xc60a5803088cf 0x174a28ec65d0615 0x38a2a8c76d0306)) (q (w 0x176419480970122 0x9940198381044a 0xa2a019c3e904ce 0x3d4088409184ca) (w 0x108c21284c281c7 0x2ec29680a2844b 0x9bc09c850e8517 0x1e34130854687d3)))) (q (q (q (w 0x146c0a786f28987 0x2be15e80ae8a1f 0xba617483f70b15 0x4ea1fbc29b0a85) (w 0x15e22a1c12f00fe 0x2d41a1454788c6 0xbc413a867e8ad3 0x26604c800a8b17)) (q (w 0x150429886570ad9 0x1786320848c8bb3 0xe6a2d7c35b0b5d 0xc7c21745eb8632) (w 0x1a7c16844438886 0xbd42ef81210bff 0xcfe19f84e109ba 0x36e1d780db0769))) (q (q (w 0x14e42a081330a45 0x180e06a82608267 0x14720c5c14b0315 0x1144022451d84ce) (w 0x6561b98194808b 0x115a1b9c2690a39 0x12d21a0c3410caa 0xe6a228c16507aa)) (q (w 0x48a236c46d0d8a 0xf841e741ed83da 0x168c38d82d487c3 0x168e18c85e08a3b) (w 0x8ee137823b0105 0xf4020c0410739 0x2360f3808c8bc3 0x15dc29885ab0ae5))))) (q (q (q (q (w 0x79e2b7856b0ae2 0xfe22d5c379062d 0x111430744038806 0xabc31982f08c0b) (w 0x14641fc460f8c9e 0xfd40d183fa8a33 0xb3c27986088347 0x13ce12d813a87eb)) (q (w 0x7f41f581d90ed1 0x26c2b741d982b6 0xfae14f84b08137 0x18462b982e30ad5) (w 0x1182319c2b50d6d 0x166c2b6446186fa 0x1956014809a8c93 0x5e2208675002d))) (q (q (w 0x1106014814701bd 0x176200bc0170345 0xe6426180e90626 0x8c41f88735073a) (w 0x1d743ba822104a2 0xdf41c0835502b6 0x19ec202865106da 0x56e29d8065087a)) (q (w 0xfc413583330731 0x56c22e8339053e 0x19441c0836d06fa 0x14ec33d8405087a) (w 0xfac0ec415b80ca 0x56c0af81f503fa 0x1dd433d875d07fe 0x10ba0adc0650a76)))) (q (q (q (w 0x101c0af844503de 0xeb417083a08347 0x13ac2b641d98752 0x4c20fac35506b6) (w 0x28407141fd8496 0xc14184837281c7 0x146c2c3864105f2 0xf542e080828443)) (q (w 0x9bc05d83c68463 0x15c0e0873a853f 0x15c4323857680af 0x7dc06f41c18ae6) (w 0x10f432841f781ca 0xbce24482f28613 0xbf2183c307079d 0xf0a17ec3ff0c02))) (q (q (w 0xc240af43398a22 0xc96003832486e7 0x6fa05bc0b703a5 0x9a414441d3870a) (w 0x10bc104845e8513 0xe7421f831f0df2 0x1a62104c2af0c46 0xc263ae84b10612)) (q (w 0x1c321d0c3bd0439 0xa4c13543c78812 0x9542af42938df2 0x4c01c800287d7) (w 0x47c044820503aa 0xbd424884bd0b9e 0x10dc0da84570a2a 0xeb416d85d30af2)))))) (q (q (q (q (q (w 0x2c41d3860306d2 0x12f40ea83ea8007 0x1ca438041b58162 0x171415787050a46) (w 0xf4c00185730c22 0x14541d6845905b6 0x15dc1b481b509da 0xe9c301821f0aa6)) (q (w 0x14438e40038a62 0x174c30884230e0a 0x116421b83d30af2 0x180c1b485150c3a) (w 0xcc20dac2db074e 0x8140098059051a 0x173c08f80d901ae 0x6d417a8491097a))) (q (q (w 0xda41d683a90576 0x4e05883a70c06 0x187421c847f03d1 0x16942e780890406) (w 0x139c17a8491097a 0xc2a7801309da 0xda41d386030162 0x87c2a985770a62)) (q (w 0x2fc063800a8007 0xc9c07f85168027 0x56a02cc56b00e2 0x154c2bb808984a6) (w 0xb9c02b823101af 0x15e29185730e9a 0xd6c2bb825702b5 0x1b4c1aa848d0ade)))) (q (q (q (w 0x15c16884cd09b6 0x19c1e885710996 0x2c2a7801b003a 0xc4c193831f00de) (w 0x1441ce839b054a 0x18aa037c0590ada 0x11942bc839b0852 0x15c402b82570abe)) (q (w 0x14028806f077a 0x1cc2a7800700e2 0x15c202bc56d00ce 0x17542ab406f894a) (w 0x2a038c3210d4e 0x15c020c0410f22 0x1c34283405780e2 0x3660e985e70766))) (q (q (w 0xb9437b835b08cd 0xab406c856f0136 0x148c2b682c9054a 0x8c403740d98aee) (w 0x12742b9874d05ce 0x15dc2bc80d90732 0x56c2a7852308ca 0x7403980670abe)) (q (w 0x40c09380f30036 0x1c42b680570baa 0x197a02bc05100b2 0x193c16d83550d2a) (w 0x55418f80aa80b3 0x14c40ad87130b6a 0x197c1ad835d0aee 0x166c2b6868f01d2))))) (q (q (q (q (w 0x193c2b782db00b2 0x144157860f00d6 0x150400a8019000e 0x192202cc01d00ae) (w 0x177c32f808306aa 0x1a9a037c1210932 0xd6c06b40718642 0xe6418986d30516)) (q (w 0x1a42a78749054a 0x177c03782e50a46 0x48424b849909b6 0x15b402b854100a2) (w 0x1c40fc856b0ae2 0x16400d801d094a 0xa9c27186d280d3 0x14da037c4c906ae))) (q (q (w 0x133426d86d302b6 0x3bc03782dd0106 0x154c129855f01da 0x1a407485f10516) (w 0x15c2a0800d00a2 0x7e42b585710ada 0x6c00e84a500e2 0xc4c267406980b2)) (q (w 0x1504028833f00df 0x1ba039c0710ada 0x1c40fc854100a2 0x129402b80590ad6) (w 0x133a037c01b003a 0xed206bc54100a2 0x20c084814d05b6 0x2cc2ef839d0a62)))) (q (q (q (w 0x142c2b38499054a 0x15da06cc5410242 0xb440ad84cd0672 0xe7427782a50776) (w 0x15cc06c80e901da 0x15042b8800d091a 0x35c18f855f0ada 0x1bc145855304a6)) (q (w 0x1a42b7807306aa 0x14402c856b03f2 0x15b402b85410842 0x6c00e84a500e2) (w 0x177c2ff8124801b 0xd0c27084dd05ea 0x10d439c872c80b3 0x157c2b983130946))) (q (q (w 0x94c368867d0aee 0x154c1bf8385070e 0x16405980bb0a62 0x15ac0fc83b306aa) (w 0x15c42b685410c1e 0x15e2034c12f094a 0x11940ad86110e06 0x15b426e85df0106)) (q (w 0x1be2af856b0ade 0x15cc2d786810785 0x13dc2bb85790e1a 0xbcc1c084650a26) (w 0xc4c1cc82a5055a 0x94c2af806f0da6 0x16405d811b0aa6 0x15bc2b8856d06aa))))))))) (q (q (q (q (q (q (q (q (w 0x11d2037c1f90ad6 0xe6c377810d0346 0x1b4c05d83130aa6 0x166097835b00b2) (w 0x1642bb85650611 0x154c189837080b3 0x1c42b682530bea 0x15b402c85790efa)) (q (w 0x15ac09a856f0ae2 0x1ac03780df03f2 0x130c09785410276 0x74252807100d2) (w 0x14400c801b002a 0x14ea00ac00d00ae 0xa941cc849d0e26 0x177c04182d10c22))) (q (q (w 0x15c42b6801509ba 0x7e42b581350ade 0x34034813b00d6 0x7402b84a500e2) (w 0x2f2006c0510036 0x56006839b007a 0x54193857d0015 0x340204015801a)) (q (w 0x142c1528728803b 0x4c433e87568083 0x7e4020812f026a 0xcec2a080510ad6) (w 0xc9c2da800b0782 0x74074803d0016 0x5602b800d002a 0x17f40af84070e59)))) (q (q (q (w 0x7840db81670abe 0x10cc142807903e6 0xc9c1d085170856 0x15c41de86270016) (w 0x15c006833b002a 0x2c1d08556802b 0x15b400683bd0c4e 0x16d431c401d802a)) (q (w 0x3401e800b0126 0x7400a856d0642 0x5600a856d0aae 0x7617c82f70e99) (w 0x106291856309a9 0x15e240867104d5 0x18f4190830d0731 0x2a40fd811680b3))) (q (q (w 0x19a2034c0090092 0x1ac17782750df6 0x2c12980650d46 0xf04351858a80df) (w 0x1d342014073801a 0xe74311851d01d2 0x19a403984f30d46 0x14c043800d055e)) (q (w 0x150429182590a9e 0xef4032400d84b6 0xa040b783d104a6 0x2c037800d0ae2) (w 0x1be19980de801b 0x16142c887110b11 0x1e600c862080e7 0x9fa037c33700dd))))) (q (q (q (q (w 0x20e37c838b00e2 0xe3c19980cf0c89 0xbc2054c0890b4e 0x31404140bd8df2) (w 0x22414c80bd0152 0x20c299800c8107 0x1d4c0328005000e 0xabc3c3400584a6)) (q (w 0x149a002c00500cb 0xe74021803d0e4e 0x21c00282b10b7a 0x20e09783b2800b) (w 0x6241f7408786ea 0xd2c25740898542 0x53c11040a982e2 0x31616d8752817b))) (q (q (w 0x33e1c283750d9d 0xd0a06bc0210c49 0x81206cc26f06b6 0xd7c2b440ed8432) (w 0xd0c30b83ac81df 0x125c24a84db09ca 0x40e17582aa81ff 0xe42086c6930ae9)) (q (w 0x45e1ff86cb0c32 0x46e1de86910e5d 0x15d2093c4a50ae9 0x5dc0d841558966) (w 0x125c25b81630e96 0x14c20b1c4990956 0x10cc2ba41678162 0x62618983b9084e)))) (q (q (q (w 0x1520d1c36d0b85 0xc942ba40558976 0x4c40a88132836b 0x61c07341b7826a) (w 0x15ca073c08907de 0x17f42ba41878ba2 0x756190857483a7 0x15d20f0c4450ae9)) (q (w 0xef42ba41e9885a 0x7ee210844c83e7 0x15d210cc5c90ae9 0x10840f242218852) (w 0x8c621e857483cb 0x15d213ac31b0ae9 0x1084194427f863e 0xa6621f8574851b))) (q (q (w 0x15d2153c421077d 0x19ec2ba42ab8c9a 0xb9630085748577 0x1a92175c6830ae9) (w 0x16a42ba42f38842 0xc26281857485ef 0x15d2105c20b0ae9 0x1c2c2ba431b8cda)) (q (w 0xc8621086ce863f 0x1022192c4210db1 0x8dc2ba43278842 0xca638a8574846f) (w 0x15d2198c5090ae9 0x19dc2ba43338e6e 0xcfe27585748673 0x15d20e3c421038d)))))) (q (q (q (q (q (w 0x108422543578d62 0xdc6257857486d3 0x15d2023c0470ae9 0x18f42ba437f8aae) (w 0xe3e36685748717 0x15d21c8c4210d51 0x1c9c2ba43a78ed2 0xeb631785748753)) (q (w 0x15d20efc1df0ae9 0x108420d40c98192 0x87610e85748777 0x15d21dec5bd0ae9) (w 0x147c2ba43bf8aca 0xce21080328783 0x15d21e8c4430ae9 0x1dd42ba43eb8e12))) (q (q (w 0xdce1b9857487e3 0x15d217ec2fd0ae9 0x7d42ba44038c0a 0x101e319857483eb) (w 0x15d2104c2090ae9 0x1dac2ba4017802e 0xe861d085748813 0x15d202bc0570ae9)) (q (w 0x2a42ba4015802a 0x33e21080ce8153 0x15d220dc69b0ae9 0x108404e405980b2) (w 0x109e3518574813b 0x15d21e3c421078d 0x1dc42ba407180e2 0x46e08d85748843)))) (q (q (q (w 0xe22111c2230ae9 0x12ec09243898b3a 0x10a62028706824b 0xe0e3a0835d0705) (w 0x4341b5870d0615 0xef41c582bd04d6 0x2042a581cc8617 0x5342f241cd80fe)) (q (w 0x10ae11086648717 0xc52216c3750765 0x74c2058475034a 0xfc420584750342) (w 0x696165815a8343 0x6940e382490efd 0x1ab435541a18342 0x14c409f856e834b))) (q (q (w 0x22c19786d2827f 0xdfa0e3c4d905c6 0x87619881d3843a 0x9aa165c17b02bd) (w 0x1a441ff82e5034a 0x6406b41a583e6 0x34e002809701a6 0x1892001c0030a81)) (q (w 0x189400c800b0bc2 0x66069834b012e 0x25e00c81290739 0x8416c83970d1d) (w 0x6600c871f00ea 0x6600c82b1012d 0x1d61a4836f0b7d 0x166204bc0b501d9))))) (q (q (q (q (w 0xdb400cc6870032 0x7cc36e8056816b 0x35e0ea85b481a7 0x3b605d8695023d) (w 0xe32094c16b024d 0x1904086432f83e6 0x40c32043318cfa 0x82c069811a8207)) (q (w 0x2c15983388237 0x5643a383ef0046 0x1072011c1f3081a 0x86c3a942b38a96) (w 0xec210dc68d055e 0x8fc1ce4339860a 0xfbe12b877e8693 0x9542a782af0909))) (q (q (w 0x13a1f8c77f07de 0x13e2e385a702a6 0x1dfc1f8834907f5 0xe54015804e82a7) (w 0x171c320836d0632 0xa9c14186c706a6 0x151c38986e702a6 0x153c1f78615007e)) (q (w 0x1443bf83f104aa 0x1dfc1f8862d0016 0xc8c049839a8057 0x1212027c02b0016) (w 0x153c02880210c4a 0xac02780cd04aa 0x1aec3bf402b8efe 0xc7404f402b8056)))) (q (q (q (w 0x1d2c01c808c809f 0x12f433780a3040e 0x4dc2a0409385ea 0xcc204fc5310a46) (w 0x186c0f4413783aa 0x73c0b081f30782 0x12dc2d28203040a 0x9ac02b873282a7)) (q (w 0xa0c0ea83528407 0x80c13a834e84ab 0x2640aa420380ae 0x80c113804706fe) (w 0x11da023c1f304aa 0x17ea02dc06100b6 0x49a04cc0bf06f6 0x7e12a801f0506))) (q (q (w 0x53418b818501c1 0x5c2070c0a106ea 0x32c023418584ba 0x25e0b280968197) (w 0xe0a101c0bf069d 0xd741f441398272 0x4ec0208132844f 0x2ec296866e8083)) (q (w 0x149c15383bc84ab 0x129c01e82b10802 0x40407d81b684eb 0x4041dd40fb894e) (w 0x10c1d484a7020e 0x40615884a704ea 0xac413a80430751 0x55c12a4043894e))))))) (q (q (q (q (q (q (w 0x3ec16c826d01d2 0xac431f856d0202 0xd6413a84a7007a 0x1425381070086) (w 0xb0201ec065000b 0x7cc1b840438052 0x3ee171845a80cb 0x7da080c4fd0821)) (q (w 0x9aa0abc0c70052 0x7cc36d4275814e 0x2ac0a0834e8563 0xb5c03a80188157) (w 0x50613b826a80eb 0x95c13bc77f06fd 0x3cc04d412b8256 0x4bc066812b025a))) (q (q (w 0x6fe1ba81be85af 0x42c0e6815b0c25 0x110407280ab00de 0xa409680070186) (w 0x95c12e81bf05ae 0x4bc066812b04b6 0x214162807e800f 0xb043bf83bc80ff)) (q (w 0xa412b800706f2 0x4bc09581bf05ae 0x151c0ca83b2800f 0x1c0338143025e) (w 0x30e17f83b48157 0x3cc291813d0a71 0x2ac09680070a62 0x4fa085c12f019a)))) (q (q (q (w 0x42c061c0c301e6 0x33409780ab025a 0x30c09640ab800e 0x1c066812f00ce) (w 0xc3c15e83bc80cf 0x33406486d50b96 0x4bc00381430156 0x19c0a183b500ce)) (q (w 0xed2003c12f000e 0x10c1bc4067825e 0xef403384c30276 0x1c419f8007025e) (w 0x1c2dc81348087 0x130c02183790efe 0xa8a021c00700ce 0x12c135815f04f2))) (q (q (w 0x98c0404071809a 0x37c07280a700e2 0x31c014804302ae 0x19c26181350276) (w 0x4ea021c007025e 0x1c097809f085a 0x130c05e813080cf 0x19e00380670052)) (q (w 0x1c609880bd013d 0x206097842d000e 0x3940c0819f015d 0x244135807f02ae) (w 0x31c06f80a704c6 0x10c09a84c300ce 0x1c040812f0276 0xdbc2d0834680cf))))) (q (q (q (q (w 0x10c04084c300ce 0x1acc261407f800e 0x752048c0070102 0x1c4c03f80910efe) (w 0x19c1b785a1026a 0x1c02180810986 0x4d419186e0800f 0x175c00385d48087)) (q (w 0xbbc16a4067825e 0x206329826a80ff 0x2fc18b80e10069 0xd61ba8007025e) (w 0x6d2034c0690225 0x1c42614091817e 0x9da033c067014f 0x29c033813f01e6))) (q (q (w 0x1c2ea837e80cf 0x21c03340a78efe 0x10c203800a80cf 0x29c3bf81b700ce) (w 0x3f41bf4043800e 0x442033c043026a 0x902043c0a50486 0x29e12980a583ca)) (q (w 0x38c00580f90322 0x4bc0ae804b048e 0x4d42618043000e 0x29a025c0670276) (w 0x21e0978043010e 0x19c043824b0a8d 0x130c09a80f90012 0x2602181970086)))) (q (q (q (w 0x2400580f50795 0x130c0218007025e 0x76c0274009826a 0xc4017826b02be) (w 0x16ac07a80bf0142 0x124026800b06f2 0x4d409d804b0012 0x10c003812f0986)) (q (w 0x4bc30683388013 0x24003800b06ea 0x2c01a83b6805f 0x4bc1ba802f0266) (w 0x240388009000e 0x1241b58068800f 0x44c19b8304805f 0xbc018c5f50762))) (q (q (w 0x4c404f80f90092 0x24021812f01aa 0x124018402f800e 0x1c021812f01f2) (w 0x14c40db800906ea 0x105c0994007805e 0x4bc0218009000e 0xaea003c04304ae)) (q (w 0x73c0c44009880a 0xbe0b281d7040e 0x17e2001c0030add 0x9fc1f540318022) (w 0x784126859e806b 0x1260e282b28087 0xe02025c0bb0aa5 0x130405140098012)))))) (q (q (q (q (q (w 0x2ec023856c809b 0x164c0af404f815a 0x1a6028865e80cf 0x1c600c827d0205) (w 0x6403a835500d1 0x1b0c13a80e680d3 0x1d602b81f30782 0xeaa043c0ef0a61)) (q (w 0x762053c2dd0746 0x12e41bf40ab86c6 0x11c00f8155012a 0x165c331409583e6) (w 0x2fe0d2872c817b 0x1e3a061c55f0efe 0x8bc245812702c2 0x131432f84ed04da))) (q (q (w 0x12142b6835b0e22 0x157c08c8367012a 0x15cc2b786110aee 0x3263bf856b0186) (w 0x8b425e8759024d 0x17e428284ed04da 0x13c2b6835b0e22 0x7cc0648553043a)) (q (w 0x157c06186110efe 0x1a2027c56f0aee 0x178c34782db01d2 0xe840054069855e) (w 0x7cc1c6839d00ee 0x13c15780050efe 0x5a42c68108809f 0xa6c39f8333061e)))) (q (q (q (w 0x199402b83af05da 0x66203bc09503e6 0x1b0c3a3802302b2 0x2c156816f024e) (w 0x7cc0ef80950c3e 0x1dc35f802384b2 0x9fc1d080648193 0xa6c17640cd8556)) (q (w 0x199402b826b075e 0x2fc2af40d583e6 0x7cc08c804f0192 0x35439640bf8efe) (w 0x2fc10e80c9819a 0x157c027877f03e6 0xbc43bf827e817f 0x2fc15783990cc6))) (q (q (w 0x199403a404f809e 0x2fe0f9802302de 0x1c840b583570451 0x199402b807503c6) (w 0x19605f806503e6 0x4bc08c876f0081 0x8e03b80228083 0xa406180650e59)) (q (w 0x4bc2be83290016 0x4ec26181b70abe 0x1963bf804f0232 0x1c2af80230191) (w 0x1943bf80410afa 0x83408c804f036e 0x1dfc00a83290016 0x46402781b70afa))))) (q (q (q (q (w 0x13e05c81228047 0x141400582db00f1 0x641aa80e90e2e 0xef2032c37f015a) (w 0x27a00cc01902ea 0x1d6097838b0726 0x1d7c321831504a1 0x70c0af4077833a)) (q (w 0x2e607b82fc80f3 0x131205fc14f0a79 0x30e1ad82e3023a 0x326325839f0665) (w 0x18ac23a822103d5 0xa541f640df87fe 0xfb2070c3ff0ba6 0x116a071c3ff0d92))) (q (q (w 0xe62073c0e305b6 0xacc181830d01be 0xffc172839f0eda 0x7d406e86d281df) (w 0x7540734045808a 0x39e05d80d881bb 0xc2a02cc05901c5 0x3ce0ea80e3017a)) (q (w 0x3ce079804b0ad9 0x3d63a183550219 0x3de38882db0cc5 0x177c16882a50089) (w 0x11624b849909b6 0x47a02cc1d500b1 0x164c03c40f98d3a 0x10c064839b01be)))) (q (q (q (w 0x157c07480eb0a72 0x15b40fc80448087 0x153c03180dd0242 0x8c2b8857704b2) (w 0x15ac23285790086 0x97a022c77f0abe 0x3642b680590092 0x3cc08f849709b6)) (q (w 0xffc1728043008a 0x157c08c84650af2 0x1dfc01185710aee 0x30a021c56b0ade) (w 0xdfc2b5856d03f2 0x9b40c3404581d2 0x2b410e83530772 0x13c42a7811f04b2))) (q (q (w 0x13b4272848505ea 0x4640ea80f501f6 0x15ac2b9877f008a 0x1412024c5770046) (w 0x15b2008c35b0022 0x184402280110092 0x1dfc2b580430ae6 0x15bc01185710aee)) (q (w 0xc4c12a85528023 0x1d442da856d001a 0x1894074826d077a 0x5400282af0d1e) (w 0x1da006c77f0022 0x1cb405c819d00ce 0x343bf80230abe 0x148c1af87888023)))))))) (q (q (q (q (q (q (q (w 0x14e40a6814f0a62 0x10e07480eb0bae 0x14c4059835f0bdd 0x10c342852302a2) (w 0x157c09b856d03f2 0x8c2bb877f0ad6 0x460088573001a 0xb2438284270bd1)) (q (w 0x3400880150087 0x1b4218400d8efe 0xb4c16a826d0786 0x1544172854a8023) (w 0x10ac39c404587fe 0x100c022815e8093 0x71c2db40458b26 0x19e1ad84fd09fe))) (q (q (w 0x10d408785f10945 0x1c2b6846f08ea 0x10440dc83fd0a86 0x18441ea80670382) (w 0x2c01480450ae6 0x542bc83290afa 0x15ac0fc877f08ca 0x8c2b881b70abe)) (q (w 0xd6c08c813b0986 0x1c2b685770ade 0xbbc3824067801a 0x19c3bf8015084e) (w 0x19e00681190276 0x402024c0490cf9 0xcac172808b07fa 0xb6c1aa804904d6)))) (q (q (q (w 0x15e41da85e70766 0x15cc1ea877f08ca 0x15b4097856b0082 0x15c42bb855f000e) (w 0x1d4033800d0046 0x46400681b700ce 0xffc18085d2801b 0x12602f804e8083)) (q (w 0xa1a027c15b0019 0x17e0ea82310636 0xe6a020c3d70081 0x352033c3710742) (w 0x1b5c2d9406d819a 0xc640a0407584da 0x57a03cc34f06a2 0x16c407c408b82d6))) (q (q (w 0x198400280648167 0x2cc07b406583aa 0x1ec15840b3855e 0xde403c407b87b2) (w 0x32638780568173 0xa40c183f70109 0x1cc41e68747073a 0x7cc03d4029850a)) (q (w 0xbbc13f839880f7 0x3dc27284f10022 0x812008c005055e 0x59402e8207011a) (w 0x12f408f81230072 0xc8c101403985ea 0x3d41e2821c80bb 0x138425e8096810b))))) (q (q (q (q (w 0xc61378030811b 0x72a04bc1ad02e5 0x6b410540dd835a 0x3ae0d686da81bf) (w 0x5c2079c1ad0c3d 0x6b413840f5835a 0x2a60d680a881ef 0x46a07cc1ad0711)) (q (w 0x6b41584101835a 0x3be0d680ee8207 0x1ea084c1ad065d 0x1c2b6407b835a) (w 0x3600685408217 0x4606b80110ad9 0x13a2087c52f0019 0x442b6852306b6))) (q (q (w 0x1fa008c3d501ae 0x19541cc802100de 0x1cd416c84790136 0x12d429882af002a) (w 0x4409780070216 0x15cc1ea852f02ca 0x1dfc2b885770ade 0xd6c0184011801a)) (q (w 0xf540b280850ada 0x15bc2b986110ad6 0x443bf81ff0ae2 0x2dc3744021821e) (w 0xae425e84d10d6a 0xec03084f909ee 0x594163823b0c12 0x18442b581f907aa)))) (q (q (q (w 0x157c2b8856f0ae6 0x4401080070216 0x38a008c577021e 0xb9402c81d50a96) (w 0xcb424d402187fe 0x2dc36985f300b6 0x177416e82e10362 0xc424584bd09be)) (q (w 0x75c1ad84f909ee 0x3bc0dc80210ada 0x15bc0b280bd0ad6 0x1dfc2af85710aee) (w 0x4408780f70772 0x175415080248063 0x174c07083ed012e 0x3bc2a581c9025a))) (q (q (w 0x148c056801505ca 0x134426f83e301b2 0x2f42b581d709ee 0x7fc2b885770ade) (w 0xee41ff877f001a 0x4bc008810f01ee 0x4629d80310216 0x51436a8563022d)) (q (w 0x11ec2b540258b1e 0x21a018c14902a2 0xc4298403b83f2 0xf5409b856d096a) (w 0x15c42b9877f02ca 0xc6008800d021e 0x44018802500ed 0x362bb853b001a)))))) (q (q (q (q (q (w 0xdca008c1a302bd 0x2600483bf0446 0xdf404f851b0261 0xf2012c083070e) (w 0xc4c12a40318436 0x5434b83c880b3 0x56c006405b8ae2 0x1860ce815e801b)) (q (w 0x1502037c1a10aa2 0x1de00680230a5e 0x7c02380cb0151 0x73c100408383e6) (w 0x12f413581e90d86 0x13b40668665086a 0x15ac30887430b5a 0x7cc07b85730212))) (q (q (w 0x20c2b6856f06b6 0x1dfc011854100ee 0x1da042c1ff001a 0x21e006877f0212) (w 0x39401682970309 0xd0c13680f4805b 0x3e204bc0ad0182 0x25c01681470eee)) (q (w 0x136413586c302c2 0x139406686650916 0x21c2b5874309da 0xd6c042820f043e) (w 0x7cc07b85730ade 0x1dc04180c90ada 0x7fc00680230a82 0x1b2016c5770efe)))) (q (q (q (w 0x1dc041802d0212 0x7fc00680230a82 0x4b2016c53b0efe 0x1b040798721072e) (w 0x9ac36181f300ce 0x15040668665002a 0x7cc03b812f0046 0xb43bf81ff001a)) (q (w 0x5841e983c0801b 0xf040be80ea8047 0xb2a016c1f30112 0x19e07281f70c26) (w 0x19ca006c00d0a75 0xdf2036c3df06ee 0x1de2248631080a 0x5ec223865904d5))) (q (q (w 0xdf42308651075e 0x56c006408387be 0x2160b08782801b 0x45419b80a10519) (w 0xa240d440878736 0x34c06f40898592 0x6c404282ce812f 0x13e0278540810b)) (q (w 0x13c006825b0aa5 0x13e05380aa801b 0x3204dc22b0019 0x64c00640a1848a) (w 0x2a610c800c814f 0x32055c1070019 0x3f400640b7820a 0x32e120800c8183))))) (q (q (q (q (w 0x63a066c24b0019 0x94c00640d38136 0x38e19e800c81c3 0x32072c2570019) (w 0x8fc00640eb847a 0x3ce119800c81df 0x3207bc2350019 0x8e400640fd8492)) (q (w 0x41e35d800c820b 0x32084c09b08d1 0xc7c006410f8dce 0x44e371800c8223) (w 0x3208ac6e50019 0x17d40064117846e 0x46e1c7800c8233 0x3208ec3ad0019))) (q (q (w 0x1c4c006411f8356 0x4b6333800c8257 0x32099c09b0681 0x1484006413d88da) (w 0x50604d847c827f 0x320a1c1dd0019 0x7f40064145882e 0x5262dc800c828f)) (q (w 0x32049c09b0125 0x294006414d87ca 0xe604d8038801b 0x154c2b580e70ae1) (w 0x1242b5409b8aee 0x121a024c0bb0126 0xec2bb40938532 0x150414585528077)))) (q (q (q (w 0x2962b6848503f2 0x3cc34581fb08e5 0x15bc0a8853081cf 0x39e0738546829f) (w 0x15bc13682e307e9 0x2b40a8837906a2 0xa7c22985310ada 0x38c2a98165097e)) (q (w 0x1cac1fd415587aa 0x2942e3837900ba 0xb8c18983f504da 0x87c0a8856f01f6) (w 0x5941ea847b02aa 0x15dc2a984850ad6 0x1bf421485410ae2 0x15cc15380e701c6))) (q (q (w 0x3342eb813480bb 0x4bc1cd809d0196 0x1762a380e700ba 0x14c42b683db0345) (w 0x121407880b10176 0x634053815f0d1e 0x5942a0864b00ba 0x27607185530ae2)) (q (w 0x9ac07e803302bd 0x2642f5834f001a 0x2ec298856d0702 0x154c32580ad0162) (w 0x29407e8010801b 0x81c0e784250196 0x114c24b820f096e 0x1bf42b5800d0c6e))))))) (q (q (q (q (q (q (w 0x15c42a98165013a 0x17415380e30a82 0x21a006c5470c96 0x4d42618011819a) (w 0xce003812f004a 0x17400684630af2 0x160417d852a801b 0x3cc1b4405d82be)) (q (w 0x15e4153862907fe 0x6e4256408788c6 0x1064152839f05b6 0x176c350818d02be) (w 0x38c31483ff0352 0x26634885470286 0x18c02981a900b9 0x1a4407180870132))) (q (q (w 0x1504153814308c6 0xfcc065400d801a 0xe7405081ef0c62 0xd12006c00d0a8e) (w 0x1854005402f805e 0x17625c80b7055e 0x17431a816500e5 0x1394035807f0366)) (q (w 0x12543a6801d0956 0x3a409085cd0932 0x4140c682af0bb6 0x1bf4005875305b6) (w 0x17607180ab016e 0x15b413680590731 0x174028802b0c4a 0x16607482a7055e)))) (q (q (q (w 0x18a41ff810508e9 0x49421280a480bb 0x164071857102ca 0x3a42b680bb0a8e) (w 0x1640718485001a 0x16ca031c00d0a8e 0xdb42b5834d04da 0x171c292407381c6)) (q (w 0x15cc2bb800b02aa 0x1cc2b585b304da 0x6341fd82a5072e 0x5940d881b30e9a) (w 0x126425585df0ae2 0x1994031802b0242 0x2ac05b80e901c6 0x342a3805d00b2))) (q (q (w 0x362a98541054e 0xf2015c3fd05e5 0xf1c03c4059841a 0x7c41fc405d864e) (w 0x4f43154063856a 0x4c00185a308ea 0xffc031832700ba 0x1863ad806080bb)) (q (w 0xa9416682db00dd 0x6e40d7818d07f2 0x126425585df00c2 0x15ac02e856d0146) (w 0x6842a0800d01c6 0x1de40af405d87fe 0x17401f875f0142 0x1760d0800d01c6))))) (q (q (q (q (w 0x11c413580f3015d 0x11bc06e84470ebe 0x17414786890082 0x3407181a107fe) (w 0x99413483248083 0x2b405885310172 0xf4c207830680bb 0x186229845502c2)) (q (w 0xd941b082b7098d 0x15bc013856103da 0x184292821702a2 0x15cc071874d037a) (w 0x12642ef84970aee 0x186091849509ca 0x1e42bd80db0add 0xa0c03a82db05c6))) (q (q (w 0x115c1e7808506aa 0x196c22a842307a6 0x177c25584970b4a 0x182c0b081230932) (w 0x38c2a2818d0852 0x4a031c00d0a82 0x18c29280b9020e 0x1842a2818d0852)) (q (w 0x15ac071854100ba 0x342bb80410ae6 0x8941ad814e8027 0x169405d82bf0266) (w 0x176051849709b6 0x172030c6110e21 0x1d340de81510a4a 0x1762bb857301c6)))) (q (q (q (w 0xebc29182db001d 0x115c298835502a2 0xafc21181d1044a 0x126424784970b4a) (w 0xac209400f8146 0x148c1d782e70b06 0x3c2928151019e 0x15bc02e85450c16)) (q (w 0x58c28084e500c2 0x2ec0518499092a 0x15cc2bb80130ada 0x38c02085410ad6) (w 0x57a007c0e3090a 0x15bc03b80830226 0x9ac16f83e08027 0x454083811302be))) (q (q (w 0x4c07d83190696 0xae087836d00f2 0x454089871902bd 0x158409c83550a62) (w 0x2ec19080130c22 0x15ac2b9802b0ada 0x38c0208541001a 0x3e0718485001e)) (q (w 0x162009c10f0169 0x3dc2ca402b80a2 0xa4c34786590622 0xc843a9806b0036) (w 0x4c044803d00b2 0x15ba009c00f001a 0x4c2a0800300d2 0xe007800d00e2)))))) (q (q (q (q (q (w 0x17a4209833509e9 0x1ac2b782db0e9a 0xf402c80b30ea6 0xb2405184990a02) (w 0x38c01585730176 0x3c00680bd0aee 0x1504001856d0026 0xeaa001c5470aa6)) (q (w 0x2cc1d2800b018a 0x384001400d800a 0x18dc2f680d88007 0xcc0608134801f) (w 0xc2a38013804a 0x4606080108037 0x1c097813504c2 0x9623180030af2))) (q (q (w 0x4bc1c881450261 0x942bc802b8006 0x130a00dc01b08c6 0x4bc01581350022) (w 0xc0098003000e 0xe00d84630a9a 0xf9c308835d0bf1 0xcec2b781f90a62)) (q (w 0xe07280028023 0xe9c02f80110ad9 0x1c32008c0030986 0x17c20d80110e8a) (w 0x4600180e1074e 0x44009c73906f9 0x4600182310836 0x34200dc00306fd)))) (q (q (q (w 0x960f9804703a6 0x942bd81d50c75 0x79a00dc01b0006 0x87c001801b003e) (w 0x48a00dc4c30022 0x138417a8049083e 0x3d40b0826d0686 0x38c0f985410842)) (q (w 0x79a015c56d0006 0x15fa019c4c3043e 0xbd4286863708b2 0x9b41a184e109b2) (w 0x5ac1e0812707a6 0xac08d813f02be 0x14d401981f30a82 0x38c00d856d02f2))) (q (q (w 0x130c008821f0006 0x8600180208037 0x8400fc01f0049 0x89c2b840218006) (w 0x15042b7856b0a62 0xce00181a4804b 0x6c010856d004a 0x35200dc01101c6)) (q (w 0xc0f98117026e 0x15ac27d85708043 0x9629885410aa6 0x102405f403d843e) (w 0xc0db809f028e 0x6c010803d0083 0x46070801101c6 0x15ac29886110271))))) (q (q (q (q (w 0x15b42a080e30ade 0x37a00dc003003e 0x7cc071801b034e 0x125a00dc003003e) (w 0x15ac2bb814d02a6 0xf600185410aa6 0x5e4261801b043e 0x181a00dc003003e)) (q (w 0x1b4081801707ba 0x7cc0718035002f 0x15c19c40478006 0x27c06081490556) (w 0xf4001812f036e 0x5e400d8047043e 0x13a00dc003003e 0x3c4272819b0906))) (q (q (w 0x2c40b28495049e 0x942e782150422 0x14c42bc84850ae2 0x15042b785530ad6) (w 0x3bc3aa401f8986 0xf60ea837f0102 0x6c008801f01c5 0x50400080d28023)) (q (w 0x12dc24f82070952 0x93c24b80f10336 0x59c108841502ca 0x12142b88025042a) (w 0x15042a9856b0a62 0x600d80e30006 0x14c42b8808d0075 0x154c04f850f0aee)))) (q (q (q (w 0x4003810b036e 0x384071801b0022 0x4c20d400181ca 0x35a008c0030462) (w 0x6e00080138006 0xd7400a80ff01d9 0x150429885530ade 0x407081790ada)) (q (w 0x22c07a401f8006 0x4fc36f82730d86 0x38c0f983570612 0x4a2012c00301c2) (w 0x4fc054815f0502 0x7cc012811b0802 0x6c00f40258006 0x15c42288576803f))) (q (q (w 0x4429885530ae6 0x38c00d856d003e 0x2f4000802501c2 0x1942b740118002) (w 0x6e00180010a82 0x9ac19980eb07a1 0x104261401f8006 0x7cc01840118022)) (w 0xc00080110077 0x83 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1687704),(1,115),(2,1695883),(3,1761313),(4,1139547605459738738),(6,479159448337098717441800180896110790041622),(7,2454426607009606124568040807063574),(8,16979837080),(9,1761487),(10,1171570),(11,5050891987919620750816347939553327),(12,1040455223410810994),(13,8523404686578448269344),(14,1013424829015400495),(15,16980213960),(16,139103724904654),(17,127001244278823),(18,16980435151),(19,279803768724178316658479456278),(20,2765619114076084127997047745050761962009600145),(21,4685766519046745047328118955835414),(22,74962256293693968092119087),(23,59489890163013391590610494728813535254),(24,138554573078735),(25,16980517095),(26,136904366006386),(27,711647911263723535),(28,1072090532207275337998464704534),(29,1135039062996541554),(30,1085485721924583538),(31,927828394320977935),(32,131956898775192),(33,123708950823026),(34,1139543207413162098),(37,100061396852759),(38,26296202859673312393682958),(42,195611150781955346336275677201),(45,108207347290091019135541295),(51,614083548195174838264646516872),(61,8892371085555059802159),(62,26599578134329822517215302),(72,8486470661086244921458),(73,75264487744112722557075570),(74,15503908978),(75,9187564043225038471215),(77,846825948758446330531533217823),(79,86871620321313),(81,10551929453568162258958),(82,569517103203502609481882525728),(89,62566375714019892261019670),(94,16980517071),(96,1286299),(97,2454451365810391832186183173267483),(100,9150625515233726873714),(112,183),(113,46),(114,159),(117,1466523),(118,10552469903117176274975),(119,1400987),(124,11142482000992471924750),(125,63472774930821286742712334),(128,9187564043225508233263),(132,26844561522),(133,704545),(134,14497276018),(136,13557194866),(140,1720477),(141,139103388999794),(142,1204338),(143,132502762266769),(149,1654941),(150,1695901),(155,15101255794),(157,123155906691105),(159,16980394157),(160,4206091864026900660242),(164,1679517),(168,15100747921),(169,127247965455200005283831830),(177,86743637538542289527496718),(182,13577312602188029493265),(188,963870386419859479),(197,616566985314505793359047762065),(219,10604478497),(234,14430134386),(235,108202661326189092844003375),(249,15504007282),(252,126458200178759),(260,1121528812393848946),(271,136351656902713),(273,1121515066619011186),(295,569514684466311517818929283094),(334,8855364996965891448886),(340,16926990787607296603275286),(341,14295449714),(372,1080987069696835665),(373,9298276032865023705202),(375,116562259992721),(379,127558852591730),(386,123709286916241),(388,124259109585010),(404,10537295986),(415,118761685311602),(448,136903761952921),(450,123709622419609),(466,9298275991627162722397),(467,1139547610426032242),(527,7600878300365559554063),(541,34155991687194967395319822),(551,8855473083357954695207),(573,8855085730906832756774),(578,113260301246479),(581,3547439),(585,14508844000472858901004305),(586,3383583),(592,220455571390504),(597,3481903),(603,3449143),(606,3547447),(609,123155906756641),(619,14430126233),(621,3449175),(640,3481969),(648,3449191),(652,10589340918900083785776),(667,136345952133207),(671,1720459),(688,279803768576604364068803043350),(689,132506251927705),(702,1286283),(733,3481959),(751,3481935),(763,9150593984536427307062),(773,14508844000472858901004302),(776,131955220553809),(795,10551893420373096783894),(815,29319698112917294823981070),(818,16980394189),(820,114363102478471),(821,968389382498762887),(839,1695898),(840,16175087821),(842,1695771),(863,1851531),(865,127008761258150),(898,13960339598),(912,116009685147786),(914,14161174642),(925,255041945181199821217651351566),(932,100949106358957323512569887),(934,131951059410991),(937,13960339591),(938,16174915754),(946,8855256872091256086551),(965,100949475365906288218857486)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2568015,get4 s2568015 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2568015 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (w 0x104001809701c5 0x75433540418002 0x16c01c84f8808f 0x38c2a085530ae2) (w 0x11c0bc800301c2 0xc408883b90016 0xc00880e1055e 0x460208001000a)) (q (w 0x82408887530015 0x1060018005055e 0x6a008c0010022 0x6600080030032) (w 0x154c0a9849701d9 0x642b6800301c2 0x2c40088577043e 0x14c400080e10aa6))) (q (q (w 0x1a5415440198a82 0x2c400c857102ca 0x38c2a085310aa6 0x40708011043e) (w 0x14194800a8023 0xbe40db87530006 0x400884c3013e 0x1394006400181ca)) (q (w 0x432006c0c1092a 0x46001800106f6 0x44080803b002d 0x38407183a7006a) (w 0x25200bc00303e6 0xd6c1d240198006 0x15bc2b58561004e 0x6e2a080e30ae6)))) (q (q (q (w 0x9e15580eb0611 0x15b401585370add 0xa74061865e8057 0x17dc2ad841f0aaa) (w 0xac05d85590aba 0x5fc0b582f704da 0x46c00f86c302be 0x38c012813f0cca)) (q (w 0x15b400181f30a82 0x12c00d401f8032 0xc2a0801f0076 0x9aa00dc0190ada) (w 0x9c071869100f6 0x1d92015c00303e6 0x1d34174860b0876 0xf4c033814b007e))) (q (q (w 0x1b0c17b81610e42 0xab4005826b04f6 0x304392839d056a 0x7c00d803b05d6) (w 0x324013802b005a 0x7cc00b80190ada 0xc07180e10a82 0x99c049401b8002)) (q (w 0x29418980fa803f 0xd607184850ad6 0x442b785410036 0x3bc28c403f8ae6) (w 0x1504157868f01da 0x38c00f82ef0e9a 0xb6c00d80110ada 0x444002800b0cd2))))) (q (q (q (q (w 0x11e01f82af0006 0xb0c1ce80ef07f1 0x124a024c0010702 0x152422785290176) (w 0x1d34008856d008e 0x6c024801f05de 0x444002800b0cd2 0x38c01f82af0006)) (q (w 0x12dc01740058aa6 0xe424b84e109f2 0x15ac2b881f90146 0x2ec00180e3090a) (w 0x442b68041003f 0x6c07080050a82 0x1d54077839c800b 0xe60008381055a))) (q (q (w 0x1607080050aa5 0x400181d509ad 0x150401a856e807f 0xd600d803f0ae6) (w 0x15bc05d80b30aed 0x15042a980130ada 0xf201ac005006a 0x2c19f80c706de)) (q (w 0xc0ea80910a7e 0x3c2b8403d8002 0x2ec071856b0aee 0x1401a803d0ada) (w 0x154c2a0856f0036 0x1a3c00680ec801f 0x2ec00182af0222 0x4c2b680bd0ade)))) (q (q (q (w 0x1401a800f0a82 0x124a002c0e10aa6 0x2ec3828165003a 0x542b88523003e) (w 0x54400180e30aa6 0x5c008856d0002 0x94010400d800a 0x42410984a0801f)) (q (w 0x124c02681770376 0x148c05d816500a6 0x38c2a985770ae2 0x4dc2b6800f0006) (w 0x4001846b02a2 0x5b2007c00d000a 0x148c3a680f90046 0x5442b9800301c6))) (q (q (w 0x1404255856b0002 0x15ac24286370932 0x15b407185530176 0x14015803b0032) (w 0x11ea007c003001e 0x42b983d502a2 0x38c2a9857102ca 0x6ec04781408023)) (q (w 0x93c02a81630426 0x148c05d80a3009a 0xf40a8856d014a 0xc2b584850022) (w 0x342bb80050002 0x154c007857102ca 0xc00a804301c6 0x160708541000a)))))) (q (q (q (q (w 0x2600080030011 0xa408e816b0015 0x4bc00080c10afa 0x6dc004813b000e) (w 0xcc00181f3000a 0x4fc08d815f004a 0x1f2005c00303e6 0xa942b5861103f2)) (q (w 0x4ac022868f0626 0x4ec00380c10232 0x15dc085856f06b6 0x1400181b70012) (w 0x1c8403340098016 0xc4013802905d6 0x7cc00080c10d7e 0xc071802d0192))) (q (q (w 0x4ec0db8007025e 0xac00280170012 0x136c288802e8013 0x1e2c26984cd097a) (w 0x38c2b5848503f2 0x15c42b7810b000e 0x42c05d81b7025a 0x1e00285530012)) (q (w 0xc0c5822302bd 0x15cc08f80390002 0x1409d81b7000e 0xa941dc83fa800f) (w 0x6cc3a481d7031a 0x137424585df0b76 0x15ac04d848509c2 0x142a981650216)))) (q (q (w 0x15c4003812d01c6 0x140db856f0012 0x1cec2b840078a82 0xbdc2b580370e9a) (w 0xa6c14882db060a 0xe14157826b0762 0x3040a4812b0556 0x154c085812f01c6)) (w 0x407080070ac6 0x3940018005036e 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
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
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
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
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h32 h59 h61 h95 h96 h97 h109 h110 h117
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u53 := (R u117 Z2700 117)
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u50 := (R (R Z4071 u32 32) u96 96)
  have u114 := (R (R Z4072 u32 32) u96 96)
  have good : Claims4 f s2568015 := ⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z1363 u31 31) u59 59),(R u117 Z2782 117),(R u1 Z12 1)⟩,⟨Z401,Z1791,Z3327,Z401⟩,⟨(R u109 Z659 109),Z2053,Z3829,(R u109 Z659 109)⟩,⟨(R u82 Z1007 82),Z2265,Z4113,(R u82 Z1007 82)⟩⟩,⟨⟨(R u65 Z129 65),Z1429,Z2912,(R u65 Z129 65)⟩,⟨Z486,(R u98 Z1841 98),Z3491,Z486⟩,⟨(R (R Z748 u31 31) u47 47),(R u109 Z2102 109),Z3902,(R (R Z748 u31 31) u47 47)⟩,⟨(R u82 Z1107 82),Z2341,(R u82 Z1107 82),(R u82 Z1107 82)⟩⟩,⟨⟨(R u65 Z233 65),(R Z1498 u125 125),Z2995,(R u65 Z233 65)⟩,⟨Z543,(R u98 Z1938 98),Z3613,Z543⟩,⟨Z792,(R (R Z2193 u47 47) u59 59),(R (R Z3966 u32 32) u96 96),Z792⟩,⟨Z1192,Z2594,Z1192,Z1192⟩⟩,⟨⟨Z319,(R u34 Z1723 34),(R (R Z3122 u123 123) u128 128),Z319⟩,⟨Z614,Z2016,Z3724,Z614⟩,⟨Z917,Z2235,Z4053,Z917⟩,⟨Z1280,Z2683,Z1280,Z1280⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u95 Z1368 95),Z2793,(R u65 Z28 65)⟩,⟨(R u1 Z411 1),(R Z1796 u97 97),Z3337,(R u1 Z411 1)⟩,⟨Z665,Z2057,Z3848,Z665⟩,⟨(R u82 Z1012 82),Z2269,Z4135,(R u82 Z1012 82)⟩⟩,⟨⟨Z172,(R Z1442 u96 96),Z2946,Z172⟩,⟨(R Z509 u66 66),(R u109 Z1880 109),Z3521,(R Z509 u66 66)⟩,⟨(R u95 Z762 95),(R Z2114 u97 97),Z3914,(R u95 Z762 95)⟩,⟨(R u82 Z1115 82),(R (R Z2458 u47 47) u64 64),(R u82 Z1115 82),(R u82 Z1115 82)⟩⟩,⟨⟨Z275,Z1535,Z3004,Z275⟩,⟨Z548,Z1958,Z3670,Z548⟩,⟨Z810,Z2205,Z3977,Z810⟩,⟨Z1227,(R (R Z2620 u55 55) u59 59),Z1227,Z1227⟩⟩,⟨⟨Z332,(R u98 Z1739 98),(R u61 (R (R Z3149 u45 45) u53 53) 61),Z332⟩,⟨Z618,Z2031,Z3762,Z618⟩,⟨Z952,Z2242,Z4064,Z952⟩,⟨(R u18 Z1297 18),Z2693,(R u18 Z1297 18),(R u18 Z1297 18)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1397,(R (R Z2880 u55 55) u64 64),(R u1 Z99 1)⟩,⟨(R u65 Z441 65),(R u98 Z1826 98),Z3439,(R u65 Z441 65)⟩,⟨Z718,Z2063,Z3861,Z718⟩,⟨Z1057,Z2273,Z4156,Z1057⟩⟩,⟨⟨Z185,(R u95 Z1474 95),(R Z2963 u125 125),Z185⟩,⟨Z518,(R u109 Z1893 109),Z3559,Z518⟩,⟨Z778,(R u34 Z2135 34),(R (R Z3925 u32 32) u96 96),Z778⟩,⟨(R (R Z1154 u31 31) u55 55),(R (R Z2483 u110 110) u111 111),(R (R Z1154 u31 31) u55 55),(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨Z300,(R Z1547 u96 96),Z3071,Z300⟩,⟨Z559,(R (R Z1984 u47 47) u55 55),Z3686,Z559⟩,⟨Z821,(R (R Z2221 u111 111) u123 123),Z4034,Z821⟩,⟨Z1239,(R (R Z2646 u119 119) u123 123),Z1239,Z1239⟩⟩,⟨⟨Z341,Z1777,(R (R Z3225 u125 125) u128 128),Z341⟩,⟨(R Z643 u45 45),Z2042,Z3784,(R Z643 u45 45)⟩,⟨(R Z964 u81 81),Z2254,(R (R Z4073 u32 32) u96 96),(R Z964 u81 81)⟩,⟨(R u82 Z1322 82),(R u117 Z2732 117),(R u82 Z1322 82),(R u82 Z1322 82)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1404,(R (R Z2906 u119 119) u128 128),(R u65 Z125 65)⟩,⟨(R u65 Z449 65),(R u98 Z1836 98),Z3464,(R u65 Z449 65)⟩,⟨Z724,(R u109 Z2091 109),Z3868,Z724⟩,⟨(R Z1070 u81 81),(R (R (R (R u109 Z2323 109) u110 110) u111 111) u125 125),Z4167,(R Z1070 u81 81)⟩⟩,⟨⟨(R u1 Z205 1),Z1481,Z2968,(R u1 Z205 1)⟩,⟨Z529,(R u34 Z1911 34),Z3577,Z529⟩,⟨Z784,(R u98 Z2157 98),(R (R Z3946 u32 32) u96 96),Z784⟩,⟨Z1182,Z2488,Z1182,Z1182⟩⟩,⟨⟨Z314,(R u127 (R u95 Z1597 95) 127),(R (R Z3096 u59 59) u64 64),Z314⟩,⟨Z590,(R (R Z2010 u111 111) u119 119),Z3716,Z590⟩,⟨(R u82 Z906 82),Z2228,Z4041,(R u82 Z906 82)⟩,⟨Z1265,Z2679,Z1265,Z1265⟩⟩,⟨⟨Z352,Z1781,Z3318,Z352⟩,⟨Z652,Z2046,Z3792,Z652⟩,⟨(R u82 Z997 82),Z2258,(R (R Z4078 u32 32) u96 96),(R u82 Z997 82)⟩,⟨(R u82 Z1329 82),(R (R (R u117 Z2750 117) u119 119) u125 125),(R u82 Z1329 82),(R u82 Z1329 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R Z1364 u31 31) u59 59),(R u117 Z2783 117),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨Z402,Z1792,Z3328,Z402⟩,⟨(R u109 Z660 109),Z2054,Z3830,(R u109 Z660 109)⟩,⟨(R u82 Z1009 82),Z2266,Z4115,(R u82 Z1009 82)⟩⟩,⟨⟨(R u65 Z130 65),Z1436,(R u61 Z2919 61),(R u65 Z130 65)⟩,⟨Z489,Z1850,Z3493,Z489⟩,⟨(R (R Z749 u31 31) u47 47),(R u109 Z2103 109),(R (R Z3903 u32 32) u96 96),(R (R Z749 u31 31) u47 47)⟩,⟨(R u82 Z1109 82),Z2343,(R u82 Z1109 82),(R u82 Z1109 82)⟩⟩,⟨⟨(R u65 Z237 65),Z1532,Z2997,(R u65 Z237 65)⟩,⟨Z545,(R u98 Z1943 98),Z3620,Z545⟩,⟨Z795,(R (R Z2195 u47 47) u59 59),Z3969,Z795⟩,⟨Z1215,(R (R Z2615 u55 55) u59 59),Z1215,Z1215⟩⟩,⟨⟨Z320,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u63 (R u61 Z3125 61) 63),Z320⟩,⟨Z615,Z2019,Z3756,Z615⟩,⟨Z922,Z2236,Z4059,Z922⟩,⟨(R Z1282 u81 81),Z2690,(R Z1282 u81 81),(R Z1282 u81 81)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u95 Z1372 95),Z2794,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R u1 Z421 1),(R u34 Z1811 34),Z3339,(R u1 Z421 1)⟩,⟨Z702,Z2058,Z3854,Z702⟩,⟨Z1021,Z2270,Z4137,Z1021⟩⟩,⟨⟨Z174,Z1447,(R (R Z2959 u123 123) u125 125),Z174⟩,⟨(R Z510 u66 66),(R u117 Z1881 117),Z3540,(R Z510 u66 66)⟩,⟨(R u95 Z764 95),Z2117,Z3917,(R u95 Z764 95)⟩,⟨Z1126,(R (R Z2459 u47 47) u64 64),Z1126,Z1126⟩⟩,⟨⟨Z287,Z1536,(R Z3013 u114 114),Z287⟩,⟨Z551,(R (R Z1979 u47 47) u55 55),Z3680,Z551⟩,⟨Z814,Z2211,Z3978,Z814⟩,⟨(R Z1229 u96 96),(R (R Z2641 u119 119) u123 123),(R Z1229 u96 96),(R Z1229 u96 96)⟩⟩,⟨⟨Z333,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3177,Z333⟩,⟨Z621,Z2039,Z3763,Z621⟩,⟨Z953,Z2250,(R (R Z4067 u32 32) u96 96),Z953⟩,⟨(R u18 Z1303 18),(R Z2696 u114 114),(R u18 Z1303 18),(R u18 Z1303 18)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1398,(R (R Z2883 u55 55) u64 64),(R u1 Z100 1)⟩,⟨(R u65 Z443 65),(R u98 Z1827 98),Z3445,(R u65 Z443 65)⟩,⟨(R Z719 u110 110),Z2064,Z3863,(R Z719 u110 110)⟩,⟨(R u117 Z1058 117),Z2274,Z4157,(R u117 Z1058 117)⟩⟩,⟨⟨Z187,(R u95 Z1475 95),(R (R Z2964 u123 123) u125 125),Z187⟩,⟨Z519,(R u117 Z1894 117),Z3560,Z519⟩,⟨Z779,(R u98 Z2145 98),Z3929,Z779⟩,⟨(R (R Z1155 u31 31) u55 55),(R (R (R Z2484 u110 110) u111 111) u128 128),(R (R Z1155 u31 31) u55 55),(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨Z308,(R u127 (R u95 Z1592 95) 127),(R (R Z3092 u59 59) u64 64),Z308⟩,⟨Z564,(R (R Z2005 u111 111) u119 119),Z3688,Z564⟩,⟨(R Z826 u96 96),(R (R Z2222 u111 111) u123 123),(R (R Z4035 u32 32) u96 96),(R Z826 u96 96)⟩,⟨Z1247,Z2647,Z1247,Z1247⟩⟩,⟨⟨Z343,Z1778,(R (R (R Z3226 u110 110) u125 125) u128 128),Z343⟩,⟨(R u109 Z648 109),Z2043,Z3787,(R u109 Z648 109)⟩,⟨(R Z965 u81 81),Z2255,(R (R Z4075 u32 32) u96 96),(R Z965 u81 81)⟩,⟨(R u82 Z1323 82),(R u117 Z2736 117),(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z1415 u32 32),(R (R Z2907 u119 119) u128 128),(R u65 Z126 65)⟩,⟨(R u65 Z450 65),(R u98 Z1837 98),Z3465,(R u65 Z450 65)⟩,⟨Z725,Z2093,Z3870,Z725⟩,⟨(R u18 Z1077 18),(R (R (R (R u109 Z2325 109) u110 110) u111 111) u125 125),(R u18 Z1077 18),(R u18 Z1077 18)⟩⟩,⟨⟨(R u1 Z207 1),(R u95 Z1484 95),(R Z2990 u50 50),(R u1 Z207 1)⟩,⟨Z531,(R u34 Z1916 34),Z3578,Z531⟩,⟨Z786,Z2170,Z3959,Z786⟩,⟨Z1185,(R (R (R (R Z2513 u17 17) u33 33) u50 50) u53 53),Z1185,Z1185⟩⟩,⟨⟨Z316,(R u127 (R u95 Z1598 95) 127),(R (R Z3118 u123 123) u128 128),Z316⟩,⟨Z598,Z2011,Z3719,Z598⟩,⟨(R u82 Z907 82),Z2229,Z4046,(R u82 Z907 82)⟩,⟨Z1267,Z2680,Z1267,Z1267⟩⟩,⟨⟨Z377,Z1782,Z3321,Z377⟩,⟨(R u109 Z653 109),Z2047,Z3823,(R u109 Z653 109)⟩,⟨(R u82 Z998 82),Z2259,Z4105,(R u82 Z998 82)⟩,⟨(R u82 Z1331 82),(R (R (R u117 Z2752 117) u119 119) u125 125),(R u82 Z1331 82),(R u82 Z1331 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z1366 u31 31) u59 59),(R u117 Z2787 117),(R u65 Z24 65)⟩,⟨Z404,(R Z1794 u97 97),Z3333,Z404⟩,⟨(R u109 Z663 109),Z2055,Z3831,(R u109 Z663 109)⟩,⟨(R u82 Z1010 82),Z2267,Z4118,(R u82 Z1010 82)⟩⟩,⟨⟨Z139,Z1440,(R u61 Z2931 61),Z139⟩,⟨Z497,Z1852,Z3495,Z497⟩,⟨(R (R Z750 u31 31) u47 47),Z2106,Z3906,(R (R Z750 u31 31) u47 47)⟩,⟨(R u82 Z1113 82),Z2345,(R u82 Z1113 82),(R u82 Z1113 82)⟩⟩,⟨⟨(R u65 Z238 65),Z1533,Z2998,(R u65 Z238 65)⟩,⟨Z546,(R u98 Z1944 98),Z3632,Z546⟩,⟨Z807,(R (R Z2196 u47 47) u59 59),Z3970,Z807⟩,⟨Z1218,(R (R Z2616 u55 55) u59 59),Z1218,Z1218⟩⟩,⟨⟨Z330,(R u98 Z1735 98),(R u63 (R u61 Z3128 61) 63),Z330⟩,⟨Z616,Z2020,Z3758,Z616⟩,⟨Z935,Z2240,Z4061,Z935⟩,⟨(R Z1285 u81 81),Z2691,(R Z1285 u81 81),(R Z1285 u81 81)⟩⟩⟩,⟨⟨⟨Z88,(R Z1391 u123 123),(R Z2805 u114 114),Z88⟩,⟨(R u1 Z423 1),(R u34 Z1812 34),Z3357,(R u1 Z423 1)⟩,⟨Z703,Z2059,Z3858,Z703⟩,⟨Z1023,Z2271,Z4139,Z1023⟩⟩,⟨⟨Z176,(R u61 Z1466 61),(R (R Z2960 u123 123) u125 125),Z176⟩,⟨Z512,(R u117 (R u109 Z1886 109) 117),Z3542,Z512⟩,⟨(R Z772 u111 111),(R u34 Z2122 34),Z3919,(R Z772 u111 111)⟩,⟨Z1129,(R (R Z2460 u47 47) u64 64),Z1129,Z1129⟩⟩,⟨⟨Z288,Z1545,(R Z3015 u114 114),Z288⟩,⟨Z556,(R (R Z1982 u47 47) u55 55),Z3683,Z556⟩,⟨Z816,(R (R Z2217 u111 111) u123 123),Z3980,Z816⟩,⟨(R Z1230 u96 96),(R (R Z2642 u119 119) u123 123),(R Z1230 u96 96),(R Z1230 u96 96)⟩⟩,⟨⟨Z336,Z1746,Z3221,Z336⟩,⟨Z630,Z2040,Z3764,Z630⟩,⟨Z962,Z2252,(R (R Z4068 u32 32) u96 96),Z962⟩,⟨(R u82 Z1316 82),(R Z2697 u114 114),(R u82 Z1316 82),(R u82 Z1316 82)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1402,(R (R Z2884 u55 55) u64 64),(R u65 Z115 65)⟩,⟨(R u65 Z446 65),(R u98 Z1828 98),Z3460,(R u65 Z446 65)⟩,⟨(R Z720 u110 110),Z2068,Z3864,(R Z720 u110 110)⟩,⟨(R u117 Z1065 117),Z2275,Z4164,(R u117 Z1065 117)⟩⟩,⟨⟨(R Z190 u66 66),(R u95 Z1476 95),Z2965,(R Z190 u66 66)⟩,⟨Z522,(R u117 (R u109 Z1898 109) 117),Z3572,Z522⟩,⟨Z781,(R u98 Z2151 98),Z3931,Z781⟩,⟨(R u95 Z1157 95),(R (R (R Z2485 u110 110) u111 111) u128 128),(R u95 Z1157 95),(R u95 Z1157 95)⟩⟩,⟨⟨Z309,(R u127 (R u95 Z1594 95) 127),(R (R Z3093 u59 59) u64 64),Z309⟩,⟨Z565,(R (R Z2008 u111 111) u119 119),Z3697,Z565⟩,⟨(R Z827 u96 96),Z2223,Z4038,(R Z827 u96 96)⟩,⟨Z1248,Z2652,Z1248,Z1248⟩⟩,⟨⟨Z344,Z1779,(R (R (R Z3227 u110 110) u125 125) u128 128),Z344⟩,⟨Z650,Z2044,Z3789,Z650⟩,⟨(R Z966 u81 81),Z2256,(R (R Z4076 u32 32) u96 96),(R Z966 u81 81)⟩,⟨(R u82 Z1325 82),(R (R (R u117 Z2747 117) u119 119) u125 125),(R u82 Z1325 82),(R u82 Z1325 82)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1423,(R (R Z2909 u119 119) u128 128),(R u65 Z127 65)⟩,⟨(R u65 Z452 65),(R u98 Z1838 98),Z3467,(R u65 Z452 65)⟩,⟨Z735,Z2094,Z3881,Z735⟩,⟨(R u18 Z1082 18),(R (R (R (R u109 Z2326 109) u110 110) u111 111) u125 125),(R u18 Z1082 18),(R u18 Z1082 18)⟩⟩,⟨⟨(R u65 Z231 65),(R u95 Z1485 95),Z2992,(R u65 Z231 65)⟩,⟨Z541,(R u98 Z1932 98),Z3579,Z541⟩,⟨Z788,Z2185,Z3964,Z788⟩,⟨Z1186,(R u117 Z2525 117),Z1186,Z1186⟩⟩,⟨⟨Z317,(R u127 (R u95 Z1599 95) 127),(R (R Z3119 u123 123) u128 128),Z317⟩,⟨Z612,Z2013,Z3721,Z612⟩,⟨(R u82 Z910 82),Z2230,Z4048,(R u82 Z910 82)⟩,⟨Z1268,Z2681,Z1268,Z1268⟩⟩,⟨⟨Z378,Z1789,Z3324,Z378⟩,⟨(R u109 Z654 109),Z2051,Z3826,(R u109 Z654 109)⟩,⟨(R u82 Z999 82),Z2261,Z4110,(R u82 Z999 82)⟩,⟨(R u82 Z1332 82),Z2753,(R u82 Z1332 82),(R u82 Z1332 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z1367 u31 31) u59 59),(R u117 Z2788 117),(R u65 Z25 65)⟩,⟨Z406,(R Z1795 u97 97),Z3335,Z406⟩,⟨(R u109 Z664 109),Z2056,Z3832,(R u109 Z664 109)⟩,⟨(R u82 Z1011 82),Z2268,Z4122,(R u82 Z1011 82)⟩⟩,⟨⟨(R Z165 u2 2),(R Z1441 u96 96),Z2932,(R Z165 u2 2)⟩,⟨Z498,(R (R (R Z1877 u33 33) u45 45) u53 53),Z3496,Z498⟩,⟨Z752,(R u109 Z2109 109),Z3909,Z752⟩,⟨(R u82 Z1114 82),Z2435,(R u82 Z1114 82),(R u82 Z1114 82)⟩⟩,⟨⟨(R u65 Z239 65),Z1534,Z3003,(R u65 Z239 65)⟩,⟨Z547,(R u98 Z1950 98),Z3641,Z547⟩,⟨Z808,Z2198,Z3972,Z808⟩,⟨Z1224,(R (R Z2619 u55 55) u59 59),Z1224,Z1224⟩⟩,⟨⟨Z331,(R u98 Z1736 98),(R u63 (R u61 Z3137 61) 63),Z331⟩,⟨Z617,Z2021,Z3760,Z617⟩,⟨Z950,Z2241,Z4062,Z950⟩,⟨(R u18 Z1290 18),Z2692,(R u18 Z1290 18),(R u18 Z1290 18)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z1394,Z2878,(R u1 Z91 1)⟩,⟨(R u1 Z426 1),(R u34 Z1814 34),Z3395,(R u1 Z426 1)⟩,⟨Z705,Z2060,Z3860,Z705⟩,⟨(R (R Z1048 u17 17) u53 53),Z2272,Z4154,(R (R Z1048 u17 17) u53 53)⟩⟩,⟨⟨Z184,(R u61 Z1467 61),(R (R Z2961 u123 123) u125 125),Z184⟩,⟨Z513,(R u117 (R u109 Z1892 109) 117),Z3543,Z513⟩,⟨Z777,(R u34 Z2125 34),Z3923,Z777⟩,⟨(R (R Z1153 u31 31) u55 55),(R (R (R Z2482 u110 110) u111 111) u128 128),(R (R Z1153 u31 31) u55 55),(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨(R Z298 u66 66),Z1546,(R Z3017 u114 114),(R Z298 u66 66)⟩,⟨Z558,(R (R Z1983 u47 47) u55 55),Z3684,Z558⟩,⟨Z818,(R (R Z2219 u111 111) u123 123),(R (R Z4019 u32 32) u96 96),Z818⟩,⟨Z1235,(R (R Z2645 u119 119) u123 123),Z1235,Z1235⟩⟩,⟨⟨Z340,Z1763,(R (R (R Z3224 u110 110) u125 125) u128 128),Z340⟩,⟨Z632,Z2041,Z3774,Z632⟩,⟨Z963,Z2253,(R (R Z4070 u32 32) u96 96),Z963⟩,⟨(R u82 Z1319 82),(R Z2699 u114 114),(R u82 Z1319 82),(R u82 Z1319 82)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1403,Z2897,(R u65 Z118 65)⟩,⟨(R u65 Z447 65),(R u98 Z1829 98),Z3463,(R u65 Z447 65)⟩,⟨(R Z721 u110 110),(R (R Z2089 u33 33) u45 45),Z3866,(R Z721 u110 110)⟩,⟨(R u117 Z1069 117),(R u109 Z2320 109),Z4166,(R u117 Z1069 117)⟩⟩,⟨⟨(R Z191 u66 66),Z1479,Z2966,(R Z191 u66 66)⟩,⟨Z528,(R u34 Z1910 34),Z3575,Z528⟩,⟨Z782,(R u98 Z2152 98),Z3938,Z782⟩,⟨Z1167,(R (R Z2486 u111 111) u128 128),Z1167,Z1167⟩⟩,⟨⟨Z310,(R u127 (R u95 Z1595 95) 127),(R (R Z3094 u59 59) u64 64),Z310⟩,⟨Z588,(R (R Z2009 u111 111) u119 119),Z3706,Z588⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2224,Z4039,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R Z1260 u17 17),Z2678,(R Z1260 u17 17),(R Z1260 u17 17)⟩⟩,⟨⟨Z345,Z1780,Z3317,Z345⟩,⟨(R u109 Z651 109),Z2045,Z3791,(R u109 Z651 109)⟩,⟨(R u18 Z981 18),Z2257,(R (R Z4077 u32 32) u96 96),(R u18 Z981 18)⟩,⟨(R u82 Z1328 82),(R (R (R u117 Z2748 117) u119 119) u125 125),(R u82 Z1328 82),(R u82 Z1328 82)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1428,(R (R Z2910 u119 119) u128 128),(R u65 Z128 65)⟩,⟨Z455,(R u98 Z1839 98),Z3489,Z455⟩,⟨(R (R Z747 u31 31) u47 47),(R u109 Z2096 109),Z3897,(R (R Z747 u31 31) u47 47)⟩,⟨(R u82 Z1103 82),(R (R (R u109 Z2328 109) u111 111) u125 125),(R u82 Z1103 82),(R u82 Z1103 82)⟩⟩,⟨⟨(R u65 Z232 65),(R u95 Z1487 95),Z2994,(R u65 Z232 65)⟩,⟨Z542,(R u98 Z1937 98),Z3582,Z542⟩,⟨Z790,(R (R Z2191 u47 47) u59 59),Z3965,Z790⟩,⟨Z1189,(R (R (R Z2538 u81 81) u97 97) u114 114),Z1189,Z1189⟩⟩,⟨⟨Z318,(R (R u95 Z1600 95) u96 96),(R (R Z3120 u123 123) u128 128),Z318⟩,⟨Z613,Z2014,Z3722,Z613⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2233,(R (R Z4050 u32 32) u96 96),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1277,Z2682,Z1277,Z1277⟩⟩,⟨⟨Z400,Z1790,Z3325,Z400⟩,⟨(R u109 Z657 109),Z2052,Z3828,(R u109 Z657 109)⟩,⟨(R u82 Z1000 82),Z2262,Z4112,(R u82 Z1000 82)⟩,⟨Z1341,(R u117 Z2781 117),Z1341,Z1341⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
