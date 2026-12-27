import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s2577857 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 35738222026781) (lf 545000433883349048) (lf 9518817198302440800262)) (node (lf 1269787) (lf 6241787981) (lf 86871619387416) (lf 1269787)) (node (lf 10773348927599370633250) (lf 972895731106496662) (lf 15704809578) (lf 10773348927599370633250)) (node (lf 97318524526737) (lf 8929260084949279064226) (lf 13825253454) (lf 97318524526737))) (node (node (lf 17043571204107) (lf 581699) (lf 1007735) (lf 17043571204107)) (node (lf 121506840682651) (lf 114363102478478) (lf 95667980976156) (lf 121506840682651)) (node (lf 1035923583082487970) (lf 119311441666201) (lf 12214337590) (lf 1035923583082487970)) (node (lf 4094107701) (lf 127008761233574) (lf 14630518874) (lf 4094107701))) (node (node (lf 7674638256168252850312) (lf 56630687883271) (lf 3178789) (lf 7674638256168252850312)) (node (lf 87971601793166) (lf 50033618231379) (lf 10603724830) (lf 87971601793166)) (node (lf 129204361732267) (lf 1810525) (lf 12483035194) (lf 129204361732267)) (node (lf 101167352037526) (lf 7584210991) (lf 1876080) (lf 101167352037526))) (node (node (lf 47830836371463) (lf 14564335817) (lf 3252619) (lf 47830836371463)) (node (lf 53330676293661) (lf 14295916693) (lf 12215148598) (lf 53330676293661)) (node (lf 4058562945784431853582) (lf 6376087639) (lf 16241279040) (lf 4058562945784431853582)) (node (lf 33539064422427) (lf 2007157) (lf 33539064422427) (lf 33539064422427)))) (node (node (node (lf 4764852231) (lf 4362592311) (lf 8255332443) (lf 4764852231)) (node (lf 50029859676187) (lf 13758980237) (lf 102264782405656) (lf 50029859676187)) (node (lf 1417385) (lf 1777753) (lf 983075) (lf 1417385)) (node (lf 32439284441139) (lf 1876195) (lf 13825343566) (lf 32439284441139))) (node (node (lf 43432789794827) (lf 1663171) (lf 974959) (lf 43432789794827)) (node (lf 8117414157133615890572) (lf 53331750412365) (lf 13087506460) (lf 8117414157133615890572)) (node (lf 11879653543) (lf 51133398212635) (lf 119858981978166) (lf 11879653543)) (node (lf 16443154581) (lf 1925227) (lf 128657491050586) (lf 16443154581))) (node (node (lf 5570224147) (lf 127008023060679) (lf 3350935) (lf 5570224147)) (node (lf 18144022470673) (lf 120410953392339) (lf 117658348077086) (lf 18144022470673)) (node (lf 1053944578930204834) (lf 53332555767837) (lf 12483166266) (lf 1053944578930204834)) (node (lf 35737953558569) (lf 7449927759) (lf 128658296356966) (lf 35737953558569))) (node (node (lf 118209782161559) (lf 50033081294923) (lf 85771570872336) (lf 118209782161559)) (node (lf 88521357631641) (lf 1761367) (lf 1597475) (lf 88521357631641)) (node (lf 96768768688270) (lf 6376054815) (lf 14630469699) (lf 96768768688270)) (node (lf 4501284810151336165402) (lf 8121147507) (lf 4501284810151336165402) (lf 4501284810151336165402)))) (node (node (node (lf 109962438312073) (lf 4228309039) (lf 8255135803) (lf 109962438312073)) (node (lf 50031738740763) (lf 61028331806795) (lf 117657945423896) (lf 50031738740763)) (node (lf 1026919682631073954) (lf 53332287348761) (lf 117659421818926) (lf 1026919682631073954)) (node (lf 92487031301390908245950482) (lf 1892455) (lf 14362083414) (lf 92487031301390908245950482))) (node (node (lf 43433863536647) (lf 1646787) (lf 778303) (lf 43433863536647)) (node (lf 3468267126628559306774) (lf 62127843434513) (lf 126454307012636) (lf 3468267126628559306774)) (node (lf 15637881001) (lf 4501428942933745811482) (lf 128655075131446) (lf 15637881001)) (node (lf 65424633159703) (lf 129758144512170) (lf 1876064) (lf 65424633159703))) (node (node (lf 1237015) (lf 1035945575462789314) (lf 3162439) (lf 1237015)) (node (lf 53328528793625) (lf 981902380739748034) (lf 15369224222) (lf 53328528793625)) (node (lf 11879686315) (lf 14832853149) (lf 14362001472) (lf 11879686315)) (node (lf 66524816023605) (lf 1990771) (lf 15704391786) (lf 66524816023605))) (node (node (lf 117659959230615) (lf 120410416455883) (lf 9664200720) (lf 117659959230615)) (node (lf 1335331) (lf 4353854988144777773126) (lf 13825761358) (lf 1335331)) (node (lf 35737416622125) (lf 436900847076180000) (lf 1876163) (lf 35737416622125)) (node (lf 102816351084699) (lf 7986896999) (lf 102816351084699) (lf 102816351084699)))) (node (node (node (lf 2885902347) (lf 292768064666533920) (lf 2007229) (lf 2885902347)) (node (lf 120409073901723) (lf 4058707078566841466894) (lf 10201464856) (lf 120409073901723)) (node (lf 127005338443943) (lf 66526963769417) (lf 128654538260526) (lf 127005338443943)) (node (lf 837769598330101922) (lf 4353927053985891008550) (lf 128657222615126) (lf 837769598330101922))) (node (node (lf 113811198713999) (lf 1745101) (lf 3227907) (lf 113811198713999)) (node (lf 88521357615255) (lf 114912858316945) (lf 10603487262) (lf 88521357615255)) (node (lf 32438747488267) (lf 120960977617050) (lf 13087752250) (lf 32438747488267)) (node (lf 4353710854812276670486) (lf 15906726061) (lf 983136) (lf 4353710854812276670486))) (node (node (lf 30238650327059) (lf 14027399367) (lf 3342675) (lf 30238650327059)) (node (lf 35736342732825) (lf 7852499029) (lf 133051511095326) (lf 35736342732825)) (node (lf 1433647) (lf 6510338139) (lf 1876032) (lf 1433647)) (node (lf 101717107875993) (lf 134156727894226) (lf 101717107875993) (lf 101717107875993))) (node (node (lf 119309428072601) (lf 981897982156300482) (lf 9664462864) (lf 119309428072601)) (node (lf 1368227) (lf 119311441748167) (lf 1335392) (lf 1368227)) (node (lf 62126769446957) (lf 63229100089443) (lf 16241942642) (lf 62126769446957)) (node (lf 102816283967642) (lf 7986798647) (lf 102816283967642) (lf 102816283967642))))) (node (node (node (node (lf 1589410) (lf 35738221977629) (lf 545000433883217976) (lf 1589410)) (node (lf 17044376608787) (lf 14027432139) (lf 10939990040) (lf 17044376608787)) (node (lf 1384611) (lf 118761685926038) (lf 917539) (lf 1384611)) (node (lf 97318524493969) (lf 8929278099347788546210) (lf 15369617486) (lf 97318524493969))) (node (node (lf 25840603766799) (lf 680003) (lf 1007727) (lf 25840603766799)) (node (lf 121506572230805) (lf 114363102445710) (lf 100066027552796) (lf 121506572230805)) (node (lf 1035927981128999074) (lf 119311240331416) (lf 13087719478) (lf 1035927981128999074)) (node (lf 12416622771) (lf 1908841) (lf 14630559834) (lf 12416622771))) (node (node (lf 7674638256168252833928) (lf 98531217785703672605851654) (lf 3326245) (lf 7674638256168252833928)) (node (lf 87971601760398) (lf 63228026216531) (lf 10603749406) (lf 87971601760398)) (node (lf 129205167055019) (lf 53332555817045) (lf 12483076154) (lf 129205167055019)) (node (lf 100617260679318) (lf 7449960551) (lf 16241279077) (lf 100617260679318))) (node (node (lf 47832447049751) (lf 15638143177) (lf 3187075) (lf 47832447049751)) (node (lf 53328528744465) (lf 14832836821) (lf 12482723875) (lf 53328528744465)) (node (lf 4058562945784431820814) (lf 6376087631) (lf 983104) (lf 4058562945784431820814)) (node (lf 67624059232299) (lf 16443662549) (lf 67624059232299) (lf 67624059232299)))) (node (node (node (lf 2617434119) (lf 4362592303) (lf 8255332411) (lf 2617434119)) (node (lf 50031738724379) (lf 14832771277) (lf 10201071640) (lf 50031738724379)) (node (lf 1482921) (lf 53332287348821) (lf 1335416) (lf 1482921)) (node (lf 63225610018867) (lf 1908965) (lf 133054732320846) (lf 63225610018867))) (node (node (lf 43433863536651) (lf 1728707) (lf 974943) (lf 43433863536651)) (node (lf 1302559) (lf 53331750412361) (lf 113260167282716) (lf 1302559)) (node (lf 12416524455) (lf 50033349713947) (lf 12214599734) (lf 12416524455)) (node (lf 1499191) (lf 4501501008774590709802) (lf 14630649946) (lf 1499191))) (node (node (lf 3422773267) (lf 127008023109831) (lf 3178821) (lf 3422773267)) (node (lf 35736342749213) (lf 133605092925651) (lf 119857371365406) (lf 35736342749213)) (node (lf 3288703019) (lf 53332555702301) (lf 12483231802) (lf 3288703019)) (node (lf 35737953558553) (lf 7449927727) (lf 15435956326) (lf 35737953558553))) (node (node (lf 118209782210711) (lf 58829979639883) (lf 86871082516496) (lf 118209782210711)) (node (lf 88521357631633) (lf 48934106587159) (lf 1335363) (lf 88521357631633)) (node (lf 96768768655502) (lf 6375989279) (lf 14631329882) (lf 96768768655502)) (node (lf 4501284809600976371738) (lf 8121147495) (lf 4501284809600976371738) (lf 4501284809600976371738)))) (node (node (node (lf 1812062219) (lf 4228309023) (lf 13946292525157864652858) (lf 1812062219)) (node (lf 102815008792731) (lf 44535523106831) (lf 119856968712216) (lf 102815008792731)) (node (lf 1368103) (lf 66526426882073) (lf 119858445107246) (lf 1368103)) (node (lf 92487031319405306755432466) (lf 4353927054535982596166) (lf 14362124374) (lf 92487031319405306755432466))) (node (node (lf 43433863667727) (lf 1745091) (lf 549504033107984446) (lf 43433863667727)) (node (lf 3468267126628559306766) (lf 62128917192777) (lf 128653330300956) (lf 3468267126628559306766)) (node (lf 15637749897) (lf 4501428942383386017818) (lf 12214730806) (lf 15637749897)) (node (lf 4353710855362368127014) (lf 129758144315562) (lf 15435874400) (lf 4353710855362368127014))) (node (node (lf 30238650343447) (lf 5436416071) (lf 3342663) (lf 30238650343447)) (node (lf 35736342749201) (lf 1089988771796639938) (lf 126454441230366) (lf 35736342749201)) (node (lf 12684992683) (lf 14832803997) (lf 14630469696) (lf 12684992683)) (node (lf 66524816023593) (lf 4501537042520553046098) (lf 15704457322) (lf 66524816023593))) (node (node (lf 117659959279767) (lf 129206509478091) (lf 13087408144) (lf 117659959279767)) (node (lf 352291) (lf 4353854988144777773078) (lf 14362632278) (lf 352291)) (node (lf 35737416622121) (lf 436900847076114464) (lf 15436636262) (lf 35737416622121)) (node (lf 103366643826858) (lf 7986896983) (lf 103366643826858) (lf 103366643826858)))) (node (node (node (lf 112710479126669) (lf 292768064666468384) (lf 1941725) (lf 112710479126669)) (node (lf 102265185861787) (lf 4058707078016750108686) (lf 10201530392) (lf 102265185861787)) (node (lf 127005875314855) (lf 53332287234073) (lf 11677859886) (lf 127005875314855)) (node (lf 1089971177462849698) (lf 127558852821190) (lf 14362214486) (lf 1089971177462849698))) (node (node (lf 113811198828687) (lf 1026937276964864194) (lf 3293443) (lf 113811198828687)) (node (lf 88521357582479) (lf 114912858284177) (lf 10940039198) (lf 88521357582479)) (node (lf 58827831894059) (lf 120960977551514) (lf 113262180548666) (lf 58827831894059)) (node (lf 101717107957927) (lf 7584211051) (lf 15436914790) (lf 101717107957927))) (node (node (lf 47830836371475) (lf 14564270279) (lf 3318163) (lf 47830836371475)) (node (lf 53328528777241) (lf 14564368595) (lf 10604183582) (lf 53328528777241)) (node (lf 26941189316623) (lf 6510338135) (lf 15435874368) (lf 26941189316623)) (node (lf 101717040857256) (lf 134156727894194) (lf 101717040857256) (lf 101717040857256))) (node (node (lf 7969714099905612644488) (lf 1053955576194228418) (lf 126453501706256) (lf 7969714099905612644488)) (node (lf 1400995) (lf 119311441649815) (lf 1335397) (lf 1400995)) (node (lf 35737416572945) (lf 106994141370980030466244642) (lf 1597560) (lf 35737416572945)) (node (lf 1548349) (lf 7986667575) (lf 1548349) (lf 1548349))))) (node (node (node (node (lf 1543626759) (lf 12685107357) (lf 545000433077911608) (lf 1543626759)) (node (lf 17044376608779) (lf 14832738507) (lf 95667712540696) (lf 17044376608779)) (node (lf 1417379) (lf 118761685827734) (lf 1335408) (lf 1417379)) (node (lf 97318457409704) (lf 827491) (lf 126457662455886) (lf 97318457409704))) (node (node (lf 43432789811215) (lf 811075) (lf 1007711) (lf 43432789811215)) (node (lf 121506572181645) (lf 113813011087502) (lf 102265050841116) (lf 121506572181645)) (node (lf 3825541159) (lf 1794139) (lf 113261912113206) (lf 3825541159)) (node (lf 12685058227) (lf 66528037642343) (lf 15369715802) (lf 12685058227))) (node (node (lf 1812127763) (lf 118211393167559) (lf 3162411) (lf 1812127763)) (node (lf 87421510402190) (lf 50033618214931) (lf 13087522846) (lf 87421510402190)) (node (lf 837765199746654370) (lf 53332555817037) (lf 126456320278586) (lf 837765199746654370)) (node (lf 1515577) (lf 7449960527) (lf 983141) (lf 1515577))) (node (node (lf 100615985504407) (lf 15638012041) (lf 3219847) (lf 100615985504407)) (node (lf 53330676293657) (lf 16443449557) (lf 12483584058) (lf 53330676293657)) (node (lf 4058562945234340462606) (lf 6376087583) (lf 13826023502) (lf 4058562945234340462606)) (node (lf 67624059232283) (lf 16443662517) (lf 67624059232283) (lf 67624059232283)))) (node (node (node (lf 4764917767) (lf 4362592287) (lf 8255266907) (lf 4764917767)) (node (lf 50029859659795) (lf 15906611405) (lf 13087473688) (lf 50029859659795)) (node (lf 1482925) (lf 53332287348809) (lf 13087653934) (lf 1482925)) (node (lf 32439284424723) (lf 1941733) (lf 13825409102) (lf 32439284424723))) (node (node (lf 25840603750407) (lf 1859779) (lf 974911) (lf 25840603750407)) (node (lf 18144022421519) (lf 62128917192783) (lf 119857237147676) (lf 18144022421519)) (node (lf 15637749927) (lf 4501428942933745877066) (lf 12214640694) (lf 15637749927)) (node (lf 65424767508519) (lf 130307900334251) (lf 14630715482) (lf 65424767508519))) (node (node (lf 117108525703317) (lf 963883583378350274) (lf 3195205) (lf 117108525703317)) (node (lf 53328528793629) (lf 133605361361107) (lf 10603986974) (lf 53328528793629)) (node (lf 4094009387) (lf 14832853205) (lf 1597504) (lf 4094009387)) (node (lf 66524816023607) (lf 7449731119) (lf 133056342933606) (lf 66524816023607))) (node (node (lf 100066162573463) (lf 50033081278475) (lf 10939924496) (lf 100066162573463)) (node (lf 88521357598865) (lf 65426915254295) (lf 1597603) (lf 88521357598865)) (node (lf 96218677297294) (lf 53332287299617) (lf 1597536) (lf 96218677297294)) (node (lf 103916399648939) (lf 8121147479) (lf 103916399648939) (lf 103916399648939)))) (node (node (node (lf 2885804043) (lf 4228243487) (lf 2007277) (lf 2885804043)) (node (lf 120407194837147) (lf 4058707078566841499718) (lf 10201333784) (lf 120407194837147)) (node (lf 56628540203047) (lf 66526963769429) (lf 11677728814) (lf 56628540203047)) (node (lf 133602945179827) (lf 4353927054535982596134) (lf 15369683030) (lf 133602945179827))) (node (node (lf 96217938927759) (lf 1679561) (lf 3162371) (lf 96217938927759)) (node (lf 3468267126628559273998) (lf 62128917192721) (lf 10469900316) (lf 3468267126628559273998)) (node (lf 1400875) (lf 120410684874907) (lf 12214796342) (lf 1400875)) (node (lf 4353710855362368126998) (lf 129207784521898) (lf 15704342624) (lf 4353710855362368126998))) (node (node (lf 47830836387863) (lf 5973286983) (lf 3211601) (lf 47830836387863)) (node (lf 53328528793617) (lf 1089990970819895490) (lf 128653464518686) (lf 53328528793617)) (node (lf 15906218155) (lf 14832738461) (lf 786496) (lf 15906218155)) (node (lf 66524816023577) (lf 4501537041969656250418) (lf 983152) (lf 66524816023577))) (node (node (lf 1253401) (lf 129207314784459) (lf 113259361976336) (lf 1253401)) (node (lf 417827) (lf 4353854988144777674774) (lf 14631067738) (lf 417827)) (node (lf 35737416622097) (lf 436900846807679008) (lf 15705071722) (lf 35737416622097)) (node (lf 103366643826842) (lf 7986896951) (lf 103366643826842) (lf 103366643826842)))) (node (node (node (lf 112161730035853) (lf 292768064398032928) (lf 16443613405) (lf 112161730035853)) (node (lf 119857371906203) (lf 114912858300559) (lf 86871887822876) (lf 119857371906203)) (node (lf 127005875364007) (lf 66526963769369) (lf 11677925422) (lf 127005875364007)) (node (lf 1089973376486105250) (lf 127558852821158) (lf 133055269191766) (lf 1089973376486105250))) (node (node (lf 95668115996815) (lf 1630279) (lf 3326211) (lf 95668115996815)) (node (lf 87421577519247) (lf 114912656949392) (lf 100066161770526) (lf 87421577519247)) (node (lf 90068884532266470469812234) (lf 990912328639266970) (lf 117660227125306) (lf 90068884532266470469812234)) (node (lf 101167352135846) (lf 7584211047) (lf 15705350250) (lf 101167352135846))) (node (node (lf 47832446984211) (lf 15638012103) (lf 3228003) (lf 47832446984211)) (node (lf 35736342732817) (lf 14832804051) (lf 11678277678) (lf 35736342732817)) (node (lf 61026184060943) (lf 6510338127) (lf 15704342592) (lf 61026184060943)) (node (lf 101716906541208) (lf 134156727763122) (lf 101716906541208) (lf 101716906541208))) (node (node (lf 7969822190145161576584) (lf 1053962173263995074) (lf 9664593936) (lf 7969822190145161576584)) (node (lf 1466531) (lf 118211661586583) (lf 1876131) (lf 1466531)) (node (lf 62126769446953) (lf 133606435250403) (lf 119860592590926) (lf 62126769446953)) (node (lf 35738222026805) (lf 66528440164409) (lf 35738222026805) (lf 35738222026805))))) (node (node (node (node (lf 2617368583) (lf 4362592315) (lf 8255332459) (lf 2617368583)) (node (lf 32437673631771) (lf 15906480331) (lf 100065759117336) (lf 32437673631771)) (node (lf 1482915) (lf 118211594469526) (lf 16241680498) (lf 1482915)) (node (lf 1466419) (lf 958565) (lf 128656685744206) (lf 1466419))) (node (node (lf 25840603750411) (lf 1630403) (lf 1007679) (lf 25840603750411)) (node (lf 8117414157133615939732) (lf 1712209) (lf 10469507100) (lf 8117414157133615939732)) (node (lf 3825606697) (lf 51133398278171) (lf 117659958689846) (lf 3825606697)) (node (lf 16443154611) (lf 128108407095464) (lf 126458467762266) (lf 16443154611))) (node (node (lf 3422740499) (lf 127007486189767) (lf 3309875) (lf 3422740499)) (node (lf 1318945) (lf 102158438002440724053245970) (lf 113260301500446) (lf 1318945)) (node (lf 1053937981860438178) (lf 53332555816989) (lf 128655343566906) (lf 1053937981860438178)) (node (lf 35737953558581) (lf 7449960495) (lf 1876088) (lf 35737953558581))) (node (node (lf 118208171548823) (lf 1663051) (lf 3244411) (lf 118208171548823)) (node (lf 53330676293649) (lf 14832803989) (lf 1335360) (lf 53330676293649)) (node (lf 96768768688294) (lf 6376054863) (lf 14362894422) (lf 96768768688294)) (node (lf 4501284810151336230938) (lf 1103514964915290292) (lf 4501284810151336230938) (lf 4501284810151336230938)))) (node (node (node (lf 110511187435657) (lf 4228341791) (lf 8255266875) (lf 110511187435657)) (node (lf 50029859659787) (lf 1695823) (lf 113259898847256) (lf 50029859659787)) (node (lf 1876149) (lf 66526963769431) (lf 113261375242286) (lf 1876149)) (node (lf 63225878470707) (lf 2007269) (lf 119861129461846) (lf 63225878470707))) (node (node (lf 43432789794823) (lf 11953940565911115726914) (lf 909375) (lf 43432789794823)) (node (lf 17044242358287) (lf 53331750412305) (lf 10469769244) (lf 17044242358287)) (node (lf 12416589993) (lf 4501428942933745877018) (lf 126456051843126) (lf 12416589993)) (node (lf 65424767508503) (lf 129758144512202) (lf 827488) (lf 65424767508503))) (node (node (lf 116560313417877) (lf 1035941177416278210) (lf 3342661) (lf 116560313417877)) (node (lf 35736342749209) (lf 133605361377491) (lf 10604027934) (lf 35736342749209)) (node (lf 4094042157) (lf 14832853197) (lf 13825065024) (lf 4094042157)) (node (lf 66524279136281) (lf 62129856716849) (lf 15436021862) (lf 66524279136281))) (node (node (lf 117658348617879) (lf 58829979607051) (lf 95667175669776) (lf 117658348617879)) (node (lf 88521223381137) (lf 47834326425623) (lf 13825064995) (lf 88521223381137)) (node (lf 1450033) (lf 436900847076180048) (lf 1597541) (lf 1450033)) (node (lf 103916399648923) (lf 8121147447) (lf 103916399648923) (lf 103916399648923)))) (node (node (node (lf 5033287691) (lf 292768064666533936) (lf 2007261) (lf 5033287691)) (node (lf 120409073885339) (lf 4058707078566841499662) (lf 128653061865496) (lf 120409073885339)) (node (lf 100617059377319) (lf 53332287332377) (lf 126455514972206) (lf 100617059377319)) (node (lf 133603213631667) (lf 4353927054535982366758) (lf 126458199326806) (lf 133603213631667))) (node (node (lf 113810124972175) (lf 1745097) (lf 3187075) (lf 113810124972175)) (node (lf 3468267126078467915790) (lf 101553901283135817486237712) (lf 10469965852) (lf 3468267126078467915790)) (node (lf 58827831877675) (lf 120960977617098) (lf 12482773050) (lf 58827831877675)) (node (lf 4353710855362368028694) (lf 15906726093) (lf 917600) (lf 4353710855362368028694))) (node (node (lf 47832447000599) (lf 5973352521) (lf 3162451) (lf 47832447000599)) (node (lf 53330676293663) (lf 1089990970954113218) (lf 10604118046) (lf 53330676293663)) (node (lf 12685025453) (lf 995415378645057692) (lf 827456) (lf 12685025453)) (node (lf 101717107974297) (lf 133605898215603) (lf 16241328242) (lf 101717107974297))) (node (node (lf 119307280507029) (lf 129207314800843) (lf 119856431841296) (lf 119307280507029)) (node (lf 811043) (lf 4353854987594686316566) (lf 786467) (lf 811043)) (node (lf 62126769446959) (lf 1859683) (lf 1597552) (lf 62126769446959)) (node (lf 103366643761306) (lf 7986798679) (lf 103366643761306) (lf 103366643761306)))) (node (node (node (lf 1171471) (lf 1597507) (lf 134156258083004) (lf 1171471)) (node (lf 119859250970779) (lf 114363102478534) (lf 10940022812) (lf 119859250970779)) (node (lf 819750800968704162) (lf 119311441764505) (lf 102266795671606) (lf 819750800968704162)) (node (lf 3825639475) (lf 127558852591782) (lf 14362280022) (lf 3825639475))) (node (node (lf 7674638247921714299016) (lf 56630687948871) (lf 3350935) (lf 7674638247921714299016)) (node (lf 87971601793174) (lf 1728595) (lf 102265185058846) (lf 87971601793174)) (node (lf 102816082665643) (lf 120410617757850) (lf 119859250413626) (lf 102816082665643)) (node (lf 101167352135830) (lf 7584211023) (lf 917605) (lf 101167352135830))) (node (node (lf 30238650327047) (lf 13490512009) (lf 3342691) (lf 30238650327047)) (node (lf 53328528777233) (lf 16443416787) (lf 12214255651) (lf 53328528777233)) (node (lf 4058562945784431853606) (lf 6510338079) (lf 917568) (lf 4058562945784431853606)) (node (lf 1531963) (lf 133605831098546) (lf 1531963) (lf 1531963))) (node (node (lf 7969822190145161560200) (lf 5436448843) (lf 85772107743256) (lf 7969822190145161560200)) (node (lf 1859747) (lf 118761685926086) (lf 15436374118) (lf 1859747)) (node (lf 62126769446929) (lf 8634112179769926238370) (lf 13825212494) (lf 62126769446929)) (node (lf 35738222026797) (lf 545000433883349080) (lf 35738222026797) (lf 35738222026797))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xa522ecc2cf05fd 0x176e15683bf06ba 0x17761de83bf0b09 0xa822efc2610475) (w 0x96415045e1854e 0x139c00145e3854a 0xf0428b44e78a9a 0xf2c28d45178b96)) (q (w 0x87228bc517077a 0x4541cc417582ea 0x16cc1d285b88733 0x83404880b08bcb) (w 0x136c2a5835901ae 0xc7424c45e78b5a 0xa822f4c5d50b6e 0x2442a045eb8572))) (q (q (w 0x17be1be839a8bdb 0xffa2f8c3210475 0x2d21ffc3a507d6 0x4ac0df45f3841a) (w 0x3ec07f83b08257 0xfac1de84328beb 0x10542fa80028bef 0x17e613b83368beb)) (q (w 0x17ee114822d075d 0xe9a2fac4150bea 0xb3c19b45fd825a 0x180614185de8bff) (w 0x140400146038546 0x17d62fa85018aea 0x181615c82bb0475 0x57a303c14302d9)))) (q (q (q (w 0x65c0f94609822a 0x18360bb821c8c17 0x100a307c2010969 0x1440df4611861e) (w 0x1034207853e8c27 0xfac1f685968c2b 0xeec1e185ca8c2f 0x173c1fb859e8c33)) (q (w 0x244059461b8c2e 0x14d230fc0d70c3b 0x149a310c3ed07f6 0x188e310859f07de) (w 0x14ba301c6030549 0x173a312c3eb07de 0x1896312853507f2 0x189e06b80d308f1))) (q (q (w 0x152c314c30f06e9 0xa315c53d0a82 0x1ac062462d81fa 0x18c60bb815e8c5f) (w 0x18ce12c82610609 0xfac31ac3a50809 0x18e608e839c8c6f 0x18ee2b384f30005)) (q (w 0x138629184e10005 0x18f6033832100f5 0xa31fc2070435 0xa272c53909ca) (w 0x25c27ac56b09ea 0x15b4001464189ca 0x92c14f464389f2 0x17c618f85f08c8b))))) (q (q (q (q (w 0x191e321835b0c75 0x13f4001464980ce 0x8a4115833689fb 0x16341f785248c97) (w 0x15441fd85208c9b 0x194608e81c28c9f 0x14d2329c34f0475 0x19562958527061e)) (q (w 0x14ac2aa81cd0b71 0x16441f685b88caf 0x165427981108cb3 0x1656225822e89e7) (w 0x196e29e83ed0a95 0x10fe080843f0885 0x110e321835909e9 0x14f232ec0990189))) (q (q (w 0x70a32fc54106b6 0x13d2330c0f901fa 0x8ac18346638132 0x8242704665844e) (w 0xec062466789ce 0x158c1f485608cd3 0x14841f785628ac3 0x14ac1f785b88cd7)) (q (w 0x19be1be83b08cdb 0x16a2128c22704a1 0x185630a85470822 0x19c62b983bd0aed) (w 0x12c21cfc11d073d 0xe82339c5450402 0xa33ac227045a 0xa26ec4dd0a1a)))) (q (q (q (w 0x19de33286618cc2 0x13e17380a3009d 0x28e2b284f10005 0xb9e27c835f0975) (w 0x13c61c4838f07b1 0x48227cc21502c5 0xef42e8412181f2 0x21c25846798786)) (q (w 0xaf233dc54509a6 0xa8c15282610506 0x17441e3851a857b 0xf041dd85188a37) (w 0xc3c28e45198a36 0x10c40ba45118a22 0x146e0c781e682eb 0x19f603380e9017d))) (q (q (w 0x426084810d03b5 0x436113822b0601 0x5920edc2a70545 0x118c21a43018276) (w 0x40400084410cff 0x10dc21a80008d03 0x10de12c8250886b 0xa82341c1cf036d)) (q (w 0x52221bc2a5086e 0x7ec10c414982a2 0x1a1e08981b68d0b 0x1a260e581cd0935) (w 0x1a2e2a5813b0a39 0xe020b2c11502c9 0x58a1c0c0ff0712 0x73410e468d822a)))))) (q (q (q (q (q (w 0x1a460e684c08d1f 0x1a4e2a681cd0af5 0xcdc1a6c34d0ca5 0x190c1af84c4866f) (w 0x6d2173c2e70006 0x5a2329c1cf00a6 0x5a20abc15302ae 0xd7405146958252)) (q (w 0x7ec10d46978c86 0x8a4115833e8d33 0x112c23184568d37 0x1a762bd800288af) (w 0x7d234fc03b09b9 0xf8420046858d0a 0x1a860e785628803 0x482351c2cf067d))) (q (q (w 0x92c15241218256 0x1a96171823a8257 0xce2353c25b0605 0xec15246a9850a) (w 0x123424180028d57 0x433f844a8907 0x634340444b845e 0x40c00141898312)) (q (w 0x19fe0cb81c28207 0x45421584310371 0xdfe1c4837e8857 0xc0a356c2b506e9) (w 0x9d419d46af859e 0x109c10c434f869e 0x1ace13b829e8d63 0x2c2353c6a7060d)))) (q (q (q (w 0x1aa419f46b5884a 0x1ade0cb83de8d53 0x1ae61df82ad052d 0x2c2008c25f0021) (w 0xcc235dc091041e 0xb0422546bd8122 0x22419842c1858a 0xeaa162c40d04d6)) (q (w 0x94059444b84d6 0x83c04380b08d7f 0xe9418e84048d83 0x1b1612583068d87) (w 0x10ca34ac69502d9 0xedc1d746c787d6 0x1b2e07680c28d93 0x65c1ed46cd806e))) (q (q (w 0x1b4604a80c08d9f 0xbd2369c18707b9 0xf8436946d580ae 0x1b5e04480b08da7) (w 0x2c236cc06305e9 0xdc236dc21300c6 0xd041b846dd863a 0x1b8611f82f48dbf)) (q (w 0xe4a227c44f045d 0xdc21c9c3c9074a 0x3841b846e381ca 0x1b9e12782fe8dcb) (w 0xcba374c2ad06dd 0x46c1ce46eb8122 0xe6c2fe83a08ddb 0x7ae04881ea8bfb))))) (q (q (q (q (w 0xbfc18380690645 0x1bc606c82188ddf 0x176a22bc457045d 0x104435e46f3847e) (w 0xe4e1f583928d7b 0xbfa37ac279075d 0x8f42ed46f78496 0x1bee0ea82188df3)) (q (w 0x87237ec23d0531 0x8b41c046ff8396 0xdfe07f837e8703 0x47a0cec0fd0339) (w 0x8ac168411f81f2 0xf9e1c783e685a3 0x9321c1c0ff0705 0x3f40cd424d844e))) (q (q (w 0xb5611582d48337 0x51a0a2c0fb0289 0x8a413c414781f6 0xb4e11582d284f3) (w 0x48a16bc22b05ad 0x89c127412381f2 0x3f607e8198849f 0x9ea0ccc22904f9)) (q (w 0x8a4300427b8452 0xe9e1c583a684fb 0x4f20a4c0fb0291 0x3d40c940f381e6) (w 0x64607a8190827b 0x90a0c9c223058d 0x3dc1bd42218442 0xb1e1b286ba8487)))) (q (q (q (w 0x187a1bdc50b0d39 0x3ec001450b86be 0x1806109865281f7 0x1afa30fc2130369) (w 0x88c160465386d6 0xd7e1af80b08583 0x1b6234ec359065d 0x41400146bb87f6)) (q (w 0x1afe18886d4820b 0x221dc43b0001 0x10e4000443d887a 0x40622081008003) (w 0x104a117c44d045d 0x118c228441388ce 0x110623184448873 0x1172117c465045d))) (q (q (w 0x1184000444588c2 0x10ee22d843a8003 0xa21ec4490879 0x41c00140f981f2) (w 0x3fe07f8002820f 0xa078c0f10005 0x13ec001444989d6 0x114625d8002889b)) (q (w 0xa22dc4ff0005 0x1414001445d8a0e 0x118e24f800288c3 0x442001c46d0005) (w 0x894121411189da 0x15c427e4225870a 0xdfe116837e8487 0x3fa1c1c3890705))))))) (q (q (q (q (q (q (w 0x13a407840ff845a 0x87e10f844881e3 0x442224c56f0899 0x131422841118ae2) (w 0x11462b9845a889b 0x118222dc57908b9 0x12a4231445d8aee 0xe239800288c3)) (q (w 0x142a231c3690db5 0xd7435c4465841e 0x11b61b286bc88cf 0x1aea24fc0d50ca5) (w 0xfac36144bb86d2 0x13ae1fd86be89d3 0x10ca276c65f0c55 0x9ac19644fb881a))) (q (q (w 0x7d40a98146865b 0x9ac199414783f2 0x13f621d844682a7 0xf7a27fc08908c5) (w 0x187a16fc3db05be 0xf1427d450580c6 0x141e04981f489f7 0xc0a285c0630169)) (q (w 0x22c197456f80d2 0x18ae20484328ae3 0xc12329c3bf0865 0x75431a465f80a2) (w 0x1aee20384328d73 0x30a35ec40b0865 0xb0c1e946bf80a2 0x10f4229822087a7)))) (q (q (q (w 0x1b0e040833888a7 0xc0a36ac08108c5 0x115c0c946d9857e 0x1b6e033830288af) (w 0x1c061a983550475 0xc12381c2d505fd 0xdf41d7470580ce 0x1c2612483048e0f)) (q (w 0xf8e1f182cb07b1 0xf960ca83e507b5 0xc12288c51106e9 0x92417f470b847a) (w 0xe8412e839c8e1b 0x1c3e20b83d884bb 0x7d2388c2ad06e9 0xa1437a4713812e))) (q (q (w 0x66a37ac37d0e0e 0x66e0fc81f7034a 0x1c0e11b82490e05 0x672383c2ad06e5) (w 0x1c560e181c10346 0x1bf238bc30906e9 0x1bf60628305003e 0x118a13ec2db04f9)) (q (w 0x177a361c2bf0d86 0x1b222efc2e30516 0xa2c11d46c984ea 0x1c6607083728517) (w 0xbc238dc24b0735 0xb6c2fc471d8586 0x1c7e139823a8bf3 0x8820a2c1550289))))) (q (q (q (q (w 0x3617982f1001a 0xd5a0aac2e30bf1 0x5f421f4221846e 0x1b64197417982f2) (w 0x17ae13985ea8bf3 0xb1a36cc273053d 0x61c1ea472180c6 0xe6c13185fc8e47)) (q (w 0x1c9e16182f28e4b 0x7d2382c5f10e09 0x9142ec47298c5a 0x1cb61a383308e57) (w 0x14c21bbc3770729 0x1b7c19d4395881a 0x188c12586248dbf 0x1cc60ea85348e5f))) (q (q (w 0x1c5e1ae87170605 0xed2399c14303f1 0x5dc10d473586fa 0x5c40b981008e6f) (w 0x5ce1a386e482e3 0xcfa35ec3f10d79 0x6940fc47398132 0x25c0fb41a583ee)) (q (w 0x14c41dd85328e77 0xb9416d83d88e7b 0x48c0b642e586fa 0x5240b641238d2a) (w 0xa0c0cc414982d6 0xec414382788507 0x1c9a34ac3b504f3 0x9ac198472787e6)))) (q (q (q (w 0x2241b280b28e7f 0x1d0e1a683388e83 0x862343c6870741 0x1d1610084310396) (w 0xcfc19d82dd0515 0x3f212cc2590517 0x1d1e1ef83d9034e 0x1aac141c2830545)) (q (w 0xa8c13e83048e93 0xc0c12d824e84fb 0xb3c1ef474b860e 0xf640d383de8e9b) (w 0x53434041a7859e 0x69c07e83de8e9f 0x4740e041a7859e 0x1d4e035863a8ea3))) (q (q (w 0x1d5607d80f902d9 0x1d5e11382290d55 0x1d663ab803b0ea9 0x47a3adc2e70d2e) (w 0x47e1cd83a1025a 0xeba3aec0e50925 0x116a0a2c3b5028a 0x1ac323475f834e)) (q (w 0x92c1d0476185ce 0x1a7c0ba80028ec7 0x72c0bac2e7006e 0x138432184e701ca) (w 0x120a3b0c6970ec2 0x192617387610c92 0x39c0ba81cd06f5 0xb9c01b80030c86)))))) (q (q (q (q (q (w 0x19dc34b84e109ce 0xb9a324c6490c8e 0xa823b0c6490186 0x139a12cc2a504b2) (w 0x118427280db0e8a 0x138406086d10132 0x1b4603580670906 0x1d1611382290549)) (q (w 0xb9c3b086d10c8d 0x191e32486430886 0x139a324c24b023d 0x9dc1da46d18402) (w 0x10c436881e68ec3 0x69c22d818f084a 0x3fc272867709c2 0x20404c809508c2))) (q (q (w 0xb9c32380b90886 0x40622081008173 0x1382212c1770dfd 0x110617380b90c5e) (w 0x139422d818f0855 0x3ec31681f9034e 0x137407f84430d36 0x2e4317875b00a2)) (q (w 0xb9c062844105ce 0x1c6c2dd41a78172 0x47a215c3890716 0x18bc228824b01fe) (w 0x2e417381a70eb6 0x4ac13e86c48173 0xbe430141a78496 0x4541cb427d85b6)))) (q (q (q (w 0x2e605c86968883 0x5d2221c17702c1 0x19dc1bd84e1039a 0x1a5c32380bb018e) (w 0x2e627382e70172 0xcea05dc7610a01 0x7e20bac09506a2 0x2e431d42e78c5a)) (q (w 0x18b40de40b986b6 0x2e605c86428c8f 0x1d0a34bc1150b65 0x1a0a166c23b059a) (w 0xa1c1da468380ae 0xcc05a42878762 0x1a5e34b852a8da3 0x1bfe03183fb05e5))) (q (q (w 0x155426080d508e1 0x153c01984c08e87 0x10c4213872c8eb7 0x1d8604c81f88e5b) (w 0x1a720b3c0f902cd 0x9ac396469d8586 0x1d9610684e68e5b 0x9741264767889a)) (q (w 0x156c11f8550849b 0x1dae1be839c8ed3 0x1a72314c2af0c51 0x55c0fb476d884e) (w 0x18a4321476f827e 0x2fc33b80c70c76 0x1a7c051837b0006 0x1d9c21880c5006a))))) (q (q (q (q (w 0x1442314c4e70416 0x10c421786fd0862 0x143c28a82af018e 0x2fc076846f0d3e) (w 0x82c3b380bf00f2 0x1d9c062862909ce 0x1e6273820909c2 0x1d9c03c806509c1)) (q (w 0x162203cc4e70412 0x198a062c2af056a 0x28c23084e50e5a 0x1392157c0810a02) (w 0x6ec0f9842f840e 0x199c273816d02ae 0x24c1da82ae82af 0x3fc08284e50452))) (q (q (w 0x55c321803b040e 0x1e63b3807909ce 0x55e273820b09b9 0xd1c3b6407980f2) (w 0x1e408886608377 0x199c03281d903ae 0x44407d40798ece 0x10be21784e6855f)) (q (w 0xabc217813f09b9 0x7640eb84e70416 0x157a03cc0790cce 0x156c2aa856309d2) (w 0x1ac33b413f8916 0x16b418e849283b3 0x144601a800288df 0x199a314c06b0ccd)))) (q (q (q (w 0x18a631486618cee 0x9ee19f86a904f5 0x149237ec69b01f5 0x9a4160472d847e) (w 0x50c34a426984da 0xb060a183b484db 0x15c234ac2050e75 0x2e437145718822)) (q (w 0x98c12d85ee8e77 0x1db60ac811e8bdf 0xdea3b8c2770541 0x12423b9c4830626) (w 0x1dcc2cf8591063a 0x1dce33b863a8b23 0x139a0cec19d0379 0x6642f14207840e))) (q (q (w 0x109c0a94775846a 0x9b42ba41538862 0x1adc2bc82c302a6 0x8ac3ab856509c2) (w 0x3e407f863b0412 0x26433184e70cc2 0x39c26641538102 0x1492235c62708d6)) (q (w 0x1492313c533055a 0x8b41c146618066 0x1dde11580f88707 0x1bfa235c46b0e85) (w 0xd8439346ff86d2 0xb161b182c48e4f 0x1c7230ec3650c39 0xda4285471d87e6)))))))) (q (q (q (q (q (q (q (w 0x142e1ae871086d3 0x13aa35ac4270d69 0x88c22b435b86b6 0xa2e34d828a8447) (w 0x110a212c2090849 0x8ac13e44438416 0x115e1b0833284fb 0x1832275c20b02c1)) (q (w 0xfbc34347438416 0x1de6088862c8d0f 0x1c72107c20f0c39 0x84c1b4436186c2) (w 0x18761ae870686d3 0x110a0b9c35902e5 0xf14225471d8782 0xd761ae86528897))) (q (q (w 0x1bea27dc36309f5 0xec3a4465381ca 0x1ae61f586b88df7 0x9623a4c3410671) (w 0x93c182425984ee 0x1bec3ba8250849f 0x36e06d84a684a3 0x1bee1ce825d074d)) (q (w 0x1b823bac42d0c69 0x1332218c431085a 0xa2400e46e18a16 0xa2603280be803b) (w 0x15fa3bdc0f90c8d 0x115a158c4790562 0x4443aa44578586 0x1dfe27485548efb)))) (q (q (q (w 0x1992126c24d0741 0x6fa3c0c63b0ea6 0xc4c218478380d2 0x44608880f88863) (w 0xf623c2c37907a9 0x25c19d4787859e 0x15be15f856e8f13 0xc1c332825b0d49)) (q (w 0x4740de46a58606 0x1d2615f8748837b 0x191a3c5c23f098d 0x454292478d8262) (w 0xf1c2e4478f8b0a 0x9ac2d047918796 0x103c0f447938afe 0x146e205851a83d3))) (q (q (w 0x12423cac26b08d9 0xe5a248c06300a6 0x13d21cbc11507f2 0x1e5e2308643068e) (w 0x1e6604580910939 0x124424380550a4d 0x14d408a85ce8923 0x1b7636e84968f37)) (q (w 0xb3c35486a50671 0x1aa603181b68d4b 0x1a0a0f3c20703cd 0x6340dc479d822a) (w 0xf3401984f8831b 0x1e7e01185f289f3 0x10ca3d0c2150899 0x2e421947a3840e))))) (q (q (q (q (w 0xf341e385868f4b 0x1ea609781848f4f 0x1eae11f83c90531 0x85a3d6c4110661) (w 0x7f621681fd03a2 0x1ca210bc01f041d 0x5407947af8126 0x191e08e864681e7)) (q (w 0x3ce0af80f302c5 0x18e408e878d0df5 0x1dc600f87708c73 0xb423c6c0510cfd) (w 0x10d23d8c3df05be 0x88c19747b380be 0x146e103851a8447 0x1eca2ccc40f0b31))) (q (q (w 0x124426447b380b2 0x1af610386bc8f6b 0x1e8a2cec3e90b39 0x4c437647b7881e) (w 0xf961be83e48ddb 0x17223dcc033041d 0x8623ddc6190cf2 0x73425147bd839a)) (q (w 0xfb41f985d68f7f 0x12c27e813c8f83 0x5ec10e404b81ea 0x1874299413d8392) (w 0x13f630e85d082f7 0x14121ccc23f0731 0x2c4226450587f6 0x1f161dd85aa8f87)))) (q (q (q (w 0x1f1e1e283bb0b11 0x31423a82ad08f9 0xfec1fb852e818b 0x6060c081688f93) (w 0x12f23e5c50b0a65 0x1cc424346618cc2 0x1a8424547318d12 0x15c24046898d12)) (q (w 0x1212350c2e90922 0x5aa242c48b0416 0xcba08bc183022e 0x8a438f418385d6) (w 0x102422d471f875e 0x1a361e5868c8f9b 0x2c2306c1cd0c19 0xbca0c1c3710306))) (q (q (w 0xc9e1b880b1064e 0x14ca3e7c40d0b69 0x10342c347d186d2 0xf042c447d38afa) (w 0x82c28a47d5879a 0x82c27345158aaa 0x1f6627d84d48faf 0xd2e1a58349089d)) (q (w 0x60e04884110305 0x672220c23f0881 0xfbc25b419d8236 0x35c23147db8946) (w 0x163c03185288fbb 0x13ae09a84ea8fbf 0x1f8611682270735 0xd141b9827f0661)))))) (q (q (q (q (q (w 0x1aee35d850084ff 0x174a3f1c0910a3d 0x6b427c468b8d16 0x13e61f4858a835b) (w 0x6560eb81950f05 0x16ca2c5c6d503e9 0x39c23447838d8e 0x16742cf446981c2)) (q (w 0xc3c202459d8f82 0x10342d54405839a 0xfec1cc459f8ba2 0x1efe3df84b68733) (w 0x1f0629281cd0b19 0x1f242cb83f90a4d 0x165e1a3861c8a4f 0x1f9626d83eb09a5))) (q (q (w 0x1e123f3c0e10955 0xedc38f478587e6 0x9fc227471f8476 0xb405680af087a) (w 0x33425340ad804e 0x7ae09d81ea815f 0xcca1a3c3470589 0x9be206808f04de)) (q (w 0x116a0a8c151055d 0x14ba157c4e107ea 0x14023f4c3f507e2 0x1fb627287eb881e) (w 0x161a3f7c6250865 0x14a23f8c53b081e 0x174a3f9c5ad07de 0x12fa3fac54b081e)))) (q (q (q (w 0x16b23fbc4d5081e 0x1ec23fcc5d3081a 0x103c29847798ef2 0xcc25f47fb8a3e) (w 0x104426547fd8a76 0xfbc2a547ff897e 0x3243a048018a3e 0x1264072855e8193)) (q (w 0x35c068848a8e83 0x35c07284809007 0x124c2088488900b 0x14cc1f785d4900f) (w 0xc4402a83269013 0xc9e07f877880ab 0x16323bcc23f0b95 0x1cfa405c48f063a))) (q (q (w 0xc742a5473f881a 0xfb4279480d8912 0x204630e85aa901f 0xdcc40582ad0bd1) (w 0xfb42c745e986e2 0xfb42ea458f8b5a 0x24c0fb459b8b36 0x205613b81449027)) (q (w 0x205e2e8840f0a91 0x20662a283eb0a95 0x173240dc2390645 0x175a40ec3e907d6) (w 0x1ddc37b45d787e2 0xe44125842b0e4a 0x42c0ce442b8df6 0x20742eb85ce8217))))) (q (q (q (q (w 0xe2e1c5839a833b 0xc121cdc4f90b19 0x166429e44f98496 0x14ec208857c8b33) (w 0xc1c12d83228baf 0x8a430146f78606 0x197e124865e8c07 0x12b2301c6030549)) (q (w 0xed2360c6c1058e 0xfac2dd481d81f6 0x207e1f585d28b77 0x120a410c7a309c9) (w 0x194241482380ce 0x1a860d586a0904b 0x1eaa0f4c20703d1 0xd94137436786ce))) (q (q (w 0xd96206844a84df 0x1132225c3fb0d51 0x82409e46a980d6 0x10161f78404827b) (w 0x1a0a1ccc3c90731 0x844346468387de 0x34e069879e8d1b 0x1832220c3c90881)) (q (w 0x10340f5460d8422 0x1e7e1e6816083d7 0x622347c2090d1d 0xd6436b418981ea) (w 0xdae1b586d086b3 0x1e12368c3c70601 0x84c22546d7880e 0xd8e1b1873e8897)))) (q (q (q (w 0x7aa220c3f70881 0x3341ac41eb840e 0x85610a836a819b 0x704174878101f1) (w 0x1a7422d435980d6 0x20433187970c76 0x1a76407837a86d7 0xf6239fc78b09a5)) (q (w 0x47437d47858456 0x14f418785408f17 0x172c1e485888a7b 0x19d432345dd8bba) (w 0xf242bf47ab823a 0x8cc377480f8b66 0xfac3d14827844e 0x17de2fb85b29053))) (q (q (w 0x1c6c3b1812d0855 0x10ae386823a825b 0x169a386c3c50b09 0x151238dc5450822) (w 0x16ca415c549077a 0x190a416c5b7077a 0x13ce279837b061e 0x20be272840b08b5)) (q (w 0x152a418c40b0a91 0x103c2da453d8a7a 0x16e241ac5411067 0xd8a41bc5b307d6) (w 0x14436048398116 0x20ee35680028d83 0x209e118822b104d 0x20f62ea83bd0b9d))))))) (q (q (q (q (q (q (w 0x1d0a41fc2ad06cd 0x1174241884183aa 0x754241484389ce 0x2014260484589ce) (w 0x39c28848479006 0x394241484989ce 0x1222426c4e71097 0x19fa244c53701ca)) (q (w 0x1142090c1970242 0x30a33fc45d077a 0x213e06380651092 0x1132428c0690ee5) (w 0x1b2a429c4e701ae 0x215606286cb806a 0x114242bc62d037d 0x13a6241884509d2))) (q (q (w 0x13a403286cb1075 0x18ea274c20d089a 0x2132422c629061e 0x2114274884f909e) (w 0x55c273820d089a 0x10342a944e988ba 0x21661028728908b 0x1eba421c84309b9)) (q (w 0x211c23f848d040a 0x139c42180e101ca 0x13ae27581f888ff 0x1ebe14480ed1075) (w 0x136626c862b0995 0x17362e6862b0b4d 0x3ec0cb87270af1 0x118410281f703ea)))) (q (q (q (w 0x3ec17340cd819a 0x33427a82e78d36 0x144034863b089a 0xacc05681608c57) (w 0xdc41ba805b05b2 0x13d420480cd07fe 0x1124078821f08b6 0x1a640fb81350ee6)) (q (w 0x48426e817709b2 0x18ac09085cd0c56 0x1a6c34c8728815b 0x18ac090819d015a) (w 0x139c0bb85170f5e 0x2b623f84e909ba 0x1f0a066c1970f61 0x7de040805100ca))) (q (q (w 0x19dc22d840906d5 0x190216cc6630126 0x77c219809d0f9a 0xb640fb8121033a) (w 0x1c7204ec1f70242 0x10dc1da801f026a 0x1c4405186bb04ee 0x144090867708b6)) (q (w 0x114422683eb0162 0x20404e809901fe 0x13742738517015a 0x18ea04ec47f09d2) (w 0xc3c3b980ad80d2 0x216204ec47f013a 0x11fc144849d098a 0x27406b80e1018e))))) (q (q (q (q (w 0x194226412189ce 0xb66049846083ef 0x38406b8121089a 0x27622e84e7013a) (w 0x48621983fd0e85 0xdae272841109e9 0x1b7c20782770a01 0xab41b584e50146)) (q (w 0x20ba1fec6c706ea 0x120c12180ad0d4a 0xc3c18e863b06d6 0x145c22886c707fa) (w 0x2fa1fec4e9013a 0x394241844d03ee 0x139c1fe80c701ae 0xc3c181863a83ef))) (q (q (w 0x15bc19743fd8612 0x2be05784c0865f 0x145c21bc6c708a1 0x1ad4226447f89d2) (w 0x13660408051104a 0xc24186cd0145 0xd4432588568adf 0xab426c856f0136)) (q (w 0x1ab41ba81c503aa 0x120a0eac4dd0e86 0xb3c41744d9815a 0xc7431d84d907fa) (w 0x11fc1b581d5061e 0x75604e81f709ce 0x11341b5809508c1 0x75407080d708fe)))) (q (q (q (w 0x117404e81f709ce 0x7564288482813b 0x8720fbc4e9086d 0x7da1e7c375079e) (w 0x33422d41f78cfe 0x3fc27a8409019b 0xec2173c2e7086f 0x18b407d83db082a)) (q (w 0x1a6c1d8c50108b6 0x13941b5840f0816 0x1d40ee441581fe 0x7543bd8103020e) (w 0xb9c03ac2e9104e 0x10442a941d5882a 0x7540fb42e78a6e 0xf3e1e7843283ab))) (q (q (w 0x8ac07c878d0d69 0x28a20ac0ff0d6e 0x50c28583b504ee 0x105422d84070a02) (w 0x10dc1878099089a 0x105607f80810c76 0xf641ed822b0c59 0x103c205845b0bea)) (q (w 0x3fc03a841509ca 0x1d604e81d503ee 0x2bc07080d70939 0x153c06b84c6815f) (w 0x7de1a8833883ab 0x214a20ac0d705cd 0x1d604e8075109e 0x2762a484110b55)))))) (q (q (q (q (q (w 0x1d61bd807508b9 0x93a0ffc1ff087d 0x8de16a823705b6 0x3d607a80f707a9) (w 0x7e41da82290c59 0x8dc3a542db8286 0xf5604885f8846f 0x153a0a3c62d028d)) (q (w 0x1c342e444338ed2 0x11fe325881c886f 0x10dc1e183c90b0d 0x134c1e184d4886f) (w 0x139c07082d88787 0x105620a87fe89b3 0x11c2274c0e108c1 0x37e23484a701be))) (q (q (w 0x11a626880d70ab1 0xa2e13b828b0d65 0x129e1138229053d 0x1346115822705fd) (w 0x1dec0e1806503b9 0x41c08180f90c5a 0xe2e1c5872483bb 0x77411882270bf9)) (q (w 0x1d8a2acc0ff0486 0x42a2b7c0f901fe 0x1a843da410b8dda 0x17e6268856e8b9b) (w 0x3e4315c1030df5 0x8ac3a3467781fe 0x1d5c0a24699845a 0x1ab61f785308d43)))) (q (q (q (w 0x1742344c6890a41 0xc0a35ac7c7077e 0x1f6426346bb8d82 0x2e437546c18996) (w 0x16341f585848d9b 0x124c237873a8dbf 0x1bae2d084938aa6 0x1332127c06b049d)) (q (w 0x1bb62da879308da 0x15720eac1d50afd 0x154a386c5b501ae 0x39c23a471181ae) (w 0x154a38ec57f0a9e 0x132a23bc47701ce 0x1c3426a47118e22 0x1c963ae85528e1b))) (q (q (w 0x125e2ae80e5092d 0x174a3aec0b906e1 0x73c34346ad8d5a 0x1a1e067854c839f) (w 0x15723b4c5710965 0x16823c6c54f078a 0x1e542da47938e22 0x10ae278842a8f5f)) (q (w 0x1ec62b183eb0ab5 0x1ad63e386b50b0d 0x13ea360c6cd0d81 0x2e43d147b5840e) (w 0x1f1e05c83728f87 0x172a3d7c7af0999 0x1b8c24747cd87d6 0x13523ecc54f0dc7))))) (q (q (q (q (w 0xd43aa4827865a 0x18bc05080c2806b 0xab42d540a180d6 0x13ec3b4462f8afa) (w 0x1d1a3b4c0b9040e 0x131a417c30300d6 0x135241dc57d058e 0x1da41b182bf0d76)) (q (w 0x172235dc0b90f32 0x3843ed45c9903e 0x174a40fc66d0cd6 0x2e427d85b50dba) (w 0x1ab619686ac8dbb 0x1722371c80b0dc5 0x2e41a086dd065a 0x125e24b85b4865b))) (q (q (w 0x125c27d81d90c49 0xcb61a086eb065a 0x12ba36ec4fb0a01 0x17a42da86eb9072) (w 0x165c33648398172 0x7642cbc8090fb6 0x20e436d82bf0ed2 0x1c1c2d547db8146)) (q (w 0x2e405187db0b42 0x12d42ed84ae8e0f 0xd8c17f808b047a 0xbfe1358769057e) (w 0xbfc15f86db092d 0x3842d042ff8ed2 0x207c17f8553095a 0xd04051870703b2)))) (q (q (q (w 0x92438286e285ff 0x15fc2c1854f0e02 0xd8e05c83550682 0x18741248705092d) (w 0x16f42da85d10e02 0x125e1aa834109f6 0x1b6e404861d0cd9 0xd0424b81d90d59)) (q (w 0xd541a9842b057e 0xd8e05c820706c6 0x1c0412487050925 0xd041b185a50b42) (w 0xbfc1aa81df0c2a 0x2e4414858c86c7 0x13c31e44978b0a 0x93c0ca825f0512))) (q (q (w 0x19c18286dd0c4a 0x81c24b832d01d2 0xafc17f86b50c2a 0x77c1b1837f105e) (w 0xb14266404f89ea 0x2bc074c5b5095e 0x1a41ea41958d76 0x1e8c329864d091e)) (q (w 0x163425584c70402 0x2e4103857f0a9e 0xcbc05c85e884bf 0x18542cb87af0172) (w 0x6560ca879903be 0x155425780cb0999 0x65412f42ff815e 0xbfc35a81df0c2a))))))))) (q (q (q (q (q (q (q (q (w 0x97e40885a0832b 0xd0417f81950afa 0x1e542e44195809e 0x1a43a3432d8fca) (w 0x1b02197c2bf0606 0xd8e0ef8615040e 0x10ac034837f0e8d 0x17a41b182bf0606)) (q (w 0xf5605c81df0dda 0x160c41d865f0e01 0x2e43668826892f 0x10ac15f84970b2f) (w 0xd541a981df0c2a 0xcb436f44978682 0xd541a083d5092e 0xafc2cb432d86a6))) (q (q (w 0xd4c1aa83410856 0xd8c197884686a7 0x20da197c1df0dda 0xcbc3f287b101ae) (w 0xcb40ea835306fe 0x13c0ef86150682 0x1c4430e4195832a 0x6542be85a10b56)) (q (w 0x2c2027c341009e 0x1f342ea41958172 0xcbe20d86f4865b 0x81c197880f0f05) (w 0x104405c85b9009e 0xa341f1835686a7 0x1682146c6f506fa 0x8d4110435386a6)))) (q (q (q (w 0xe3c07e83da8443 0x93c380810f0712 0x4243d4804281fb 0x1d2021c07d014a) (w 0x20442eb407d8172 0x1f431287a50822 0x81c1a0832f0bba 0x2961a9804f03be)) (q (w 0x135a084c4110f85 0x171a087c4c7055a 0x15c425743638b76 0x384256438f8172) (w 0x189408483d58aa6 0xcbc11085dd049e 0xd4c02780a5015e 0x11a437a80fc815f))) (q (q (w 0x1fba07ec701071a 0xcbc2ee841100fa 0x2e4027820706a6 0x18cc021807a849f) (w 0x19c007803500fa 0x93c39284770e22 0xd4c05780fd065e 0x294063804f03be)) (q (w 0xd6375857e801f 0xdc2021c7e70a9d 0xdc2027c0b9103e 0x1ed42bf407b85fe) (w 0x1cec24740a58b6a 0x13ec2de40af8a9e 0x17c424940fd8b06 0x16d2127c5a50b42))))) (q (q (q (q (w 0x12d201ac341006a 0x10c1ae855f01c2 0xdc2197c0b906e2 0x12ca1a9c0b90086) (w 0x157a0b9c55d02e6 0x2043d6442b8c1e 0x9ac3ae80c70512 0xd4c0b9807b0172)) (q (w 0xd0401a832f009e 0x8841918309040e 0x2e4208800f05c6 0xffc36981e6806b) (w 0x16cc0458201057e 0x155425785b7071e 0x1b7a027c4110b72 0xcbc03dc32d0dd2))) (q (q (w 0x104401a828d009e 0x3c18482070682 0x1b9425640358172 0xd0401a85530b42) (w 0xd605c800f0612 0x15fc050801f0f3d 0x133406787b8809f 0x13740bb813b009e)) (q (w 0x19b41f585b3073e 0x15fc10385b5014a 0x17da027c5b9092a 0x98c12d804f0bde) (w 0x15542db87010be2 0x3c10385b10b72 0x2e4208803506aa 0x1d041ae87d8809f)))) (q (q (q (w 0x3f41b885f10117 0x2022052c0b90612 0x3f605c864d0dd2 0x1d605c839f00e9) (w 0xd040ec880506e1 0x2843ad413b8172 0x157c1358467003e 0x1d426e813b0aba)) (q (w 0x98c12d80fd015e 0xb8c18483410646 0xd8c17c838a80eb 0x1d42f8838909e2) (w 0x3c1038341014a 0x13c208803506aa 0xc24045837080eb 0xd742e0408b8172))) (q (q (w 0x22e04585f10b06 0xd0419185ef00f5 0x1ee05c82e30612 0x17c41c686f506c5) (w 0x13c03a808b00f6 0x3c10383410822 0xd54127803506aa 0x3e0078341006a)) (q (w 0x89c11986ef0d31 0x77c00782310456 0xd627d855c801f 0x2ba027c20b0e6d) (w 0x2ca03ac57f1016 0x24c33e407b8172 0x28607d81f28117 0x20403d40a58c5a)))))) (q (q (q (q (q (w 0x2ce0b78166815f 0x3f616e82e30dcd 0x4ee2e581150a65 0x1ea007c00f09c9) (w 0xd42a941678066 0xc5402c8222806b 0xdc4058827f04ae 0x131c04480b906e6)) (q (w 0x16042be858d0956 0x143a044c57f0fa6 0x18341b9806710aa 0x16342c480750086) (w 0x10e05c857f0a9e 0x13ec2e8861d0b69 0x3842da40758682 0x1d603a84fb0966))) (q (q (w 0x16ac2d082ad0e31 0x2e41a08075095a 0x207c36d4035806a 0xd61a08043006a) (w 0xab408782c50969 0x3a427e80b906e6 0xbfc12f404385fe 0xd417f80890086)) (q (w 0xd61e8834105d2 0x14ac29080e102f5 0xd0401a85250946 0x12cc070855c806b) (w 0xd633380348087 0x16da03ac0b30439 0xeca044c4b501c2 0x3f41ab828501f6)))) (q (q (q (w 0xd420d828d0442 0x2c630685b6806b 0x3c052c2050149 0xe542944035806a) (w 0x105c07f86ce8167 0x142a007c035001e 0x8ac3874035901a 0xdca007c00f045a)) (q (w 0x2e419880b90522 0x2d605c80b481d3 0xdd207ec0b905e1 0x2e405b410f8172) (w 0x5be05c836e816f 0xbda0b9c0b905e9 0x2e4179417b8172 0x88605c833283cf))) (q (q (w 0xa62111c0b9052d 0x2e414a42338172 0x95e05c829a849f 0x1af212fc0b90be5) (w 0x2e400642638172 0xa1605c87b6801b 0x9fa0c1c0b90305 0x2e4069427f8172)) (q (w 0x15605c805481a7 0x2082144c0b90d8d 0x2e41e7428d8172 0x2e605c81208523) (w 0x12f2090c22d0f09 0x5ca14ac4910b9a 0x8fc0bd429780ae 0x26e04d869a8533))))) (q (q (q (q (w 0x5ca14dc2670445 0x8c05a42c5847e 0x5dc0d687428047 0xc5c18d844e835b) (w 0xb8e216821c85bb 0x8ca178c01f04bd 0xd143e342f38066 0xa9c08742a98552)) (q (w 0x2c092874e85eb 0x58c0b080450032 0x86c0d080b500f6 0x2e4087400b843a) (w 0x662108429085a 0x5ba022c3c10f49 0xefc3d240b9861e 0x5be10587a4824b))) (q (q (w 0x96c35941a18782 0x1e8402a425b84c2 0x986161817a80ab 0x48a17bc2830549) (w 0x8f40bd42f98286 0xc5e20487a4862b 0x141218dc26b0441 0x15c2904323831e)) (q (w 0x1cc434440578916 0xcbe2fd8574865b 0x153a03ac14300e9 0x5040c043318f82) (w 0x2dc17782568283 0x6be0d782e28303 0x1ac212bc2b50f8d 0xf143d242e383f6)))) (q (q (q (w 0xcce01b82a285df 0x1a021a9c3cb0c11 0x7a400a8005026e 0x56103819500f6) (w 0x4de185830d089d 0x1e920f4c62d0e65 0x73429b430b8f76 0x40c0c243558a96)) (q (w 0x2442a44185820a 0x200c2aa43578b56 0xa5e189829686bb 0x1d721b1c2bf0441) (w 0x78c1a9436f861e 0x108c0b043538436 0xdc40f1863e86e3 0x84c22641e38066))) (q (q (w 0x81c0bb81e28427 0xdc6187850a83c7 0x13921b9c3510f11 0x9dc2f143758816) (w 0xe3620484f48713 0x4a4303438f88b6 0x204a094c14302d2 0x2bc2754169840a)) (q (w 0xe560bb8423084e 0x30a1cfc2050a0d 0xe941cb43b3818e 0xf3e187810e872f) (w 0x1e921ffc0e5021d 0x33c1ae44178a2e 0xd764238495099a 0x11a63ae874903cd))))))) (q (q (q (q (q (q (w 0x1e92130c23f04c1 0x1b8426b44778fae 0x31415885b68923 0xac620885a0818b) (w 0x932249c4a70ac9 0x84c05b4497823a 0x82427340b78156 0x55c3ac844c8413)) (q (w 0xf6a109c7650146 0x1ada251c1970832 0x12d607d80ff0456 0x3fc25144eb8c16) (w 0x8c23844a389d6 0x11c620385008047 0x72c37844eb88b6 0x13f621387bc89e3))) (q (q (w 0x13d2283c4a309d5 0x1572287c501081a 0x14f22b8c537081e 0x160e31d830f1066) (w 0x1d322cbc42103cd 0x108420145a581fe 0x160c1f08613038a 0x3fc3a687f507b6)) (q (w 0x16c628384eb0c2a 0x1fd4210858303cd 0x1d342cc83df057e 0x141c275861501fe) (w 0x81438945078b62 0x26437e81f88b33 0x1fb42cc82ff0b63 0xf5420680428b77)))) (q (q (q (w 0xf563e785a08087 0xe7c388840d0e19 0x16ec3f683d50086 0xbce1e682f28087) (w 0x18c21cfc2070da1 0x54c3b343d58416 0x10c6218821282a7 0xc5a0b2c3cb02c9)) (q (w 0xfdc162431787e6 0x94601d8250858b 0x1520c1c2070305 0x82c1a940558156) (w 0x2e106800a840f 0x592105c3c107a9 0x34402a41658422 0x346231863a80ab))) (q (q (w 0x1572106c03309b9 0x10343314211908a 0x1ef410843538a02 0x10c21381f503f6) (w 0x16c43fc85070166 0xc3c2cb43d586a6 0xf561ea87ec8abb 0x165e2b5840d0ae9)) (q (w 0x18c15f855d1069 0x141c3fd83d50fee 0x100c17485828abb 0x7342ae83dd07c2) (w 0x1fec2b884eb0842 0x14821eec7f50a0e 0x3fc1ef44038dfe 0x142a2b8c4eb0abb))))) (q (q (q (q (w 0x14cc1bd830f0086 0x12f22c1c657039a 0xc3c2aa45b18d22 0x18c21081e70b77) (w 0x118c04086848b7b 0xf7402185bd084e 0x16f62b882bf06f6 0xba432a87cb0a55)) (q (w 0xba602185070b7a 0xba4248830f0999 0xba61bd83d50086 0x1246283837b0b06) (w 0x14842aa830f0dfd 0xafc17485b10922 0xdec1ea85070ae2 0x148402186c285d3))) (q (q (w 0xdbc2aa44918a0e 0x12441bd80430682 0x124428384028923 0x1382201c37b0b76) (w 0x1382248c5070b7a 0x141c2488571839a 0x12a201c40306f6 0x14141018013000e)) (q (w 0x8641b484630896 0x115409e82b6800f 0xd2c1178179087e 0x135a09ec3490502) (w 0xdbc087813d0566 0xc3c26784c30972 0x53c17484bd0406 0x109c2608219043a)))) (q (q (q (w 0xf541bd84030b62 0x127426680430a0e 0xf741ea84030b32 0x135420684ca827b) (w 0x5e6102858a829f 0xf7402184ff0966 0x4f40a785070166 0x1a101c40d07aa)) (q (w 0xf4421381cd0ad2 0xf740ef804309d6 0xdec10885070166 0x4f410183d5029e) (w 0x1c0bc84ac800f 0xf540a783dd0086 0x4f410185070166 0x1c2d2863a800f))) (q (q (w 0x1064050404389d6 0xf7c11583db0c2a 0x10e02180ff09d6 0x1e92050c4890a81) (w 0x24429d413d87de 0xc6a0a7c4c70afa 0x14c10a41798122 0x8be2d884da8407)) (q (w 0x1752140c3550a3d 0xade299855f039a 0x13043b3822f0439 0x109424742e982ee) (w 0xcc2c4431b8a4a 0x27c053434989ae 0x167c30687f8813f 0xd561fc87a48697)))))) (q (q (q (q (q (w 0xf562af83bd0ab5 0x134a1eec7790b11 0x15e2201c52f00c6 0x11e220cc5390816) (w 0x37c257855501ba 0x157c156854e81bb 0xb3c316855c81bf 0x39415880a0884f)) (q (w 0x100a050c2e7100e 0x79c07e86ff0e5a 0x151a07ec0fd0e7e 0x1d9a201c5490776) (w 0x8042a7443f8c52 0x1f8c29442018956 0x9ac0c0822088ab 0x10360198767081a))) (q (q (w 0xed2244c6a3001d 0x12460a1822d0452 0x1740c6449d80ea 0x36606c84ae80bb) (w 0x8ea0c6c03b0245 0x8ea0aac15504b6 0x1542172c2e50bde 0x18b402144ab879e)) (q (w 0x170c1e98592895b 0xe3c1c383850b46 0xe1e0ac8416870b 0x5121e9c0d70b6d) (w 0x6842db427384e6 0xac61588540882f 0x1bf4257c0ff0769 0x128c275838f04ee)))) (q (q (q (w 0x7c1ca845c8967 0x113425487450196 0x19040f884e701f6 0x50c26e84b30cc6) (w 0xe3c1928277095e 0xe3e0ef84a309d6 0xe561c7841901f5 0xcba254c07d0561)) (q (w 0x484325840f083a 0xe541b580fb09ca 0x103c05d432f871e 0x2ee1b580ff09ca) (w 0x1182197c38f065e 0xd6a065c4e70196 0x640b7435b847a 0xe7409886fa871f))) (q (q (w 0x99409983a6872b 0x9961d284048267 0xa1cec3ef06f5 0xa8a071c82301c6) (w 0x6ac31244b3842e 0x47421f824c8987 0x131e1c18213051e 0x16e20e1c1530385)) (q (w 0x125629584950d06 0x113a265c07d0b71 0x1d7408783430556 0x882155c2a905ba) (w 0x12604681950092 0x2be057829b067d 0xe7a0d1c1a30ca1 0xfd43d2429b822a))))) (q (q (q (q (w 0xe7e1dd828485bb 0xc341b68269049d 0x9a611f82c502f6 0xd161a183450b29) (w 0x12521b6c74d08b5 0xf7c22d44958d2e 0x13563f0857287bf 0x4cc1d3813100fd)) (q (w 0x4c6337845a80ff 0x4ce26280330ac9 0x116a167c2cf08b5 0xf6422d43db87b6) (w 0xdf61be845a87b3 0xe0a1f3c3d107cd 0xf5c22d438387a2 0xb561e882d487af))) (q (q (w 0xb4a165c2cb08b5 0xf4416b42d387a2 0x65e0cb845a85af 0x116a275c3d10ac1) (w 0xf441c044ff8d46 0x141635b845a8703 0x116a1f1c3e308b5 0xf4438142df85be)) (q (w 0x15462ec845a8a0f 0x1c522aec72b08b5 0xb3422d456187a2 0x15a63c3845a859b) (w 0x116a2bcc74708b5 0x1a9422d45838d5e 0xf961f2845a8b17 0x16722c9c73508b5)))) (q (q (q (w 0xf44157459587a2 0x6761e8819c855f 0x8da1cdc3d10735 0xf44085423787a2) (w 0x3e007845a8217 0x116a2ccc5ff08b5 0x48422d4327864e 0x16763b5845a8243)) (q (w 0x116a251c4a308b5 0xf440cd44b5896a 0x109e213845a8337 0x1062244c48908b5) (w 0xb9422d441987a2 0x116e1e884c685cb 0x1e921c2c3d10709 0xd8c1ef43d187e2))) (q (q (w 0x28c13583530102 0x1d6413685010cc6 0xd8e31680ff0132 0x208c270866709e1) (w 0x139c05582370d52 0xd8c04c875905b2 0x40c07f86fb03f6 0x3ec31681f301f2)) (q (w 0xb6605e8664846f 0xb64091838b09a1 0x76411b822701fe 0x7c416e83de85b3) (w 0x28c1e2835305b2 0x2643ac826d0a02 0x82411b822b01fe 0xbba11bc1d909c2)))))))) (q (q (q (q (q (q (q (w 0xb663ac80a30412 0x7a2177c2cf04f5 0xb6428083638922 0x8243de42d9846e) (w 0xb661ce82d8898f 0xb6616c81d909c1 0xd8c287847105dd 0x8de11b82d90eb2)) (q (w 0xb6629d83c50a8d 0x1372177c2af0f49 0x1f142d44363878e 0x76e00f81da878f) (w 0x13c6273884b0c85 0x206a2a3c2b3021d 0x5c22b4235846a 0x167e1b4863a802f))) (q (q (w 0xa2d1c8530ad9 0x36206ac64301aa 0x36c2aa40d981ca 0x12c206cc48301b2) (w 0x36e2d9855b01c2 0x190a006c2c30019 0xe9c26a40e19092 0x13a427340e58462)) (q (w 0x190c07384e6874f 0x3fc12644b18006 0x135607f8638849b 0x936303869f0499) (w 0x19d412683830c55 0x39407c44e989ba 0x13741c884e90232 0x140413580a281cb)))) (q (q (q (w 0x11c4040866308ae 0x73418782908233 0x95e073825688af 0xa274c8530c85) (w 0xa3c109802301a6 0x8e028844d08d6 0x8c069c75509b9 0x97c27340238456)) (q (w 0x11ac011801f0b4b 0x112011c44d00a2 0x1374165845d07e2 0x84c15187550c0a) (w 0x15bc228832f051e 0x33c17882430456 0x113402884e70906 0x1bc011c02300d2))) (q (q (w 0xafc27981e680df 0x8ac08381050206 0x1bc056845107ee 0xe82011c02300a2) (w 0x8e3bb802301fe 0x5ea037c0d70abd 0x41431d81030d3a 0x8f415f822b020e)) (q (w 0x8e028802305fa 0x33e2d583bd0b4d 0x1ca0f3c5e70ac5 0xb1c27240738046) (w 0x8ac07f83b08597 0x19fc3d243a18752 0xabc1c6828f0426 0xe84011822b0ade))))) (q (q (q (q (w 0x3ec25743a180e6 0x8ac1d082770763 0xe0c3b1830a8743 0x1fa4147821308e2) (w 0xe841c187770ec6 0xc2e03982cf0046 0x8c25e835509a5 0xe841e1830b0a1e)) (q (w 0x15ba011c28f0426 0x8e03980230456 0xbda1aac01f0549 0xa3c10980b5003e) (w 0xe8418582fd00a2 0x8e27480730046 0x8c01d822b0ea9 0x1ce3a980228077))) (q (q (w 0x139c321831107fd 0x1ce0398023104a 0x3ac00e42f7854e 0xa84008803f0082) (w 0xad400180370546 0x40c22e818500e6 0xec17b8643020a 0xe01180650456)) (q (w 0x1d64270842509b9 0xc22e84e71046 0x9c416840118046 0x44038401d8472) (w 0x41c19340118006 0x9dc16b81050206 0x8c00880670456 0x19c00e81988077)))) (q (q (q (w 0x7601d80230022 0x3ec3b0828509c9 0x18b43ac850106c6 0x13841fd803b0456) (w 0x44033863b003a 0x47a008c0030046 0x5ec31d401d8006 0xafc028823d05fa)) (q (w 0xbf431d86210077 0x3fc00e403f8006 0x8c008803f0d56 0x140414d84e4803b) (w 0x7c05e83b503f2 0x3ec07f862d054a 0x114400184e10456 0xfc35584dd003a))) (q (q (w 0x7e2008c0230022 0x13d200ec64309b2 0xa9413383350442 0x8c15f8081017a) (w 0xc040a28500807f 0xfc060801f053a 0x7405d84e50076 0x3ec07f862d018e)) (q (w 0x138408a83cb0456 0x1d6426e80030022 0xfe14782130046 0x49c0bd82410311) (w 0x1a3431d814b0272 0xccc00f80e302ca 0xec0db81b90546 0x45401f801d09ca)))))) (q (q (q (q (q (w 0x4427082bf00a2 0x87c321862d0006 0x1374224822b01f6 0xa3c10980230eb2) (w 0x14418a811e8023 0x1144324863b057e 0x3fc01187590022 0x192422840118006)) (q (w 0x441fd83f90c76 0x1384011875901fe 0xc7c30140038006 0x1e92008c24305f6) (w 0x90c11d401d86ea 0xee12185f08047 0x17f201fc2430699 0x90c2ef40418486))) (q (q (w 0x1c6121870080cb 0xb32039c243034d 0x90c19b40bb8486 0x38e121827c817b) (w 0xa2a075c2430b15 0x90c38f41038486 0x47e1218258820b 0x552093c24305c9)) (q (w 0x6c43d241398486 0x52e1d18400828b 0x9dc05e825b0ab9 0x1943224155859e) (w 0x23c03d40658bf2 0x1974272408f8052 0x59600f840b071a 0x8320c2c3fd0a15)))) (q (q (q (w 0x7c051844d0eaa 0x11c41c6822904ee 0x12443aa418982ca 0x28c3a2881c8333) (w 0x137407f844d0066 0x5941ba81890332 0x8320b2c01f08e2 0x113407c80a30c0e)) (q (w 0xe341d88277003e 0xcc051418988e2 0x131424887450a1a 0x62600f84710312) (w 0x198c34d80fb0335 0x10241c6818900d6 0x1df2035c37502ca 0x50c094876f034a))) (q (q (w 0xeb41f180228253 0x9dc27f4165876e 0x6661c682ee8313 0x69626286870919) (w 0x69e26283690a45 0x8f412584bb0c75 0x16740a583da8363 0x61c089804306fa)) (q (w 0x52e1f781b5036e 0x1c22106c6650959 0x8863328023024e 0xf8c11080fb050d) (w 0x834110c37d0cca 0x145c3128476841b 0x144039423982b2 0x872120c63b0477))))) (q (q (q (q (w 0xbd42db415d82ba 0x92c184803b0db2 0x18c24c863b09f2 0x14cc2bb805100a6) (w 0x5bc28c815d016a 0x5761c382b702b2 0x4c046800908a5 0x2d40ca817b061a)) (q (w 0x87c16183f30e4e 0x474126845a816b 0x10bc3eb876702ae 0x65c0de84dc8487) (w 0xd6421787d70486 0x8dc26e41bd8ece 0x1b5c161856a8487 0x65c280815304f6))) (q (q (w 0x159c2b98491030e 0x1dec0e081bf0456 0x10fc0de8213051e 0x11420a9c42f02ae) (w 0xdec3a988250862 0x1d9c0a98051037a 0x198c13080cc82a7 0x84c216805101fe)) (q (w 0x1d9c21780990c52 0x10bc1478118837b 0xe0413682130ece 0x1d9c2178099051e) (w 0x70a08cc2130722 0x10bc0de8119032e 0x117418986b88233 0x1e424284e70a3a)))) (q (q (q (w 0x46608c87d702a6 0x144c25081bb0a29 0x24c04c80810fae 0x11420ddc767085e) (w 0x84c14780ff092e 0x4640dd87670c52 0x46407f80cc8233 0x1d9c21780990c52)) (q (w 0x3363b386290c76 0x4663b386290c75 0x13d20ddc4b5085d 0x8ac1bc827b06ca) (w 0xa3c07d850108a2 0x39409a80cd0426 0x50c3b386290fae 0x1dd2072c1bb085e))) (q (q (w 0x4641898153038a 0x39607281568233 0x125c22881190af5 0x1174316848301fe) (w 0x18a4109828f03f2 0x3940a980790ece 0x13840ab80cd085e 0x3363d280798412)) (q (w 0x20409440e5886e 0x4661b48463003e 0x205a094c0790369 0x54e2388043032e) (w 0x1f42095c2830255 0x135a0abc4d70692 0x332037c5b700de 0x1e43ce41b58f76))))))) (q (q (q (q (q (q (w 0x15240c781288377 0x1f742af41bd87ea 0x1e40ca41bf8a66 0x58e03c8162832b) (w 0x57a0b0c07902c1 0x1e410e415f80f2 0x70e03c821a8383 0x6da03dc07900f5)) (q (w 0x1e410c41b780f2 0x6ce03c81b28413 0x127a0dcc0790371 0x1e41af421380f2) (w 0x86e03c84fa8433 0x10ea000c21f0001 0x87c21e421d843e 0x96610f844e849b))) (q (q (w 0x1a0a12dc21f0869 0x1e4079426180f2 0x9c610f87b281e7 0xa22025c21f0095) (w 0x1e4148427b80f2 0x73e03c81ce84fb 0xc5a005c21f0015 0x87c00a428380f2)) (q (w 0x4de10f8136802b 0x127203ac07900e9 0x1e409e428580f2 0x17603c805c827b) (w 0x3220c0c0790301 0x1e402240c980f2 0xa1e10f82aa808b 0x122057c079015d)))) (q (q (q (w 0x1e4092404980f2 0x59e03c8166824b 0x125210fc21f0689 0x1e4177428980f2) (w 0xa4603c84568517 0x7214dc07907a1 0x1e40a2401d80f2 0x23e03c808e828b)) (q (w 0x66214ec07905b9 0x1e40a5419980f2 0xa8603c83868297 0x2d20aec07902b9) (w 0x61c094407980f2 0x1761fd805c816b 0xa5a151c4d910a5 0xfb4308429787da))) (q (q (w 0x6ee1f581ba8557 0x3f215ac3bd072d 0xefc11940fd8f92 0xa461f682908467) (w 0x1032166c3e90199 0x7840b042d1878a 0x3320e1c07b0386 0x11c415041e188e2)) (q (w 0x14cc1cf851e85af 0x3fc23f42dd8a62 0x1694149817285cb 0xbbe16783388527) (w 0xa6a17ac3cd0199 0x20403d429b871a 0xbee00f807a85ef 0x33217ec61b0199))))) (q (q (q (q (w 0x1440dc43018792 0xfd433c80cc8617 0x72c02981bc8623 0xc56039863a8627) (w 0xd5c0de84630481 0xc4618885ca8483 0xc4409686b50199 0x18ec418838307ea)) (q (w 0xb92188c35708c6 0xefc22e431784ee 0xf0422e43278146 0x14dc06b84be8667) (w 0xc2e1858664866b 0x14405681a5058d 0x2b63c08773089a 0x1020d2c2f50145))) (q (q (w 0x106118822701fe 0xab4057423181f6 0x57c0bb854c866f 0x137408a84dd0796) (w 0x114409a84e108ba 0x190a0afc0fb0462 0x8c40af833980fa 0xd1606a820e82bf)) (q (w 0x1f1a1a4c3eb0af5 0x192c1a0864301aa 0x1d5c22683450ad6 0x3ec3a28039003e) (w 0x18ea1a6c4e502be 0x16940d380510cca 0xd3425a80d5089a 0x1d14153801f0072)))) (q (q (q (w 0x15943ab844d0926 0x19fa0d3c15f01f6 0x20434d434d8462 0xd7e226807b06b3) (w 0xeac0fa832b0e45 0x11841bc8081040a 0x354064850100f6 0xe341a285390922)) (q (w 0x1d5c226813509ea 0x8c422881a707e2 0x159401c8473069a 0xd7a064c0fb02be) (w 0x113401c80c901aa 0x57c07d85650eae 0x15941148227054a 0x89c2b2835501f6))) (q (q (w 0xa6a064c0fb0452 0x8c422880c90792 0x7d610d8500834f 0x165a10dc4b50519) (w 0x29a195c36b0922 0x1d2c0f881ed00ee 0x8ac00783df09a2 0x18c09b82c4801f)) (q (w 0x1234077800f0c76 0x124230824d050e 0x1384280826b068e 0x112407884b50922) (w 0xcac154828f01fe 0x8c422880fb02be 0xf2414684f50192 0xcac11884510192)))))) (q (q (q (q (q (w 0xb2a007c0fb02be 0x148c33284b500a2 0x3c1fb83f90c76 0xa423981a70c86) (w 0x8c42288025005e 0x3e07d84f50192 0x8ac07f81d90af1 0x18ec1fb87c2804b)) (q (w 0x3241e484e5004a 0x1314195823108a2 0x960af80fb001e 0x124411b852703e9) (w 0x8c40648025096a 0x3ec00784c509ea 0x3241e4829b02be 0x302007c23108a2))) (q (q (w 0x1260638025803e 0xfe402480930519 0x114406483c909c2 0x3c07d832b0462) (w 0xb0c10d404982be 0x18ec1fb823f02f6 0x3241e4804903b2 0xcac27a823108a2)) (q (w 0x15b2024c15f01f6 0x3c02480fb074e 0x3c063801f0d7e 0x1242d180fa8093) (w 0x13fc068400f801e 0x10c25a81f109c2 0x12442808229080e 0xc02024c15f01f6)))) (q (q (q (w 0x8c406484510692 0x168c024807781f6 0x12607d800f089a 0x5ee1f086930555) (w 0x3ec00783590091 0x1241e4828c8093 0x69e11884510192 0x69c0f6c34908a1)) (q (w 0x18ea0d3c0fb0462 0x142c1a0830f0b32 0x15ec321845d0c3a 0x168c02481a70832) (w 0x3c06480fb0452 0xab405c863a8093 0x15ec20e845d0ad2 0x3fc20c87ed0bf6))) (q (q (w 0x2e632587c30682 0x139422880c90792 0x8ac024873903da 0x3ec118800f0452) (w 0x190a007c0fb0ada 0x1ce427281ed0172 0xf2407d82290456 0x12611884510192)) (q (w 0x26e32583510135 0x18ea024c0fb0092 0xcf424483d902f6 0x7c4270857b0c86) (w 0x1dc2038043096a 0x3fc02484910a02 0x57c07d82290456 0x15da024c0c9051e))))) (q (q (q (q (w 0x3c064826b08ce 0x57c07d84910a02 0x148a007c04909ea 0x11441fb83f9015a) (w 0xf2400784e5019a 0x13d411884510192 0x3ec0af80490656 0x4e2007c0fb0ada)) (q (w 0x4b42fc822d046a 0x15f41df85aa8093 0x2b60d1875080ef 0x87a05cc18f0c01) (w 0xbc2d2413984e2 0x57e0bb800a805f 0x2412a825b043d 0x234194824f0446))) (q (q (w 0x59c26e4009811e 0x1360268022811b 0x1372047c3f50089 0xe74066417b808a) (w 0x69e28780cc8347 0x4603980110bf1 0x8a06ac0d50989 0x39c2d940238492)) (q (w 0x782073c55b08f6 0xcd42a041ed8fd2 0x5b4097815083e3 0x1054158412f82d6) (w 0x2541d3864282a3 0x5b618485f882d7 0xeca0fac0671099 0x138210dc1f5006e)))) (q (q (q (w 0x137405183cd0346 0x213410d81d90d96 0x13a4258864303ea 0x7d61de80cc8347) (w 0x33210dc03909b9 0xd44177423189d6 0x28406c809506ea 0x3aa04ac1a306ba)) (q (w 0x19c0d1836b02d6 0x13a40d18375012a 0x190c15180be812b 0x13a406380d900ce) (w 0x22c2784067812a 0x19e04a84e900ce 0xdaa045c1cb036d 0x25607f83750ebe))) (q (q (w 0x57a050c3090e15 0x38c18340bf8782 0x85c00840e3860a 0x5ae040846882bf) (w 0xa720d1c1fb098d 0xeec06641cb88e2 0x8de2ca80cc846b 0x33208cc11909b9)) (q (w 0x1964066424987da 0xdf41ad81ce849f 0x6fe0df844c839f 0x43a03ac07509b9) (w 0x52c06642558526 0xa3610880cc850f 0x87a142c28509b9 0xd84129800d0872)))))))))) (q (q (q (q (q (q (w 0x96a006c75d021e 0x1372129c21f04de 0x17b42d0426f8582 0x42e085878a8527) (w 0xa6e114800f0769 0x4dc02d80610499 0x4de006807904fe 0x83a154c2830c75)) (q (w 0x147c22a8137002e 0xfcc16180f50a56 0x1e41494017871a 0x3d400b806308c6) (w 0xb0c1c683f3070a 0xef429740178c76 0x4bc3a840798a66 0xaae03184e081eb))) (q (q (w 0x117a160c2ed021d 0x3d2161c225049a 0x7c056c11d015a 0x65403d805101eb) (w 0x926124863a858b 0x9e609a82790b25 0x18ea165c2cd0a95 0xc0602880630442)) (q (w 0xcd60488329832a 0xaa211dc01f0475 0x83c028801f00e6 0x5b431d433d858e) (w 0xb1c11d820e82db 0xec029849a8477 0xd162dc857b0432 0x12ca1a3c62d0ca1)))) (q (q (q (w 0x24162434d8496 0x142c1c787c709ba 0x15042a483bf055a 0x150c271853b0a96) (w 0xb121acc38d0a7e 0x244046835b8122 0xd7e3ea838e811b 0x5ea1b0c2c509b9)) (q (w 0x16241cd835b86b6 0x59c1b04363811a 0x1a408e856082cf 0xf3c23784dd0c76) (w 0x1684156850b06be 0xe342be85ad0b56 0xd661c6835906c6 0xabc29d81250a91))) (q (q (w 0xb54170809e86c3 0xf9a04fc0ef0606 0x6c20f80a90352 0x27c01d831f076e) (w 0xd04109847d01de 0x14431d80cd01d2 0x118c24c81fb0856 0xc4c28d8311037a)) (q (w 0x2ac2bb8533056e 0x4941c68091055e 0x4e200dc38d055e 0x11d403d82570042) (w 0x1442838071013e 0x80431d83090632 0x9f4094848f03f6 0x63c05c851b0522))))) (q (q (q (q (w 0x13bc2c685250662 0x6c2c485650b02 0xd8404882af0156 0x16da00dc38d06b2) (w 0x6c2bf8021824a 0x6e1ac82af071a 0x6c04fc0770199 0x6e1c68359055e)) (q (w 0x9c03981370c75 0x2a626e8051003e 0x2e618485f90a79 0x2e413e81c50c8d) (w 0x150416583c109ba 0x152c1f485490a72 0xaf2074c01b071a 0x3fc09640ef85f6))) (q (q (w 0x2a209bc01b0b2a 0xe4410782c7058a 0x16e4054c091051e 0x2a209cc5c50a12) (w 0xe342db85030b7e 0xc3c2fc863a8153 0x5fc23c827d0612 0x7143d5418f8382)) (q (w 0x41c3be418f831e 0x63c01c8141022e 0x47408586750706 0x2a419e83c109ba) (w 0x3a400d838d0272 0x902054c4f5026e 0x14cc2a482b7042e 0x1502074c0a90036)))) (q (q (q (w 0x8ec083c28104fa 0xe4400b85f90612 0xabc00d828f071a 0x41a00bc0e90152) (w 0x5b413e40b98172 0x41e0bf81c081d3 0x14a414881cd01d1 0x5c2d685ab0b42)) (q (w 0x2a4157801b071a 0xa0a00dc3d3002f 0x2ac0ea8793077e 0x6c00b80670c76) (w 0x2a603382a88037 0xe432381d7025d 0x2a41e084dd023a 0x2ac23585a306ba))) (q (q (w 0xc8a054c0d70b6e 0x1e4c05484e10cae 0x35c31d80ab03e2 0x5e00d801700ce) (w 0x4200dc01f0021 0x5c273401185f6 0xe541eb8184802f 0x4742a587510ca2)) (q (w 0x2a403480348153 0x196c156835f09ba 0x108429d854b0a82 0x88c07a84dc806b) (w 0x18ea054c26b0f72 0x2a42e982210582 0x16e415682c700a2 0xd2054c4290b1a)))))) (q (q (q (q (w 0xd1c26e40e9858e 0x3a402886650f72 0xd405483ed0c76 0x64410e844681d3) (w 0x9c0f581fd008e 0x161c05684dd02ee 0x7c00280510442 0x3a4277820f058e)) (q (w 0xd405483ed0c76 0xb1c40040358356 0x11640c98178808f 0x88c1a18029049a) (w 0x1642e9826b08da 0x14d4023830100be 0x188421084290a12 0x2004326866d055a))) (q (q (w 0xc2437c83048053 0x9ac28582c700a2 0xb1c02882210a62 0x188c400802907de) (w 0xa601a866d0c9a 0x142a01ac37d0c71 0xbc4056404788de 0x1c5a023c04700d2)) (q (w 0x1d44328839507ae 0x137408e804700a2 0x163c3f9862f06be 0xa42be85ad0b42) (w 0x243e340298842 0xab41df81670a16 0x2342a184e30a82 0x11e01a84dc8013)))) (q (q (w 0x53c2eb82c502f5 0x2601480ab0012 0x27c30a81e3008d 0x242b5857d0a7e) (w 0xc040a540098052 0x49402cc615008f 0x5c2a5851f0502 0x2401483bf0212)) (w 0x2fc01708ba 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1787947744971800582),(1,14161666199),(3,128654806835287),(4,38385880453670559882460406343423754271),(5,2231312664056356490545854004060174),(6,19608445667501923806216076131916431392),(7,171),(8,69823399115025767599431706),(10,145657469609199642671983077534381105168402),(11,1040451373173202975),(12,299617459219596615550576746528),(13,1040449725315358735),(14,102262501171310),(16,67078128926799),(17,8523364152535621886146),(18,87971601793039),(20,38385880453670557521277164908601147423),(23,355801964828868615),(26,8671010152822322094194),(29,977399330331181209),(31,121510733349058),(32,1892547),(33,15704932475),(34,67078129066031),(35,581901638468655514400810524703),(36,8671010166568365187224),(37,34456525915544701768908806),(38,7527172408662136397973),(39,508942496047685664),(42,35666890756857258307739673),(43,819738700904136727),(44,4685776416520253349852291071926303),(46,391845606865551379),(47,4685776422567206602551494678151199),(50,8523391175782854901954),(51,1761313),(53,118205755318287),(55,10604118049),(56,121509458231453),(57,1040449725315334286),(58,71031550081268931524673568),(59,119860592762970),(60,126456051916854),(61,17594266632206),(62,15436537953),(63,8597155625830064529556),(68,85769423691809),(69,4353724365610353369110),(71,549502384041549871),(74,118209983725691),(77,120409610993822),(78,119859250684016),(80,118207567044679),(81,1687630),(82,13020651677),(86,1040432130981806222),(87,542281209871170356056636514318),(88,4464544447139758333984),(89,1053962171786944566),(90,806209208243904534),(91,247715023680618510),(92,38385657297646106966366154704464330784),(93,8080592748572950347890),(94,986403780672684226),(95,279804674422274725315143262222),(98,13825605713),(100,1400910),(101,10469253151),(102,8188248174),(103,126458467835994),(104,963800558974787610),(105,13020282926),(106,107212988088353),(108,10470228001),(109,126454307012641),(110,10470162465),(111,113256207884352),(112,96217938911265),(113,968387732626915470),(114,1053968770467315830),(115,126453501706273),(117,986406526230118514),(119,65591863557932041686474778),(120,35),(121,737845512785097024938428432422),(124,1589415),(125,1589419),(126,69520835506141545387188306),(127,227),(128,11031603344631304355874),(129,8670956116774760267930),(130,8670987644721400709314),(131,508942495779127313),(133,8523413677836462317683),(134,118761685803158),(135,53332220182560),(136,98967590600871),(140,71031291376486438624559135),(143,8670956116774357254286),(144,16376160370),(145,1035927981598785678),(146,67078129066063),(147,8671010165468115255410),(148,531455546046693398),(149,70730683825120790693068942),(150,127008761372879),(152,1062978720179241074),(153,927848736225615887),(157,1035927977369919527),(158,67078330368055),(159,126454038265912),(162,549499631370035223),(163,1053948977983373466),(164,1053944579131490446),(165,69820004526785198222139414),(167,8043708259925788049435),(168,981886983952359457),(169,128655142379632),(170,8670956121173276508274),(171,62266395036626552388706336),(174,4198909435006787090463625127919647),(175,571993285550291120612016652319),(176,495422350444281870),(177,495422350444249102),(178,71637525750265306158555250),(180,102815747006621),(181,542253404097739906864235372566),(183,549504033107746863),(184,117269494144196338226946082),(185,531473140380385302),(186,120410080534685),(188,36876185511350615042121759),(189,95665699864689),(192,272373105841875619952715841550),(193,29319845736439718850330655),(196,8670956121173276180594),(198,8486434619096563007647),(202,17594266632214),(203,102816619585650),(204,119858982183022),(205,842273197286178931),(206,15436013683),(208,549504033309073455),(209,851246854389030944),(210,113257885909039),(211,128657491148910),(214,294663884419202946561789394975),(215,4390617853758443618327),(216,8523328116583991533599),(217,531455546046693414),(218,128658296488054),(219,531455546046595094),(220,531454995955236886),(221,4464575984431777832985),(223,6715326473150562754586),(224,35737886392352),(225,272366455864284397522408169486),(229,128650578870327),(231,4766938221730504733202942062174230),(234,113260301500449),(236,14429905055),(237,113812741693455),(238,13020618911),(240,128650780237934),(241,304567404733485990960005644319),(243,8043618172537527869462),(244,1058452577610752154),(246,1053968768856645742),(248,102265185058849),(250,67078129066087),(251,120410617389210),(255,1012665177679282912195445588002),(257,2914833287466285522969),(259,304564381902401096526481186848),(260,35738154893344),(261,508942495175229478),(262,1040449721489907826),(263,409860003831472142),(264,128657491189824),(266,355810211233259542),(268,436866758121570326),(269,113809185431598),(271,14315123814493904920648),(272,1058472920454709362),(274,194621209395299),(279,100066161795102),(280,67077927714880),(281,508950743660150798),(282,67078129066091),(283,117655932395630),(284,126456052006959),(289,118210050646062),(292,117655932444782),(295,117655932354656),(296,70730646931632093517963423),(297,145657470359732989718342727961833950560262),(298,292183168969494213206999293974),(300,1837523629186318408),(301,1751918947952836614),(302,127008761258150),(303,292751570045681678),(304,544983387358937113),(305,63229301415995),(306,36574175471427284665638967),(308,1315893708070590905153562187441711967195283462),(310,8670987648019868377263),(311,1058470170803527726),(312,14351814606019314769930),(313,8670987641972487307438),(316,71032915316054894205354027),(317,67078330368103),(318,302093037066712476841127903264),(319,4501442453181932240922),(320,102266795671609),(322,8670811923511693918240),(323,571964872509834101765802745878),(324,8486322012607902048303),(325,100063746351214),(326,1053962167491870784),(328,302093943761077187263253110816),(329,981886979790856219),(330,963870386419859479),(331,544983388365709337),(332,4353895519991332724758),(333,15772434627),(334,67077927714871),(336,126452025442351),(337,102814739865633),(341,100061396852759),(344,119859250684000),(346,4464621029225151258671),(347,12214730809),(353,34458297014635613919461382),(355,409860003831472150),(358,67078330409070),(359,120410953375858),(360,391221394537554136215129939994),(361,117661972979827),(363,1053968764561678383),(364,1053955574985515066),(365,1058470169796796570),(366,1053944579600859190),(367,124259109585010),(369,851247953900666912),(370,129207382008010),(371,119859250683968),(372,55011954472535414842589214),(375,990912328974418034),(377,360331405596942367),(378,67078128787503),(379,85214298890254),(380,8671005645374336917646),(382,126458199490670),(383,10604478497),(384,8671010108833265868823),(389,7932978218497321877542),(394,1040445323443552342),(395,129207382008015),(397,510086307918688286936800813088),(401,4243142982560129671199),(403,1687663),(404,71032914811562114064572442),(405,119859855089787),(406,12215058489),(407,13893034107),(408,113261912113209),(409,909359),(410,581901638136478982848580419615),(411,4442367672172428807261992662589454),(412,1884343),(418,537330964339471369891859390490),(420,13087203431),(421,70730203781850436070662176),(422,571993285587427803139313762335),(423,129207314784410),(425,1053945127813472379),(426,113813011087375),(427,981886980864598043),(429,4685689741374505755916803040870431),(430,10604445729),(435,463918595744325646),(436,391843406298734606),(437,14631256187),(438,1017933926738837618),(439,544988887400505376),(440,4464621025927757422624),(441,120410080764061),(442,12483256435),(443,8375353294700285845542),(445,120),(446,129208120270962),(447,15705358563),(448,15436898419),(449,15705333875),(452,1058466322848489614),(453,127008761389254),(454,14630740083),(455,2474753587291223978450729214271520),(457,4464621029227030503494),(460,3800470679781707800623),(462,974903),(483,128657491091546),(487,544988887064903712),(490,15435948096),(493,134155586650226),(494,1035941171509780551),(495,124258908258418),(497,124259244089458),(498,1058472918307479666),(513,128655343607866),(514,4464580493531110973495),(521,14610375311811408511034),(523,549504032168222767),(530,4169256924873861890073),(531,120410953236594),(533,85769423659067),(537,1035945575864393792),(539,128658297176175),(544,3837386685927263756335),(545,4169459592354651783182),(546,3252579),(548,101),(549,391843957598109727),(550,1294366),(552,1884262),(558,112),(561,391843406298734618),(562,3579078213603831308302),(563,508960089509019662),(565,10604380193),(568,15704481907),(584,129205704024239),(593,12550856818),(595,13960339651),(596,1035947773546389627),(597,7895751452434283102240),(598,15705063547),(600,1179681),(609,15436013623),(611,544971293066715168),(613,15436537976),(618,127006613627055),(622,1425454),(624,1490998),(626,1523770),(627,64),(630,963872580207853600),(634,1785946),(638,4538444013425616412704),(640,1917034),(642,1017928977057505394),(645,508960090113040416),(647,15705260155),(648,96217938911248),(651,15436464239),(652,15704899695),(659,126458199982199),(675,508960090112991264),(680,986407080079966322),(684,15503646879),(695,127008023109826),(696,100063678832697),(705,986407080079573106),(712,14362542169),(713,1058472919582457970),(715,128657491779707),(717,14362271856),(718,1058473471284396146),(719,963800558974787598),(721,13087522849),(722,17594266599438),(747,981897980947685454),(749,508960089509019718),(750,15436726383),(752,113813010628689),(754,126451421356128),(757,1058459725644046478),(762,2007146),(764,127008090284239),(774,4464621008333423632416),(778,128657491705979),(779,126458199482487),(780,15435948139),(781,15436791927),(783,4353683833214512390166),(785,14362787959),(786,15436529783),(787,927841585306673206),(790,1589427),(794,4464643552723061112888),(795,544997684231733304),(797,1753174),(801,96),(805,14765744323),(806,113261912449102),(807,117659958960192),(810,117659958714422),(811,12214599737),(812,14362271840),(816,7600878300365559554063),(820,932341340804694166),(821,12214788160),(822,12214788192),(824,15436636271),(825,8486340029205837258813),(826,15503745190),(827,1892546),(829,8486340030308973068315),(831,1884271),(837,1053944579064004651),(839,544971292731113504),(842,120409073991837),(843,1035927976296177703),(847,113810124955694),(848,71032730763036967359168671),(851,118211594494102),(856,553978492321464352),(858,15705161839),(866,1040449725517127830),(868,129207784661197),(874,698105774689484831),(889,4169428084752130891850),(891,968390482211307670),(902,128653464518689),(909,1035947773545898086),(910,113259361976353),(912,3357699267022003896351),(916,106665245892762),(919,113812809629815),(920,100065759207481),(924,986403780672577695),(926,128655075172406),(929,508942495779250208),(933,1035946125889749142),(939,113812541137055),(940,13892968607),(941,927828388952268815),(942,53332488683552),(943,8338914727845095194738),(944,986391134678106271),(950,1040455772025569327),(952,1058466322915647503),(959,4464621029224748613657),(966,128656685785152),(967,8486430115490425069607),(968,128658296397871),(969,119857371365409),(971,14631010397),(973,1035927977906790439),(979,128656685785135),(989,15705358447),(991,819740898450939932),(992,927841584031473721),(995,53332488618016),(1002,13825335343),(1007,8043744286519219970071),(1012,126456051982451),(1013,15704481851),(1016,1053955574985613390),(1017,119858982215770),(1018,128655343706232),(1020,128657491189880),(1021,1053944579600900150),(1022,7600896314764337471503),(1023,981886983952359454),(1024,102266796171322),(1028,12214788208),(1034,8670987648569691291822),(1036,126456320417850),(1045,126456320352314),(1046,15435948128),(1050,128655343706208),(1054,15436021871),(1055,4169428084752130891790),(1056,4464621008332886638617),(1061,83569393803297),(1065,10603995169)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577857,get4 s2577857 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577857 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x149406683290d69 0x2ac02f814f0bae 0x5c22e80090052 0x73402c80cc80bf) (w 0x17c03b85ad0a52 0x117400b80290012 0x7c02880e28013 0x16dc125820f0432)) (q (w 0xa62a483570b36 0xdec1f6812d0c75 0x166004801706fa 0x9c12d8547043d) (w 0x1374176818300b6 0x1403980ad0c76 0x79c2328051003e 0x13942e285090b72))) (q (q (w 0x1605580090052 0x92c107801f0255 0x16400283ed0c76 0x1627a800909ca) (w 0xa608e86750069 0x33201ac32f02f6 0xd6c19780598806 0xcbc00b845d006a)) (q (w 0x16aa02fc0050012 0xf1c0664035806a 0xcbc00b803500d3 0x1602f80050012) (w 0x3ba01ac0390255 0xd1429a40398e5e 0xd3415382b90032 0x19b401c803509ba)))) (q (q (q (w 0x188c2fc872f1012 0xe2c1be87f30122 0x188c400872f0bf2 0xd60028009002e) (w 0xa042a480470171 0x14004854b0a3e 0x14ca01cc017006a 0xe400b8005066a)) (q (w 0x1419a8534808f 0x15c202fc039002e 0x9f202fc05f000a 0xca4039c52b0caa) (w 0x4b402f80910822 0x5c1be8039008e 0xe601a80050012 0xe430a803500b1))) (q (q (w 0x1440318314808f 0x14d410782c7003e 0x17e0af873080b3 0x17c13e82350b69) (w 0x5202fc5f90612 0xacc02d825903fe 0xf3c163827f0686 0x14b426f85310306)) (q (w 0x73432b81d103a6 0x1c8403940158122 0x16402f863b002a 0xd4002800908ba) (w 0x5602380390c2a 0x4b431d814b0521 0x16ac1be83010b42 0x1a201cc5ad039a))))) (q (q (q (q (w 0x5429480390c2a 0x5c0048005006a 0x2ac0f8400589ce 0x9e40b04009800a) (w 0x13741df81770066 0xdf401481d50b6e 0x52200ac0d70156 0x13740c0811d003e)) (q (w 0x1c3413582d102f2 0x19c31d80ab03aa 0x52201ac4110122 0x1ad401a4039823a) (w 0x1400b8009002a 0x2600280ab0f26 0x2ac0ea81510041 0x2400280670c46))) (q (q (w 0x1fa004c00501ae 0xdf42ce825d009a 0xee40984015824e 0x46c1058111026a) (w 0x9cc00a83e50226 0xd742d185b709ba 0xbfc063837d0052 0x1406b80170156)) (q (w 0x8d438640218012 0x19c2db8659006b 0xcbc00280d70156 0x52010c0210012) (w 0x7c2f5844b0226 0xa4c32b8063016e 0x31c1ae85a308d6 0x35c00b80ab05fe)))) (q (q (q (w 0x18ec01084e10012 0x16da004c00500ce 0x188c06b80ab006a 0x84004861500ce) (w 0x214c2aa4009800a 0x1600280090156 0x492004c2970915 0x14ec1ba854b07d2)) (q (w 0x49422e40158a92 0x54205837b07d2 0xfb417a40158146 0x861878254802f) (w 0x20405d80f904b9 0x1ec1be86c90136 0x137401980050156 0xdea01ac0150052))) (q (q (w 0x18ec31182ab0042 0xdf400280350ebe 0xcc05f4021802a 0x16bc27b802909ba) (w 0x52c09240298b6e 0x19b429586570602 0x842dc85b70052 0x18b41b64015802a)) (q (w 0x5600a80a28043 0x1782014c0ff0215 0x2fc1e0838f003e 0xd62a184e30a92) (w 0xe3c0e182a70ee1 0xd422e83c102ee 0x13741bd832f04ee 0x105c00280150052)))))) (q (q (q (q (q (w 0xdec1f4802909ba 0x18ea014c015065e 0x8b403240358646 0xdbc31d4047825a) (w 0xc5c13b8341008e 0xb940238034809b 0x1342a0852b0cae 0x5413b802906f6)) (q (w 0x3242c94029800a 0x5414782770052 0x4200ac4e7000a 0x92c19081030102) (w 0x6842c440118bf2 0xd60e682868053 0x11e12382bb053d 0x54026c0d70c85))) (q (q (w 0xfa40f0401589ce 0x1a2c019844280b3 0x16426e858d0baa 0xa2c00a83830216) (w 0x5435a801508e2 0x1643c6823080b3 0xdea02cc01508e2 0x17e00a8471059a)) (q (w 0x1961c1810b0a31 0x1752034c3230a61 0x1172039c5d30776 0x1cc0e680690776) (w 0x1cf409684030c76 0x541c1805f00ca 0xbba02cc4e700b2 0x1d740ca83410102)))) (q (q (q (w 0xb3c18486c500a2 0xe426e405f8bf2 0xb3c057801f0ffa 0x13b416c853b0156) (w 0x14ec2a08549055a 0xe60028059002a 0x196055809b09a9 0x1a6055809b084d)) (q (w 0x5e1f680170051 0x5c3f881e302a5 0x19426e80690c76 0xdec02c8015000a) (w 0x19c12740178072 0x75406b83c5081e 0x2ac00b81f10e1a 0x1440944017802a))) (q (q (w 0x4f4021820d030e 0xd603180348053 0x13841f781cd0051 0x188c01a84e08053) (w 0xdec02c80290c76 0x5e00a86b5002e 0x922014c16b0329 0x146201ac32f0ade)) (q (w 0x26c00a803509aa 0xdec00280170156 0xe611a85b6806b 0xfbc27040658b6a) (w 0x1a400a82dc80d3 0xa2039c37b006a 0x1de0318029861e 0x5c02f863b00e6))))) (q (q (q (q (w 0x1641bd803500d2 0x20d40324005800a 0xd40348015000a 0x103c01c400586f6) (w 0x140f8870d01ae 0x541bd803500d2 0x18ea002c4e70156 0x67400e401580ee)) (q (w 0x5e002867f000a 0xd600288190199 0x2442d6827b0b4d 0xbf201cc005006a) (w 0x20425b835105de 0x7dc33d4059810e 0x20430b83eb059e 0xe401a8059019a))) (q (q (w 0xd600b80050156 0xbc000403986d6 0xea40c484130a76 0x20c03e875f06fe) (w 0x1442a084a5010a 0xc9416780eb03ee 0x1502000c4e30102 0xcbc29d854906e2)) (q (w 0xe42a580010c76 0xbe0028017006a 0x15241d284050a81 0x431d802f0a3e) (w 0x5c002854b0a8a 0xce2000c0350072 0x1efc358402f800a 0x18c14c858c80b3)))) (q (q (q (w 0x173c3fa853504ee 0xc3c07e40658842 0x9dc263853080e7 0x13f4295407380e6) (w 0xafc31d806500e6 0xd440fb833b05de 0x21c0f2802f00b2 0xd401c8001081e)) (q (w 0x5c00280ab0102 0xd631280cc8003 0x16ca01cc0050996 0x1406683eb00fa) (w 0xe600280350072 0x6543ef84a90129 0x139401c84110952 0x2f202cc001000a))) (q (q (w 0x1d2a032c03b04ea 0xa3c167819500a2 0x18ec155819480e7 0x4002807300ef) (w 0x1ce00b8059005e 0x160c3538065091d 0x5540ca805100a6 0x2ac04d82cf09c2)) (q (w 0xdbc1a0831680cb 0x1cc032807680ff 0x5c02c802f0002 0x1fec3af80d080cb) (w 0xe4017806506fe 0x5c002800100b2 0x4002882a8003 0xe603e882c805f))))))) (q (q (q (q (q (q (w 0x16621583bd0ce5 0x9140b28071083d 0x14400f80e30246 0x1642fa819500f6) (w 0x145c2ee820903f6 0x2443dd86710c32 0x6fa02cc079039a 0x20b402c863b0522)) (q (w 0x5c41e84230156 0x244000800500f2 0x401c80cf005e 0x1fc416402f800a) (w 0x17743dd81550c76 0x441e80ab0136 0x600b802f000a 0xda4040801f023d))) (q (q (w 0x4273400588c6 0x702000c4e7009a 0x8a00bc1c902fa 0x8e18183050592) (w 0xbe2d281db021d 0xec01140398362 0xc31683de8047 0xee03f863a8007)) (q (w 0x12a026c0f70585 0xb40dc81b7033e 0x6542d28013022a 0xb6116829a8027) (w 0x12e11682290d41 0xf202cc14309b9 0x56428b403d82b2 0x1c60ac851880cb)))) (q (q (q (w 0x1372039c75709b9 0x144426e407784da 0x21633484dc8107 0x2052043c25109b9) (w 0x5640a3408d82b2 0x25616d84dc8123 0x137204dc75909b9 0x7a426e409f831a)) (q (w 0x2ae24884dc8153 0x1372056c0e109b9 0xcac26e40af85f2 0x2e6033863a816f) (w 0x12fa046c3770119 0x132205dc3bd04c6 0x1ffc31a830f084e 0x130c26b80bb03ea))) (q (q (w 0x134c26d84cd098a 0x2ee0d58001045e 0x9dc1d7841b05c9 0x19fc06640bd8702) (w 0x2f605e838d0986 0x2f42ee84c30039 0xee0aa803a803b 0xa8204dc09b0175)) (q (w 0xec04e40bd8986 0x12c00e80bd0c1a 0x2c404d84e70176 0x36a01dc09b09ce) (w 0x12e13b81750c6e 0x73402586370e35 0x22413b81748097 0xc3c150804b013a))))) (q (q (q (q (w 0xac2025c0b90986 0x1a5c2f280cd011a 0xec02585b30b6e 0x130c0d5809b00ca) (w 0xee1bd84e70176 0x734083808301a5 0x117405d802d09ce 0x12c05680d28097)) (q (w 0x12e1bd802d0176 0x33417384270955 0x130c2a6855501be 0x1d0c02540658bba) (w 0x7403281cd08ba 0x10cc15a40658076 0x1172041c55b0abe 0x2e4041845104ca))) (q (q (w 0xec025806500ce 0x15fc2f284408107 0x2e404185b30b6e 0x196025803b00ca) (w 0x152c0d582070471 0x158c2ea81770b9e 0x17402683988107 0x2e41b380310056)) (q (w 0x173c3cd82ad0106 0x152c2dc858d0baa 0x6ac01d804b00ca 0x2200ec01d0752) (w 0x1b5431d40098866 0x154c187800c8057 0x72006c5630aaa 0xdc42a7403b8cee)))) (q (q (q (w 0x12e2b185550abe 0x7600e80410075 0xee0b9823d0ed9 0x332026c2470ed9) (w 0xb84169405d8666 0x1961a881f7014e 0x74280839d0469 0x139400e87eb08ba)) (q (w 0x6000844c803b 0xdea020c0410ced 0x11c01e408387da 0x9dc172803f0712) (w 0x18b41ed403d805a 0x201fc12101fe 0x11e00e84e103ba 0x42b6855900f9))) (q (q (w 0x600e84e1008e 0x1f04142401d83be 0x119a03ec001008f 0x176c11f863b00d6) (w 0x236035807a8113 0x66c08c80810c76 0x402c853309ae 0x22432b82848137)) (q (w 0x26c03e800105fe 0xed41338277019a 0xe0434a82ff0c4a 0x1f600084e700b2) (w 0x14bc2e781cd0509 0x1a5417f807d0113 0x1f600084e700b2 0x413b80ff04dd)))))) (q (q (q (q (q (w 0x11e00080470137 0x8fc18485510c75 0x2761c9850b047a 0x136c21381190c75) (w 0x422e809d0a6a 0x89402386430112 0x1a5420982ff088a 0x139c02c83a9064a)) (q (w 0x74000803500fa 0x11e04d85dd0672 0x7b203ec0a90001 0x16400040898f76) (w 0x25e04b800080b3 0x204cc0990001 0x24c000409b83de 0x2760f980008127))) (q (q (w 0x2053c2050001 0x65c00040a983f2 0x2ee28280008163 0x3ca03bc0770001) (w 0x24400040bd803a 0x25604a80008123 0x2064c1690001 0x1ce4000407580ea)) (q (w 0x3462518000819f 0x2069c19b0001 0xa1400040d786a6 0x2ae055800081b7) (w 0x206fc7610001 0x29400040e18546 0x38e3948000814b 0x2074c2430001)))) (q (q (q (w 0xdcc00040af815e 0x4e00e80128003 0x6d200ec0470111 0x12b406640eb8c4a) (w 0xdfc3dd80210a4e 0x10a00ec01d008e 0x72023c4710162 0x143c075401d8672)) (q (w 0x29417f40b180b2 0x7600e80b0814b 0x2a600e862d0151 0x1e41ea81cd01b5) (w 0x18940da837b006a 0x1e6316809c806b 0x20403d801f015d 0x8bc03a84c08163))) (q (q (w 0x10a03ac0a90162 0xd403a80790136 0x190c429801d0152 0xd61c08076803b) (w 0x1da00ec3390039 0x26404a407581fe 0x1de00e83810112 0xd601a869f015d)) (q (w 0x740748077010e 0xe3401a80e480f3 0x1dc03c80e90c36 0x3a40434035803a) (w 0xdfc001808480ef 0x7401a809900fa 0xc21b82fc8007 0x7404c807d01d2))))) (q (q (q (q (w 0x7404c807d095a 0x16404f801c8007 0x1dc01ac00300ea 0xbf202cc01d0006) (w 0xd402c843701d2 0xb8c0714059803a 0x2cc3fc81cd01ae 0xd400180590422)) (q (w 0x3843214003803a 0x31c05680c1006b 0xe19c801d0006 0x158a00ec1a309cd) (w 0x14430f40098012 0x18b400e809c80b3 0x7607d837b09c2 0xa84001c6770005))) (q (q (w 0x3ec06940758fd2 0x53408080bc80ef 0x62c0e381b280f3 0x196053806480fb) (w 0x1a3c0b88271036d 0xcc42c084ef00fa 0x9e01380330eb6 0x1f626b82e90981)) (q (w 0x204046802b00ed 0x13a015c07700ea 0x5dc00b820b00f2 0x130426b8743038e) (w 0x133c26983cb022a 0xea4001802b0972 0x14ac03f8534802f 0x1ec03586610c76)))) (q (q (q (w 0x5c25e8075071a 0xb5c03b80810006 0x1a3a00bc7e90006 0x153c2c6802702b6) (w 0x72a013c03307ea 0x58a015c00300e2 0xac2704033828a 0x13e03e80028057)) (q (w 0xd3a03ac1a50005 0x1264011c02305ee 0x1440298743071a 0x2a03cc5a50006) (w 0x7340bb85090b8a 0xc3ea8079056e 0xac02783f500ea 0x2e027859f002e))) (q (q (w 0x14402980230915 0x13c14e838d0b4a 0xac00580030faa 0x9c027859f002e) (w 0x122005c003009e 0xcc2d240118022 0xe340ae83c102ee 0x572008c3f50022)) (q (w 0x139c008806b008a 0xfd400b802b0006 0x32008c00b009e 0xfd41c88003007a) (w 0x5c0158557051e 0x36008863b0016 0xf41c6808f02b9 0xfd400b802b0006)))))))) (q (q (q (q (q (q (w 0x2e006800b009e 0x1382006c2150005 0x144050400b8016 0xab410a850b05e6) (w 0x5e33b83388023 0x25c032400b8016 0x2c03380c705fe 0xc022806e8047)) (q (w 0xe3400580b907e6 0xdc258400b8046 0x1dc04c81988047 0x3ec06f40278016) (w 0x8da015c00b0c5a 0xe34013800b03b2 0x2e00183330056 0x9e3c7808b091d))) (q (q (w 0x8e06380230181 0x24c06c402b806a 0xde03682208067 0x117401b8743027d) (w 0xd7401bc32d0016 0xdf401d403d8006 0x188c31d800b0006 0x4fc3a181568077)) (q (w 0x164401d835d065a 0xc01e863b052a 0x1484101854e8077 0xea01ec48b0982) (w 0xf4001403b802e 0x1163a1845c807b 0x138201ec35d0079 0x10c106818700b2)))) (q (q (q (w 0xc3d3832d019a 0x10942c440438016 0xa54006848f0a4a 0xd74001803b0086) (w 0x189c00c4043807a 0xc0d6866d0a6a 0xc22e831b08ba 0x6601e835d0086)) (q (w 0x14437b82cf034d 0xdfc1f187a7001a 0xc005803b0032 0x14c009403b86ba) (w 0x123c29285850087 0xd74001800b0076 0xee00c86250032 0x1492006c2950019))) (q (q (w 0xa54293800d004e 0xd7400180190076 0x109426b400d807a 0xf40068481097a) (w 0x3600b800306ba 0x19c2a7850b08b9 0x122c2aa8563063a 0x36404980908033)) (q (w 0x240e7804b0006 0x6431d80570ac6 0x122c006800b0aaa 0x77400640098a42) (w 0x19c02240098012 0x3619680030012 0x12641ee82970ba9 0x212c00187430a66))))) (q (q (q (q (w 0x2400186770512 0x344006863b065a 0xdc00140098016 0x156a006c00b01a2) (w 0x154a00cc5210086 0x15543278055000a 0xc260848b0a42 0x2c00480d10c76)) (q (w 0xb7c0268104800b 0x2c068800306fa 0x175409d8260804f 0x1d0c01bc5330932) (w 0x18b4013403b8c76 0x14196803a804f 0x9c00580d10006 0x158a002c00d0012))) (q (q (w 0x122c290855b0376 0x3631d832d0e86 0x14842aa8053005d 0x92c06884c10916) (w 0x11743a185f90612 0x24068832d0006 0x64245402f8016 0x34431280030982)) (q (w 0xcb400187430016 0x1174017800b01a2 0x148401c85548033 0x1a017c0d10982) (w 0xc038816f016a 0x14cc4208534800f 0xbc0038003090e 0x1414a863b0b22)))) (q (q (q (w 0x34400c8623065a 0xda002c00b0012 0x18ec0018005001a 0xd7400580d10032) (w 0x1e0058020800b 0x188c034805f0b71 0x12b2006c00b01a2 0xe740668009004e)) (q (w 0x1c400580d109c2 0x660048003004e 0x344196877f0abd 0x156c2b1848b0016) (w 0x11400140198032 0x6400580d1065a 0x6401980228033 0xa002c009000a))) (q (q (w 0x16cc004c00b0026 0x2c2fa803e8027 0x5bc00140198752 0x8e0d7825e8043) (w 0xc02f80110a9d 0x158c2af80150016 0x1932005c5550cd6 0x84404800d035a)) (q (w 0xc038800b095a 0x193400d80228017 0x188c40481ad02ee 0x2c273834b0042) (w 0x640018071000a 0xdfc003400b89c2 0x173a003c0190016 0x18c31280290012)))))) (q (q (q (q (q (w 0x1c31d80630026 0x12b2003c00b0c4a 0x14d4297827b0032 0x640018791000e) (w 0x1e4414640078016 0x2c31280190006 0x143c0b74009800e 0x6400187910012)) (q (w 0x13c003800b0c4a 0x20fa001c0a5002e 0x30422880a3003e 0x190c31d800501da) (w 0x19c33b845d006a 0x16001801d0056 0x3141b380930049 0x1407380dd0e3a))) (q (q (w 0x7406380b90056 0xc0ee86770006 0xa002c22b0007 0x8a40014007844e) (w 0x15b406583368013 0xc002833f012e 0xb4001400b8012 0x1f1c0648796801b)) (q (w 0x8fc18585668023 0xf7c08a81870466 0x108420480bb0a46 0x1042b9845d0aca) (w 0x1407f80030ad6 0x561a480028027 0x2c15680130199 0xc9c22e85650ada)))) (q (q (q (w 0xc0208573002a 0x2e00184c50266 0x14403183070acd 0x148c04080cb0432) (w 0x2dc023833f0002 0x1c002856d0156 0x1f1a000c0090006 0x192c04b83410196)) (q (w 0x24001856d067e 0x40664013800a 0x1042b98015064e 0x6001800b098a) (w 0xab4005c0cf0021 0x159422e80010ada 0x240028003001e 0x30c02882688023))) (q (q (w 0x2e441f801f0062 0x15942b68011018e 0x15cc00a832708ba 0x4067856b0082) (w 0x14001844901e2 0x1bcc2b640118012 0x3a42ba856704d6 0x33c2b580110156)) (q (w 0x117402085730002 0x1400480030aca 0x4600685968003 0x117426280bf09cd) (w 0x168c07884490006 0x1c00083550006 0x4400140158012 0x3c005856c8023))))) (q (q (q (w 0x2e00480050006 0x400582a7094d 0x2e00a80b90006 0x44005808300b9) (w 0x140048015019e 0xc0398000800b 0xa94000400b800a 0xa7a007c009000e)) (q (w 0x1e0048001000e 0x1402004c00b0899 0x7c007400d801a 0x4002821a8023) (w 0xa9c0034001801e 0xc24028810c800b 0x3542b6810f0b4a 0x1400880090006))) (q (w 0x94a003c0010016 0x15ac030805b05d6 0x4c3e385a5061a 0x159c06a856d021e) (w 0x3400480f1000e 0x1400880030892 0x10016 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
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
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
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
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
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
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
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
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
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
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h67 h69 h73 h95 h126 h128 h184
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u124 := (R u128 (R u127 (R u126 Z3291 126) 127) 128)
  have u120 := (R u128 (R u127 (R u126 Z3292 126) 127) 128)
  have u112 := (R u128 (R u127 (R u126 Z3293 126) 127) 128)
  have u96 := (R u128 (R u127 (R u126 Z3294 126) 127) 128)
  have u206 := (R u184 Z3826 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3761 u212 212)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have good : Claims4 f s2577857 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1503,(R (R Z3093 u64 64) u188 188),(R (R u1 Z18 1) u2 2)⟩,⟨Z618,(R u34 Z1916 34),Z3919,Z618⟩,⟨(R u18 (R Z900 u2 2) 18),(R Z2218 u111 111),Z4008,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1211,Z2538,Z4106,Z1211⟩⟩,⟨⟨Z302,(R u34 (R u1 Z1663 1) 34),(R u63 Z3237 63),Z302⟩,⟨Z701,(R (R Z2008 u111 111) u119 119),Z3943,Z701⟩,⟨(R Z966 u67 67),Z2258,(R Z4035 u96 96),(R Z966 u67 67)⟩,⟨(R u18 Z1299 18),(R (R Z2646 u119 119) u123 123),(R Z4124 u112 112),(R u18 Z1299 18)⟩⟩,⟨⟨Z404,Z1766,Z3488,Z404⟩,⟨(R (R Z774 u95 95) u111 111),Z2065,(R Z3966 u96 96),(R (R Z774 u95 95) u111 111)⟩,⟨Z1053,Z2329,(R Z4056 u112 112),Z1053⟩,⟨(R (R Z1392 u95 95) u123 123),(R u63 Z2815 63),(R Z4146 u120 120),(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨Z530,(R u98 Z1836 98),Z3854,Z530⟩,⟨Z793,(R u98 Z2152 98),Z3984,Z793⟩,⟨(R Z1153 u151 151),(R u63 Z2394 63),(R Z4076 u96 96),(R Z1153 u151 151)⟩,⟨Z1455,Z2965,Z1455,Z1455⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u63 Z1560 63),(R u63 Z3136 63),(R u1 Z101 1)⟩,⟨Z622,(R u98 Z1938 98),Z3924,Z622⟩,⟨(R u82 Z906 82),Z2223,(R Z4013 u124 124),(R u82 Z906 82)⟩,⟨Z1236,(R u98 (R u82 Z2577 82) 98),(R Z4110 u120 120),Z1236⟩⟩,⟨⟨Z315,(R u98 (R u65 Z1692 65) 98),(R u63 Z3241 63),Z315⟩,⟨Z723,Z2013,Z3948,Z723⟩,⟨(R u82 Z997 82),Z2285,Z4040,(R u82 Z997 82)⟩,⟨(R u82 Z1334 82),Z2700,Z4128,(R u82 Z1334 82)⟩⟩,⟨⟨(R u1 Z421 1),Z1780,Z3613,(R u1 Z421 1)⟩,⟨Z779,Z2091,Z3970,Z779⟩,⟨(R Z1074 u69 69),Z2342,(R Z4061 u120 120),(R Z1074 u69 69)⟩,⟨Z1399,(R u63 Z2823 63),Z4153,Z1399⟩⟩,⟨⟨Z548,Z1854,Z3896,Z548⟩,⟨Z804,Z2170,Z3990,Z804⟩,⟨(R (R Z1179 u95 95) u119 119),(R u63 Z2401 63),Z4083,(R (R Z1179 u95 95) u119 119)⟩,⟨(R Z1471 u157 157),(R u63 Z3019 63),(R Z1471 u157 157),(R Z1471 u157 157)⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),(R u63 Z1571 63),(R u63 Z3140 63),(R (R Z191 u66 66) u67 67)⟩,⟨Z634,Z1961,Z3929,Z634⟩,⟨(R u82 (R Z916 u66 66) 82),Z2230,Z4023,(R u82 (R Z916 u66 66) 82)⟩,⟨Z1259,Z2594,(R Z4115 u112 112),Z1259⟩⟩,⟨⟨Z319,(R u98 Z1730 98),(R u63 Z3246 63),Z319⟩,⟨(R Z747 u143 143),Z2021,Z3955,(R Z747 u143 143)⟩,⟨(R u82 Z1011 82),(R Z2300 u173 173),Z4045,(R u82 Z1011 82)⟩,⟨Z1361,(R (R Z2748 u119 119) u125 125),(R Z4134 u112 112),Z1361⟩⟩,⟨⟨Z512,(R Z1796 u67 67),Z3642,Z512⟩,⟨Z784,(R Z2112 u73 73),Z3974,Z784⟩,⟨(R u82 Z1103 82),(R u126 Z2365 126),(R Z4068 u96 96),(R u82 Z1103 82)⟩,⟨Z1407,Z2912,(R Z4158 u120 120),Z1407⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z1880,(R Z3903 u96 96),(R (R Z562 u67 67) u73 73)⟩,⟨Z830,(R Z2191 u171 171),Z3994,Z830⟩,⟨Z1184,(R (R Z2458 u64 64) u176 176),Z4090,Z1184⟩,⟨Z1490,(R u63 Z3029 63),Z1490,Z1490⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R Z1629 u64 64) u160 160),(R u128 (R u126 Z3216 126) 128),(R u1 Z211 1)⟩,⟨Z660,(R Z1983 u167 167),(R Z3936 u120 120),Z660⟩,⟨Z950,Z2240,Z4029,Z950⟩,⟨(R Z1282 u73 73),(R Z2620 u179 179),Z4119,(R Z1282 u73 73)⟩⟩,⟨⟨Z336,(R u98 Z1739 98),Z3321,Z336⟩,⟨Z751,Z2041,Z3961,Z751⟩,⟨Z1037,(R (R Z2325 u111 111) u125 125),Z4052,Z1037⟩,⟨(R Z1367 u155 155),(R u126 Z2788 126),(R (R Z4139 u112 112) u124 124),(R Z1367 u155 155)⟩⟩,⟨⟨Z524,(R u98 Z1826 98),Z3706,Z524⟩,⟨Z789,(R u34 Z2134 34),Z3978,Z789⟩,⟨Z1129,(R u63 Z2385 63),(R Z4072 u96 96),Z1129⟩,⟨Z1428,(R (R Z2959 u123 123) u125 125),Z1428,Z1428⟩⟩,⟨⟨Z610,(R Z1900 u69 69),(R Z3909 u112 112),Z610⟩,⟨(R u82 (R u65 Z859 65) 82),Z2198,(R Z4000 u112 112),(R u82 (R u65 Z859 65) 82)⟩,⟨Z1197,Z2499,Z4098,Z1197⟩,⟨(R (R Z1499 u95 95) u125 125),(R u63 Z3036 63),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73),Z1512,(R (R Z3094 u64 64) u188 188),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73)⟩,⟨Z619,(R u98 Z1932 98),Z3921,Z619⟩,⟨(R u82 Z901 82),(R (R Z2219 u111 111) u123 123),(R Z4009 u120 120),(R u82 Z901 82)⟩,⟨Z1214,Z2539,Z4107,Z1214⟩⟩,⟨⟨Z308,(R u34 (R u1 Z1668 1) 34),(R u63 Z3238 63),Z308⟩,⟨Z704,(R (R Z2009 u111 111) u119 119),Z3944,Z704⟩,⟨(R Z967 u67 67),(R (R Z2275 u112 112) u124 124),Z4037,(R Z967 u67 67)⟩,⟨(R u82 Z1316 82),Z2647,Z4125,(R u82 Z1316 82)⟩⟩,⟨⟨Z405,Z1769,Z3496,Z405⟩,⟨(R (R Z775 u95 95) u111 111),Z2076,Z3967,(R (R Z775 u95 95) u111 111)⟩,⟨Z1064,Z2330,Z4057,Z1064⟩,⟨(R (R Z1393 u95 95) u123 123),(R u63 Z2817 63),Z4147,(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨Z531,(R u98 Z1839 98),Z3866,Z531⟩,⟨Z795,(R u98 Z2154 98),Z3985,Z795⟩,⟨(R Z1154 u151 151),(R u63 Z2396 63),(R (R Z4077 u96 96) u124 124),(R Z1154 u151 151)⟩,⟨Z1456,(R u126 Z2997 126),Z1456,Z1456⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u63 Z1562 63),(R u63 Z3137 63),(R u1 Z102 1)⟩,⟨Z628,(R u98 Z1942 98),(R Z3925 u96 96),Z628⟩,⟨(R u82 Z907 82),Z2224,(R Z4014 u124 124),(R u82 Z907 82)⟩,⟨Z1239,(R u98 (R u82 Z2583 82) 98),Z4111,Z1239⟩⟩,⟨⟨Z316,(R u98 (R u65 Z1694 65) 98),(R u63 Z3242 63),Z316⟩,⟨Z724,Z2016,Z3949,Z724⟩,⟨(R u82 Z998 82),Z2294,(R Z4041 u112 112),(R u82 Z998 82)⟩,⟨Z1341,(R Z2726 u181 181),(R Z4129 u120 120),Z1341⟩⟩,⟨⟨(R u1 Z423 1),Z1789,Z3632,(R u1 Z423 1)⟩,⟨Z780,Z2093,Z3971,Z780⟩,⟨(R u18 Z1077 18),Z2344,(R Z4063 u124 124),(R u18 Z1077 18)⟩,⟨Z1400,(R u63 Z2824 63),(R Z4154 u120 120),Z1400⟩⟩,⟨⟨Z557,Z1866,Z3897,Z557⟩,⟨Z805,Z2174,Z3991,Z805⟩,⟨(R (R Z1180 u95 95) u119 119),(R u63 Z2402 63),Z4084,(R (R Z1180 u95 95) u119 119)⟩,⟨(R Z1473 u157 157),(R u63 Z3023 63),(R Z1473 u157 157),(R Z1473 u157 157)⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),(R u63 Z1572 63),(R Z3149 u62 62),(R u1 Z205 1)⟩,⟨Z647,Z1965,Z3930,Z647⟩,⟨Z917,Z2233,Z4024,Z917⟩,⟨Z1260,(R Z2615 u179 179),Z4116,Z1260⟩⟩,⟨⟨Z320,(R u98 Z1732 98),(R (R (R u63 Z3247 63) u64 64) u191 191),Z320⟩,⟨(R Z748 u143 143),Z2028,Z3956,(R Z748 u143 143)⟩,⟨(R u82 Z1012 82),(R Z2302 u173 173),(R Z4046 u120 120),(R u82 Z1012 82)⟩,⟨(R Z1363 u155 155),(R (R Z2750 u119 119) u125 125),(R Z4135 u112 112),(R Z1363 u155 155)⟩⟩,⟨⟨Z518,(R u34 Z1800 34),Z3651,Z518⟩,⟨Z785,(R Z2114 u73 73),Z3975,Z785⟩,⟨(R u82 Z1107 82),(R u126 Z2374 126),(R Z4069 u96 96),(R u82 Z1107 82)⟩,⟨Z1412,(R Z2933 u185 185),(R Z4160 u124 124),Z1412⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z1881,Z3905,(R (R Z564 u67 67) u73 73)⟩,⟨(R u18 (R u1 Z836 1) 18),(R Z2193 u171 171),Z3996,(R u18 (R u1 Z836 1) 18)⟩,⟨Z1187,(R (R Z2459 u64 64) u176 176),Z4092,Z1187⟩,⟨(R (R Z1495 u95 95) u125 125),(R u63 Z3030 63),(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨Z288,(R (R Z1630 u64 64) u160 160),(R u128 (R u126 Z3217 126) 128),Z288⟩,⟨(R (R Z665 u69 69) u73 73),(R Z1984 u167 167),(R Z3938 u124 124),(R (R Z665 u69 69) u73 73)⟩,⟨Z952,Z2241,(R Z4030 u120 120),Z952⟩,⟨(R Z1285 u73 73),(R (R Z2641 u119 119) u123 123),(R Z4120 u120 120),(R Z1285 u73 73)⟩⟩,⟨⟨Z346,(R u98 (R Z1745 u66 66) 98),Z3325,Z346⟩,⟨Z755,Z2044,Z3962,Z755⟩,⟨Z1038,(R (R Z2326 u111 111) u125 125),Z4053,Z1038⟩,⟨Z1369,(R u63 Z2808 63),Z4142,Z1369⟩⟩,⟨⟨Z525,(R u98 Z1827 98),Z3756,Z525⟩,⟨Z790,(R u98 Z2145 98),(R Z3979 u124 124),Z790⟩,⟨Z1135,(R u63 Z2388 63),(R Z4073 u96 96),Z1135⟩,⟨(R (R Z1442 u96 96) u124 124),(R (R Z2960 u123 123) u125 125),(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩⟩,⟨⟨Z613,(R Z1901 u69 69),Z3912,Z613⟩,⟨(R u82 (R u65 Z862 65) 82),Z2205,Z4003,(R u82 (R u65 Z862 65) 82)⟩,⟨Z1199,Z2513,(R Z4100 u124 124),Z1199⟩,⟨Z1500,(R u63 Z3037 63),Z1500,Z1500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R u126 Z1536 126),(R (R Z3096 u64 64) u188 188),(R u1 Z99 1)⟩,⟨Z620,(R u98 Z1936 98),Z3922,Z620⟩,⟨(R u82 Z902 82),(R (R Z2221 u111 111) u123 123),(R Z4010 u120 120),(R u82 Z902 82)⟩,⟨(R (R Z1230 u96 96) u120 120),(R u34 (R u18 Z2551 18) 34),Z4108,(R (R Z1230 u96 96) u120 120)⟩⟩,⟨⟨Z309,(R u34 (R u1 Z1669 1) 34),(R u63 Z3239 63),Z309⟩,⟨Z715,(R (R Z2010 u111 111) u119 119),Z3945,Z715⟩,⟨(R u18 Z972 18),Z2276,Z4038,(R u18 Z972 18)⟩,⟨(R u82 Z1319 82),Z2652,Z4126,(R u82 Z1319 82)⟩⟩,⟨⟨(R u1 Z417 1),Z1777,Z3517,(R u1 Z417 1)⟩,⟨(R (R Z776 u95 95) u111 111),Z2077,Z3968,(R (R Z776 u95 95) u111 111)⟩,⟨(R Z1070 u69 69),Z2331,Z4059,(R Z1070 u69 69)⟩,⟨Z1394,(R u63 Z2820 63),(R Z4149 u124 124),Z1394⟩⟩,⟨⟨Z544,(R u98 Z1841 98),Z3868,Z544⟩,⟨Z796,(R u98 Z2157 98),Z3986,Z796⟩,⟨(R Z1155 u151 151),(R u63 Z2398 63),Z4080,(R Z1155 u151 151)⟩,⟨Z1457,(R u126 Z2998 126),Z1457,Z1457⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u63 Z1563 63),(R u63 Z3138 63),(R u1 Z103 1)⟩,⟨Z631,(R u98 Z1948 98),Z3927,Z631⟩,⟨(R u82 Z910 82),Z2228,Z4021,(R u82 Z910 82)⟩,⟨Z1247,(R u98 (R u82 Z2586 82) 98),(R Z4112 u124 124),Z1247⟩⟩,⟨⟨Z317,(R u98 (R u65 Z1695 65) 98),(R u63 Z3243 63),Z317⟩,⟨Z729,Z2019,Z3951,Z729⟩,⟨(R u82 Z1000 82),(R Z2297 u173 173),Z4042,(R u82 Z1000 82)⟩,⟨Z1350,Z2733,(R Z4131 u124 124),Z1350⟩⟩,⟨⟨Z498,(R Z1794 u67 67),Z3633,Z498⟩,⟨Z781,Z2096,(R Z3972 u112 112),Z781⟩,⟨(R u18 Z1081 18),(R u126 Z2361 126),(R Z4066 u96 96),(R u18 Z1081 18)⟩,⟨Z1401,(R u63 Z2826 63),Z4155,Z1401⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z1867,Z3899,(R (R Z559 u67 67) u73 73)⟩,⟨Z808,Z2180,Z3992,Z808⟩,⟨(R (R Z1181 u95 95) u119 119),Z2453,(R Z4086 u112 112),(R (R Z1181 u95 95) u119 119)⟩,⟨Z1478,(R u63 Z3024 63),Z1478,Z1478⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),(R u63 Z1573 63),(R u128 (R u126 Z3214 126) 128),(R u1 Z206 1)⟩,⟨Z648,(R Z1979 u167 167),(R Z3931 u112 112),Z648⟩,⟨Z935,Z2235,(R Z4025 u112 112),Z935⟩,⟨Z1265,(R Z2616 u179 179),Z4117,Z1265⟩⟩,⟨⟨Z334,(R u98 Z1735 98),Z3317,Z334⟩,⟨(R Z749 u143 143),Z2031,(R Z3957 u120 120),(R Z749 u143 143)⟩,⟨Z1023,Z2320,(R Z4048 u124 124),Z1023⟩,⟨(R Z1364 u155 155),(R (R Z2752 u119 119) u125 125),(R Z4136 u112 112),(R Z1364 u155 155)⟩⟩,⟨⟨Z519,(R u34 Z1801 34),Z3690,Z519⟩,⟨Z786,(R Z2115 u73 73),Z3976,Z786⟩,⟨(R u82 Z1109 82),(R u126 Z2375 126),(R (R Z4070 u96 96) u112 112),(R u82 Z1109 82)⟩,⟨Z1413,(R Z2938 u185 185),(R (R Z4163 u120 120) u124 124),Z1413⟩⟩,⟨⟨Z565,Z1886,Z3906,Z565⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z2195 u171 171),Z3998,(R u18 (R u1 Z838 1) 18)⟩,⟨Z1190,(R (R Z2460 u64 64) u176 176),Z4094,Z1190⟩,⟨(R (R Z1496 u95 95) u125 125),(R u63 Z3031 63),(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),(R (R Z1631 u64 64) u160 160),(R u126 Z3220 126),(R (R Z298 u66 66) u69 69)⟩,⟨(R (R Z666 u69 69) u73 73),Z1988,Z3940,(R (R Z666 u69 69) u73 73)⟩,⟨Z961,Z2242,(R Z4032 u124 124),Z961⟩,⟨(R Z1286 u73 73),(R (R Z2642 u119 119) u123 123),Z4121,(R Z1286 u73 73)⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z1746,Z3327,(R (R Z347 u67 67) u69 69)⟩,⟨Z761,(R (R Z2063 u112 112) u120 120),Z3964,Z761⟩,⟨Z1048,(R Z2327 u125 125),Z4054,Z1048⟩,⟨(R (R Z1389 u95 95) u123 123),(R u63 Z2811 63),Z4144,(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨Z528,(R u98 Z1828 98),Z3769,Z528⟩,⟨Z791,(R u98 Z2148 98),Z3982,Z791⟩,⟨Z1139,(R u63 Z2390 63),(R Z4074 u96 96),Z1139⟩,⟨(R (R Z1446 u96 96) u124 124),(R (R Z2961 u123 123) u125 125),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩⟩,⟨⟨Z616,(R Z1903 u69 69),(R Z3914 u120 120),Z616⟩,⟨(R u82 (R u65 Z864 65) 82),Z2211,Z4004,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1200,Z2525,Z4104,Z1200⟩,⟨Z1501,Z3081,Z1501,Z1501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R u63 Z1557 63),(R u63 Z3135 63),(R u1 Z100 1)⟩,⟨Z621,(R u98 Z1937 98),Z3923,Z621⟩,⟨(R u82 Z903 82),(R (R Z2222 u111 111) u123 123),Z4012,(R u82 Z903 82)⟩,⟨Z1235,(R u34 (R u18 Z2561 18) 34),Z4109,Z1235⟩⟩,⟨⟨Z314,(R u98 (R u65 Z1689 65) 98),(R u63 Z3240 63),Z314⟩,⟨Z720,Z2011,(R Z3946 u96 96),Z720⟩,⟨(R u18 Z981 18),Z2283,Z4039,(R u18 Z981 18)⟩,⟨(R u82 Z1323 82),(R (R Z2699 u120 120) u124 124),Z4127,(R u82 Z1323 82)⟩⟩,⟨⟨(R u1 Z420 1),Z1778,Z3560,(R u1 Z420 1)⟩,⟨Z777,Z2088,Z3969,Z777⟩,⟨(R Z1072 u69 69),Z2333,Z4060,(R Z1072 u69 69)⟩,⟨Z1395,(R u63 Z2821 63),(R Z4150 u124 124),Z1395⟩⟩,⟨⟨Z545,Z1852,Z3869,Z545⟩,⟨Z797,(R u98 Z2161 98),(R Z3988 u96 96),Z797⟩,⟨(R (R Z1177 u95 95) u119 119),(R u63 Z2399 63),Z4082,(R (R Z1177 u95 95) u119 119)⟩,⟨(R Z1470 u157 157),(R Z3015 u124 124),(R Z1470 u157 157),(R Z1470 u157 157)⟩⟩⟩,⟨⟨⟨Z185,(R u63 Z1569 63),(R u63 Z3139 63),Z185⟩,⟨Z633,Z1958,Z3928,Z633⟩,⟨(R u82 Z914 82),Z2229,Z4022,(R u82 Z914 82)⟩,⟨Z1248,(R u98 (R u82 Z2587 82) 98),Z4114,Z1248⟩⟩,⟨⟨Z318,(R u34 (R Z1729 u2 2) 34),(R u63 Z3245 63),Z318⟩,⟨Z735,Z2020,(R Z3952 u112 112),Z735⟩,⟨(R u82 Z1007 82),(R Z2299 u173 173),Z4044,(R u82 Z1007 82)⟩,⟨Z1351,(R (R Z2747 u119 119) u125 125),(R Z4133 u112 112),Z1351⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),(R Z1795 u67 67),Z3641,(R (R Z510 u66 66) u73 73)⟩,⟨Z783,Z2102,Z3973,Z783⟩,⟨(R u18 Z1087 18),(R u126 Z2363 126),(R Z4067 u96 96),(R u18 Z1087 18)⟩,⟨Z1404,Z2869,(R Z4156 u124 124),Z1404⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z1872,Z3900,(R (R Z560 u67 67) u73 73)⟩,⟨Z814,Z2185,Z3993,Z814⟩,⟨Z1182,(R (R Z2456 u64 64) u176 176),Z4089,Z1182⟩,⟨Z1479,(R u63 Z3025 63),Z1479,Z1479⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),(R (R Z1628 u64 64) u160 160),(R u128 (R u126 Z3215 126) 128),(R u1 Z207 1)⟩,⟨Z654,(R Z1982 u167 167),Z3935,Z654⟩,⟨Z948,Z2236,Z4028,Z948⟩,⟨Z1274,(R Z2619 u179 179),Z4118,Z1274⟩⟩,⟨⟨Z335,(R u98 Z1736 98),Z3318,Z335⟩,⟨(R Z750 u143 143),Z2034,(R Z3959 u124 124),(R Z750 u143 143)⟩,⟨Z1032,(R (R Z2323 u111 111) u125 125),(R Z4050 u96 96),Z1032⟩,⟨(R Z1366 u155 155),(R u126 Z2787 126),(R (R Z4137 u112 112) u120 120),(R Z1366 u155 155)⟩⟩,⟨⟨Z522,(R u34 Z1810 34),Z3697,Z522⟩,⟨Z787,(R Z2116 u73 73),(R Z3977 u120 120),Z787⟩,⟨(R u82 Z1113 82),(R Z2377 u112 112),(R Z4071 u96 96),(R u82 Z1113 82)⟩,⟨Z1423,Z2958,(R Z4165 u124 124),Z1423⟩⟩,⟨⟨Z595,Z1892,Z3908,Z595⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z2196 u171 171),(R Z3999 u112 112),(R u18 (R u1 Z840 1) 18)⟩,⟨Z1191,Z2488,(R Z4096 u120 120),Z1191⟩,⟨(R (R Z1497 u95 95) u125 125),(R u63 Z3035 63),(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨Z300,Z1659,(R u126 (R Z3228 u125 125) 126),Z300⟩,⟨(R (R Z670 u69 69) u73 73),(R (R Z2005 u111 111) u119 119),Z3942,(R (R Z670 u69 69) u73 73)⟩,⟨(R Z964 u67 67),Z2253,Z4034,(R Z964 u67 67)⟩,⟨(R u18 Z1290 18),(R (R Z2645 u119 119) u123 123),(R Z4122 u124 124),(R u18 Z1290 18)⟩⟩,⟨⟨Z402,Z1763,Z3328,Z402⟩,⟨(R (R Z773 u95 95) u111 111),Z2064,Z3965,(R (R Z773 u95 95) u111 111)⟩,⟨Z1051,(R (R Z2328 u111 111) u125 125),Z4055,Z1051⟩,⟨(R (R Z1390 u95 95) u123 123),(R u63 Z2814 63),(R Z4145 u120 120),(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨Z529,(R u98 Z1829 98),Z3774,Z529⟩,⟨Z792,(R u98 Z2151 98),Z3983,Z792⟩,⟨(R Z1151 u151 151),(R u63 Z2392 63),(R (R Z4075 u96 96) u120 120),(R Z1151 u151 151)⟩,⟨Z1447,(R (R Z2964 u123 123) u125 125),Z1447,Z1447⟩⟩,⟨⟨Z617,(R u34 Z1906 34),Z3918,Z617⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R Z2217 u111 111) u123 123),Z4006,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1202,Z2537,(R Z4105 u112 112),Z1202⟩,⟨Z1502,(R (R Z3092 u64 64) u188 188),Z1502,Z1502⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
