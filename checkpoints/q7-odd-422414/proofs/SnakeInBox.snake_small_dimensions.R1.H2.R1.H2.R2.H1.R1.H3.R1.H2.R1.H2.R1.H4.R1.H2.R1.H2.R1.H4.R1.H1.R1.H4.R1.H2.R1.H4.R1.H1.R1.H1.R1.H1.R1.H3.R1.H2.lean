import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2521952 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 96768768688270) (lf 133605092925651) (lf 16846315755)) (node (lf 927837190414786698) (lf 1098981675319574676) (lf 8191345281055680184474) (lf 3522875)) (node (lf 102814874558611) (lf 1581121) (lf 128108608413863) (lf 85771570872336)) (node (lf 100617059360903) (lf 1053962173398221003) (lf 1657386792527724592) (lf 123157785346106))) (node (node (lf 13355901063) (lf 91882494582086001678942224) (lf 14295916693) (lf 139104664395965)) (node (lf 7674638256168252850312) (lf 35737953443865) (lf 139103322218715) (lf 3408207)) (node (lf 121506840682645) (lf 1745097) (lf 136904835915977) (lf 113259898847256)) (node (lf 15637749927) (lf 15906480269) (lf 134706483716307) (lf 123159127523406))) (node (node (lf 13624254603) (lf 132504104607889) (lf 122609976533143) (lf 3482023)) (node (lf 29139004497941) (lf 1126002723126591642) (lf 9298167940976408625308) (lf 3162467)) (node (lf 53328528744465) (lf 127008023044231) (lf 138004616011947) (lf 1425454)) (node (lf 129205167022219) (lf 999912930287337614) (lf 136905641320661) (lf 131956025983066))) (node (node (lf 112711552966797) (lf 133602945163411) (lf 16711950489) (lf 3162407)) (node (lf 819738705199775878) (lf 139100906021045) (lf 15101321425) (lf 3482023)) (node (lf 1008911880453030032) (lf 15638012041) (lf 132507057873101) (lf 131953073193006)) (node (lf 12684992653) (lf 123709085573265) (lf 942167) (lf 138554169589866)))) (node (node (node (lf 9799024774) (lf 35737416622125) (lf 120410953375891) (lf 16846250171)) (node (lf 82209907429036952849072136) (lf 3691405351) (lf 9224371956382669815962) (lf 3473729)) (node (lf 120409073885339) (lf 1441187618913386528) (lf 1044962122311188646) (lf 102264245534736)) (node (lf 819750800968704134) (lf 1053962173398212746) (lf 132507057660081) (lf 136351925076026))) (node (node (lf 92919001325703) (lf 106114751783081) (lf 16443482325) (lf 1139548161054572732)) (node (lf 5570256915) (lf 1414163272303001642) (lf 121510733389981) (lf 3359067)) (node (lf 8117414157133615939732) (lf 47834058006599) (lf 136904835670185) (lf 1277980)) (node (lf 58827831894059) (lf 1504246261309063182) (lf 138005018468531) (lf 133054732320846))) (node (node (lf 11476885643) (lf 8855301943827497287824) (lf 14430150809) (lf 3293453)) (node (lf 99516339658901) (lf 68723839311931) (lf 14967070935) (lf 3178857)) (node (lf 106113677893785) (lf 1646665) (lf 129207851638955) (lf 1687630)) (node (lf 1417261) (lf 62128917192783) (lf 134706483601589) (lf 128657893703776))) (node (node (lf 43433863553039) (lf 1482805) (lf 1117015867118911640) (lf 3359023)) (node (lf 31337759285257) (lf 106115557138589) (lf 1013431976714698912) (lf 3211639)) (node (lf 1482921) (lf 58829979607051) (lf 130307900154029) (lf 117659958689846)) (node (lf 1433647) (lf 132505178579089) (lf 712759) (lf 138555109113976)))) (node (node (node (lf 9597689991) (lf 35737416622097) (lf 1089988771796639890) (lf 1711436585663037532)) (node (lf 97317584773261) (lf 12282380438) (lf 68725718605853) (lf 3178821)) (node (lf 981870491076804746) (lf 12953551008) (lf 1908841) (lf 119856431841296)) (node (lf 3825541159) (lf 14832738507) (lf 132506990543024) (lf 119859653066816))) (node (node (lf 900812294652502150) (lf 132504104607919) (lf 14967038163) (lf 2056415)) (node (lf 12013723795) (lf 103916399648939) (lf 139103322218701) (lf 3539291)) (node (lf 1318945) (lf 118211393167559) (lf 59930564976683) (lf 113260167282716)) (node (lf 96218878664843) (lf 122609573945487) (lf 1126034063570387122) (lf 126458199326806))) (node (node (lf 9887797121271134789642) (lf 102816619602099) (lf 16711868617) (lf 3375389)) (node (lf 954862087519248530) (lf 68723839311925) (lf 1843297) (lf 3457387)) (node (lf 123708011454621) (lf 14027399367) (lf 1126029664986939562) (lf 1884262)) (node (lf 7315365933) (lf 62128917192721) (lf 1117027414004367540) (lf 138553498501216))) (node (node (lf 113809185431691) (lf 3825639445) (lf 1558296054712582170) (lf 3211569)) (node (lf 10268876937) (lf 139101174472861) (lf 133606435250403) (lf 3375485)) (node (lf 56628540203047) (lf 113813212455051) (lf 139104127393965) (lf 128655075131446)) (node (lf 1360113478899417102) (lf 132506252353681) (lf 8121131065) (lf 1360113478899417102)))) (node (node (node (lf 10134610055) (lf 62125695672337) (lf 7852433491) (lf 139105067245805)) (node (lf 6493974569610265067656) (lf 35737953558553) (lf 53332555702301) (lf 3342663)) (node (lf 1286173) (lf 630857) (lf 13282196222757367775272) (lf 131951059927056)) (node (lf 3825541129) (lf 15906513101) (lf 64329148424243) (lf 136352327729216))) (node (node (lf 5033517067) (lf 132503030833297) (lf 14967038103) (lf 3227907)) (node (lf 14161436819) (lf 1126003273486450858) (lf 9298167940976811344076) (lf 3473761)) (node (lf 35736342732817) (lf 127007083520135) (lf 1630361895557480490) (lf 131951865233436)) (node (lf 129204227498123) (lf 8191291231262545068174) (lf 68727597867123) (lf 136353804124246))) (node (node (lf 95118293049483) (lf 133603213615283) (lf 15101239449) (lf 3195173)) (node (lf 118207768879239) (lf 106115557187757) (lf 1585320401323032608) (lf 3342701)) (node (lf 123708011454609) (lf 15638077641) (lf 68727060930667) (lf 2031736)) (node (lf 15906218155) (lf 123709085573321) (lf 991335) (lf 136354877866086))) (node (node (lf 113811198697611) (lf 16443154611) (lf 122610245066907) (lf 3359035)) (node (lf 50031738724379) (lf 9298023808194401697948) (lf 1892455) (lf 3506557)) (node (lf 127005338443943) (lf 129207314800843) (lf 1135039063399170220) (lf 105565599039546)) (node (lf 97318524510351) (lf 8855446076609772716176) (lf 16980599027) (lf 97318524510351))))) (node (node (node (node (lf 1138823) (lf 96768768655502) (lf 133605361361107) (lf 16846315739)) (node (lf 927837190414786694) (lf 1499191) (lf 9224371956933029675162) (lf 3350935)) (node (lf 120407060603027) (lf 35738221944865) (lf 127008828350631) (lf 1179664)) (node (lf 127005875364007) (lf 981897982156300426) (lf 1657386792259289136) (lf 126456320278586))) (node (node (lf 13356032135) (lf 106114751783085) (lf 1810645) (lf 139104127525053)) (node (lf 7674638256168252833928) (lf 66524816023577) (lf 139103053766869) (lf 3490127)) (node (lf 121508719730829) (lf 1745101) (lf 136904835915945) (lf 123155503644696)) (node (lf 15637815465) (lf 8707854109071898132620) (lf 134706483716275) (lf 126457662455886))) (node (node (lf 10403045515) (lf 8855301943827497320616) (lf 999917328870719638) (lf 3514795)) (node (lf 46731190542357) (lf 1548349) (lf 15101321435) (lf 3195235)) (node (lf 53330676293657) (lf 963883583378350214) (lf 130307900137643) (lf 1490998)) (node (lf 837765199746654346) (lf 1712209) (lf 136905641320629) (lf 136354072559706))) (node (node (lf 918828891648401546) (lf 133603213598867) (lf 16711753881) (lf 3309863)) (node (lf 963853893275631750) (lf 103916399599773) (lf 15101321377) (lf 3506545)) (node (lf 434217) (lf 1663051) (lf 132507057873069) (lf 102266795671606)) (node (lf 15906349229) (lf 132505178595473) (lf 942135) (lf 136355548954736)))) (node (node (node (lf 4764803079) (lf 62125695688749) (lf 133605092909203) (lf 16846119099)) (node (lf 97317584773263) (lf 100617327796375) (lf 1810525) (lf 3506497)) (node (lf 120409073868947) (lf 1441187618644951072) (lf 1044962122311188646) (lf 105562780467216)) (node (lf 1035923583082487942) (lf 1679437) (lf 132506789224625) (lf 138550948364346))) (node (node (lf 92919001391241) (lf 97318524493969) (lf 14832803989) (lf 1139548160517701820)) (node (lf 10403094675) (lf 1414163272303001626) (lf 139103053766813) (lf 3391835)) (node (lf 8117414157133615939724) (lf 56630151028807) (lf 1080992019110232232) (lf 100066027552796)) (node (lf 10994520702001000833034) (lf 1504246261309030414) (lf 133605898215603) (lf 136353267253326))) (node (node (lf 13624369291) (lf 8855301943827363070096) (lf 15101255881) (lf 3490065)) (node (lf 117108525703317) (lf 68723570860085) (lf 14967070927) (lf 3342697)) (node (lf 123705863938201) (lf 7047028807) (lf 1126029664987136202) (lf 1753174)) (node (lf 3020251149) (lf 53331750412305) (lf 139104933028053) (lf 131956428636256))) (node (node (lf 43433863536651) (lf 3825639475) (lf 1794139) (lf 3408175)) (node (lf 10268893333) (lf 139101174472885) (lf 1859683) (lf 3252619)) (node (lf 1482925) (lf 12175256455500821782538) (lf 139104396091597) (lf 119858981978166)) (node (lf 26941189349391) (lf 132506252353737) (lf 13798705061769037660214) (lf 26941189349391)))) (node (node (node (lf 10134560903) (lf 62126769446959) (lf 1089990970819895442) (lf 1711436585663037500)) (node (lf 114910844559501) (lf 100617260679318) (lf 68725987057749) (lf 3342661)) (node (lf 981886983818403986) (lf 106115489988768) (lf 66528037642343) (lf 123154966773776)) (node (lf 2751782921) (lf 15906480331) (lf 132506722107568) (lf 123158187999296))) (node (node (lf 1812062219) (lf 132503030849681) (lf 14430134471) (lf 2048222)) (node (lf 14161207443) (lf 103916399648923) (lf 123709890863261) (lf 3318163)) (node (lf 18143888220177) (lf 127007486189767) (lf 1630362445917470794) (lf 117658213859356)) (node (lf 129204361732267) (lf 122609439694991) (lf 1099011914909499570) (lf 128657222615126))) (node (node (lf 86321394720907) (lf 100617462112403) (lf 14430052505) (lf 3391773)) (node (lf 100615582834835) (lf 68723839311917) (lf 53332555735073) (lf 3506539)) (node (lf 106113677861009) (lf 1646791) (lf 9224435015574619766954) (lf 1917034)) (node (lf 11879686315) (lf 123709085573325) (lf 1135041812513849524) (lf 128658296356966))) (node (node (lf 96216999387271) (lf 7852204085) (lf 122610379350227) (lf 3162419)) (node (lf 720660063086346376) (lf 139100905971869) (lf 15705358563) (lf 3391869)) (node (lf 10847144912192706764806) (lf 129207314784459) (lf 1135039063399415980) (lf 131953610063926)) (node (lf 1360113478899384334) (lf 8265082710607389065360) (lf 8121032761) (lf 1360113478899384334)))) (node (node (node (lf 11208351879) (lf 62126769446953) (lf 1745107) (lf 139105067245757)) (node (lf 7674566190327676371080) (lf 66524816023607) (lf 68725987057693) (lf 3375433)) (node (lf 85837127663781805736280084) (lf 696393) (lf 136905372803303) (lf 138548129792016)) (node (lf 7046897705) (lf 14027432077) (lf 7718199347) (lf 138551351017536))) (node (node (lf 9597722763) (lf 106114751733905) (lf 14430036119) (lf 3293443)) (node (lf 7748434236364146507923) (lf 1126003273486450842) (lf 8265136760400524181660) (lf 3490145)) (node (lf 53328528777233) (lf 127008023109831) (lf 138004616012003) (lf 133051376877596)) (node (lf 102816082649227) (lf 936862535504150670) (lf 68727597867061) (lf 138552827412566))) (node (node (lf 112710479093899) (lf 133602810945683) (lf 16711852185) (lf 3227941)) (node (lf 118209782161559) (lf 106115557187741) (lf 193520556703776) (lf 3375473)) (node (lf 864779649611399312) (lf 14027399305) (lf 13429734148749316948012) (lf 2064508)) (node (lf 12685025453) (lf 132505178595529) (lf 991319) (lf 138553901154406))) (node (node (lf 113811198697607) (lf 12685058197) (lf 122610245001371) (lf 3391803)) (node (lf 50031738707987) (lf 9298023808194401632412) (lf 7047274567) (lf 3539325)) (node (lf 100616656707719) (lf 120410416439435) (lf 1974385) (lf 113262180548666)) (node (lf 97318524477583) (lf 1728595) (lf 16980599019) (lf 97318524477583))))) (node (node (node (node (lf 1204359) (lf 96218677297294) (lf 133604958691475) (lf 16846315707)) (node (lf 1187857) (lf 3825655859) (lf 9224371956933029609626) (lf 3375425)) (node (lf 102814874558603) (lf 1441187618913452080) (lf 127558852821190) (lf 95667175669776)) (node (lf 127005338427527) (lf 1053955576194228362) (lf 132507057856721) (lf 128655343566906))) (node (node (lf 7305658333200028598407) (lf 97318524526737) (lf 2007253) (lf 1139548161054703836)) (node (lf 5570207763) (lf 1531963) (lf 121510733455517) (lf 3539279)) (node (lf 6936696433977169445004) (lf 14228750536) (lf 136905372803273) (lf 128653061865496)) (node (lf 1044931881915957384) (lf 1695823) (lf 134706483585203) (lf 128656685744206))) (node (node (lf 11476787339) (lf 8855234388183685070992) (lf 15101255893) (lf 3547567)) (node (lf 86321931657363) (lf 35738222026805) (lf 15101321431) (lf 3309923)) (node (lf 53330676293649) (lf 1035941177416278150) (lf 138004481728715) (lf 1523770)) (node (lf 1053937981860438154) (lf 53331750412361) (lf 139104664576213) (lf 138553095848026))) (node (node (lf 1171471) (lf 837769598330101906) (lf 1117015867253227720) (lf 3162411)) (node (lf 963870385950048390) (lf 139100906021037) (lf 15101305041) (lf 3539313)) (node (lf 160532187676712) (lf 50033081294923) (lf 139104127639757) (lf 105565330604086)) (node (lf 15906218125) (lf 132506252353741) (lf 843863) (lf 138554572243056)))) (node (node (node (lf 2617368583) (lf 35737416622121) (lf 133605361344659) (lf 9298289549712696230074)) (node (lf 114909770817679) (lf 100617260679318) (lf 68725987057755) (lf 3522881)) (node (lf 120409073868939) (lf 106115557105825) (lf 127558852591782) (lf 113259361976336)) (node (lf 1035927981128999046) (lf 5167996941) (lf 132506990739664) (lf 113262583201856))) (node (node (lf 110511187435657) (lf 132503030849705) (lf 16443416725) (lf 9335178535360133824700)) (node (lf 12013707411) (lf 1414163272302936090) (lf 139103322218709) (lf 3473755)) (node (lf 8117414155484147122316) (lf 56630687948871) (lf 1117020816129196200) (lf 102265050841116)) (node (lf 10994736881380184383498) (lf 1504245711217672206) (lf 1126034063570518226) (lf 138552290541646))) (node (node (lf 13624500363) (lf 1466419) (lf 16711950551) (lf 3522833)) (node (lf 117110136348821) (lf 68723570860077) (lf 14967038159) (lf 3359083)) (node (lf 106113677893777) (lf 7047094345) (lf 1126029664987136170) (lf 1785946)) (node (lf 7315234859) (lf 62127843434513) (lf 139104933028021) (lf 133055940280416))) (node (node (lf 43433863536647) (lf 7852171315) (lf 1558296054712647754) (lf 3506479)) (node (lf 88520954929289) (lf 106115557073053) (lf 63229100089443) (lf 3187075)) (node (lf 12081004712) (lf 120410416455883) (lf 139104396091565) (lf 123157516910646)) (node (lf 25841409253391) (lf 123709085524113) (lf 2039929) (lf 25841409253391)))) (node (node (node (lf 11208302727) (lf 62125695688721) (lf 1089990970954113170) (lf 1711436585662906428)) (node (lf 114910844559497) (lf 12282282134) (lf 53332555767837) (lf 3162439)) (node (lf 981886983818403978) (lf 12953452704) (lf 62129454243913) (lf 126453501706256)) (node (lf 7046766631) (lf 13758980237) (lf 1085497268139327664) (lf 128655746220096))) (node (node (lf 2885804043) (lf 106114751766673) (lf 14430134423) (lf 3162371)) (node (lf 12013756563) (lf 138001394393267) (lf 139103053717661) (lf 3375457)) (node (lf 35736342732825) (lf 113812943986823) (lf 1630362445917470762) (lf 119857237147676)) (node (lf 102815948431499) (lf 122609439662223) (lf 1126033512673722546) (lf 131955757547606))) (node (node (lf 95117487743115) (lf 133602945179827) (lf 16711868569) (lf 3522845)) (node (lf 118207768879251) (lf 68723839311901) (lf 193520556802128) (lf 3539307)) (node (lf 123705863905425) (lf 15638012103) (lf 1126029114627145898) (lf 1966192)) (node (lf 12684992683) (lf 132505178595533) (lf 1135043461982617780) (lf 131956831289446))) (node (node (lf 113809185431687) (lf 12685058227) (lf 122610379350219) (lf 3309875)) (node (lf 1269787) (lf 139100905906333) (lf 16242229475) (lf 3416479)) (node (lf 100617059377319) (lf 120410282221707) (lf 1080994218401956012) (lf 136351656640566)) (node (lf 1360112928808026126) (lf 8855446076609906966672) (lf 16712114409) (lf 1360112928808026126)))) (node (node (node (lf 13355835527) (lf 62125695639569) (lf 14832804051) (lf 139104664527069)) (node (lf 7674638247921714299016) (lf 35737953542169) (lf 123709890978005) (lf 3162443)) (node (lf 121506840682651) (lf 178126521466952) (lf 132506789404873) (lf 1245208)) (node (lf 11879653543) (lf 15906611405) (lf 138005152948451) (lf 117661569302606))) (node (node (lf 10403029131) (lf 132504104607913) (lf 122609976631447) (lf 3326211)) (node (lf 1220629) (lf 1126003273486385306) (lf 9298167940976811344028) (lf 3514795)) (node (lf 53330676293661) (lf 118211393151111) (lf 130307900334251) (lf 136349911810076)) (node (lf 129205167055019) (lf 999913480378728590) (lf 13724918087124272185396) (lf 123159932829786))) (node (node (lf 95118293082253) (lf 102816619585683) (lf 16711950537) (lf 3309861)) (node (lf 118209782145171) (lf 139101174472891) (lf 15101321437) (lf 3408241)) (node (lf 1008894837687255184) (lf 1908937) (lf 13429788191944845393964) (lf 105564793733166)) (node (lf 11879686285) (lf 114912858284177) (lf 991287) (lf 131957099724906))) (node (node (lf 783705509597364358) (lf 16443220149) (lf 138003407855819) (lf 3473723)) (node (lf 50031738707979) (lf 9298010295745849426076) (lf 7047274535) (lf 3383707)) (node (lf 127005875314855) (lf 129206509461643) (lf 1657386792527921232) (lf 117660227125306)) (node (lf 792729753094504590) (lf 12470512451469814947858) (lf 16980599003) (lf 792729753094504590))))) (node (node (node (node (lf 1204363) (lf 1450033) (lf 133605361377491) (lf 16846250203)) (node (lf 82209907429036952849072140) (lf 3825655847) (lf 9224362949183415074970) (lf 3408193)) (node (lf 120407060603019) (lf 1441187618913452064) (lf 127558852821158) (lf 100065222246416)) (node (lf 127005875298439) (lf 1053962173263995018) (lf 132507057856689) (lf 131953878499386))) (node (node (lf 84122371432583) (lf 132503030849709) (lf 1745045) (lf 1139548161054703804)) (node (lf 3422773267) (lf 33539064422427) (lf 139103053766861) (lf 3293523)) (node (lf 8117288054694580748428) (lf 1630279) (lf 136905372803241) (lf 131951596797976)) (node (lf 1400875) (lf 1504246261309063238) (lf 138005018599603) (lf 131955220676686))) (node (node (lf 13624270987) (lf 8855301943827497320592) (lf 16711868629) (lf 3383707)) (node (lf 99516071190675) (lf 35738222026781) (lf 15101321423) (lf 3342691)) (node (lf 88521223381137) (lf 1035945575462789254) (lf 138004481728683) (lf 1572928)) (node (lf 1053944578930204810) (lf 62127843434569) (lf 139104664576181) (lf 126458870415456))) (node (node (lf 43431850270727) (lf 1089973376486105234) (lf 1008923978503880856) (lf 3326251)) (node (lf 1253401) (lf 139100906021021) (lf 15101206689) (lf 3342709)) (node (lf 1417385) (lf 58829979639883) (lf 139104127639725) (lf 113261912113206)) (node (lf 8707709976289488486540) (lf 123709085556881) (lf 843831) (lf 136355683172466)))) (node (node (node (lf 4764852231) (lf 62125695688745) (lf 981902380739747986) (lf 2072701)) (node (lf 114910844559503) (lf 12282380454) (lf 53332555816989) (lf 3547567)) (node (lf 837755303000948874) (lf 12953551024) (lf 127008761233574) (lf 117657408552976)) (node (lf 1384489) (lf 14027432139) (lf 132506990739632) (lf 117660629778496))) (node (node (lf 900812294115631238) (lf 106114751783057) (lf 1761367) (lf 1139544861982818492)) (node (lf 10403111059) (lf 1414162721943142426) (lf 123709890928797) (lf 3490139)) (node (lf 8117414157133615890572) (lf 12027736550504451858438) (lf 1117024664621220008) (lf 105563585773596)) (node (lf 102816082665643) (lf 122609573945547) (lf 1126034063570518194) (lf 123159664394326))) (node (node (lf 7453250302387237781643) (lf 11289920813158069854226) (lf 15101255833) (lf 3244315)) (node (lf 954862087250813074) (lf 68723570860061) (lf 1008928926708973774) (lf 3391851)) (node (lf 123705863938193) (lf 12101532530700077023240) (lf 1062978719843958954) (lf 1835104)) (node (lf 7315267629) (lf 62128917192777) (lf 136905641074869) (lf 136354475212896))) (node (node (lf 96216999387275) (lf 4094107701) (lf 1558296054712647706) (lf 3522863)) (node (lf 10805780631) (lf 139101174472877) (lf 194621209362531) (lf 3219847)) (node (lf 1368103) (lf 129206509478091) (lf 132507057627309) (lf 126456051843126)) (node (lf 1360113478899417126) (lf 132505178546321) (lf 8121131113) (lf 1360113478899417126)))) (node (node (node (lf 13355786375) (lf 62126769446957) (lf 1744981) (lf 1711436585126035516)) (node (lf 114910844690577) (lf 100617260679318) (lf 68725987057741) (lf 3211591)) (node (lf 981886983751221386) (lf 106115489988768) (lf 66528037642281) (lf 128652524994576)) (node (lf 3825606697) (lf 14832771277) (lf 1990771) (lf 131954281152576))) (node (node (lf 2885902347) (lf 132504104607917) (lf 14967038151) (lf 3195139)) (node (lf 14161240211) (lf 846779546229620890) (lf 139103053652125) (lf 3408225)) (node (lf 53328528777241) (lf 127008023060679) (lf 1630362445917274154) (lf 123155772080156)) (node (lf 129205167038635) (lf 999913480378728646) (lf 2007157) (lf 133055269191766))) (node (node (lf 112709673787531) (lf 102816485367955) (lf 16711950549) (lf 3178789)) (node (lf 100615582834823) (lf 106115557187765) (lf 193520556802080) (lf 3244397)) (node (lf 123708011454617) (lf 1712329) (lf 1941613) (lf 1982578)) (node (lf 11611234445) (lf 114912858316945) (lf 991347) (lf 133056342933606))) (node (node (lf 113811198713999) (lf 12148170901) (lf 122610245066955) (lf 3326259)) (node (lf 50029725442067) (lf 9298023808194401697964) (lf 16242262243) (lf 3473789)) (node (lf 96218610196615) (lf 129206375243915) (lf 1135037413930401964) (lf 138550679928886)) (node (lf 97318524510375) (lf 8855446076609906933904) (lf 16712106216) (lf 97318524510375)))) (node (node (node (lf 11208417415) (lf 62126769446929) (lf 16443416787) (lf 139104664527037)) (node (lf 7674638256168252850316) (lf 66524816023605) (lf 123709890977997) (lf 3359055)) (node (lf 121508719730843) (lf 1679561) (lf 132506789404841) (lf 102264782405656)) (node (lf 11342766217) (lf 14832738445) (lf 138005152948403) (lf 119860592590926))) (node (node (lf 11476770955) (lf 132503030800529) (lf 118211661586583) (lf 3350935)) (node (lf 15944596496403) (lf 9224218816401005428890) (lf 9298167940976811278492) (lf 3539297)) (node (lf 35736342700049) (lf 127007486173319) (lf 138004616011979) (lf 138548935098396)) (node (lf 129204361715851) (lf 999913480378695822) (lf 139104933028083) (lf 128657491050586))) (node (node (lf 112710479126669) (lf 133603213631667) (lf 15101141145) (lf 3326245)) (node (lf 118209782145159) (lf 103916399665309) (lf 123710025212065) (lf 3457393)) (node (lf 1008911880453062800) (lf 1646729) (lf 139104396091627) (lf 123156980039726)) (node (lf 15906250925) (lf 132506252353743) (lf 942183) (lf 136355146301546))) (node (node (lf 927820697673220230) (lf 16443154581) (lf 9224371956933029675210) (lf 3506491)) (node (lf 10404224881745549475850) (lf 9298023808193998979228) (lf 128108608643239) (lf 83572547584016)) (node (lf 127004935774343) (lf 129207314768011) (lf 1657386792527921200) (lf 119859250413626)) (node (lf 96768768688294) (lf 120410953392339) (lf 16980598971) (lf 96768768688294))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1d7e38982150ebd 0x1d7610a821f0eb9 0x1d7438282130e15 0x1c2e1e483a68e0b) (w 0xef23aec3570649 0x1ee23f5c3c106a2 0x1c07047ed8bca 0x1fc637e86848fdf)) (q (w 0x1a323f9c04500f9 0x13c4282468d8c8a 0x1fde20580088feb 0x19a23fcc4530649) (w 0x1bf433c47fb8dfa 0x1c0a3fec6b50cf3 0x223ffc75507a2 0x1fc4334480184c2))) (q (q (w 0x200e1bc847e8cd3 0x1d72402c1a10a5d 0x201e1df875d871e 0xc92404c6fd0db5) (w 0xc921eec3d707ba 0x1af4325480b86e2 0x20360de82048c97 0x1b6a407c1a70579)) (q (w 0x84c18548118ff6 0xf440a084da9027 0x17642ed87b0902b 0x205c3f687d8902f) (w 0x176c2f487748fdb 0x1ee42ee8768902f 0x201c1e04769902e 0x17642ee876e900f)))) (q (q (q (w 0x1dd42f387d8902f 0x6a40f84817902e 0x206e3a087451033 0x19ca40ec2630011) (w 0x59412786570dda 0x207e16483048ce7 0x20862dd82cb0c25 0x83e10785170afd)) (q (w 0x208e0ea81d90c4d 0x1632412c6790d09 0x146c2c748278abe 0x20ae20d875c9053) (w 0x16c2416c1830a0d 0x1bd435b482f8b7e 0x20ce26c88318de6 0x20d63a382f10eb5))) (q (q (w 0x1a2c41bc6bd0d75 0xc2441dc4d91073 0x20fe11e8314907b 0x19b4351c6bd0d45) (w 0x1bcc37a86869083 0x40c08380089087 0x4040828008908b 0x212637e86a8908f)) (q (w 0x190c33f484b8d6a 0x213637a867a8c87 0x1bc2321c6430d5d 0x76c17e484f9092) (w 0xeda428c311062a 0x12b419248538676 0x6a43a944ad8962 0x1fe622487f890ab))))) (q (q (q (q (w 0xc2242bc18303fd 0x103400448599072 0x44a42ec37f10b7 0xc92089c115000e) (w 0x17743b3411587a6 0x17a43b2485f8f56 0x17a43a548618f1e 0x191433748638e86)) (q (w 0x21960d882008cdf 0x1dda433c2230625 0x60c14b48698bd2 0x21b6253832490d7) (w 0x1d3a437c6f50de5 0x1f3a438c747107a 0xa6e3b687930536 0x1e22439c22302d9))) (q (q (w 0x1d623bec77d0bb6 0x21de3a588758bb6 0x1d0c43cc5dd0eb1 0x59431f865e90f7) (w 0x197e02182048c7f 0xae2439c22910e5 0x21f616c830f03a6 0x21fe15d80490571)) (q (w 0x7cc440c7fb0d69 0x6f42a8488389b2 0x17743cc48858c12 0x17743e747998eca) (w 0x8c418747cf8eda 0x22262df85ae910f 0x1532445c0490011 0x17f4319488d89e2)))) (q (q (q (w 0x22462638632911f 0x1ad4449c6fd0d3d 0x1aae37a86aa912b 0x1ec244bc33b077d) (w 0x143244cc7b50a36 0x1f244dc1790a3e 0x22761df83b7008e 0x13a41db83910649)) (q (w 0x228613a828e913f 0x21ca44fc3d3113d 0x11fa451c1831142 0x60c28648a586f6) (w 0x22a60c18204914f 0x22ae16482c70e7d 0x18c40dd865f0579 0x1d5c27687528cbf))) (q (q (w 0x22b6254812689db 0x14b2457c1a10b25 0x22c62c8858f06b2 0x22ce13c859f04cd) (w 0x22d60ba82290405 0x22de2f285df0f6d 0x22e616b82510571 0x22ee069825d0521)) (q (w 0x22f61ab835d0b25 0xf041ab838f07f1 0x190436f48bf877e 0x1f4424887bc9183) (w 0x78c2a848c38e6e 0xe642bc48c583aa 0xc8419183f8918f 0x1bf637e86cc9193)))))) (q (q (q (q (q (w 0xab2465c33f077d 0xc2a466c2cf0352 0x20442bf48cf8422 0xfc022809891a3) (w 0x23561cc857691a7 0x164a46bc5930b1e 0x15dc18f83990a5a 0x1fc436648d99162)) (q (w 0x1fc603880088d9b 0x1bf437848db80ea 0x237e0e9816c91bb 0x712470c685060d) (w 0x238e15d82c103aa 0x432b86ed0c69 0x109c068463582ca 0x23961af802e81a3))) (q (q (w 0x239e0f886690611 0x1b72474c351068d 0x841df46dd90de 0xf0447483bc91d7) (w 0x23b60e981c691d3 0x19ec477c6f50cd5 0x81447682028cf7 0x209641282ac91db)) (q (w 0x8f4478c2fd061d 0x1d52479c16702d2 0xf6c19248f58ab2 0x1916322868091ef) (w 0x1bc2340c5570c2d 0x12c2aa48f98cf2 0xde41e048fb8092 0x16441ac83f291fb)))) (q (q (q (w 0x11c2aa48ff8b1e 0x202434f4901808a 0x190632086888d3f 0x1b7a404c4290975) (w 0x157c31246418c82 0x240e11d816c8dbf 0x7c2436c4a310d9 0x1b84368490591a2)) (q (w 0x802484c67d120f 0x802485c1d503b6 0x9f42e8490d833a 0x18a2487c62b0c4a) (w 0x6a429b491185d6 0x242648482ac9227 0x1bd436749158a6e 0x24662ab862a922f))) (q (q (w 0x163248dc6450551 0x20440f8491d8a3a 0x1b3e47786ce9023 0xdac34886ed0d39) (w 0x84438c436b863a 0x7a410986918ec2 0x1a4638286908d3b 0x12223b0c5590c2d)) (q (w 0x1602477c603080e 0x23440f9491f8ab2 0x248619d83c091a3 0xc92491c3310649) (w 0xb3c397449f893e 0x249621183248e5f 0xeda493c39706ae 0x112c19249298662))))) (q (q (q (q (w 0xcf4221492b888a 0x24be22e8324925b 0x127a498c41d0649 0x59c123449d893a) (w 0xf6408a42478492 0x9261ef83b6822b 0xf6632386f10c2d 0x188424fc27d0ba9)) (q (w 0xfae1f583248c8f 0xb02499c25f052d 0xb6415e493584be 0x24e62128624926f) (w 0x135a49dc3530685 0xc8c25f493d90b2 0xf4426d44bd897a 0x24fe02583c0897f))) (q (q (w 0x16b2371c6bd0dc5 0xde41db49418852 0x37406f80089287 0x12241c88482928b) (w 0x181412f85b4928f 0x252e12982909293 0x25360ac83e709d1 0x120c23f804b0709)) (q (w 0x25461ce8576929f 0xf6623683d90d51 0x1352354c23d0b1d 0x254e1e483a9112a) (w 0x9224aac5590a65 0x146c2c94249898e 0x25660a4831092af 0x256e22f84590649)))) (q (q (q (w 0xfaa497c457125d 0x77c4a843eb87ca 0x1ab24a8c5930b1a 0x14e423686d10dc2) (w 0x15bc19246d186ce 0xae2370c8bd0b1e 0x18ca4aec27904fa 0x17e4312495f8c0a)) (q (w 0x27c008803092c3 0xcec22140118146 0x24341024963899a 0xefc00d889c921b) (w 0x12c02183bc92cb 0x11bc42584d692cf 0x1aee37186ba92d3 0x16ba371c21b0afd))) (q (q (w 0x145c371496b84be 0x5b42b385d48dc7 0x136c44a83a692db 0x25c61e4857c92df) (w 0x24d24b9c053009d 0x141a4bac6010382 0xf1426d49778a3e 0x25ee11d831492f3)) (q (w 0x70a4bec19d0315 0x5ec14a497f83b2 0x260e16d89589303 0x256218ec6930639) (w 0x5fc4bb469385e2 0x185a4bbc16d0af2 0x50c18389859086 0xf0c26c49878592))))))) (q (q (q (q (q (q (w 0x262e41886109313 0x26362bc81d90aa9 0x224c7c1c11039 0x741db499186fa) (w 0xb3c1554993877a 0x1bd43798616932b 0xedc4c983468de7 0x26661e48580932f)) (q (w 0x62a4cdc98f0385 0xa3c148899d803e 0xa440b4899c933f 0x2cc148499d851e) (w 0x148c0be85069343 0x170c12a85ae9347 0x141c0118342934b 0xcfc28749a78a0a))) (q (q (w 0x1414402850e9353 0x26ae1588264900b 0x15424d6c5bf12c1 0x14aa4d7c1a706c6) (w 0x9542d849b18342 0x36c23449b38b86 0xdcc23f49b58886 0x16d413c85d4936f)) (q (w 0x26742ea49b98b5a 0x26ee0e981c2933b 0x26f61d4889509b1 0x1222357c6bd0d5d) (w 0x1ff415746bd821a 0x128e2518960937f 0x15342a5804d0705 0x270e11b816c9383)))) (q (q (q (w 0xf02354c6a90b1e 0x12b44b049c58a92 0x27260588008938f 0xc2a4e5c51b0b19) (w 0x7c14749cd8532 0x132447749cf8522 0x214e266885291df 0x2232348c3010d21)) (q (w 0x10a4323488d8c02 0x229626588a48c8f 0x2602496c4cd1259 0x132c401498181ae) (w 0x227e18f889e9007 0x231dc63b0001 0x18dc000463d8c7a 0x631c80008c6f))) (q (q (w 0x59231cc65702c9 0x196c0b246578cb2 0x59632e81648cb3 0x17aa1a7c69b069d) (w 0x1bd432945eb8dd2 0x1936347864c8ca7 0x1b0232ac68f0ca9 0x1bb434a465b8dda)) (q (w 0x198637686608cbb 0x1b0a332c6ed0cc9 0x1bbc31b468f8dde 0x195e37786568c6f) (w 0x1962000c6eb0001 0x1acc32446598dd6 0x1a5635986a68c93 0x199a31dc6b30c75))))) (q (q (q (q (w 0x1a0c33b46678d06 0x18f6341863c8cef 0x992341c6071005 0x1aac350469b830e) (w 0x1ace07c89948d4f 0x5b2360c8f90c25 0xb1c18346c383b6 0x1bae1ce85908dd3)) (q (w 0x442376c0490389 0xa9c29b46ef8092 0x1bd63208580854f 0x200e11b823d02d9) (w 0x25024cac36d132d 0x107c2da4941883a 0x11c1c3441f8b5e 0x27461df83b7132f))) (q (q (w 0x16342c981df0aed 0x18a40f1857493a7 0x185c427847093ab 0x275e167849101f2) (w 0x276616486410611 0x103a4c2c9850611 0x2e420749db8166 0x13bc31e86c693bb)) (q (w 0xf9c0a784e88c7b 0x1bd418449df8966 0x27861fd85b08deb 0x5bc28649e3849a) (w 0x17dc27f828e93cb 0x27a628d895093cf 0x26124f5c24d0521 0x16342c98557040e)))) (q (q (q (w 0x61c00449858a36 0x27be16e862a93db 0x110a4f8c19d051d 0xb0c18949f38682) (w 0xd9c1ec49f5840e 0x166423743d98ab2 0x18a22ccc6150d66 0x7642bc49f785ce)) (q (w 0x27ee00d800893f3 0x9124fec2e902d9 0x27fe18a831103b6 0x280611b82d90625) (w 0x1aca501c5590af9 0x27543124a058c8a 0x3d424249d58b96 0x3e42cc4a0786c6))) (q (q (w 0x19042c145998922 0x2e44d04a098616 0x4ac05580ce9343 0x742214a0b825e) (w 0x283e09e893c941b 0xcba508c5c702d9 0x20dc26a4a13801e 0x12d425b8324942b)) (q (w 0x285e0ed862a896b 0x5b249cc4231271 0xc1a50cc23f0472 0x1b5c2ad4a1b8286) (w 0xcdc28e85048ab7 0x287627b85048daf 0x163a50fc3370a09 0xe9a510c59106b2)))))) (q (q (q (q (q (w 0x152a509c3a91426 0x10042d64a2389e2 0xa52512c5f90b8a 0x9540b64a2782fa) (w 0x28ae0ce816c9453 0x152a516c2f302d9 0x110a517c56106e6 0xe5404d4a3181b2)) (q (w 0x28d606f89f29467 0x135a51bc63f0d95 0x28ee30a8a399062 0xc1c51ec83909ad) (w 0x29064a089b8947f 0x692521c10711dd 0xd542834a458056 0xb7415e4a478a1e))) (q (q (w 0x16c431082ba9493 0x29361638a0e9497 0x13c451183911381 0xd5c1ae8826949f) (w 0x294e08282bc94a3 0x13a252ac0c50175 0x1c2074a5787d6 0x6dc15e4a598706)) (q (w 0x111452b4a5b85b2 0x14744e94a5d898a 0x97c1474a5f863e 0x298e172816c94c3) (w 0xc92532c49b09b1 0xc52252c4a9094a 0xe744fc4a678482 0x17da4fcc54b0aaa)))) (q (q (q (w 0x21bc30a8a698b6e 0x26141e184d90d6e 0x1a7c2c049858a36 0x1364418861694d7) (w 0x622418c49b059e 0x15ac3124a6d8046 0x141c536850494df 0x29c62b0854a94db)) (q (w 0xc92517c607145d 0x111c1924a738a4a 0x14842824a7588a2 0x287e2908a1e94ef) (w 0x29e62828353134d 0x29ee231845b0649 0xc9253ec5610b19 0xb241834a7f8aca))) (q (q (w 0x2a0e08184829503 0x17da542c2c90611 0xb843144a878b9a 0x19940d54a898b9a) (w 0x14442824a8b8c72 0xb7c12882ba951b 0x27664ec8582951f 0x2a4617982f502d9)) (q (w 0x24f2549c6090c65 0x9440b64a958592 0xa54148817d152f 0x2a6e010893a9533) (w 0x26b253ec3eb14f9 0x10d41484a9d90da 0x2a861648984953f 0x18a2551c35714bd))))) (q (q (q (q (w 0x1aec26c4aa583c6 0x16f418d8518954f 0xe741c9847e8637 0x2aae25389ac9553) (w 0x1b4a4fec2ed13f9 0x2aa453a4aad906e 0x2abe30184070992 0xaea558c3970649)) (q (w 0xf245014ab384be 0x170c12c85b0956b 0x29d45578aaa956f 0x2abe02e80989557) (w 0x2ae6192856b1359 0x27762d689dd0b5d 0x267a55dc2d9061d 0x196c31c4abd84be))) (q (q (w 0x166616785988cb7 0xc9255fc1a30a55 0xcec2824ac18ac2 0x88432b86709587) (w 0x149c28d818a8443 0x158c11c85908caf 0x27564ea83248ce3 0x1602562c0b10575)) (q (w 0x12942424ac78d76 0x2b2e02283bc9593 0xc52538c36f14e1 0xbac0b64acd82ba) (w 0xc8425d4acf85de 0x85c10d863e95a3 0x9ae135867295a7 0x42e085810d0011)))) (q (q (q (w 0x15fa56ac4050649 0x17dc1878511040e 0x1b2c373831a95af 0x534188431b8c7e) (w 0x2b661c889248d97 0x100456dc5c10b59 0x2b7e1c9858c95bb 0x2b861ea851b10a6)) (q (w 0x23da571c36f076d 0x14944e948f787aa 0x24a2572c32507b6 0x24e4192492987b6) (w 0xefa573c55f14a2 0x265e19d8853132e 0xb0256fcadf13a5 0xd544e94ae984c6))) (q (q (w 0xc7c301860113a2 0xe44498435587b6 0x274e35d84da9263 0x1034541457d8afa) (w 0xcfc2864a838c06 0x106c2094aeb830e 0x2dc057896295db 0x14141ae880495df)) (q (w 0xc8c2b5890e95e3 0x29de1998a76921f 0x160a579c5230bed 0xf4425f8af58d76) (w 0x2be640e82ba95ef 0xab257dc08b12c9 0x17fc31946438c86 0x2bfe126828e95fb)))))))) (q (q (q (q (q (q (q (w 0xc7c1a98a5113a1 0x2c0e56783109603 0x1892582c5cd0c51 0x15943124b07924e) (w 0x2c2e35186d29613 0x2c36192839d0b19 0x24ba587c51b0a09 0x17d42c64b1187a6)) (q (w 0x189a589c56b0c4a 0xb5c0b64b1583be 0x2c6621285d2962f 0x18043194b1b8bee) (w 0xf4456384be963b 0x126c09d8a3a958f 0x2c8607c846e963f 0x22402c4f11009))) (q (q (w 0x2a52591c01f0166 0x6f41604a95891a 0x123441d8a84964b 0x2ca62788554964f) (w 0x2cae1e083d7070d 0x201a596c2cf0c2d 0x2cbe496833d0836 0x28fa598c641123d)) (q (w 0xb7c0b64b338546 0x9cc30a4b3585c6 0x2a12139c2d1060e 0xc9259bc2c9104a) (w 0x293259cc4b3095e 0xa741834a4d891e 0x13ac5464b3b858a 0x109420d85ac951b)))) (q (q (q (w 0x2cfe0398202967b 0x2d060a28211164d 0x80a5a1c4f11679 0x8025a2c4ff0b16) (w 0x1e41e04b47844e 0x2d2e20d840e9693 0x2d36486818d0409 0x11fa5a7c2750c51)) (q (w 0x24ba5a8c485016e 0x1b7a53ec45714fa 0x150431946df8bf6 0x106c4ed45418b22) (w 0x2d561c7838696a7 0x2d5e26b884b08d9 0x15542a683930705 0x2d6e1f084e896b3))) (q (q (w 0xaea5aec2e90621 0x2ac0974b5f84c6 0x77c3154b618256 0x13c44c64b6383b6) (w 0xd74192498d9446 0x9642e185ae96cb 0x2da60bc81fe96cf 0xae25b5c2d9162d)) (q (w 0x16425b6c2bd016a 0x7840314b6f83b6 0x23325b8c1270252 0xccc1924b7381f2) (w 0xa6c22a872296eb 0x23b43a0429b8532 0x2de609d872896ef 0xb3c46688f90ec1))))) (q (q (q (q (w 0xcf403a83b8919b 0xcf403a83be8773 0x2dee2da875691f3 0x12025bec6030b69) (w 0xedc1e089270086 0x80c3a04b7f86f6 0x1e403d80089703 0x14e25c2c7411707)) (q (w 0x182c35e49099212 0x69c33781f08d7b 0x247c0d48810970f 0x2e261c783f29023) (w 0xe1421186070905 0x20941844b8b864a 0x76c13a82fe904b 0x121420e8ab0971b))) (q (q (w 0x181c3194ab18912 0x2d565aa83be971f 0xd12415c82b077d 0x16d25c8c44306a6) (w 0x9e42da4b93880e 0x16d25cac4070b5a 0x2e562038b9504ca 0x2e2e24489471715)) (q (w 0x2cc610f8b311509 0x163a5cbc1830529 0x6840c44b9983b2 0xc220c4c5050a1e) (w 0x1db25cdc2c70272 0x106c496429b8536 0x1f2c1f187128edb 0xaa25cec2130422)))) (q (q (q (w 0x25fc2a5467b8cf6 0x1b3c29b497f8aaa 0x2e7e1ae850c8d9f 0x2ac25d0c33b0a1d) (w 0x2e8e1e083bd06a2 0xa425cac6031729 0xa540c5816904ce 0x2e9e2fc8632974b)) (q (w 0x247a5d4c5fb0c65 0xe7425d4bab954e 0x2ebe3148627175b 0x7ba5d8c2790bed) (w 0x84c4e64bb38cde 0x24844158962939b 0x19a40f7482b8676 0x2ed611b8aba8cd3))) (q (q (w 0xa525dbc1e30af1 0x143a5dccba50036 0x2e2a5ddc01b003a 0x2a125c5c443066e) (w 0x10742424bbd8422 0x2bfa208c6bd0822 0x19140f782a902de 0x146c2834aff8cde)) (q (w 0x2f062b8862a977f 0xd1a560c8bd1581 0x2fc08d4bc386a6 0x14942c640bf81ee) (w 0x2f165b285f681ef 0xe4413a89ab0aa5 0x2f142b289610c4e 0x16fc2d785ad0172)))))) (q (q (q (q (q (w 0xe4c2aa49ab967a 0x10c44ee4bc78a9a 0x84c4824bc98c66 0x2f2e0348702920b) (w 0x84c3a34bcd8e92 0xcb619683aa979f 0x15f25e8c3cd0b05 0x179c3ea457d8792)) (q (w 0x15f43a74bd38ee6 0x1d542be874897ab 0x17943a84bd78e9e 0x1d2a5edc74b17b3) (w 0x17a43b74bdd8bca 0x101c3d8cbdd0f62 0x12343ad4bdf8b5a 0x2f7c5e44be18e9a))) (q (q (w 0x6225e4cb3d0b5a 0x2f7e0e180031276 0x1ae45f1c8c10afd 0x2f9424d84d697cb) (w 0x1d542be87ad0e62 0x3cc09885110e9e 0x143c1038021002e 0x245dd81850406)) (q (w 0x9dc0968bdf037e 0x119c0b6827504b2 0xe842b4831f0a46 0x26342aa8a790aae) (w 0x11cc26184cb1446 0x10c44ee847708f2 0x16b405c89ab163a 0x1d4200bcb3d0b5e)))) (q (q (q (w 0x5c5e44bdf8bce 0x27745178bc4802f 0x2cf400b86330862 0x158c2a640178b5a) (w 0x2f165ef8742945f 0x1d1c5e4c13d0e51 0x15345db82bc97cb 0xc8c4ee4bb7978e)) (q (w 0x27e42a584850af2 0x5a4fcc04d0092 0x29ac3854be78c0a 0x15542a683630aae) (w 0x6fc1024a6b8792 0x27be2ff89ee97d3 0xea25f5c1d5038d 0x10c4fd46a78d4e))) (q (q (w 0x2db44fdc20103fe 0x2fbe0d78bed857a 0x1a7c1d44bf182da 0x60406b82968d3f) (w 0xb040ea82ba97e7 0x26f61b389bc97eb 0x291c1a14bf78796 0x2fee278850e97f3)) (q (w 0x23b25fec4f10a0d 0x1e9a5ffc2050366 0x1cfa600c3cb07a2 0x160a601c48d091e) (w 0x1b1c2774aa7954e 0xd9c1d34c058c7e 0x301e1b383a8874f 0xa5a604c40b1721))))) (q (q (q (q (w 0xf2c26d4c0b8302 0x303e3048b58981b 0x1f125afc60516bd 0x1cd660187350936) (w 0x189a3e2c6090389 0x19843644c118b7e 0x34606880f28d93 0x303a2bac39d0ae9)) (q (w 0x16dc4f04c0f837a 0x1cd639a88c293c3 0x2d7c30280b70b61 0x189c2ba86289187) (w 0x304e262874e8aeb 0x2cfa60ac49b0e51 0x1bc004417782ee 0x1d5a60cc073182f))) (q (q (w 0x21dc2f08c1b935a 0xfb41924c1d8e96 0x7c10143e787ce 0x7640b643ed8032) (w 0xfb61f689c8983f 0x5b2610c295051e 0x30961168c23844e 0xe5c256886d0975)) (q (w 0x13d2613c429096a 0x30a62a8854f0c02 0x59c0b5860917e1 0x26c25f8c1e303be) (w 0x30ae2fb89b186ba 0x41c2424c2d9632 0xc7c1fb4c2f86fe 0xc8c1f943f587ea)))) (q (q (q (w 0x257402482ba87ef 0x30c6318827904fa 0x30ce0ec81df03fd 0x1d6261ac3c909b1) (w 0x177c2ec87571822 0x80c02281c6986f 0x30ee2d184f49873 0x297a61ec2dd061d)) (q (w 0x28aa52fc32107d6 0x28ae2c685930ada 0x288218bc19d062d 0xc5c0b6856d046e) (w 0x5143948747106a 0xc5e30781310276 0x1d5a41ac5db0e95 0x1d642df8c3f8bc2))) (q (q (w 0x18e2620c74b106a 0x2c197826f0cba 0xeac18583090332 0x192c35186850112) (w 0x2f340f9866d0ff6 0x10bc1e188f70e92 0xd2428e8c411456 0x13e4381816f0642)) (q (w 0x76c29285948017 0x1d442ec8c370eb2 0x2c1a0ccc56d123a 0x177c3ac87570b7e) (w 0x2c3a3432f8bb2 0x76c11b87410c4e 0x288418b8207044e 0x1c0c19787510a1a))))))) (q (q (q (q (q (q (w 0x6641ac835107de 0x2e2b681c902d6 0xc5e3138c270c55 0x294142859b0ce5) (w 0x46c155819704e2 0x19543228969060e 0x136443886bf0d1a 0x1d3c09e848f01f2)) (q (w 0xe3c19240a58e8e 0x132420385c508fe 0x1d64414875084e3 0x1d32197c5d70bbe) (w 0x9c41f580a5814a 0xf0c3108c1d0b8a 0x292138c3170586 0x9c431289c710da))) (q (q (w 0x1d14394832f0eae 0xb9417a81db05de 0x7241e183170586 0x15b45b740a58ada) (w 0x2f345fb4271814a 0x214c09c87530e92 0x1c0c3a087470aa2 0x89c11b81d310ee)) (q (w 0xe442c889cb1432 0xc943a7874d0e52 0x12b443684b50ea2 0x18ac61b848b0852) (w 0x5ac05282710c4e 0xfac3a740a58ada 0x29419081990016 0x29646287528017)))) (q (q (q (w 0x189a0ccc04b021d 0x9c62ff85cd05c2 0x12ea197c5df0ead 0x134423585958846) (w 0x12b43a7464b8232 0x12d43a687290c96 0xe742c9852510da 0x192e13885ff1512)) (q (w 0x249c3258587150d 0x9c62ff8a8904e2 0x1d5c2c3c5e30e85 0x17dc30e858c8c97) (w 0x17da32ec527124e 0x84438146738a4e 0x247621c829490e3 0x1d2c3a1817d0c66))) (q (q (w 0x177c2f085e30ea2 0x17fc33985bf0eae 0x271e2f187568ce7 0x9c6138867302d9) (w 0x2422339c5e70e85 0x1d041d181a906c6 0x56c07c82330122 0x295c2c8874d0e52)) (q (w 0x17f416182f305d6 0x18bc3a984ed0c62 0x15ac36f8625135a 0x118422b84ad07ca) (w 0x26b41974091925e 0x15ac53a8bdc87cb 0xf9628d875107ca 0x189c276c5f9065d))))) (q (q (q (q (w 0x16b43ab49098ea2 0x293410385909513 0x15ac48482eb0e8e 0x108c3a68729064a) (w 0xf9443684b5124e 0x5b43a880910e9e 0x149c292851b0bea 0x5b2048c2710e8a)) (q (w 0x9c60488a870cba 0xf962c686190bed 0x1d4230cc5e90e85 0x22dc3a8465d8bbe) (w 0x28ac2838a75116f 0x17dc2df84f71626 0x136a1f2c82707ca 0x1d3c0a2885990b2))) (q (q (w 0xc5c49c82c307d6 0x197218bc3570786 0xc5c2fd84f70a0e 0x1c0c3a389ad0eae) (w 0x28640ce823d0b12 0x17da18bc3e5040e 0x163c2b583250b96 0x5b41f28357062e)) (q (w 0x24454382710122 0x9c61b3874c8123 0xc9218bc36708e1 0x146c3a843e587de) (w 0x1d2c43b85e50b13 0x24e617986289213 0x93a515ca751695 0x198c33a817302c6)))) (q (q (q (w 0xab400680a70c76 0x19e40f781f10552 0x6a418286850ff6 0x7c401982ac82c7) (w 0x1a14331c7fb0cf2 0x58e0d4830502c6 0x14d2331c1a90cc5 0xd4c3fa46758352)) (q (w 0x1c4bf4b1386ba 0x2dbe0be817904ca 0x16d42e1898f02da 0x2fde27886010b5a) (w 0x2d2c00484cb13f1 0x27e630080b90b4a 0x170c0b6817d0c31 0x2f1c5fb89f90b5e))) (q (q (w 0x15942b4874b09e2 0x2d0c192836f1446 0x27e42d74c1d8c02 0x141a4fcc6010b5a) (w 0x15944fc85f5183a 0xc94538836f1446 0xcec27886011686 0x2b524fcc333067e)) (q (w 0x6e4511800906de 0xcfc30089f903b2 0x101400449f98666 0x15545e3837d064a) (w 0xcfc278860113f2 0x148c28349f98666 0x15a45fb816d15ab 0xc945e3836f1446)))))) (q (q (q (q (q (w 0x27e42d685c10b86 0xccc19f84f10c02 0x147c5b7850693f3 0x26340ec898f02da) (w 0x13c43008a230aaa 0x78c096872896df 0x155c2bc89d703ca 0x27e443b4c1d8eb6)) (q (w 0x13245c549f98676 0x309e130887a9717 0x309c004834110ed 0x142074c27809a) (w 0xd043fb4c378686 0xc941b98c368fef 0xce442d89c0986f 0x107c3fb8c37063e))) (q (q (w 0x150c0268c270b6a 0x150e4fc84f10c02 0x296242dc37f0011 0xaf4132485d90ba) (w 0x29aa52cc0070096 0xc3c3a787470426 0x2405a84830986 0x5e43a08a590706)) (q (w 0x1d540b6819d02fa 0x157c2b3861f0c3a 0x16b42da89b904f2 0xcdc19c8a4710ba) (w 0x27e43a483270642 0x18042a18bc70a9a 0x2e2c1a1461f89e2 0x296600280b50162)))) (q (q (q (w 0x269c0b38a2f0a5d 0x2964004834112ee 0x100c2d685c90b8a 0x107c2a689f906fe) (w 0x150c5e3861f064a 0x29b24bbc4f10c02 0x30743a28bf104be 0x15340b68a2f0a5e)) (q (w 0x2f1c192841f1282 0x21ea52cc4f10c02 0x15e428f850702fa 0x17242168a5902ce) (w 0xd0c2008a250b5a 0x1d341c180030096 0x2f1c30f832512ee 0x18041b185430a9a))) (q (q (w 0x2dba2a1c9f909e2 0x100451285ad0b92 0x13c43008323083e 0x29b412a82908c3f) (w 0x9924bbc1690a5e 0x17540b685af144e 0x15944dc843f12ee 0xd0c30f83250ac2)) (q (w 0xc00381bf0382 0x155451181d913f2 0x10fe27886010a86 0x1fdc30f8a7f1371) (w 0x150c51184f10682 0x10fe21f88770c02 0x7bc5e682070139 0x164c3aa41f583ea))))) (q (q (q (q (w 0x1c0c5e583ab079a 0xcdc43b4543813a 0x148c60f443f887e 0x30dc4d38bc71446) (w 0x18043fb8353064a 0x170c2e089f909e2 0x8c5fb461f887e 0x7640b685230a0e)) (q (w 0x10fc27886011446 0x8c0bc899a92ef 0x13c40b685230a0e 0x8c400499b887e) (w 0x1a9252cc50714da 0x4b43858729140a 0x113405a80ad0e9e 0x1d2419383430012))) (q (q (w 0xa541324a05849a 0x140450280050042 0x6dc0d9874514b2 0x1d544cd816703aa) (w 0xe4c1ca874d1396 0xd8c1b9838f0722 0x27e41928bc712ee 0x16d421f85c30b82)) (q (w 0x18624bbc4f10c02 0xce43a5800904c2 0x187c2da8977066e 0x187e3ad84f10c02) (w 0x25de2d78255002d 0xe0a4cdc60109e2 0x25fc61b84770646 0x18042d68bff0c66)))) (q (q (q (w 0x97c5f3447789e2 0x148c4cd816d08ee 0xce45dd8023134e 0x16bc3fb80b90012) (w 0x13c4300861f0b5a 0x223219cc43f13f2 0x268c0b685671046 0x16fc4d585af04aa)) (q (w 0x16b223bc4f10c02 0xdfc5e380071456 0x11dc19c81b90aaa 0x187e2788601087e) (w 0x17043fbc3530649 0x5b40dc8bc70c3e 0x11dc19c82551346 0x187e2788601087e))) (q (q (w 0x9944c78bc70fed 0x13c430085c10b86 0x11dc19c80070006 0x187c00b861f087e) (w 0x187e21f84f10c02 0x67c2a1884103e9 0x5b44638741033a 0x69c0ec81bf007e)) (q (w 0x21720fac16f0e92 0x15545e38325066e 0x11dc19c800313f2 0x187c20f85b5087e) (w 0x7d22a1c4f10c02 0x288c48089f9064e 0x5b42918507009a 0x11dc19c85430372))))))))) (q (q (q (q (q (q (q (q (w 0x180430f85af0b86 0x67456084f1087e 0x288c0b685230a0e 0x170c2a1804d0372) (w 0xce430f85af083e 0x13c4300843f08ee 0x158428e832483eb 0x14bc18f898c8673)) (q (w 0x107c2e185c70672 0x6240b682550b5e 0x1340df81b91446 0x143c0d086010006) (w 0x10fe0fa87f509e2 0x70c05c81850011 0x170c5b385ad0b5e 0x240c281c28a87))) (q (q (w 0x16b42d780b904b2 0x2c8c148887a8c3f 0x172413c85c71372 0x143c0b585430c3e) (w 0x180421f81f509e2 0x187e34d80088a87 0x17d42ea469b8172 0x10fc34d85af083e)) (q (w 0x5b430781b70c02 0x13c428781a10a86 0x62234dc1f50fea 0x143c30f800504c2) (w 0x187e245862a8313 0x1d6c2df840b10ed 0x6242da85af0d36 0x6dc300843f0366)))) (q (q (q (w 0x143c0d0854302da 0x1fde0fa87f509e2 0x1fdc004818710f5 0x16d434d875b0b7e) (w 0x6cc0db81890b5e 0x180421f854302da 0x1fd4278850f0342 0x95443d443f83ea)) (q (w 0x5b42e385af0a87 0x143c0d084770ace 0x10fc2a681f50fea 0x99223bc60109e2) (w 0x1a6e0b5818317e2 0x1c0c5e6821511a1 0x624480837d013a 0x143c0b787f50a22))) (q (q (w 0x15342ab855503ea 0x1d0430084f1087e 0x217612f887a8fef 0x17542d7869b0fee) (w 0x14bc190835906c2 0x7d43fa850f0342 0x7940ef816b0eaa 0x153423b8bc70af2)) (q (w 0xd6630084f1087e 0x148419285c1002d 0x10fc5e381f50fea 0x307200bc4f10c02) (w 0x97c3a281890096 0x100c210874d002e 0x250420f85ad0d36 0xd6429083250b82))))) (q (q (q (q (w 0x143c3fa857902d6 0xd8c5e3854d03ea 0x13c4300843f0aaa 0x150c20f401788ee) (w 0x146c517833902da 0x1fd428781a1002e 0x13c421f854d03ea 0x96c20f40178c02)) (q (w 0x684517833902da 0x15340fa87f50a1e 0x5c30084f1087e 0xc842e088048313) (w 0x26e429083248673 0x16b40b685670672 0x143c0d080b904b6 0x2f1c2a681f50fea))) (q (q (w 0x5c2788601087e 0x171c2bc40178312 0xc94290896d02d6 0x62400b85af083e) (w 0x68421f854d178e 0x13c40fa87f50a1e 0x265449740178c02 0x1dc1de418988ba)) (q (w 0xbea0fac4c707c2 0x185212dc2f902d6 0x18ba17cc49b1066 0x222217dc4b505ea) (w 0x78c45843398bf2 0xd86114831486b3 0x9e42d280b904cd 0x108613c828e87c3)))) (q (q (q (w 0xc3a21fc0dd0011 0x5b423bc22305de 0x1c0c1e88aa68a87 0xc3c3aa8207045e) (w 0x1140ff469b910e 0xa3c05882668feb 0x5d40b647f7852a 0xfec3578b20900b)) (q (w 0x11dc17c875a9067 0x16dc161827d02da 0x1ca41e88a6485f3 0x4c40a981490e06) (w 0x231e06d874a9113 0x256a3fac7f50405 0x26bc3a948d1863e 0xf2c40d81f10752))) (q (q (w 0x1d043818749179a 0x21ec2f3858892db 0x5c3ab498d8e86 0x175c4cdc751131f) (w 0x109456049ab8bb2 0x1faa4d7c8d70bee 0x235a4fcc31f070e 0x17e46084a058a4e)) (q (w 0x13cc0bc816c945f 0xaf40dd89c894b3 0xb6c1884a658576 0x1c0c0a2874e94d7) (w 0x9342db8280954f 0x46c1558615017a 0xb3c329884d10de 0x194e1e484da817b)))))) (q (q (q (q (q (w 0x20f6163813d1079 0x119a560c44b0939 0x2e2e18f8b6f8646 0x288a5f3c43516a5) (w 0x182452d4a238c02 0x2d0e3008b4294b7 0x1d1a490c4cd1241 0x5245ae4aa7954e)) (q (w 0x2fc60a9897a96bb 0x128a5c9c6031725 0x181457444a38b8a 0x24a6266892895d3) (w 0xee247cc4cd11f1 0x18145b343b9899a 0x2fde2658b8e96cf 0x302a07bc3db01ed))) (q (q (w 0xd5c58043db81be 0xd5631883549603 0x227a14dc3010535 0x13344cb489f8646) (w 0x2b9e2fd8ae6932f 0x2812415c4cd1055 0xc7c4ca4a0582ce 0x293e3008a4e932b)) (q (w 0x2e8a525c5ff1495 0xc0414ba38996 0x132c4a140818102 0x250e2ff8a488107) (w 0x227a461c2631185 0x132c4ca489f898e 0x29260a18b32932b 0x2cba599c4cb16fd)))) (q (q (q (w 0x17542d74b2f899a 0x645064b7f883e 0xc002810e941b 0x302e2f28782821f) (w 0x135a5f5cbeb03f9 0x307624d8c11906e 0x5b4613c2eb061d 0x1eb41e5871a986f)) (q (w 0x1c041e587309883 0x1fd40ec81c68e03 0xd9c4eb4c4383fe 0x311e1c78382988b) (w 0x62a5b7cb6f07e5 0xa52624c267000a 0x21bc3b04c4b8032 0x60c6154c4d8d6e))) (q (q (w 0x27ea628c295189f 0x291c29749fb8092 0x5643814a478a0e 0xf3462ac74f18a7) (w 0x180c3194c578792 0x316e4a089dc98b3 0x70a62ec4cb0e99 0x317e2a6854b009a)) (q (w 0x2234511804d1375 0x28de51b85189377 0x22630c19d0fed 0x9f42fb4c638302) (w 0x1c4c1e687a098cb 0x31a603c800898cf 0xa42635c253051d 0x13da636c5f704f2))))) (q (q (q (q (w 0x2f1c2bc4c6f84aa 0x2fe42874c718a9a 0xc1be88e897f3 0x31d62ac8ac698e7) (w 0x1d3263bc3670a71 0x2bc0884c798212 0x31f60d981fe98f7 0x31fe1f183df02b9)) (q (w 0x2bc15b87c50575 0x1bb415d47c5800e 0x1bb616b816b1172 0xae2640c0db0521) (w 0x15b43154c838c0a 0x321e55d816c990b 0x29845bf817d09e5 0x76415c4b7f84be))) (q (q (w 0x322e259892a9913 0x2982646c02101c5 0x2aea647cabd033a 0x5d45b54c918446) (w 0x22e40fb830e9927 0x182c3194c9585ae 0x3266114830e992f 0x2db415e804b0221)) (q (w 0x327612c87569937 0x16d264fc1590e9d 0x132c2444ca1816e 0x328e01183be8913) (w 0x1212626cc4d1869 0x1d2a652c60b0212 0x1bb2653c7511242 0x240a654c16d152e)))) (q (q (q (w 0xc4418a82d905ae 0x4c409d87031207 0x32b62d887569957 0x32ae09e8cab0e8d) (w 0x1b763b086dd123d 0xb0415e82e3152d 0x8d411d8a96995f 0x320e12f8c829963)) (q (w 0x8414a4cb38eae 0x298400f8290996b 0x2a5c1484cb784be 0x32ee00f817b1973) (w 0x189a65ec88509ed 0x10ec0714cbf8bfe 0x330e26b874e9983 0x249622183531249))) (q (q (w 0x10fa662c8470e51 0xd04286443f87b6 0x312a664c4f3198f 0xcd41dd4c4b8036) (w 0x3336226874e9997 0x1134667c46101c5 0x97c12885d299a3 0xb04021890a99a7)) (q (w 0x335e0c0820499ab 0x1fd266accd50571 0xb845314cd983b6 0x3376057829099b7) (w 0x203266fc25d056e 0x77c2a6480d9202 0x8543814ce198e2 0x339606e829099c7))))))) (q (q (q (q (q (q (w 0x240a673c183051d 0x5f45fc490382a6 0x3bc21c80e299d3 0xc4454b819d052a) (w 0x2f72675c2bb061e 0x17dc58c895f0872 0x5f43a881a105ba 0xb6416b816d0522)) (q (w 0x33be2ec875899db 0x5b40be875119da 0x1852676c2d905ae 0x1d424f0c46f13c2) (w 0xf7c2c94cf18bb2 0x33b6676828e99e7 0x1d2267ac5e10e95 0x2c6a67bc75306ce))) (q (q (w 0x37c14a4cf98a4e 0x1d442918b1a99f7 0x1d5c2eb87590bbe 0x97c16c82d702da) (w 0x1ca2676cced05ba 0x18ca67ec2db1956 0x1a042c74cff8992 0xb5c0b6823d0586)) (q (w 0x136435b886f05b2 0x1d3c24d8cfd0786 0xb6c39482dd0eb6 0x164a340cced131a) (w 0x8f46768681131a 0x1a0616c82d702da 0x18ca339cced0ce5 0x19cc3a84cfd899a)))) (q (q (q (w 0x340600b87528ce7 0x32ac26b4d038eae 0x1d4c3b086f9106e 0x19cc4e3849b002e) (w 0xb0c3a786810eaa 0xb743ad82db0e52 0xaea339cced0e86 0x23ba340c5ff05c2)) (q (w 0xa524e3c049009a 0x6bc5b64cab82ea 0x1324266879e96db 0x164c2b583f299db) (w 0x1a44de4d058b1e 0xc3c11b8090937b 0x6a436788189a0f 0x341c17780908d9f))) (q (q (w 0x34262df85f69a0f 0x26f248ac1a91229 0x1dfc384877b091e 0x26f63c2872d0f02) (w 0xc42685c0f90e51 0x21041d44d0d85d6 0x21540f74d0f83e2 0x1dec1e589bc9a23)) (q (w 0x1cb4384813b09a2 0x1cb62eb87588277 0x249424149bd8eae 0x344e2648407128e) (w 0xc2268ac1db03fd 0xe842bc4d178426 0x13f40ca85189a33 0x30c43e280088a33))))) (q (q (q (q (w 0xa4400f827d02d6 0x1b9a618c279051e 0x9b412785bd0cee 0x1a743828796849f) (w 0x1dc40b887d284db 0x19d20b8c1f31032 0x325414746778ab2 0x3244114816d152e)) (q (w 0xc4a34ec631061e 0x97c2d84705845e 0x346e11a8312992b 0x30ca321c64308e1) (w 0xa7c0b14c338306 0x175c2ee85d9058a 0x286e1518a1a858b 0x5b201ac0350359))) (q (q (w 0xc720d6c2250456 0x7ca68ec4970926 0x7ba01ac1ef006a 0x35c14a4d1f8cf6) (w 0x1fda691c1871a43 0x16ec6024d258b2e 0x6144d445b98b72 0x7c40068172980b)) (q (w 0x95c15d4d2783de 0xf3e1e784da84af 0x125c24983c906d5 0x6ec66a436b891a) (w 0x247c1e7836a8927 0x21bc46088370ec2 0xc2434386890d16 0xf3e080800886d7)))) (q (q (q (w 0x125e31c86611a4d 0x1a62330c0751195 0x6fc100469995a6 0x349e24684d899ab) (w 0x29b2694c0790401 0x1ec4764a6d833a 0x28ec2f88a3e9a57 0xab45038538947f)) (q (w 0x17da503c6790dfa 0x5e456a4d2d8a36 0x156e32c855a95ab 0x196641481d911ad) (w 0x34be2b0836f0aa1 0x34c62b083730aa1 0x103a699c02d0649 0x63269ac5b5083e))) (q (q (w 0x14c42384d37833a 0x115c1f545318c2e 0x21bc35589e09a73 0x278661c8b688d57) (w 0x255a5b4c3d10db9 0xf446934c3987be 0x256e1e9895a9a4f 0x187a69dc275110d)) (q (w 0x20dc2c084d90aae 0x187e344868b1182 0x9ec079801511c9 0x34f6510886c84f7) (w 0x295a69fc4c30905 0x109c0974d4188ae 0x13a422c83e69a87 0x17e42df862887cf)))))) (q (q (q (q (q (w 0x26264c485909a8b 0x342228bc5170c69 0xa2415446358a46 0x1094370428983de) (w 0x1fec33c82889a8f 0xa141438d1e8513 0xb241448685103e 0x22f41ce83248513)) (q (w 0x1804594481f8b22 0x347e2ac857e9653 0x24ba6a4c48d0c29 0x35362748d4b8966) (w 0x9926a7cc110da5 0x157c2c840b98172 0x207e211881e9aa3 0x16426a9c4f117f1))) (q (q (w 0x77c2a84d558466 0xdac29b4d5783a6 0x1bf40d485590cc6 0xb2410983090d0a) (w 0x164c2b78a7286d7 0xfa41f2456f8b22 0xaa2331c56f07cb 0x29c1354a738352)) (q (w 0xfb2135c2ad0552 0x60c5cb828f0fea 0x30ac13c8c2c87db 0x11cc20e89da9ab3) (w 0x9542e385b10522 0x30863fa8c2093b7 0x356e3fa81c703fd 0x223dbc5d70f6d)))) (q (q (q (w 0xd7455f4d5d81a6 0xd7425a4abf9a12 0x14aa6afcd091a8a 0x358e5438d6186ba) (w 0xfbe28e83ef0b25 0x14e26b2c5f30afd 0xd9c4894d67922e 0x35a60ba87f69227)) (q (w 0x355a0aac15507cd 0x9ec14643e7808e 0x163a13dc27502d2 0x8c44cf428d935e) (w 0x17843f349af8a36 0x6ec5294d6b8bb6 0x35b65f084d694a7 0xaec16081d505fd))) (q (q (w 0x35be65b800885ff 0x164a6b8c21111cd 0x1e44864d738a4e 0x35d612f8c3e921b) (w 0x35d46bbc0ef0521 0x15a42a84d798c32 0x35ee293828c8ad3 0x17dc58fc5b7163d)) (q (w 0x78c0ed88289afb 0x1cee2f0873a9aff 0x8126c0c2390cc5 0x168c2834d8380f6) (w 0x132c3a44d859a5a 0x1dbc28d87729b0f 0x35ee11e8d7a8edf 0x300438683c90e31))))) (q (q (q (q (w 0x2aec0e989368e33 0x68414a49378c62 0x361628d8d849803 0x143243fc63110fd) (w 0xf2c3cf4d898a46 0x362e26b84db091a 0x108c6c6c35d08cd 0x8fc2c94d8f8bee)) (q (w 0x8026c8c3e30a4e 0x36560d78d93844a 0x365e696842519a5 0x366611581750405) (w 0x28ba6cdc5bf13b9 0x226cecd45175a 0x21fa6cfc9cf10fe 0x15ac3154a6394c6))) (q (q (w 0x1d2a6d0c4b5064a 0x36962668da39af2 0x322631882e51911 0x30c61708c31197d) (w 0x35126aec0d71ab9 0x1a3443683090586 0x1444231857f0dca 0x84c2df85570bee)) (q (w 0xae443f81c49b4f 0x2ecc35f41c58c62 0x1a44734bb382de 0x118c4364da98422) (w 0x266610989989b57 0x21626d6c37f0aa1 0x36b242cc2130792 0x22f46824dad8c62)))) (q (q (q (w 0x36be32e87569a0b 0x30d26d8c455099d 0x160a6d9c9990d76 0x30d435c88c1179e) (w 0x2bd461a4db58792 0x36946d84af58792 0x3694264874a9b4b 0x12343e04da59af2)) (q (w 0x123438847c18fca 0x20e4409471b8e36 0xb5451f4db1986a 0x36966d2887a9b6f) (w 0xc726dcc4550e95 0x136224ac499092a 0x35e46dc44998916 0x220e0b788829b73))) (q (q (w 0x32026ddc9ab0ea5 0x22bc14a4dbd84be 0x175c3ab48af847e 0x36e43ac8dbd1b7f) (w 0x1d5a6d1cda51b46 0x2c0484da58b7e 0x84c6dec7551b73 0x18fc24a4dc18c62)) (q (w 0x370e6d18744892b 0x5c3aa836b0ea5 0x17843a887571542 0x132c3ad8be10bca) (w 0x34242888af69b8b 0x3dc25a4dc7987e 0x24417a856d0c56 0x57c3818dc70eaa)))))))) (q (q (q (q (q (q (q (w 0x1ca207bc1310c62 0x370407b8147149a 0x4c4265874d1b8a 0x6a4681875081ef) (w 0xb2447385e50bc2 0x21c4098875b179a 0x1794550875090e3 0x1d6c24d88590eaa)) (q (w 0x51c45587290e92 0x3212438c13110e2 0x1d540488c8585ea 0x1c0c6e084ab1b8e) (w 0x4c431884cf02be 0x1e7c07c87309b8b 0x3dc6e288709b8f 0x37163a0874b1b86))) (q (q (w 0x1d2416388591b79 0x21c46e281470e52 0x4c43188dc301ee 0x3de3a7874b0e82) (w 0x21da42cc17d0fed 0x2e2207bc74701ee 0x157c2a88d511442 0x5bc14a48718c62)) (q (w 0x20dc6064dbd83e6 0x36f61088dbd0cda 0x36f26e1c81b1b75 0x1d642ee874301b6) (w 0x4c43818bcd08aa 0x1d0426687490e9e 0x304433f4dbd81ee 0x21ec640824d0556)))) (q (q (q (w 0x342c163848f08aa 0x1d346de81470e52 0x368c098874f0e8a 0x3de3a380f70992) (w 0xaf26cec45b1b39 0x18c41728da3836a 0x371654b899e9b7b 0x442547c631151d)) (q (w 0x1a026e4c003000a 0x368a340c16d152e 0x20ba6d1c63105c6 0x9e40b64dcb8c62) (w 0x28845c485909b9b 0xc00281169713 0x29ec25b86289b9f 0x374631885cd05e6))) (q (q (w 0x2f026e9c0c901e5 0x2f0617a8631096e 0xa5413381a11a11 0x16c09380eb0522) (w 0x12dc0b689810012 0xa540cf80f281d7 0x3ac06280d302da 0x67e5e08a7a81d7)) (q (w 0xa540b680151ba5 0x3aa00ac0d71302 0x29ec00a88451ba2 0x116c3314015833e) (w 0x198e12a8c8081d7 0xa326e8c0530135 0x33a2075c51b01d6 0xfa43fc4ce989e2))))) (q (q (q (q (w 0x3fa457c0db115e 0x605480010c9e 0x316a054c63116b1 0x18c465f86290a7a) (w 0x14f612f875681ff 0x193e3a585e11b3e 0x1edc3dc4b599176 0x27b427947b79ad6)) (q (w 0x218c5ac87448f73 0x263455a875493db 0x115443d4b598a22 0x179c2f1899a98b7) (w 0x13ac6b3866a9337 0xa4265fc16f03de 0x35ae3ab8d6784be 0x375622a87590bae))) (q (q (w 0x1d626ebc0db0e8a 0x375c62d4dd99356 0x370443b49ed93da 0x1e942ac87a69b83) (w 0x21a643487ba9baf 0x37526edcc5b10c5 0x84c49e4dd581b6 0x4f44c287551bbb)) (q (w 0x5f459a8729182a 0x17843a8875714c2 0x1d2c3ad88770bca 0x1cec3994b358586) (w 0x1d046ea8b348e67 0x1d4431a87568e77 0x21dc0b685e50bc2 0x33c43ac4b358e96)))) (q (q (q (w 0x36c22a8a991bab 0x1cec17082e5166a 0x1cee3a28ddb13da 0x30aa09ec13d0e61) (w 0x78409349ed9876 0x75462f4ddf85ee 0x16ba6f0c6310a9a 0x2e631885ad0172)) (q (w 0x1d443aa80eb0e05 0x84c1088dc110ee 0x1d2c2f28741040e 0x37062e18d2c81d7) (w 0x17dc22d84ff13b9 0x67c59a4de38c62 0x2934147872904aa 0x16fc431874d1bc6))) (q (q (w 0x2f246d34a4d90ee 0x1d545268015153a 0x118c15285bf1a5a 0x136a00ac86310ee) (w 0x272c1e183e9154e 0x16dc53d86130aae 0x17943a888771a5a 0xdac269891e949b)) (q (w 0x1bec52687550ec2 0xb2457f86bf0dca 0x1d4c0d480150eb6 0x218c3a88757002e) (w 0x1d2c2f285e101d6 0x5639d80f70e82 0x1c0c00588af02d9 0x18c410982110eaa)))))) (q (q (q (q (q (w 0x5f4005816c81d7 0x198c06d8631052a 0x145a07bc7570ea2 0x1b6c157858301f6) (w 0x72433587fb109a 0x5bc0be816d03de 0x36c6408295049a 0x1ac03686630352)) (q (w 0x3dc3aa83c91a1e 0x17643a880eb058a 0x26ac3a983670352 0x13343a484c90e9a) (w 0x1d642eb87570cc6 0x16e430a40eb98b6 0x19e448386f10a72 0x27ac15440f78cfa))) (q (q (w 0x6a4104820d01ee 0x1bec30a40f78592 0x3dc0b185f115fe 0x3ac3ad8be10592) (w 0x17643a981a906ce 0x11543ac89ab0bae 0x1d3462d828301b6 0x5426684c90e92)) (q (w 0x18aa00ac7410e76 0x18c46f0854b0722 0x3de0f1854c81d7 0x270200ac0150e9d) (w 0x17da075c63101d6 0x543a342c58b86 0x134e2d185f6802b 0x152c6f084750c55)))) (q (q (q (w 0x78c2c745178c62 0x3ae28b80ea8be3 0x237a28bc42f099d 0xc5c3a9467d8346) (w 0x1d2419687508e77 0x1c0a457c74b065b 0x13243a64a4d8796 0x177c3e34da78e96)) (q (w 0x17743b54de18f9a 0x148c567476b8f86 0x5ac17585748f87 0x1ad444988ae9bc7) (w 0x338e6718754915f 0x16ba6f2cdc102d9 0x16be318827504fa 0x279240dc81b0ea5))) (q (q (w 0x6a43ee49e58a36 0x28146434de78f0e 0x1ddc2ee87e8990f 0x1fa616b83108eef) (w 0x37a63a98b590eb5 0x1c4c63380691021 0x34340b64deb8f42 0x6a433d88189bdb)) (q (w 0x34245e687530efa 0xa3c3fb80db049a 0x25ec0d1819d052a 0x343416182071606) (w 0x341233dc311062a 0x3b40d24d058342 0x3b60be8a270a3e 0x1fb406d8d050529))))) (q (q (q (q (w 0x5b407681531a0e 0x19ec18782ef05d6 0x6966ed80150e82 0x1edc2e389db0c51) (w 0xe742ca49db8c62 0x320413c86290c4e 0x5b22cac6310992 0x16540b649db93b6)) (q (w 0xc3411b823d13b6 0x19ec3498d07034a 0x69600a87411bb6 0x3bc26d8a27115d) (w 0x21dc098816d08aa 0x69438c82ef05d6 0x1d0433d8153179a 0x246a2cacddb002a))) (q (q (w 0x4ec457c6bf0352 0x3204126813b89b6 0x1d4c38c85950992 0x19ec0988153034a) (w 0xb0c3a08ddb0d26 0x5ac1224595802a 0x16fc630491b82d2 0x246c3188575048a)) (q (w 0x122c44187f693b7 0x276c0ef862b145e 0x246c10387410c62 0x1c642ca830f10ee) (w 0x4c40a98bcd034a 0x1d046ed80150cf6 0x126624c862a9107 0x91433681df106e)))) (q (q (q (w 0xa540b7819d03e6 0x4c4318888301b6 0x54c0d28719179a 0xc3c10387410cf6) (w 0x69600a8ddb0b2a 0x24222cac15314cd 0x5b40f1858f08aa 0xc3c6bb8a0504ea)) (q (w 0x69400a8ddb062a 0x228427f85ae8cf7 0x163a441c8d702da 0x3b444181e31212) (w 0x4ea441c7ed0f6e 0xbf40f185910786 0x1324640824d04ea 0x6943a9867b1106))) (q (q (w 0xc3c16181490262 0x546ed8595062a 0x2de4381413b8e82 0x267c69688768cf7) (w 0x9ec13e827501b6 0x8dc2ca816d061a 0x546ed813b047a 0x115469688b684f7)) (q (w 0x220e6bb827904aa 0x220c43b86631379 0x8f40b6827b0622 0x546ed813b046e) (w 0xf2448f875a8277 0x2bfc37287490eaa 0x81c3a987450352 0x54c18883150586))))))) (q (q (q (q (q (q (w 0x69400a8ddb0e82 0x20443aa427b8276 0x1c6467187450eb6 0x2f443c34811979a) (w 0x9ec40887529107 0x4ee3a081a50276 0x8dc40182510389 0x1eda0d2c2dd187a)) (q (w 0x2dfc0d0829501b6 0x235c16b8c8702da 0x9ee3188abb061e 0x9ec11b823d1951) (w 0x546ed8631034a 0x36f467541a58276 0x18c406b89c9021a 0x133c45d82dd1b3e))) (q (q (w 0x30d43aa427b81b6 0x27bc24588118e92 0x2a5c33681df106e 0xa540b7819d03e6) (w 0x54c5e6827b0522 0x30f418882070262 0x546ed874105ba 0x1f4a13dc1a50276)) (q (w 0x19cc18749db8bbe 0x54339813a93df 0x318660a875a96f3 0x7cc336883709b2) (w 0x35e4463829502de 0x27bc1038b790622 0x240c38c8bcd0cf6 0x4ec4c181a504f6)))) (q (q (q (w 0x1d3c00a8ddb0e82 0x6961e487548277 0x243c02485a1090d 0x21b41f981c30dbe) (w 0xc3c510854903aa 0x341c31888711aa2 0x1362075c55f01d6 0x2e24462427b949a)) (q (w 0x1d0a2d0c6310ac6 0x21c609d86df9336 0x202631383911011 0x231e3f48a0102d9) (w 0x5b2481c2d90621 0x168613a86c30b42 0x243e3a58017187d 0x168464089ef933e))) (q (q (w 0x5409d88710b2a 0x267c487813a8b43 0x76c438816d04ea 0x320413a816c9403) (w 0x280643881db1402 0x2222526c27513dd 0x1d6c3aa83a9112a 0x22260a987190e92)) (q (w 0x29340b688c506c6 0x54c5e685a10c62 0x2b3c3a08a01062a 0x1d3c00a813b10e2) (w 0x54c5e68888912b 0xbbc1b188898e9e 0x320413a816d118a 0x16845008315112a))))) (q (q (q (q (w 0x4ec43887410c62 0x373431345a1802a 0x1d1244ac6310abe 0x1d6c26c87010d66) (w 0x19b442688370e9a 0x1d3c5e681f30cd6 0x8dc44a47018e6a 0x355c404862a912b)) (q (w 0x1c0444a824503be 0x320414a824d02de 0x1d0431884cf01b6 0x54c09889590276) (w 0x168418782070622 0x27ba380c01510e2 0x4ec43887010992 0x1d2c12a8c3e9013))) (q (q (w 0xc3c11b880902da 0x132400a88710b42 0x18ac44448098e02 0x77c6ab836308ea) (w 0x54c3808809048a 0x1d042d08311061e 0x11d600a813b0c62 0x5b40db8c9b1aad)) (q (w 0x18c42678c8104a2 0x273c08582ba8b43 0x11ec6ab410b8c62 0x16840858a9714b6) (w 0x11d44c18b6b061e 0x54438813b0c62 0x168622a8dd488eb 0x11d426780db144e)))) (q (q (q (w 0x17943e3470190e2 0x1fdc6748bda9013 0x5a40a48315033a 0xa52444c4c91302) (w 0x2104196489581de 0x2f34671874b03e6 0x1c6444a816f02fa 0xc54075874f0992)) (q (w 0x1c0444482fd17e2 0x5409d88710e82 0x3ae23a816902ce 0x1fdc6748d090fd9) (w 0xbf407581a3033a 0x4ec38084c91112 0x11d44c0816702d2 0x2252075c01510e2))) (q (q (w 0x1c06188830f033a 0x54438847501d6 0xac45e387f881d7 0x97c0ce84f5061e) (w 0x36c6408295144e 0x35ec3f648418c62 0x59c11e831501da 0x13a076c2dd1082)) (q (w 0x4340e08dad1a32 0x59c16e80ed0012 0x22ec42084cf10b6 0x20407587011302) (w 0x4ec438847517e2 0x13344314081802a 0x342c46640eb8102 0x31743a987450e52)))))) (q (q (q (q (q (w 0x4ee3aa80ed8eb6 0x18c40b585c70ae9 0xc54361831088eb 0xb6468d47018fd2) (w 0x210633982fc8fd3 0xc3c0a48d7905f9 0x133443b485b862a 0xaec43f811090e3)) (q (w 0x21dc6ce8c3e9113 0x132c2668693159e 0x13343a580150102 0x133459a46938102) (w 0x204349816702d2 0x22564fe89588d27 0x1ca416789091af9 0x231e6bc88c69177))) (q (q (w 0x231c3a288bb10e1 0x13343a585950e06 0x5444a86930eb6 0x5c5ec45958102) (w 0x132c5f080ed187e 0x1d5444a84cd0e96 0x3b46bc870081db 0x204266874b0b2a)) (q (w 0x2f6a076c693002a 0x17dc2d189a3099a 0x67414787f710ee 0x5244c183150346) (w 0xc422cac169099a 0x35f414a82c301de 0x1ca442d81a3033a 0x1d2c3ad870310e2)))) (q (q (q (w 0x2fc40b38169099a 0x5407580ed0b2a 0x1d043a780810d26 0x17346c78628802b) (w 0x1c9c0a187968103 0x3b60a1871c81d7 0x16563b985dd0fc5 0x1d5c2df8d8f1a89)) (q (w 0x1a4e3a588770bc2 0x5f42918d090fed 0x21fc63d82908e03 0xc440ae8cb10576) (w 0x1d42393c631061e 0x19cc1758acf0e02 0x1d2c43b86930bca 0x1334349c1e9002a))) (q (q (w 0x4dc394479789a2 0x9040ae41378e3a 0x1d1a42dc311061e 0x32c408547978f2e) (w 0x111c5d6410b861e 0x5b42e686290c4e 0xc3c0ae82350476 0x225626486310622)) (q (w 0x155c31385c71b7d 0x136c35c88c10b02 0x225404048bb8c62 0x8ec0b688bb0eb2) (w 0x5741038c57046a 0x216c188830f0eaa 0x20626880150c62 0x1cea349c4d10d25))))) (q (q (q (q (w 0x135c35a89ab1092 0x13243a6848f01f2 0x19cc3a287590d26 0x7a43a487290102) (w 0x2a74267469389a2 0x25c414a85570872 0x342428881a10a52 0x1ae42ef88c10eae)) (q (w 0x1d543a883c909b6 0x2b3c3498d070e02 0x1d24040867305d6 0x5409b84d103d2) (w 0x346a040c4d103d2 0x8dc47f4693829a 0xbc45e086930ada 0x24dc08e862a8e77))) (q (q (w 0xc44318816d03be 0x126244ac2f1061e 0x134439d81df0e32 0x25b224cc2f10c62) (w 0x1afc35a866f1126 0x5b444a81df0932 0x81c188814d0c62 0x2b1a24cc2f1061e)) (q (w 0x247426784ab1232 0x200c3aa8499033a 0xc3c10384d10c62 0xbc4188814d0e06) (w 0x14432481648933 0xe40e58193071a 0x7c404480870752 0x19bc326889303e6)))) (q (q (q (w 0x9a426d86bf0d6a 0x2f3438183cb0932 0xc44187814d040e 0x7a404082f10232) (w 0x4c418840398e92 0x204178803900a3 0x288a01cc7970e8e 0x1d22040cb2903b2)) (q (w 0x21c4267408790e2 0x36ec3ac4089885e 0x1ad44248d0b062e 0x135c0b2c7450e92) (w 0x11ac268873510e2 0x72e676879c8327 0x135a134c8751b4d 0x370c3ac438d98c2))) (q (q (w 0x1afc33781e91796 0x13346204087810e 0x136c26b848d0f76 0x11ac2688089010e) (w 0x9142b08a74810f 0x25b440c81df0ea6 0x7a42678bcd0e8a 0x21c235863109a2)) (q (w 0x224c35f866f040e 0x31d43aa40898d6a 0x7bc0b7828f1b0a 0x1d4400b87530352) (w 0x1c0c2f085e50eae 0x13343a5875b0e8a 0x21c35f866f0112 0x12346204089840e)))))))))) (q (q (q (q (w 0x35b224cc4db09ae 0x226044864988d6 0x9140f9832713c9 0xf2c0ef83ab065a) (w 0x369c381896d0e92 0x81c0f48631179a 0x224c1348c5d0cde 0x1c3a196c6bf0d6a)) (q (w 0x72c1e587110992 0x1c0c60687488397 0x4c40a68089065a 0x22462e830f0622) (w 0xc3c1888131029a 0x1d5460a8c348113 0x135a196c75b0e92 0x134419684cb0e6a))) (q (q (w 0x1d5c4dd87508c9b 0x17842f285570ea6 0x30541e485811756 0x7a43ad87490eaa) (w 0x23046d38c5d040e 0x135a326c64d0d72 0x2f40b6470f9806 0x1d14685875b0e52)) (q (w 0x193438786b71806 0x22442d815d046a 0x54188830f0262 0x1f02044c4d103d2) (w 0x1c64265871b097e 0x2b1a05ec4db09ae 0x1c0c3aa896d0aae 0x12fe337863103d2)))) (q (q (q (w 0xc7c1ab83871995 0x10942d1846719c2 0x70c28687ed0bee 0x38c0018c4b0042) (w 0x224c25f84cb099a 0x2c405e86bf0d6a 0x68c14a828f0fee 0x81c11d823d033a)) (q (w 0x59c188830f0262 0x54318808902d2 0x5b2044c4d103d2 0x133c084864d951e) (w 0x136c26881cb085e 0x145c6d341cb846e 0x72c12289370212 0x13440f4801502ba))) (q (q (w 0x42e08587268397 0x7a400a81cb029a 0xc3c188808909a2 0x145e0a687268397) (w 0x540e5846b0932 0xc4404484d103d2 0x2a3c0808d9e8397 0xc3c11b816d152e)) (q (w 0x21f412e864e8e1f 0x18c40ae870f048a 0x72c266830f0622 0x13440f480150112) (w 0xc440e584cb0a2e 0x22426881e9002a 0x397 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,3062420740409147867142),(5,139105000104109),(8,515043509127709532471063355532),(10,123160269013145),(11,16309379303),(26,747805852612901954708832616486),(28,9335056904625760763951),(40,12953550881),(64,1094503917571096749),(65,1058466322915647686),(67,41875712456984033495725936601989505056),(68,623989184535565165574344155183),(72,139104932995244),(82,1126010970202021994),(84,71032730835103358228185226),(92,73753441132048326315131060),(94,106394770366087032768045088),(95,703177750965524787600633831443),(104,54407565543407564495143048),(117,8855301930079440609313),(118,83569393803297),(123,9224430507024706805930),(127,42041784876351147200993273729257005227),(133,4543811930813103069018107870904465),(135,102265051635847),(137,119859250954395),(138,123709286916303),(155,85772108308513),(157,5111761502069466557026728000847919),(158,7600761173241754034209),(170,1013431976714248337),(177,18943669410322057190275958781503733807),(178,106696854093895372894863451),(184,747786514375139103323181146126),(187,792729753027223687),(196,616563661100781970774770188495),(201,623996741428733377731558596640),(204,914332989407846546),(207,9335174020211405987993),(210,131947905556559),(214,98967926202513),(226,70730388542092227409985708),(229,58491143533936013757590376634435100704),(250,1013423729169260689),(263,13577348635934796931113),(272,33851841631294956146851856),(291,1080969475564880016),(292,1085491219147604166),(295,36272091640008663909163026),(299,9224218816401206624403),(301,1135012671898730652),(308,16644825178),(309,6368958884011645846577117779017768),(310,8855301942176215605295),(312,119853948723275),(313,114859759342597481028821024),(317,12987156399570354298912),(324,37781330205429361757511722),(326,9298280541963551113388),(333,8265109719003764891705),(339,109411771653769707727052827),(354,136905507012789),(380,4969668254878025504528283556118557),(381,9335151509361906786461),(383,623997344747949569275357003930),(395,12765628834750780792858),(397,297140974715045576724384677928),(398,224306009833544),(406,106394770366077687724515360),(407,1982567),(412,1139547611231699122),(423,15200585535083281694728),(426,9298289550262921715913),(428,74962293182682366792278184),(432,106114617516192),(437,309519165923789298674753200160),(454,1585405617769291808),(467,12322906976431257542726),(476,7933036814230610911367),(487,842259452384067718),(492,309519165923766794971811274812),(493,968374537145409671),(494,116562259992721),(496,134704335896755),(498,132505379938449),(499,9224430480085597937803),(501,132506252378321),(502,127005875372207),(503,1085494517279621265),(506,1080987069898670224),(507,8265100726655300206736),(520,41543283761114278759935602358188392587),(527,1126033512673747122),(528,134702456807590),(543,7932924208295196156042),(570,76473524289237686538436789),(571,139101174358189),(580,9224358440635784052890),(585,9224214307853374431371),(586,29319882544340230889340957),(587,6125540256393235927987932551790632),(588,106394770212921211573985312),(590,123709890977992),(591,1135043461982617789),(593,1139544312226996437),(594,121510733349021),(598,139103322218696),(602,139103053611165),(606,1135030266232520860),(607,589424559644219927356723282887032892153888),(617,1121529913449144499),(630,16980598887),(651,37222907399119453499851389099813568657),(652,1621361843598065703),(664,7708172341677700124820318760296474),(670,102816619585650),(672,8892389111500186714283),(673,1139516820677845160),(685,33853944816841031007174696),(692,9224430495480707129514),(695,9187564032779745624237),(698,76473782561672416254722220),(702,4169450606599229530144),(707,1491059),(708,136905372803174),(714,136355549462640),(716,940939013525403965817992208413),(720,15436800153),(727,1094498969231794357),(732,37783396502000237560561704),(757,14462787848422581518390),(760,1085495066230128813),(780,1491031),(783,6511279955996864819152294406127648),(794,1139547611231740073),(795,216055242899462),(796,213308745809960),(797,222652312666118),(798,4206317070394803175430),(799,224853617901608),(800,3023169),(801,27808651491857247890653210),(802,3547451),(803,136355885326525),(804,1585405613809819680),(805,1982646),(806,67404514350052444946538650),(809,1585329197751590944),(810,3547421),(811,9187564044322335940742),(812,623997044324487282614945054891),(813,195166803951656),(814,1884275),(815,8228094636420488282251),(816,8523395675534191108231),(817,1094492919233421465),(818,3186987),(819,3350827),(820,1445681871819456550),(823,3547439),(824,1085496716772614289),(825,123158255870139),(826,13355929156955920621615),(827,109412398870107956040917039),(828,3383611),(829,85771571437601),(830,128105185681579),(832,9334894775044209442970),(833,1058466873409683663),(838,3547457),(839,3219811),(840,1080959577744744497),(841,869298093786636433),(842,3318099),(844,1472739204919623729),(845,58337607560364688375775264),(846,8228117154969186394287),(847,1661872248267030542),(849,3514703),(851,1562793056464879630),(852,1085497268139204788),(853,8458383848191200402402953375744026),(855,3514715),(857,11585118278274758623261),(861,3023201),(862,8191340772507713495179),(864,1418702609883955260),(865,103915929870504),(868,2957607),(869,106115489833105),(870,2974017),(871,32644945066125572801159182),(872,32342381650910976496230442),(875,1085494518957662409),(878,37783101309053563100954672),(879,1925302),(880,1085495067773632685),(881,13577348635934797078569),(884,11806208973589243494429),(885,1085489020191482032),(886,619040748924423079455949734062),(887,981878737481195666),(889,1878069771338743868),(890,34156139261156903793066016),(894,3383659),(896,76473745609607783443234985),(898,869298093920878737),(901,12322934001327489499206),(908,1080977169931051089),(918,2031731),(919,7084252354570109820987),(921,133055269535772),(922,1135030266030686301),(942,14228791499),(943,8264925050529462878257),(944,14020088508102268911676),(948,16644751542),(949,136354073067610),(950,968391031765778567),(951,9187527987483609186358),(955,138555109589116),(958,136353804664890),(972,136352328237120),(984,15436791990),(987,16644980950),(988,8634098644228005576842),(993,9335174025712856735933),(994,56826413405907541311021203),(999,136354475720800),(1012,869297544030847121),(1013,999912930287362190),(1014,16644882646),(1015,819738705199718534),(1016,932325396946477190),(1017,783720353071489158),(1018,96768768655499),(1019,1089973376687440038),(1020,14430077081),(1021,3383599),(1022,2892091),(1023,131951059804241),(1024,1094475326778589318),(1025,132504104632497),(1026,824257699600760999),(1027,999915679401951374),(1028,126458870366295),(1029,954876934080757899),(1030,75566534713545298776735883),(1031,1126003273486254123),(1032,12987588805058301231136),(1033,11806425149669892284448),(1034,1585329197751148561),(1035,16644882614),(1037,11142887365099632590862),(1038,1094477525801844870),(1039,132505983910064),(1040,14020088512500382261301),(1041,1139548161054187691),(1042,19647258443765338347929626),(1043,1139543212648366288),(1044,1121528814205984944),(1045,1040449725315334286),(1046,1044962122311065775),(1047,9335178538109382574258),(1048,37782916796570231252451357),(1049,15828256725347812728861),(1050,1753209),(1051,3514721),(1052,2892097),(1053,1445708812874547232),(1054,29319845686888028321480733),(1055,132504104542368),(1056,76170591646365303897948316),(1057,3121473),(1058,120407060603014),(1059,102814874558598),(1060,3383643),(1061,2892123),(1062,3416379),(1063,3121499),(1064,9298028310144358809756),(1065,1040449725382910154),(1066,128646820257835),(1067,1040432131049119914),(1068,8929264565456209346729),(1069,8892339555960024694936),(1070,136355750830259),(1071,136353267761230),(1072,117660630564928),(1073,1753270),(1074,792729753295634571),(1075,869298093920985248),(1076,138552827887740),(1077,1040432131183337622),(1078,139103053766856),(1079,3416445),(1080,16644825295),(1081,106114953126063),(1082,2031703),(1083,2031830),(1084,2031671),(1085,2031798),(1086,1126006022265520301),(1087,1004406083547447435),(1088,2892079),(1089,911196411325873973292039536657),(1090,1062978718233223343),(1091,132504104698031),(1092,619037425300760848709645992082),(1093,94018647244934),(1094,1094504467595583658),(1095,16980361435),(1096,16779059407),(1097,3383631),(1099,8523395679382549422222),(1100,9187528005075795230806),(1101,1085494517078286505),(1102,67103057766500568564629638),(1103,1013423729370775712),(1104,103916131229862),(1105,8523265060698026549423),(1106,9224362949183415115915),(1107,1044962120432017583),(1108,1040432130981970062),(1109,1134992872366907451),(1110,66196252509633430609363084),(1111,13023883234188380749871),(1112,9150670557827942449320),(1113,1130538209128112274),(1114,869295345141883022),(1115,16242229462),(1116,9224241334399477915818),(1118,16174882992),(1119,72543814318135702379954318),(1120,3481969),(1121,1099011912359174291),(1122,1126029113016426669),(1124,1080987070167130256),(1125,8523395675534191083655),(1126,309519165923766777377276010522),(1127,11806208971939372072977),(1128,15101141145),(1129,6494024117452704669832),(1130,1135037413930442924),(1131,9298244509318241452204),(1132,623996742093032377854448730280),(1133,113809252556943),(1134,3121515),(1135,98967926169768),(1136,1855518784631537696),(1137,75566497644411818020651146),(1138,92368641532038),(1139,19647258394225192691040270),(1140,69521425946094037854437510),(1141,8191291231259122057351),(1142,8633913992245169733770),(1143,1094495120404332698),(1144,76169447916702588443394204),(1145,9298244486775166017692),(1146,131949784834155),(1147,132505379938511),(1148,968388282986668167),(1149,1126029114626760843),(1150,8670969634171181908110),(1152,1126029114626662539),(1153,106115422855328),(1154,34156139369243293977493518),(1155,3481963),(1157,103915594293390),(1158,932341341543014539),(1159,15772475606),(1160,9335178535359059861685),(1161,109411771653779054783848495),(1162,32644945066126123295170586),(1163,3416427),(1165,1080963428250927248),(1166,122609976402086),(1167,13577366650333239574576),(1168,1040449725315760270),(1169,968390482010407111),(1170,8191349782456284315798),(1171,1810641),(1172,1085485721589465289),(1173,15101255884),(1174,968389382498336903),(1175,16711950540),(1176,121510196502728),(1177,1094477526070509718),(1178,9224466514380846350490),(1179,1004408832326475930),(1180,9335178535359059763357),(1181,117661570228358),(1182,3579082717203525926944),(1183,8191286722711960797323),(1184,1126033512673812693),(1185,1139516821147566234),(1186,118209782145162),(1187,9224371956382669840538),(1188,1094498968359362743),(1189,100617461874835),(1190,8302034753246612430993),(1191,619040749994482874311962640588),(1192,9298244509318241820880),(1193,4169401060405050687502),(1194,13356005721448725102666),(1195,1121528813870252208),(1196,106115489833113),(1197,123709085573273),(1198,1126034609567867050),(1199,16309272763),(1200,1139544862452711644),(1201,1040449725517127830),(1202,67103057766500568564818064),(1203,999913480378343563),(1204,3579082731498653351962),(1205,9224471048769685119159),(1207,3579028681705518579744),(1208,13577312604388730871887),(1209,61057026490673648194666635),(1210,8966176068551893532811),(1211,75567051303474946289451189),(1212,1585320400450560032),(1213,106114214789265),(1214,1035925232752582790),(1215,75566534713553545852207242),(1217,106115422724249),(1218,5050916748228279694518374927663136),(1219,309517654397557380915957006361),(1220,106394364519677170971017248),(1221,1589839395724034140),(1222,16175145142),(1223,15772475506),(1224,1058459725509836934),(1225,999913480378728583),(1226,8486488679886492393677),(1227,70730683825120790760251596),(1228,111225344855148633803726895),(1229,1925175),(1230,623996742240588306150480822446),(1231,1035928531555958952),(1232,14161469587),(1233,1121523315976364201),(1234,9224493566767821938869),(1235,8560329705974331457736),(1236,1040455772629418119),(1237,1925241),(1238,1139547611231781084),(1239,616566985941803192001534238888),(1240,131957033582759),(1241,9224493566766748197045),(1242,5030592245946530158944270576828599),(1243,75566534695549045162262733),(1244,76171551124784806201295058),(1246,2031858),(1247,1589803107410591770),(1248,75566571647587286204924108),(1249,1085473625149415592),(1250,71032767724081858169102478),(1251,1094495120404078731),(1252,98416425255046),(1253,1121528814205984976),(1254,96718234826095207838384153),(1255,12282380423),(1256,70730351783723615630491846),(1257,202866405539872),(1258,626473226929687874697927688392),(1259,4612172457219889520669),(1260,309519165813032273038830600224),(1261,128658296430698),(1262,75566866831521262576779476),(1263,1013431975707648145),(1264,579425760714622238660811366566),(1265,1126034063569346611),(1267,9187577554025263325362),(1268,76171514199766513923891408),(1269,12282150963),(1270,9187559539076997996711),(1272,100617260769449),(1273,8523395679382683172999),(1274,106113609998385),(1275,9335178535359059812509),(1276,70730351783723065471516810),(1277,792729752087707787),(1278,106115557032093),(1279,8855306445777454497936),(1281,13577366650333239771216),(1282,9298280541963685331113),(1283,68626466434509071299208516284623314986),(1284,34155991687204313848217632),(1285,544757697290793403921059741836),(1286,999917328870269063),(1287,3579082717203525926941),(1288,1139545412208001192),(1289,827042477460455760500823244872),(1290,235851754471504),(1291,9335178530961013219501),(1292,132503232192657),(1293,11806461196059701379097),(1294,1089999768255258822),(1295,1121523315976626377),(1296,132506990485680),(1298,1139544311555875029),(1299,127005875314838),(1300,1094475326778867880),(1301,1121516168144322706),(1302,1139514621117661341),(1303,1139547611231781052),(1304,8191322758108935299207),(1305,62871706699349633019265160),(1306,8523395679382683443335),(1307,36271648864101102147436584),(1308,209463475404832),(1309,4612208489316651335712),(1310,176478126571552),(1311,37783396411922745173442592),(1312,76171551124784806201368786),(1313,8966104026352293486731),(1314,8560081976655523029137),(1315,9150666051479267508390),(1316,4464548965583463874585),(1317,76473524203656097062863002),(1319,73450951463264434129682638),(1320,139104396075209),(1321,9224218816400803995787),(1322,63475173277808086433841299),(1323,8892344075504718610592),(1324,8634098642579275219111),(1325,1058452027854921882),(1326,1085491220020125856),(1327,9298244509318174744777),(1328,133603213631654),(1329,76472786180754268071723147),(1330,75564800543955386132258950),(1331,132504104468625),(1332,16712007797),(1333,106115422748829),(1334,70126220951324129169359015),(1335,9335178535360469369037),(1336,9224457533572756660429),(1337,11585037196439035723823),(1338,16711868620),(1339,1121523315976560841),(1340,1044962122311319758),(1341,16711778457),(1342,1121528814138884321),(1343,1139541013624946888),(1344,11806479192865622130720),(1345,8966117539901095518355),(1346,11806479192865622065184),(1347,139104932921525),(1348,1126034062429536370),(1349,17531343052985563827470346),(1350,127006881423459),(1351,8228090130622240235674),(1352,139100905865373),(1353,15772401851),(1354,37782510941170765541015584),(1355,842273747646120104),(1356,1040434330542112918),(1357,117661570228375),(1358,9335174031210750632136),(1359,118211661455538),(1360,5050916748228279694518374927654944),(1361,1135039612953878729),(1362,9335178535360200933549),(1363,123158188392481),(1364,9224439512026951860429),(1365,1139547611231641815),(1366,2974049),(1367,53199119357155448965939336),(1368,75566055066686281376923802),(1369,9224466514930870706330),(1370,111225787599529900205940815),(1371,9224493566766748229813),(1372,76473745663681218024734920),(1373,106115422879917),(1374,8966153550553756844200),(1375,9335174031211019157681),(1376,123709890978007),(1377,1044962122311327951),(1378,9224218816399394660499),(1379,4169450602747650113553),(1380,75566055066682432951656602),(1381,8191291231262544846987),(1382,8265010636517455102096),(1384,8265136760399987286172),(1385,1842034374364004401),(1386,1121523315976298665),(1387,111230362982079015997546604),(1388,14832722120),(1389,9224493566767822184658),(1390,9224493566767822201045),(1391,9298244509318241714379),(1392,9187564043225576104141),(1393,8670969628123868012742),(1394,76171514199766512648708300),(1395,139104396075212),(1396,1094477525197996179),(1397,1044962121035997319),(1398,133055538421906),(1399,1040449725315375251),(1400,1117024664487215302),(1401,136905574113449),(1402,34155991763780352463994912),(1403,4169432588349140631569),(1404,75566829690313690879967366),(1405,4503209977636230425253699359350927),(1406,16980361403),(1407,130872971751863002314694698),(1408,9335137990867651518665),(1409,139101174300832),(1410,9335178538107838890165),(1411,1139548161054703825),(1412,9335178535360066715853),(1413,2974031),(1414,8892375600151817486536),(1415,1121528813870399686),(1416,136904298864847),(1417,133606435250377),(1418,9335178535356912246957),(1419,869298644482097320),(1420,138554908754100),(1421,1135044011537268916),(1422,16309379294),(1423,9039467599401442320401),(1424,12765561280206010277917),(1425,116009685147786),(1426,9224430485583491883162),(1427,309514329630138468605683433504),(1428,1094503917571096746),(1429,4746633558526102428419796874936458),(1430,14020088505352482938909),(1431,968387729405624455),(1432,309519165923712737481087778833),(1433,986403781008212107),(1435,37781330205425513064038426),(1436,123709890822301),(1437,11806208973589042167833),(1438,137455262777557),(1439,792729752825897095),(1440,309514329630138468605683425297),(1441,133606435250389),(1442,72846377854976078946623630),(1443,1085463729074946190),(1444,8191286724913870004363),(1445,119861130453138),(1446,8486322025257252274310),(1447,9335178535359059763379),(1448,9224371956933029609619),(1449,119861130453143),(1450,579423041812259353445935464586),(1451,3579082731498653696032),(1452,111229772407008091563630671),(1453,8302034753246746378385),(1454,106115020071065),(1455,1094478076094660755),(1456,8117414157133615882380),(1457,1139548159443607725),(1458,15638102220),(1459,1121529913046163637),(1460,309519165923789313518227292177),(1461,106115557187752),(1462,9224218816400804126867),(1463,67707742046248366712750224),(1464,544755278406032920444406988938),(1465,94905289007702009469853725),(1466,1040448076048335047),(1467,8633913987295756763182),(1469,1126024165750882418),(1470,1094498968963530930),(1471,5111786265102230624644117984346281),(1472,96768164479022),(1473,113811198722191),(1474,113809252540462),(1475,1950152650117210126),(1477,123159665287320),(1478,9298023808193931911324),(1479,15772401883),(1480,69521425950599287017750662),(1481,1094498968963571890),(1482,73450582456316567458594962),(1483,127005875363990),(1484,1085495065357689003),(1485,11806208973588706598929),(1486,67707557569739948162424879),(1487,127007083511974),(1488,1040455773166624934),(1489,9224358438986180673678),(1490,599232499111764944048062873734),(1491,16980533470),(1492,16980467934),(1495,626473226745148367570164220060),(1496,136904768397491),(1497,1589862480904314922),(1498,132504104689837),(1499,623997346519053198422959276186),(1500,599232499111764944048062873743),(1501,127008760782983),(1502,96718677547955175890878481),(1503,1121528813870399654),(1505,126458200121478),(1506,1884342),(1507,1126029114627170474),(1508,85768417058849),(1509,79170139185167),(1510,113259361722383),(1511,105560699969583),(1512,13577312602188029493265),(1513,131956831862896),(1514,8264650311160379858976),(1515,8855446074954062037024),(1516,1884247),(1517,1884374),(1518,1753191),(1519,1884215),(1520,138553095626845),(1521,1914091971288039472),(1522,105563586043937),(1523,14631461015),(1524,1058442130840731787),(1525,579413066993516285054074077322),(1526,9224218816400871252138),(1527,9224218816400871252141),(1529,824256600088977543),(1530,1126002723126616218),(1531,15772377295),(1532,8523413693231168536710),(1533,1094503917571063974),(1534,1094503917638443174),(1535,6862977020473640075402),(1536,128105386942614),(1537,1134992874514653275),(1538,1040455772629491847),(1539,12322906976431257542670),(1540,601708380518645410685210747014),(1541,126456320155706),(1543,71032730812578761746538634),(1544,235851754471456),(1545,14967038048),(1546,85770296369245),(1547,788210208870621318),(1548,96217066512527),(1549,1139547610761887858),(1550,1932112966128500765),(1551,130304208887976),(1552,100617126535334),(1553,1085466478122492072),(1554,132503232192687),(1555,139101174407344),(1556,1062978720112394410),(1557,1121530463741853863),(1558,76171514204273412018700455),(1559,75566534695549045161828491),(1560,76473265958233619731751086),(1561,1067480117562171565),(1562,12987016787981905813536),(1563,1139516820409385128),(1564,9187564043226247192752),(1565,134705611301043),(1566,139101174456496),(1567,1982551),(1569,8744810635517526139046),(1570,37782916841612276182507549),(1571,981899631557959818),(1572,599232499111751435999570624679),(1573,12282093703),(1574,309519165923789313519502458912),(1575,9187577558970112794791),(1576,9187577558970112794774),(1577,123708011454480),(1578,106113677393936),(1580,16309272795),(1581,14429896857),(1582,14966972506),(1583,75566571647587284057178284),(1584,138548934877277),(1585,824254950284607626),(1586,136904768463029),(1587,8265069165717538734161),(1588,932341339932188806),(1589,100617462005907),(1590,1121523862846480534),(1591,1053967119656853683),(1592,76171551088751611135492266),(1593,71032878404550149320851595),(1595,13355924648408021327914),(1596,102814874558554),(1597,981870491076845706),(1598,1058442681200779430),(1599,8892272009660383592600),(1600,118209782366361),(1601,1094478076094898346),(1602,9335178533709792256157),(1604,9335119977016817238189),(1605,123709890945181),(1606,963879731866034322),(1607,8966153550553756868782),(1608,106115422871725),(1609,7121294495598079500455),(1610,9224471048768611377335),(1611,14899962043),(1612,106115489980585),(1613,75565907420664551783612572),(1614,102816485367922),(1615,106113677795424),(1616,9224466535820987424915),(1617,8191291231260195799175),(1618,8191345281055143190685),(1619,932356183070392406),(1621,100617059377302),(1622,1126034061355532402),(1623,75564763632450092364177562),(1624,7121285486199533084817),(1625,846779546565165170),(1626,109413689245831),(1627,133603213631623),(1628,842273747176325270),(1629,842273747176317063),(1630,8929287105995609694383),(1631,68612701957576669935296554),(1632,896299898865074310),(1633,193529079627808),(1634,102814740168732),(1635,1044962121572728967),(1636,8634121186418619629703),(1638,16711868512),(1639,9187491976281393873030),(1640,1121520012408012934),(1641,9298262511619103187123),(1642,1058442681200525451),(1643,824254950485901447),(1644,851276548451647627),(1645,139100906021032),(1646,100617260589203),(1647,846779546565165203),(1648,76171551088751611135533226),(1649,131951059410991),(1650,118209782366355),(1651,127005875388591),(1655,2031719),(1656,1884281),(1657,1085495068646301872),(1658,1753203),(1659,128656685621323),(1660,9298280542513910939817),(1661,118209782268039),(1662,16778977487),(1663,16779010263),(1664,16309346410),(1665,15503081578),(1667,139104932995265),(1668,139104933011688),(1669,85768014356507),(1670,139101174407328),(1671,24181431311148993462222862),(1672,11142887295272188502054),(1673,9224466531975179747478),(1674,851276548451680422),(1675,11806425149670160719904),(1676,1135039063398908045),(1677,869298093786661009),(1678,1837537373954220104),(1679,13577366650333239771184),(1680,100616455266439),(1681,127005875183751),(1682,837770148085809267),(1683,106390084321065885076029457),(1684,932341891634380939),(1685,70729798237268071574225031),(1686,136905574195431),(1687,9224457533571481575594),(1688,9224457533572286881962),(1689,954875281457422473),(1690,75566829861467523177136274),(1691,1035927981732978822),(1692,136905372737745),(1693,1085473625216540847),(1694,9335137998564434337968),(1695,9224385467731911786650),(1696,9187564039927511089312),(1697,8117526762517664342156),(1698,1139547611231649980),(1699,1103514415427616941),(1700,14020088509750865256508),(1701,136904298963101),(1702,9187491980683265704093),(1703,199567870754848),(1705,73450914551752541345202310),(1706,1085497266528444561),(1707,1126029113016328365),(1708,76171514204273412018692263),(1709,8633913992795529773222),(1710,100615582834826),(1711,1139547611231387805),(1712,131957033582760),(1713,9335174029561080225960),(1714,13577348635934797013040),(1715,133603213631638),(1716,8929061901823508865193),(1717,102816619348082),(1719,1094477526070345866),(1720,19647258389718843613388814),(1721,1121528812326486185),(1722,102816619585623),(1725,9298280541960933834921),(1727,1121528813870096557),(1728,1121528812594897041),(1729,932341341542989959),(1731,14967070798),(1732,1121523314097201318),(1733,106393515834313753963528209),(1734,1049461872842670232),(1735,9187577550176570228888),(1736,1121528812259319953),(1737,788225053955334286),(1738,842269349196734606),(1739,76171514199764861703348403),(1740,824254950418817166),(1741,626473226929701381098629152980),(1743,8228094636421025251474),(1744,76473782548146221928120477),(1745,8228090125123071459467),(1746,139104933027954),(1747,14966014038),(1748,23878683284360327426474001),(1749,1139547609755246745),(1751,1982694),(1752,279803768724178326555694850080),(1753,279807093454708262015361998880),(1754,475403131077349805913727688736),(1755,37783396411922745173213213),(1756,139105000169713),(1759,1982585),(1760,1121529914053157045),(1762,8486344547653704319144),(1763,8043708243427744768027),(1764,119857237680263),(1765,9335174031209878143154),(1767,119859250946183),(1768,62870046285209169762017416),(1769,6678442016945168629896),(1770,2031846),(1771,8855491110951476633678),(1772,2031851),(1774,34155733486830477711368224),(1775,41875144472763757057525538908229812372),(1776,133056343834720),(1777,76473782561672416254763189),(1778,9187573055923462439080),(1779,8855491099955487432747),(1780,111230473617529451810922575),(1781,37222562414920511100912505753277169711),(1782,1139516820140916896)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2521952,get4 s2521952 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2521952 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x133c08489370c99 0x540ae8da7085e 0x54085464d83d2 0x42e0f48311029a) (w 0x193e3188b871171 0x4140b78cfb0011 0x21f449b81f304ba 0x133c3278803048a)) (q (w 0x2f340ae864d08d6 0x7a400a86310216 0xc3c10383110cde 0xa444e780e28217) (w 0x193654782510202 0x91443e8d750e95 0x18c40ae864d1386 0x145c26881e9002a))) (q (q (w 0xc3c08584cb099a 0x13440f480150622 0x145e26488768217 0x2240e5810b0d7d) (w 0x7c463c880e8217 0x18c426d86bf0cde 0x11ac48e84ce8397 0x13445e687190396)) (q (w 0x72c26687b68397 0x68c0ae8a611636 0x81c11d823d033a 0x42c0b48311061e) (w 0x22426881e9002a 0x317c1c2405180a2 0x1c0578579090e 0x38c6c783230836)))) (q (q (q (w 0x148421c8467099e 0x273c2fb84ff1a5a 0x9f44508291133e 0x226318816b04ea) (w 0x1d6c1968c151311 0x1d543b087528217 0x1d446bf888d0397 0x30542f085e50eae)) (q (w 0x1adc4378da70eb6 0x76c17682c30216 0x42e02881d503c6 0x13641e185910659) (w 0xd8c052432d9806 0x342c15684710352 0x1ad432288490e8a 0x42c601832d0d7e))) (q (q (w 0x5b417681db03c6 0x7a400a86310112 0x22602882c309a2 0xe341348c0302c9) (w 0x9a2052c05105d2 0x2940b682ed0326 0x4ea044c0510112 0x17dc69684ff18e2)) (q (w 0x132c26887350c62 0x38c00381c310e2 0x2284148899f139e 0x5ac174827504fa) (w 0x14426881e9002a 0x1642052c089099a 0x1064127410b98fe 0x166459086b3017e))))) (q (q (q (q (w 0x1c743a287290c2a 0x1914424886f0eb6 0x1afc35a86b70caa 0xbb439a8c5d09ae) (w 0x5414185ed02da 0x14416184d103d2 0x21c405280890996 0x2260288b6b0112)) (q (w 0x5404489fd026d 0x22602884d103d2 0xc52052c23d1ae5 0x4ee11d80bf829a) (w 0x136c05e83c30149 0x35ec67184be814b 0x29435f86b51126 0x4ec02882db02ce))) (q (q (w 0x35243ad40a58112 0x145a05ec6b710de 0x156a0b2c74d014a 0xea42dd836706ca) (w 0x1d243ac82150796 0x123430b81cf0e06 0x2f4449886f0eb6 0x21c24c86b50d6e)) (q (w 0xb0c0528bcd02ca 0x4ec02882db031e 0x34043a840878112 0x17941e886dd187e) (w 0x2f846bd8ce30eaa 0x59c3a5875b0e06 0x21c43884cb099a 0x22402882c30276)))) (q (q (q (w 0x68c5308b1a810f 0x2102052c169033a 0x5a402884d1010e 0x1c72028c08902ce) (w 0x50638180878282 0x22402881370276 0x14626881e9002a 0x2263da85db0fc5)) (q (w 0x1d1a0b2c8a10fed 0x33a01cc03900a2 0x146092812b0856 0x1d4a0c9c14d14cd) (w 0x167453c424f91ea 0x119c199896484d3 0x9e42e7828f11ee 0x34b428d81931636))) (q (q (w 0xd9617886ca865b 0x342459e852908cd 0x9f4196885a870b 0xcb6696851b1636) (w 0x2e421c2c5f90709 0xe3614a84430046 0xcec06e8b330011 0x572215ca3512c6)) (q (w 0xbf4188830f0476 0x14aa24cc16702d2 0xc3a25fc5f708a2 0x154c0f1852983be) (w 0xe4402745538372 0x16ee17686928ab7 0x2a7a281c5030885 0x13fc2d9464d8b52)))))) (q (q (q (q (q (w 0x17d4282464f8bee 0xa3c327859d0876 0x143a32ac64d0522 0x110a349c28b0876) (w 0x17dc34982950a02 0x193432a85a70b3e 0x8dc2f8830e8c9b 0x8ec05f84988be3)) (q (w 0x23dc06682808933 0xc3c2c58ac30b3a 0xe4c2c840cd85d2 0x90432ac99710a6) (w 0x16a44b1469387c6 0x16a431946b38c66 0xa54359818b125a 0xe5c25c46cb8522))) (q (q (w 0x1c4611e8a048e1f 0xc3a38dc32308d1 0x27fc122815d05d2 0x2b8453a472782d6) (w 0x1e5e21d8b0e8e77 0x1f062eb85d90fad 0x12023ebc5df0fcd 0x31b458d4481820e)) (q (w 0x1f9e19d8af08fc7 0x20663c581a90fc1 0xa545dc8ca31749 0x21660b4885890b7) (w 0x10941a9879708cd 0x365c6968b0f0522 0x22365da8dc490e3 0x1f063e087d70fb1)))) (q (q (q (w 0x2c6a376c2510dd9 0x267c12887d79ac2 0x22560b48cf88fb3 0x1ea63d185df0f51) (w 0x15d245dc5df0fb5 0x2f9c2d64575962a 0x30aa463c5f90b7e 0x67418748f58b7e)) (q (w 0x201a47fc28f133e 0x9a469649098676 0xe45ec86330a36 0x9a661f842f0602) (w 0x19fa326c64d0c65 0x27f45398729183a 0x954401830f0586 0x1d4c0f4899f049a))) (q (q (w 0x24661808039163a 0xb0c2db80bd1b15 0xc3c2fb87030e9a 0x8f4293849918b2) (w 0xe4268864d1232 0x1d6c3a280e70602 0x362a05ec2690e96 0x1c0c5e681f31102)) (q (w 0x81c120816f0c0e 0x1e5c146850d09ee 0x146c3f185f10876 0x1d6c18080390c66) (w 0x1d2c05e87570cba 0xc9c4da40bd84d2 0xff40368417075a 0x1b5c36286950c76))))) (q (q (q (q (w 0x3ec1fd84eb09de 0xc5c236853901fa 0x1ad444988490dfa 0x1d345f0836709ae) (w 0x134427c86330c06 0x165c3a583010072 0x2c743a98cf10352 0x1d643a283010072)) (q (w 0x36fc3a480bd10ea 0x1ca205ec0bd0eb2 0x20c41038ce3017e 0x2fe3aa8559123e) (w 0x2f342c184fb0755 0x9a63aa874919c6 0x272419283770aa5 0x5b41c6845101be))) (q (q (w 0x170c2e083e11876 0x9a424c84bf133e 0x18043a885e50e96 0x2c6a134c1e9002e) (w 0x160c39383778a22 0xc3c1888207029a 0x1d342cc872913fa 0x1d4431988590c0e)) (q (w 0x1d4c13487570bbe 0xe426881e9017e 0x1d6c3a280e70602 0x9a63a487550792) (w 0x83c277820b0cb5 0x156433b891f1042 0x17642eb89ab0ea6 0x230443782690eb2)))) (q (q (q (w 0x191444988490dfa 0x1afc35a86b90d6e 0x2f43aa83c909b6 0x2f63a487450eb6) (w 0x82e188813b13f9 0x9a6188849913f9 0x21c38180e709a2 0x39c05e8131026e)) (q (w 0xe360a6820a817b 0x1c0a1fec4070ead 0x4dc0438417871a 0x119c1aa832c897f) (w 0x18cc696873b084a 0x2c743888918865b 0xcbc3ad83010072 0x13440f4832d0ea2))) (q (q (w 0x1d1407383010072 0xf4420b432d817a 0x23045b980bf0e52 0x135c35f86b90c8a) (w 0x180c3a9874d17c2 0x2fe3aa875b002e 0x1c0c393837715ed 0x39c26881e919c6)) (q (w 0x2fdc3a643558eaa 0x21bc3b085990ea6 0x1ad435b86451092 0x126c16784d70d7e) (w 0x21641aa838d0e52 0xe431980bf0eae 0x2f43ad87450602 0x1c0a05fc32d0eaa))))))) (q (q (q (q (q (q (w 0xd563aa8ce3158e 0x126c16788af09ad 0xe344cf8729049a 0x7a42ac83550932) (w 0x1d143ad80e709a2 0xcb605f832d0eaa 0xcb43a98b1d065d 0xc0401c80bf0ea2)) (q (w 0xcb662c874c817f 0x2fe07384bf017d 0x200c44e82550199 0x27f4365830f01be) (w 0x235a066c33b0c66 0x59c11e83778a3e 0x2dcc39480cd082f 0x135c43b86bf0c8a))) (q (q (w 0x31643a9874d17c2 0x1d6c3a281e9163a 0xc0401c80bd017e 0x33605f87591b7e) (w 0x2c7462c869310ed 0x3346df83010072 0x33c405f8759017a 0x1c0a066c0bf0eb2)) (q (w 0x33409b80870326 0xb342dc40cd81ce 0x19dc10787610c22 0x1adc37e88c110de) (w 0x156426b86b50d72 0x21dc203842a841f 0x5c3a9820f17c2 0x13e43aa87590eb6)))) (q (q (q (w 0x1d64396875719e2 0x21c1348702841f 0x3341078131026e 0xe426880bd017e) (w 0x21e3a280e70602 0x1c9c40a8bb30fed 0x13440f48ce30e06 0x26fa05ec75501ce)) (q (w 0x123c4b484d70b36 0x2f41b287291a16 0x341c25f888f0e9a 0x1d145d487530352) (w 0x21c5d388590eae 0x2f6180803901ce 0xe1205fcd0b0555 0x2ea427988c71556))) (q (q (w 0x23d41ae82950a56 0xcbc68384d11a12 0xc0401c80bd0ea2 0x2e9a05ec08701ce) (w 0x36fc04383010072 0x222a043c0bd0eb2 0xaec15c8291015e 0x181412f8cb70ce6)) (q (w 0x1344438872c817b 0x16dc1618ad6819b 0x230443786110ec2 0x126c26b86b90d6e) (w 0x1cb42ac838d0e52 0x3343aa855906aa 0x13dc3ad875701ce 0x2a4c3a984d1017a))))) (q (q (q (q (w 0x3361808039010e 0x3340988a6b026d 0x1d5c32e808701ce 0x33604384d1017a) (w 0x2bf2073c95f0ead 0x21c06683010072 0x34c62c8b4a810f 0x170c45082910c9e)) (q (w 0x24ea066c66304aa 0x912107c0210876 0x34c4a5426983be 0x246c13e830e859b) (w 0xe3611a82fc86ab 0x1fda215cc2d0fed 0x247a24cc99f1892 0x1c0c372855387a2))) (q (q (w 0x200c11d8aff0eaa 0xc5416189fd040e 0x5240d48b5d12b2 0x1d4c3ad80870e3a) (w 0x34b211dc745002e 0x338c5b44599963e 0x126c38185990eaa 0xc54066838c8b33)) (q (w 0x1d4c2cc81530622 0x1d1439482cf002e 0x1acc64040cd8eb6 0xd9c43b874901b6) (w 0x180c3a68d0b0c86 0x33400b87530c66 0x8ec394849b059e 0xe400b87530352)))) (q (q (q (w 0x1d6c043871d0602 0x115467a40cd8e8a 0x8ee3ab872d0eae 0x336043871d019a) (w 0x33bc1c6c45517b9 0x3343a880870e3a 0xe361c68750819b 0x30fa2ccc0870e39)) (q (w 0x166422a874b174e 0x16661808039019a 0x166e3ac8ba71b7d 0x33418080390b32) (w 0x5f40d18506819b 0x175c22a87588b33 0x1c7405e823a8c77 0x21e26880cd010e))) (q (q (w 0x2f6212843b08cd 0x1ed2066c5a70b31 0xc211dc7d50bca 0xd6e04c809f06b6) (w 0x3462326c4c70e91 0x181464a41e583ca 0x9b60f4826c8c9f 0x368a32dc4c30e9d)) (q (w 0x132c47e4693820a 0x1ace302896a8d2b 0x2032362c605156d 0x180c67f46cb8c12) (w 0x1c9e05887c48e23 0x22523cbc527135d 0x133448447c59a0e 0x20363048bb68fab)))))) (q (q (q (q (q (w 0x35ea40ac16916fd 0x180c68948219a0e 0x1c060b4870090e3 0xea240ac6051029) (w 0xc841fb48758796 0xbac48d830e87ef 0x22062ac87c885d7 0x1d2a445c0870e9d)) (q (w 0x116452b4895987e 0xb5c052816c88b3 0x68c58d40a583b6 0x1e5c2fb48fd82d2) (w 0x2332484c27504fa 0x97400448cd81f2 0x24de0c18a469233 0x1d3a49dc3ed0e81))) (q (q (w 0x1e4639494b8cf6 0x1d04118831492b3 0x219e176886692d3 0x221c479835911b1) (w 0x6846ad43598462 0xd6417688d711b2 0x257c3a08231110e 0x9444024359963a)) (q (w 0x32444b5c291052a 0x2606445874092db 0x262661481f90779 0x212415589e31641) (w 0x5a46b449af8cf2 0xbb4111830e936b 0x26fe0a8874e9377 0x166649b859907d9)))) (q (q (q (w 0x279649b89ab09ed 0x27be203860308fd 0x1ca43a684911199 0x180c466c7450ea6) (w 0x2c744af87410c66 0x28063ad87551b7e 0xfb42d38229148d 0x18cc2d3c183051e)) (q (w 0x28066ea8dbf1402 0x1d6c466c8cd0ea9 0x21c4df8a009447 0x27f41884a478e82) (w 0x1e046f587c893fb 0xa3c0668632949b 0x375418a89ff02fa 0x28045238dbf0416))) (q (q (w 0x280611483ec819b 0x169c0668dd513ca 0x1d646ea80cd0c66 0x92619d8248819b) (w 0x1d222d3ca5f0649 0x190c1b183670492 0x6a41678d0b0922 0x1ca43ad87530e9a)) (q (w 0x1d044c082498e8a 0x21c4df89e5963a 0x31644f24a478e82 0x105c62c8a4713fa) (w 0x26f458e8dd512be 0x1f024dec0cd10ee 0x3344de81e906b2 0x3344de823107da))))) (q (q (q (q (w 0xd664f8899e819b 0x1c7439481330e05 0x26f66cc816c8267 0x123c61a884b062d) (w 0x342c3a649e581f2 0x27f61778d1a93e3 0x3392066c59b0199 0x5d43fa459b84ba)) (q (w 0x297e1308ce4948f 0x1d1a533c06f19a9 0x2f3c0f74a6b81da 0x1de40a1871e951f) (w 0x2a7e41b86528e3f 0x2ade1bc860716a1 0x28e62468a391a91 0x2b22567c07118e5))) (q (q (w 0x12343b04ac9820e 0xaf4172868095af 0x5d45304ae18bfe 0xb84172816d15ef) (w 0x1a0257fc1bb1906 0x18b2340cae1036a 0x97c69a462d8aae 0x19a6334830895c3)) (q (w 0x160a58ac68d1025 0xdf41de49d393a6 0x17cc58a4b1f80e2 0x84c26d89d30d7e) (w 0x3140a380f2962b 0xc2c2f985829643 0x2cd620085b08be7 0x3ca255c4ab0905)))) (q (q (q (w 0xf3c5f248e591ca 0x2dae016809a96d3 0x2df249ac6051269 0x2b2a5b9c261081a) (w 0x5840944acb809a 0x2df61648a3e96f3 0x7fa523c22d148d 0x2e1e1168b7f82ea)) (q (w 0x2e925c4c6231a79 0x9e45a74ba59342 0xeda5d5c267169f 0x10c4744bad91ee) (w 0x2d46504bb38096 0x5140a186fe976f 0x1d4c18b87488dff 0x134450c8aa69773))) (q (q (w 0x2f940828b689783 0x12ae2fe84aa96d3 0xc925e7c9410971 0x27ec0044bf18836) (w 0x19fc4f582aa93f7 0xde4558808293d7 0x26a60c389a89563 0x24b25fbc1811a55)) (q (w 0x300e002876d0826 0x30365d085ab0525 0x2cd260ac1bb0581 0x11c1df45c58b8a) (w 0x21cc432816c9877 0x98420585b490cb 0x1c08684109883 0x31261ba847e8823)))))))) (q (q (q (q (q (q (q (w 0x1d1262bc2010e81 0x60c3a04c5f9156 0x3126624894e98e7 0x1c0a208c37b0821) (w 0x7fc3a04c75843e 0x214c1c8899698f3 0xc8c201894e932f 0x87c36e494f8c06)) (q (w 0x325628d8a78990f 0xf025a6c1bb1699 0xb546434ca1870e 0x1c1c5988762990f) (w 0x328e1c883808e0f 0x2386156867911c1 0x2542124c2490e81 0x15646224ca9931a))) (q (q (w 0x1d243a987290eaa 0x4fc38e4c458e9a 0x1c3e1fb870e9997 0x200a0a0c1410e9d) (w 0x1f7a66ac14116ba 0x1d823efc7710bba 0x21bc29849f593ea 0x2a0434286871092)) (q (w 0x2ce41518dc711c2 0x112c16487ab0e42 0x1e7c3c6844d089e 0x122c3d087a50f5a) (w 0x1eae42483168f3f 0x81c470ca850e8d 0x1e6c163830899d3 0x1ac43468ce90e7e)))) (q (q (q (w 0x1d4c1038d0b062e 0x112c40f8b390e9a 0x1e7c3a7848b09ca 0x3112358c5f90c02) (w 0x1cfe225875b1672 0x1ac43a786010bf2 0x1c8409a87308d63 0x1e34227844b1672)) (q (w 0x342c32147318f42 0x22ac3a6864386ce 0x1d043a387530352 0x207c59c81330466) (w 0x122c272844f0896 0x1d3a398c7310e9e 0x1ac4398873f8e7e 0x14b2358c6010bf2))) (q (q (w 0x2ce411e82310492 0x11342258951103e 0x181430085f909ca 0x17e439f874f0d62) (w 0x90409942498c02 0x113c225881f1672 0x335440f413389ca 0x12f425c8193072e)) (q (w 0x4ce21185f90266 0x13963ca81430e49 0x2382358ca150df1 0x1cc626b86bf0d1a) (w 0x29ac5e086631319 0x207c3ad82070e62 0xe5c300848b12a2 0x92421184d10972))))) (q (q (q (q (w 0x1ac43b047318bf2 0x1d1c16487550792 0x1d243ad86b18ea6 0x18042fc848b0e62) (w 0x304433647318492 0x484140825502e2 0x11a44f485f50622 0x2f3440182e916ba)) (q (w 0x207c10382310e82 0x122c099819312a2 0xe5c18f84bd0c02 0x17e412484d10972) (w 0xc5a090c7310846 0x1bf44248367054e 0x15643b0874d0267 0x1adc43786b50eaa))) (q (q (w 0x5c63a9848b09ae 0x21bc140c9f5123d 0x135435c86b71182 0x1d4c09887550792) (w 0x1d243ad848b02e2 0x17e412487310242 0x48630287450c02 0x18ca0b8c1a90c85)) (q (w 0xa9e0908249898a 0x190e18f83210971 0x1bfc391813f0e25 0x1c3e3878ca88dff) (w 0x2f3a398c0150c65 0x1cfe52784f1073a 0x2902375c3970dd5 0x1cfc6ea479f89d6)))) (q (q (q (w 0x238619383a69007 0x2a324a8c2c90e8d 0xe9c2998ab5064e 0x1bdc44986fd1182) (w 0x1d842ac83c90de2 0x179c3b849f586ce 0x213c18b47d38fa6 0x484319484f8ec2)) (q (w 0x2a3667b846c9483 0x1adc437824f0c21 0x5343a7871909b2 0x21c3a14bc18262) (w 0x2f3e3a8874f0bce 0x1d3a608c0cd102d 0x22043e546b18d62 0xaa4142826a9103))) (q (q (w 0xa140d38550850b 0x2a0430b8197039e 0x1adc346864510de 0xb2426b893d0d7e) (w 0x1d1c2458391073a 0x21ea0e7c74f14d6 0x15644894c45819a 0x1adc09986f29227)) (q (w 0xf242ac84d50d6a 0x1c3a379c7d317a6 0x8cc113816d0cc6 0x1d24358881f1136) (w 0x5449384370916 0x13cc26e864308d2 0x290421881211372 0xd840b6470f8846)))))) (q (q (q (q (q (w 0x5260a48b5d10ce 0x540a488030e1d 0x190c09084bd08d2 0xd862118a4109ba) (w 0x13cc387c5f50b59 0x1d223e9c9e90b1a 0xd9c4aa46b18d62 0x2d763aa87531007)) (q (w 0x1d4c127813313e9 0x1d541e484d50d6a 0x2e5c3a041338e9e 0x2f04439831497a7) (w 0x269401c85b70e82 0x4cc27986f30b5a 0xc0425e874d0e9e 0xe743e986b10e92))) (q (q (w 0x10c449384230972 0x290426e83610916 0x165c0e741338242 0x484099836108aa) (w 0x108c52084dd0972 0x19b441b8cc2839f 0x8c43a08bcd03e2 0x64c40f8141040e)) (q (w 0x27b414841f18916 0x73c0f886df052a 0x1cfc2a58551034e 0xe741b084550266) (w 0x190c25c892715b2 0x290426e8439097a 0x4ce3ad84230242 0x1d3a0e7c4e50f91)))) (q (q (q (w 0x36c4f541f197ca 0xc5c52486af0e3a 0x1d643a9887b058e 0xd8668587290e8e) (w 0x1d22272c2330405 0x1314245874f06c2 0x208c68a862686c3 0x5b414b85a31866)) (q (w 0x36c6558183126e 0xa5e26280150cc6 0x1c0a1f7c23307dd 0x353c29c46af8472) (w 0x229c27587410352 0xd9c19b851d0dae 0x122c3a9887b096a 0x284a28ec4c50e9e))) (q (q (w 0x230459d85f30d32 0x1ae438e868d1126 0x30d414b86bf0d6a 0x1d5443d83670792) (w 0x10bc3a387590ea6 0x12d41a4851d09f2 0x13143a4874f0916 0x4cc09083611baa)) (q (w 0xa5c43d43619482 0x3754262801507de 0x7c46098a6b096a 0x4cc0908361154e) (w 0xa5e3a68a41098a 0xa5e14b80171ba9 0x12ea1b0c55f1441 0x293c278839d144a))))) (q (q (q (q (w 0x147618f8ad087df 0x37520d2c1a50e91 0x14e6268813307de 0x1e4c3e58c671411) (w 0x1a66535874e8be7 0x502358c1a9055d 0x1bce26b81310e0a 0x189c11e82371421)) (q (w 0x25c21b0c55f06c2 0x155c28288c10a22 0x293c27883370d72 0x205c42f85950de6) (w 0x13140a4848b0f9e 0x4cc17884b506c2 0xd9448d46278242 0x13c430e80b9061e))) (q (q (w 0xa943138817149e 0x4cc17884b506c2 0x21245dc40b98242 0x32ac2a143618d6a) (w 0x1c121b2c0db0cc6 0x13c42cc4543829a 0x112c25645999baa 0xd861b084d68c3b)) (q (w 0x143209ec13d0f19 0xd4c36b8207197e 0x249c25a881f06ba 0x1f7c42f81a906ce) (w 0x18da313c741102e 0x3c34b80fd01f6 0x21243858a13062e 0x254c26a86b51126)))) (q (q (q (w 0x165427c83670792 0x3e40b87df10be 0x1d3a07dc8a71ba9 0x21ea07ec1330c3a) (w 0x11a4622801506ca 0xa5c21181330a3a 0x189a1b2c0fd09a2 0x22f411887410072)) (q (w 0x12d407e83011482 0x14761b28133052e 0x33401c80fb0e81 0xd741a9851d001e) (w 0x10bc1b284b50692 0x4cc14b83010916 0x14e407e400f81fa 0x16643a040fb801e))) (q (q (w 0x2c4c60880b90072 0x3ec25b8ae7096a 0xc0409980fd001e 0x3aa007c74d052e) (w 0x135c26a813d0792 0x2fc4f1846e8173 0x212435f86451a16 0x3ae05c80bf8d6a)) (q (w 0x2fc27989cb0171 0x115452084310b5a 0x333425d839d072e 0x16fc2118baf0586) (w 0x484099800f089a 0x2bcc27940b98916 0x2e9c21885ad02da 0x2e46838de305de))))))) (q (q (q (q (q (q (w 0x4cc2df8423175e 0x1d34090800f089a 0x3c2288133096a 0x16c4419867e8173) (w 0x5b40d38275055a 0x209c2938551118a 0x3ee07c82c30b7e 0xf1c1958515069d)) (q (w 0xc1c56980e9063a 0x30c07d87cb0612 0x1a14328811b0182 0x1e4c07c8135135e) (w 0x1e8439187370f8e 0xb0c22a85bf089a 0x3ac46280908183 0xb0c22a85bf0182))) (q (q (w 0x4dc05f88108183 0x11340608d070e9e 0x1d3416184550b7e 0xe2c1cb839d0722) (w 0x16fc2118baf0976 0x48409980b907de 0x12d4007844d0916 0x3e099800f08a2)) (q (w 0x2e609082490979 0x306343886f0395 0x1d1c38e81350e51 0x3a600787448187) (w 0x345a075c3cd190d 0x12cc2d340fb9086 0x27a423440fd895e 0xdda08dc6430846)))) (q (q (q (w 0x294c57c413382ce 0xcc0338000826b 0x21241d4846d062e 0xf2c26c86b51126) (w 0x1d4c000c70306ce 0x19e0c28b3e8067 0x24ca09ec81d11c5 0xf3a0e5c18701be)) (q (w 0xa5e6418ab30092 0xb7c171881502d9 0x48443d81cb052e 0x46a18bc0e90172) (w 0x108c22a84b9072e 0x3f605c80fd062e 0x36040b6411b978a 0xcae5f38290863b))) (q (q (w 0x3a408d825f1292 0x1d3a07ec0fd09e6 0x16e208dc1410066 0x1bc440186110dc6) (w 0x1ab442488c1120e 0xd9c1ec846d05a6 0x285436943498ab2 0x1e7c401434f8792)) (q (w 0xfec6458781069e 0x1de43c387890692 0x122c3bd87850f16 0xf3c09a434989f2) (w 0x257c1a4413594a6 0x48400780b901fa 0xd9621e8932869f 0x5b41bbc64f02fa))))) (q (q (q (q (w 0xa5c16f82e30c8e 0xd241a7887b0396 0x48400780b901fa 0xd3e1e487dc8693) (w 0x1b6c61a8303123d 0xf2436986fd106e 0xdc3d586da8607 0x199c56981ab123e)) (q (w 0x255429b84ef0d8e 0xf2416982d10606 0x1e041b389f50ab2 0x1e143c587790f0e) (w 0xde0f484f90ef6 0x1f2c40188dd0ec1 0x2a2a0d5c7d10f92 0x14d4169821b06d2))) (q (q (w 0x9cc183830b12aa 0x1adc34686fd10de 0xa6426b86bf0d6a 0x1e9c3b387210286) (w 0x1eb43c687a51bae 0xa6c2f9421b8f42 0x81c55380330f26 0x5b40d781e7044a)) (q (w 0x61466485110a46 0x36221b4c119026a 0xda410d438b82f2 0x5b417181af1906) (w 0xe741cf86c50716 0x115453a8431086e 0xdc0f484eb0c66 0x86e2458597089a)))) (q (q (q (w 0xda61a081850a1d 0x4d41718ad502d9 0xdc10d8b6706d2 0x3f400785970916) (w 0x48405c8349089a 0xf2418186dc806f 0x1e043a088030426 0x1e143c587790f0e)) (q (w 0x28f44e6421b8ef6 0x1e9c3b387210286 0x204a1b4c7a10f1a 0x1f2c14d88030d9a) (w 0xa6e3e887c90f26 0x1dc43ee89cd0e49 0x1bf41e3cc770f2a 0x135c35f86b50d1a))) (q (q (w 0x1440d381310536 0x13ac0048105057a 0xf3c0808b5e879f 0xeac1b3834e88d3) (w 0x93c6d9434f875a 0x1d042348368875b 0x1b14226848b052e 0x11a653a839f08aa)) (q (w 0x26c55380330535 0xce08c848b023a 0x1bf408ecb5d0eb5 0x4c414d84d70d6a) (w 0x1d041b4803300a2 0x72c50684430026 0xe7c23480050682 0x1b1422a8a75124e)))))) (q (q (q (q (q (w 0x113401b84eb0436 0x3f409080b90692 0x1d4a009c48b001e 0x11541b480338da2) (w 0x211c15f8741034e 0x135a14dc4eb052e 0x1f420e7c7c9039e 0x29ac26b44699102)) (q (w 0x73c1b3853308d2 0x1ab442489070d6a 0xca0e7c0f508de 0xda40e782bf034e) (w 0xa6c0e5874108aa 0x86c00983fb0b56 0xd24226803709d6 0x3c07e81210172))) (q (q (w 0xf3c1b440138916 0xaf40048259007e 0xa5c4238b5f0576 0xaf40d383c68067) (w 0x212437e8bb901ea 0x135c35f86b50d1a 0x72c1b4874f14d6 0x4c00a87410066)) (q (w 0x113401b84eb0436 0x3f409080b90692 0xa3a009c48b001e 0x1f82019c25f02fa) (w 0x69c2db8c771476 0x1ad437e82c10b62 0xc9c1a741cf89ae 0x384027844300ca)))) (q (q (q (w 0x73c131881d0562 0x135c35a88930586 0x1e5468b87dc81c3 0x3841fd8b5706ce) (w 0x29ac26b86bf0d1a 0x1f92070c2c309d6 0x73a14dc79b1a2e 0x3842188a6b09a6)) (q (w 0x328c22a83690356 0x148c091811f0586 0xb7c0b680330e82 0x13ac10d801305c6) (w 0x3f409080b9089a 0xdc1a4848b001e 0xd040bf850c8067 0xb8c0b685230066))) (q (q (w 0x13ac10d801305be 0x113407e800f0916 0x4e01b80b90692 0x15646d984550e3d) (w 0x1de43c387810e82 0xce3bd87850f16 0x4f2070c0fb0ec1 0xa1c24b40fb908e)) (q (w 0x36cc68b826f03a2 0x1e5208fc2131b62 0x5bc08f850b11c2 0x224c3aa83c9151e) (w 0x1afc35a868d0cde 0x63c291874f09ae 0x69c0da813102da 0x211c00382bd00a2))))) (q (q (q (q (w 0xda45b384f901f6 0x3ee22a82970e82 0x3d43a78a6b06c1 0x5bc6f4850a823f) (w 0x48c4078a8e8247 0x1ae433788c10eaa 0x4c43a784d70d7e 0x1d041b4811f00a2)) (q (w 0x3ec00283410396 0x2d9c1cf844d0916 0x1d843ca40fb88aa 0x21bc14d87551a2e) (w 0x135c35f86b70d1a 0x11543a0874f14d6 0x12e401980fb0586 0x113401b80131282))) (q (q (w 0x3c090848b0692 0x4e3a680fd0172 0x464245814d0235 0x260c16d87490622) (w 0xc5c3a6844d0e8a 0x4e05c800f0026 0x10f46b34033978a 0xcc4a4895f006f)) (q (w 0x4c279800f0e8a 0xa9c39f8816801f 0x359a009c121001e 0x1544019c1c1128a) (w 0x108c25c839d0722 0x193a05cc121001e 0x4a07dc41d0852 0x4e07482a70172)))) (q (q (q (w 0x4a05cc6df001d 0xa646d84013889a 0xcc61440fd8286 0x12e4019c39d0722) (w 0x4c39f80e901f6 0x3e05c8121001e 0x3c090824907dd 0x1ca409c87028027)) (q (w 0x46e2ee87428173 0x1d4a08fc0ed0e9d 0x149c684412384e2 0x16b431a84f28273) (w 0xb84172816d0862 0x16fc0908423175e 0x21ec0748a41098a 0x3c5d4818f801e))) (q (q (w 0xac42188dca8357 0x12ec31183911852 0x108c26285bf175e 0x4840c780130356) (w 0x4e007887b01d2 0x21ec00982e71abd 0x320a009c00f01d2 0x1acc3238ab30dde)) (q (w 0x124641418f9882 0x251449941ab9566 0xdda0e7c18315fe 0x97c43f8a630c42) (w 0x359c06e81108437 0x73c618821b027a 0x131425d839d0396 0x13cc0c7413d81f6))))))))) (q (q (q (q (q (q (q (q (w 0x3c0908a41027a 0xa5a09ec01301d2 0x73e173818f996e 0x3c09080e9027a) (w 0x3a4549813d8026 0xfbc01984ba8437 0x1314007801301f6 0x4f4074821b039e)) (q (w 0xce009800f0242 0x16fc12f832b0c9d 0x3c009803301d2 0x34b42b68b18801f) (w 0x6410240139052 0xce12e828b0012 0x197a074c01919ad 0x1a462b40fb99b2))) (q (q (w 0xf7c0c4406980ca 0x16ca090c4c3089a 0x8c65a413d8656 0x73e1b386ce8313) (w 0x86e2b18d570b21 0x1d12124c4b1125d 0x1d243a6875302e2 0x267c13a849882e3)) (q (w 0x6c0c64297911a 0x48661c8120831b 0x28da14dc3670ee1 0x160c2c081d183a2) (w 0xafe1b68852854f 0xb0642983d714e9 0x79a18bc2d50c29 0x14c09341e7835e)))) (q (q (q (w 0xd9c0d48d0e8657 0xd3e103893a8693 0x85610382151275 0xd3e1848d17069d) (w 0xcc0238cbd17f1 0x74c0ef88a901d2 0x2e5c1f6828f0fee 0x13dc28740338306)) (q (w 0xda603883be86c3 0x79a0cdc19b03a1 0xc2a0e8c2e300ba 0x42465741e78c3e) (w 0xe7e2108d2c86ef 0x163c146856b14e9 0x13da1e3c1670a4e 0xf3e1dd850f0a92))) (q (q (w 0xfbe001800701c5 0x258a0c8c19103dd 0x147c522441d8812 0x77c4ab442182fa) (w 0x158c41444299396 0x6a4542855c88d3 0x6460c8849688db 0x4ba237c927024d)) (q (w 0xe642a844978126 0x49c07880a28963 0x15942a844b380be 0xc61af8030896b) (w 0xc244cc82c30c59 0x1afc35c868d1182 0xd7e1e4821309b6 0x12d225cc2d51a2d))))) (q (q (q (q (w 0x377225ac5fb06de 0xed410144bb891e 0xd5c1a98082876b 0x13564258470897b) (w 0x7e60fc81f7079d 0x31a21e7c06f1b29 0x3a407145159b06 0x14d65aa83c08a3b)) (q (w 0x2a5c0ff83e70409 0xf9e30481bb0516 0x18143628a4b05fd 0x14e63048b2485ff) (w 0x1e4a2aec3df0851 0x2aac46340398072 0x166604887588acb 0x2d1a2d3c51b14f9))) (q (q (w 0x16b22dcc2271732 0x17e46cd45f38bf2 0x187e1f5858c8c3b 0x195c01180031941) (w 0x152c1c789c08047 0x188e1138bee8c43 0x189e5cb80db0065 0x1412316c1751841)) (q (w 0x364a31ac9a706a2 0x2c2449746378366 0x2fd226ec63109ba 0x33746b746438c62) (w 0x131444a464784be 0x9f413a85b08ca3 0x6cc07b46678c62 0x1fd403f40f78c62)))) (q (q (q (w 0x1a7234bc8b502ea 0x2a6c14a46ad85ae 0x1b361f185908d8f 0x7fa367c6051565) (w 0x122236bc58b09fe 0x2ce422c448986f2 0x35c079445991a2 0x123426b40298052)) (q (w 0x1bbe2ff862a8dc7 0x28a379c51f0b25 0x49a382c05f07d2 0x27943a9470b818a) (w 0x1d143a787550e9a 0x1dc238fc7290e92 0x7ba390c7b30bd2 0x1a34337830b050e))) (q (q (w 0xb641118bec83df 0x741a14287835e 0xd0e00a8466803b 0x103a0abc1570029) (w 0x16d420f80b708f2 0x181412c85af0576 0x8040c681fe8577 0xefc1b68b74831b)) (q (w 0x15f2207c3dd077a 0x123c238441f8aae 0x6160c28d828afb 0x81210fc21f0aa5) (w 0xd4400e45158a2a 0x5e437982030a12 0x52c22c401d8a3e 0x142658c8d2c88b3)))))) (q (q (q (q (q (w 0x154e15c81bd09e5 0x15f2392c391076d 0x664241457d81f2 0x1bc125419988fe) (w 0x6ec23fc7f5040a 0x2c8c27989488e6f 0x6ec0de8a610306 0x1e16107838a8e7f)) (q (w 0xc523c4c2270e81 0xfe2052c311014a 0x5a46b0478d86ae 0x26623cfc42b0bee) (w 0x1a7c2c047a78c82 0x1eae1c78a328d3f 0x345a3d6c0af1589 0x25c24b47a78f4e))) (q (q (w 0x1f3e493881e892f 0x1f4e4d286030279 0x296c21d83610fb1 0x3bc02180e31286) (w 0x74c65889ff00fa 0x5b455d8c91176a 0xa2c128825d04be 0x10c4a143618032)) (q (w 0x30f465887f300fa 0xc3c66886728fb3 0x641b087d911fa 0x7fa3ecc25f04ba) (w 0x1f641148c990562 0x1fd21b0c28b06c2 0x94412f8b1b0346 0x3ac38147d98516)))) (q (q (q (w 0x1d6c39487530e92 0x182c02887350e8e 0x189c532888502c2 0x1cdc0ed81df0eaa) (w 0x11c00c83ed0a12 0x1bc03c803b0086 0x94412f87d680a3 0x189e61181fe81d7)) (q (w 0x97c3ec805101d6 0x6ec145825104ba 0x2e1c313405186c2 0x1134019436184a2) (w 0x94412f816d01d6 0x1f6414581bb06c2 0xd0a019c07900a2 0x2252028c439199e))) (q (q (w 0x189e48c825f01be 0x50434c8cb10629 0x210c6a447378262 0x17843d747d78612) (w 0x1d5455a875a8fb3 0x247a3eec7530e92 0x277c49747e58426 0x12c61c784b0901f)) (q (w 0x97c12885091b5d 0x20442ff8db89023 0xd860dd83609023 0x205653a8a7b01c5) (w 0x207e1df84e7117d 0xd0c6c7832313a9 0x36ba411c6310bea 0x6ec454883384be))))) (q (q (q (q (w 0x2b546d748438c4e 0x210c02180330d02 0x210e12f862709ee 0x1b2c220838b09e9) (w 0xa2c12f8a9307ce 0xc07188430c4e 0xf9e3a0825d0c4e 0x189c145865f15f9)) (q (w 0x68c07544f58e82 0x2c6c01988a903fa 0x2044145825104be 0x13d4019c6270376) (w 0x1e1445b44f58e82 0x97c27a82b30d02 0xcc31383e701b6 0x118406143e78e82))) (q (q (w 0xc8c028863289eb 0x17fc0018815063e 0x97431383e703d2 0x1d5457a874e80a3) (w 0x2c6c2918dae8d97 0x1e1612f805104a2 0x210e27b820f0a1d 0xa2c12f878501d6)) (q (w 0x133a028c0511022 0x1d523c2ca930872 0x4343c2484b97aa 0x14430481c1057a) (w 0x97466840518c4e 0x1443c2c6270006 0x5426480e280a3 0x1d3a440c0030c66)))) (q (q (q (w 0x22163aa87491b6a 0xad4440873503e2 0x20441f381e900a2 0x2c6c288825d0c4e) (w 0x144339825104be 0x1ca425d874c911b 0x7c43aa874f0e8e 0x2204161888d05ba)) (q (w 0xf9c0f48051056a 0x12ee12e86271022 0x22163a78be11109 0x144444287310e6d) (w 0x12ec16d82e71636 0x14415a82511102 0x189c40883e703d2 0x3342028c25f04ba))) (q (q (w 0x1e1402842db8006 0xf9e5f0874e80a3 0x1d6c3a682130fad 0x12ee3aa874f0e8e) (w 0x7c455381050655 0x319c3e547318262 0xf9c1d647378e32 0x1d243a787470eb6)) (q (w 0x133407143ad8eaa 0xc32f8785802a 0x189c02882db0c66 0x1f5e2ff825d0516) (w 0x2bf2408c43b068d 0xacc340890d0f0a 0xb6c00187d70562 0xace12e862700a2))))))) (q (q (q (q (q (q (w 0xcbc3a88ba11129 0x2a4c12f84f70516 0x19343c242db80a2 0xe94159803305b6) (w 0x974313800300a2 0x1ecc1098d1e8067 0x2032028c7bb0f6a 0xace31881c111f6)) (q (w 0x97c16dc4cd1129 0xc02a835a8c4f 0xa54284818a80ab 0x97c019800319f2) (w 0x60c419435b84a2 0x30b21adc35b06c2 0x97c4b580fb0306 0xa521b0c03304a2))) (q (q (w 0x2a646ac45098066 0xcc12f86818a12 0x1e3c26280388f67 0x14432084b88f1f) (w 0x144439988990f76 0x13244424051987e 0x30fc3c78051098a 0x7c2028c7410a22)) (q (w 0x2c6c02884b989ea 0x572028c25104be 0x2aec0ab8cb10ca2 0x13fc1598051014a) (w 0x97c0c58b1b09f2 0x59c313800304a2 0xd6c1b087b30d26 0x1a02028c033052a)))) (q (q (q (w 0x94412f816d19f2 0x32444c041578066 0x222c34e874086b7 0x5b41148b7e86c3) (w 0xd84158898104a2 0x1ab4402425186b6 0x704393800886b7 0x5b445c82d70dda)) (q (w 0x23fa1b0c35b0c62 0x273c1b0817d0ce6 0x18c443e835b0522 0x3a128c251051e) (w 0xd6e318871119fa 0x25042d6847313b9 0x8a431646278c62 0x8bc33d464182da))) (q (q (w 0x339a339c131062a 0x375433dc75704aa 0x1d5a340c7590bae 0x1a0432046938cce) (w 0x242c18746818e82 0xfb46ea469d8446 0x1a063a086810446 0x19ce09888670ce5)) (q (w 0x692340c1e90d01 0x369a356c3c30b22 0xbe419785e5017e 0x18c43a886ad09b2) (w 0xb0c4dd822302ce 0x1d6c3a2849b03c6 0xbe64dd872908ee 0x164462785b71475))))) (q (q (q (q (w 0xbe426583b10e6a 0x19cc0ff81830eb6 0xb0c0ea81e31216 0x94418784771376) (w 0xbe63a786810446 0x9e412a8c510f81 0x19ce1488b971a76 0xb1420180ef1b19)) (q (w 0xcbc26486311366 0x26ca356c6730d02 0x19cc318832f16a6 0x10f44d9832e8ddb) (w 0x1a0431886ad0dda 0x19ca356c7510ce6 0x220c38446ed81de 0x191446082af0ef6))) (q (q (w 0x3d426d86bf0d72 0x18c0fc812d0e32 0x148423383231192 0x229c28887b71b1e) (w 0xfbc28e8021034e 0x1d3c17c825101c6 0x8c41038c6b1146 0x95413b8279049a)) (q (w 0x19cc376815d19ce 0x60c1f6822f0262 0x18e33984390d5a 0x9f44518c2b0d01) (w 0x25a418a83111142 0x1902031c1e900c6 0x2604031c06305f2 0x67455f87f683f3)))) (q (q (q (w 0x185c00b824e855f 0x124461f868710de 0x155c22b861e85f3 0x261430b851b0e9e) (w 0x1d1c3a882d505f2 0x1794343886f0eb2 0x235a17cc4910bb6 0x1d5428d8d2d1a8e)) (q (w 0x10bc4318017069e 0x183c1848207187e 0x1d442ed875905aa 0xbe617c87470bca) (w 0x30fc30282e3031d 0x21ac2498c7a831f 0xbe40c787288a3b 0x36042e08d2c831f))) (q (q (w 0x190669c84288c3f 0x63e2f4818f0e85 0x9f439c8d2d0e79 0x19a40b6821305be) (w 0x69c161816f02fa 0x30fc65b8cc48ce7 0x1d0433987508d03 0x24d453082910e7e)) (q (w 0x186412f86810d9e 0x176c2f28c3f031e 0x5b20c7c74705f2 0x19ce0be84ff058a) (w 0x1a0612a85c30279 0x2ffa343c5f50279 0x60c5fc80031776 0x63e0c787448d5b)))))) (q (q (q (q (q (w 0x564376c22f0629 0x1dbc684828c8e67 0x1dd239cc3ed0ee6 0x8243a0873907da) (w 0x85e10381c9042e 0x109445e83eb08cd 0x29239ccd2d12ae 0x2eca052c31105ba)) (q (w 0x207a39ec0491152 0x8bc39fc0ef1982 0x18ca3b7c01f03f6 0x1e723bac89100c6) (w 0x1dd43d18b910bca 0x5b423b8d590b3e 0x5d40c0827907c2 0xa541488c51172e))) (q (q (w 0x5d46ad459f819a 0x10fc3a5477b82da 0x1e45ec828b087f 0x1dec0ea890b03fe) (w 0x2c7430184f30d02 0x33418783ed0eea 0x186c13e842a8f3b 0xc3c3ce8165189e)) (q (w 0x1e763ba80cd07da 0x1cfa3d9cbc3100d 0x173c18887b319ca 0x313c0fd842b04fa) (w 0x33400f828b0306 0x8439f47b3845e 0x6463447b5903e 0x59405883110f6a)))) (q (q (q (w 0x1ece11787b3051e 0x14ac2878ba11919 0xc4454380ef06ba 0xa3c0b287f70162) (w 0x1dd42fd84f7019a 0x313c2e688728eeb 0x8a406687b30eea 0x313c2e188728eeb)) (q (w 0x88c3ba8a29051e 0x167c3a4879d0452 0x7c39f459f819a 0xf041c783be8e7f) (w 0x119c0a88a228eeb 0x29dc39f80dd01a6 0x180406685c10b3a 0x16763198603174e))) (q (q (w 0x16742fb84ff0279 0xa2c3a080cd0c06 0x140440f413d8c66 0x22522cec0cd0bee) (w 0x4f42ce84250faa 0x5b40ed82350622 0x1cfe1458359033a 0x115c2ce813d0ba5)) (q (w 0x5b418782ef02b2 0x33439f831502fa 0x4f63a080870e9e 0x59c30d89bf05f9) (w 0xc3c09e899f1856 0x21c066873f062a 0x4f6319828b0e82 0x5a41aa859d13fd))))) (q (q (q (q (w 0x30fc22387ae8b3b 0x13fc28087d3100e 0x14041df8b110bee 0x334188827d18ca) (w 0x16740438c9f010e 0x1d0409e81690316 0x1d3a09ec28b003e 0x7c03e800719a2)) (q (w 0x174e3a080870b3b 0x186e187808b0621 0x21439fc08718a9 0x2b64274874e8f3b) (w 0x1e7418a808f076e 0x62c632835d0a02 0x7c3a0808702d2 0x33409e85d30c36))) (q (q (w 0x25ec3618314811f 0x21430d808f18aa 0x21c066813d0ba6 0x76c514408f8e82) (w 0x25ec188831502ca 0x16fc2ba413d851e 0x8440345758bf2 0x33466884571896)) (q (w 0x21c2e9c74f0162 0x23e3a0808f051e 0x19ac4268a730ea5 0x338c3a2861b9a22) (w 0x674361479d82b2 0x5bc161879d062a 0x113406646c3849a 0x186c167875a8f3b)))) (q (q (q (w 0x81c0a887450e52 0x186a3d9c30f0622 0x9d4361461b99c6 0xa540b787410f66) (w 0x1b0e0478291049a 0x1ece0a882f10621 0xb0c18785751129 0x9340b787410c36)) (q (w 0x23c14a879d0522 0x37b2047c0cd0d86 0x56430dc97b13fa 0x1ed404787448f6b) (w 0x1e7444a408f8d86 0x21c3a7808f163a 0x23e2cf87490e82 0xc3a2cfc73f0e81))) (q (q (w 0xa3a361c2ef046a 0x1cfe12a82c51362 0xa523dac8a10621 0x174e043828f0ba6) (w 0x31b4696858b10b5 0xa2c129825504f2 0x38c21d889c84a7 0x2b7a2c5c8f701de)) (q (w 0x1c03e83bd0a7e 0x173c47b89cb0b16 0xd643cb801f1a5a 0x18cc12082530522) (w 0x9f4696899e8483 0x906120830f04ea 0x2c7430183d50045 0x195c14b85911896)))))))) (q (q (q (q (q (q (w 0x5b42f88d7f03c6 0x8e4e18633061e 0x90418889090629 0x1d042e980cd0046) (w 0x2c745024023811e 0x8c11e80cd0f8a 0x341c0664023811e 0x8e3a4808f0046)) (q (w 0xc4418a89091385 0x11dc61b4241907e 0x57403b83be84a7 0x1494077881118fe) (w 0x319417481810522 0xc5444388a11a76 0xa5e066823107da 0x164408583d514f5))) (q (q (w 0xa5c0b689bb03c6 0x8c418a8887019a 0x2c743e280cc8217 0x42c0b481670ef6) (w 0x157c3bd410b8462 0xa5e118816911e6 0x158449788bd0a59 0x14b61ef859119e6)) (q (w 0x48431986870c19 0x34ec29684f311b2 0x78c14b825302da 0xf7c67981510b22) (w 0x221c18a83ed0216 0x23c01182310e92 0x8c32681f88047 0x23e12886328047)))) (q (q (q (w 0x486011810b8bfe 0x23fc64788fd01d5 0x68458d40eb861e 0xad416b816d051e) (w 0x181412880cd05b2 0x25c44b80e28343 0x91439381530116 0x140449f800884a7)) (q (w 0x2c6c2ce8cdf056e 0x94c0b5823503a6 0x2941478291030e 0x8d618788fd01d6) (w 0x2bb428084430fb1 0xcc12e87e3052a 0x1f340d080eb046a 0x1e8404786050c16))) (q (q (w 0x4840668741010e 0x1ea2047c02304a2 0x1cfc0fb8cdf0ede 0x60c0b682d7061e) (w 0x25b40ab828f02ea 0x334052808f1922 0x23e01182510242 0xc3c0fb8cdf19a1)) (q (w 0x5d40c0816d05ae 0x32444b68033051e 0x193401180cd0067 0x19340664121811e) (w 0xd5458c41a1811e 0x1d220fbc0a502b2 0x17dc28084e712ca 0x2940ac81f71856))))) (q (q (q (q (w 0x19340d0812115fa 0xa3a0fbc023011e 0x6840fb82358a12 0x2a4c47141f78046) (w 0x113466883ef015e 0x181412f8cb70522 0x4840d0846103ee 0x23e011808f0c9a)) (q (w 0x2944af84e304a1 0x3bc05e41218046 0x34b45878aa319a2 0x221c1ac84f70e4e) (w 0xd8416b830f1526 0xa4409087c502da 0x8d45da81571976 0x23c01180a51a0e))) (q (q (w 0x1934128408f819a 0x110a011c023011e 0x23e19d840b01ba 0x2f63a3811f0975) (w 0x13ca08fc17b0469 0x4865c984070a06 0x520d0c3691139 0x7c20fbc4c319ce)) (q (w 0x2e43a342518956 0x97626489ee84a7 0x17ca0d5c6050355 0x181c24442978b7e) (w 0xade1ad8626856b 0x17121b0c4cb192d 0x181c61743698bf2 0x108611f84208913)))) (q (q (q (w 0x1042255c8a51891 0x181409a44118996 0xdde3058376826b 0x15225dc4c70f09) (w 0x29409e405582ce 0x14063038ab0827b 0x682281c0430e79 0x51c25941a18006)) (q (w 0x76116801c8967 0x258a284c2550fa5 0x734236452d981a 0x163c27f854e839b) (w 0x158c5a380471852 0x11b611381b303fe 0x104229fc6071a61 0x59c41044118c16))) (q (q (w 0x140626585008a9f 0x140a009c16b0025 0x170c28445038006 0x162e11486968a13) (w 0x27d210bc4f9042d 0x146c146459d891a 0x255c30f88d48b8b 0x148c27945cf9052)) (q (w 0x17c62508dc88ba7 0x28ba2f9c10d1829 0x336c1928629073a 0xe762df85230a42) (w 0x332306ccdb0c51 0x327c686462783f2 0x1dec3a042eb85d6 0x1a5e26288768c53)))))) (q (q (q (q (q (w 0x11c2066c0cd0c4e 0xabc06644718d4e 0x1c0406642af82d2 0x5b4157c2af0c4f) (w 0x332353c3151a1a 0x138c5d34727889a 0x1d0239ecc270fee 0x8c23b86c31796)) (q (w 0xd742b284668edf 0x342459e829501de 0x26d40ba84f30bf2 0x11dc5d4816d0c4e) (w 0x2e9c3fb4565819a 0x210a3c2c0cd046a 0xe940b48d6304aa 0x33414a828f0046))) (q (q (w 0x1ea622688948f43 0x1ed461584ff0a12 0x76c0b6827d18ca 0x14260668311062a) (w 0x17dc2d189a317b5 0x67447e828f0346 0x334284844d062a 0x1ede2268bda8a13)) (q (w 0x10bc45b47bb819a 0x2254248832c8f83 0x243c3a986dd09c6 0x1ca43ad82cf042a) (w 0xf343dd850902a2 0x1d1439380230eaa 0x143c2a388ec842b 0x85462a40e981d2)))) (q (q (q (w 0x142210ac50909a2 0x181443e432d98a6 0xd5458c8cd302da 0x60c0be85f7084a) (w 0x1d521aac0cd046a 0x7cc3fd86db17a2 0xd54288832d02de 0x8d40c18741179a)) (q (w 0x14240ac80cd042a 0xc3a0f9c023074a 0x7ca196cabb162e 0x8d40be832d040e) (w 0x3aa0f9c0cd042a 0x7cc10a80cd0066 0x30b4271895e8067 0x8d40f9803305ae))) (q (q (w 0xce0668509042a 0x1cf447a844d116d 0x3340198315187a 0x5b423b849881d7) (w 0x33455f82af1ac6 0x25f42f8862a83e7 0x237c23b81df1286 0x30ac0ce85cd02da)) (q (w 0x7cc11a82dd0bfe 0x33401987b301d6 0x18ac26f8afc81d7 0x6740c1815904d2) (w 0x8d405282dd0bfe 0x8560758033019a 0x9a43a58a2f187d 0xabc0668159061a))))) (q (q (q (q (w 0x56610a80330e4e 0xabc0ac861b13fd 0x2ea20acc033042a 0x1a9c0b687a109c6) (w 0xabc0ac84770306 0x5660758033042a 0x30f4177862702d9 0x3ac0ac830f184e)) (q (w 0x23d46f040338066 0x7e43a08785010e 0xbbc0b686270066 0x33461e8c27061e) (w 0x309c61e81f90aca 0x5b2075c033062a 0x60c0318ba90f42 0x7cc157803308ee))) (q (q (w 0x21c175415981d6 0x29d20f9c1590e82 0x17f43d7862b094e 0x1dbc1a487bd187e) (w 0x77c2ba87c918ce 0x5b45d482ef0d86 0x1f2c3c081f303f2 0xabc0ac8741010e)) (q (w 0xcc0668023074a 0xcc08580eb040e 0x42e019898081d7 0x2724625802101d1) (w 0x339c5cb82350c66 0x1e7a074c0cd0306 0x3ac58e86331166 0x42c019806301d2)))) (q (q (q (w 0xa3c14a80b1046a 0x35842fb4159819a 0x3ac21589b504f2 0x42c019806301d2) (w 0x7ce0668235051e 0x5644398beb061d 0x7cc39f82351896 0x42c019806301d2)) (q (w 0xa540588009019a 0x180c38f4159851e 0x4c43bd8c2d1376 0xc3c18a832d04fa) (w 0xe9407581fb0c66 0x56461581750046 0x42c019806301d2 0x156441841f3819a))) (w 0x5b2134c3c9042b 0x5d4066873f0d3a 0xcc03180e902b2 0xf9c1f30216)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2920931931414093348862553334480924),(5,139105000104109),(7,1094496220117393614),(8,515043509127709532471063355532),(9,9187568552323835101357),(10,123160269013145),(11,16309379303),(14,72846304045474638944657577),(17,12953509966),(20,6752269527285920596103),(24,92369178402950),(25,131956496408759),(26,747805852612901954708832616486),(27,8966122040751407194295),(28,8265145753304180457519),(40,76171514118675878886400139),(42,53199119357152700186869899),(49,1008928925030998191),(51,1040428282691068039),(52,792726998207307791),(64,1094503917571096749),(65,1058466322915647686),(67,106115153797167),(68,136355549724784),(71,73450766937268104845516947),(72,139104932995244),(82,1121502422638190752),(84,71032730835103358228185226),(92,85771571175457),(94,5111761499046967472976729175719983),(95,7160309633862123166515157277311035),(96,11843890687883350868028),(97,105563586494497),(102,16644579511),(104,54407565543407564495143048),(112,309519165923766780676683456544),(115,14899699826),(116,8523395667286243532938),(117,139104328622263),(118,83569393803297),(123,8670987650767506497709),(125,8228090126223656927371),(126,279803768724178326555627741209),(127,42041784876351147200993273729257005227),(133,131954348843182),(135,102265051635847),(137,119859250954395),(138,123709286916303),(141,1491065),(142,109417084915129649931706447),(143,1121499123834757255),(144,601709589444483044662576472214),(145,128657490829387),(153,9298244509318174343337),(154,8965964399368870273158),(155,85772108308513),(156,1139547611231821993),(157,106114214764689),(158,9187347844051894534289),(160,123155504037921),(164,106114617417881),(170,1013431976714248337),(171,9298280512273448853676),(172,1080970025723281546),(177,18943669410322057190275958781503733807),(178,1089975026156232870),(184,579421832443623279609919275055),(187,792729753027223687),(194,1040445325121503367),(196,13356163207),(198,8486322025807343861928),(199,7084112724291507142688),(200,6125540257300004097690147737665578),(201,132504104444049),(204,619037123143232545580559597714),(205,297138556531351426848310894644),(207,9335174020211405987993),(208,8191291231262276436107),(210,131955220553809),(213,1094478076094898315),(214,98967926202513),(226,70730388542092227409985708),(229,8966158069546815512711),(230,60486364449180741304786930597185806368),(231,267427390608980068933149515790),(232,71333523232276441975726225),(242,138554573168781),(243,42041906434598487902924655738172604448),(247,130868618297737561342558240),(248,123158188490785),(249,8966198612389224964234),(250,1013423729169260689),(251,8523400185179522089113),(252,123160269168823),(261,106113610784913),(263,13826056343),(266,309519165923789306921090285597),(267,73450766477818469212889133),(269,9224457533571548659885),(271,111225787599529899735916561),(272,33851841631294956146851856),(282,136901748514982),(285,131956832125040),(288,1121528811319910560),(291,1080969475564880016),(292,139104932864221),(295,131957099831405),(296,626465367915641610839782539297),(297,105563586428961),(299,9224218816401206624403),(301,1135012671898730652),(302,1094495670428688586),(308,309519165923789306371334471709),(309,6368958884011645846577117779017768),(310,1080969473349263407),(312,119853948723275),(313,114859759342597481028821024),(317,12987156399570354298912),(320,7708226831593123118503808989888592),(322,777460801270952862130324717608),(323,1126006022265495725),(324,37781330205429361757511722),(326,9298280541963551113388),(331,1139547611231699154),(333,8633895931661332865078),(339,61146921975063847792725458119500890152),(345,76171182131347190804078731),(346,1058466323049865370),(347,1099011914909606109),(349,8966135555948537143477),(351,8523382168583667310797),(352,9187518998432672465041),(354,136905507012789),(358,100617461899411),(365,16242172111),(380,7084112724291506929693),(381,9335151509361906786461),(383,5050921696969258661389631197773978),(385,7362824205291480153206371719323709),(395,14020088509750529499165),(397,297140974715045576724384677928),(398,9187564032777866510481),(405,66496823744058005491163275),(406,106115422879912),(407,1982567),(412,1139547611231699122),(417,8265145765400755634350),(420,264946674421302480245042307086),(423,96722588789153246367678496),(428,1035928531555983534),(429,133605629862103),(431,42041906573280111658934317106854223904),(432,14698537147),(434,73450471757835527735664806),(436,1139544310817661106),(437,309519165923789298674753200160),(443,8080516178031825715357),(450,626472924476808986263375126680),(453,1121523314097250473),(454,16711991449),(462,626473226929701384947792249019),(463,9187564043223428407462),(467,12322906976431257542726),(470,5111761502069503500065468852854816),(474,8228180211410545270950),(476,7933036814230610911367),(483,1121528812796248233),(487,842269349196734603),(492,309519165923766794971811274812),(493,968374537145409671),(494,116562259992721),(496,134704335896755),(498,132505379938449),(499,138553499271261),(501,132506252378321),(502,127005875372207),(503,117657945956491),(506,1080987069898670224),(507,1008923428546789520),(510,120410953375858),(519,69823657423518442399604878),(520,8929210537655454359691),(523,9298244509318174482601),(526,8523382168583599734931),(527,8744265654877335183392),(528,8892371075658583056529),(532,1121528813870252205),(543,6752310067928769839190),(556,1085491220153868441),(564,9187564045425672847533),(566,1085496714558021771),(567,7711459685072970612876),(568,27808651518889292021841934),(570,76473524289237686538436789),(575,594269253753459172555980325003),(576,67103500542408132071235723),(580,8670969634721742692491),(585,9224214307853374431371),(586,29319882544340230889340957),(587,66498631664601462463430801),(588,73148498426729119549341864),(590,123709890977992),(591,1135043461982617789),(593,1139544312226996437),(594,121510733349021),(597,75566497802060897743159435),(598,139103322218696),(600,1126029113486319786),(601,544756488992145071750031548561),(602,1139539912234213546),(604,136902083837985),(605,8228180197664971964550),(606,129207314800841),(607,106113073422369),(617,1121529913449144499),(618,1589821252104175642),(622,9335174031760439386335),(626,1085463728604979342),(630,16980598887),(634,1121520015159558177),(640,8670956116774760267930),(641,67103279127421206809239691),(650,932341341542989970),(651,16644825307),(652,1621361843598065703),(654,41543060644695445726914754148989894811),(660,130305081442477),(662,73450766905738507796660374),(664,7708172341677700124820318760296474),(666,70730351783723065270190218),(668,1058448728716075162),(670,102816619585650),(671,1085496717511073962),(672,8892389111500186714283),(673,869298093920854161),(679,136905372475561),(681,75566350250608711869808815),(685,66800715464475091397607563),(686,9187564043226247192749),(692,9224430495480707129514),(695,9187564032779745624237),(698,76473745663680669208248497),(702,12765583798203610259485),(707,1491059),(708,136905372803174),(709,62266800977620804803100806),(714,136355549462640),(716,139104395559032),(717,118210050842771),(718,571966081251154743316013768764),(719,869295345074708496),(720,15436800153),(723,1121528814138876129),(727,1094498969231794357),(732,1085495065290580110),(733,106114483200145),(738,9298280541963484004524),(743,623997044398305785206686482577),(745,1121524965713928361),(757,14462787848422581518390),(761,9224358427989453955211),(774,9335178535359059812520),(780,1491031),(782,76473745663672971553325268),(783,9187573055923462447249),(784,75566571647587286204948686),(785,9224457507731615899821),(788,70729023460508926341382190),(790,100617126535337),(794,8560329705974331482318),(795,1058442131310518414),(796,213308745809960),(797,14429659251),(798,4206317070394803175430),(799,224853617901608),(800,1121528813870391469),(801,1004405533187612826),(802,3547451),(803,1094477526070419594),(804,1585405613809819680),(805,1982646),(806,15101321294),(807,1099011913835569335),(808,16242188511),(809,1585329197751590944),(810,596757829619378413292138127536),(811,9187564044322335940742),(812,623997044324487282614945054891),(813,14967070816),(814,1884275),(815,8228094636420488282251),(816,8523395675534191108231),(817,1094492919233421465),(818,3186987),(819,1094497319091937461),(820,19647258394225192691089440),(823,3547439),(824,1085496716772614289),(825,75264598429086809742213287),(826,13355929156955920621615),(827,109412398870107956040917039),(828,3383611),(829,1040432131384664178),(830,128105185681579),(832,9187573047676252905653),(833,1058466873409683663),(835,75264598438093461590040754),(838,3547457),(839,3219811),(840,1080959577744744497),(841,1004418178309595250),(842,1058466322848465038),(843,16644841695),(844,123158188458017),(845,58337607560364688375775264),(847,34156139261164601313984526),(849,3514703),(852,1085497268139204788),(853,8458383848191200402402953375744026),(854,571996610354788220889556443309),(855,132503030833168),(856,11585037195888675905562),(857,1099011914909311159),(861,3023201),(862,8191340772507713495179),(864,1418702609883955260),(866,1121529911972421813),(867,963883583311110310),(868,2957607),(869,72543813786647716444897312),(870,1085497266461343889),(871,1094478076094898330),(872,32342381650910976496230442),(875,72846377854976078946623658),(878,37783101309053563100954672),(879,1925302),(880,1085495067773632685),(881,1585335794821455904),(884,11806208973589243494429),(885,132505983885488),(886,106114617442449),(887,1139540462862303419),(889,1085494517749383337),(890,34156139261156903793066016),(894,3383659),(895,1008889889078911009),(896,9335174024610325127337),(898,72845344589573134576918664),(899,30908242657111673064529238687224348704),(901,66496823744058005826723980),(903,9224493566768292053202),(904,16309248215),(908,1080977169931051089),(909,1117015866649149592),(911,594281949282553230761127018528),(912,128657223237738),(914,8191349778607792300230),(918,2031731),(919,7084252354570109820987),(920,67707963330605608711839777),(921,123708011569297),(922,1135030266030686301),(923,1080987069696835665),(924,9187564043225508741272),(925,1121528813870309583),(927,9187573055373639606453),(942,14228791499),(943,8264925050529462878257),(944,14020088508102268911676),(948,16644751542),(949,136354073067610),(950,968391031765778567),(954,999912930488664206),(955,138555109589116),(958,136353804664890),(964,132503030833198),(966,1080987069898653840),(967,8228112648614000984111),(971,75264524651099022461124785),(972,136352328237120),(974,1013431976379031735),(979,279807093454649707523289243680),(980,16712089825),(981,7564079388915934544008),(982,1126003273486229651),(984,15436791990),(986,869295345544511648),(987,16711991521),(988,8634098644228005576842),(992,16242229335),(993,9335174025712856735933),(999,16175046832),(1002,1040449725651345550),(1006,111230473644551600941629537),(1007,136355146809450),(1010,111225787599529898595065903),(1011,9150666051479267893455),(1012,869297544030847121),(1013,999912930287362190),(1014,16644882646),(1015,819738705199718534),(1016,932325396946477190),(1017,783720353071489158),(1018,96768768655499),(1019,1089973376687440038),(1020,14430077081),(1021,3383599),(1022,2892091),(1023,131951059804241),(1024,1094475326778589318),(1025,109412398870107956041179215),(1027,999915679401951374),(1028,126458870366295),(1029,954876934080757899),(1030,76171182131347188388020378),(1031,1121520017172832401),(1033,11806425149669892284448),(1034,1121508467535921286),(1035,16644882614),(1036,9298212957725321977899),(1037,11142887365099632590862),(1038,1094477525801844870),(1041,344407132413716261774459831749243131248792),(1042,19647258443765338347929626),(1043,1139543212648366288),(1044,1121528814205984944),(1045,1040449725315334286),(1046,1044962122311065775),(1047,9335178538109382574258),(1050,1753209),(1051,3514721),(1052,2892097),(1053,1445708812874547232),(1054,29319845686888028321480733),(1056,76170591646365303897948316),(1058,120407060603014),(1059,102814874558598),(1060,3383643),(1061,8855446021077723635744),(1063,309519165923766794971609792538),(1064,9298028310144358809756),(1065,1040449725382910154),(1066,128646820257835),(1067,1040432131049119914),(1068,1089998115900416169),(1070,136355750830259),(1071,136353267761230),(1072,117660630564928),(1073,1753270),(1074,7121253956603356496011),(1075,869290946961080477),(1076,138552827887740),(1077,1040432131183337622),(1078,139103053766856),(1079,3416445),(1080,1094495120403939478),(1081,106114953126063),(1082,12322861933837510909966),(1083,2031830),(1084,2031671),(1085,2031798),(1086,1126006022265520301),(1087,1004406083547447435),(1091,132504104698031),(1092,619037425300760848709645992082),(1093,123158255820847),(1095,16980361435),(1097,3383631),(1098,1982678),(1101,1085494517078286505),(1102,67103057766500568564629638),(1103,1013423729370775712),(1104,103916131229862),(1105,8523265060698026549423),(1107,1044962120432017583),(1108,1040432130981970062),(1109,1134992872366907451),(1110,66196252509633430609363084),(1111,13023883234188380749871),(1112,9150670557827942449320),(1113,1130538209128112274),(1114,869295345141883022),(1115,16242229462),(1117,138553901154419),(1118,16174882992),(1119,72543814318135702379954318),(1120,3481969),(1121,1099011912359174291),(1122,1126029113016426669),(1125,8523395675534191083655),(1126,72544183234991230370684975),(1127,11806208971939372072977),(1128,15101141145),(1129,6494024117452704669832),(1131,9298244509318241452204),(1133,113809252556943),(1135,98967926169768),(1138,50780788071051228687237254),(1139,19647258394225192691040270),(1140,69521425946094037854437510),(1141,8191291231259122057351),(1142,8633913992245169733770),(1143,1094495120404332698),(1144,76169447916702588443394204),(1147,132505379938511),(1148,968388282986668167),(1149,1126029114626760843),(1152,1126029114626662539),(1153,106115422855328),(1154,34156139369243293977493518),(1157,103915594293390),(1159,15772475606),(1160,9335178535359059861685),(1161,896306371543924372040243961903),(1162,32644945066126123295170586),(1163,3416427),(1165,1080963428250927248),(1166,122609976402086),(1167,13577366650333239574576),(1168,1040449725315760270),(1169,968390482010407111),(1170,8191349782456284315798),(1171,1810641),(1172,1085485721589465289),(1173,15101255884),(1174,968389382498336903),(1175,16711950540),(1176,121510196502728),(1177,1094477526070509718),(1178,1094477526070542490),(1179,74962256293718160435437736),(1180,9335178535359059763357),(1181,127005875372078),(1182,3579082717203525926944),(1186,118209782145162),(1187,9224371956382669840538),(1188,1094498968359362743),(1189,123155772473377),(1190,8302034753246612430993),(1191,73450877617735296687448270),(1192,105561505374267),(1194,13356005721448725102666),(1195,1121528813870252208),(1196,71032878404550149321121931),(1197,123709085573273),(1198,1126034609567867050),(1199,16309272763),(1200,1139544862452711644),(1201,1040449725517127830),(1202,67103057766500568564818064),(1203,999913480378343563),(1207,3579028681705518579744),(1208,13577312604388730871887),(1209,61057026490673648194666635),(1210,8966176068551893532811),(1211,75567051303474946289451189),(1212,1585320400450560032),(1214,1035925232752582790),(1215,75566534713553545852207242),(1216,123158255820974),(1219,309517654397557380915957006361),(1220,4787230567801684267853193982386351),(1221,1589839395724034140),(1222,16175145142),(1223,15772475506),(1224,1058459725509836934),(1225,999913480378728583),(1226,8486488679886492393677),(1227,70730683838633239379574991),(1229,1925175),(1230,623996742240588306150480822446),(1231,1035928531555958952),(1232,14161469587),(1233,1121523315976364201),(1234,9224493566767821938869),(1236,1040455772629557383),(1237,1925241),(1238,1139547611231781084),(1241,9224493566766748197045),(1242,1089973376687399081),(1243,75566534695549045162262733),(1244,76171551124784806201295058),(1245,106114617548957),(1246,6752319075129433923726),(1248,75566571647587286204924108),(1249,1085473625149415592),(1250,71032767724081858169102478),(1251,1094495120404078731),(1252,98416425255046),(1253,1121528814205984976),(1256,70730351783723615630491846),(1257,4169432588351288246304),(1258,626473226929687874697927688392),(1259,4612172457219889520669),(1260,309519165813032273038830600224),(1261,128658296430698),(1263,1013431975707648145),(1264,579425760714622238660811366566),(1267,9187577554025263325362),(1272,119857236893723),(1273,8523395679382683172999),(1275,9335178535359059812509),(1276,70730351783723065471516810),(1277,792729752087707782),(1280,1040437629077020841),(1281,13577366650333239771216),(1282,9298280541963685331113),(1283,68626466434509071299208516284623314986),(1285,544757697290793403921059741836),(1287,3579082717203525926941),(1291,9335178530961013219501),(1292,132503232192657),(1293,11806461196059701379097),(1294,1089999768255258822),(1295,1121523315976626377),(1299,127005875314838),(1300,1094475326778867880),(1301,1121516168144322706),(1302,1139514621117661341),(1303,1139547611231781052),(1304,8191322758108935299207),(1306,8523395679382683443335),(1308,4612208489316584226848),(1311,37783396411922745173442592),(1313,8966104026352293486731),(1315,1085468127255666827),(1316,4464548965583463874585),(1318,38884462646547523806025379523173154863),(1320,139104396075209),(1322,63475173277808086433841299),(1323,8892344075504718610592),(1324,8634098642579275219111),(1326,1085491220020125856),(1327,133605092679827),(1328,133603213631654),(1331,1058442681200550027),(1332,16712007797),(1333,105563317608481),(1334,70126220951324129169359015),(1335,9335178535360469369037),(1336,9224457533572756660429),(1337,11585037196439035723823),(1338,16711868620),(1339,1121523315976560841),(1340,1044962122311319758),(1341,16711778457),(1342,1121528814138884321),(1343,1139541013624946888),(1344,11806479192865622130720),(1345,8966117539901095518355),(1346,11806479192865622065184),(1347,139104932921525),(1348,1126034062429536370),(1350,12766200854575686836306),(1351,11142698173774585741350),(1352,139100905865373),(1353,15772401851),(1354,37782510941170765541015584),(1355,842273747646120104),(1358,9335174031210750632136),(1359,1932106369059119136),(1360,5050916748228279694518374927654944),(1362,9335178535360200933549),(1363,123158188392481),(1364,9224439512026951860429),(1365,1139547611231641815),(1366,2974049),(1367,53199119357155448965939336),(1371,8670969634721743102099),(1372,76473745663681218024734920),(1374,8966153550553756844200),(1376,123709890978007),(1377,1044962122311327951),(1379,4169450602747650113553),(1380,75566055066682432951656587),(1381,999913480378474635),(1382,8265010636517455102096),(1383,71032878404550149320876171),(1386,1121523315976298665),(1387,114852565058373787260248124),(1388,14832722120),(1389,9224493566767822184658),(1390,9224493566767822201045),(1391,9298244509318241714379),(1392,619043470225141949867704639634),(1393,8670969628123868012742),(1394,76171514199766512648708300),(1395,139104396075212),(1396,1094477525197996179),(1397,1044962121035997319),(1398,133055538421906),(1399,1040449725315375251),(1400,1117024664487215302),(1401,136905574113449),(1402,34155991763780352463994912),(1403,1094477526070583465),(1405,4503209977636230425253699359350927),(1406,16980361403),(1408,9335137990867651518665),(1409,139101174300832),(1410,9335178538107838890165),(1411,1139548161054703825),(1413,2974031),(1414,8892375600151817486536),(1415,1121528813870399686),(1416,136904298864847),(1417,133606435250377),(1418,36574175444396339576037408),(1421,1135044011537268916),(1422,16309379294),(1423,8670969628123867521163),(1424,5792966772361025167496),(1427,309514329630138468605683433504),(1428,1094503917571096746),(1429,4746633558526102428419796874936458),(1430,14020088505352482938909),(1431,968387729405624455),(1432,309519165923712737481087778833),(1433,986403781008212107),(1434,9224471048768947134642),(1435,37781330205425513064038426),(1436,123709890822301),(1437,11806208973589042167833),(1438,137455262777557),(1440,309514329630138468605683425297),(1441,133606435250389),(1442,72846377854976078946623630),(1443,1085463729074946190),(1444,8191286724913870004363),(1445,119861130453138),(1446,69520134529876093897367686),(1447,1139548159443640499),(1448,9224371956933029609619),(1449,119861130453143),(1450,579423041812259353445935464586),(1451,3579082731498653696032),(1452,111229772407008091563630671),(1453,8302034753246746378385),(1456,8117414157133615882380),(1457,1139548159443607725),(1458,15638102220),(1459,1121529913046163637),(1460,7084391982655930638369),(1461,62871558931738411075223692),(1462,9224218816400804126867),(1463,67707742046248366712750224),(1464,544755278406032920444406988938),(1465,1094498968963309715),(1466,1040448076048335047),(1467,8633913987295756763182),(1468,4543804502870635766708869174296720),(1469,1126024165750882418),(1470,37783396411922745173434400),(1472,96768164479022),(1473,113811198722191),(1474,113809252540462),(1476,9335137990317962666160),(1477,123159665287320),(1478,9298023808193931911324),(1479,15772401883),(1480,69521425950599287017750662),(1481,1094498968963571890),(1482,73450582456316567458594962),(1483,127005875363990),(1485,11806208973588706598929),(1486,67707557569739948162424879),(1487,127007083511974),(1488,1040455773166624934),(1489,9224358438986180673678),(1490,599232500034115663481835536518),(1491,16980533470),(1492,16980467934),(1493,76473782552654218662404242),(1494,8892330559207405863110),(1496,136904768397491),(1498,132504104689837),(1499,1126033512673271955),(1500,12766200854575686836250),(1502,96718677547955175890878481),(1503,1121528813870399654),(1505,126458200121478),(1506,1884342),(1507,1126029114627170474),(1508,85768417058849),(1510,113259361722383),(1511,126458871160879),(1513,127005875159086),(1515,8855446074954062037024),(1516,1884247),(1517,1884374),(1518,1753191),(1519,1884215),(1520,138553095626845),(1521,1914091971288039472),(1524,1058442130840731787),(1526,9224218816400871252138),(1527,9224218816400871252141),(1528,14161641672),(1529,824256600088977543),(1531,70729798237272470224715911),(1532,8523413693231168536710),(1533,1094503917571063974),(1534,1094503917638443174),(1535,6862977020473640075402),(1536,128105386942614),(1537,8929206034605582499975),(1538,1040455772629491847),(1539,12322906976431257542670),(1540,601708380518645410685210747014),(1541,126456320155706),(1543,71032730812578761746538634),(1545,14967038048),(1547,788210208870621318),(1548,96217066512527),(1549,1139547610761887858),(1550,1932112966128500765),(1551,130304208887976),(1552,100617126535334),(1554,132503232192687),(1556,1062978720112394410),(1557,1121530463741853863),(1561,1067480117562171565),(1562,12987016787981905813536),(1565,8191291231262612177035),(1566,139101174456496),(1567,1982551),(1568,9224466535823470682259),(1569,8744810635517526139046),(1571,981899631557959818),(1573,12282093703),(1574,309519165923789313519502458912),(1576,9187577558970112794774),(1578,106113677393936),(1579,96768432914478),(1580,16309272795),(1581,14429896857),(1582,14966972506),(1583,1135009371148263485),(1584,138548934877277),(1585,824254950284607626),(1586,136904768463029),(1589,100617462005907),(1590,1121523862846480534),(1591,1053967119656853683),(1592,76171551088751611135492266),(1593,127005875298350),(1594,79172421034033),(1595,13355924648408021327914),(1596,96768433111086),(1597,981870491076845706),(1598,1058442681200779430),(1600,118209782366361),(1602,9335178533709792256157),(1604,9335119977016817238189),(1605,123709890945181),(1609,7121294495598079500455),(1610,9187564043226314358990),(1613,75565907420664551783612572),(1614,102816485367922),(1618,8191345281055143190685),(1619,932356183070392406),(1621,100617059377302),(1622,1126034061355532402),(1625,846779546565165170),(1627,133603213631623),(1628,842273747176325270),(1633,193529079627808),(1635,1044962121572728967),(1637,83567246057489),(1638,16711868512),(1640,1121520012408012934),(1648,76171551088751611135533226),(1649,131951059410991),(1650,118209782366355),(1651,127005875388591),(1655,2031719),(1656,1884281),(1658,1753203),(1664,16309346410),(1665,15503081578),(1667,139104932995265),(1668,139104933011688),(1669,85768014356507),(1675,11806425149670160719904),(1678,1837537373954220104),(1680,100616455266439),(1681,127005875183751),(1682,837770148085809267),(1683,106390084321065885076029457),(1684,932341891634380939),(1685,70729798237268071574225031),(1686,136905574195431),(1687,9224457533571481575594),(1689,954875281457422473),(1690,75566829861467523177136274),(1691,1035927981732978822),(1692,136905372737745),(1693,1085473625216540847),(1695,9224385467731911786650),(1696,9187564039927511089312),(1697,8117526762517664342156),(1698,1139547611231649980),(1701,136904298963101),(1702,9187491980683265704093),(1705,73450914551752541345202310),(1706,1085497266528444561),(1707,1126029113016328365),(1708,76171514204273412018692263),(1709,8633913992795529773222),(1710,100615582834826),(1711,1139547611231387805),(1712,131957033582760),(1714,13577348635934797013040),(1715,133603213631638),(1717,102816619348082),(1720,19647258389718843613388814),(1721,1121528812326486185),(1727,1121528813870096557),(1728,1121528812594897041),(1729,932341341542989959),(1731,14967070798),(1735,9187577550176570228888),(1736,1121528812259319953),(1738,842269349196734606),(1740,824254950418817166),(1743,8228094636421025251474),(1744,76473782548146221928120477),(1746,139104933027954),(1748,23878683284360327426474001),(1749,1139547609755246745),(1751,1982694),(1753,279807093454708262015361998880),(1755,37783396411922745173213213),(1760,1121529914053157045),(1764,119857237680263),(1767,119859250946183),(1768,62870046285209169762017416),(1769,6678442016945168629896),(1770,2031846),(1772,2031851),(1775,41875144472763757057525538908229812372),(1778,9187573055923462439080),(1779,8855491099955487432747)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2521952 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24157cce5116d 0x3a407581f31ab2 0x604066803300c6 0xaba0f9c10b02b2) (w 0x7cc58e80eb1ab2 0xcc03180e902b2 0x604004810b019a 0x30aa074c10b02b2)) (q (w 0xcc3a7410b87c2 0xc942548acc82b3 0x1144255887301b6 0x180c2038add1722) (w 0x33401183a50e7e 0x13cc07480030066 0x1d4c27d83a683e7 0x224c4608b1d0fba))) (q (q (w 0x136435a86b9065e 0x8c1d28be10e9a 0x7cc3a542af81d6 0x1d0419785e5163a) (w 0x1d441578751010e 0x8c1d281590e32 0x167a0acc03303f2 0x56406680a5010a)) (q (w 0x5d4117832c814b 0x5640668235014a 0x7ce13e8864814b 0x3a40378c2b02ea) (w 0x564066822f061e 0x7f40d882fc855f 0xc540a682af1142 0x3ac117806f061e)))) (q (q (q (w 0x7f6052815901d2 0x2140668c550279 0x59c09d88f0855f 0xabc0c5897d02d2) (w 0x2940fe8741010e 0x3a400180eb02b2 0x7ec0ce81f2814b 0x4ee0018c2b12fa)) (q (w 0x17940a084550f5d 0x21cc3a080870f8e 0xc5409d813d0f6a 0x33405281310622) (w 0x1fda052c0e90066 0x246c52681f9163a 0x8d401183a5040e 0x1f4415787cb019a))) (q (q (w 0xcc0758741010e 0x5940fc8b1c8277 0x4ec3af8a4d061e 0x21c3e587d1055e) (w 0xcc01183a50e82 0x21e066823501d6 0xec1d1848b0d95 0x14ec2a28be9102a)) (q (w 0x83c288850f09ee 0xc441fa85f70262 0x228c11788b31452 0x280431982070446) (w 0xa54043806307da 0x8c1d2828f046a 0x1c0018033019a 0x2602031c0a501d2))))) (q (q (q (q (w 0xcc05280630306 0xcc64988868067 0x18e4c080cd046a 0x2872043cd7f0b89) (w 0xd643cb8dc1041e 0x33401183a50522 0xcc11b823d02da 0x8dc11e8a28814b)) (q (w 0xe340ae40e98066 0x242c0f18591011a 0xfb418a88871376 0x33444587410462) (w 0x10fc3a040eb8066 0x1f0209dc2911116 0x119c1918577163a 0x2342c8813b085e))) (q (q (w 0x1494077815d00de 0xbf469d8c650522 0x221c1f68d0703f2 0x222c3a08231062a) (w 0x3ac01980cd00c6 0xba42c5816c8277 0xe94625813b0326 0x222c3a088870046)) (q (w 0x27209dc0eb0066 0xfbc01f8a7507d2 0x71c58e8dae807f 0x3bc018815d007e) (w 0x5b469d82e90522 0x80c10088b50302 0x221c0fc80eb0276 0x1d04118831507da)))) (q (q (q (w 0x33401980631116 0x78c27385908063 0x221c0188d3b02da 0xfe0198231062a) (w 0x1c01f8cd10521 0xe94399858b00fe 0x33462580310046 0xcc12080cc8047)) (q (w 0x1e5c53e80a4807f 0xcc1188031019a 0x34b43ce88b680c7 0x18c074827909c6) (w 0x33411b823d02da 0x18e0198031007e 0x7540198023168d 0x55a04ec063061e))) (q (q (w 0x3340198d07176a 0x3343db8030814b 0x9d405282fd1afe 0xfc0a880331a0e) (w 0x334031830f0062 0xcc2738592814b 0x3a60318031007e 0x139c0038541038d)) (q (w 0x8c10084e319a2 0x3a42938657065a 0x18c018803f0066 0x294148828f003e) (w 0x2744cf4023819a 0x294043802302ce 0xcc6838063061e 0x34e42c84023819a)))))) (q (q (q (q (q (w 0x1c0a018c1e303b6 0x19e4342875b177a 0x49c07a87450556 0x1bfc4cf824d02c2) (w 0x1d040118039002a 0x33c1f283250dd6 0x22cc2e08633002a 0x76c2c881e10586)) (q (w 0x984018825b03c6 0x59c4cf816b0932 0xd0a019c0231afe 0x18c42d68b3d0862) (w 0xaa40f583a8807f 0x1a343228893150a 0x1e8c26d86bf0d6a 0x17943ed87c70f06))) (q (q (w 0x12c23d8c4680c7 0x1d2c0318131024e 0xebc3ae8447084e 0xfc2798c2906c6) (w 0x1d0401183c30072 0x18e1c78380807f 0x49c08b804300a9 0xc9453d83f3084e)) (q (w 0xfa449381e103b6 0x2a9c0f181db0d9a 0x1b8a02ac0230262 0x1e4c3ca8779115e) (w 0x1c4a043c79b0f22 0x1a1426d83090422 0x27633f8679106e 0x1c5c3e48b410f7d)))) (q (q (q (w 0x24f2052ca730fc2 0x1c243bf8211091a 0x27405287810f16 0x36042238bda813b) (w 0x180c02a8087013a 0x249c01f8633163a 0x9340f081d50586 0x78c0ed85910786)) (q (w 0x1d04130803104b6 0x59c4cf816b0932 0x149401980231afe 0x35fc55e8dae8063) (w 0x163a018c03102ce 0xc601881e303b6 0xb9424c87cf1359 0x76c0b3816b0062))) (q (q (w 0x2f6a018c1e31afe 0x30a427985ad0862 0x17d40ea8d7f0eba 0x76c2c886330b1e) (w 0x1bc400403383c6 0xcc20d83f70b62 0x164431984e10762 0x78c0ed858f0bea)) (q (w 0x35fc5c88bda8067 0x76c0ea81ff0302 0xa2c13085a91706 0x180430184f30d0e) (w 0x163c6bf80330c62 0x7545a381ff0302 0xc60ed81e30062 0x1cd43a288ab02e1))))) (q (q (q (q (w 0x10bc3c784c5099a 0x1c0a019c4c90046 0xf2c2ab87411aaa 0x11c44eb81710786) (w 0x1d146858367059e 0x1d3c3a9875b0e52 0xfe39a87490e9a 0x15f442486b51985)) (q (w 0x123c3a4875306ce 0x1563a6874f0e52 0x1d544b885111a11 0x35142ab81e30122) (w 0x21e35c88c1135a 0x3d443d81a71269 0x1c7c1b3809d8a6e 0x1d4400b8d011772))) (q (q (w 0x123c3a4884b0a26 0x21243a6874f0e52 0x2963aa87590dfa 0x17743a380230e85) (w 0x33631582c31436 0x2ee41b3809d0e89 0x2942af875300aa 0x21c3ac80cd0aae)) (q (w 0x1ad434688490dfa 0x123c3a48cc30d7e 0x1563a6874f0e52 0x21ec0118db70e8d) (w 0x1d12043c48f0eb2 0x16dc05f84310c9e 0x123c31886e31472 0x13243a684c50e9e)))) (q (q (q (w 0x1ca4011874705aa 0x18c41ad80550eb6 0x13143a784cd026e 0x1d1a04ec71d0992) (w 0xc5c2ab824f0d52 0x1d143628a690c22 0x2d64546857d07f6 0x2124460886f06ce)) (q (w 0x1ad435c86b70ea6 0x21c04e86e30dbe 0x4dc24780550eb6 0x1c743a6874f0e52) (w 0x132426686310e92 0x154202ac35b098a 0x11b41138591188e 0xc92043c5630366))) (q (q (w 0x1fd42b5881d06d2 0x4cc19b83411886 0x8b444d81790b1e 0xacc607409d8a3e) (w 0x2fe2bc89c0814b 0x3364808ce10401 0x18842c8867d0b19 0x152074cbc70ac2)) (q (w 0x4a406140eb802a 0x34dc5f640ef8262 0x4ee0dd86310cbe 0x45c089803d025d) (w 0x44e6ef8128807b 0x2bc209ec6311679 0x1bba0a8c325066e 0x1d1a0acc2e51912))))))) (q (q (q (q (q (q (w 0x1d343a2875b164e 0x5c626280ea82bb 0x5420c9caa50c49 0x5c20a8c56d0ae2) (w 0xbd40ea81db10ae 0x18c42df81510c56 0x110414a415186b6 0x1c3c28241718a1e)) (q (w 0x5c20ddc631086e 0x17540a8816d02fa 0x10c42d6813d0376 0x16fc43d41518c62) (w 0x18c421885ad02a2 0x5c6096805482a3 0x26e20e3c1310759 0x18c421881510376))) (q (q (w 0x7944e04151827a 0x6cc0c641bb80be 0xe542a541e582da 0x5b20f5c6310742) (w 0x244ce81b7023e 0xacc12f86b30152 0x7ac47d8170823f 0xd6c05f81c305ee)) (q (w 0x131400a80cf0046 0x1b7c3188c41023e 0x1324266813d02a2 0x75c08b8170817f) (w 0xd6c05f81d50372 0x47c2628015019e 0x54436f86311882 0x2fe26684c9027a)))) (q (q (q (w 0x23ec02081e302e1 0x31c405485550a9a 0x133400a80cf017e 0x131409e835b0992) (w 0x2fe36f86311882 0xbda08fc8fb022d 0x6ec09640f781ee 0x33c02a811302c2)) (q (w 0x47c09e835b098a 0x29407b86311882 0x8c05f84cd0992 0x33405440a58dbe) (w 0x36c655816d0366 0x18c436f80bf014a 0x29d2052c4c9099a 0x1334052863101d2))) (q (q (w 0x10c44dc40a58992 0x296318813d014a 0x2814054c19d1239 0x3360ce8294817f) (w 0x10f40668c0111ad 0x59c31880bf1372 0x4c401e80ee817f 0x133417b83ad007b)) (q (w 0x1d0400a835b0992 0x2522074c023098a 0x5406780e9006e 0x18c462084c502ea) (w 0x4f405280bf02ce 0x2fe1b28948806f 0x44a01bc0371239 0x44c01940e9838e))))) (q (q (q (q (w 0x8c1ad84c502c2 0x3be1d687408067 0x3de26284c9099a 0x57208fc043022d) (w 0x8943a78aa70e32 0x8146c080ee82e3 0x45c024811f02c2 0x8c01e812d025e)) (q (w 0x58408b8b70807b 0x16602e805900c2 0x7540ff80bd0e81 0xf4161803103b6) (w 0xd6c26284cd00b2 0x2fc01184c9014a 0xdc0b68c41019e 0x10f44dc85ad0b6e))) (q (q (w 0xa5406d8631027a 0x23b40d882048063 0x36c0188054807b 0x10f42da4031852a) (w 0x1752030c6310516 0x16b205ec13d08aa 0x18c402a80bd0862 0x2fe0a885a0817b)) (q (w 0x4bc089811f1215 0x4b40d8811681df 0x164112890b0402 0x6040778161182e) (w 0x3a2077c02300b2 0x62c6e780331b02 0x13340b680ef0e82 0x2940a8835b0992)))) (q (q (q (w 0xc401b8023098a 0x4f405f80cf017a 0xeb2019c6311882 0x4b40ed81e31162) (w 0x3bc3a0818b1b9e 0x29ac0b6802300b2 0x2fc06780330e9e 0xd6c26284cd017a)) (q (w 0x13240528151027a 0xdc01186311882 0xc40308d670062 0xce2dd80548063) (w 0x2f1201bc0470711 0x502018c03102a2 0x5446ea4059802a 0x4c409581f080c3))) (q (q (w 0xc42188296814b 0x2f631888888063 0x4ea018c03100c1 0x4ba030c1111b92) (w 0x255205fc0cf02c2 0x12341b3859d0606 0x1dac3bb885f0fbe 0x1362074c7990b2a)) (q (w 0x3be1b383e709aa 0x1d243a98aa70e9a 0x5b4112874f0e32 0xc8c22a80be8277) (w 0x355c030804b0706 0x8940ee813b09e2 0x13345f782870c46 0x98c0b684c50992)))))) (q (q (q (q (q (w 0xc42d1860d04be 0x18c415e80f506b6 0x19c405f406190ba 0xe3c29583951936) (w 0x29d422384510ad2 0x131426486310bee 0x98c0b684f1179e 0x1d04262801510ba)) (q (w 0xd6c01885a300c2 0x1d340778d008277 0x5043a787190e92 0x3bc01983ac81df) (w 0xce26684c9098a 0xcc09887e914d5 0x133426484c501de 0x13cc69684c50e9e))) (q (q (w 0x18400a87410276 0x131415e80f510ba 0xc42d1860d02da 0x21ea019c63106b6) (w 0x2ab461a40619052 0x34041f3875518ee 0x132426687490e9a 0x1fa40a040ef898a)) (q (w 0x1314077813114d6 0x13cc00a80610e9e 0x6dc0d781d911be 0x13ac2628033034e) (w 0x168c306825f02da 0xce318835b0062 0x1fe2030c0e90e9d 0xf3c1fa80e98746)))) (q (q (q (w 0x7fc01b801b0012 0x133402a80151216 0x7845c682b104c6 0x168c30684c903c6) (w 0xb64171863106b6 0xc4262816d0066 0x163c36b80ea806f 0xac427980370b22)) (q (w 0x168c30681e3171a 0xb64171863106b6 0x1314018816d0066 0x13c40f280ea806f) (w 0xb641718b8d006e 0x168c12f860d0066 0x5b41ad84c50c62 0x115402a40338062))) (q (q (w 0xc8c2d885d5006f 0x12c00483830816 0xae417188c51b92 0x13242668631036e) (w 0xcc321835b02b2 0x237c37040ef82da 0x10a430f82b907ee 0x4ee3188d7f0a36)) (q (w 0xb8c15c81af01ed 0x1334318813b006e 0x5b40198159098a 0xc407784f306b6) (w 0x5b4019863110fa 0x540398d94806f 0x240c5b48a6b154e 0x21ea07bc6430262))))) (q (q (q (q (w 0xcc26280f7006e 0xde262874f02da 0x72c423851d01d5 0x190c2628631006e) (w 0x13cc0b680330992 0x152019c03101de 0x3ae011803798b6 0x31dc034c1a700d1)) (q (w 0x1ad444986fd10ea 0x1c0c1b383cb09b2 0x1d243a68d0107ce 0x3ac176854301df) (w 0x131426484cd09e6 0xc40b6822309d6 0x3de27881e481d7 0x88c07b80eb0e9d))) (q (q (w 0x8c018816d098a 0x6a463b874881d7 0x1b4c41b86488277 0x1d143a9874f0276) (w 0x2f1209dc4eb0e9a 0x1d0409d84f10046 0x131426484cd01d6 0x162075c0330062)) (q (w 0x16609885bb10ce 0x131402c803310a1 0x1660b680eb0262 0x16417785290c55) (w 0x1660b6835b0c62 0x3ae6a281e31359 0x7fc27f858f0e3d 0xbd40ea81e303e2)))) (q (q (q (w 0x15c43fc413b89e6 0x1334318813b0c56 0x1324262801500b2 0xd6c018816d0066) (w 0x5b41ad863116c6 0x81c11381708277 0x3be077874e827b 0x1745b089fb0255)) (q (w 0x187c43d4151828e 0x3bc03381510e3e 0x56609e84f309d6 0x2a9c0f8806702a1) (w 0x4f4279835b02b2 0xcc02c80150276 0x1324262803102da 0x11540304151899a))) (q (q (w 0x78c0ff84ff0b1e 0x4ec09e815103aa 0x13ac26484cd09e6 0x164019803102da) (w 0x2f12030c4c5002a 0xc4030813b89e2 0x54609e816c80c3 0x3dc0acc0ef09e5)) (q (w 0x5460a084eb02a2 0x5660a084eb02b1 0x99405f842d1669 0x91c01f8b61025e) (w 0x13c40ac81dd03b6 0x5443a08bcd178a 0xd6c26484cd0c62 0x584019803102da)))))))) (q (q (q (q (q (q (q (w 0x2fe262805900c2 0x1d1c38e8299130d 0x1d0c3ad83e70e8a 0x13142ab81518e9e) (w 0x132403080590066 0x240468b6082b3 0x1b5c5a287f503aa 0x163c2c8805d09fe)) (q (w 0x8942798067007e 0x1d6c1278150807f 0x14cc58583a8811b 0x56401f808c82a3) (w 0x164019835b098a 0x5b411280f700c2 0x13342648031017e 0x13fc2dc808c807f))) (q (q (w 0x131401f80650406 0x13cc019806100b2 0x2fc0b6822501ee 0x2f1201fc0310992) (w 0x21ec07e87550c3e 0x1d0c1f387470e3a 0xfc3a0874f0e92 0x5b426484cd017e)) (q (w 0xfe262805900c2 0xd6c01f80eb10f5 0x30cc50b403f82da 0x1d02030c63107da) (w 0x1840d28755162a 0x1543ac8dd5190a 0x3ac34c86310e8e 0x1334262835b0e9e)))) (q (q (q (w 0x34040d48c7680c3 0x2fe3a4874d0e8a 0x16f41b1841916ad 0x18fc0d386e71852) (w 0x65c0ae40f7850a 0x185430b855701ee 0x19144378a8104e6 0x136435f86b70d1a)) (q (w 0x1d1c3ad82c90e9a 0x19c438140f78e8a 0x3dc1e181a50796 0x1d1c38e82c91492) (w 0x1d3c3ad83e70e8a 0x13342cb84f30e92 0x18426286990392 0x2a843ac40f78992))) (q (q (w 0xb242ce8a490eaa 0x1d143a3871d1a02 0x1d343a7875b07ce 0x3dc07ec6990e92) (w 0x131426484cd00c2 0x1cc05280ee80c3 0x7fc00481d703aa 0x47c312813d0fea)) (q (w 0x21ac01e85a304c2 0x18c42788c330306 0x13ac1ad84c9099a 0xf606d84c5002a) (w 0xfc03082611901 0xc40b6803300b2 0x3be1128a6680e7 0x1d1c07bcc750ea9))))) (q (q (q (q (w 0x1c640acc15d027b 0xf42798087154e 0x16401f8061002a 0xc40b684c50066) (w 0x21e31884cd0992 0x8940778c6303fd 0x6cc130874f010e 0x131400a803d09e6)) (q (w 0xfc0b6805900c2 0x1d3a0b8c0330062 0x1cc00480ef010e 0x131400a817107b6) (w 0xfc030803d09e6 0xc40b6803300b2 0x64c2d18290807b 0xfc03080db007a))) (q (q (w 0x18c40b6803300b2 0x5da019c03106b6 0x114453f403d8456 0xc201fc9ad088e) (w 0xd6c01f40598276 0xa3c0d184d2807f 0x3752030c1750c5a 0x184039c03109e2)) (q (w 0x186018803300b2 0x1cc02c80a9078d 0xfc6ea40738066 0xa42043c03109e2) (w 0x84c0ae825f0872 0x13343a781a50eaa 0x21c26280390992 0x1d0434c807300b2)))) (q (q (q (w 0xe62628061002a 0xc401c8a2709e5 0x1b5202cc4390066 0x2fc0d4821303de) (w 0x13ac68087550e8a 0x16426286990e86 0x132401c803109e6 0xe2a030c747099a)) (q (w 0x21e43d8073886e 0x13cc01980610e82 0x18602c80310072 0x131403080870029) (w 0xc401c84f30066 0x57c068406180b2 0x1cc02c887a810f 0xc401c84f30066))) (q (q (w 0xa6417381e680e7 0x1d0c02a871d075a 0x133431883c90426 0x131434c874f0e8e) (w 0x18401c87550992 0x16403980150e82 0x1862668749098a 0xb9c4fb85a30389)) (q (w 0x8fc00040738c62 0x464039813307ce 0x1d343a78d0100aa 0x1a640b3835b0992) (w 0x13cc030809d002a 0x131401980390062 0x4e443d4001854a 0x3f402c803300c2)))))) (q (q (q (q (q (w 0x5426484cd0002 0x13cc030809d098a 0x1d2401980390062 0x8c43d4001899a) (w 0xe600080330a9e 0xc3c0a481671081 0x131401980150452 0x29644f040598002)) (q (w 0x205a030c16709e6 0x30f403084f1007e 0x131400a822900b2 0x401180310066) (w 0xfe17880548067 0xfc0118d4510f5 0xce019800106b6 0x34043aa859d0eb5))) (q (q (w 0xfe3a4874d0e9e 0x1bc426c81310501 0x1b4c37e88370db6 0x1d543ad83e71006) (w 0x1d343a78d01034a 0x132426684f30e92 0xcc01c800109d6 0x1b7a018c4c50062)) (q (w 0xc400080338046 0x18c4488875a8003 0x1d6a018c00106b6 0xc600080310b8e) (w 0x1a6c0a6898d0489 0x5ac0b483e700aa 0xc3c16285110c1e 0x10c433383110262)))) (q (q (q (w 0x1314609803110f6 0xc662d80010992 0x16c201cc43901e5 0xe413f82770862) (w 0x2ea01cc0010c62 0x171c49c405581aa 0x263436f808c80b3 0x96443d84550bee)) (q (w 0xc426284c904f2 0xd6c000803700b2 0x2a8401f40738c62 0x21ec16485e70ea2) (w 0xf9c3ad87430e8a 0x1b4436f8752807f 0x2d9c36284eb07f6 0xb7c15c81a710f6))) (q (q (w 0x1d343a383e7007e 0x132426686310e92 0x1640188c13098a 0x18c41ad8001006e) (w 0x34cc01c403f80e6 0x16c409785c900be 0x2a9c09880730cce 0xc401f86990192)) (q (w 0xd6c0008037098a 0x3752018c4310c62 0x10f4148403781fa 0xe6000803104aa) (w 0x171c52f8d9f006d 0xe433385b11366 0xc401182550cc6 0x133426484c50002))))) (q (q (q (q (w 0x6fc28a40018c62 0x339c0c180d31392 0x307c2aa4031972e 0xdec56440378a96) (w 0x108c4938b0c8073 0x1ce1bf8a42807f 0x25da046c22d1ae5 0xdcc53a409d8b86)) (q (w 0x2d3c5f885b08153 0x11fa05dc16d0b8e 0xf1468e40bf837e 0x1d62068c4d709b6) (w 0x24a2077c71d0546 0x3ce19888f71876 0x2b6208cc1350ead 0x131c0fa815508be))) (q (q (w 0x23046b283048267 0x4d637d86f70d1a 0x35c209cc9df1255 0x1d043818aa70352) (w 0x1d1c0328b8311b6 0x4fc227871c8277 0x6a4108813b11ce 0x2e0c46d87410e06)) (q (w 0x1f5409dc30100ca 0x11146ea8d01011e 0x1d140118747089a 0x375209fc00112be) (w 0x5c600b815d889a 0x1d1c3a28c5f0275 0x4011895f14be 0x113443d413b8ea6)))) (q (q (q (w 0x2ce425681710276 0xefa0b8c49d001e 0x11346ea833b124e 0x112c0b841758002) (w 0x2b04007417182ea 0x97c17f417182e2 0x213c3a283fb01ea 0x156416a89d707b2)) (q (w 0x1d343ad872906ce 0x122c24e84ad1672 0x340422e80230e8e 0x4ce09980c282eb) (w 0x233417c87410172 0x2ce43a6875b0e52 0x257c22e849d095a 0x1d1c0ba87490c9a))) (q (q (w 0x218c43b80170046 0x1d540b8874b17b6 0x2e628d803e802f 0x30920b8c7a9002e) (w 0x5d61f68ce704aa 0x1d5c43b813f001d 0x1d1c16a81710e5a 0x12b43ad849d0046)) (q (w 0xfa09fcb390e52 0x192c09f8017131a 0x37543db813f827e 0xd243a6413f827e) (w 0x28bc3ab41718ea6 0x11d407f82b882ef 0x3fe31882e104b2 0x62e262824910ed))))))) (q (q (q (q (q (q (w 0x2f631887ad0179 0x22820c9c02310c5 0x1c040b685af0ce6 0x218c43b8d4501d6) (w 0x13140c5889517b6 0x2d405681268317 0xe7427940ad84ce 0x16fc30e8d0909ba)) (q (w 0x62c31884c3098a 0x2d634b84570ca2 0x84c2c0418b8c66 0x140008c088367) (w 0x20a41cc8956836f 0x1d4c01987468373 0x126c1e886dd107a 0x338c3ad8755059e))) (q (q (w 0x2163a78729010a 0x6ee13080af10d5 0x7162788601176d 0xa220e3c4171385) (w 0x117c24e41d58352 0x2d0c589832483af 0x786011874683b3 0x8d41478d8f1755)) (q (w 0x796011869883c7 0x79e27b89a9116d 0x132c0f5c95f1129 0x7ce0118aa683df) (w 0x79a0facccb0e05 0x2b8445b41e79266 0x140f381870f72 0x7ac31881ef0006)))) (q (q (q (w 0x79c00f823483cf 0x26a465b84f6803f 0xb6a00fc01f0fda 0x7c0c3833f17f6) (w 0x32dc45b401f83d6 0x2ffc0b6401f803e 0x1ec0c08003003e 0x317c49e874e83cf)) (q (w 0x2bac5ed41eb8e6a 0x60410181e70346 0x2ec414741e780f6 0x4920f7c18103ce) (w 0x3582049c0970126 0x24c1dd85491352 0x80c6c180230496 0x624450816900f6))) (q (q (w 0x24e0c0828f04ee 0x24c2728d8f16f1 0x9e44508bff0046 0x1a546e7828f04ee) (w 0x1ec0c088ed0312 0x7ac00f800303ce 0x80c10381e103de 0x23b40c4869503ca)) (q (w 0x1ec0018181003e 0x24c2fd81e28127 0x79c147825504f2 0x7c03d88ed000a) (w 0x60469080030302 0x25e1c889928127 0x25a0c4c36f12fd 0x61c5ed4097872e))))) (q (q (q (q (w 0x146c57541e39a42 0xe1c191834283cf 0xf0c46583bb0996 0x14845fd851113a6) (w 0x84c0c3833f15d6 0x24c3a0800303c2 0x79c3aa41eb89a2 0x7e62658c5883df)) (q (w 0x5ac05641fb912a 0x12c41cd82930386 0x1134192845502c2 0x129434181fb07fe) (w 0x1d403d8019021e 0x140430383610106 0xc0fc84f70d2a 0x26a419f81870046))) (q (q (w 0x300a041caeb0a42 0x61c00189450a5a 0xfe403a83c0815b 0x119c191838713a2) (w 0x148419f800303c6 0x79c04180ad15d6 0x1bf44aa875283f3 0x239c0f786851032)) (q (w 0x3ac09682c30612 0x9540b680cf0d22 0x148c62882930e82 0x373c0f089a909d6) (w 0x115c04180ad003e 0x227c0ad8131012e 0x118400281e70046 0x232c03286610bea)))) (q (q (q (w 0x2c444c9839506c6 0x61c5fd81f9125e 0x232c00c8aeb067e 0x61c5fd81f91622) (w 0x7ac0f74097867e 0x2b42638d2303ca 0x4b604b8c4b0106 0x1f2c5ce89d90fa1)) (q (w 0xeec1e1812d0f02 0x1d044118323070e 0x34ac62581e508ce 0x148404b84c71a46) (w 0x78400f8aeb0a22 0xc0f38083015a 0x30fc19f818717f6 0x20e04180ad0e96))) (q (q (w 0x20c3a8409797b6 0x4b62268096815b 0x4ea0adc01911d5 0x1a046e780cf024e) (w 0x2bb427989ad12be 0xdb45718393072a 0x1154228893102c2 0x2cbc47c899314ea)) (q (w 0x37c19e892d0eda 0x8c0028097099a 0x29d204bc12d0106 0x1f6a067c09707aa) (w 0x17dc5de8585135a 0x17942e087151b1e 0x1afc3468c0b187e 0x79447b880909b6)))))) (q (q (q (q (q (w 0x1d2c04981e30e82 0xf8c067801f03c2 0x4b404180970786 0x7c266895e812f) (w 0xb1c6af8728819f 0xc24161874502b2 0x8c26d86bf0d1a 0x101c0f480970d22)) (q (w 0x33c3a580df125a 0x1ffc056832f0bca 0x37c59740ad812e 0xa540858290819f) (w 0x25c04180df125a 0x7a041c08317b6 0x2b403a8083019e 0x9404a83be8107))) (q (q (w 0x133406f833d117e 0x1ec0c082030126 0x1d3a03dc097025a 0x1ec3a0812d0106) (w 0x11540f1407b83c2 0x1ee096807b03ca 0x1fe41ee87ab0771 0x1db4098802700ea)) (q (w 0x108c24b408381ae 0x76c04d83dd0196 0x1192049caaf00ba 0xa401280cb066a) (w 0x374c049816d02f6 0x1d4013808303e2 0x1ec011813103e6 0xc5fb402581ae)))) (q (q (q (w 0x1d610989d28053 0x792041c0df1259 0x2cc6b34025804a 0x24e12f89491a6a) (w 0x2561be8acb0aa1 0x25e05980af0569 0x2b600180791699 0xdc402b8acb009d)) (q (w 0x13a202bc07112ce 0x1f0c2fb40af92b6 0x42e41c8a80819f 0x29d2096c44d0e6d) (w 0x1c4407e413b8372 0x178c3ab85e90e96 0xb140e340fd854a 0x115422684f101fa))) (q (q (w 0x146c01f8ab90e76 0x1d5c09d8451088e 0x3f62f4874b0bc6 0x146c07e8a6d0a0d) (w 0xa0c2f4874b0276 0x8b41138de481fb 0x17a43a5813b01fa 0xc9207ec5e30eae)) (q (w 0x2c4c56c413b8eea 0xcec00083b7132e 0x71e493817b801e 0x2f7c2ee80fd0eb1) (w 0x78e3008d2e81fb 0x86c2c889890385 0x18040f1836f0ac2 0xcec09d41c387aa))))) (q (q (q (q (w 0x78e12a8d348277 0x25720f2c4c30029 0x2c120dec1bd0c12 0x13429a41e78c62) (w 0x1344fc41eb8782 0x19620f7c34711d2 0x25c00441f38a36 0x24ac1e98ae2812f)) (q (w 0x3ce19080f283f3 0x15fa0fec1830469 0x1a2430988c10bde 0x1c8a09ac309026a) (w 0x2e4c3ab40ed81da 0x12bc1f58d4c8403 0x86e3028756840b 0x1d5a114c4a11a7d))) (q (q (w 0x15d43ab422f974e 0x8de41787568463 0x1d5a11ecae90ead 0x113c43b41b7836e) (w 0x9060f880c30972 0x916468813f02a9 0x1d6a123c1e110c1 0x1ca43a5874d05f2)) (q (w 0x96604687408493 0x12fa12dc00110c5 0x5434c84d1002a 0x6b4553425f89a2) (w 0x2f6c67383ed04aa 0x1344000819304b6 0x9540d6425b84be 0x133a12fcce707da)))) (q (q (q (w 0x1d6a131c01500ee 0x76c5054265849e 0x89c63e41dd83ba 0x9de037897284e7) (w 0xdec26584a50901 0x1804278809c84f3 0x99e2cb8266813b 0x1d5a142c6030ead)) (q (w 0x170c3ab425584aa 0xa262e38756850f 0x1d5a145c5b30ead 0x13c43ab42998c02) (w 0xabe2cb85d08547 0x13da158c81d0ead 0x168c3ab42b38b2e 0xb5e2d58756858b))) (q (q (w 0x1d5a16cc5970825 0x10043ab42db8bf2 0xb86201875685bb 0x1052172c4050ead) (w 0x10343ab42e98b2e 0xbb6205875685d7 0x1d5a177c5a50ead 0x9843ab42f18b82)) (q (w 0xbe6477875684c3 0x1d5a17ec9750ead 0x26cc3ab42ff92c2 0xc0e25187568603) (w 0x1d5a182caab0ead 0x2a0c3ab430d967a 0xc465ca8756861f 0x1d5a18ac8c30ead))))))))) (q (q (q (q (q (q (q (q (w 0x29843ab43178672 0xcb658e87568643 0x1d5a197cd090ead 0x271c3ab43358d8a) (w 0xce654e8756866f 0x1d5a19ec7110ead 0x35143ab434390e2 0xd666af875686ab)) (q (w 0x1d5a1adc9a50ead 0x2ca43ab43618d56 0xda62cb88b686cb 0x1d5a040c0810ead) (w 0x165c0b2437f88ea 0xe061c2875682cb 0x26d21c1c59710b1 0x2dcc3ab43858b2e))) (q (q (w 0xe362cb8ba4870f 0x10421c7c52d0ead 0x2edc3ab43938b2e 0x3e0078756872b) (w 0x1d5a0e5c1cb0ead 0x9743ab439d929e 0x6ae0d5875684bb 0x1d5a009c5970025)) (q (w 0x2ae43ab4297852e 0xaee15d87568743 0x1d5a1d2c6470ead 0x1b3c3ab43a997fa) (w 0xebe6e08756875b 0x1d5a1dcc5cf0ead 0xadc3ab43c58ce6 0xf1e2cb8b1a856f)))) (q (q (q (w 0x1d5a1e7c59715d9 0x4843ab4217842e 0xf6e34087568243 0x1d5a047c08f0ead) (w 0x5c3ab43e195b6 0x3ae0758756802f 0x1d5a07fc0ff0ead 0x43ab405980b2)) (q (w 0x1ce03987568003 0x1d5a1f4ca5f0ead 0x2bdc3ab40bb8176 0x71e0e3875687d7) (w 0x1d5a0bdc17b0ead 0x7143ab41e383c6 0x7660ec8756838b 0x1d5a0ddc1bb0ead))) (q (q (w 0x24c3ab41c38386 0x5d60ba87568127 0x1d5a1f9cd530ead 0x96c3ab425f84be) (w 0x27604e875684b7 0x22b20aac1d702a9 0x14c415641d7828e 0x3e607c8491059e)) (q (w 0xb3e1d784f307b5 0x4aa1fac5fd0e99 0xb6a1fccb61022e 0x15c417d440199ea) (w 0x3b60a180ec85f7 0xa6a0a1c4ed0ea1 0xa6e1e4896f0bc6 0x1d9a201c5e305b5))))) (q (q (q (q (w 0xa6e20187730536 0x1d3c2fd83f505b6 0x100c0988b028807 0x1a6414d874e8807) (w 0xc9c10782950806 0x141c2878ba10a46 0x100422a844d0286 0xfd42fd82db0566)) (q (w 0x83e18f871a8287 0xbda14dc0f10135 0xd9c34f43f583b6 0xa8c15b44018ab2) (w 0x100e22f8b38856f 0x3ac0bb81db1711 0x6c469444058ada 0x102e0118586880f))) (q (q (w 0x1d3a1a9c353173d 0x8a41284137826e 0x84c5f186888453 0x2c41a142519a2e) (w 0xa141888201072a 0x157c52883388623 0x2fe40df82b2881b 0x6e419244118012)) (q (w 0x22f44ab83f708ca 0x8e611c873887ef 0x90c0ce82350705 0x317c397879a8487) (w 0x10562458c348827 0x2f6a20bc7f1154d 0xd643944419886a 0xb0c16482c70eb6)))) (q (q (q (w 0x340c3a281a911ce 0x84467a887701ce 0x8c3a38703028a 0x106421a874100ca) (w 0x2cc00c8b830976 0x39c1c982e8828b 0x38c03d887685d3 0x132c5a544198166)) (q (w 0x33d414244258166 0x2d4c281804d1746 0x2cc5c188a91aba 0xa2026c42517b6) (w 0x7c0108c05138a 0x2e0c454804d01c6 0x7e2128bdb0166 0x6841e083dd0289))) (q (q (w 0xdec00f874f084a 0x10645a982e11aba 0x3d4412404d99ea 0x1c0c0a282111746) (w 0x7c3a081a906f6 0xb1c3a78bc91a06 0x13419980390e52 0x2d4c67a828517b6)) (q (w 0xba43a280230e8e 0x2cc21284191aba 0x7c038840e803f 0x10945ed8b5305c2) (w 0x334467a84191aba 0x2cc20c80d710ee 0x3cc4058bac803f 0xf741dd4039899a)))))) (q (q (q (q (q (w 0x10d400f404d80e2 0x1040258126803f 0x3ce0a3832a81c7 0x132c1e0847d0c65) (w 0x2cc07280190042 0x317c3bc401f803e 0x7c5a540218826 0x7c200fc4350166)) (q (w 0xc92059c13101c6 0x1341b8804116d6 0x349a020c3dd00e2 0x38e1e8891f0d76) (w 0x133421d8449100d 0xa64279828a828b 0x16c2ad812a8517 0xba6064812480b7))) (q (q (w 0x86c3a580010c65 0x742195c5e30bd2 0xcac3a141d1844a 0xa2c656432b8046) (w 0xdec1b88a2a8517 0xeee2198bc28667 0x29d20c5c2db0315 0xf466d282db14de)) (q (w 0x201a207c92710a5 0x104e263833b088a 0x91e2f18001048d 0x91e12381e10ec9) (w 0xaca12bc2df04ad 0xf4220cc21b0c12 0xf942c843d1801e 0x109e2628138884b)))) (q (q (q (w 0x7d2215c001099d 0x4e634c80c30272 0x1d1a1d4c5230751 0x45ed41f583ea) (w 0xb146738862885b 0x68c2fb842d15aa 0xed41c544318002 0x42158bdb02f2)) (q (w 0x5621c5c0150862 0xed63a781598ffe 0x14321c5c4610715 0x10c6291817d0d8e) (w 0x4263842d10c6 0x10ce1158740885b 0xe061c085d3065d 0x205221ac00110c5))) (q (q (w 0x289c03d828f0162 0x2f6c000843102fa 0x10b4000838b1716 0x262c37140b1886a) (w 0x2c43b4438b891a 0x37420e442d8002 0x10d6113856e883b 0x9ac21bc7fd0dc5)) (q (w 0xfb43a08d171bce 0x2a141038197042e 0xb2415282831502 0x17b41648aa10182) (w 0x8c123825b091a 0x43a585db0eb2 0x1df469687868183 0x18542db834f0182))))) (q (q (q (q (w 0x784076848d0002 0x21bc35f868d09a2 0xb240c740c18d6e 0x3b4000874b0182) (w 0x306268802303c2 0x6ae0d583a50759 0x235c04442178586 0xc8432184ff078a)) (q (w 0xd841a7820701ea 0x14f404982170612 0x1afc35b868d0182 0x183c23580010c62) (w 0x13440f080ed091a 0x13440f080ed09ae 0x1cdc26d4089891a 0x306261894b0996))) (q (q (w 0x17846d28a6f14f5 0x304318848b18c2 0x13243a5865b0a2e 0x196c261894b04f6) (w 0x81c5cd40c19b0e 0x132443181e107da 0x1d145ed84c3002a 0x30435f87030d1a)) (q (w 0x1ce2060c7290992 0x3b65cd80f7040e 0x1d4407681930e8d 0x136c35f868d0bca) (w 0x1ca43a787450796 0x13243a584cb0e92 0x21dc26180c11296 0x1bb2076c7030992)))) (q (q (q (w 0x31ac69240f782a6 0x85e1ee8b1e82a7 0xedc038892b0f19 0x2d5449042478782) (w 0xd8622a87e684f7 0xd94151804b1019 0x65c135404b8382 0x1a343228309060e)) (q (w 0x35606a8924832f 0x9ae246883b1501 0x2be0a58403015d 0x8da0a5c4c716b5) (w 0xbb402a423785b6 0xaee00082ba85db 0x162047c4cd011d 0x86c049405985b6))) (q (q (w 0x55626181548127 0x772030c16900c1 0x8146a041dd82d6 0x4862648120840b) (w 0x8a207fc28901fd 0xb6c05d42298bfa 0xe9614286328177 0x106c59943ad8996)) (q (w 0xeb467a833b0072 0x1c0c108881a8073 0xeb21dbc7410e8e 0x1d6201cc0390cba) (w 0x175c67a8085089a 0x1e43a087030e8a 0x21601c83ad00e2 0xf062f085df194d))))))) (q (q (q (q (q (q (w 0x92e01183850495 0xf021e2c43b18d9 0x21604283ad06f6 0x7c14a81830775) (w 0x1e45a487eb04f2 0x2141bd80030996 0xc7c19882468783 0x91e1bd84cb04f2)) (q (w 0xc123801f0719 0x9e61d68369075a 0xa44095827504cd 0x7c159836102c2) (w 0xec20d8489022a 0x103c429824700e2 0xf0413c81fb1242 0x1c2658085020e))) (q (q (w 0xe41d6802306f6 0x1d1c07088ba8077 0x2a9c4ed87550e82 0x6d40ab8dd4810b) (w 0x8c04282c3057a 0x2141dd804c810b 0x7c00182910916 0x2a4c1ff8039081e)) (q (w 0x182c24286bd1582 0xe4c265810d06f6 0x2e8a01cc3ad0076 0x182c086803900f2) (w 0x132c447837b0076 0x7c409982528073 0x21a438387728077 0x1d2c2f488610e42)))) (q (q (q (w 0x38601c8862810b 0xdec07085e305f1 0x2f12083c0390e86 0x248407040398072) (w 0xdec08380430072 0x132c55b80088073 0x104412a40438072 0xfb40fb80d311be)) (q (w 0x60c2188d23172e 0x3860f284c91152 0x41e14283fd0905 0x427982d71469) (w 0xc044d08b4a8003 0x4560c1839e821b 0xf542b080950385 0x4ce2308696812b))) (q (q (w 0x17da0abc4c90911 0x4ba0b0c9d30a22 0xf9a0e1c05d05ea 0x6920f2c48b0c56) (w 0x7ee3a483cb0d5e 0x11041e28cab02d9 0x1d640118243114e 0x175c28885870ea2)) (q (w 0x10ac3aa8af50bbe 0x1d3c26687490992 0x31b2121c207098a 0x166428d83c70872) (w 0x177c2eb87510eb2 0x132426284cd0856 0x132421582430b0e 0xf1a121c4cd098a))))) (q (q (q (q (w 0x91e0b5851b0016 0xeac1d381ed0069 0xa9c18c834b039a 0x18fc31c86d90cca) (w 0x64400a871d0542 0x1604184826f03d2 0x1d5457a843917a6 0x175c3a88759048e)) (q (w 0x1d3421586310bbe 0x72426687490992 0x224c35f866f0d1a 0x136435c88c10d6a) (w 0x1d1c14184c50e9e 0xc2c0f040358046 0x1afc3468587006a 0x10ac12181fb09b2))) (q (q (w 0x13143a784c9099a 0x77c0f241cd840e 0x6740b241df83b6 0x59617382f302da) (w 0x68c220850d0cb9 0x10ac0b680cd033a 0x33626284c9099a 0x59406681e70e59)) (q (w 0x1d34247872903be 0x18c4266842b0e9e 0x13240e683e70916 0x13242158587098a) (w 0xa42066c4c5099a 0x5a42c38a97017a 0x283c16182c70e8a 0x1d3c3a68729091e)))) (q (q (q (w 0x133426484c50856 0x79c25b8a74817b 0x2f42eb875905e6 0x133426484c50856) (w 0x177c0be8750817b 0x13342158439052a 0x5b42c384c50992 0x1324262842b017a)) (q (w 0x1ad432940bd899a 0x79417a872882cb 0x160461a8557091e 0x1a2434588c1106e) (w 0x27520cec74f0e9a 0x159c2b882b3143e 0xb0c01a81e50916 0x1d640ce83090616))) (q (q (w 0x161c2ef85d70ea2 0x2f40058755034a 0x1d24264842b0c62 0xd6262874f099a) (w 0xd405ec40b0e8d 0x131426484cd0856 0x2f605e842a806b 0x161c0cec3ed0ea1)) (q (w 0x1d5410987410bbe 0x33401a80bd0856 0xd626684c9098a 0x18c400585d70b31) (w 0x132426280350856 0x177c0ce4035899a 0x334266842b017b 0x16220cec4c50992)))))) (q (q (q (q (q (w 0x36020d1c28d0bbe 0x175c3ac81a3088e 0x6743a082110e06 0x132406684cd0856) (w 0x8c3a38035098a 0x2f605e8740833b 0x1d1c0ce87550426 0x334266842b0046)) (q (w 0x10ac2c384c50992 0x67626284c9099a 0x24161805110fd 0x166c11a8309030e) (w 0x2c9c35f87450d1a 0x1d640ce874d09b2 0xd45f0875b0bae 0x177c3a881e10e9e))) (q (q (w 0x1324266842b0b0e 0x255c0d24035898a 0x177c3a880350786 0x1d3c06685d70eb2) (w 0x133426284c90856 0x146c009828c806b 0x74c0ed82bc8027 0x8fc37940518c62)) (q (w 0x8941118aa6819b 0x133431d842a833b 0x1a620d1c4c50992 0xd460981a3097e) (w 0x12fc3a74035898a 0x4fc4a641a3884e 0x4dc01a844b1256 0x113443c41378346)))) (q (q (q (w 0x8c3a181370282 0x3140e1816c826f 0x50622a8878827f 0x4de09b802318b5) (w 0x2620a2c1451055 0xd2204cc0a10736 0x109c0fa40a1879a 0x4c4625809a8347)) (q (w 0x46c55381f100be 0x1fe401384550eb2 0x70e2278137154e 0x1a640e6c1a30185) (w 0x70e09b81c303a7 0x7d40efc44f154d 0x109c06141e5826e 0x4dc0f280270d32))) (q (q (w 0x113c09b81cc83cb 0x11541a08dd4839b 0x79e09b81cd0d32 0x4dc0e68a310d31) (w 0x115467741ed806a 0x7ee09b81cd0d32 0x189417f85fd079d 0x13ac13881508447)) (q (w 0x19400d852f0a16 0xfd417b809902ce 0x49c3a980c90ab2 0x4c416c8117131e) (w 0xd5c0f881e50786 0xf743a4839b08aa 0x2a9c22483e50eaa 0x7ec3a880030eb6))))) (q (q (q (q (w 0x70c49383990446 0x1fe40f381ed000a 0x6e09b81cd0d32 0x6c04cc5d704b9) (w 0x1d7422a8759124e 0x4dc0e186990892 0xa4c08d401b839a 0x11543ac80d902fe)) (q (w 0xbbc0e681370d32 0x17643a883410886 0x127c15782f502da 0x3640f8801b04fa) (w 0x1a6422484550eb2 0x6e01a8137039a 0x17643a881cb0235 0x6c34c84550eb2))) (q (q (w 0x27ca08bc137039a 0x176408b8751079e 0x7c4002801b194a 0x11543ac892701b2) (w 0x73434c84490eba 0x6e01a81370386 0x110c16c81ab0235 0x32942ec87510682)) (q (w 0x11543ac80d9000a 0x6c22480350eba 0x1a640f881c3124e 0xfe206cc137039a) (w 0xe6c00d80d90132 0x11243fc87590eba 0x1a640f8892708aa 0x4c400181c3039a)))) (q (q (q (w 0x18ec12e401b826e 0x1fe204cc1370d32 0x1a6404c80d98952 0x1d6a04cc13703e2) (w 0xd420481030452 0x1fe208bc13703e2 0x45c004815186ea 0x26409b86990036)) (q (w 0x4dc0a88698822f 0x4a413a811282a3 0x314204805501b2 0x6c09881510012) (w 0x183c09b81f10d32 0x7c404c8117108a 0x113c02ac01b026e 0x26602a81370346))) (q (q (w 0x4dc061815504a5 0xb6202ac0550132 0xc8c1cb839b0e16 0x93435887408133) (w 0x47c0248c811152 0x289c54880a501ea 0x36c3a281f100aa 0x2434c87f90736)) (q (w 0x184a06cc1370036 0x1d542ac8a030bde 0x44e3ac875b0592 0x289c06c8059027d) (w 0x191443786db0226 0x1a9435088930bae 0x7c41e18131074e 0x1d2402a874d0e8a)))))))) (q (q (q (q (q (q (w 0x11241f28927064e 0xd1422a8759154e 0x1a6406d83510036 0x263a06cc137039a) (w 0x1d6406c87530bae 0x4dc0e6869908aa 0x3661a8801b068a 0x44e09b81410d31)) (q (w 0x26604c80b705b1 0x73406c81130e85 0x44e01a844281b3 0x263c3a983e707b1) (w 0x1d443ad83fb0e9a 0x1d6c16487550bb2 0x4dc34c84550eb2 0x4dc2d08698822f))) (q (q (w 0x18ac5138a908253 0xb6c2ee87430252 0x4c40898099022e 0x249c22a875903e2) (w 0xe642248aa707ca 0x26609b86990ff2 0x15404c80db0235 0x1d6406c87490e8a)) (q (w 0x4dc0e6869908aa 0x1d1a04cc1370e8e 0xbc414540d9826e 0x1fe208bc2dd0227) (w 0x4dc34c8aa707ae 0x1d0204cc1cd0132 0x30643a0412980ee 0x113422a8698827f)))) (q (q (q (w 0x3a0a0cdd5026e 0xc941c8840f0c76 0x5460a0844900aa 0x24543a081bb0235) (w 0xe241b383a30aae 0x3d400381c50ea6 0x1d642eb87490e9a 0x115457782c30e8a)) (q (w 0x54402f8127025e 0x1540988453064a 0x3140a084490132 0x4dc120813703be) (w 0x5460d687408237 0x55648a82330e81 0x294097811f0535 0x5fe55381f10262))) (q (q (w 0x2b6420785d7001d 0x114c0a0809902fe 0x14c22a875900aa 0x7c400d811b0012) (w 0x5fe09b844f154e 0x1d4c2ab8207039d 0x3c1b283a30966 0x47c3a487410bae)) (q (w 0x105c023804500de 0x1d140a0809900ca 0x114c19280550e9a 0x14c22a87590892) (w 0x7c400d811b0012 0x1be09b844f154e 0xd9c2ab81550ae5 0x2cc3a980f50746))))) (q (q (q (q (w 0x1d34007898f01e6 0x1d2455381f100a6 0x76c54885d7026e 0x26c04f802b01e2) (w 0x5fc161806f0276 0x24192875900a6 0x11540f88aa70e8a 0x46c227844908a6)) (q (w 0x6c09b8131006a 0x74c0a0809900aa 0x11c6e84055826e 0x1294004802d06ae) (w 0x41c17c894701aa 0x4c401a810907fa 0x2a9c0f886990036 0x1be02a821b026e))) (q (q (w 0x85c029800f0255 0x1540988035020a 0x40406282ec8133 0x15400d80090562) (w 0x27e09b81f10d32 0x2f7a059c36517bd 0x11c04d83e50096 0xb7c0b6802b0166)) (q (w 0x4c404c82e705c6 0x2a9c029806f0d32 0x41417e87430382 0x15409b81f1013e) (w 0x12e09b86990892 0x13c20b800f01d1 0x41403780070036 0x1540f8809f00a6)))) (q (q (q (w 0x26609b8aa70d32 0x84c4378ad70f25 0xf0c60384010d42 0x1d343aa85730132) (w 0x9dc3a0804b0ea6 0xb8c161874900ca 0x3c05282e70eb6 0x1c00d804f082e)) (q (w 0x27c029810500de 0x4dc0f88055154e 0xf9411f80a28133 0x32c0b6802b0132) (w 0x29439882e305be 0x4c40278417001e 0x1c03786990036 0x27c0298055020a))) (q (q (w 0x6e09b8aa703e2 0x13e06482df0249 0xb9c1f386dd0eb5 0xf7400780a50586) (w 0xf0c3aa846f0196 0x234c04d8207047e 0x6d4022816d0056 0x13c025875300de)) (q (w 0x27c0828aa700a6 0x15409b869903e2 0x32c23740458262 0xac04d806307ba) (w 0x32c49180408057 0x4ac092805b001e 0x11c015816d05c6 0x12c02780450036)))))) (q (q (q (w 0x1bc04f810500a6 0x7c434c80550262 0x1a62007c137154e 0x3e00781370c76) (w 0x4dc01a844f0271 0x2caa007c0d9001e 0xe0018661067e 0x6e2f080350e95)) (q (w 0x21da015c48b1985 0x42c3714041806a 0x12e01a8768808b 0x28aa027c03517b5) (w 0x18c41808b8b1342 0x2ea02ac041006a 0x2a1c5c5847306ba 0xd4318816d0602))) (q (q (w 0x8ea02dc4c30082 0x10342888c1b083e 0x1f1c3d1832f1b1e 0x132c01a84310702) (w 0x18e0208da50986 0x16c037cd8f01d5 0x10401a8da500c6 0x9544f3405b8986)) (q (w 0x18c40b6828706b6 0x17dc1708b6480c7 0x5b414383011716 0x130c02080350c62) (w 0x133 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,70730536237639808068935794),(1,579425762042976980742622527623),(5,139105000104109),(7,1761313),(8,515043509127709532471063355532),(9,9298280541963484004467),(10,123160269013145),(11,131956496638066),(13,1826931),(14,72846304045474638944657577),(15,14161666199),(16,1135012671697158205),(17,1581239),(18,1008920128266493985),(20,8634008573885799587975),(21,193529080684576),(24,71032915230467257751773318),(25,1925313),(26,1827031),(27,9224430507025579278504),(28,14698537099),(29,932350687727288353),(30,96218610016391),(31,132506722214088),(32,2031839),(33,1058466873409659014),(34,37782510941170765541081120),(37,16644825270),(38,7822351843439678726283),(39,1884383),(40,1004405533120503962),(42,67708074128161444472225906),(43,8191291231262745960587),(44,1139531664151781490),(45,626465065573344081262574092320),(48,8634098645877877235881),(49,75264155671176053699969138),(51,1040428282691068039),(52,792676968012324879),(55,626472924513693461711229747314),(57,8670956121169920614514),(58,34155991763773754454695968),(61,136903090692231),(64,1058472919582482546),(65,968389382498607239),(66,41875550224950349398666514953157607456),(67,4543735174600477716932271952494728),(68,4746655842957007361353084870336603),(70,1121528812326477993),(71,8523364149785433104498),(72,139104932995244),(73,8338910223695779127410),(74,5071199159044731563825615095677042),(75,8670956116771471442054),(76,67405694941673162357801074),(78,1121525515335147634),(80,2292177231887023076820097089806350),(84,1121525514530119883),(86,8486434621845811880075),(87,1013431975841865881),(88,1121518917392867442),(90,16980386015),(92,1121528813870358728),(94,100617126043694),(95,594282250333222840224126910603),(96,8228234247457905778832),(97,105563586494497),(102,1085494517749325969),(103,9335174031760170688701),(104,15054128499941815476256),(112,616563963258436380189437141134),(113,309519165923789312967666040849),(115,14899699826),(117,1139547609687761010),(118,1004423125910388880),(119,136349642924089),(123,106114617385105),(124,940939013525403961419945697309),(125,8228090126223656927371),(126,16173719607),(127,626470203655809056102961029234),(131,8191345281056015335538),(134,75567051186365409569185906),(135,102265051635847),(137,9187514493733734596722),(138,9187564043223428407471),(139,9187514494833447551090),(140,6936818041062914310258),(142,109417084915129649931706447),(144,70730241089731879131857010),(145,128657490829387),(148,113809185431598),(150,9187559530829251215441),(153,15101321369),(154,309521583996838996413585424416),(157,69823657405504043890573454),(158,131954281414705),(159,80274080784430),(161,1139548711146094758),(162,1040449725315358862),(164,106114617417881),(165,1013430876330262673),(168,98967925956654),(169,837770147146129523),(171,8670960626972463702155),(172,623994323392653745829706473504),(173,999913480378310791),(174,15436882135),(176,75264634791078725962563616),(177,18943669410322057190275958781503733807),(178,1855545175393820704),(184,579421827794561834545716781070),(186,1085494516071653490),(187,1139547610761625714),(189,8523391177432659263602),(194,1040445325121503367),(196,619041052373453176065584644234),(197,16980385906),(198,8486322025807343861928),(199,7084112724291507142688),(200,6125540257300004097690147737665578),(201,1753281),(203,8782565628357388804040473824280608),(204,619037123143232545580559597714),(205,297138556531351426848310894644),(206,1008903635055517729),(207,9335174020211405987993),(208,8191291231262276436107),(210,131955220553809),(214,98967926202513),(217,13577312604387119996975),(219,8486470661086043594866),(220,1121528813870227632),(222,1103511113872875695),(227,1040453024588947570),(232,8707705472140105195665),(234,37782879758955350617096239),(235,542279700448223087761007190156),(236,129208120082546),(238,66498742295524109997809816),(240,1499200),(241,619038331995242651073016643698),(245,70730351783723065270427790),(247,38884584380628900962650521809666031750),(248,123158188490785),(249,76171514199766513923522731),(250,105563317993505),(251,8523400185179522089113),(252,8670983146619868405958),(254,1121523313359118511),(256,1017933926738837618),(258,9187564039927510597789),(261,106113610784913),(263,136354475909272),(266,309519165923789306921090285597),(271,111225787599529899735916561),(272,33851841631294956146851856),(279,16980361330),(280,76473745650166568704155762),(282,136901748514982),(283,1139547609016713330),(284,75264524642103367407173777),(286,842266599142613106),(288,12886179873),(290,123709957546129),(292,9298140915529011134496),(293,594267440659900176538755268723),(295,131957099831405),(296,34156139369243294849949728),(298,100617462112370),(299,9224214309501433757843),(300,1121528812326428718),(301,122603197702177),(302,990912328974811250),(303,1040432130981765234),(304,100617327632498),(305,67708074128178485023350927),(306,138554573144173),(308,309519165923789306371334471709),(309,309514329630138468605683499040),(310,1080969473349263407),(313,1085496714558021798),(317,4746655842656067462306449383866506),(320,7708226831593123118503808989888592),(322,16846119026),(323,136905640812658),(324,139104664068210),(331,1139547610090717298),(332,16846250098),(337,129208120270962),(344,842271545871089778),(345,15705333875),(346,1058466323049865370),(347,9003069580891253350514),(349,1017936123883069554),(351,8523382168583667310797),(352,9187518998432672465041),(354,134705409581170),(358,100617461899411),(359,75264524655616365983866994),(363,124808731189362),(365,16980598898),(368,120410819158130),(370,117112149532786),(372,56826191963904516446953612),(373,120410684416114),(376,136905641074802),(381,9335151492319476555933),(385,1139540462795399282),(386,1139547609620996210),(390,137454121820274),(391,8191345281052122964082),(392,8338914727845095194738),(394,1098981675721973874),(395,1139547610090455154),(397,297140974715045576724384677928),(398,9187564032777866510481),(400,102816619479154),(405,1581243),(406,15772401778),(407,139104932921458),(409,9187428922041809649803),(410,1121511768487010418),(411,986406527370879090),(412,9335174027361318928498),(414,14698602610),(417,986406526230118514),(420,264946674421302480245042307086),(423,96722588789153246367678496),(425,15503794342),(426,1139547609687883890),(428,1139547607540146290),(429,9224493557419087405170),(431,42041906573280111658934317106854223904),(437,309519165923789298674753200160),(443,8080516178031825715357),(447,76473413581745596854083698),(449,1040433780786274419),(450,837770147750289523),(451,1017933924591100018),(453,4612208495364301086752),(455,69823399115042269267411058),(458,1126024162059640946),(462,70730351792736862601855090),(464,76473745654662473360932978),(466,14899961970),(467,12322906976431257542726),(468,9187537021624724537458),(471,1121528813870030962),(474,623994323614131771605886566432),(475,91282533321924393475112974),(476,623997044324487282061497999474),(477,126457998794886),(482,9187523502031762809013),(483,1135044010865754227),(488,76473745654661374050680946),(493,9187496482082192269426),(494,116562259992721),(496,9224493557421100908658),(498,132505379938449),(499,138553499271261),(500,118209782112370),(501,842273747377660018),(502,127005875372207),(503,117657945956491),(505,71032915262005098922950770),(507,616566985868155844339453788304),(508,544759510679549847462585925770),(510,120410953375858),(514,9335174030110097776754),(515,932341891634405515),(519,1040453024387555530),(521,1040455223410811022),(522,12987503185538090393632),(524,16846184635),(526,8523382168583600005267),(528,8892371075658583056529),(530,1085497266796888209),(531,123709487816849),(532,1121528813870252205),(533,1008928926708908146),(534,1004422575886246002),(536,9187518997882849386665),(537,97318121644078),(538,9187564032779745616045),(539,1418702608608747552),(556,1085491220153868441),(564,9187564045425672847533),(585,9224214307853374431371),(586,29319882544340230889340957),(590,123709890977992),(594,121510733349021),(597,75566497802060897743159435),(598,139103322218696),(602,1139539912234213546),(606,129207314800841),(634,1121520015159558177),(652,1621361843598065703),(666,70730351783723065270190218),(668,1058448728716075162),(670,102816619585650),(671,1085496717511073962),(681,75566350250608711869808815),(686,9187564043226247192749),(695,9187564032779745624237),(707,1491059),(717,118210050842771),(723,1121528814138876129),(732,1085495065290580110),(757,14462787848422581518390),(761,9224358427989453955211),(780,1491031),(788,70729023460508926341382190),(794,8560329705974331482318),(795,1058442131310518414),(798,4206317070394803175430),(799,224853617901608),(800,1121528813870391469),(801,1004405533187612826),(802,3547451),(810,596757829619378413292138127536),(814,1884275),(816,8523395675534191108231),(820,19647258394225192691089440),(823,3547439),(826,13355929156955920621615),(827,109412398870107956040917039),(828,3383611),(829,1040432131384664178),(838,3547457),(839,3219811),(841,1004418178309595250),(844,123158188458017),(849,3514703),(854,571996610354788220889556443309),(864,1418702609883955260),(868,2957607),(881,1585335794821455904),(884,11806208973589243494429),(890,34156139261156903793066016),(894,3383659),(898,72845344589573134576918664),(911,594281949282553230761127018528),(914,8191349778607792300230),(918,2031731),(922,1135030266030686301),(923,1080987069696835665),(925,1121528813870309583),(944,14020088508102268911676),(954,999912930488664206),(964,132503030833198),(979,279807093454649707523289243680),(984,15436791990),(987,16711991521),(988,8634098644228005576842),(1010,111225787599529898595065903),(1011,9150666051479267893455),(1015,819738705199718534),(1017,783720353071489158),(1018,96768768655499),(1020,14430077081),(1021,3383599),(1023,131951059804241),(1031,1121520017172832401),(1033,11806425149669892284448),(1034,1121508467535921286),(1037,11142887365099632590862),(1042,19647258443765338347929626),(1043,1139543212648366288),(1045,1040449725315334286),(1046,1044962122311065775),(1050,1753209),(1051,3514721),(1058,120407060603014),(1060,3383643),(1066,128646820257835),(1073,1753270),(1078,139103053766856),(1079,3416445),(1082,12322861933837510909966),(1083,2031830),(1084,2031671),(1085,2031798),(1097,3383631),(1102,67103057766500568564629638),(1104,103916131229862),(1108,1040432130981970062),(1120,3481969),(1122,1126029113016426669),(1127,11806208971939372072977),(1133,113809252556943),(1138,50780788071051228687237254),(1139,19647258394225192691040270),(1142,8633913992245169733770),(1147,132505379938511),(1154,34156139369243293977493518),(1157,103915594293390),(1159,15772475606),(1161,896306371543924372040243961903),(1163,3416427),(1173,15101255884),(1179,74962256293718160435437736),(1181,127005875372078),(1182,3579082717203525926944),(1186,118209782145162),(1187,9224371956382669840538),(1192,105561505374267),(1194,13356005721448725102666),(1195,1121528813870252208),(1196,71032878404550149321121931),(1201,1040449725517127830),(1202,67103057766500568564818064),(1212,1585320400450560032),(1223,15772475506),(1224,1058459725509836934),(1226,8486488679886492393677),(1227,70730683838633239379574991),(1229,1925175),(1233,1121523315976364201),(1236,1040455772629557383),(1237,1925241),(1243,75566534695549045162262733),(1246,6752319075129433923726),(1253,1121528814205984976),(1256,70730351783723615630491846),(1257,4169432588351288246304),(1272,119857236893723),(1276,70730351783723065471516810),(1281,13577366650333239771216),(1283,68626466434509071299208516284623314986),(1292,132503232192657),(1302,1139514621117661341),(1306,8523395679382683443335),(1311,37783396411922745173442592),(1315,1085468127255666827),(1322,63475173277808086433841299),(1323,8892344075504718610592),(1326,1085491220020125856),(1336,9224457533572756660429),(1337,11585037196439035723823),(1338,16711868620),(1339,1121523315976560841),(1340,1044962122311319758),(1341,16711778457),(1344,11806479192865622130720),(1346,11806479192865622065184),(1347,139104932921525),(1348,1126034062429536370),(1351,11142698173774585741350),(1353,15772401851),(1354,37782510941170765541015584),(1359,1932106369059119136),(1360,5050916748228279694518374927654944),(1363,123158188392481),(1364,9224439512026951860429),(1371,8670969634721743102099),(1376,123709890978007),(1377,1044962122311327951),(1379,4169450602747650113553),(1380,75566055066682432951656587),(1381,999913480378474635),(1383,71032878404550149320876171),(1391,9298244509318241714379),(1393,8670969628123868012742),(1394,76171514199766512648708300),(1395,139104396075212),(1401,136905574113449),(1405,4503209977636230425253699359350927),(1406,16980361403),(1408,9335137990867651518665),(1411,1139548161054703825),(1415,1121528813870399686),(1418,36574175444396339576037408),(1424,5792966772361025167496),(1427,309514329630138468605683433504),(1430,14020088505352482938909),(1432,309519165923712737481087778833),(1435,37781330205425513064038426),(1437,11806208973589042167833),(1445,119861130453138),(1448,9224371956933029609619),(1462,9224218816400804126867),(1463,67707742046248366712750224),(1466,1040448076048335047),(1467,8633913987295756763182),(1469,1126024165750882418),(1470,37783396411922745173434400),(1472,96768164479022),(1474,113809252540462),(1479,15772401883),(1483,127005875363990),(1488,1040455773166624934),(1492,16980467934),(1502,96718677547955175890878481),(1503,1121528813870399654),(1505,126458200121478),(1510,113259361722383),(1513,127005875159086),(1515,8855446074954062037024),(1516,1884247),(1517,1884374),(1518,1753191),(1519,1884215),(1520,138553095626845),(1528,14161641672),(1529,824256600088977543),(1532,8523413693231168536710),(1547,788210208870621318),(1549,1139547610761887858),(1550,1932112966128500765),(1552,100617126535334),(1554,132503232192687),(1561,1067480117562171565),(1562,12987016787981905813536),(1574,309519165923789313519502458912),(1579,96768432914478),(1582,14966972506),(1586,136904768463029),(1591,1053967119656853683),(1593,127005875298350),(1596,96768433111086),(1597,981870491076845706),(1605,123709890945181),(1610,9187564043226314358990),(1614,102816485367922),(1622,1126034061355532402),(1625,846779546565165170),(1628,842273747176325270),(1635,1044962121572728967),(1638,16711868512),(1651,127005875388591),(1656,1884281),(1658,1753203),(1665,15503081578),(1675,11806425149670160719904),(1681,127005875183751),(1682,837770148085809267),(1686,136905574195431),(1697,8117526762517664342156),(1701,136904298963101),(1709,8633913992795529773222),(1717,102816619348082),(1727,1121528813870096557),(1728,1121528812594897041),(1736,1121528812259319953),(1738,842269349196734606),(1740,824254950418817166),(1744,76473782548146221928120477),(1746,139104933027954),(1748,23878683284360327426474001),(1749,1139547609755246745),(1753,279807093454708262015361998880),(1769,6678442016945168629896),(1770,2031846),(1772,2031851)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2521952 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x2dba04dc2e107c1 0xd4214823906ae 0x18c4086409f8082 0xa8c53c40a3806a) (w 0xae2052c0350a46 0x3ec0ff82b103b6 0x762059c1af0c62 0x294151803706e6)) (q (w 0x218a052c4cb0c62 0x28e01a80410146 0x244c27586ad0e81 0xd3c34286fd023a) (w 0x218c0c782a50592 0x1d6c3a487470e96 0x28c0b686410eaa 0x340c3a684cf016a))) (q (q (w 0x6c0588035131e 0x144403a40a38082 0x27e261809e80eb 0x1ca43a28c3303a1) (w 0xb5416487030e82 0x23041a7821f0fca 0x136c35f86b90d1a 0x1d6c04f81a50eaa)) (q (w 0x13e4218809900b6 0xd468184c30e9e 0x28c3a388630082 0xd45ed801b006a) (w 0xd402a886280b7 0x1d6c6d2806e80ab 0x1d3c02080350112 0x1540b68863131e)))) (q (q (q (w 0x131c02080350162 0x16c00d84cb18ba 0x186202ac03517b6 0x2c401a874b00c6) (w 0x774008405b8082 0x5c02e845d08ae 0x7d4270805b0852 0x15409886990186)) (q (w 0x46020801b0162 0x36046bf84231a85 0x130c34c401780ba 0x4602780550022) (w 0x4402ac0350325 0x16e1c189368023 0x18e46283b31215 0x42037c10104ad))) (q (q (w 0x6c33d40898292 0x27e00d83ae8133 0x10a428d83b10b71 0xa2415b837e8147) (w 0x16600d805905e6 0x2c404f80a302d9 0x67c00840a38036 0xd404c8862816b)) (q (w 0x8c205dc011002a 0x97c1f6815903b6 0x5b4431801b131e 0x5401a80a30176) (w 0x2c43a7842b0022 0xd45ed801b0082 0x2ec12d874e8177 0x2ee01a81930036))))) (q (q (q (q (w 0xd411680610039 0x18639b8084803b 0xc82042c2330849 0x2ec025801b0306) (w 0x2392025c011002a 0x61408c40c382be 0x30e03b80c28197 0xb0c49e82070406)) (q (w 0x1418a80c709fe 0x7c5a585f70e6a 0xcd415d828701fe 0x90405880bb006a) (w 0x6c21580a30e8e 0x1600880150096 0x44405580c31215 0x190c24982b918f6))) (q (q (w 0x2cc27f85f7058a 0x18c40b681af030a 0x1400d842b0162 0x2ec0258011002a) (w 0x18c41ca823c8147 0xbc04340ab8036 0x5b40d780ab01ca 0x4400a801b0162)) (q (w 0x3652017c0350176 0x28c53b802f04c6 0x140b681af030a 0x540fe80350856) (w 0x12c05880110176 0x1bc5a540058036 0x6c01a8631066a 0x6bc065842a805f)))) (q (q (q (w 0x5b4008801505c6 0x2c405d8005005e 0x2b2002c01b0096 0x2dc00f81111972) (w 0x13cc0de8539195a 0x5a40b582bb193a 0x13ca00fc01b0c62 0x18c40498cb300c6)) (q (w 0xbe0d7801b006a 0x1440ed8b6d0221 0x6bc01780ad031a 0x7e00f863102da) (w 0x21ec025c01b07d5 0x5400d842b003e 0x14600280bb0022 0x5400d801f0855))) (q (q (w 0x14405880bb0022 0x154a00fc0050036 0x18c415d8c9d05be 0xbc3d840518036) (w 0x7c028803502da 0x4400a80bb000a 0x10b2002c01b0856 0x6c05d80050096)) (q (w 0x1543a78011002a 0x5404c887a800b 0x14445eb401f8022 0x155c19c8264805f) (w 0x27c23185f7005e 0x132c00f809d050e 0x1400d82410022 0x5b41128c20805f)))))) (q (q (q (q (q (w 0xc0c042404b8306 0x4400a801b0ada 0x12c43d4051800a 0x1400880c1002a) (w 0x1441dc404b805e 0x4400a82250036 0x446d580ea80a3 0x9a43b940558036)) (q (w 0x1d9c3b1872b0ee2 0x14402a875b0bd2 0x89402580a507da 0x132c00a802f02da) (w 0x4406080350e96 0xbe002801b0482 0x8ac01e83f31ab5 0x6c01a816702f2))) (q (q (w 0x142658011002a 0xf4017874e807b 0xbe00280110182 0x75c09784790d25) (w 0x96c030814700be 0x118c53d8059094a 0xd400f809d013e 0xbc06480050996)) (q (w 0x6c00880150132 0x11c243401f8e9e 0x98400482d7108a 0x1ab407081f7094a) (w 0xd43188d2308c6 0x132c00880150036 0x89c1fb4047800a 0x132c0088015006a)))) (q (q (q (w 0x96c01a8061000a 0x6c02380b5014a 0x132c00f816d005e 0x29ea023c041000a) (w 0x305a025c0110952 0x4ac093890b018a 0x51c00a88450096 0x19c002805d0022)) (q (w 0x4400a8047044a 0x10400f816d005e 0xcbc030401f8e9e 0xea42188523003a) (w 0x5e401e8aa70082 0x4400a801b003e 0x7601a80050996 0x984069810314a9))) (q (q (w 0x13a00fc00905d6 0x34c6b5401d803a 0x14f42f98bf30012 0x4400a801b0c62) (w 0x7401a8863000a 0x3dc19580ec8037 0x1400880150112 0x4cc00840058036)) (q (w 0x2bec32a4005800a 0xf7c2098ba10676 0x265c52b4011800a 0x141ef84450022) (w 0x56002822e8023 0x6e002872513a1 0xdf40f1808102d9 0x7614c82a3000e))))) (q (q (q (q (w 0xa8c14c8a7103b1 0x1e40f588a8805f 0xd600280290012 0x1f44a280010525) (w 0x19540d087b90116 0xf7c209801114ba 0x71c047833b005e 0x23c01a4001800a)) (q (w 0x145d440118676 0x1419d81f8805f 0xf6002832c806b 0x20ac0a287ef04f5) (w 0xe00280770006 0x14c1f788a105d1 0x22a45cb81ad0092 0x1dc0c1820311da))) (q (q (w 0xa7431f80d08083 0x12602d8740808f 0x2a02025c005171d 0x1074004404f808e) (w 0x22028c9a90072 0x258a029c18302a6 0x15601c83fd128a 0xa1418784ab0011)) (q (w 0x5d43a04059800a 0x176109882480b7 0x22030c0050749 0x4841494063870e) (w 0x1640cc894504c2 0xff451a8ac10956 0x7d2033c005050a 0x1409880af0296)))) (q (q (q (w 0x1de002845880df 0xe41fe80830011 0xa43a0407d870e 0x14fc21184c08053) (w 0x1c19b80730332 0x1ce00283fd050a 0x209c58385cb07c9 0x5b2040c55f0bf6)) (q (w 0x146c21480cd150e 0xf9422386348107 0x50a041c51b0106 0x21600286330306) (w 0x5b2043c0050c65 0xf0c167808d086a 0x22e06e81b68113 0x2e2046c6371379))) (q (q (w 0x61c663408f88a2 0x1014579816c8127 0x4a04cc3af1b4a 0x2d42009c669040e) (w 0x27600286070152 0x16dc07a86c10555 0x2dec5448483049a 0x205204fc005050a)) (q (w 0xa141a1894701be 0x20a051c00507fa 0x20628d80810566 0x20e6d280cf06a9) (w 0x2960028607136d 0x2a600284470275 0x5ea055c4bd0949 0x20e0418305072e))))))) (q (q (q (q (q (q (w 0xafc1b6839704b9 0x1c44cb83f8815b 0xcec3ba83d700be 0x1ffc14040af800a) (w 0x185c39482c3015e 0x2124460886f01f2 0x1ad435c86b70c8a 0x1d54371824f0d7e)) (q (w 0x1d3c3a6875b07ce 0x20c05687530e8a 0x1d2c01e8a750e76 0x2f7c43c85e90bc6) (w 0x2be10380e28107 0x20e01180830e85 0x182058c5e30029 0x2bc18940b38bc6))) (q (q (w 0x313410582c30e06 0x1d345f0871f0eb6 0x2cc3a987490eaa 0x1d3c05880330106) (w 0x2be07e87448107 0x2a7c36940838106 0x8c04187428167 0x2a622880a88107)) (q (w 0x2d62ac849b1659 0x1d5405a8c1d0df1 0x1d84165831a816b 0xe943a68be10716) (w 0x864460886f1406 0x2b1c35c86b7043a 0x53438187ff09b6 0x1d6c12780b50e52)))) (q (q (q (w 0x13e42f687450eaa 0x20c0588bdf000a 0x21e401987530bc6 0x141df40338e9e) (w 0x2d600283bc8107 0x39a05bc0051139 0x144b240b9800a 0x3060028afc8177)) (q (w 0x2aa2061c0051469 0x1458040c5800a 0x3260028ae2818f 0x27e2065c005061d) (w 0x1450340cd800a 0x3460028660819f 0x12aa06ac0051525 0x144ac40d9800a))) (q (q (w 0x3960028aca81c3 0xe72073c005159d 0x1429a40e9800a 0x3b600281a081d7) (w 0x15a078c005101d 0x140ad4057800a 0x3de00281ee81e7 0x81207cc0050489)) (q (w 0x1455b40fb800a 0x3fe0028ac881fb 0x41a04ac0050129 0x2bc0194005800a) (w 0x4066458a5c8067 0x1d02082c1bf0e81 0x7a43f941078302 0x1e603c87408213))))) (q (q (q (q (w 0x2da085c1b10e81 0x7a405d40b783d2 0x43661287408177 0x1d02088c7f50e81) (w 0x20b43a041199152 0x47e6cc87408237 0x1d02090c1e91035 0x291c3a040e181c2)) (q (w 0x49e6738740824b 0x1d02076c1e901d9 0x2fc3a040318062 0x4ae0f48188817f) (w 0x1d02099c2730e81 0x92c3a04137880e 0xee01d87408273 0x1d0209dc1e9076d))) (q (q (w 0x6743a04115822a 0x60f480008283 0x1d02042c0850e81 0x2343a040898112) (w 0x50e1c28740811b 0x1d02001c0030e81 0x443a0405380a6 0x10602087408023)) (q (w 0x17a40a2c00f0e95 0x8c3a180330293 0x21e422688628067 0x8c3a180330046) (w 0x1ba0a5c7470067 0x2ac07e406f9a96 0x3f601983b48157 0x3f20a6c48d1541)))) (q (q (q (w 0x2ac00441538252 0xee037803a8157 0xc920aac2e507c1 0xa6400381550256) (w 0x20dc20a8c1a800f 0x345c3d3868b0aae 0x122c2ab8db28257 0x4ac161835502ee)) (q (w 0x1d1c3a787550e92 0x556058875a8257 0xcec056800301f9 0x2c42f1899b14ea) (w 0xa0c2f4874b17be 0x2cc4aa400390f2 0xc4412e84eb06c6 0x1d24626848b07ce))) (q (q (w 0x1d6c1648d030006 0x2f7c0a580b10bc6 0xa0c2f4874b0e8a 0x340a001c74f0eaa) (w 0x178c109815503aa 0x2f7c001814b0e8a 0x1d2a001c1490eaa 0xc43c85e9089a)) (q (w 0x2b618283d08007 0x26a058c7890add 0x2654572409b850a 0xa04dc09b11ee) (w 0x1243a14003815e 0x37540018dd90566 0x1d0c02a8834815f 0x4443b40b38006)))))) (q (q (q (q (q (w 0x263c3a187590166 0x460018dd5015e 0xf2057c0030e85 0xe403140b38cba) (w 0x52609b862880c7 0x5240a8c15101f9 0xf6c00a83e90012 0x2cc279807b00c6)) (q (w 0x2f6c05780110cba 0xacc5d08cf482ab 0x2bc639802f02b3 0x414029415b82aa) (w 0x25c5e941058232 0x414094807901fa 0x440aa80af00f6 0x116c1ee401182b6))) (q (q (w 0x42c07283ef0272 0x2f4c08c8b771702 0x25e63982b31742 0x2bc639801102b1) (w 0x9540a8401182aa 0x31cc0308b81024e 0x440aa80af002a 0x4400a806102a6)) (q (w 0x4a4166808c8023 0x9455386990012 0x1d0c007803301c2 0x512046c0030022) (w 0x3dc07540e18bc2 0x5b40a0813718ae 0x47c070806307b6 0x37542798aa70252)))) (q (q (q (w 0x940078033011a 0x18e00180110e86 0x9601280310d31 0x4c4553804103e1) (w 0xc3a18025001e 0x4600880630066 0x3341a3402582ba 0x945ed403181d6)) (q (w 0x1061f48008804b 0x940088035121d 0x18e1598048806b 0x81c09e81291701) (w 0x1d6c12782c9026a 0x1d143aa80630316 0x31cc00880330eb2 0xd401280af03c2))) (q (q (w 0x25c03c805280c7 0x18c05780350052 0x11841f74029804a 0x31cc5e98b7700a7) (w 0x2e14130812680f3 0x18c226802900f2 0x2bc01a80250022 0xcc01d8876804b)) (q (w 0x46012800f0022 0x4940b687890291 0x10401840258022 0xc617281128053) (w 0x23dc058825902d9 0xa1416782610062 0xa45c2803d010e 0xf414282cf004a))))) (q (q (q (q (w 0x19746ea807b010e 0x11a2012c0af0022 0x2efc0b682b30f12 0x4439681150286) (w 0x16c057802518e6 0x4600880af004a 0x1ffc06880ed0011 0xcec3aa8b150786)) (q (w 0x2dc079838e804b 0x24ac46d83d30176 0xfa4012874f0826 0x1d642eb88770676) (w 0x2f845be40258e86 0x21dc02a80150eb6 0x1d1c3ac87430bae 0xc0198dd50e8a))) (q (q (w 0x21dc02a80008053 0x94014874f0bae 0xc3a18dd50022 0x601987470eb2) (w 0x4012c00f10ed 0xa632e80148003 0x15440d3805d0e8d 0x40c01084c1018a)) (q (w 0xbac01882b501ea 0x10c3aa800904c2 0x44019803906f2 0xc614c800100f6) (w 0x1d6c1098a950e99 0x52c3a78011006b 0x1d1401480af0062 0x422014c7550cba)))) (q (q (q (w 0x2a41b784b50582 0x2bc03d8cf514ea 0xc601480110002 0xde4021840f19e9) (w 0xa400080af00f6 0x1d5401a874e8077 0xc401d814b0e8a 0x264401b40318022)) (q (w 0x268c53b835b000e 0xa401882990546 0x4057807b0022 0xc62268cf48053) (w 0x263c01480358002 0x32419240298166 0x116c0168bc307ba 0x39c00480d31642))) (q (q (w 0x2a9c0f8800f00f6 0xe4055402d8d32 0x405781f100f6 0x38401440378066) (w 0x1c00e80088077 0xec15189a314ee 0x44019802d006e 0x3c00080af00f6)) (q (w 0x1bc27a40078052 0xcc0148007003b 0xb6c18640078002 0xeec199804c8053) (w 0xa603d82970052 0x2401487ff02c1 0x1d6c6d2831704c2 0x1d3c3a9836b0426)))))))) (q (q (q (q (q (q (q (w 0x19743a287470eaa 0x2bc03d803309e6 0xa600880070002 0x2413082eb046d) (w 0x2dd201bc07b0072 0xee1ee808300ae 0xf0c2ab89970c5d 0x19a44e989050586)) (q (w 0x5bc28885f500ca 0x2e8456180a900a2 0x5410982b319ea 0x1d4c1b581a90eb6) (w 0x1d143a387550e9e 0x2bc00080330052 0xa601a8011000e 0x13f40b986c90a31))) (q (q (w 0x19a40ca834d001a 0xb2412886f511ce 0xa400a875b049e 0x1d543a982130352) (w 0xc01987450e8e 0x4400380010bda 0x2bcc17d8a2c800f 0x36941ac8a7b08c6)) (q (w 0x1a6401c801e801b 0x9840698290803f 0x1ec00386990012 0xa601980af0002) (w 0xa4038845b0075 0x40038699154e 0x38400340298066 0xee0078bda806b)))) (q (q (q (w 0x7400380350052 0x1e0008033000e 0x2b9a014c0650169 0xd616d8007012a) (w 0xeec1d088f70035 0xd42798297061a 0x1ec16d8037018e 0x6e0038001015e)) (q (w 0xd6279807d0135 0x2b9447b80c51395 0x9841758cad05e2 0xe400482850132) (w 0xa4473403780f6 0x6e41ea820715be 0x19447340298a36 0xdc438180b50422))) (q (q (w 0x29d447b800900ae 0x9345ed811707d2 0xb243a6843714e6 0x197400d875b006a) (w 0x1ec05987530352 0x40038011015e 0x1d3c01987470e8a 0xd639d8cf48037)) (q (w 0x543a6814d0eb5 0x6c01a898f006e 0xcc3a287470e9e 0x6e00380af0002) (w 0xa201ac0010f6e 0x15dc3ad81a90592 0x169c4e580910ea6 0x1d143a380350aba))))) (q (q (q (q (w 0x4019801b07be 0xc72008c0070022 0x177c00f845b059e 0x7c403d8751005a) (w 0x6e5538d910d32 0x9fc02f8c65025d 0x34b401f8a7b02da 0x6c28d842908c6)) (q (w 0x7c455383e31b22 0x1c05780330d32 0x7400881310002 0x600080330022) (w 0x20dc61a804b07cd 0x177c3a8834f0d16 0x1d543a7875b0592 0xbc00087450e92))) (q (q (w 0x1e01e814b015e 0x4604e81570011 0x6e3ac804919e1 0x6c2ef80850ea1) (w 0x6e00382b3015e 0xb2437a82070179 0x1d1400d875b049e 0x1d543a787490792)) (q (w 0x2bc00080070296 0xd7c2e68d248037 0x760b785fd10da 0xe9c19380750a15) (w 0x2a3c0b7801d0e9a 0x59422887fb1126 0x1d6c2ef8cf50ea2 0x6a458a836b0eb2)))) (q (q (q (w 0x1d3c3a983c90036 0x1d140a587490eaa 0x1c01982b3015e 0x2f4c279401b8002) (w 0xff406c809f128a 0x2e0200ec2850592 0x4fc00e8bdb18e6 0x122c1f382070196)) (q (w 0x313437a87290e06 0x93c16482151662 0x1d4c1e480150eb6 0x1d1c3a487550e9e) (w 0x400380330e8a 0x1d6200ec01b015e 0xdac58a875b0256 0x1d543a787530792))) (q (q (w 0x743a287470e92 0x401980070036 0x1c3459887a4800f 0x2f7422680068037) (w 0x4d200ec7511baa 0x1d6c10382c9049e 0x31cc00a80090222 0x26ac5e980dd01be)) (q (w 0x1d543a287470bae 0xc3ac88770e86 0x58a00fc01d0066 0x109c0778729058e) (w 0x284381402981f2 0x340c3a68029179a 0x175c4d580670426 0x1d543a287470e92)))))) (q (q (q (q (q (w 0xc3ac88770e86 0x7427c80070002 0xc400fc01f0066 0x11341244029800e) (w 0x7c030803301e2 0xb600380290316 0x1a1437e811d0e99 0x1d14164801b069e)) (q (w 0x4b4347875b09de 0x4001842f0bd6 0xf40f085ed09f2 0xa40c5801f00c2) (w 0xb400380af003a 0x64029807e8037 0xb400d8bd300f2 0x40578029007a))) (q (q (w 0x66003801f003a 0x6e10988551049 0xb6003844d003d 0xcc16183550041) (w 0x33c053863c805f 0x1b40d48a73104a 0x1d14090875300d6 0x1a143fd86790e92)) (q (w 0xbc0a582131a2e 0x4078845d093a 0x7c00c898f09f2 0xa41428007003a) (w 0x2cec194819a806b 0x6cc2c188e71026 0x1a8c34286db0756 0x19b43fd83cd0352)))) (q (q (q (w 0x1c7409087030ea6 0x52c23087450e92 0xcc01a826d179a 0x1d2c2f684f90002) (w 0x64014898f005a 0xb6003801d003e 0xcc01084ad005d 0x1d144f8801a8043)) (q (w 0x52c078845d0042 0x1c00f898f005a 0x1e00c801d0052 0x1d3438180a10ea5) (w 0x45e687450e92 0xb40a58213000e 0x7400c8029131e 0x6601280078eaa))) (q (q (w 0x6e06b81070529 0x13d200ec03b000d 0x11840fa401f81e2 0x64010c033154e) (w 0x2fc6374029800e 0x10cc069800902da 0x49c00d8bf90282 0x4639893b17a6)) (q (w 0x1a64014801d001e 0xc00387430066 0xb607080068037 0x29ca017c01d131e) (w 0x19d436a864512a2 0x7c4006875b09d6 0xcc3a287530d32 0x3c1478bf9049a))))) (q (q (q (q (w 0x1564691801b0002 0x343ad802f0ea6 0x1d5400e81f1005a 0x6400187430d32) (w 0x3fa007c0070066 0xa141c3800908c6 0x14dc275874d06c6 0x19ac48b86771226)) (q (w 0x1564007816f151e 0x348c01787530352 0x6c00087490e8a 0x7c4016800d0eb6) (w 0x1d0c34c8755003a 0x1c01980190006 0x640198029003e 0xff402c4007800e))) (q (q (w 0x21dc51f848b07ce 0x1d143ac875b0592 0x54019874f0e8e 0x1dc396898f001b) (w 0x20d2007c0071baa 0x374c50c87050ff2 0x1c00780d7004e 0x3e00187430eb2)) (q (w 0x1d642eb89ab0019 0x1c43b8101001b 0x83c1a98bf08033 0x6400dc0c3030e) (w 0x3c6ea88770202 0x3e0018743000e 0x6c007814f0019 0x51c0a78dd510ee)))) (q (q (q (w 0x360018743001e 0x1d0c003872d00b5 0x3682007cdd50006 0xa143fc875b063e) (w 0x36a43a682c30592 0x340c22481a90692 0xf2c2ed874b0bae 0x1d6400380770e9e)) (q (w 0x2f343a48dd50e8a 0x1d1c00782110002 0x66019800d0e06 0x26ac34287fb0275) (w 0x2f3400c80ef119e 0x1d640068703001e 0x3600080330e8e 0x6607a834313e1))) (q (q (w 0xc1c14f849509ad 0x83441b868512f2 0x209433f86790412 0x3e43a78019055a) (w 0x36c0d48da90e06 0x1d642eb88771a06 0x43a480030e86 0x1d143a38729058e)) (q (w 0x19c01540198066 0xab407a89f1000a 0x19e441b8d030352 0x1a2c2eb88771356) (w 0x6407786e90d0a 0x1ca4163800f1baa 0xc3a18759001a 0x9401987470e8a))))))) (q (q (q (q (q (w 0x224c0348874800b 0xa8414e8221032e 0x2c9c0e486bf0d6a 0x18a416484d904d6) (w 0x2f84044874d021a 0xcf409182cf0eb6 0x177c01e80ad088e 0xcc3a387450af6)) (q (w 0x1c743a880010e92 0xc3a1800708aa 0x360028ccd000a 0x43a007c4550e39) (w 0x29d41a180a50952 0x2b4039800901be 0x1d0c0458005000e 0x261fe80010006))) (q (q (w 0x1a14104820d009d 0x19fc33c8b37106e 0x93405182a901ea 0x13cc3a982010352) (w 0x3400787490012 0xb2400187430116 0x1d3c2ef80ad0eb6 0x1400380010ea2)) (q (w 0x2601987470e8a 0x6616482091279 0x1c0c10385570849 0x21bc5de8a850c2e) (w 0x11c35f86b70d1a 0xb2402282a10032 0x1d6c004874d17c2 0x1d3c2ef80ad088e)))) (q (q (q (w 0x1d2401987470e8a 0x3400787510002 0x142268007000a 0x4cc0b6400997b6) (w 0x45463981430566 0x1c28d80af0236 0x17ec2fe8170801b 0x2f341e1800b0422)) (q (w 0x24404084290e06 0xcc3a38745000e 0x42005c0010e92 0x4a007c51b0126) (w 0xacc0d48bbf02de 0x463ad82c90ea6 0x126c1f3800f0e51 0x11343ad874f1542))) (q (q (w 0x2c67a8011011e 0x140048007001a 0x1d1c3a280030e86 0x7cc63c400b8066) (w 0x263c639810d002a 0x5343a6400d875e 0xf943a7842301d2 0x1c0c50c895707e2)) (q (w 0x543ad82c91b52 0x263c1d7800d0352 0x1d1c3a4800b1a06 0xcc00487430e8a) (w 0x1400380010006 0x5b2004c0e10003 0x2f641d780170842 0x2412080fb0d32))))) (q (q (q (q (w 0x4c40a287430042 0xc01980050002 0xe0608001800e 0x2002c0b90001) (w 0x166c000400781aa 0x2e1bb80008013 0x2006c2350001 0x197400240018832)) (q (w 0x463968004801f 0x1d4c3a680e30e05 0x1d543ad813d0e9e 0x562c380048027) (w 0x4400a8c730019 0x2a43f3400f801e 0x84c16a86f48023 0x360be800c802b))) (q (q (w 0x2c40981a70321 0xb4c394868d0cde 0x5437283e705a2 0x15643f28db30f4e) (w 0x1d6400680030eb6 0xa0c3a781a5162a 0x84c00387530e92 0x1d542c380230e8e)) (q (w 0x1cb401884f9001e 0xf141e3400b8cba 0x146c0008b0f192a 0x161c0058003010e) (w 0x236a000c65d0e5a 0x113400180130012 0x8c3f380510022 0x42c380070566)))) (q (w 0x1cec396400399ea 0x197467a80030002 0x501c2 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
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
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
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
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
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
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h59 h79 h92 h95 h108 h119 h123 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u44 := (R u108 Z2223 108)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have u114 := (R (R Z3974 u15 15) u79 79)
  have good : Claims4 f s2521952 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R Z1179 u95 95) u119 119),Z2093,(R u127 Z3161 127)⟩,⟨(R Z350 u79 79),(R Z1337 u92 92),Z2324,Z3596⟩,⟨Z650,Z1606,Z2630,Z3896⟩,⟨Z960,(R Z1899 u97 97),(R (R Z2883 u55 55) u64 64),Z4056⟩⟩,⟨⟨(R u65 Z129 65),Z1205,(R u98 Z2152 98),Z3222⟩,⟨Z404,Z1411,Z2358,Z3682⟩,⟨Z710,(R u98 Z1736 98),Z2681,Z3928⟩,⟨(R u82 Z1000 82),(R u98 Z1950 98),Z2946,Z4105⟩⟩,⟨⟨(R u65 Z227 65),Z1228,Z2214,Z3335⟩,⟨Z471,(R Z1499 u95 95),Z2381,Z3765⟩,⟨Z795,Z1792,Z2735,(R (R Z3963 u15 15) u79 79)⟩,⟨Z1069,(R Z2010 u119 119),Z2994,Z4129⟩⟩,⟨⟨Z293,Z1277,(R u108 Z2268 108),Z3498⟩,⟨(R Z559 u79 79),Z1533,(R u108 Z2466 108),Z3830⟩,⟨(R Z828 u79 79),(R u98 Z1841 98),Z2782,Z4030⟩,⟨(R u82 Z1119 82),Z2046,(R u63 (R u59 Z3030 59) 63),Z4161⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1184,Z2103,(R u127 Z3165 127)⟩,⟨Z378,(R u59 Z1356 59),Z2328,Z3617⟩,⟨Z654,(R (R Z1630 u31 31) u64 64),(R Z2643 u119 119),Z3902⟩,⟨(R Z964 u81 81),(R Z1904 u97 97),Z2901,Z4063⟩⟩,⟨⟨Z175,Z1213,(R u98 Z2160 98),(R Z3226 u128 128)⟩,⟨(R u1 Z424 1),(R (R Z1469 u31 31) u61 61),Z2364,Z3733⟩,⟨Z720,Z1751,Z2693,(R (R Z3940 u15 15) u79 79)⟩,⟨Z1038,(R (R Z1982 u47 47) u55 55),Z2957,Z4111⟩⟩,⟨⟨(R u65 Z237 65),Z1233,(R u108 Z2253 108),Z3378⟩,⟨Z497,Z1504,(R u127 Z2420 127),Z3793⟩,⟨Z815,Z1799,Z2745,(R (R Z3969 u15 15) u79 79)⟩,⟨Z1076,Z2019,Z3001,Z4136⟩⟩,⟨⟨Z310,Z1288,(R u108 Z2275 108),Z3536⟩,⟨Z579,Z1538,(R Z2485 u128 128),Z3852⟩,⟨(R u82 Z907 82),Z1872,Z2789,Z4039⟩,⟨Z1129,Z2053,(R u63 (R u59 Z3037 59) 63),Z4167⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1190,(R Z2114 u97 97),(R (R Z3198 u61 61) u64 64)⟩,⟨Z393,(R (R (R Z1390 u92 92) u95 95) u123 123),Z2339,Z3632⟩,⟨(R Z666 u79 79),(R (R (R Z1655 u92 92) u95 95) u128 128),Z2647,Z3908⟩,⟨(R u18 Z972 18),(R u98 Z1936 98),(R (R Z2909 u119 119) u128 128),Z4069⟩⟩,⟨⟨(R Z191 u66 66),Z1217,(R u108 Z2197 108),(R u127 Z3255 127)⟩,⟨(R u65 Z446 65),Z1478,Z2369,Z3741⟩,⟨Z777,Z1777,Z2710,Z3949⟩,⟨Z1052,Z1993,(R Z2961 u123 123),Z4118⟩⟩,⟨⟨(R Z272 u2 2),Z1262,(R u108 Z2257 108),Z3451⟩,⟨(R Z510 u66 66),Z1513,Z2435,Z3806⟩,⟨Z819,(R u98 Z1826 98),(R Z2750 u119 119),(R (R Z3975 u15 15) u79 79)⟩,⟨(R u18 Z1094 18),Z2031,(R Z3015 u114 114),Z4140⟩⟩,⟨⟨Z330,(R u18 Z1302 18),(R (R Z2300 u47 47) u61 61),Z3546⟩,⟨(R u108 Z606 108),Z1542,Z2525,Z3873⟩,⟨Z935,Z1882,Z2799,Z4045⟩,⟨(R (R Z1153 u31 31) u55 55),Z2057,(R u59 Z3075 59),(R (R Z1153 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1198,(R u34 Z2125 34),Z3208⟩,⟨Z400,Z1400,Z2344,Z3651⟩,⟨Z671,(R u34 Z1719 34),(R Z2671 u50 50),Z3914⟩,⟨(R u18 Z984 18),(R u98 Z1943 98),Z2922,Z4077⟩⟩,⟨⟨(R u1 Z213 1),Z1224,(R u108 Z2203 108),Z3321⟩,⟨(R u65 Z452 65),(R Z1495 u95 95),Z2376,Z3761⟩,⟨Z791,Z1782,(R (R Z2726 u55 55) u61 61),Z3957⟩,⟨Z1059,Z2006,Z2966,Z4122⟩⟩,⟨⟨Z281,Z1268,(R u108 Z2262 108),Z3489⟩,⟨Z547,Z1528,(R (R Z2459 u47 47) u64 64),Z3817⟩,⟨Z823,(R u98 Z1837 98),Z2755,(R (R Z3979 u15 15) u79 79)⟩,⟨(R u82 Z1109 82),Z2042,(R u63 (R u59 Z3023 59) 63),Z4156⟩⟩,⟨⟨Z342,(R u82 Z1323 82),Z2315,Z3589⟩,⟨Z628,Z1549,Z2594,Z3878⟩,⟨Z950,Z1892,(R Z2805 u114 114),Z4050⟩,⟨Z1158,Z2063,(R u127 Z3151 127),Z1158⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z1180 u95 95) u119 119),Z2096,(R u127 Z3162 127)⟩,⟨(R Z351 u79 79),Z1341,Z2325,Z3613⟩,⟨Z651,Z1620,Z2636,(R (R Z3897 u15 15) u79 79)⟩,⟨Z961,(R Z1900 u97 97),(R (R Z2884 u55 55) u64 64),Z4059⟩⟩,⟨⟨(R u65 Z130 65),Z1210,(R u108 (R u98 Z2154 98) 108),Z3223⟩,⟨Z405,Z1413,Z2361,Z3686⟩,⟨Z717,(R u98 Z1739 98),Z2682,Z3931⟩,⟨(R u82 Z1009 82),Z1955,Z2947,Z4108⟩⟩,⟨⟨(R u65 Z231 65),Z1230,(R Z2222 u123 123),Z3337⟩,⟨Z472,Z1500,(R u127 Z2411 127),Z3767⟩,⟨Z796,(R Z1794 u97 97),Z2736,(R (R Z3964 u15 15) u79 79)⟩,⟨(R Z1070 u81 81),Z2011,Z2995,Z4131⟩⟩,⟨⟨(R Z296 u66 66),Z1280,(R u108 Z2269 108),Z3505⟩,⟨(R Z560 u79 79),Z1534,(R u108 Z2468 108),Z3831⟩,⟨(R u18 Z891 18),Z1852,Z2783,Z4034⟩,⟨(R u82 Z1120 82),Z2047,(R u63 (R u59 Z3031 59) 63),Z4163⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z1186,Z2106,(R u127 Z3166 127)⟩,⟨Z387,Z1381,Z2329,Z3618⟩,⟨Z663,(R (R Z1631 u31 31) u64 64),(R Z2644 u123 123),Z3903⟩,⟨(R Z966 u81 81),Z1905,Z2904,Z4064⟩⟩,⟨⟨Z184,Z1214,(R u98 Z2161 98),(R Z3227 u128 128)⟩,⟨(R u65 Z437 65),(R (R Z1470 u31 31) u61 61),Z2365,Z3735⟩,⟨Z721,Z1752,(R Z2696 u114 114),Z3944⟩,⟨(R Z1044 u17 17),(R (R Z1983 u47 47) u55 55),Z2958,Z4112⟩⟩,⟨⟨(R u65 Z238 65),Z1234,(R u108 Z2254 108),Z3397⟩,⟨Z498,Z1507,(R u127 Z2422 127),Z3800⟩,⟨Z816,(R u34 Z1802 34),(R Z2747 u119 119),(R (R Z3970 u15 15) u79 79)⟩,⟨(R u18 Z1082 18),Z2020,Z3003,Z4137⟩⟩,⟨⟨Z316,(R u18 Z1290 18),Z2276,Z3538⟩,⟨(R u108 Z595 108),Z1539,Z2488,Z3854⟩,⟨(R u82 Z910 82),(R Z1874 u33 33),Z2793,Z4040⟩,⟨Z1132,Z2054,(R u59 Z3042 59),Z1132⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1191,(R Z2115 u97 97),(R (R Z3199 u61 61) u64 64)⟩,⟨Z395,(R (R Z1391 u92 92) u123 123),Z2341,Z3641⟩,⟨(R Z667 u79 79),(R (R Z1656 u95 95) u128 128),Z2652,Z3909⟩,⟨(R u18 Z973 18),(R u98 Z1937 98),(R (R Z2910 u119 119) u128 128),Z4070⟩⟩,⟨⟨(R u1 Z205 1),Z1218,(R u108 Z2198 108),(R (R u127 (R (R (R Z3263 u95 95) u119 119) u123 123) 127) u128 128)⟩,⟨(R u65 Z447 65),Z1479,Z2370,Z3756⟩,⟨Z788,Z1778,(R (R Z2721 u55 55) u61 61),Z3950⟩,⟨Z1053,Z1999,(R Z2962 u123 123),Z4119⟩⟩,⟨⟨Z275,Z1264,(R u108 Z2258 108),Z3452⟩,⟨Z541,Z1515,Z2450,Z3808⟩,⟨Z820,(R u108 (R u98 Z1827 98) 108),Z2751,(R (R Z3976 u15 15) u79 79)⟩,⟨(R u82 Z1103 82),Z2039,(R Z3016 u114 114),Z4153⟩⟩,⟨⟨Z332,(R u18 Z1303 18),Z2303,Z3553⟩,⟨(R Z612 u92 92),Z1545,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3874⟩,⟨(R Z941 u17 17),Z1886,(R Z2801 u114 114),Z4046⟩,⟨(R (R Z1154 u31 31) u55 55),Z2059,(R u59 Z3080 59),(R (R Z1154 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1200,(R u108 (R u98 Z2145 98) 108),Z3210⟩,⟨Z401,Z1401,Z2345,Z3652⟩,⟨Z694,(R u34 Z1720 34),Z2678,Z3917⟩,⟨(R u18 Z985 18),(R u98 Z1944 98),(R u59 Z2928 59),Z4078⟩⟩,⟨⟨(R u65 Z221 65),Z1225,(R u108 Z2205 108),Z3325⟩,⟨Z455,(R Z1496 u95 95),Z2377,Z3762⟩,⟨Z792,Z1789,Z2731,Z3958⟩,⟨Z1063,(R Z2007 u119 119),Z2978,Z4123⟩⟩,⟨⟨Z282,Z1271,(R u108 Z2265 108),Z3491⟩,⟨Z548,Z1529,(R (R (R Z2460 u44 44) u47 47) u64 64),Z3826⟩,⟨(R Z824 u79 79),(R u98 Z1838 98),(R Z2776 u50 50),(R (R Z3980 u15 15) u79 79)⟩,⟨(R u82 Z1113 82),Z2043,(R u63 (R u59 Z3024 59) 63),Z4157⟩⟩,⟨⟨Z345,(R u82 Z1331 82),Z2317,Z3591⟩,⟨Z637,Z1550,(R u59 Z2602 59),Z3879⟩,⟨Z951,Z1893,Z2859,Z4053⟩,⟨Z1161,Z2064,(R u127 Z3152 127),Z1161⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z1181 u95 95) u119 119),Z2100,(R u127 Z3163 127)⟩,⟨Z353,(R u59 Z1345 59),Z2326,Z3614⟩,⟨Z652,(R (R Z1628 u31 31) u64 64),(R (R Z2641 u119 119) u123 123),Z3900⟩,⟨Z962,(R Z1901 u97 97),Z2897,Z4060⟩⟩,⟨⟨Z139,Z1211,(R u108 (R u98 Z2157 98) 108),(R Z3224 u128 128)⟩,⟨(R u1 Z415 1),Z1447,Z2362,Z3688⟩,⟨Z718,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2690,Z3935⟩,⟨(R Z1021 u92 92),Z1958,Z2948,Z4109⟩⟩,⟨⟨(R u65 Z232 65),Z1231,(R u108 Z2250 108),Z3339⟩,⟨Z486,Z1501,(R u127 Z2414 127),Z3773⟩,⟨Z797,(R Z1795 u97 97),Z2743,(R (R Z3965 u15 15) u79 79)⟩,⟨(R Z1072 u81 81),Z2016,Z2997,Z4132⟩⟩,⟨⟨Z300,(R Z1282 u81 81),(R u108 Z2270 108),Z3517⟩,⟨(R Z564 u79 79),Z1535,(R u108 Z2472 108),Z3832⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1854,Z2787,Z4035⟩,⟨(R u82 Z1121 82),Z2051,(R u63 (R u59 Z3035 59) 63),Z4164⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1187,Z2109,Z3175⟩,⟨Z388,(R (R Z1388 u92 92) u95 95),Z2332,Z3619⟩,⟨Z664,Z1646,(R (R Z2645 u119 119) u123 123),Z3906⟩,⟨(R Z967 u81 81),(R u34 Z1912 34),(R (R Z2906 u119 119) u128 128),Z4067⟩⟩,⟨⟨Z185,Z1215,(R u98 Z2163 98),Z3228⟩,⟨(R u65 Z440 65),(R (R Z1471 u31 31) u61 61),Z2367,Z3738⟩,⟨Z722,Z1763,(R Z2697 u114 114),Z3945⟩,⟨(R Z1048 u17 17),(R (R Z1984 u47 47) u55 55),(R Z2959 u123 123),Z4113⟩⟩,⟨⟨(R u65 Z239 65),Z1235,(R u108 Z2255 108),Z3399⟩,⟨Z504,Z1509,(R u127 Z2425 127),Z3801⟩,⟨Z817,(R u34 Z1811 34),(R Z2748 u119 119),(R (R Z3971 u15 15) u79 79)⟩,⟨(R u18 Z1083 18),Z2021,Z3004,Z4138⟩⟩,⟨⟨Z319,(R u18 Z1297 18),(R (R Z2297 u47 47) u61 61),Z3542⟩,⟨Z596,Z1540,Z2499,Z3866⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1880,Z2794,Z4041⟩,⟨Z1141,Z2055,Z3071,Z1141⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1192,(R Z2116 u97 97),(R (R Z3200 u61 61) u64 64)⟩,⟨Z398,(R (R (R Z1392 u92 92) u95 95) u123 123),Z2342,Z3642⟩,⟨(R Z668 u79 79),(R (R (R Z1657 u92 92) u95 95) u128 128),Z2653,Z3912⟩,⟨(R u18 Z974 18),(R u98 Z1938 98),(R Z2911 u128 128),Z4074⟩⟩,⟨⟨(R u1 Z206 1),Z1222,(R u108 Z2200 108),Z3317⟩,⟨(R u65 Z449 65),Z1480,Z2374,Z3758⟩,⟨Z789,Z1779,(R (R Z2722 u55 55) u61 61),Z3951⟩,⟨Z1057,Z2002,(R Z2964 u123 123),Z4120⟩⟩,⟨⟨Z276,Z1265,(R u108 Z2259 108),Z3458⟩,⟨Z542,Z1516,(R (R (R Z2456 u44 44) u47 47) u64 64),Z3809⟩,⟨Z821,(R u98 Z1828 98),(R Z2752 u119 119),(R (R Z3977 u15 15) u79 79)⟩,⟨(R u82 Z1107 82),Z2040,(R Z3017 u114 114),Z4154⟩⟩,⟨⟨Z333,(R u82 Z1319 82),Z2304,Z3560⟩,⟨Z618,Z1546,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3875⟩,⟨Z948,Z1887,(R Z2802 u114 114),Z4048⟩,⟨(R (R Z1155 u31 31) u55 55),Z2061,(R u108 Z3111 108),(R (R Z1155 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1201,(R u98 Z2148 98),Z3220⟩,⟨Z402,Z1406,Z2356,Z3661⟩,⟨Z701,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2679,(R (R Z3919 u15 15) u79 79)⟩,⟨(R u82 Z997 82),(R u98 Z1948 98),Z2943,Z4103⟩⟩,⟨⟨(R u65 Z225 65),Z1226,Z2209,Z3327⟩,⟨Z459,(R Z1497 u95 95),Z2378,Z3763⟩,⟨Z793,Z1790,Z2733,Z3959⟩,⟨Z1064,(R Z2008 u119 119),(R Z2989 u50 50),Z4124⟩⟩,⟨⟨Z287,Z1273,(R u108 Z2266 108),Z3495⟩,⟨Z554,Z1530,(R u108 Z2462 108),Z3827⟩,⟨(R Z825 u79 79),(R u108 (R u98 Z1839 98) 108),(R Z2778 u50 50),Z4019⟩,⟨(R u82 Z1114 82),Z2044,(R u63 (R u59 Z3025 59) 63),Z4158⟩⟩,⟨⟨(R Z347 u79 79),(R u82 Z1332 82),Z2319,Z3594⟩,⟨Z638,Z1551,(R u59 Z2603 59),Z3881⟩,⟨Z952,Z1894,(R (R Z2880 u55 55) u64 64),Z4054⟩,⟨(R Z1176 u95 95),(R Z2088 u33 33),(R u127 Z3153 127),(R Z1176 u95 95)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1182,Z2102,(R u127 Z3164 127)⟩,⟨Z377,(R u59 Z1350 59),Z2327,Z3615⟩,⟨Z653,(R (R Z1629 u31 31) u64 64),(R (R Z2642 u119 119) u123 123),Z3901⟩,⟨Z963,(R Z1903 u97 97),Z2898,Z4061⟩⟩,⟨⟨Z172,Z1212,(R u108 (R u98 Z2158 98) 108),(R Z3225 u128 128)⟩,⟨(R u1 Z423 1),Z1455,Z2363,Z3704⟩,⟨Z719,Z1746,Z2691,Z3936⟩,⟨Z1023,(R (R Z1979 u47 47) u55 55),Z2956,Z4110⟩⟩,⟨⟨(R u65 Z233 65),Z1232,(R u108 Z2252 108),Z3341⟩,⟨Z488,Z1503,(R u127 Z2416 127),Z3774⟩,⟨Z814,(R Z1796 u97 97),Z2744,(R (R Z3966 u15 15) u79 79)⟩,⟨(R Z1074 u81 81),Z2017,Z2998,Z4135⟩⟩,⟨⟨Z307,(R Z1286 u81 81),(R u108 Z2271 108),Z3525⟩,⟨Z565,Z1536,(R u108 Z2479 108),Z3849⟩,⟨(R u82 Z906 82),Z1866,Z2788,Z4038⟩,⟨Z1126,Z2052,(R u63 (R u59 Z3036 59) 63),Z4165⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1189,(R Z2112 u97 97),Z3177⟩,⟨Z389,(R (R (R Z1389 u92 92) u95 95) u123 123),Z2333,Z3620⟩,⟨(R Z665 u79 79),(R (R (R Z1654 u92 92) u95 95) u128 128),(R (R Z2646 u119 119) u123 123),Z3907⟩,⟨Z970,(R u98 Z1932 98),(R (R Z2907 u119 119) u128 128),Z4068⟩⟩,⟨⟨(R Z190 u66 66),Z1216,Z2170,(R Z3229 u128 128)⟩,⟨(R u65 Z443 65),(R (R Z1473 u31 31) u61 61),Z2368,Z3739⟩,⟨Z723,(R Z1770 u33 33),(R Z2699 u114 114),Z3946⟩,⟨Z1051,Z1986,(R Z2960 u123 123),Z4115⟩⟩,⟨⟨Z244,(R Z1259 u17 17),(R u108 Z2256 108),Z3445⟩,⟨(R Z509 u66 66),Z1510,(R Z2430 u79 79),Z3803⟩,⟨Z818,(R Z1824 u44 44),(R Z2749 u119 119),(R (R Z3972 u15 15) u79 79)⟩,⟨(R u18 Z1089 18),Z2028,Z3007,Z4139⟩⟩,⟨⟨Z329,(R u18 Z1299 18),(R (R Z2299 u47 47) u61 61),Z3543⟩,⟨(R u108 Z598 108),Z1541,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3868⟩,⟨Z917,Z1881,Z2795,Z4044⟩,⟨(R (R Z1151 u31 31) u55 55),Z2056,(R u59 Z3073 59),(R (R Z1151 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1197,Z2117,(R (R Z3201 u61 61) u64 64)⟩,⟨Z399,(R (R Z1393 u95 95) u123 123),Z2343,Z3644⟩,⟨(R Z670 u79 79),(R (R Z1658 u92 92) u128 128),Z2665,Z3913⟩,⟨(R u18 Z981 18),(R u98 Z1942 98),Z2912,Z4075⟩⟩,⟨⟨(R u1 Z211 1),Z1223,(R u108 Z2201 108),Z3319⟩,⟨(R u65 Z450 65),(R Z1494 u95 95),Z2375,Z3759⟩,⟨Z790,Z1780,(R (R Z2724 u55 55) u61 61),Z3952⟩,⟨Z1058,(R Z2005 u119 119),Z2965,Z4121⟩⟩,⟨⟨Z277,Z1267,(R u108 Z2261 108),Z3488⟩,⟨Z546,Z1527,(R (R (R Z2458 u44 44) u47 47) u64 64),Z3813⟩,⟨Z822,(R u108 (R u98 Z1836 98) 108),Z2753,(R (R Z3978 u15 15) u79 79)⟩,⟨(R u82 Z1108 82),Z2041,(R u63 (R u59 Z3019 59) 63),Z4155⟩⟩,⟨⟨Z336,(R u82 Z1322 82),Z2313,Z3561⟩,⟨Z625,Z1548,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3877⟩,⟨Z949,Z1888,(R Z2804 u114 114),Z4049⟩,⟨Z1156,Z2062,(R (R (R Z3119 u92 92) u123 123) u128 128),Z1156⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1202,(R u98 Z2151 98),Z3221⟩,⟨Z403,Z1407,Z2357,Z3680⟩,⟨Z707,(R u98 Z1735 98),Z2680,Z3924⟩,⟨(R u82 Z999 82),(R u98 Z1949 98),Z2945,Z4104⟩⟩,⟨⟨(R u65 Z226 65),Z1227,Z2211,Z3328⟩,⟨Z460,Z1498,Z2379,Z3764⟩,⟨Z794,Z1791,Z2734,Z3960⟩,⟨Z1065,(R Z2009 u119 119),Z2992,Z4128⟩⟩,⟨⟨Z288,Z1274,(R u108 Z2267 108),Z3496⟩,⟨Z558,Z1532,Z2465,Z3829⟩,⟨(R Z827 u79 79),(R u108 (R u98 Z1840 98) 108),Z2781,Z4025⟩,⟨(R u82 Z1115 82),Z2045,(R u63 (R u59 Z3029 59) 63),Z4160⟩⟩,⟨⟨(R Z348 u79 79),(R u82 Z1334 82),Z2323,Z3595⟩,⟨(R Z639 u15 15),Z1552,Z2624,Z3895⟩,⟨Z953,Z1898,(R (R Z2881 u55 55) u64 64),Z4055⟩,⟨(R (R Z1177 u95 95) u119 119),Z2091,(R u127 Z3154 127),(R (R Z1177 u95 95) u119 119)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
