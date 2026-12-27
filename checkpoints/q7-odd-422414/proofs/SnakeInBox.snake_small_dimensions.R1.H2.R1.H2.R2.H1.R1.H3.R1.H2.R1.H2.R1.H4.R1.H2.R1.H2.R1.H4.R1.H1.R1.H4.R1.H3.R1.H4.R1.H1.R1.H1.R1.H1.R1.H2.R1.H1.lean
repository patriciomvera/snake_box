import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2457734 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 1581233) (lf 1558296054712582170) (lf 3211625)) (node (lf 86321931657363) (lf 136901614297241) (lf 1859683) (lf 133051511095326)) (node (lf 102815008776331) (lf 1630279) (lf 139104664576213) (lf 102815008776331)) (node (lf 1482921) (lf 1089990970819895442) (lf 3522841) (lf 1482921))) (node (node (lf 10134610055) (lf 133602945163411) (lf 68725718605909) (lf 3449251)) (node (lf 47830836371463) (lf 103916399648939) (lf 16712016073) (lf 136351925076026)) (node (lf 8117288054694580748428) (lf 15638077641) (lf 16577880279) (lf 8117288054694580748428)) (node (lf 7046832169) (lf 9003002018649834406036) (lf 3309867) (lf 7046832169))) (node (node (lf 11476787339) (lf 12685090997) (lf 123709890928797) (lf 1753174)) (node (lf 7895918115861830975622) (lf 68723839311901) (lf 1941677) (lf 136354475212896)) (node (lf 720663361889681550) (lf 14832738507) (lf 1121531562716496056) (lf 720663361889681550)) (node (lf 12550758539) (lf 1777753) (lf 3408193) (lf 12550758539))) (node (node (lf 5570207763) (lf 1107986675685179542) (lf 1843297) (lf 138548666662936)) (node (lf 50031738724379) (lf 7084401006900703232156) (lf 1666395641519685682) (lf 50031738724379)) (node (lf 88521357631641) (lf 15101206733) (lf 2015454) (lf 88521357631641)) (node (lf 12684992653) (lf 136904298930389) (lf 3359067) (lf 12684992653)))) (node (node (node (lf 9799024774) (lf 63225878470707) (lf 122610245066955) (lf 3342701)) (node (lf 117110136348821) (lf 106115288604825) (lf 16577798311) (lf 105565330604086)) (node (lf 6862900449933387776138) (lf 14430036103) (lf 139104933028021) (lf 6862900449933387776138)) (node (lf 161630893957126) (lf 7852433491) (lf 3408159) (lf 161630893957126))) (node (node (lf 13355901063) (lf 1089973376486105234) (lf 68725987057741) (lf 3219847)) (node (lf 100615582834835) (lf 103366643826842) (lf 136904835670185) (lf 133053792796736)) (node (lf 8117414157133615890572) (lf 15638012041) (lf 16577650871) (lf 8117414157133615890572)) (node (lf 15637749927) (lf 1540279456911474710) (lf 3359031) (lf 15637749927))) (node (node (lf 13624500363) (lf 16443220149) (lf 139103053717661) (lf 2031736)) (node (lf 84628054252200188107210760) (lf 103916399665309) (lf 16980484269) (lf 84628054252200188107210760)) (node (lf 999886538786652302) (lf 15906611405) (lf 1711436585663037532) (lf 999886538786652302)) (node (lf 3288703019) (lf 66526426882073) (lf 3547567) (lf 3288703019))) (node (node (lf 3422773267) (lf 35737953558553) (lf 1585320401054597152) (lf 105563585773596)) (node (lf 50031738740763) (lf 1441187618913452064) (lf 1108019665060905138) (lf 50031738740763)) (node (lf 123705863954585) (lf 50033618231379) (lf 3293443) (lf 123705863954585)) (node (lf 11879669903) (lf 123709622395033) (lf 3539291) (lf 11879669903)))) (node (node (node (lf 1543626759) (lf 102816619602099) (lf 999920078253867162) (lf 3424627)) (node (lf 30238650343447) (lf 7084382990303170461848) (lf 127558517047462) (lf 133053121708086)) (node (lf 8043618171440365453450) (lf 7047094345) (lf 1135043461982863540) (lf 8043618171440365453450)) (node (lf 11342766215) (lf 14564368595) (lf 3178789) (lf 11342766215))) (node (node (lf 109962438189190) (lf 4094107701) (lf 123709890978005) (lf 3539325)) (node (lf 100615582834823) (lf 35738222026805) (lf 15839543466) (lf 123159664394326)) (node (lf 1288047087694594062) (lf 14698520779) (lf 1693419988130267192) (lf 1288047087694594062)) (node (lf 15637881001) (lf 119311441748167) (lf 3522871) (lf 15637881001))) (node (node (lf 2080497675) (lf 1396146674501828630) (lf 9298154428528259072156) (lf 100065759117336)) (node (lf 7969822186296669536392) (lf 139100906021021) (lf 15839592656) (lf 7969822186296669536392)) (node (lf 53328528793629) (lf 663567) (lf 139104664527069) (lf 53328528793629)) (node (lf 7315365933) (lf 66526426767385) (lf 3293509) (lf 7315365933))) (node (node (lf 12013707411) (lf 66524816023577) (lf 123710025113761) (lf 136349911810076)) (node (lf 87421711769739) (lf 106115490054304) (lf 66528306159701) (lf 87421711769739)) (node (lf 123708011454621) (lf 12470404365078758055954) (lf 3514795) (lf 123708011454621)) (node (lf 11812552846) (lf 8265118743802991411352) (lf 3375457) (lf 11812552846)))) (node (node (node (lf 4765048839) (lf 133603213615283) (lf 53332555817045) (lf 3342709)) (node (lf 30238650327059) (lf 1414163272303001642) (lf 197919140020264) (lf 117660227125306)) (node (lf 85837127663781805736280076) (lf 14027399367) (lf 16712130803) (lf 85837127663781805736280076)) (node (lf 12282290311) (lf 16443449557) (lf 3162407) (lf 12282290311))) (node (node (lf 2885902347) (lf 12416622771) (lf 139103053766869) (lf 1294366)) (node (lf 118209782145171) (lf 68723570860077) (lf 1941613) (lf 133055537627226)) (node (lf 122606352326799) (lf 6241787981) (lf 136905641238713) (lf 122606352326799)) (node (lf 12550774955) (lf 9076798002144061571270) (lf 3506491) (lf 12550774955))) (node (node (lf 86871016292486) (lf 101717107957911) (lf 14967070935) (lf 119856968712216)) (node (lf 32437673631771) (lf 139101174472877) (lf 1990771) (lf 32437673631771)) (node (lf 35736342732825) (lf 581647) (lf 139104597409980) (lf 35736342732825)) (node (lf 15906218155) (lf 136904298930391) (lf 3359063) (lf 15906218155))) (node (node (lf 12013756563) (lf 136901614297269) (lf 1013431976714764448) (lf 105563719991326)) (node (lf 102814874558603) (lf 1679561) (lf 13724936103172250435636) (lf 102814874558603)) (node (lf 1008911880453062808) (lf 133605361377491) (lf 3178773) (lf 1008911880453062808)) (node (lf 12953460909) (lf 1794139) (lf 3514795) (lf 12953460909))))) (node (node (node (node (lf 1138823) (lf 12953460909) (lf 1558295504352788506) (lf 3309929)) (node (lf 99516071190675) (lf 106115288703129) (lf 2900067) (lf 136350046027806)) (node (lf 120407194820747) (lf 5839069255) (lf 139104664576181) (lf 120407194820747)) (node (lf 1482925) (lf 1089990970954113170) (lf 3391773) (lf 1482925))) (node (node (lf 11208351879) (lf 133603213598867) (lf 68725718605901) (lf 3506553)) (node (lf 47832447049751) (lf 102816351084699) (lf 16712016041) (lf 138550948364346)) (node (lf 8117414157133615939732) (lf 14027399305) (lf 16577880247) (lf 8117414157133615939732)) (node (lf 7046766601) (lf 1761367) (lf 3162419) (lf 7046766601))) (node (node (lf 13624270987) (lf 12416622741) (lf 139103322218701) (lf 1785946)) (node (lf 1253401) (lf 106115557187765) (lf 16980484301) (lf 138553498501216)) (node (lf 999887088878043286) (lf 15906480331) (lf 1121530463204868280) (lf 999887088878043286)) (node (lf 1532075) (lf 53332287348821) (lf 3440961) (lf 1532075))) (node (node (lf 1812127763) (lf 1107986125593821334) (lf 1585320401323098192) (lf 86871887822876)) (node (lf 32437673615379) (lf 9298010295745849426076) (lf 1666395090623021106) (lf 32437673615379)) (node (lf 106113677910173) (lf 15101206729) (lf 3162371) (lf 106113677910173)) (node (lf 15906349229) (lf 123709622493337) (lf 3391835) (lf 15906349229)))) (node (node (node (lf 1006706695) (lf 63225610002451) (lf 122610245066907) (lf 3285391)) (node (lf 954862087250813074) (lf 136902151184553) (lf 16577749159) (lf 117659958689846)) (node (lf 8043492070650799079562) (lf 117661167575174) (lf 136905641074869) (lf 8043492070650799079562)) (node (lf 12282306727) (lf 6241853525) (lf 3440927) (lf 12282306727))) (node (node (lf 13356032135) (lf 1089973376620322962) (lf 68725987057693) (lf 3375485)) (node (lf 87421443301511) (lf 103366643761306) (lf 15906660523) (lf 136352327729216)) (node (lf 1302559) (lf 1663051) (lf 2039929) (lf 1302559)) (node (lf 12416589993) (lf 1540279456911376406) (lf 3408183) (lf 12416589993))) (node (node (lf 7453250302387237781643) (lf 9002857885867424759956) (lf 139103053652125) (lf 2064508)) (node (lf 6789122479188201341064) (lf 139100906021045) (lf 15906709713) (lf 6789122479188201341064)) (node (lf 1318945) (lf 15906480269) (lf 1711436585663037500) (lf 1318945)) (node (lf 4094009387) (lf 66526963769429) (lf 3178821) (lf 4094009387))) (node (node (lf 5570256915) (lf 66524816023607) (lf 123710025212113) (lf 119857237147676)) (node (lf 50031738707987) (lf 1441187618913386528) (lf 1108019114164240562) (lf 50031738707987)) (node (lf 123708011454623) (lf 63227757764691) (lf 3326211) (lf 123708011454623)) (node (lf 11879637135) (lf 136904298930329) (lf 3178845) (lf 11879637135)))) (node (node (node (lf 2617368583) (lf 100617462112403) (lf 999920078253801626) (lf 3506547)) (node (lf 47830836387863) (lf 9150449853405433594024) (lf 135255501095078) (lf 136351656640566)) (node (lf 8043618172539877081226) (lf 5436416009) (lf 1117027414004367540) (lf 8043618172539877081226)) (node (lf 12282290311) (lf 14832804051) (lf 3195173) (lf 12282290311))) (node (node (lf 1006739467) (lf 7852204085) (lf 123709890977997) (lf 3383707)) (node (lf 118209782161559) (lf 35738222026797) (lf 15839346858) (lf 136353804124246)) (node (lf 1288047087694561294) (lf 14698504331) (lf 1693419988130136120) (lf 1288047087694561294)) (node (lf 15637749897) (lf 119311441748119) (lf 3359035) (lf 15637749897))) (node (node (lf 2080497671) (lf 1396146674501730326) (lf 15101321435) (lf 102264782405656)) (node (lf 7969822190145161576584) (lf 106115557138589) (lf 15839592624) (lf 7969822190145161576584)) (node (lf 35736342749209) (lf 614471) (lf 139104664527037) (lf 35736342749209)) (node (lf 7315234829) (lf 123709622509781) (lf 3342661) (lf 7315234829))) (node (node (lf 10403111059) (lf 66524279021593) (lf 123709890896033) (lf 138548935098396)) (node (lf 102815008792731) (lf 106115489988768) (lf 66528306159669) (lf 102815008792731)) (node (lf 123708011454617) (lf 12470512453668838203410) (lf 3547567) (lf 123708011454617)) (node (lf 11812520078) (lf 9150593986187843240088) (lf 3408225) (lf 11812520078)))) (node (node (node (lf 9597689991) (lf 133602810945683) (lf 53332555817037) (lf 3252619)) (node (lf 47830836371475) (lf 1414163272303001626) (lf 2040041) (lf 119859250413626)) (node (lf 103914654638235) (lf 14564270279) (lf 2040055) (lf 103914654638235)) (node (lf 3288670247) (lf 14564368533) (lf 3211559) (lf 3288670247))) (node (node (lf 9597722763) (lf 12685058227) (lf 139103053766861) (lf 1490998)) (node (lf 100615985488007) (lf 68723570860061) (lf 200118431744044) (lf 136354072559706)) (node (lf 122606218076311) (lf 5436448781) (lf 1121531563521933528) (lf 122606218076311)) (node (lf 11611234443) (lf 9076798002144061571222) (lf 3522875) (lf 11611234443))) (node (node (lf 1543675923) (lf 100617327796375) (lf 14967070879) (lf 123155503644696)) (node (lf 50029859676187) (lf 139101174472861) (lf 64329148424243) (lf 50029859676187)) (node (lf 53328528777241) (lf 1712209) (lf 139104597278908) (lf 53328528777241)) (node (lf 12685025453) (lf 123709622509721) (lf 3424599) (lf 12685025453))) (node (node (lf 14161240211) (lf 106115288719529) (lf 1013431976714698912) (lf 117658348077086)) (node (lf 120409073885339) (lf 1745097) (lf 139104933028083) (lf 120409073885339)) (node (lf 368681) (lf 120410953375891) (lf 3277077) (lf 368681)) (node (lf 1450157) (lf 51133398212635) (lf 3539297) (lf 1450157))))) (node (node (node (node (lf 1204359) (lf 12953460905) (lf 122610379350227) (lf 3178861)) (node (lf 99516339658901) (lf 136902151184565) (lf 1990883) (lf 138549069316126)) (node (lf 120409073868947) (lf 5839052807) (lf 134706483601589) (lf 120409073868947)) (node (lf 12081004712) (lf 5973385299) (lf 3490077) (lf 12081004712))) (node (node (lf 13355835527) (lf 837769598330101906) (lf 68725718605853) (lf 3539321)) (node (lf 47832446984199) (lf 846779546229620890) (lf 16712016073) (lf 119859653066816)) (node (lf 8117414157133615939724) (lf 15638143177) (lf 2023639) (lf 8117414157133615939724)) (node (lf 11879653543) (lf 48934106587159) (lf 3309875) (lf 11879653543))) (node (node (lf 11476885643) (lf 16443187381) (lf 123709890863261) (lf 1835104)) (node (lf 31338296188951) (lf 106115557187757) (lf 16980484269) (lf 136355683172466)) (node (lf 999887088878043278) (lf 14832771277) (lf 2072701) (lf 999887088878043278)) (node (lf 1400971) (lf 66526963769431) (lf 3506497) (lf 1400971))) (node (node (lf 3422740499) (lf 1515577) (lf 1585320401323098144) (lf 100066027552796)) (node (lf 32437673615371) (lf 9298023808193998979228) (lf 1108019665061036242) (lf 32437673615371)) (node (lf 123705863954589) (lf 123159329734856) (lf 3187075) (lf 123705863954589)) (node (lf 15906218125) (lf 136903762026649) (lf 3440987) (lf 15906218125)))) (node (node (node (lf 2617319431) (lf 11289920813158069854226) (lf 122610245001371) (lf 3359091)) (node (lf 1237015) (lf 136902151184537) (lf 135255501324486) (lf 119858981978166)) (node (lf 8043618172539944263826) (lf 5436416071) (lf 139104664330421) (lf 8043618172539944263826)) (node (lf 1384615) (lf 6241820693) (lf 3490079) (lf 1384615))) (node (node (lf 1188989886728839174) (lf 1482805) (lf 105180088500219139439820828) (lf 3391869)) (node (lf 100615985504407) (lf 102816283967642) (lf 15906463915) (lf 138551351017536)) (node (lf 17044242358287) (lf 6107537483) (lf 66528305946681) (lf 17044242358287)) (node (lf 11879653513) (lf 1540278906820018198) (lf 3424567) (lf 11879653513))) (node (node (lf 112161729912970) (lf 1499191) (lf 9298167940976811344076) (lf 85772107743256)) (node (lf 7969714099905612644488) (lf 103916399599773) (lf 15906709681) (lf 7969714099905612644488)) (node (lf 18144022470681) (lf 663627) (lf 1711436585662906428) (lf 18144022470681)) (node (lf 7315234859) (lf 66526963769417) (lf 3227973) (lf 7315234859))) (node (node (lf 5570453523) (lf 66524279136297) (lf 123710025212065) (lf 123155772080156)) (node (lf 50031738707979) (lf 1441187618644951072) (lf 2007157) (lf 50031738707979)) (node (lf 106113677893785) (lf 63228026216531) (lf 3350935) (lf 106113677893785)) (node (lf 11476983951) (lf 136903761928345) (lf 3244381) (lf 11476983951)))) (node (node (node (lf 4764852231) (lf 133602945179827) (lf 999919527894007962) (lf 3539315)) (node (lf 30238247673863) (lf 9150418326558640242840) (lf 135255098441894) (lf 138550679928886)) (node (lf 1286173) (lf 7047159881) (lf 1135041812513849524) (lf 1286173)) (node (lf 1499303) (lf 16443416787) (lf 3309861) (lf 1499303))) (node (node (lf 1812062219) (lf 4094074901) (lf 139103322218715) (lf 1245208)) (node (lf 100615985488019) (lf 35738222026781) (lf 129757540335786) (lf 138552827412566)) (node (lf 1288046537603203086) (lf 119860459298954) (lf 1693419987324829752) (lf 1288046537603203086)) (node (lf 1400875) (lf 122610110881991) (lf 3391803) (lf 1400875))) (node (node (lf 10671480971) (lf 1396146124410372118) (lf 15101321431) (lf 105563317338136)) (node (lf 7969822190145161560200) (lf 139101174472885) (lf 15839396016) (lf 7969822190145161560200)) (node (lf 53328528793625) (lf 5033746447) (lf 139104127525053) (lf 53328528793625)) (node (lf 11879686315) (lf 136903762043093) (lf 3277139) (lf 11879686315))) (node (node (lf 12013723795) (lf 106115288719541) (lf 123709622460577) (lf 100066161770526)) (node (lf 120407194837147) (lf 106115221553312) (lf 13724918087124272185396) (lf 120407194837147)) (node (lf 864779649745649816) (lf 120410953392339) (lf 3383707) (lf 864779649745649816)) (node (lf 11409866894) (lf 9150562459341049888920) (lf 3440993) (lf 11409866894)))) (node (node (node (lf 11208302727) (lf 102816619585683) (lf 68725987057755) (lf 3375481)) (node (lf 47832446984211) (lf 1414163272302936090) (lf 1908937) (lf 123157785346106)) (node (lf 121506840682637) (lf 15638012103) (lf 16712130743) (lf 121506840682637)) (node (lf 3825541159) (lf 16443482325) (lf 3309863) (lf 3825541159))) (node (node (lf 10403029131) (lf 12148170901) (lf 139103053766813) (lf 1523770)) (node (lf 118208171532423) (lf 68723839311925) (lf 2072813) (lf 138553095848026)) (node (lf 122606218076303) (lf 7315628109) (lf 1121531563521933496) (lf 122606218076303)) (node (lf 1417387) (lf 9076798002144061472918) (lf 3350935) (lf 1417387))) (node (node (lf 1812111379) (lf 1107986675685277862) (lf 14967038111) (lf 133051108442136)) (node (lf 32437539397651) (lf 139100905971869) (lf 1666395641519816786) (lf 32437539397651)) (node (lf 53330676293661) (lf 6510223437) (lf 139104060407996) (lf 53330676293661)) (node (lf 11879686285) (lf 136903762043081) (lf 3490135) (lf 11879686285))) (node (node (lf 14161436819) (lf 101717107875993) (lf 1013431976446263456) (lf 119857371365406)) (node (lf 102815008776339) (lf 1745101) (lf 136905641320661) (lf 102815008776339)) (node (lf 160532187676712) (lf 133605092909203) (lf 3375385) (lf 160532187676712)) (node (lf 12953460905) (lf 1558296054712647754) (lf 3309923) (lf 12953460905))))) (node (node (node (node (lf 1204363) (lf 1466419) (lf 122610379350219) (lf 3309933)) (node (lf 117108525703317) (lf 136901614280857) (lf 15638225063) (lf 102266795671606)) (node (lf 120409073868939) (lf 14430052551) (lf 139104933028053) (lf 120409073868939)) (node (lf 1368103) (lf 6241820755) (lf 3359007) (lf 1368103))) (node (node (lf 11208417415) (lf 1089971177462849682) (lf 68725987057749) (lf 3187075)) (node (lf 87421443301523) (lf 103366643826858) (lf 16712016041) (lf 123158187999296)) (node (lf 8117414155484147122316) (lf 14564270217) (lf 2023607) (lf 8117414155484147122316)) (node (lf 12416524455) (lf 1540279456911474758) (lf 3326259) (lf 12416524455))) (node (node (lf 13624369291) (lf 12685058197) (lf 139103322218653) (lf 1982578)) (node (lf 84628054252200188107210772) (lf 139101174472891) (lf 16980484301) (lf 138555109113976)) (node (lf 999887088878010510) (lf 15906513101) (lf 68727329235005) (lf 999887088878010510)) (node (lf 12550758539) (lf 53332287348761) (lf 3522881) (lf 12550758539))) (node (node (lf 5570224147) (lf 66524279136309) (lf 1585320401323032608) (lf 102265050841116)) (node (lf 50029859659787) (lf 1441187618913452080) (lf 1108019665061036210) (lf 50029859659787)) (node (lf 106113677910169) (lf 1728595) (lf 3195139) (lf 106113677910169)) (node (lf 11879669927) (lf 136904298930377) (lf 3490139) (lf 11879669927)))) (node (node (node (lf 4764803079) (lf 11289920815357093109778) (lf 999920078253867210) (lf 3391859)) (node (lf 17044108140563) (lf 136901614182553) (lf 135255501324454) (lf 123157516910646)) (node (lf 8043618172539944263818) (lf 5973352521) (lf 1135043461982863572) (lf 8043618172539944263818)) (node (lf 12282306727) (lf 7852433429) (lf 3522847) (lf 12282306727))) (node (node (lf 92919001325703) (lf 7852171315) (lf 105181121531399715324264476) (lf 3416479)) (node (lf 118208171548823) (lf 1548349) (lf 15839543498) (lf 119861129461846)) (node (lf 1288047087694594070) (lf 6107521035) (lf 1693419988130267224) (lf 1288047087694594070)) (node (lf 15637815465) (lf 122610110882003) (lf 3506487) (lf 15637815465))) (node (node (lf 1171471) (lf 1396146674501828646) (lf 8265136760400524181660) (lf 86871619387416)) (node (lf 7969822190145161576596) (lf 139100906021037) (lf 15638077617) (lf 7969822190145161576596)) (node (lf 35736342749213) (lf 663623) (lf 1711436585126035516) (lf 35736342749213)) (node (lf 4094042157) (lf 66526963769369) (lf 3260741) (lf 4094042157))) (node (node (lf 10403094675) (lf 66524279136281) (lf 123710025179345) (lf 133051376877596)) (node (lf 87421711769747) (lf 106115490054320) (lf 68727597867123) (lf 87421711769747)) (node (lf 123705863938201) (lf 63227757748243) (lf 3449251) (lf 123705863938201)) (node (lf 11812552870) (lf 9150593986187843240136) (lf 3318163) (lf 11812552870)))) (node (node (node (lf 2617434119) (lf 102816485367955) (lf 1810525) (lf 3309941)) (node (lf 47832447000599) (lf 1531963) (lf 1908841) (lf 105565599039546)) (node (lf 85837127663781805736280084) (lf 7047028745) (lf 1135043461982617780) (lf 85837127663781805736280084)) (node (lf 1368199) (lf 14832836821) (lf 3326245) (lf 1368199))) (node (node (lf 5033287691) (lf 7852171285) (lf 123709890977949) (lf 1277980)) (node (lf 118208171532435) (lf 68723839311931) (lf 15168258218) (lf 123159932829786)) (node (lf 88521357615247) (lf 7315497035) (lf 136905641238745) (lf 88521357615247)) (node (lf 163830185680906) (lf 122609976631495) (lf 3440955) (lf 163830185680906))) (node (node (lf 10671480967) (lf 101717107957927) (lf 15101321375) (lf 117657945423896)) (node (lf 1269787) (lf 106115557073053) (lf 15570960560) (lf 1269787)) (node (lf 53330676293663) (lf 614415) (lf 139104597410012) (lf 53330676293663)) (node (lf 12684992683) (lf 123709622509769) (lf 3342675) (lf 12684992683))) (node (node (lf 14161207443) (lf 101717107974297) (lf 1013431976714764496) (lf 102265185058846)) (node (lf 102814874558611) (lf 178126521466952) (lf 13724936101522781667380) (lf 102814874558611)) (node (lf 1008911880453079192) (lf 133605092925651) (lf 3260681) (lf 1008911880453079192)) (node (lf 1450033) (lf 9150593986187843141784) (lf 3490145) (lf 1450033)))) (node (node (node (lf 13355786375) (lf 133603213631667) (lf 53332555816989) (lf 3424633)) (node (lf 30238650327047) (lf 1414162721943142426) (lf 1908905) (lf 133053390143546)) (node (lf 6936696433977169445004) (lf 14564335817) (lf 2023667) (lf 6936696433977169445004)) (node (lf 3288670217) (lf 16443416725) (lf 3326247) (lf 3288670217))) (node (node (lf 10403045515) (lf 16443154611) (lf 139103322218709) (lf 1572928)) (node (lf 118209782145159) (lf 68723839311917) (lf 1941709) (lf 133055940280416)) (node (lf 122606218043535) (lf 14027432139) (lf 1121531563521802424) (lf 122606218043535)) (node (lf 12550774955) (lf 9076798001593970114710) (lf 3375425) (lf 12550774955))) (node (node (lf 3422724115) (lf 1107986675685277846) (lf 1008928926708973726) (lf 136349643374616)) (node (lf 32437539397643) (lf 139100905906333) (lf 1666395641519816754) (lf 32437539397643)) (node (lf 53330676293657) (lf 6510223433) (lf 2023647) (lf 53330676293657)) (node (lf 15906250925) (lf 119311441666201) (lf 3539287) (lf 15906250925))) (node (node (lf 10182981059645553156114) (lf 136901614297257) (lf 1013430876934635680) (lf 123155906297886)) (node (lf 120407194820755) (lf 14228750536) (lf 136905641320629) (lf 120407194820755)) (node (lf 1417385) (lf 981902380739747986) (lf 3490073) (lf 1417385)) (node (lf 1450153) (lf 1558296054712647706) (lf 3342691) (lf 1450153))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x161a364c31f05fd 0x1b2e2df85878c66 0x3a409746cd825e 0x171e2b985c68d9f) (w 0x1712368c3cf0c69 0x1b4e2c682ed0ae2 0x170c36ac6210c3d 0x1b6617685310daf)) (q (w 0x1232368c6d10c91 0x18842fa46db890a 0x11a430fc61f0dbb 0x55c23446df8a66) (w 0x1b8e2c385f08dc3 0x17c2372c6330c39 0x18cc2d946e78c66 0x1b9637285a88b67))) (q (q (w 0x188a374c33f0d91 0x15cc2c746eb8ae2 0x1bb60e181f48b1f 0x1bbe058819304c1) (w 0x19da378c0a30d9d 0x3a409846f38386 0x1bde0ab86448deb 0x168a111c2230011)) (q (w 0x9ac12745a38c4e 0x1bee12285168df3 0x13040f880430965 0x4ca37ec1bd03f6) (w 0x89237fc1550122 0x16cc2df47018472 0xadc17482990e07 0x12f4268470582ae)))) (q (q (q (w 0x11ec1c886e88e0f 0x114c209841108f2 0x17b430d85cc8dd3 0x123a216c42d05ee) (w 0x1b2c09945cd832a 0x18bc2f945ed85d6 0x14942b0461b8c5a 0x1c2e02a80088e13)) (q (w 0x17da386c5750c55 0x1c3e2e285f78bf2 0x11f2388c20505e9 0xb540c2471386c6) (w 0x15be2b785ac8e2b 0x16b6316862f0b81 0x3de07b80f90011 0x17c407cc6330bc1))) (q (q (w 0x1c5e2b885b88bc3 0x179a2dac62f0b69 0x3e431547178e2e 0x3bc07880088e33) (w 0x1c762b685d28e37 0x1c7e221843f05fd 0xb642ae81df05e5 0x1c8e0ca81ee8e43)) (q (w 0xde61bc85210771 0x43608780070219 0x14ca087c6330b51 0x1b5c29946eb8dd6) (w 0x1c9e08785be8e4b 0x176a394c5710b5d 0x1cb62c5872b8c42 0x18cc2ec472f8756))))) (q (q (q (q (w 0x162a398c61d0bb3 0x1bac2ee47338ade 0x1cd60fc82f28dd7 0x654131473785b2) (w 0x1cee21d82fe8e73 0x1a3c34583c50d25 0x1cfe2ec85f08e7b 0x1632316c62f0c59)) (q (w 0x9ac36045718ae2 0x6122c6c68f0d4e 0x7e40c2474183fa 0x1d162e582f68e87) (w 0x165a3a3c2890309 0x15822b6c17d0ada 0xfc0fa45978a46 0x1d2e02a81448e93))) (q (q (w 0x1d0a3a6c0a70285 0x3f4004474383fa 0x7ba3a8c1010e9f 0x80417747538386) (w 0x1d5e24284b08eab 0x124a3acc62f0bc5 0x4ca3adc18d093e 0x6540fa475d8e5e)) (q (w 0xadc15a86728ebf 0x1b4e36981328ec3 0x1d260e087490555 0x1d8e18f832509ad) (w 0x19b436184250d6d 0x5fc0c182948ecb 0xaac03c82268ecf 0x18843084769854e)))) (q (q (q (w 0x1832310c5b70c23 0x1dae2df86338c66 0x1db605781610285 0x1dbe0bf81830525) (w 0x1dc62a685ad05d1 0x1dce307862f0b55 0x1534386c70d0c19 0xb8e12082e28eeb)) (q (w 0xa6a3bbc1d50309 0x158a3bcc2e90e06 0x42c8877b8c4e 0x13c4299477d82fa) (w 0x1dfe1e7853289e3 0x183a3c0c4ef0d05 0x18cc30e460f8c5e 0x15d430684de8f07))) (q (q (w 0xc9e19380308f0b 0x1e1e28d85250d65 0x23c0c7810d09 0x222b1c5650ac6) (w 0x13822b2c0bb016a 0x1b9429a478989de 0xb240c246e584a6 0x9a4135865e8f17)) (q (w 0xa76381829c8f1b 0x16ea113c23b044d 0x13bc2a645738ae6 0x1dfe137877e8b77) (w 0x12da3c7c5b30c55 0xd923c8c045008e 0x1e4e26984d50642 0x10e0208043096d)))))) (q (q (q (q (q (w 0x1e560c381b503e9 0x6123cbc1c303e1 0xabc2ad47998596 0x12f42ab479b89da) (w 0x1e7e13586788f3b 0x1cea3d0c0570011 0x9242ab473b8872 0x76c0f847a38aba)) (q (w 0x92428947a583ae 0xa6a3d3c55d0aae 0x29c00447a98412 0x127426847ab8156) (w 0x1ebe1ce855c8f5b 0x155c2ae82490309 0x1ece13786aa8f63 0x19a2219c43305fd))) (q (q (w 0xf5c17f47b58576 0x76c17043d787a6 0x1ee61f382fe8f6f 0x15d62ba860d09b9) (w 0x14ec2a082450a29 0x10ce21884328c1b 0x13823ddc3c90a65 0x90417947758eea)) (q (w 0x1dec2e547bd85ea 0xa522e5c2f70002 0x1dee17982f10356 0x98a3dfc36305fd) (w 0xd1423c47c1843e 0x87c15647c388fa 0x1f1e157855c8f8b 0xc2a3e4c3990aad)))) (q (q (q (w 0x69c0c247cb8636 0x1f3e1ce84e48f9b 0x1f4601f80230011 0x1f4e29d81b10a7d) (w 0x10423eac6e308c9 0x4ba3ebc4150682 0x87c27547d98126 0x84e109825e8fb7)) (q (w 0x172a3eec62f0b11 0x124a3efc32d065e 0x4ca3f0c3210632 0xba23f1c2510e66) (w 0x1c9417447e58582 0x1a341b6868a8e4b 0x134a3f3c45b08ba 0x126c26b47e9840a))) (q (q (w 0xeac39f84688fd7 0x178e3ee85e28fdb 0xbfa3eec51b0a79 0x135a1f4c3e907c6) (w 0xbb429a81f7092e 0xf843dc47ef84e2 0x1efe1b087be8f73 0x1fc611f8249054d)) (q (w 0x4ba3f9c6e308d1 0xf1c39747f581b2 0x223fbc7d90126 0x178423247f981de) (w 0x3d40a247fb87fe 0x1ca639485dc828b 0x6123fec73304a1 0x1b7423247ff8516))))) (q (q (q (q (w 0x1cb409945db8bb6 0x1fcc09746dd8752 0x1cbe397812e8fe7 0x127c24748018146) (w 0x11a2402c18f1007 0x174c17b480786be 0x6140c888028ba7 0x16a637385a88323)) (q (w 0x17722d6c5ad0a9d 0x171c3f245dd8bf2 0x17242d846e78bf6 0x1f9615d829a8b63) (w 0x1b8e23386e30261 0x4ba1ecc3d908ed 0x9fc0c248038146 0x17442f786169013))) (q (q (w 0x982405c2f709ee 0x1cac1d4480d8356 0x1dc12f480f8bea 0xcae19584b69023) (w 0x204e24a802904c5 0x128c24781a70a81 0x205e11c8184902b 0x206627f821509cd)) (q (w 0x206e19a80030615 0x2076247802b0615 0xa84112481f891a 0x208e24d853a9043) (w 0x13a2412c4fb0aad 0xbda413c4ff042a 0x8fc28b45d18ba2 0x167a414c4e509d6)))) (q (q (q (w 0x179a2cfc2f70e3a 0x28c12845e78bf2 0x10e621c85568e3b 0xcd2373c6e708c9) (w 0x12625884af0092 0x20ae280843f0aad 0x22416c2af05dd 0x126c268482f80ea)) (q (w 0x1f6e29187da9063 0x1f02411c51b1045 0x11541ec47c18a46 0x205628d881487b3) (w 0x22b4c5690001 0x159c000456b8ad6 0x159e2c8817c8003 0x5f22c8c59302f9))) (q (q (w 0x173c17b417d8b2a 0x160e317858285ef 0x16122bfc5f90afd 0x17242c045858bf2) (w 0x164e31385988b03 0x1642000c6290001 0x182c2bb45918c52 0xbde30582f68aef)) (q (w 0x17422b4c5ef0ad1 0x16f42d345958bde 0x15ae2de856a8b33 0x1f922d3c1550fed) (w 0x76c0c245bd81c2 0x173e15a82e88b93 0x16922e8c34909a9 0x1cc41d445a58ad2))))))) (q (q (q (q (q (q (w 0x36c40145ef8a66 0x182e1c987ce8bf3 0x189e273839509d5 0x15aa314c0f30551) (w 0x18be09980a10136 0x172a3e7c4fd1045 0xbaa3f2c3050606 0x1dc1bf45ad8b5a)) (q (w 0x20ce03e837e8fef 0x14d241ac56b0bfd 0x7dc24b82ed0dae 0x124a41bc4d509a2) (w 0x128c0c24839830e 0x20f600281109077 0x20fe29e848704b9 0x135c25c81f70b59))) (q (q (w 0x20b22d6c49b09a2 0xf843e7482d84ca 0x210624f81848f9f 0x17ba421c71907fd) (w 0xa143ff45ef812e 0x21162f183fe8fff 0xaec07088430a99 0x16f426d83fe9087)) (q (w 0x1b2c17448478a9a 0x212e04b83a89093 0x1f7a2f7c26f0bdd 0x183c26e43038606) (w 0x213625e80488fbf 0x1874174879b0a65 0x213e2ef85d90b8e 0x181a428c5270ac1)))) (q (q (q (w 0x1262303c4bb0b2a 0x120a300c5910c02 0x10944214835906a 0x80c16282f29087) (w 0x1094070884690a7 0x36c21283fe908f 0x494037808a90ab 0x941df408b8252)) (q (w 0x215e24b84d0824b 0xeea42cc341095d 0xbfa057c45d015e 0xbd2224c4490896) (w 0xe5c3e447478e8e 0xba242dc7a70f93 0x1dc1c0485d82be 0x12321dcc3bd0772))) (q (q (w 0xc1c292885f893a 0x218e24184de90c3 0x2182432c3070919 0xc642684861890a) (w 0xc842694867863a 0x1214414486989aa 0x121425748298a3e 0x14d411984f690d7)) (q (w 0x14041bb84e489ef 0x13dc297486d8a42 0x21be183849289ef 0x137c26e806d06e1) (w 0x12fc19884ae80db 0x153430d846486e3 0x21ce11f818490e3 0x123a43ac59d0311))))) (q (q (q (q (w 0x21d243bc495063a 0x203c23248758ad2 0x21ac1a08048901f 0x89c155486b890a) (w 0xc943834227855a 0x1efc23d4879863e 0x21f628f856090f7 0x11e236dc51f0db5)) (q (w 0xf4e22a887b07a6 0x21fe17d83190771 0xbec29283070771 0x220624e87068773) (w 0x612441c2410f99 0x1f72442c2cb059e 0xba42a6826509da 0x17ec2f985c70c5a))) (q (q (w 0x126c2d6835b08ce 0x98411c82288b5b 0x22260cc888784c6 0xbfa445c51b0ac1) (w 0x21921eac3dd07aa 0x207a1eec51b0942 0xbfa432c48d0636 0xbd21f2c3ed07ca)) (q (w 0xe7430643ed851a 0x223624d851b1046 0x1b261cb83450d91 0x612447c4bf09a1) (w 0x130c17f4891851e 0x225615b82e89127 0x157244bc2b705d5 0x1fb244cc4c5059e)))) (q (q (q (w 0x14fa44dc1550126 0xfc004489d84f2 0x131416f855c913f 0x134c0d585409143) (w 0x1c1a451c4bd094e 0xb7c0c248a58f7e 0x87400448a785ba 0x22ae10881849153)) (q (w 0xa43e548ad831e 0x1f2e3df888e8053 0x223e28c84ff1139 0xaa22d6c2b70b59) (w 0x13242ac489d843e 0x139441984e6915f 0xf7624283dc9067 0xbfa423c2bb108d))) (q (q (w 0xf1c42548b1897e 0x22ce0d680309097 0x12f443c87c907dd 0x15d62408574916b) (w 0x1c5230fc61f08c9 0xbec22748b785b2 0x22ee05181329173 0xbfa45ec4fd09c9)) (q (w 0x22fe25e88790f92 0x32a460c1ab09ad 0x78c17948c38062 0xbca462c20309aa) (w 0x127c3f448c782c6 0x185e2ca86169193 0x6121c0c3910701 0x177430948cb848a)))))) (q (q (q (q (q (w 0xbf426387a6919b 0x128c1478540919f 0x132468c51b051f 0x786090812303c2) (w 0xe9a469c36d0751 0x13bc39248d586da 0x24c1b686dc91af 0x236e3ff82f091b3)) (q (w 0x1f8a46ec5090a7d 0x140c2ad48df8122 0x238e26487fe91c3 0xbc2472c28b0a81) (w 0xb0c0c248e7848a 0x14561cc851491d3 0x1b9a475c0e107fd 0x9c434946e78856))) (q (q (w 0x23be0e182ac91db 0x153a478c485096d 0x71c15648f38576 0x1e2e166878a91eb) (w 0x23de07180e50ad5 0xa7615b829d112d 0x23e6222844105fd 0xab6155823b0559)) (q (w 0x1fea47dc20103dd 0x12240f748fd883e 0xe641c884e491ff 0x240e0e182aa9203) (w 0x7ca482c4851201 0x7c2483c487099e 0xe441bf490983f6 0x241628f89049217)))) (q (q (q (w 0x612486c41d08c5 0x24c3ae490f831a 0xf843e587b88ebb 0x1f2e0c6848e87c3) (w 0xff21c8c3910fed 0xcd22f0c4650bc2 0x1fde25b84b10686 0xfce1f982fb07ed)) (q (w 0xbc21fbc61709ed 0xb4e16984f78506 0x139a30bc32505fd 0x7ba488c21909fe) (w 0xb144744913831a 0xaac03c82a691d3 0x24560ed84d480f3 0x104244fc073113d))) (q (q (w 0x61c37249178e76 0x1b962468495092e 0x246617f83970821 0xef248dc23b05c9) (w 0x8fc11243818702 0x61248ec4eb09ca 0x704113491f83b2 0x1f5e3eb8918844f)) (q (w 0x134a48cc19504c1 0x8040bc492183b2 0x248e0af865882f3 0x50a492c1e50099) (w 0xc942494927816e 0x138610484e09253 0x12a495c209049d 0xc741de404b823a))))) (q (q (q (q (w 0x9424a411d864a 0xc1c3eb43bd8046 0x18f21dfc3bf0776 0x2ec41747618ec2) (w 0x1af205dc26104ba 0x1d8c45847d789de 0x24b628e85609163 0x185e38086170a79)) (q (w 0xd0411d88210969 0x12d626185570ab2 0x156a261c4090ac1 0x12dc1508561080a) (w 0x20cc29e87010986 0x12d417f83d5064a 0x13ec27384e500fa 0x1562150c5191202))) (q (q (w 0x8e40c284c5059e 0xa8429f87d30e02 0x13ec27384e500fa 0xd0c25b42a18a32) (w 0x28c1d443438962 0x130e2158464896b 0x12a43b181ab0a79 0x24440df818505fe)) (q (w 0xdc42048617096e 0x24042b083af1066 0x146427384e500fa 0x12a626084b0875f) (w 0x8e40c28617837e 0x1f429f87010fa6 0x146427283af09ce 0x1c0605187e2875f)))) (q (q (q (w 0x2ac0a3c057028d 0x1d3607f874c8fa7 0x1f460f887d103dd 0x612410c0550f41) (w 0x40415549118372 0xaac03c87d0925f 0x144a499c1b91263 0x24d62ae8559073a)) (q (w 0x1bee27386270df5 0x1e82421c4ef1085 0x7ec0f781f30376 0x187e30f85328f43) (w 0x125249bc8770615 0x12142474939890a 0x24f612082a69277 0x24fe0d581a703dd))) (q (q (w 0xc0424a4941830a 0x251616787689287 0x7d23d7c7af0a25 0x13142584947837a) (w 0x1e9415544c5837a 0x1323d2c1850372 0x8e449e434b8696 0x14463d78510927b)) (q (w 0x1ebe20e841f0ce5 0x252613e82770309 0x252e35d83cf0cb1 0x98a4a6c7bf09ad) (w 0x107c333494f8472 0x12f426949518d3a 0x2556290856092a7 0x612493c0ef124d)))))))) (q (q (q (q (q (q (q (w 0x15c0a44957859a 0x98a4acc45d017a 0x1af24adc5290326 0x1ebe3d7866b0856) (w 0x257632584ef0c8d 0x15624afc1ab0eed 0x176c469496189f6 0x258e0e187f68bb7)) (q (w 0xbd24b2c74303e5 0x1d923e6c2c30f9a 0x1f340f747658f5e 0xa2c17a47cd858a) (w 0x25a60cb81f292cf 0x9c0f9496b877a 0x9744b6c82f0042 0x6124b7c55f04c2))) (q (q (w 0x25ce0ff897183f6 0xd1438f873b089d 0x12a24bac39d0892 0xbf41b24977837a) (w 0x7640ef81ee92f3 0x25ee25e87a283b3 0x25d62ac89750ab9 0x4224bec49b09a5)) (q (w 0x12f42ac4047808e 0x260616e855a92ff 0x260e192831b0db5 0xdfa247c4a3091d) (w 0x17ba4c2c30b000a 0x127417f45ef8792 0xf243294987897e 0xf2432849898d42)))) (q (q (q (w 0xf2432d498b8d26 0xf1c360498d878a 0x195a4c6c98d0cbe 0x263435986b1079e) (w 0x263e11f825c8d67 0x2e40044991830a 0x7e416c82ee8173 0x10602081ee9327)) (q (w 0x98412e80750451 0x265619180308453 0xd2a020c04103e5 0x48c094855d007a) (w 0xbe41f487128697 0x14f41cc88b0932f 0x6a40f948b18a82 0x14642754999835e))) (q (q (w 0xf042a086b29337 0x1bde37b8638933b 0x1ba24cfc1c30fe1 0xf5c23e46e9886e) (w 0x4a401e804c9343 0x143417f49a38246 0x269617e83f08a1b 0xde21c8c3b30721)) (q (w 0x1bdc31f437988b2 0xb4e0b682d28767 0x10e237bc51d104d 0x116c0a244398a02) (w 0x1d3622d874c828b 0x21fa05fc0bf12b5 0xf1c44d4827863e 0x89e003822690ff))))) (q (q (q (q (w 0x4921dfc459077d 0x1408441258042 0xb043b841098006 0x235427786ea9137) (w 0x147c242881c8dd7 0x26640c2481d8db6 0x20f6001883c92b7 0xcd24d3c76705dd)) (q (w 0x26941b249a9867e 0x202613c8808934b 0x2d605a822104c5 0x98a110c0450fa1) (w 0x1140a045658aca 0x15824d5c05503e2 0x64c00449ad88b6 0x92429e49af8176))) (q (q (w 0x246629389189363 0x12524d9c2bb0b75 0x234c3584937926e 0x1ab235fc6bf0d6e) (w 0x6f40f749b592f6 0x215438c854c936f 0x26e601f80588e33 0x134a4ddc0730551)) (q (w 0x144445749bd8956 0x11141eb45118992 0x19c421286ba937f 0x262e4c5868a9383) (w 0x227a4e1c1c31261 0xabc153489f8042 0x271e1e488d2938b 0x150205cc0bf0171)))) (q (q (q (w 0x7d205fc321063e 0x65412e43218326 0x97c45682609393 0x1c342dd48ad8a4e) (w 0x119430d85ba8e1b 0x272e0fe89128c37 0x15024e6c1050fa1 0x146c25187dd0a2a)) (q (w 0x70c4e545158516 0xa240b982f4939f 0x274e104825093a3 0xd924a0c93d1281) (w 0x275626984d7098e 0x1d524ebc0d90cd5 0x18442c549d9916e 0x27762a987e893b7))) (q (q (w 0x27742a1876313a9 0x276425382050eaa 0x275e07489d693ab 0x135c2a984750a85) (w 0x129c4b389d509a6 0x11d63aa89d9040a 0x1ffc23a454391c6 0x61c0da81ee91c7)) (q (w 0x134c29c88ae92cf 0x238c16c820308ea 0x24432b44758a86 0x56c31a45398146) (w 0x384074866282b7 0x22be06d86668a87 0x14e432880930d15 0x238e0aa86448d17)))))) (q (q (q (q (q (w 0x275618e832506f1 0xc7e18c831f06f1 0x50a1bcc0a304a5 0x54c17449d98042) (w 0xe40db49dd84d2 0x5f20dbc2990536 0x2392119c19d0466 0x157c4e448e58946)) (q (w 0x143e1cc850e93bf 0x1862270c36d09c1 0x8bc10684f50b32 0xb042128718841b) (w 0x7660ca81d889eb 0x21722ccc4270b29 0x109c2e9471984e2 0xccc25b485d8852))) (q (q (w 0x201e1e6880693c3 0x8a22ccc4290b31 0x5c0c449e389b2 0x9b4133856c93cb) (w 0x9b62c9818884cf 0x21722b6c3bd126d 0x126c3ee49e78ad6 0x12140c6848e8fbb)) (q (w 0x27a64c384d4891f 0x27ae25f83310965 0x27b605380ef0281 0x27be275862706fd) (w 0x1efa4f8c7bd0309 0x13c0f949f38f9e 0x27de18c830a93eb 0x26404f83cd13cd)))) (q (q (q (w 0x27e604f856293cf 0x172a4fdc3290061 0xe3c02d8011061e 0x119c2a6833b0066) (w 0x45c098812f08ca 0x15c42fb862b0232 0xa6c2dc85b30b0a 0xce15d80d90856)) (q (w 0x16e11d82390ea9 0x112208bc49f12a5 0xc3e264855d10d2 0xc8e194832309ad) (w 0x1cea194c7bf09a9 0x107c475433b90d2 0xe261c484f88b0b 0x61227cc5930acd))) (q (q (w 0x114c208456792f6 0x18ae276879c8b27 0x254a4fec4fb0ab5 0x15cc3d449ff8362) (w 0xd2417f4a018bf6 0x27e2501c4d50ec6 0xf3423140998132 0x137c1c484e293f3)) (q (w 0xa821c4c6190906 0x1f843d642a1890a 0x120c27984de8c33 0x8920bec5fd02fa) (w 0x17fc1c4422580fa 0x13ce25e84d48713 0x280a33dc68b0cf5 0x1c7c23c47e1872e))))) (q (q (q (q (w 0x281624289369407 0x12ca40cc51d1031 0x25b2503c1d503be 0x65448c825d0082) (w 0x2826120855892db 0x28224ffc1ff13fd 0x25ba504c185048a 0x21a44ba496f8082)) (q (w 0x149c4024a0b89aa 0x8ec120825c900b 0x283e0d884d2941b 0x8a240bc1d5102d) (w 0x1efc41842298316 0x22c645884d29423 0xb92509c26b0cc9 0x16941074a1583b6))) (q (q (w 0x1b1c20e86ba8b4b 0xba42a38532942f 0x64c4b745478c3a 0x1bbe2af86ee8327) (w 0x169250cc195126d 0x107432145a580d2 0x28c3fe88029437 0x287625388b08ffb)) (q (w 0x25f250fc45b0c85 0x18ea510c1e303b6 0xf143244a239006 0x1192513c465144b) (w 0x10ac3254a29878a 0x289e5138a2b8c6e 0x28762af82051439 0x14f41cb832507e1)))) (q (q (q (w 0x23b432843258a7e 0x1ecc32a43978f1a 0x25c32747b38f1a 0x18d2476c3a30d16) (w 0xa1c29f4a2d878e 0x1f52517c55f0a12 0x22ea3eac5f9083e 0x9ac31d4a318e5a)) (q (w 0xccc2594a338c92 0x286e50d864a946b 0x181625d85630c09 0x150251bc45b0c71) (w 0x28c3464a398936 0x140854a3b8d5e 0x3a4343410b8006 0x28fe47b885c947b))) (q (q (w 0x250a520c49f09ad 0x157c2b649438902 0x19d422d868c8adb 0x29160ae86369487) (w 0x291e49a823f0ab1 0x27e2524c45d0c71 0x157c147435f86be 0xa1c27f853e851f)) (q (w 0x27e614781848a7f 0x352509ca130ce1 0xdb427140d5810e 0x8942734a4b8412) (w 0x15a2112c55f09ca 0x28840c24a4d81da 0x29460f184b0949f 0x20c2526c0eb1499))))))) (q (q (q (q (q (q (w 0x78c2694a53898e 0x295e0d7877694ab 0x18da52cc2d90a21 0x9242734a5b82a2) (w 0x18e252ec55f0476 0x1d043a34a5b94b6 0xb0e16184f68e8f 0x1fd227bc2d509ed)) (q (w 0xb0c0c24a5f82a2 0x1f560a887d494c3 0x156a531c2d30309 0x55431a4325864a) (w 0x299e25e88c894cb 0x29a635d80e90d41 0x1192535c3cf0d41 0x56c31b46d18da2))) (q (q (w 0x29ae535865282b7 0x118435984591295 0x299653286389297 0x1b3a52cc18314b1) (w 0x1b42536c8d30e5a 0x3a435e4a6f9436 0x3a43214a718d46 0x29d64a8869a94e7)) (q (w 0x84a53bc0db0d35 0xaec30d40a98152 0x29e651286408427 0x29ee3fa86cf0cd5) (w 0x29f631a83c70c81 0x29561018a5505e5 0x29ba423c8470d75 0xb5c39a4a7f8be2)))) (q (q (q (w 0x1cd600d899485af 0x23b2472c51b11c9 0x5844f648ed849a 0x123e28d848e932b) (w 0x26ea4f6c47514b1 0x60428a49bb80ea 0x14460c185108a2b 0xca1dfc525077d)) (q (w 0x147c272403382a2 0x149c2e64151890a 0x25b6293896c8b9b 0xc3a373c15d0dcd) (w 0xbec4bc430f85be 0x494012838092f3 0xe0607088fc824b 0xa6252cc4c909a9))) (q (q (w 0xf2431a4a81839a 0x262434c4a838c92 0x1a6c2128666950b 0x2a260a687f4950f) (w 0x2a2e31a814d0c6d 0xf8e23c83e310f5 0x1a7243dc43508f5 0x30234cc699078a)) (q (w 0xc8c018407580ea 0x2a3652d86448647 0x1ad2547c20113e1 0x119235ac6c3078a) (w 0x6041144a91883a 0x2a4e06c829a8453 0x18e24d9c4251365 0x1a643504a8b9516))))) (q (q (q (q (w 0x2a5e20f85da952b 0x104c1b38417101d 0x7144f04415882a 0x33c19380ca901f) (w 0x278613887ba864f 0x2a660ff818b03dd 0xcea3bac4ef0ee9 0x1f4408433b8aaa)) (q (w 0x15562c38a7e80fb 0x2046356842b0cd1 0x11320afc15f0c69 0x291431f444d8c16) (w 0x4960028124948b 0x18fa310c6210f51 0x23b433d4a7f84d6 0x5660ac86368cf7))) (q (q (w 0xb0616084ef0ee1 0xb8a54dc16908f1 0x1d9e17a82f30ece 0x1a220acc1590c69) (w 0x53c31b4a9d8f66 0x2a8607483fe953f 0x299432d88e30cfd 0x19f40ab86a491c7)) (q (w 0x2a8e2e3889682af 0x53e33e814f0cd5 0x1b92491c9230d49 0x11542b04aa584de) (w 0x2443664aa78a42 0x13fc41146cd93ba 0x57e0af864493bb 0x11320abc1570d6d)))) (q (q (q (w 0x113643584850692 0x27c21a2c3450ba1 0x281c1a245d185ae 0x148422643418682) (w 0xa243884345954e 0xb4c16b87468513 0x12f4434444d82da 0xd24436844e8e23)) (q (w 0x1d1e1a2886b090a 0x11543a388610891 0x22e21a2c34512aa 0x57c31f474785f2) (w 0x21b6070863690c3 0x1db245cc1590c7d 0x65c24a476d88ba 0x24431a43098612))) (q (q (w 0x2a9e0c98008940f 0xba40fb82af1261 0x2a7c31c4aa985da 0x26cc3c785bc9557) (w 0x23e44df83b88f1f 0xd5c1a686e29367 0x4c41a884668dc7 0x17a407c858f0be2)) (q (w 0x98a371c6e30802 0x1de205cc5290172 0x24641318265040e 0x841904529832a) (w 0x1a2c33d86748643 0x1a2e4ee81848cf7 0xeb23bcc1530c7d 0x132c02449dd8e5a)))))) (q (q (q (q (q (w 0x1c5c47544cb86c2 0x4bc36788ae955b 0x1f7e3ef8588915f 0x26ca092c0210249) (w 0x91414849b3886e 0x294e1b08a52955f 0x2ac637a86cb1129 0x119a23ec7e108f9)) (q (w 0x49a3f0c35d0836 0x36409841e583ca 0x2ad60d582289567 0x263e13c898f0fb9) (w 0x30600180070181 0x1ae1c3806b0b95 0xe1e1c6805d0b95 0x208a1c6c4c91229))) (q (q (w 0x77c3f549158a0e 0x13044be4ab79062 0x31c02e812e9573 0x1d8c066405d811e) (w 0x33602a8908811f 0x12ca47ac10111e9 0x215c29a4abb868e 0x88242bc5c30daa)) (q (w 0x163c0994221800e 0x2afe00a806a957b 0x1eea560c5270929 0x1cc64e384ef0e62) (w 0x220a560c1951581 0x1f1444e825f03ae 0x1f06291821f0f82 0x117a3e2c4ef0f75)))) (q (q (q (w 0x204a441c0fd020a 0x124a409c55f0332 0x191a44ec55f0602 0x1ca41d54ac394ba) (w 0x2b1e2ee88d4958b 0xeb2564c36d0805 0x188427048cd919a 0x178e2f184028c43)) (q (w 0x2b2e0c281bd1211 0x24860fd89211211 0x17e23b4c93d0ed1 0x7822fcc0db0bc6) (w 0x25c34441e1800e 0xe5c54e4acd8caa 0x110e22188ce953b 0x2b3e223816508f1))) (q (q (w 0x2202501c7131405 0x228a239c71f08e6 0x245450848a38a36 0x28464eb863c922b) (w 0x1a9c34e85cf0cd9 0x29ec457869a95a3 0x29ee25e8974915f 0x2b4e257833f0091)) (q (w 0x1b32499c1fb1265 0x62c4b746cd82a6 0x207c18c848c95ab 0xf2404983a8903f) (w 0x2b660a987d895af 0x2b6e22381710e41 0x128443b82570a81 0x8ec27442578abe))))) (q (q (q (q (w 0x2942274c55f0492 0xa42a04a51837a 0x1f34498402984c2 0x7ba3e6c1c30402) (w 0xf8a267c4cf090e 0x26c256ec99711f2 0x7e449849b18482 0xc2a162c1b9058a)) (q (w 0x2abc2a04025804a 0x288449949318a76 0x1ec205837e955f 0x297415484eb0c4e) (w 0x70c55442198432 0xb2c3f8855894bb 0x10fc24e894c9553 0x684300443f8e3e))) (q (q (w 0x124418c80248c03 0x127c0c68a4103e6 0x2b760b78adc804b 0x13440fb84970db1) (w 0x1b2445146d989aa 0x60425e855d126a 0x162451c49f0e0e 0x7c411087d101fa)) (q (w 0x1d5614187548443 0x12d44e9852d09c1 0x1cac2f485b10146 0x1f461b685e50c22) (w 0x1fbe2df861d0fdd 0x1e9a56fc3c708d1 0x8d43be4ae1897a 0x31c0cf800b039e)))) (q (q (q (w 0x4cc06482ed00ba 0x73e24287f680bb 0x11e20780470821 0xba211ac5270e71) (w 0x53c352405d80ba 0xeac51d867c829f 0x9ac34b440f91aa 0x200434844118d42)) (q (w 0x146c51c47398d02 0x28e60ff89128efb 0x2a9a016c19f0059 0x97410e81ff0082) (w 0x24fa0cfc55f0316 0x67e0cf821d8386 0x274a49dc51f1275 0x2b8e1d58aa78e52))) (q (q (w 0x2b9e1e48ae5812e 0x1c9e4e987271129 0xeac1d6838506e5 0xe161ac83aa86e7) (w 0x2ba627981af0e0d 0x70c0f881a50dd9 0x18a6168862895d7 0x7ba0e3c1c7125d)) (q (w 0x24be1088a9912e2 0x64c190819f0eed 0x24b412c88a90422 0x67e46986428327) (w 0x24ba12cc33f1575 0x64e12d81930382 0x7f40c5827b12dd 0x16c4ef425b830a))))))))) (q (q (q (q (q (q (q (q (w 0xbd212dc25b04ea 0x6544db427582ce 0x2ada12dc25b03f2 0xef44a3427b93e6) (w 0xfc2190c195126e 0x1fac1cc87630f7e 0x124219fc7dd0efa 0x63424f89130956)) (q (w 0x25c1d543999192 0x1502248c3c707e3 0x64c13048a98f72 0x1aac3dd86548327) (w 0x161c36a85bf05d2 0x60c4a2492d8b16 0x25160cb8876925f 0x9724a3c3c508d1))) (q (q (w 0x245a0c9c51d0326 0x5221bac2fb06ea 0x9143bd41499376 0x245e555863e8ef7) (w 0x2722184c5250611 0x9dc05449bb8a4e 0x10ee21d88ce8153 0x332467c45d0e11)) (q (w 0x114c43d40cd8376 0x21ee28e898e8377 0x287210cc55f0431 0x11544d0428b8516) (w 0x26861378ae6931f 0x103a190c5270641 0x7fc012440f8746 0xa628e8028804b)))) (q (q (q (w 0xdd24e4c457159d 0x149c294437588b2 0x14a624d88b08a4f 0x1c72427c84f0751) (w 0xf1430f48b18b62 0x1e7e3cf867493e7 0x62250ec70f1451 0x7dc4fa459f8b3e)) (q (w 0x2aee137861e93eb 0x2142567c0e10cd9 0xd8445f425b84b6 0xb5447041bb8376) (w 0x23861ac872e86c3 0xcaa53bc9d714ed 0x804294432b836a 0x6140de83428a53))) (q (q (w 0xf74242848f05fe 0x2baa1eec4fd09fe 0x261c3ab4ae78086 0x261e36d8009038a) (w 0xdf41db83770612 0x258a576c151090a 0xedc4c34ae795ce 0x1414281882906fa)) (q (w 0x1f2a184c4850612 0xdf64bb8185093e 0x2bb418483b7890a 0xf7457643098a42) (w 0x13544d484b287bb 0x13040de86fd03f6 0xc261ee83088a43 0x2b4c26a8a5709a1))))) (q (q (q (q (w 0x1a321eec343097e 0x4a24c3c6590122 0x436089810d007a 0x73a0b6c16d05ad) (w 0x6944064a57837a 0x44e01f8112901b 0x1a1a576c79f0d05 0xf7442644118822)) (q (w 0x2bc618c836495df 0x20964fe81e31049 0x283a4fec26b1129 0x62c54c896f0956) (w 0x6bc268418b83fe 0x115447141af89aa 0x1154322496f88ba 0x26062818980941f))) (q (q (w 0x2a32086c10d0245 0x12da54cc8e305a6 0xa7a257c4af123e 0xdb410484030e2e) (w 0x95439483ac896f 0x138c10382348e2f 0x1bbc00447298902 0x1bbe2af82770152)) (q (w 0x1912256c4ad09a5 0x2054257491f948a 0x20641d74a45890a 0x9c43414af389fe) (w 0x7fc56a4af58c9e 0x10b619e842c95ab 0x25ca57bc23d023d 0x2be64b689bb042a)))) (q (q (q (w 0x17ba3c7c2090f1d 0x2fc23f45ef86da 0x258432343e787ce 0x2a6e22b8a9a92c3) (w 0x1c7a390c1730e41 0x18e2440c46b1102 0x150c3334afb88ae 0x36e4eb869b01b6)) (q (w 0x4ba2a1c72d15ad 0x13243d6472d908a 0x100c1a983ac908b 0xb842ae4ad786da) (w 0x2204290897b097a 0x12f42ae4afd88a6 0x2c061f5877c95ff 0x6ba3f7c3c90fdd))) (q (q (w 0x77c4d341af8f7e 0x22042ae825b0e42 0x11c40d884d683bf 0x77c0c282f305de) (w 0x220457e836109f6 0xd840ef818503fa 0x77e57e84fb1102 0xb642a981af0309)) (q (w 0x2bf41b0850103be 0x121411241af9102 0x2bf41b081af04b6 0x81452041af9102) (w 0x274c41687a883bf 0x162c2b785890b6a 0x1a344e38692840b 0x162c395825b040a)))))) (q (q (q (q (q (w 0xc0424f883886c3 0xf24137873906f2 0x15bc1b086910d8a 0x96c0a68a890b16) (w 0x100c1aa813486f3 0xdb41b087d11342 0x19ac33786710cca 0x22ba1b0c25b06f2)) (q (w 0x194432e82051516 0x36c320855f06c2 0x19ec22981af15f6 0x274422a845704b6) (w 0x17e21b0cafd08ea 0x53446c880106aa 0x199c4c4868706da 0xd84329869b0d3e))) (q (q (w 0x96c22a864108ea 0x6bc22b8afb01b6 0x7f457e89d108a6 0x1e6c27040db95fa) (w 0x53630785b50f52 0x36c44088b715fd 0x62c0c240db95fa 0x114c0c5c97b15de)) (q (w 0x6be06d88811142 0x6bc3468ad70d21 0x1d6422a864108a6 0x6be2c5872b0b12) (w 0x1a340c5c8a10315 0x36c44081af01d2 0x114c53941af88a6 0xd5612d863a83fb)))) (q (q (q (w 0x6bc0fe8ad90c7e 0x6be31a84550c82 0x184c4bd872915dd 0xd861a988d483fb) (w 0x158c2f5842f0716 0x100c550832d065e 0xdb40fe85dd0bce 0x26c32c865d01d2)) (q (w 0x23433d80a10126 0x22042308545035e 0x114c06d811508ae 0x19d204dc4550c82) (w 0x2204229809b0316 0x2ba204dc0db08ae 0x22043ce85010f7e 0x28445081848143))) (q (q (w 0x220404d89810317 0x2204450409b81b6 0x2840c241af81b6 0x22044c081af0143) (w 0x5342d541af81b6 0x196432e80e913a6 0xd644d086ba829b 0x8243fe88df01d2)) (q (w 0x12f43e386cc83fb 0x7f435c86a901d2 0x53444084530ef2 0x23b40d787b31102) (w 0x114c04d84550c82 0x18ac2f7414d88ae 0x19f432786810d06 0x26c4408453029a))))) (q (q (q (q (w 0x6bc22b84550c82 0xbc43bd855a829b 0x22040a682db02e2 0x53604d824d01b6) (w 0x2b6c16d817111b5 0x9344ff8290835f 0x534283889283fb 0x1a92196c8810aba)) (q (w 0x22a21bcc65904d2 0x7f419682f9094a 0x36c0d7809b0abe 0x2452196c14d0a12) (w 0xcb42a98a530f72 0x7f43ee432d829a 0x2204196855b05ba 0x26c06d814d035e))) (q (q (w 0x1c492409b8c7a 0xbf4043810d0252 0x22041a540878a26 0x43606d809b02de) (w 0x5bc2ae818b010d 0x115c22980db0136 0x282043c8810ab6 0x28606d808705be)) (q (w 0x216c0d581ad01a9 0x127c25e8117114a 0x26c0b78881030a 0x28406d808705be) (w 0x28651e868c810f 0x60c16e80850219 0xf9a06ac0db0136 0xd1c2af82ff1122)))) (q (q (q (w 0x5bc1f5847f0aba 0x156c28380db0136 0x228406a80871102 0x27e2086c0db1102) (w 0x26c06a808707d6 0x21e06d810d05be 0x159c04dc1ff022d 0x196206dc88101ab)) (q (w 0x1abc35286bb13c2 0x21c44c80da821b 0xf2432740879102 0x96c33440db8d06) (w 0x53613782710cca 0x1b820b7c1530c69 0x162c39583ab069e 0x12c20c5c5870be2))) (q (q (w 0x6ae26984d5099e 0x1faa0a6c14d0c99 0xf720d6c97d068e 0x10ec45f41af86e2) (w 0xcb6189838683fb 0x21321a5c51f1271 0x1e2a1eec4bd10b2 0xf9e48181c31472)) (q (w 0x18d20d9c1b313f5 0x10be31f815315ba 0x12961b687d11541 0xbfa267c4ef09c1) (w 0x1c1a27dc9051306 0x15c4b4450194f6 0x116c4ec81448a0f 0x96c31f414581ea))))))) (q (q (q (q (q (q (w 0x105c20e89b48a27 0x137c1b687d68aa7 0x54c34145eb89c6 0x1b2c36745f98cbe) (w 0x144444651912a 0x1a1453887d88cbb 0x29f4322466f8cc2 0x1ec03b87c08d03)) (q (w 0x87c29187db13de 0x23bc48d890280ef 0x12ce26084b2843f 0x177c2ec85c70a8d) (w 0xe9431987888a8f 0x19721d2c7270b7e 0x1f1432640b18162 0xc244aa414d829a))) (q (q (w 0x1a4638788948cbb 0x129e25388c10a81 0x26bc131880d102d 0x1aa610a89ee8d3f) (w 0x50234fc1e70d3d 0x1abe02b80ab107a 0x58c35cc45d124d 0x105c4bd8a168d8b)) (q (w 0x265c21983e28d9b 0x11f423d43e388a6 0x11f6078874a88f7 0x1bb20bcc17903e5) (w 0x94a013c0270042 0x79c12c46e184de 0x1c1e25f81ad1062 0x70c49e87f10a79)))) (q (q (q (w 0x122c2b047218abe 0xf241f8473992ee 0xfa61f480d087e3 0x97a3bcc71114f5) (w 0x6aa12fc2810a3a 0x127c4de44c18982 0x14760ff80251472 0x24623bdc2390469)) (q (w 0x80413a40ad815a 0x1e6e1cf81e484eb 0x13ca3d9c16d14c5 0x12ac01247798ef2) (w 0x1ee61578778804b 0x25023e0c1c50f55 0x121c25847c783b6 0x175c1b9448789a6))) (q (q (w 0x26ec3e382a686e7 0x19a22ebc19503de 0x1f241fa47c781c2 0xa621fac4bd10f2) (w 0x16c42b9892b12ce 0xd2c32347c98412 0x106420d87448697 0x80416389c28faf)) (q (w 0x1f6e1e48648858f 0xf2435d47f18c82 0xeac1d6836d0cb2 0x196c04b86be901b) (w 0x21c0dd8a028d7f 0x205e43e86468377 0x4ba275c4eb0c8d 0x266c3234205840a))))) (q (q (q (q (w 0x8ce2b482329073 0x4d241ec86b0c8d 0x28c0748a4b13b6 0x216e06c867090b3) (w 0x1e92081c1030e95 0x1d2e0e182ad15d6 0x14fa345cab70d15 0xe1445d453f8a32)) (q (w 0x17ec2f8858f0bb2 0x85440947a58146 0x28142b68999030a 0x157c0ca85cd0642) (w 0x1222e6c4850612 0x24ec1bf82fd099a 0x144b58197123a 0x204e24283090abe))) (q (q (w 0x10c02484cd03e1 0x20cc00482fd038a 0x12141db823f0436 0xdf2021c3090abe) (w 0x207417d8833047e 0xc242af84850086 0x253426589e8847f 0x27bc00381cf03ce)) (q (w 0x204c502823f0c4e 0x121422983090abe 0x86430b8840847f 0x2902420c4850612) (w 0x61449d881f034a 0x8fc10c86171082 0x173424283090abe 0x57e0af8654834b)))) (q (q (q (w 0x61211fc4530a41 0x115411f85cd8a3a 0x8fc1228822847f 0x11bc3be481f88de) (w 0x76c045481f903e 0x5bc31c408b83ba 0xe0c03d81e082df 0x2244d182490742)) (q (w 0x8fc03dc2fd0306 0x11c4237846b08a6 0x18da044c4550f7e 0x224324836d1086) (w 0x1154320881f0c8e 0x1214265881c8113 0x1154229808903bb 0x114c32187bf05f6))) (q (q (w 0x22631e80870c96 0xdb403d84f50c6d 0x18fc323895d030a 0x1f340ee851d0a42) (w 0x190c31c83630f7e 0x21c22986490c96 0x11c4237846b08ae 0x11543208089103e)) (q (w 0x20a4282815080f7 0xd641a887ec8113 0xf1c0eec18b0266 0x7ec4db41e18126) (w 0x92613e8ad4847f 0x2bca1c1c7570c8d 0x148c32343a1890a 0x11ae28c8646878f)))))) (q (q (q (q (q (w 0x191a10ac2150c8d 0x13fc323421b8436 0x11c6281864688df 0x191a265c4e70c8d) (w 0x121432344e589ca 0x88e1118646890b 0x191a1bbc3770c8d 0x136411544e78a3e)) (q (w 0x13d627e86468457 0x191a27ec4d90c19 0x1bdc32344ff8b2e 0x141641586468a07) (w 0x1e9a28cc8290c8d 0x1f3c323451f89b2 0x165e36d86468a47 0x191a305c60b0c8d))) (q (q (w 0x10e4323460d8c4e 0x189e26c888c8873 0x209a1dcc4d90771 0x20cc32346db89b2) (w 0x1d5e44786468def 0x221a3d3c9010c8d 0xebc32347cf89b2 0x89e26c8226875f)) (q (w 0x257237dc6fb0c8d 0x2074323481f89b2 0x144626c8510903b 0x1452413c4d91269) (w 0xc7c323451589b2 0x20a64ea8646863f 0x191a40cc8190c8d 0xa84323482b93de)))) (q (q (q (w 0x20ce47886468543 0x191a247c48f0c8d 0x13645234225844a 0x5460a886469083) (w 0x8a2421c4d913d9 0x136421d422989b2 0x49626c81248877 0x110a1a2c3450c8d)) (q (w 0x136455a444389b2 0x1da626c876890d7 0x191a10cc2190c8d 0x136457041cf839e) (w 0x13a6274864690fb 0x143a440c4d91145 0x9ec323450f89b2 0x221e26c892e84f7))) (q (q (w 0x191a444c8bd0c8d 0x295c3234825904a 0x223e5228646911b 0x191a1dbc3b70c8d) (w 0x197432343098612 0x1aa635486468cbb 0x2c227dc4fb0c8d 0x1dc32340b189b2)) (q (w 0x7f626c81fc80ef 0x26ca05ac0b50c8d 0x2be4323489189b2 0x225650286469127) (w 0x191a26cc4d90d7d 0x14fc323468b8d16 0x1afe40986468a7f 0x191a021c0430c8d))))) (q (q (q (q (w 0x22432341a5834a 0xe861d086468113 0x2642323ca330c7d 0x60c0c0855f048a) (w 0x22660ca823e9027 0x1e5a451c0ef123d 0x9ac16047978402 0x3fc1bd83be8583)) (q (w 0xdee55685bc81ff 0x12e199804b0825 0xcce2df810f13a5 0xefe02a81c50ebd) (w 0x15742ad84c70a19 0x131e1ea88228827 0x28a4286c73f11a9 0x190a2adc41f078a))) (q (q (w 0x161433845bd91aa 0x5cc50345858d82 0x1f641b685428e7f 0x6140dc88868a87) (w 0x5ac0b48a9c914b 0x16ec216854a9153 0x18b42a5442d89de 0x76c19d48bd8b82)) (q (w 0x134219dc82512c2 0x27ca18fc829063e 0x1924322891f14fe 0x1564276831f0c82) (w 0x1324434820303b6 0x1cec21a843d082e 0x13460eb8382863f 0xcec264831f0aba)))) (q (q (q (w 0x7ec434431f8992 0x157219dc4c90e76 0xcee19d84c91442 0x6aa39dca9d1259) (w 0x14440ed84c903ae 0x209a0d5c31f0676 0x247a18fc183059e 0xe3412c88bf1406)) (q (w 0x1cdc28882df03ae 0xb7c48f42598296 0x1cdc12c80870a22 0x7ec50542598296) (w 0x1414194433b8992 0xb640ed891f0992 0x96612c833b05be 0x1a5c333815d0d39))) (q (q (w 0x13240fd897c82bb 0xc3a12cc25905bf 0x219c42f430f83f6 0x1d1c4ba84d48677) (w 0x15744c9829502e6 0x11d4264817f0306 0x5fe16c87370406 0x1a7434c87d50ced)) (q (w 0x135632086670d36 0xc3c0d5824d02fd 0x6ce0d980d082ff 0x14d22c2c5850d75) (w 0x16345684699892e 0x1f1e3e386a48fab 0x105c21f84670d39 0x17dc29884ed0aae)))))))) (q (q (q (q (q (q (q (w 0xba42e185c50daa 0x125c35084110d2e 0x2b3c35b455789a6 0x17dc3d48467104b) (w 0x209e2df85c50b66 0x19a423380e11401 0x209c1748ad10d4a 0x9ac07086ba904f)) (q (w 0x15cc3d487c71426 0x209c2c684670bf6 0x155c20b843f049a 0xabc0ed838d06b6) (w 0xc3c16f831f0a22 0x132412c817f0356 0x1b5c174417f849a 0x23fc2b042598a62))) (q (q (w 0x76c26981d7010e 0xc7e26482df0a22 0x147c28889790719 0xc7c0bf82df0992) (w 0x966135825882ff 0x5fc26484d11415 0xe741a0844e85bf 0x76c2ae81ab0ab2)) (q (w 0x6ae18784c905be 0x1efc0d588450e3d 0x5fc0d584c90a0a 0x15740ed832885bf) (w 0x6ac264850505be 0x8043bc417f82fe 0x9444f2824e8357 0xb7e54c83b2849f)))) (q (q (q (w 0x231a187c31b1251 0x17740cf431b8402 0x10e419d82fe833f 0x12141b884e7097a) (w 0xca617d881c863f 0x14a219dc6b90011 0x25921a0c2850a36 0xe3609c8843121e)) (q (w 0xe361c682d50355 0x17742fb8a2709b1 0x24ac4168298873b 0x8241ce85af0b72) (w 0x19921cec6410c7a 0x290c3f3868f0702 0x61c0da839d0d0e 0x4ac100817903e2))) (q (q (w 0x117412d845708b6 0x4e40b381630296 0x5e61c681390f2e 0x1d0c0c281bd03e1) (w 0x5e41a08515073b 0xe720bcc38d0272 0xf0435988e50682 0x4e40b3845d02f2)) (q (w 0x80c55c417988ae 0xe7628a838d830a 0x1ef43b389cf0529 0x5e412d820105ea) (w 0xe744d882f28873 0x10e42af849b0402 0xb140c2439d82f2 0x18ea161c2890586))))) (q (q (q (q (w 0x15cc32582bb0f52 0xdb447580e10bd2 0x190c12d86370873 0x1d941ce82c30c7a) (w 0x5e422e864108ae 0x268435142c388b6 0xe7634a86610d8e 0x16ba21fc45d0a39)) (q (w 0x67e04b89d3033e 0xb0c16b843f151d 0x5b40c242c382f2 0xb5e16d831a82db) (w 0x56c1b686b30ff5 0x194c142841f01c2 0xbc4326865b0cb2 0x299c0c282d509ee))) (q (q (w 0x116c22b82d71086 0xb0c16381790c82 0x67c31d40e188ba 0x99414286b30c7a) (w 0x96c32082d505e2 0x18f20cfc0c3058e 0x124c31d830115ca 0xa5435981a70362)) (q (w 0x96c320826508ea 0x115c0cf855f058e 0x384061845b08ba 0x1d020d3c1790586) (w 0x69c17882f505b2 0x5e422b845b033e 0x386070845d0586 0x17c446a834f08c5)))) (q (q (q (w 0x5e62f280f90e56 0xd341a9850d1219 0x67e1b6817907fa 0xadc3ba41a7944a) (w 0x1a3c35386c10412 0x115c13b8287034e 0x17320d3c36d01c2 0x22640c242858a42)) (q (w 0x116c14242c384fa 0x117432081a708ba 0xd4c2868462834f 0xf140bc83fd069a) (w 0x14740c282870d8e 0xb0a16bc36d0a42 0x10740d342c384ee 0xb0c22b868f0d2a))) (q (q (w 0x13bc06b86208587 0x90412186c10246 0x58415b8285050e 0x105c20e87650d4e) (w 0x1904070845b034e 0x69e161845708ba 0x12dc2dc8353158d 0x65c0fa81b5053e)) (q (w 0x35c077813d0012 0x4a409183c5007a 0xa1c12082430d8e 0x1ebc0b084170412) (w 0x115c361845d05ae 0xb0c0d3828508b6 0x190c22e864108b6 0x1c34267403d88b6)))))) (q (q (q (q (q (w 0x67c2d686b28247 0x198432d8659083a 0x115c01e815f0caa 0x117432080e108b6) (w 0x27fc504403d8c7a 0x1de2094c521097a 0x116c09441a7949e 0x26dc0c2403d807a)) (q (w 0x90613e8129832a 0x24f2121c1c31225 0xa8c3af427d8386 0x28543b44235846a) (w 0x8d4452891103e2 0x384079813b027a 0xb92079c27d043a 0xa4c1558885155e))) (q (q (w 0x3cc070827d043a 0xaac13e821d12ae 0x1724391413b81e6 0x9f410e82ab0276) (w 0x87413e891101e6 0x6fc4d484b281e7 0x116c55b8a21038e 0xf6079803c8277)) (q (w 0xb3433087af0c35 0x197c49982af059e 0x3840af813b0d66 0x117422d84570cb6) (w 0x4ee20e819e81e7 0x4ec1e0877d0d65 0x195c32c865b0cc2 0x6fe46e883a833f)))) (q (q (q (w 0x150210ec3c1133a 0x6120dfc55f037e 0x157c19285091102 0x35c47e864c846b) (w 0x210213ec2a90c52 0x8d4359827d097a 0x195c32c836d0cb6 0x3840af819f01e6)) (q (w 0x116c22e8457007a 0xc0c54e84f0846b 0x17d418288ad0daa 0x17842ad808d00c6) (w 0x197c54b87fb08ca 0x195c1b6815f0d66 0x15d213ec65b083e 0x14f443285f109da))) (q (q (w 0x8740df84a308ca 0x19340c2841f04fa 0x67c11a82d10596 0x196432b836d01e6) (w 0x11742af815f0cb6 0xf4070845b08ae 0x17c42ec836081e7 0x67e1b684650bc2)) (q (w 0x1e82080c101044d 0x6fe0028185032e 0x220c00481970dd9 0x70c0c282ad027a) (w 0x117422d851d0a42 0x3cc22b80ad0202 0x115c48f40f3807a 0x2654004413d81c2))))) (q (q (q (q (w 0x8d60cb821d83da 0x12ac05386191185 0x71422e89370012 0x5e41ff427d8abe) (w 0x5e650d864306da 0x1a9c2c6885705cd 0x143c12582af02f2 0x126c4838649116a)) (q (w 0xf0424a84930956 0x33c0fb80d7003e 0x8ac0f981410196 0x9f400280570156) (w 0x4f404281c5046a 0x190422d855f0296 0x3cc070803d015a 0x7e22e84570a3a))) (q (q (w 0x292c052809d1069 0xd4c2ee8611075a 0x12dc2dc85b7065e 0x4f6104836d053e) (w 0x32c02b81e90645 0x2143d581798282 0x4f406b882502c2 0x116c35b869d0d1e)) (q (w 0x7140da845d0c82 0x20c004422b88ae 0x21b431e417982f2 0x116c32180f302c2) (w 0x3443a38030846b 0xe0421c83c112f6 0x1992018c36d083e 0x116c31e8031027a)))) (q (q (q (w 0x58422b845d0c82 0x147411582350c86 0x24041801f0f82 0xf405681b5038a) (w 0x5e422d80f308ba 0xf43e0851d038a 0x209409e401f88ba 0x1782018c69d0d1e)) (q (w 0xdb42ad83c506a6 0xf040cf40d1883e 0x107c06886490efa 0x30c320803d0c6e) (w 0x52c068ca1f08ba 0x5e622b864502c2 0x3440cfc4570c89 0x3460708457123e))) (q (q (w 0x33c065830f1165 0x4fc0f588210102 0x12c2115c55f00ae 0x292c240848d099a) (w 0x1c5c2d583010c1e 0x1c6c0a0808d04aa 0x8ac0fa8187032e 0xf42af820901a2)) (q (w 0x30c3208a1f06da 0x2b431d817908ba 0x3cc31e80c3007a 0x71400440d18186) (w 0x30c079863c8457 0x2140178776846b 0x138a017c0cf01a6 0x177c30a88d51286))))))) (q (q (q (q (q (q (w 0x18ec104829f0ae6 0x8aa125c36d0782 0x33c0378111005e 0x50406b80450496) (w 0xf4056845b0abe 0x117406180f30c82 0x7a40f381b5143e 0x5e406882350f82)) (q (w 0x15c0cb81f3005f 0x24041828480df 0x5e401780cf1356 0x1174061803d08b6) (w 0x1fea041c7c100de 0xc409e815d14ea 0x35c022800901de 0xa12018c1b506da))) (q (q (w 0xf0431d8031003e 0x11743208a1f0106 0x30c079803d015a 0x1bc22b845b01c2) (w 0x15c0cb81f4803f 0x7c01781f08063 0xfbc0d682fe808b 0x20e1cd876300df)) (q (w 0xc9c041832301a5 0x4e409f802f1226 0xf400f8031008a 0x7e22e84570186) (w 0x1592017ca2d0c89 0x6544b680410472 0x117428e81290abe 0x63424d8930808b)))) (q (q (q (w 0x12ac4be40ad8abe 0x2b40f781f30ada 0x33e2d48468815b 0x11422e801f0159) (w 0x105c42740ad81c2 0x4ec04b864b0bb6 0x192431d863f06da 0x2a7432086350c86)) (q (w 0x218422d8681015a 0x11422e8457003e 0x11622b864501c2 0x1d8c3f5897900dd) (w 0x7c22e804507e6 0x232c411404588ae 0x1be0ff81fb0efa 0x7c22e84570d01))) (q (q (w 0x11a41a785bc815b 0x16fc2e285d90bee 0x4ec33040d185da 0xde40c2850904d2) (w 0x99454e87dd0c76 0x2184322863f01a2 0x6541df80ba81e7 0x1f1436140bb8abe)) (q (w 0x204c36a897f0d82 0x3442e1887b141a 0x99401e82ed030a 0x3cc28981950176) (w 0x7c430845b0abe 0x2b40fb845701c2 0x190402281fb03fe 0x119426c403d88ba))))) (q (q (q (q (w 0x1b02022c5dd0bee 0xf442840ad942e 0x34601880088177 0x3f403c81ed0291) (w 0x404004879901c3 0x2ec01e818d032e 0x1e40ff888481e7 0x70c01880090386)) (q (w 0x3cc05d81010ea6 0x2ee13582e880f3 0x240a068c0e101a1 0x38610082f3026e) (w 0x1e5c07089cf11d1 0x15c3a882aa81c3 0xb92079c75303d2 0x1e43a882ad07ce))) (q (q (w 0x70c079805701c2 0xa9410b882081e7 0x3f60f680570ea2 0x3f43c58221043d) (w 0x6340f681eb030a 0x38403c805701e6 0x87c018874e81e7 0xb2411d81c311ea)) (q (w 0x3f4575818481fb 0x1bb40e380d081fb 0x3cc01e80fd0386 0x1ab203cc07901c2) (w 0x2ea068c7610f6a 0xf6c05740e1943a 0x52c0908916815f 0x3f607485e281e7)))) (q (q (q (w 0x1b3a080c16f0c7d 0xec07940fd81fa 0x1d8434b403f807e 0x9a439340d181a2) (w 0x1a3407e868681e7 0x4862c286a08223 0x1fa209bc16108f9 0x1b820a0c1b1097e)) (q (w 0x163438e4149812e 0x31c19680c882bb 0x26f43e541798672 0x71e2af849f1226) (w 0x1ffa0f4c78b1385 0x7ae10085291572 0xbb405d81f70f71 0x18ac12c421784d6))) (q (q (w 0x1c4424b82af0892 0x88625e84d30ef2 0x205a115c8e91385 0x7fc0f94235810e) (w 0x92e15a8a928477 0x163c17689f50265 0x13c369427d8b8e 0xb1c35342a383ee)) (q (w 0x65c1a542a58d86 0xb0e0d284768553 0x139c24280431055 0x86c30689e8858f) (w 0x22343fb818503ce 0x205c03d82c7000e 0x6a424284e70cba 0x6a6154834b0b2e)))))) (q (q (q (q (q (w 0x86e043855108ed 0x86c28c88150d15 0xcd437b800706fe 0x139c17f8319060e) (w 0xd0c27d88330706 0x148c10dc1a9090a 0x20cc1bb881a8553 0x86c17d81a90686)) (q (w 0x197418542c7890a 0xbec0d484a90322 0x22424284e70436 0x15820c8c2a9058e) (w 0x6462738191010e 0x207210dc3b11309 0x139428c83d90a6e 0x6a424284e70436))) (q (q (w 0xbe410dc2c3046a 0x12145698049107a 0x8d417e8048846b 0x13340f94049890a) (w 0xc2c40e83bd0056 0xbec0d484770612 0x12143d3860b0092 0x1ec2b0402b89ce)) (q (w 0x86a015c4e70056 0x12417f8349068e 0x79c4a640498056 0x12142738877063a) (w 0x12401581910352 0x11b408f84508057 0x1a42b583728093 0x28c1ac805100a6)))) (q (q (q (w 0x18e440188bb0e3a 0x1941e1820c80d3 0x130c215889b0fea 0x1a1c34786650066) (w 0x17dc31c80690d2a 0x17142c3810f0bb2 0x18fc48b82e90b7e 0x4c2032c64101a2)) (q (w 0x8ea028c05101ce 0xc2422f4069831a 0x646424812e823f 0x54c35b84570cf9) (w 0x6a635286591246 0x9fc0c780290925 0x2052014c4a30abe 0x1064405418f890a))) (q (q (w 0x2b9c0c241e78836 0x83618482190c2e 0x25ea10dc0f50dd1 0x11c40a8423587ba) (w 0x117453c40898112 0x12141d0837c82a3 0x54601e81510abe 0xdfa11dc4ed0995)) (q (w 0x7c400384cd0652 0x1e22e845b0fee 0x1920a8c151033d 0x99403884b103ca) (w 0x88c00481bd14a2 0x12844a288730a82 0x103427a82ff1072 0x203c19884070812))))) (q (q (q (q (w 0xa84242888f075e 0x1912032c3090abe 0x21ac120407188a6 0x7960c0855f0452) (w 0x144c04682b50a4d 0x18ec52f80d90447 0x28dc3d2863d0c6e 0x2a3423485fb0b1e)) (q (w 0x1c41e2845308b6 0x90622c86410c92 0x200439782230c75 0x18f431c80d9069e) (w 0xf1412082238c6e 0x2a3422c86410c92 0x906038845308b6 0x1bc1438ab90309))) (q (q (w 0x1bc0d342a18efa 0x11a20d3c28f145e 0x19040d383c10446 0x114c22d8a8d08b2) (w 0x28ac12081a780e2 0x7ec52c422380e2 0xa3e1478a2f030a 0x192c47984b91061)) (q (w 0xd6c31b863d051e 0x88c23284670782 0x114c22d8a8d0c62 0x18ea111c24100e2) (w 0x81c401808d04be 0x18e401980d914be 0x190431b864b0c7a 0x114c22d8a8d08b2)))) (q (q (q (w 0x88c2c7824100e2 0x92a0d3c241034e 0x96c12f863f040e 0x297c401808d0c76) (w 0x18f431c863701b2 0x69c2fd858f0ae6 0x116432080710482 0x1c6229845b151a)) (q (w 0x1cba0d3c42b0425 0x24c3f98641069e 0x18f431c863701b2 0x1c4322802f0c6a) (w 0x1904229845b151a 0xd4c201402f88b2 0x2643eb4213874e 0x258c3c882268447))) (q (q (w 0x8d611a8aee844f 0x200c02780d70e95 0x1ccc09742419176 0x474437425f84a2) (w 0x74c302411d8a4a 0x19c0088337006e 0x215420081190a9e 0x3e42c1862d025e)) (q (w 0x10942df85c10b0e 0xde19c859e8023 0x9a404881530e4d 0xd4451883aa80cf) (w 0xccc2e74119869e 0x2d60ca80b483a7 0x79a147c60f09c1 0x1194548822f0622)))))))))) (q (q (q (q (q (q (w 0x1b542f885330a6a 0x1fcc12f858b0b0e 0xc2410c42a9825e 0xb0e08a8a768433) (w 0x2222163c0871405 0x146c0f542cb88d6 0xb36273889483d7 0x22a167c4551121)) (q (w 0x5540f0408b8306 0x2d61e380b483c3 0xdf2168c3c70d51 0x1ce411f42d78abe) (w 0xb6e12d876685b3 0x112172c4e7076d 0x10bc48b40458746 0x277440142f98766))) (q (q (w 0x9bc0bc42fb8146 0x13c410585ca85fb 0x1f4485420b84a2 0x1f63ab850304f2) (w 0xf8a181c19510f5 0x1f3c0d2416982d2 0x157c00280210046 0x8e043864a8043)) (q (w 0x7dc37781010539 0x7cc0348acb036a 0xc12d851303ea 0x8422b80e90332) (w 0x18f422b80230c72 0x25ca001c4530c86 0x1d4c01382630422 0xe0cc80030abe)))) (q (q (q (w 0xa6a010c25b0201 0xe1a01cc2990072 0x11a4189800b0836 0x17dc06480c708ca) (w 0x97c01a85af0afe 0x2440aa88df04a2 0x2c07381788333 0x4bc37f846508d2)) (q (w 0x15fc2b885f70192 0x1fea005c09102aa 0x83c073841b09b6 0x15ec2d1856305ee) (w 0x17c1c7807f0af2 0x3240638317001a 0x169202fc22f02aa 0x4c20d83110416))) (q (q (w 0x1bfc232846901ce 0x16042c385fb025e 0x94c117805f0afa 0x188c2d7877f0a6a) (w 0x55404881990016 0xc4c016400b879e 0x232425587ca805b 0x1ef414a81b11396)) (q (w 0x17e100852505ea 0x1ef426b81b10529 0x29920aac20105ea 0x121437d417980ae) (w 0x63410085d08333 0x11840a5886102b6 0x1b144fb418d8186 0x6140bc88210732))))) (q (q (q (q (w 0x8040aa87bd03e6 0x56c12d823f03d6 0x11840a5818d10c2 0x30c23088e30186) (w 0x24fc01288c88187 0xbd43de805f052a 0x52c226820103d6 0x1e0c298402584b6)) (q (w 0x1214104881f09be 0x1cdc32484a90902 0xbcc0eb8a55092e 0x614429863d0406) (w 0x18ec1328283051a 0x940ad828904b6 0x296c0ad82750296 0x7b41664025804a))) (q (q (w 0x1ae40a1801f039e 0x1d344ca80a701de 0x1c044405f8012 0x61424283830742) (w 0x7143b6801f0a3a 0x1bf4078813700aa 0x1bb434f86be800f 0x2ac2af801f03e6)) (q (w 0x15c0cb81450062 0x1602f80050fa6 0x247c1d9814b000e 0x292c1b688cc803f) (w 0x57a018c481090a 0x118401280c3003e 0xc41ac8858803f 0x9624284810146)))) (q (q (q (w 0x29c040808f05fd 0x1560e28a348063 0x2e202fc0b701fd 0x6544b681c50472) (w 0x6b426340818e46 0x6b41ea877c811f 0x2de0e381848157 0x2ac04782451572)) (q (w 0x246048825e811f 0x2ae0ea81db0555 0x3be0c281c30559 0xed41ea87070925) (w 0x23c24d855f00de 0x23e137809080df 0x2340598555025d 0x283c0378a4908b2))) (q (q (w 0x3c63bd89188123 0x29bc5388aa30bf5 0x25fc07880b30122 0x144c0ca8a0d1026) (w 0x1bc52484590abe 0xa7a048c297141e 0x18ec10486f90f2a 0x16cc098804f0c92)) (q (w 0xbb2059c587021e 0x2ce05985bf0c8e 0x2cc35285530dc5 0x116408f809114e6) (w 0x1bc524845508ba 0x7fc1008185141e 0x23a048c1f703f6 0x20405b408f8412)))))) (q (q (q (q (w 0x2ce22c80910a42 0x237c1288351019d 0x261c32c894b04de 0x1dc2067c68d0d76) (w 0xadc39388d713ce 0x9ac1108a7109de 0x61406782d30d4a 0x1a342908209038e)) (q (w 0x3a44eb80e50d76 0x1c0c05d40ff852e 0x1de435e41378f52 0x51609b82af056e) (w 0xb5433580330d79 0x5143528755089a 0x71c1048185019e 0xce35d868d0a42))) (q (q (w 0x19cc33082d30d59 0x14840e3818512f6 0x201c11140cf882e 0x5162b885f700a2) (w 0x16e437c8967053d 0x9ac12f81450b5e 0x1074104808f019e 0x3fc01986e3083e)) (q (w 0x292403780910166 0x116422a845d023e 0x71c2b340cf941e 0x2da0adc6950a42) (w 0x56c06786cd0a42 0xcc3718417083a 0x283c04880b301fe 0x115408f8a4900de)))) (q (q (w 0x2e2019c45d08b2 0x6540dc81c11156 0x148410f40918e46 0x23a40f486e301ae) (w 0xb0435e40b39386 0x2cc346866b0d4a 0x7a447488850eca 0x24412189c30c92)) (w 0x90c507806f1492 0x116422a845d023e 0x29ac55d86528123 0xb38d42)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,216055242899462),(1,123710024900743),(2,720663362091032714),(3,87421711753355),(5,2454411749914675955848129651376153),(8,6510962995287283700809683767083023),(15,794657),(16,100615918387233),(17,15101321340),(18,8375231684862942830623),(19,12550594695),(20,1121518917124546729),(21,15101280370),(22,1188994835135143942),(23,122610244862108),(24,4300375968708822302334909542457480),(25,122609975386144),(27,28110624723875666436874246),(28,1414163272303001611),(30,14966579315),(31,66498004340179023659360289),(32,11812520075),(33,8597187160924335685746),(34,71284395073505132211378290059744043040),(35,549711876443407409131537268882),(36,343042014917211998935973173808766475468940),(37,549711572403950893925779226763),(40,1288079523354763275),(42,15839486091),(45,12953493683),(46,435608955238943130092068502454892681674762),(47,120410952949907),(50,22747117217992675385674317067557357279233839087706),(51,37783174906860529969782809),(52,1384590),(53,28110587807869520008265734),(54,916177787583101432530488442964),(55,16711934167),(56,1004423125910388889),(58,7896012694752607789190),(59,8338910223695779127410),(60,102815881224307),(61,15101321425),(62,75264709050997310018199666),(64,118209782390960),(65,1008925627905343637),(67,16980386015),(68,136353536188530),(69,66498742295524109997809816),(71,299616248301339463385859964953),(72,1004420926954405920),(76,1751930493697449994),(77,2072745),(80,8043618185727237677083),(84,1107986125795041427),(85,102816216883354),(86,9298276029017134923869),(87,9076811512392851906713),(88,9076635854411373011059),(89,5030498141343689653481935330533408),(90,100615985455218),(93,11806461178467179749408),(95,1121531561172869304),(96,963857191877664907),(97,6509830169),(102,11611136139),(104,1135012671697158205),(106,16980345004),(109,9150296712869919252510),(112,299610809352780439751368302624),(119,102815881298074),(120,12282405014),(121,309519768837001461512527880214),(123,102814874558598),(124,3383643),(126,27506087995559712257204246),(128,105563720712225),(129,999919524538212491),(132,837756402579759239),(133,981871590655615111),(134,931005870987166365753912754266),(135,3383607),(136,4422025862299828705672540457263126),(137,8043618172539877081231),(139,16979984553),(140,26599578129812475840028694),(142,999917328266477718),(143,1008928926708514930),(144,856729468851422489244722987090),(145,2535600816705977789725482202652727),(146,74357129242571347149774963),(148,100617394978984),(155,299616248522722925113529073690),(157,4612203985716957085783),(158,34759975013187610776780826),(160,112712895373481),(162,8701453330775956303810168661205015),(163,999887088878010503),(164,11437526309087280939033),(166,930978063257944152151251673116),(167,8043645194137707954209),(168,14966579289),(170,9150521915397517869208),(171,8265123235304366096417),(172,85772108046369),(174,51512615428902368443526764086327394335),(180,123709756268697),(182,869293695404581017),(183,86871619674145),(190,122115158916690871899750440),(191,16979959863),(197,86744006622064543264923670),(199,136903694557298),(200,19647258430245742634549270),(201,1121499123901980838),(204,9298276041109548712050),(207,14966579296),(210,15101321330),(211,309521584070576445756839034909),(212,8228229747156544340001),(213,16980123836),(214,16711786672),(215,15168282804),(217,70427898814738446096171142),(219,11585897383967863488556),(221,139103322202272),(223,98967322091655),(227,14966718633),(231,119858177065074),(233,284745856257174233466464870422),(236,15906300077),(238,29319698144460634224582678),(239,13960224937),(240,436896996973076505),(242,8228085627021807526003),(243,307044495029292585181373857844),(245,2040001),(254,1139547059865198707),(258,3914940843157395123115444261830678),(262,1017936125963493490),(265,104584701379487791386869786),(266,100617462112370),(267,11807055684404653776928),(268,1017936123883069554),(269,1013430323420323997),(270,51687740717204678892404870),(272,76471052051670907375509536),(274,73752813929218680074698866),(275,1017933375104008307),(276,9076635854963142369395),(277,106115422879912),(281,35363183350732131538124806),(282,16980394202),(285,1108009765093417074),(287,1417382),(288,10552379831124628865055),(292,122607828803737),(293,11584848044704326213661),(295,11438305414780385902632),(299,75263971203753460492591283),(300,36574286156377732552253472),(301,1581239),(303,16926990841650492131721238),(307,1842038771873669164),(310,213857696276486),(314,106115221414041),(317,136904298569842),(318,130872344585080843985477654),(322,14631485620),(324,106114214789273),(325,136904164516009),(327,126034796857414182844719159),(336,136903694549145),(337,53500243579517186164908054),(338,1008909129190473792),(340,164715609056293214607258474154170909933590),(342,102816485294234),(352,309521584070553915114050027549),(353,981886975428763675),(354,12953542829),(355,139103322177696),(357,1121520566325100658),(358,117658885341298),(359,1013431426622922867),(360,68312352552513623454531698),(361,106115020071065),(363,15168430260),(364,1818797),(365,623996740321928744308330168472),(367,123157450309665),(369,9298010295746184970396),(370,1474674),(379,220457719136328),(380,999904680995987487),(381,26297162157928485549760538),(382,3122269039913937477638995475949369358056243206),(385,16711606453),(399,16980336754),(400,124259176734893),(401,96768298655878),(403,55616786528941771532173446),(405,15167217707),(413,7932820615057198104710),(415,1121513967308898456),(416,16711688373),(418,121510666362994),(426,1581110),(431,1585333595798208585),(440,15168397517),(442,1139531116678127770),(445,37782326473739374294351901),(450,1540279456910983183),(452,123324084749819053097779250),(454,136902151143592),(456,119861331779735),(459,1116992773347090489),(460,108864604602537),(462,5111781294601472406989464989786182),(464,16711590002),(466,3579439765654531617179110517549393493321203744),(473,123158188507169),(476,8191336272207493537907),(489,123709823836320),(491,123709622509772),(496,136904768757977),(497,123709756276889),(498,136903761952921),(500,68009604453651418717520008),(502,1121502421899804825),(504,12618117929805699014681),(506,1139547059730956440),(507,7626493056676983223126425174900808),(519,846816880043695580120248672326),(520,9150449853955188408377),(521,1139531665427103925),(522,4503237210804313755287719671758870),(534,63140865400600210088290008187105935388),(537,123709890977992),(541,1139547059865100403),(545,1139547060267753587),(548,139103053611165),(550,12953297049),(567,136905640812658),(569,139103322218657),(570,16980582593),(573,1013431975909130400),(574,999887088878067851),(578,1859698),(579,129754184630439),(583,16711491698),(584,12618009843414642122777),(594,299616249518986732075724759071),(595,1121531561642688681),(598,127556973363371),(599,124258371403944),(602,12617969311018801094687),(608,11812577450),(610,16980394157),(615,916113412467674390415538610231),(618,4543799557759496850596632258363447),(628,1004418178309595250),(629,1108009767241400434),(633,16980246704),(636,162181455118376),(637,14564294770),(638,76171514222283411542409331),(639,14899667058),(640,139103791808700),(643,11812462727),(649,1499200),(654,1753257),(655,9335169523761758765171),(656,1786029),(659,55313890563358362695893018),(668,963853886832238615),(671,1121515066619011186),(673,299616249482075199291347124249),(675,849264650346164774728439889952),(692,222652312666118),(693,224851335921670),(695,3449143),(696,3514655),(697,3547451),(699,3285257),(703,3514649),(704,3547417),(707,3383583),(710,9150593972441799458873),(711,3547423),(712,216057524879400),(713,1013430877135978650),(714,222656742391880),(715,15570878578),(716,1824026575072108616),(723,3579060201952221806617),(728,3547447),(729,3383611),(730,3416379),(733,14020088512500852293692),(739,3547457),(743,11806208973589243494429),(745,224306009833544),(747,102816619577514),(748,3383639),(749,284755528881373903497283764246),(750,3514711),(755,3514715),(757,916151799441142539984130727986),(758,19647258394216945615552526),(759,36574286205931623916429337),(763,3514721),(764,9150296712871999447073),(768,472917546782564396),(771,490938543972614188),(775,3416435),(779,15168135341),(781,309521584070576447957808676896),(783,36574286124867380446691360),(784,287236849089221411937397956634),(787,1135044010127851635),(790,3416445),(791,123623216985036756824997898),(793,3383667),(803,136352328237113),(808,309512515282083774287235506198),(814,1761394),(823,5801393134317497642352485331558432),(829,963870386419859479),(840,13023964301730452537376),(844,1693481561116835896),(855,65893320078456071998611591),(857,1117015867252736089),(858,9298167937122211668057),(863,8228229743860023091314),(868,14832836817),(869,2629919),(870,9150566944792560541789),(871,10551947470165694996502),(872,12987624804168506245152),(874,3449209),(876,71334297747797115429912608),(877,74357129242571351579500659),(878,26599578134303431016497166),(879,36574286124865180886564896),(881,3579082731495297900570),(882,609134810942670958924904456214),(883,4612122915974116999197),(885,309521584070549424160954171448),(886,12550717582),(887,1004403334365520010),(888,86441553801713007995387935),(889,94018847850526),(890,10551947470165694996494),(892,11437526296992653131814),(896,26296202859679909463449614),(898,309514328670813196232205615135),(900,1818839),(901,87420973473926),(903,2892097),(904,16980189360),(905,1013431976446206112),(906,1139516821281800360),(908,11806461196059701379097),(910,11437373169657520209951),(912,1121523865530884277),(914,36574286084320138514333728),(915,309519768837001462063827255318),(916,13651613032275862511698),(917,3449175),(918,27808651527870649867649046),(919,26599578080260235488083990),(920,309521584070549423609117614102),(922,114910240563337),(925,5821665632542669601245162621075488),(926,9150593984536427307062),(927,8301904116411758010391),(930,213310893555784),(932,103366643728523),(937,12550799526),(940,3416411),(941,16510402729),(942,26599578080260235488075790),(943,12282314894),(946,1135030266030686301),(949,3039553),(951,1116998273120780461),(952,37783211921949166198521888),(953,3039543),(956,16980082864),(958,16711876792),(960,9298275992726473170974),(962,1860050425496748082),(963,16576872534),(964,13651153631026661179442),(966,1116976274834137143),(967,37783396492986988307603485),(968,15167873163),(969,129757406134448),(973,606662256222175263997708968090),(974,16980541660),(975,7084369466306188484638),(976,95118897176722),(977,139104060407989),(978,13023797680638599102495),(980,11585073225236054728730),(982,15839396041),(983,1135026963334570077),(984,1139540462862172328),(985,106114147655833),(987,7084401006900703273116),(989,13872496542762007986201),(990,106115020226720),(993,1013431976446238880),(994,113643639274792352479641625),(996,130872713745144500380434487),(998,12953542816),(1000,859166961513258265664530341919),(1001,999887088878035079),(1002,6490985159134950370192605347315744),(1003,1747449987975569480),(1004,10551929440923711389721),(1005,136345415245849),(1006,16712106168),(1007,1292596872448065618),(1008,1585320401255899168),(1009,16926990841650492131688462),(1010,3210111812980367835146),(1014,29319698144468883111936022),(1015,124527033810824856198184985),(1016,136353803870233),(1017,29319698112917294823981078),(1020,716158662817693830),(1021,29319845736440270149648410),(1022,26296202859679909463449626),(1024,26599578080272879938953242),(1026,15168102569),(1027,1585333595798052896),(1028,136901614297260),(1030,846825948315481241548315213846),(1031,15168397451),(1032,9298023790046486437952),(1033,1103504516534673574),(1035,1818738),(1036,1121520564311597170),(1039,138546586230899),(1041,16712106200),(1042,8265123215508995792923),(1047,98416425255046),(1051,71334297747781722267123744),(1055,75264709168098047222538418),(1057,139101174341747),(1059,63145348291007673556275872826944610333),(1061,12618009843415447429145),(1062,139103389302988),(1064,1818807),(1069,9150287688076464742427),(1070,1837537373954220104),(1072,123158188458017),(1073,1666526483470770226),(1074,1108013066850345174),(1080,37783211944482009621430304),(1082,180165426779602950),(1084,16980320457),(1086,1139547059932266611),(1087,3579060207452397232153),(1091,9334894774494520754291),(1093,2040030),(1097,12349530226),(1099,11806479192865622065184),(1100,1499309),(1102,127558315458631),(1103,10403111055),(1104,139102986281117),(1105,8265006123571911745569),(1107,139100905865373),(1108,9150598470542459920441),(1111,86446239720617418101612566),(1112,15975272211790069907487),(1115,139101174472872),(1116,105563586494497),(1117,10551929453568162258958),(1118,1445724207648178236),(1119,16980320460),(1122,114362162716832),(1127,1761439),(1128,136903694557337),(1129,12618090910408166268950),(1131,309521584070535900715876286496),(1136,26599577909122899556614159),(1137,123155906756641),(1139,1103488024195801248),(1145,14020088505352482938909),(1147,1842004685268148230),(1148,123709890822301),(1149,12953403558),(1156,11611226254),(1163,105563720744993),(1167,123158188490785),(1168,15570673806),(1173,11437499272096421175334),(1176,616568497062287809880083726488),(1179,1108009767509737606),(1182,102816753819818),(1184,102816753746090),(1187,12987052816778589241376),(1188,101717107900569),(1190,127558450053296),(1191,9076631350813624942742),(1192,8264979100320718872634),(1193,16980443312),(1196,118208171556999),(1197,128105185640590),(1199,101716906614955),(1201,124259445203082),(1206,12349530288),(1207,122609976148001),(1208,12081045672),(1209,1474737),(1212,15034130641),(1213,16980345013),(1215,16980541628),(1221,9150548930945954291766),(1222,1117015863091470423),(1223,1013428127618662560),(1231,16443203765),(1234,8265118743802790084760),(1238,16510574751),(1240,1121531562716274869),(1244,86871821639814),(1245,12349530290),(1247,1013431426757615773),(1248,9150566931049000927325),(1250,102816283967549),(1251,103367622207080622914215958),(1252,1139534415279677597),(1253,12953403561),(1254,986391134543888539),(1257,11437499272096421175318),(1261,3039519),(1263,122607896027314),(1265,74355800923858063028699251),(1269,14698520746),(1272,869291496649851040),(1275,117661771554950),(1278,96718677800160054364004384),(1283,83566574952471),(1286,1107989424464371878),(1287,14967038048),(1288,981886983817388059),(1289,9150404801458388541468),(1292,1108009767509876870),(1297,10552357313124948500506),(1298,136345952133207),(1299,106394770402078992993280032),(1300,12987052816778924843040),(1308,1392809),(1309,8043744286519219970071),(1311,309514329703889412803088572422),(1312,13960085673),(1316,14967037982),(1317,111829881506892948957519927),(1318,1824007880823758854),(1320,15168151725),(1325,86871888371745),(1326,1441254689458290720),(1328,7121285480151480795289),(1331,16980123817),(1332,9150566947541339070491),(1334,284753715345052498618726211606),(1335,106394770402113081544810528),(1336,9298140900131283918875),(1342,117657945514073),(1344,11585046203638290464813),(1345,136349643120727),(1346,9150548933144977547322),(1347,8043618171438351753274),(1350,123155906789409),(1352,12987070831177367224352),(1354,9150593984536695742522),(1355,284755528844466903997535723542),(1357,1013430876934234265),(1358,1116998272919207993),(1359,85766269313055),(1361,15975443353523980730400),(1362,609134810942670958924837101590),(1363,12654984380961251581974),(1364,1139540460647653546),(1365,86871888109601),(1367,16711639213),(1368,309512515282083774287235506190),(1369,10551803340134145040398),(1371,16711811245),(1374,1950076232918024206),(1375,230281935322067132098109628426),(1376,15168225463),(1377,1017936124017287282),(1378,1400667868462891030),(1380,12765664862997775466522),(1381,12080971918),(1382,7084369463005371957271),(1390,123709957578905),(1391,12986944724889504055321),(1393,284752808613717738307371589654),(1394,284752808613717738307371589657),(1398,9150449851754554531870),(1400,123159329734855),(1402,9150296712868308394014),(1403,56826192049474558835769484),(1408,136904298659993)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2457734,get4 s2457734 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2457734 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x1d141a880990265 0x15c42fb87e108ce 0xbb430085308133 0x2de04c85c50c46) (w 0xf341e58771057e 0x1044110861f0d46 0x1a8405982d30d2e 0x1b8c0738687045a)) (q (w 0x29c4453897e8173 0x1b8c05c84ed09de 0x1a8a05cc6a10d36 0x33e20b841d12f6) (w 0x33c37180b91421 0x14840e381850102 0x116408f80910d36 0x1bc524845508ba))) (q (q (w 0x3ba037c033141e 0x1b8c06b80ab03fe 0x292450780330c7a 0xce22c864300de) (w 0x107420b897b0c95 0xcc0fd81ff030a 0x11640378a0f0c86 0xb7422484128067)) (q (w 0x157c4a7826080df 0x1a9407486968103 0xecc2268a5a8123 0x1154507803308ba) (w 0x2ac4b780328157 0x1494092865c8067 0x80416d40ab8066 0x149401985608173)))) (q (q (q (w 0x7cc4af81f481df 0xd1436d88f881ff 0x49601983d708f2 0x2a720adc5f90d55) (w 0x263a0afc2710a26 0x99c2984125824a 0x11a41868abe82f3 0xd40518ae3096a)) (q (w 0x17dc2ee87fd0e02 0xd6104871d0b5e 0xd6c0c6c5f715bd 0xd3c1a8875c8383) (w 0x1f5a0eac7a515be 0xc4c00681a304da 0x3240a48a290a6a 0x16042d885f10c3a))) (q (q (w 0xfc43f685df0bb2 0x13f20d1c26f012e 0x75e2af853b0a16 0x19020edc20904a9) (w 0xcc53e41e98066 0xcc3f841ed8c8a 0x97413281908407 0x65404680c1105e)) (q (w 0x195407482b70a4e 0xc10186590cc2 0x114c043855f04b6 0xcc32080db150a) (w 0xbea060c1ed08ae 0xdb407480fd06a6 0x276c26740fd8d76 0xf2432c86610de2))))) (q (q (q (q (w 0x3044c5867b01fa 0x114c542864101b6 0xcc0f68457010e 0x8440e185d68183) (w 0x90424087de8417 0x19841b684ef044e 0x36c101865f0cb2 0x304105898b0c82)) (q (w 0x7b42298457010e 0x114c01982850066 0x75c14240c183da 0x36e22980330936) (w 0x14840eb84a70309 0xa120ebc55f0936 0x36c06042038066 0x3061e081ed010e))) (q (q (w 0x21c22981d70fb5 0xf0403d80330c82 0x8431d40db83da 0x863278417094a) (w 0x8454287cd0201 0x36c32c86270cbe 0x3040a5864108fe 0x1ec22983c10066)) (q (w 0x860f68457010e 0x8601081a503d9 0x20da060c4bd106d 0xadc46b40db86b6) (w 0x7b6019845e834b 0x784341420b807a 0x9c4060420f8d56 0x1c64157897e8183)))) (q (q (q (w 0x1b7c2fd84ed0b8e 0x9c4060835b15be 0x30612d845b041e 0x3c01685770af5) (w 0xea41d5806100fe 0x109c17680c70192 0xaf42e385810bb2 0x189430e861f0dbe)) (q (w 0x1f1427788d70dce 0x83c13880c10c96 0x612007c25b08b6 0x23444c851d01e2) (w 0x7a41058033001e 0x125c44e400f8042 0x177c31283ab0a6a 0x24c138819504fa))) (q (q (w 0x144c007867f0d82 0x840f4820b08b6 0xb62ec87ee801f 0x18635280910a85) (w 0xfec074800b0221 0xdb42ed8a970a86 0x2b7c19c803480ff 0x274c2d785f7008a)) (q (w 0xd603f868d0d36 0x1de2022c26f0c75 0x171203fc8430e2a 0x12f410b88370382) (w 0xc6401684908183 0x784320402d8602 0x75431d41118066 0x3c32080210383)))))) (q (q (q (q (q (w 0x6342d741e18066 0x63657289d3069e 0x82c22d81e10c71 0x8241ac87e283c3) (w 0x2974152420f95ca 0x161c36a85bf0f8a 0x83c34e82410b16 0x19fc360868f04de)) (q (w 0x82c22d867b03c2 0xcc010800f0c82 0x3c01e88e2801f 0x7863488a90801f) (w 0x121416b80b505a1 0x47e0078033023e 0xb92105c4850469 0x121401980b505a2))) (q (q (w 0x1de2428076841f 0x224c0c282150331 0x1214402855f1132 0x144c0888638843f) (w 0x165a088c11f08b6 0x162c18086d50d32 0x24c07486cf0e5e 0x47c107867e823f)) (q (w 0x1b0413880330d62 0x1a7435b825b0d4e 0x1dc088800f0042 0x87a03bc033001e) (w 0x21840078077063e 0x1214372407784b6 0x78410586c68223 0x3c01086bb0d42)))) (q (q (q (w 0x2a107c077072e 0x1a1c26a8677022a 0x2a9418081a28017 0x1a1c08ac097090a) (w 0x68e01986410abe 0xcc32080c10c75 0x45434a40c18042 0x157c0d181e10182)) (q (w 0x30601986410042 0x1214552802d0615 0x30434680970d7e 0x190400780210abe) (w 0x83c03b83970066 0x2b0c0cc82ee805b 0x180c24c405b80b6 0xda420d859507ee))) (q (q (w 0xc341d484651522 0x1fcc36a872b0be2 0x3a42c585870b4e 0x1a3434386750d9e) (w 0x19d2060c26f04e6 0x3043468687023e 0x18e407482a8822b 0x190408a80c10016)) (q (w 0x119400682fc8017 0x16c42f880c904a6 0x177c2ec80e50b02 0x36248880110fe) (w 0x446180855f0221 0x2c33e869b001a 0x8433d80c1022a 0x112005c0330c82))))) (q (q (q (q (w 0xc4c0f3400d80ee 0x119454887bb046e 0x17c430e80c70192 0x1fb42ef85d90b02) (w 0xbd2022c0970922 0x22dc4ad81b10272 0x14840d5895305aa 0x44402240c18402)) (q (w 0x1160198641012e 0x804060848500b5 0x18ec02286a5050a 0x157c324800b001a) (w 0xcc03b800f0042 0x1214106400b805a 0x902005c00f0016 0x1912006ca5d0d96))) (q (q (w 0x70431c400b8016 0x2c22d86410042 0x30c32280770066 0x18433c400b8c8a) (w 0x234c3e286bc801f 0x1a6a016c5df0c4a 0x19bc15b80458e62 0x144a007c00f05d2)) (q (w 0x171c2c7800f14ba 0x1924043815f005a 0x2c229845703d2 0x19da02dc25b0042) (w 0xadc2e3806194ba 0x2bd43e288d70c4a 0x16c04986850cf2 0x21c324863b04b6)))) (q (q (q (w 0x8400581e908ae 0x16e00584530056 0x3c52e82410cf1 0x19ba007c26f012e) (w 0x8043a94045808a 0x5240c3800f008a 0x171c2c785b113a6 0x114c324826f005a)) (q (w 0x16c04b8457010e 0xac010800b03d2 0x552007c00b08a6 0x115c03d815b04b6) (w 0x1a12016c14b0016 0x1cc2022c6ad02a6 0x1ca4560405b82be 0x1bac30e83010c66))) (q (q (w 0x16c04680c50f8a 0x96c0d4836d008a 0x190422b80870042 0xb400584530066) (w 0x6a402d804480ef 0xb4320808708a6 0x115c01980770cf6 0x1ec03b81550016)) (q (w 0x3c015814b0016 0x2e31a800b08a6 0x1e94099835108d1 0x1d44dd400f8316) (w 0x206410a883e805b 0x157c404818508de 0x16e12b82fe808b 0x5dc4bc86c90115))))))) (q (q (q (q (q (q (w 0x2adc19f877d005e 0x1d6229800b0066 0x2adc3be80bf1349 0x1de00580330abe) (w 0x1f6019855f00f9 0x128c2428865031d 0x3c2045c0330abe 0x4ac0f6402d805a)) (q (w 0x157c13f8228817f 0x61413c802c8183 0x2c06080bf0006 0x1402016c0330256) (w 0x2adc00540c190f2 0xb601680bf00f6 0x1f40c2827b017d 0xb6005802d091e))) (q (q (w 0x9a43ec80e700b9 0x1a5c2e3858f0b02 0x234c53685df0d0e 0x16fc02e407d8126) (w 0x43c072857f0ae2 0x8244e9825f0b5e 0x1a94346869b04d2 0x2fa02ec09300fa)) (q (w 0x1904016805d0056 0x1f72016c0210066 0xa140e1899f127a 0xb60058033005a) (w 0x1a7202ec3030015 0x192c0ea86a701e6 0x26c449880c10c76 0x2c010855f0936)))) (q (q (q (w 0x1904049802d08a6 0x8602e81810066 0x4a413282a301fd 0x144c0ca802913c6) (w 0x1d2014c0330abe 0xa428e81850522 0xb4095800b0042 0x8601986410126)) (q (w 0xa6005849b0e41 0x147402ecaaf0309 0x84014800b0066 0xa61d0800a8043) (w 0x16c03240758042 0x102427d82cb09d6 0x22c24284af0662 0x114c1fc852b0abe))) (q (q (w 0x1d4095800b00b7 0x18e2010c021005a 0x196010802d807a 0x123c02280330641) (w 0xa2022c00b090a 0xa4403b402980ca 0x123c0228029030a 0x84005863908ae)) (q (w 0xa6080802180ca 0xa4010845710c1 0x75c24d83e08043 0x2a014c08700f6) (w 0x2a022c0210682 0x2c022838d0516 0x7a2005c6350042 0x90431d4021944a))))) (q (q (q (q (w 0x2c46882a0808b 0x84413b89de80cb 0x14744b840758016 0x1d40ca87530066) (w 0xadc2f640758c7a 0x7dc0fa864b009e 0x23402081c512fe 0x3c43778813141a)) (q (w 0x1de2af81950016 0x3fc0ec805500b1 0x2c403b89e3030a 0x2c2af829703ca) (w 0x1d402ac195007a 0xf4019845f0a26 0x1d60de84c080b3 0x16431d407783f6))) (q (q (w 0x1904051800e80fb 0x1e9408c89468117 0x28c010808b0d56 0x86019864100fa) (w 0x190402286cb14b9 0x16fc10b40458066 0x1c9c4e9864b021e 0x1a9c2c680450d3a)) (q (w 0x1f405180210d82 0x8601980590c82 0x6540c9830313c5 0x116005855f0502) (w 0x77402cc3c100c9 0x190434386970146 0x70c4f5407d8066 0x11403e806507ca)))) (q (q (q (w 0x15428940458016 0x15601e803308be 0x18ec051800f0c7d 0x154019864100b2) (w 0xf4019845f008a 0xf431c86450042 0x860ff81c6801f 0x3e01e83b3001d)) (q (w 0x1a8a01ec0a303b5 0x190434d8a950276 0x1560518a6c808b 0x1661328b0115d9) (w 0x1f61f5862708fd 0x1852045c023001d 0x1d7c271804f157a 0x23412e81c5040e))) (q (q (w 0x20413b86ef0902 0x14740ca8185126e 0x2c019855f0a42 0xdb4007800308a6) (w 0xd641d6408183d2 0x184c2c785dd1176 0x13bc26e80938c2a 0x120431d80a30c92)) (q (w 0x20404581e906da 0x28c07e86a08163 0x24e0518092817f 0x2fc04984cf0c79) (w 0x114c05882270c76 0x22c0f4836d001e 0xfac03240818102 0x196007800b0102)))))) (q (q (q (q (q (w 0xcc2af80031431 0x20609b863a8007 0x1dac44b408b856e 0x7dc277869b09be) (w 0x120435d8749040e 0x1bbc4dd896d141a 0x25240ca80030606 0x1af4352800b0abe)) (q (w 0x14840198285010e 0x1a6a049c00f08a6 0x1aea006c727001a 0x34132826b1602) (w 0x1af4049868d1476 0x2c01980650d4a 0x7a4007808708a6 0x11042228048801b))) (q (q (w 0x2a7c01f81130076 0x7143a4823d0ebe 0x2a43778a0d1376 0x148428e818504ee) (w 0x114c00580330abe 0x144c0ca8457010e 0x22c201fc00f001a 0x13741538615040e)) (q (w 0x191c324881f0592 0x9431e81c3153e 0xdb401f863b0902 0x21c0a5807d03d2) (w 0x14740c2800b00f6 0x3c22985210066 0x207c3104049801a 0x18f407482b70c92)))) (q (q (q (w 0x2c03d814b00fa 0x3401f863b0046 0x89c007808703d2 0xfc00784530092) (w 0x35c1ac81348093 0x163c2ee82ad075a 0x1a5c30a86130386 0x28c240802509ba)) (q (w 0x7a41b6803f0c76 0x1f441958ac880cb 0x89c34b8091027a 0x12435584ef00ca) (w 0x8c01f863b03d2 0x21c006814b00fa 0x14740c2800b00f6 0x3c22985210066))) (q (q (w 0x3600784530c86 0x1d2430a8aa30ced 0x120450681f709ba 0x1bbc00181950082) (w 0x1a1433c800b0abe 0x1e040f4867d06da 0x14740c280870052 0x3422985210066)) (q (w 0x182001c00f08ae 0x1bcc4e2402393fa 0x133c2a582070cee 0x1704319862d0f12) (w 0x1b6425c80230b7e 0x2c001867500b2 0xdb4342867900f6 0x1e0434181e90cfa))))) (q (q (q (q (w 0x3404384530052 0x2bda001c00f08ae 0x26ec48b889f0076 0x3c40e28a0d03ea) (w 0x157c377819504ee 0x103a011c14b0016 0x11fc3f285dd0782 0x108430980eb01da)) (q (w 0x133c31084170846 0x32a01dc2b70246 0x65c01381f50036 0x2504156808501ee) (w 0xec33b86f31556 0xc0a580230c76 0x1a0c3c0851d030a 0x148433e86850052))) (q (q (w 0x115c0f4800d0cf2 0x3c229807b010e 0x1fea001c00b0066 0x1a3c39e807f0f5e) (w 0xc12d864106da 0x2544396400d8066 0xdb400680a3040a 0x284401980030c82)) (q (w 0x28ec102869a801b 0x1c4508800d0d1a 0x7ac10080210456 0x96c0058033089a) (w 0x1134005400d8006 0xb7c0b68a8c801f 0x34005814b0512 0x27c2006c12b0006)))) (q (q (q (w 0xa2403d8201118a 0xc006800b02e6 0x85412e4003805a 0x2c2af819504ee) (w 0x11bc3ee400d8006 0x8e001800b050e 0xa634384d50d41 0x1aa016c2490015)) (q (w 0x94c234830d0032 0x43c2fb83ab096a 0x17142a3842901ca 0x27f407081910b7e) (w 0x2a01dc26b056e 0x1e840c2403f8f66 0x654006802d016a 0xc105400d8006))) (q (q (w 0x10c11d852e805b 0xe9c1808597092e 0x22435f83670242 0x176407c86d5090a) (w 0x1d9423285f10bea 0x19042af8003005a 0x7b400681510066 0x84c1b38088805b)) (q (w 0x16fc41285d901f2 0xb43ea86b70d3a 0x54401986410006 0x80c48f81ed001a) (w 0xb3410e81ce805b 0x2c01980070d7e 0x7b40168003001a 0x10600182e4805b)))))))) (q (q (q (q (q (q (q (w 0xb40f6828304e9 0x8c016c0410016 0x67c438864a8083 0x13b448f876501a2) (w 0xf944bc88230062 0x1cd40d681390992 0x248426981510012 0x3340df8ab703f6)) (q (w 0x1040c2800b0936 0xc016848f03da 0x91c1c883268063 0x7e40c2853f09d2) (w 0xfc1f686af05e2 0x123c0188167051a 0x2c00181ed005a 0xc2428218805b))) (q (q (w 0x20c0654031805a 0xc8c09c813f01a6 0x6fc0dc81fb1212 0xb40198293030a) (w 0x27da006c00b001a 0x7fc3ad8a4100ae 0x157c018800d00d2 0x172006c1ed0066)) (q (w 0x34001848f0046 0xa24530400d805a 0x3416281ed02ce 0xbc006c00b005a) (w 0x49c1b8804c8047 0x2b0c407840b080a 0x3400184850112 0x8c00580850306)))) (q (q (q (w 0x145a005c0030742 0x12c420684070f36 0xc841128a51098a 0xcc24284af037a) (w 0x2c00681850006 0x116c02d402d8046 0xb4006800b0006 0xf1401d400b8042)) (q (w 0x185c10c8184801b 0x8600184850042 0x13e4127400b8016 0x3c0108022805b) (w 0xc015400b8016 0x1ec2001c00b08a6 0x45c25e800b9142 0x8600184fe801f))) (q (q (w 0xbe2011c003102d 0x1ea2017c0030256 0x1aac34986c7056e 0xce56e8a068063) (w 0x53c0a98add0cb1 0xee00186a50256 0x1b8a01fc00310a1 0x262020c6c1015a)) (q (w 0x11941af80510796 0x171406785870bee 0x26c10b81850b7e 0xf2c05b404382fe) (w 0xaf415f80e7079a 0x10743b886e30c3e 0x104402186a309de 0x1a7434b86a10d0e))))) (q (q (q (q (w 0x5fc36681848087 0x1b0434986e30136 0x6140bf86648093 0x105c20f897b0016) (w 0xee2005c4bd0dc6 0x1904336806f07be 0x9415a865b030a 0x1a3c09b808f02fe)) (q (w 0x3a411a809b0016 0x105c3d1400b8006 0x1b8c25e809b030a 0x2c34486a702fe) (w 0xfc02180e90092 0x24ac0cd802c8017 0x5142e285af05da 0x4dc12f82b30562))) (q (q (w 0x107434a820904d6 0x4da012c0e90dc6 0x1b0c347802d856e 0x1b8a012c0e9004a) (w 0x1a9c3568049883a 0x2c0208025009b 0xbe401f804301d2 0xb1a005c0030256)) (q (w 0x61445f897b08e6 0x9604d817f0886 0xd5c20040438c76 0x179c56e86f51382) (w 0x19c2dc865f0ae2 0x1aac34986c70062 0x1a52028c00301d2 0x15e074826b0116)))) (q (q (q (w 0x1a5433280111561 0x3a4068813705d2 0x824019825e8023 0x3a402b80110c76) (w 0x19a2008c00300a2 0x23c3c7865515ba 0x14400886890d5a 0xfc31e80e90086)) (q (w 0x4ac17c80030016 0x46105800b8006 0xce34780490d29 0x1b0c154865d0d69) (w 0x14632e86408093 0x194402440578146 0x13413580e900ae 0x3a400880410066))) (q (q (w 0xac00580210c7a 0xc09582f90016 0x19ac08e806e8017 0x92c0468a3b030e) (w 0x43c2d989d31256 0x26c10b81850b7e 0x1a34135820902fe 0x217421640118006)) (q (w 0xe2c31682c311ee 0x170404f8137062a 0xadc12c87250ee2 0x1af427789fd0e4e) (w 0xfc346826b0022 0x55a008c6bb0d36 0x14201dc12b0076 0x843468057001a)))))) (q (q (q (q (q (w 0xac10586b70d7a 0x1a9435d803b0022 0x1582005c00b0d36 0x3bc320400d8006) (w 0x8656e86608023 0x1ff42c4852d051d 0x119a01dc0550de2 0x147a020c35d0852)) (q (w 0x201c51f404986ea 0x161c2fb8467025e 0x16fc2e2835100a6 0x13615b88970bda) (w 0x18da028c48300d9 0xabc15a855d087a 0x1bc0c24053897a 0x1561ad86370f5a))) (q (q (w 0x251c20b80490c81 0x2acc06b805508ce 0x4b412840498262 0x18ec104826b026e) (w 0x161c08785f70092 0x14c17585bf0b8a 0x7ec3228649097a 0x7dc31e803f0136)) (q (w 0x2c21d84bd0f26 0x18bc2fe80508093 0xbdc2e985950baa 0x10440380e5084e) (w 0x18b42fb81310b76 0x17042e285870c66 0xadc27788970b7e 0x4b402640418c96)))) (q (q (q (w 0x10431d864b005a 0x10600583f90c92 0x16740be8773049d 0x14601f863a809b) (w 0xc540e485990099 0x1c1446b87710342 0x144104826b04b2 0x192432582b709de)) (q (w 0xfc31e80490082 0x26c0c240418c8a 0x10602080228093 0x18fa026c0a30e4d) (w 0x36409b40418082 0x16ec35186950ce6 0x7dc17585c10c5a 0x10d424e80d1129a))) (q (q (w 0x105c2198431086e 0x1dbc03981b280a3 0xb84023810909a6 0x164c08d87b702ea) (w 0x25ec2ae8395073e 0x12f40fe887d0f3a 0x19ca023c0030376 0x1363328a13009a)) (q (w 0x34402680d90101 0x1c041ac839c809b 0x2a7429c82090e4e 0x11c0268add0c76) (w 0x190432480510c7a 0x4ac005804101de 0x18fc0118003007e 0x25ec45080488017))))) (q (q (q (q (w 0x2e017800a8083 0x2b72017c8bd05d1 0xc01040478006 0x126001888a8043) (w 0x1f0c092839308a1 0x23439f83bb08f2 0x67443a404d8006 0x8244e980e304aa)) (q (w 0xc3400c803680a3 0xeac234846506d6 0x17c401e819d0dba 0x162c2c3856f0e56) (w 0x82405188bb0fc6 0x545628254806f 0x12b420a40138026 0x7cc0f880d70912))) (q (q (w 0x28c1008561040a 0x5601b804f0006 0x804226885b0409 0x28c00a898d078a) (w 0x56230864106aa 0x1e94051811908d1 0x118400a8687152a 0xf8a00ac64104b6)) (q (w 0x72c2c8403782e6 0x39401c829f0462 0x6740c4859b0002 0x1cac01e83ab0032) (w 0x162c1b785b50ade 0x22ec36e87e30b12 0xe12000c2090146 0x39402885af0bba)))) (q (q (q (w 0x238405182090026 0x19b2000c0010146 0x2a0a009c98d089a 0x81406c8013006e) (w 0xd5405180010402 0x1c2400a863d0c82 0x152a000c0030046 0x16d431682b91502)) (q (w 0x4cc3f1858904ce 0x17fc30788628027 0x82409980130b12 0xb3c0b883d28027) (w 0x1af427786ba802b 0x9bc01a401989be 0x3a41e2844d0cb2 0x8041028a691422))) (q (q (w 0xd6051846104b6 0x105c20f800f0cc9 0x28437182010066 0xce230825b0d1a) (w 0xd401bc7090c81 0xce00180010066 0xa43888449001d 0xcc3848461008a)) (q (w 0x4095825b0402 0x1914007c0230006 0x82401d80be8053 0xf6c503403381d2) (w 0x1a45654035809a 0x4c0b8804f0f7a 0x1af410284ef1422 0x2fc01980250402))))))) (q (q (q (q (q (q (w 0xd5401480010146 0x1cb2009c003006e 0x194c2268a11150e 0x1a6c051836d0bde) (w 0xa6277825b0d0e 0x134c304849702f1 0xcdc25c81d10976 0x1b5420085490a9a)) (q (w 0x16242c587590c5a 0x545088a87115e 0xa43208525006a 0x80401286a309de) (w 0x1a8434d86870d3a 0x3c000825b0026 0x4c01586448027 0xc4458001001e))) (q (q (w 0x3e212837a8003 0x121a009c01f0c89 0x272c0f7818503c6 0x16ac2da8299036a) (w 0xbd4157826513a6 0x82410082f30f7a 0x96c31d80a30296 0x18f400080ef0c82)) (q (w 0x51a000c6390046 0x17dc537401f817a 0xae00181028053 0x22dc0c288e712fd) (w 0xe62019c17f14ce 0x6140ef814115e2 0xb6410082f50f7a 0x292c00c40358006)))) (q (q (q (w 0x80428340198412 0x7e001801e806f 0xd9201dc26f0319 0xb542798711035e) (w 0x1e1201ec1ab0402 0x1b4405985f10412 0x25ec4bf841709da 0xf40c288b70902)) (q (w 0x59c0bf847514ce 0xc0008817006a 0x1b1c04b803a807b 0x534338403b8cc2) (w 0x6341b78232808b 0x73412a83050072 0xa6404b884b0922 0xaec479865f10e2))) (q (q (w 0xec022842b034e 0x15cc2ec862d0daa 0x17c42f985f50b62 0x19043598a270bf6) (w 0x59c31e82090e12 0x205c01e803502c6 0xc44580030002 0xf60018142806b)) (q (w 0x1f4a022c0030e25 0xc23e404d8006 0x146001847a809f 0xbe2025c0030095) (w 0xc0a340538006 0xd601a86448007 0x15635088470d8d 0xf4c4df804511f1))))) (q (q (q (q (w 0x4e0098034808b 0xd62408a4b0909 0x4e12d80130c75 0xbd4023807505c5) (w 0x4c0b5820105e6 0x54185839880af 0xd8c02b80b9052a 0xdc17a87bd00a2)) (q (w 0x4c0b5825b0402 0x4c000816b0066 0x61aa80490046 0x228c01e40138c7e) (w 0x560268009014e 0xce1e280db128d 0x5ba00ac14b0029 0xfd201bc917008e))) (q (q (w 0x27240b28045008e 0x11c5668640809b 0x12028c165008a 0x54430400582c2) (w 0x181c2d98a80802b 0x9a404b872680af 0x16e046803c80b3 0xcea002c0070009)) (q (w 0x58400f8161000e 0x7e0b2821a800f 0x1fe202ecaa7138d 0x1c3c01940038006) (w 0x85a030c6410067 0x69434284bd0066 0x1a0c3cf8011078a 0xecc33f8679049a)))) (q (q (q (w 0x5fc22380d48067 0xf4419e805680cb 0xbc3b885bf0716 0x1e044fe82b7034a) (w 0x11c32780650d0a 0x6da02bc2090d06 0x16742d0824f02f6 0x1be400b80658ad2)) (q (w 0x37c06e810f0b66 0x173c0e981370b7e 0x1a0c02b8663056a 0x19e401980370412) (w 0x934341879f0cee 0x182005c0010016 0xce25e821701de 0x18cc35b80351099))) (q (q (w 0x16fc320843d0896 0x85c07780330082 0x714025403584d6 0x3d4004870b0056) (w 0xae02f80f512b2 0x192c4fe80290b89 0x1e22014c0070056 0x18cc19e803900d6)) (q (w 0x1dc41e880950b66 0x69439385bf005e 0x27f427782b7005a 0x1c014865b0d86) (w 0xea003c26b0412 0x9ac1e281a5000a 0x27f41d281a4800b 0x1c32080050d86)))))) (q (q (q (q (q (w 0x161358209006a 0xe4052809d00c9 0x43c2d982b503a6 0xcc2df86410cda) (w 0x9ac104821701de 0x5c0318064800f 0x16cc49589d30072 0x2ec09b85bf021e)) (q (w 0x1400380d1002f 0x18f4104800104d6 0xe22002c0130016 0x16cc31980390ad6) (w 0x74c2df80a5013a 0x1e15a820905d2 0x52002c0050c91 0x1448f814b009e))) (q (q (w 0x1a6a002c00b0002 0x7c32084ef0bde 0x11c02286a30ca6 0x140058165009a) (w 0x9400240138d42 0x2a6c4678a84802b 0xb0446b84170782 0x199c00a80d10d46)) (q (w 0x1a8434b84110026 0x14005824d0002 0x195439886a48027 0x2a7435580510d5a) (w 0x1af404b805c802b 0x35c02d40218042 0x594010802d0e4e 0x1b1c02c865e8053)))) (q (q (q (w 0x7c32080150052 0x1340238045153a 0x5a014c24d02ca 0x94068863f04d6) (w 0x1400980290412 0x1a00bc0010016 0x1904163822d1152 0x26c07788bf030a)) (q (w 0x9342a2817f0886 0x197c04b8786800f 0x18b402a8169135a 0x16fc2e085b301f2) (w 0x1c15a82e903a6 0x5c35580290ce2 0x400580050026 0x19043c380ae804b))) (q (q (w 0x1aec007836706da 0x1b1c012878d02d2 0x5c3558671000e 0x400982090052) (w 0x52003c0050016 0x3e0268047003e 0x1e3c35281691171 0x1aac00786690d5a)) (q (w 0xf2007c011049a 0xe027808d0006 0x8427784cf0219 0x2932009c24d153a) (w 0x120c35d85fd060a 0x203400c80130062 0x17742da860f0c3a 0x274c2d785ab021e))))) (q (q (q (q (w 0x11c54e801f0006 0x7dc1734003849a 0x133c30a85c70f92 0x1924325864304d6) (w 0xc068815902d2 0x4431e8043001e 0x14003814b01de 0x8c000824d0016)) (q (w 0x14c31c40018092 0xfc000863a8007 0x2002c2c90003 0x41c00040078386) (w 0x3e08280008017 0x2008c0fb0001 0x258c0004013854e 0x5e3768000802b))) (q (q (w 0x200cc93d0001 0x2aa4000401f939a 0x963e680008043 0x2014ca5d0001) (w 0x9c000402b910e 0xb61568000804f 0x52000c0790001 0x9ac01440158f22)) (q (w 0x6c00e80168053 0x760ae868e8037 0x1a9c40883c50c35 0x25cc260402f8d5a) (w 0x1c51c802d030a 0x5c245800c805b 0x12f40108184801b 0x13bc1f4873a802f)))) (q (q (q (w 0x91c17586ad005e 0x862c385bf055e 0x18ec1f48a9d0ff9 0x4c103823d003a) (w 0x15bc2f88a270042 0x64511858b0b0e 0x192407786410c72 0x24013801b030a)) (q (w 0x7dc10081fb002e 0x3c00589eb003e 0x28e401680d70022 0xac00b4009800e) (w 0x544dc800c8017 0x19e2006c02d0012 0x163c51186750052 0x81c2f586150b8e))) (q (q (w 0x61432080050026 0x7d411f86490156 0x340cb810b11f6 0x2400a84810016) (w 0x1c51c802d01ae 0x52c0128002800b 0x12401f8023000a 0xc03b80008007)) (w 0x46 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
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
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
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
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h8 h55 h59 h61 h72 h95 h103 h125 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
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
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3898 u8 8) u72 72)
  have u81 := (R (R Z3899 u8 8) u72 72)
  have u33 := (R (R Z3904 u8 8) u72 72)
  have u97 := (R (R Z3905 u8 8) u72 72)
  have u39 := (R (R (R Z3906 u8 8) u72 72) u103 103)
  have u50 := (R (R Z3910 u8 8) u72 72)
  have u114 := (R (R Z3911 u8 8) u72 72)
  have u56 := (R u63 (R u55 (R u39 Z2814 39) 55) 63)
  have u53 := (R u63 (R u55 (R u39 Z2820 39) 55) 63)
  have u51 := (R u63 (R u55 (R u39 Z2823 39) 55) 63)
  have u23 := (R u63 (R u55 (R u39 Z2826 39) 55) 63)
  have u87 := (R (R (R Z3900 u8 8) u23 23) u72 72)
  have u115 := (R (R (R Z3912 u8 8) u51 51) u72 72)
  have u117 := (R (R (R Z3913 u8 8) u53 53) u72 72)
  have u120 := (R (R (R Z3914 u8 8) u56 56) u72 72)
  have good : Claims4 f s2457734 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u120 (R u87 Z1217 87) 120),(R (R Z2300 u47 47) u61 61),Z3794⟩,⟨Z486,Z1430,Z2488,Z3978⟩,⟨Z658,Z1746,Z2997,Z658⟩,⟨(R u82 Z907 82),(R Z2115 u97 97),Z3439,(R u82 Z907 82)⟩⟩,⟨⟨(R u65 Z125 65),Z1277,Z2335,Z3861⟩,⟨Z530,Z1478,(R u115 Z2681 115),Z4063⟩,⟨Z719,(R u98 Z1837 98),(R u127 Z3056 127),Z719⟩,⟨(R u18 Z983 18),Z2166,Z3524,(R u18 Z983 18)⟩⟩,⟨⟨(R u65 Z232 65),(R u82 Z1325 82),Z2368,(R (R Z3907 u8 8) u72 72)⟩,⟨Z560,Z1516,(R u120 (R u117 Z2783 117) 120),Z4139⟩,⟨(R Z771 u95 95),(R u98 Z1936 98),(R Z3122 u128 128),(R Z771 u95 95)⟩,⟨(R u87 Z1063 87),Z2223,Z3615,(R u87 Z1063 87)⟩⟩,⟨⟨(R u1 Z415 1),(R Z1392 u95 95),Z2435,Z3939⟩,⟨Z628,Z1547,(R (R Z2935 u59 59) u61 61),Z628⟩,⟨Z804,(R u120 Z2051 120),(R (R u127 (R (R (R Z3263 u95 95) u119 119) u125 125) 127) u128 128),Z804⟩,⟨(R u82 Z1119 82),Z2261,Z3733,(R u82 Z1119 82)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1248,Z2313,Z3817⟩,⟨Z504,Z1437,(R u115 Z2629 115),Z4035⟩,⟨Z665,(R u115 Z1792 115),Z3004,Z665⟩,⟨(R (R (R Z940 u17 17) u23 23) u51 51),(R u34 Z2125 34),Z3462,(R (R (R Z940 u17 17) u23 23) u51 51)⟩⟩,⟨⟨(R u65 Z129 65),(R Z1286 u81 81),Z2343,Z3868⟩,⟨Z541,(R (R Z1496 u95 95) u125 125),Z2693,Z4076⟩,⟨Z723,(R u98 Z1841 98),(R u127 Z3063 127),Z723⟩,⟨(R u82 Z1000 82),(R (R Z2193 u47 47) u59 59),Z3572,(R u82 Z1000 82)⟩⟩,⟨⟨(R u65 Z239 65),(R u82 Z1332 82),Z2374,(R (R Z3916 u8 8) u72 72)⟩,⟨Z590,Z1532,(R u120 Z2794 120),Z590⟩,⟨(R Z776 u95 95),(R u98 Z1948 98),(R (R Z3198 u61 61) u64 64),(R Z776 u95 95)⟩,⟨(R u18 Z1077 18),Z2233,Z3620,(R u18 Z1077 18)⟩⟩,⟨⟨(R u1 Z423 1),Z1400,(R (R Z2460 u47 47) u64 64),Z3946⟩,⟨Z634,(R (R Z1629 u31 31) u64 64),(R Z2961 u125 125),Z634⟩,⟨Z810,Z2065,Z3325,Z810⟩,⟨(R u87 Z1158 87),Z2267,Z3741,(R u87 Z1158 87)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1262,(R Z2325 u125 125),Z3837⟩,⟨Z518,Z1441,(R (R u115 Z2643 115) u119 119),Z4047⟩,⟨Z669,(R u34 Z1811 34),(R Z3013 u114 114),Z669⟩,⟨(R u115 Z953 115),(R u98 Z2145 98),Z3488,(R u115 Z953 115)⟩⟩,⟨⟨(R (R Z190 u66 66) u72 72),(R u18 Z1299 18),Z2356,Z3879⟩,⟨Z546,Z1501,(R (R (R u117 Z2748 117) u119 119) u125 125),Z4115⟩,⟨(R (R Z748 u31 31) u47 47),(R u117 Z1886 117),(R (R Z3093 u59 59) u64 64),(R (R Z748 u31 31) u47 47)⟩,⟨(R u82 Z1011 82),Z2198,Z3579,(R u82 Z1011 82)⟩⟩,⟨⟨(R u39 Z315 39),(R (R Z1364 u31 31) u59 59),Z2380,Z3923⟩,⟨Z615,Z1536,(R (R u120 (R Z2906 u119 119) 120) u128 128),Z615⟩,⟨Z781,(R u55 (R u39 Z1968 39) 55),Z3220,Z781⟩,⟨(R u18 Z1094 18),Z2243,Z3639,(R u18 Z1094 18)⟩⟩,⟨⟨(R u65 Z440 65),Z1413,Z2470,Z3959⟩,⟨Z646,(R (R Z1655 u95 95) u128 128),Z2968,Z646⟩,⟨Z819,(R Z2086 u33 33),Z3337,Z819⟩,⟨(R (R (R u87 Z1179 87) u95 95) u119 119),Z2271,Z3758,(R (R (R u87 Z1179 87) u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1268,Z2330,Z3849⟩,⟨Z524,(R (R Z1469 u31 31) u61 61),(R (R (R Z2670 u50 50) u51 51) u56 56),Z4054⟩,⟨Z695,(R u98 Z1826 98),(R u127 Z3045 127),Z695⟩,⟨(R u115 Z963 115),(R u98 Z2157 98),Z3498,(R u115 Z963 115)⟩⟩,⟨⟨(R u1 Z211 1),(R u82 Z1316 82),Z2361,(R (R Z3897 u8 8) u72 72)⟩,⟨Z554,Z1509,Z2753,Z4130⟩,⟨Z759,(R u34 Z1916 34),Z3112,Z759⟩,⟨(R u87 Z1051 87),Z2217,Z3595,(R u87 Z1051 87)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z1370,(R u127 Z2420 127),Z3930⟩,⟨Z621,Z1541,Z2912,Z621⟩,⟨Z789,(R u55 (R u39 Z1977 39) 55),(R (R Z3225 u125 125) u128 128),Z789⟩,⟨(R u82 Z1109 82),Z2255,Z3716,(R u82 Z1109 82)⟩⟩,⟨⟨(R u65 Z449 65),Z1424,(R Z2484 u128 128),Z3966⟩,⟨Z652,(R u98 Z1735 98),(R Z2991 u50 50),Z652⟩,⟨(R Z829 u72 72),Z2102,Z3412,(R Z829 u72 72)⟩,⟨(R u87 Z1210 87),Z2276,Z3763,(R u87 Z1210 87)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u120 Z1223 120),(R (R Z2302 u47 47) u61 61),Z3799⟩,⟨Z488,Z1432,(R (R (R (R (R Z2511 u17 17) u33 33) u50 50) u51 51) u53 53),Z3979⟩,⟨Z659,(R u39 Z1751 39),Z2998,Z659⟩,⟨(R u82 Z910 82),(R Z2116 u97 97),Z3452,(R u82 Z910 82)⟩⟩,⟨⟨(R u65 Z126 65),Z1280,Z2337,Z3863⟩,⟨Z531,Z1490,(R u115 Z2682 115),Z4064⟩,⟨Z720,(R u98 Z1838 98),(R u127 Z3057 127),Z720⟩,⟨(R u18 Z986 18),Z2170,Z3553,(R u18 Z986 18)⟩⟩,⟨⟨(R u65 Z233 65),(R u82 Z1328 82),Z2369,(R (R Z3908 u8 8) u72 72)⟩,⟨Z565,Z1527,(R u117 Z2787 117),Z4140⟩,⟨(R Z773 u95 95),(R u98 Z1937 98),(R Z3123 u128 128),(R Z773 u95 95)⟩,⟨(R u117 (R u87 Z1064 87) 117),Z2224,Z3616,(R u117 (R u87 Z1064 87) 117)⟩⟩,⟨⟨(R u1 Z417 1),(R Z1393 u95 95),(R (R Z2456 u47 47) u64 64),Z3940⟩,⟨Z630,Z1551,(R (R Z2938 u59 59) u61 61),Z630⟩,⟨Z806,(R u120 Z2054 120),Z3317,Z806⟩,⟨(R u82 Z1120 82),Z2262,Z3735,(R u82 Z1120 82)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1251,Z2315,Z3823⟩,⟨(R Z509 u66 66),Z1438,(R u115 Z2635 115),Z4039⟩,⟨Z666,(R (R Z1794 u97 97) u103 103),Z3007,Z666⟩,⟨(R u87 Z948 87),(R u34 Z2128 34),Z3463,(R u87 Z948 87)⟩⟩,⟨⟨(R u65 Z130 65),(R Z1287 u81 81),Z2345,Z3873⟩,⟨Z543,(R (R Z1497 u95 95) u125 125),(R u117 Z2733 117),Z4077⟩,⟨Z724,Z1852,Z3071,Z724⟩,⟨(R u82 Z1007 82),(R (R Z2195 u47 47) u59 59),Z3574,(R u82 Z1007 82)⟩⟩,⟨⟨Z244,Z1337,Z2375,(R (R Z3917 u8 8) u72 72)⟩,⟨Z612,Z1533,(R u120 Z2897 120),Z612⟩,⟨Z777,(R u98 Z1950 98),(R (R Z3199 u61 61) u64 64),Z777⟩,⟨(R u18 Z1081 18),Z2235,Z3632,(R u18 Z1081 18)⟩⟩,⟨⟨(R u1 Z424 1),Z1401,Z2463,Z3951⟩,⟨Z637,(R (R Z1630 u31 31) u64 64),(R Z2964 u125 125),Z637⟩,⟨Z813,Z2067,Z3327,Z813⟩,⟨(R u87 Z1161 87),Z2268,Z3742,(R u87 Z1161 87)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1264,(R Z2326 u125 125),Z3840⟩,⟨Z519,Z1442,(R (R u115 Z2645 115) u119 119),Z4048⟩,⟨Z670,(R u34 Z1812 34),(R Z3015 u114 114),Z670⟩,⟨(R u87 Z960 87),(R u98 Z2148 98),Z3489,(R u87 Z960 87)⟩⟩,⟨⟨(R u1 Z195 1),(R u18 Z1303 18),Z2357,Z3881⟩,⟨Z548,Z1502,(R (R (R u117 Z2750 117) u119 119) u125 125),Z4122⟩,⟨(R (R Z749 u31 31) u47 47),(R u117 Z1898 117),(R (R Z3094 u59 59) u64 64),(R (R Z749 u31 31) u47 47)⟩,⟨(R u82 Z1012 82),Z2200,Z3589,(R u82 Z1012 82)⟩⟩,⟨⟨(R u39 Z318 39),(R (R Z1366 u31 31) u59 59),(R u127 Z2411 127),Z3924⟩,⟨Z616,Z1538,(R (R u120 (R Z2907 u119 119) 120) u128 128),Z616⟩,⟨Z783,(R u55 (R u39 Z1970 39) 55),Z3221,Z783⟩,⟨(R u18 Z1095 18),Z2250,Z3641,(R u18 Z1095 18)⟩⟩,⟨⟨(R u65 Z443 65),Z1414,Z2476,Z3960⟩,⟨Z647,(R (R Z1656 u95 95) u128 128),Z2969,Z647⟩,⟨Z822,(R Z2089 u33 33),Z3339,Z822⟩,⟨(R (R (R u87 Z1180 87) u95 95) u119 119),Z2272,Z3759,(R (R (R u87 Z1180 87) u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1271,Z2331,Z3854⟩,⟨Z525,(R (R Z1470 u31 31) u61 61),(R u120 (R u115 Z2678 115) 120),Z4055⟩,⟨Z700,(R u98 Z1827 98),(R u127 (R u115 Z3049 115) 127),Z700⟩,⟨(R u18 Z971 18),(R u98 Z2158 98),Z3500,(R u18 Z971 18)⟩⟩,⟨⟨(R u65 Z221 65),(R u82 Z1319 82),Z2363,(R (R Z3901 u8 8) u72 72)⟩,⟨Z555,Z1510,(R (R (R Z2776 u50 50) u53 53) u56 56),Z4131⟩,⟨Z763,(R u34 Z1918 34),(R Z3118 u128 128),Z763⟩,⟨(R u87 Z1052 87),Z2219,Z3596,(R u87 Z1052 87)⟩⟩,⟨⟨(R u1 Z408 1),Z1381,(R u127 Z2424 127),Z3931⟩,⟨Z622,Z1542,Z2922,Z622⟩,⟨Z790,Z2011,(R (R Z3226 u125 125) u128 128),Z790⟩,⟨(R u82 Z1113 82),Z2256,Z3719,(R u82 Z1113 82)⟩⟩,⟨⟨(R u65 Z450 65),Z1425,(R Z2485 u128 128),Z3970⟩,⟨Z654,(R u98 Z1736 98),Z2992,Z654⟩,⟨(R u18 Z890 18),Z2103,Z3417,(R u18 Z890 18)⟩,⟨(R u120 (R u87 Z1212 87) 120),Z2285,Z3764,(R u120 (R u87 Z1212 87) 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u120 Z1226 120),Z2303,Z3810⟩,⟨Z497,Z1433,(R u117 (R u115 Z2525 115) 117),Z3980⟩,⟨Z663,(R u39 Z1764 39),Z3001,Z663⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u34 Z2119 34),Z3456,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩⟩,⟨⟨(R u65 Z127 65),(R Z1282 u81 81),Z2339,Z3864⟩,⟨Z532,(R Z1494 u95 95),(R u120 Z2690 120),Z4069⟩,⟨Z721,(R u98 Z1839 98),(R u127 (R u115 Z3061 115) 127),Z721⟩,⟨(R u82 Z997 82),Z2174,Z3560,(R u82 Z997 82)⟩⟩,⟨⟨(R u65 Z237 65),(R u82 Z1329 82),Z2370,(R (R Z3909 u8 8) u72 72)⟩,⟨Z571,Z1528,(R u117 Z2788 117),Z4165⟩,⟨(R Z774 u95 95),(R u98 Z1942 98),Z3177,(R Z774 u95 95)⟩,⟨(R u117 (R u87 Z1065 87) 117),Z2229,Z3618,(R u117 (R u87 Z1065 87) 117)⟩⟩,⟨⟨(R u1 Z420 1),Z1394,(R (R Z2458 u47 47) u64 64),Z3944⟩,⟨Z632,Z1552,(R Z2959 u125 125),Z632⟩,⟨Z807,(R (R Z2059 u72 72) u103 103),Z3318,Z807⟩,⟨(R u82 Z1121 82),Z2265,Z3737,(R u82 Z1121 82)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z1259 u17 17),Z2317,Z3833⟩,⟨Z512,Z1439,(R (R u115 Z2641 115) u119 119),Z4040⟩,⟨Z667,(R u34 Z1800 34),Z3010,Z667⟩,⟨(R u115 (R u87 Z950 87) 115),(R u34 Z2135 34),Z3465,(R u115 (R u87 Z950 87) 115)⟩⟩,⟨⟨(R (R Z164 u2 2) u8 8),Z1288,Z2351,Z3874⟩,⟨Z544,(R (R Z1499 u95 95) u125 125),(R u117 Z2736 117),Z4078⟩,⟨Z735,(R u39 Z1854 39),Z3087,Z735⟩,⟨(R u82 Z1008 82),(R (R Z2196 u47 47) u59 59),Z3575,(R u82 Z1008 82)⟩⟩,⟨⟨(R (R Z296 u66 66) u72 72),Z1341,Z2376,Z3918⟩,⟨Z613,Z1534,(R u120 Z2898 120),Z613⟩,⟨Z778,(R u55 (R u39 Z1961 39) 55),(R (R Z3200 u61 61) u64 64),Z778⟩,⟨(R u18 Z1083 18),Z2240,Z3635,(R u18 Z1083 18)⟩⟩,⟨⟨(R u1 Z426 1),Z1403,Z2465,Z3952⟩,⟨Z638,(R (R Z1631 u31 31) u64 64),Z2965,Z638⟩,⟨Z815,Z2076,Z3328,Z815⟩,⟨(R u87 Z1167 87),Z2269,Z3745,(R u87 Z1167 87)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1265,(R Z2328 u125 125),Z3841⟩,⟨Z520,Z1444,(R (R u115 Z2646 115) u119 119),Z4049⟩,⟨Z671,(R u34 Z1813 34),(R Z3016 u114 114),Z671⟩,⟨(R u115 (R u87 Z961 87) 115),(R u98 Z2151 98),Z3495,(R u115 (R u87 Z961 87) 115)⟩⟩,⟨⟨(R u1 Z205 1),(R u18 Z1305 18),Z2358,(R (R Z3895 u8 8) u72 72)⟩,⟨Z550,Z1503,(R (R u117 Z2751 117) u125 125),Z4123⟩,⟨(R (R Z750 u31 31) u47 47),(R (R Z1900 u97 97) u103 103),(R (R Z3096 u59 59) u64 64),(R (R Z750 u31 31) u47 47)⟩,⟨Z1023,Z2201,Z3591,Z1023⟩⟩,⟨⟨(R u87 Z340 87),(R (R Z1367 u31 31) u59 59),(R u127 Z2414 127),Z3925⟩,⟨Z617,Z1539,(R (R u120 (R Z2909 u119 119) 120) u128 128),Z617⟩,⟨Z784,(R u39 Z1971 39),Z3223,Z784⟩,⟨(R u82 Z1103 82),Z2252,Z3703,(R u82 Z1103 82)⟩⟩,⟨⟨(R u65 Z446 65),Z1421,Z2479,Z3964⟩,⟨Z648,(R (R Z1657 u95 95) u128 128),(R Z2989 u50 50),Z648⟩,⟨(R Z824 u72 72),Z2091,Z3341,(R Z824 u72 72)⟩,⟨(R (R (R u87 Z1181 87) u95 95) u119 119),Z2273,Z3760,(R (R (R u87 Z1181 87) u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1273,Z2332,Z3858⟩,⟨Z528,(R (R Z1471 u31 31) u61 61),(R u120 (R u115 Z2679 115) 120),Z4056⟩,⟨Z712,(R u98 Z1828 98),(R u127 Z3051 127),Z712⟩,⟨(R u18 Z972 18),(R u98 Z2160 98),Z3505,(R u18 Z972 18)⟩⟩,⟨⟨(R u65 Z225 65),(R u82 Z1322 82),Z2365,(R (R Z3902 u8 8) u72 72)⟩,⟨Z556,Z1513,(R u120 (R u117 Z2781 117) 120),Z4132⟩,⟨Z765,(R u34 Z1922 34),(R Z3119 u128 128),Z765⟩,⟨(R u117 (R u87 Z1053 87) 117),Z2221,Z3613,(R u117 (R u87 Z1053 87) 117)⟩⟩,⟨⟨(R u1 Z411 1),(R Z1389 u95 95),(R u127 Z2427 127),Z3937⟩,⟨Z624,Z1545,(R (R Z2933 u59 59) u61 61),Z624⟩,⟨Z793,(R u39 Z2013 39),(R (R Z3227 u125 125) u128 128),Z793⟩,⟨(R u82 Z1114 82),Z2257,Z3722,(R u82 Z1114 82)⟩⟩,⟨⟨(R u65 Z452 65),Z1428,(R Z2486 u128 128),Z3971⟩,⟨Z656,(R u98 Z1739 98),Z2994,Z656⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2106,Z3432,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u87 Z1213 87),(R (R Z2297 u47 47) u61 61),Z3773,(R u87 Z1213 87)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1235,Z2304,Z3816⟩,⟨Z498,Z1436,(R u115 Z2624 115),Z4034⟩,⟨Z664,(R u115 Z1780 115),Z3003,Z664⟩,⟨Z917,(R u34 Z2122 34),Z3460,Z917⟩⟩,⟨⟨(R u65 Z128 65),(R Z1285 u81 81),Z2341,Z3866⟩,⟨Z539,(R (R Z1495 u95 95) u125 125),(R u120 Z2691 120),Z4070⟩,⟨Z722,(R u98 Z1840 98),(R u127 (R u115 Z3062 115) 127),Z722⟩,⟨(R u82 Z998 82),(R (R Z2191 u47 47) u59 59),Z3561,(R u82 Z998 82)⟩⟩,⟨⟨(R u65 Z238 65),(R u82 Z1331 82),Z2371,(R (R Z3915 u8 8) u72 72)⟩,⟨Z588,Z1530,(R u120 Z2793 120),Z4167⟩,⟨(R Z775 u95 95),(R u98 Z1943 98),Z3196,(R Z775 u95 95)⟩,⟨(R u117 Z1069 117),Z2230,Z3619,(R u117 Z1069 117)⟩⟩,⟨⟨(R u1 Z421 1),Z1398,(R (R Z2459 u47 47) u64 64),Z3945⟩,⟨Z633,(R (R Z1628 u31 31) u64 64),(R Z2960 u125 125),Z633⟩,⟨Z809,Z2064,Z3319,Z809⟩,⟨(R u87 Z1156 87),Z2266,Z3739,(R u87 Z1156 87)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z1260 u17 17),(R Z2323 u125 125),Z3835⟩,⟨Z513,Z1440,(R (R u115 Z2642 115) u119 119),Z4041⟩,⟨Z668,(R u34 Z1810 34),(R Z3012 u114 114),Z668⟩,⟨(R u115 Z952 115),(R u34 Z2137 34),Z3467,(R u115 Z952 115)⟩⟩,⟨⟨Z175,(R u18 Z1297 18),Z2355,Z3875⟩,⟨Z545,Z1500,(R (R (R u117 Z2747 117) u119 119) u125 125),Z4114⟩,⟨(R (R Z747 u31 31) u47 47),(R u39 Z1867 39),(R (R Z3092 u59 59) u64 64),(R (R Z747 u31 31) u47 47)⟩,⟨(R u82 Z1009 82),Z2197,Z3578,(R u82 Z1009 82)⟩⟩,⟨⟨Z300,(R (R Z1363 u31 31) u59 59),Z2377,Z3919⟩,⟨Z614,Z1535,(R u120 Z2904 120),Z614⟩,⟨Z780,(R u55 (R u39 Z1964 39) 55),(R (R Z3201 u61 61) u64 64),Z780⟩,⟨(R u18 Z1087 18),Z2242,Z3637,(R u18 Z1087 18)⟩⟩,⟨⟨(R u65 Z437 65),Z1404,Z2466,Z3958⟩,⟨Z645,(R (R Z1654 u95 95) u128 128),Z2966,Z645⟩,⟨Z816,Z2080,Z3333,Z816⟩,⟨(R (R (R u87 Z1177 87) u95 95) u119 119),Z2270,Z3756,(R (R (R u87 Z1177 87) u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1267,Z2329,Z3848⟩,⟨Z522,Z1447,Z2647,Z4050⟩,⟨Z694,(R u34 Z1815 34),(R Z3017 u114 114),Z694⟩,⟨(R u115 (R u87 Z962 87) 115),(R u98 Z2154 98),Z3496,(R u115 (R u87 Z962 87) 115)⟩⟩,⟨⟨(R u1 Z207 1),(R u18 Z1308 18),Z2359,(R (R Z3896 u8 8) u72 72)⟩,⟨Z551,Z1504,(R (R (R u117 Z2752 117) u119 119) u125 125),Z4124⟩,⟨Z752,(R u34 Z1911 34),Z3111,Z752⟩,⟨(R (R (R Z1046 u17 17) u23 23) u53 53),Z2207,Z3593,(R (R (R Z1046 u17 17) u23 23) u53 53)⟩⟩,⟨⟨(R u87 Z343 87),Z1369,(R u127 Z2418 127),Z3929⟩,⟨Z618,Z1540,(R (R u120 (R Z2910 u119 119) 120) u128 128),Z618⟩,⟨Z787,(R u55 (R u39 Z1974 39) 55),(R (R Z3224 u125 125) u128 128),Z787⟩,⟨(R u82 Z1107 82),Z2254,Z3706,(R u82 Z1107 82)⟩⟩,⟨⟨(R u65 Z447 65),Z1423,(R Z2482 u128 128),Z3965⟩,⟨Z650,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R Z2990 u50 50),Z650⟩,⟨(R Z828 u72 72),Z2093,Z3355,(R Z828 u72 72)⟩,⟨Z1182,Z2274,Z3762,Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1274,Z2333,Z3860⟩,⟨Z529,(R (R Z1473 u31 31) u61 61),(R u120 (R u115 Z2680 115) 120),Z4062⟩,⟨Z718,(R u98 Z1836 98),(R u127 (R u115 Z3055 115) 127),Z718⟩,⟨(R u18 Z982 18),(R u98 Z2163 98),Z3506,(R u18 Z982 18)⟩⟩,⟨⟨(R u65 Z231 65),(R u82 Z1323 82),Z2367,(R (R Z3903 u8 8) u72 72)⟩,⟨Z558,Z1515,(R u120 (R u117 Z2782 117) 120),Z4138⟩,⟨Z768,(R u98 Z1932 98),(R Z3120 u128 128),Z768⟩,⟨(R u117 Z1058 117),Z2222,Z3614,(R u117 Z1058 117)⟩⟩,⟨⟨(R u1 Z414 1),(R Z1390 u95 95),(R Z2430 u103 103),Z3938⟩,⟨Z626,Z1546,(R (R Z2934 u59 59) u61 61),Z626⟩,⟨Z796,(R u39 Z2016 39),(R u127 Z3258 127),Z796⟩,⟨(R u82 Z1115 82),Z2258,Z3724,(R u82 Z1115 82)⟩⟩,⟨⟨(R Z484 u2 2),Z1429,(R Z2487 u128 128),Z3972⟩,⟨Z657,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2995,Z657⟩,⟨(R u82 Z906 82),(R Z2112 u97 97),Z3437,(R u82 Z906 82)⟩,⟨(R u120 (R u87 Z1215 87) 120),(R (R Z2299 u47 47) u61 61),Z3774,(R u120 (R u87 Z1215 87) 120)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
