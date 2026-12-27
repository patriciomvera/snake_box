import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2573931 : Store4 := (node (node (node (node (node (lf 155655) (lf 12282380454) (lf 16712016041) (lf 128655343566906)) (node (lf 87421443301511) (lf 1679561) (lf 133605831098546) (lf 87421443301511)) (node (lf 999887088878043286) (lf 133604958691475) (lf 3522847) (lf 999887088878043286)) (node (lf 3020251149) (lf 68725718605901) (lf 3383707) (lf 3020251149))) (node (node (lf 9597722763) (lf 1414162721943142426) (lf 1071985919098699946) (lf 131955220676686)) (node (lf 119307817394327) (lf 14564335817) (lf 1135043461982863540) (lf 119307817394327)) (node (lf 864779649745649816) (lf 16443449557) (lf 3359035) (lf 864779649745649816)) (node (lf 1360112928808026126) (lf 1827031) (lf 85772107743256) (lf 1360112928808026126))) (node (node (lf 113811198697611) (lf 68723839311901) (lf 1135037413930401964) (lf 136355146301546)) (node (lf 120407060603019) (lf 14027432139) (lf 16712106216) (lf 120407060603019)) (node (lf 819750800968704134) (lf 999917328870719638) (lf 3490127) (lf 819750800968704134)) (node (lf 1466419) (lf 14832836769) (lf 119857237147676) (lf 1466419))) (node (node (lf 14161191059) (lf 139100905906333) (lf 132507057856689) (lf 14161191059)) (node (lf 121506840682651) (lf 113813078204559) (lf 1958111) (lf 121506840682651)) (node (lf 10994736881380184383498) (lf 136903761928345) (lf 3457387) (lf 10994736881380184383498)) (node (lf 7852171315) (lf 16040878279) (lf 138549069316126) (lf 7852171315)))) (node (node (node (lf 1204363) (lf 100617260679318) (lf 1117024664621220008) (lf 138550948364346)) (node (lf 118207768879239) (lf 1630279) (lf 68727597867093) (lf 118207768879239)) (node (lf 1318945) (lf 133605361344659) (lf 3326245) (lf 1318945)) (node (lf 11879686315) (lf 16980353243) (lf 1425454) (lf 11879686315))) (node (node (lf 11476787339) (lf 103366643826858) (lf 68727060930605) (lf 119861129461846)) (node (lf 1269787) (lf 1663051) (lf 991347) (lf 1269787)) (node (lf 1482925) (lf 1761367) (lf 3350935) (lf 1482925)) (node (lf 1071953480082833550) (lf 14967070927) (lf 105563317338136) (lf 1071953480082833550))) (node (node (lf 927828394254614662) (lf 139101174472891) (lf 16175194319) (lf 138554572243056)) (node (lf 102815008776331) (lf 14832771277) (lf 2072701) (lf 102815008776331)) (node (lf 7046766631) (lf 14564384969) (lf 3391835) (lf 7046766631)) (node (lf 133602945179827) (lf 122060287901856) (lf 136349911810076) (lf 133602945179827))) (node (node (lf 12013756563) (lf 9298023808193998979228) (lf 1085498367919587504) (lf 12013756563)) (node (lf 8117288054694580748428) (lf 14027448525) (lf 3326211) (lf 8117288054694580748428)) (node (lf 102815948431499) (lf 1558296054712582170) (lf 3457393) (lf 102815948431499)) (node (lf 12148170901) (lf 130857454813382) (lf 113261912113206) (lf 12148170901)))) (node (node (node (lf 11208351879) (lf 35737953542169) (lf 1630362445917274154) (lf 128655746220096)) (node (lf 118209782145171) (lf 14430101703) (lf 136905641320661) (lf 118209782145171)) (node (lf 35736342732825) (lf 1744981) (lf 3326251) (lf 35736342732825)) (node (lf 15906250925) (lf 14832803997) (lf 1687630) (lf 15906250925))) (node (node (lf 13624500363) (lf 1548349) (lf 139104127639757) (lf 136353804124246)) (node (lf 50031738740763) (lf 120410282221707) (lf 942135) (lf 50031738740763)) (node (lf 100617059377319) (lf 122610110882003) (lf 3506497) (lf 100617059377319)) (node (lf 62126769446953) (lf 14966972575) (lf 131951596797976) (lf 62126769446953))) (node (node (lf 1204243) (lf 139100906021037) (lf 1958095) (lf 1204243)) (node (lf 120409073868939) (lf 15906480269) (lf 1711436585126035516) (lf 120409073868939)) (node (lf 11342766217) (lf 119311441666201) (lf 3318163) (lf 11342766217)) (node (lf 133603213631667) (lf 16309379299) (lf 105563719991326) (lf 133603213631667))) (node (node (lf 954862087250813074) (lf 1441187618913386528) (lf 7852679219) (lf 954862087250813074)) (node (lf 8117414157133615890572) (lf 16174948553) (lf 3547567) (lf 8117414157133615890572)) (node (lf 129205167055019) (lf 122610245066907) (lf 3211639) (lf 129205167055019)) (node (lf 16443154581) (lf 130857051930790) (lf 131953610063926) (lf 16443154581)))) (node (node (node (lf 13356032135) (lf 1531963) (lf 131407411962027) (lf 138551351017536)) (node (lf 118209782145159) (lf 7047094345) (lf 134706483601589) (lf 118209782145159)) (node (lf 12953329823) (lf 14832804051) (lf 3506479) (lf 12953329823)) (node (lf 1433647) (lf 139103053717661) (lf 1966192) (lf 1433647))) (node (node (lf 1171471) (lf 68723570860077) (lf 139104396091565) (lf 133055537627226)) (node (lf 120407194837147) (lf 129207314768011) (lf 8121131065) (lf 120407194837147)) (node (lf 11342766215) (lf 118211661586583) (lf 3342661) (lf 11342766215)) (node (lf 132504104607917) (lf 14967054545) (lf 102265050841116) (lf 132504104607917))) (node (node (lf 5570453523) (lf 106115557073053) (lf 1657386792527921232) (lf 5570453523)) (node (lf 8043618172539877081226) (lf 1504246261309030414) (lf 139104597410012) (lf 8043618172539877081226)) (node (lf 1400875) (lf 136903762026649) (lf 3309929) (lf 1400875)) (node (lf 1089973376486105234) (lf 15638225063) (lf 128653464518686) (lf 1089973376486105234))) (node (node (lf 47830836387863) (lf 12953551008) (lf 133605898215603) (lf 47830836387863)) (node (lf 1288047087694594062) (lf 12470512451469814947858) (lf 3359007) (lf 1288047087694594062)) (node (lf 1053937981860438154) (lf 990912328639266970) (lf 3375485) (lf 1053937981860438154)) (node (lf 3825655831) (lf 16712081641) (lf 105565599039546) (lf 3825655831))))) (node (node (node (node (lf 141838208024582) (lf 12282380438) (lf 136905372803273) (lf 131953878499386)) (node (lf 100615985504407) (lf 1745097) (lf 2007157) (lf 100615985504407)) (node (lf 999887088878043278) (lf 133605361377491) (lf 3178789) (lf 999887088878043278)) (node (lf 7315234859) (lf 68725718605853) (lf 1245208) (lf 7315234859))) (node (node (lf 11476770955) (lf 103916399648939) (lf 1941613) (lf 133054732320846)) (node (lf 972865490711134356) (lf 15638077641) (lf 1117027414004367540) (lf 972865490711134356)) (node (lf 160532187676712) (lf 14564368533) (lf 3391803) (lf 160532187676712)) (node (lf 97318524510375) (lf 1827023) (lf 86871619387416) (lf 97318524510375))) (node (node (lf 96217938911367) (lf 106115557187765) (lf 1135039063399170220) (lf 138554169589866)) (node (lf 120409073885339) (lf 14832738507) (lf 16712106200) (lf 120409073885339)) (node (lf 1384489) (lf 14564384981) (lf 3539279) (lf 1384489)) (node (lf 11289920813158069854226) (lf 122060556402896) (lf 128653330300956) (lf 11289920813158069854226))) (node (node (lf 10403111059) (lf 7084401006900703232156) (lf 132507057660081) (lf 10403111059)) (node (lf 121508719763613) (lf 1712209) (lf 1949918) (lf 121508719763613)) (node (lf 102816082665643) (lf 1794139) (lf 3285391) (lf 102816082665643)) (node (lf 4094107701) (lf 16040878247) (lf 136351119769646) (lf 4094107701)))) (node (node (node (lf 9799024774) (lf 35737953558553) (lf 59930564976683) (lf 113262583201856)) (node (lf 118209782161559) (lf 13893181639) (lf 68727597867061) (lf 118209782161559)) (node (lf 18144022470681) (lf 981902380739747986) (lf 3211559) (lf 18144022470681)) (node (lf 12684992683) (lf 14832853149) (lf 1490998) (lf 12684992683))) (node (node (lf 13624270987) (lf 103366643826842) (lf 139104396091627) (lf 128657222615126)) (node (lf 32437673631771) (lf 58829979639883) (lf 991319) (lf 32437673631771)) (node (lf 12081004712) (lf 5839151175) (lf 3375425) (lf 12081004712)) (node (lf 1071952929991475342) (lf 14967070879) (lf 113259898847256) (lf 1071952929991475342))) (node (node (lf 927837190347636870) (lf 103916399665309) (lf 1958123) (lf 136355683172466)) (node (lf 120407194820747) (lf 15906513101) (lf 1711436585663037532) (lf 120407194820747)) (node (lf 3825606697) (lf 16711885015) (lf 3473755) (lf 3825606697)) (node (lf 133603213615283) (lf 120960776274080) (lf 138548935098396) (lf 133603213615283))) (node (node (lf 14161240211) (lf 1581121) (lf 1085498367919390896) (lf 14161240211)) (node (lf 8117414157133615939732) (lf 14027448521) (lf 3350935) (lf 8117414157133615939732)) (node (lf 129205167038635) (lf 1558295504352788506) (lf 3482023) (lf 129205167038635)) (node (lf 16443154611) (lf 130857454813350) (lf 117659958689846) (lf 16443154611)))) (node (node (node (lf 13355835527) (lf 35737953443865) (lf 1630361895557480490) (lf 131954281152576)) (node (lf 100615985488007) (lf 14430036103) (lf 136905641320629) (lf 100615985488007)) (node (lf 88521357631641) (lf 7852433491) (lf 3359023) (lf 88521357631641)) (node (lf 12684992653) (lf 16980353229) (lf 1753174) (lf 12684992653))) (node (node (lf 7453250302387237781643) (lf 35738222026781) (lf 139104127639725) (lf 138552827412566)) (node (lf 87421711769747) (lf 129206375243915) (lf 712759) (lf 87421711769747)) (node (lf 11745435815) (lf 119311441748167) (lf 3522881) (lf 11745435815)) (node (lf 106114751783085) (lf 14967087321) (lf 136349643374616) (lf 106114751783085))) (node (node (lf 3422724115) (lf 139100906021021) (lf 1958063) (lf 3422724115)) (node (lf 6862900449933387776138) (lf 1695823) (lf 139104664527069) (lf 6862900449933387776138)) (node (lf 15637749927) (lf 136903762043033) (lf 3514795) (lf 15637749927)) (node (lf 133602945163411) (lf 16242262243) (lf 113260301500446) (lf 133602945163411))) (node (node (lf 954862087519248530) (lf 1441187618644951072) (lf 134706483716307) (lf 954862087519248530)) (node (lf 1302559) (lf 1080978823360118984) (lf 3383707) (lf 1302559)) (node (lf 129204361715851) (lf 999920078253867210) (lf 3342711) (lf 129204361715851)) (node (lf 1499191) (lf 1908841) (lf 133053121708086) (lf 1499191)))) (node (node (node (lf 109962438189190) (lf 1414163272303001642) (lf 1071986469458690250) (lf 117661569302606)) (node (lf 6715326495144419672198) (lf 14027399367) (lf 139104933028053) (lf 6715326495144419672198)) (node (lf 10805813401) (lf 16443416787) (lf 3522863) (lf 10805813401)) (node (lf 1360113478899417126) (lf 139103053652125) (lf 1982578) (lf 1360113478899417126))) (node (node (lf 43433863667727) (lf 68723570860061) (lf 132507057627309) (lf 136354072559706)) (node (lf 102814874558611) (lf 1053962173398221003) (lf 8121032761) (lf 102814874558611)) (node (lf 12282355879) (lf 999917878962176198) (lf 3359055) (lf 12282355879)) (node (lf 132504104607913) (lf 14967054497) (lf 105563585773596) (lf 132504104607913))) (node (node (lf 10134659219) (lf 139101174472877) (lf 1657386792527921200) (lf 10134659219)) (node (lf 1286173) (lf 1504245711217672206) (lf 139104597409980) (lf 1286173)) (node (lf 58827831877675) (lf 16711885001) (lf 3342697) (lf 58827831877675)) (node (lf 1482805) (lf 16040927431) (lf 131951999451166) (lf 1482805))) (node (node (lf 87421443301523) (lf 106115489988768) (lf 134156727894226) (lf 87421443301523)) (node (lf 1288047087694561294) (lf 120410953392339) (lf 3408159) (lf 1288047087694561294)) (node (lf 1053944578930204810) (lf 999919527894007962) (lf 3391869) (lf 1053944578930204810)) (node (lf 3691405351) (lf 16175145161) (lf 113262180548666) (lf 3691405351))))) (node (node (node (node (lf 1138823) (lf 100617260679318) (lf 136905372803241) (lf 133053390143546)) (node (lf 118208171548823) (lf 1745101) (lf 68727597867123) (lf 118208171548823)) (node (lf 999887088878010510) (lf 120410953375891) (lf 3195173) (lf 999887088878010510)) (node (lf 4094042157) (lf 14832853205) (lf 1277980) (lf 4094042157))) (node (node (lf 13624254603) (lf 103916399648923) (lf 68727060930667) (lf 136353267253326)) (node (lf 972865490711134344) (lf 14027399305) (lf 1135041812513849524) (lf 972865490711134344)) (node (lf 1417385) (lf 16443482325) (lf 3506491) (lf 1417385)) (node (lf 1071953480082866342) (lf 1826975) (lf 100065759117336) (lf 1071953480082866342))) (node (node (lf 113810124955783) (lf 106115557187757) (lf 16175194347) (lf 133057014022256)) (node (lf 102815008776339) (lf 15906480331) (lf 136905574121688) (lf 102815008776339)) (node (lf 3288670247) (lf 136903762043093) (lf 3277139) (lf 3288670247)) (node (lf 102816619602099) (lf 122060556402848) (lf 131951865233436) (lf 102816619602099))) (node (node (lf 12013723795) (lf 9298023808194401697964) (lf 132506789224625) (lf 12013723795)) (node (lf 121508719730837) (lf 62127843434573) (lf 3162371) (lf 121508719730837)) (node (lf 96218878664843) (lf 1558296054712647754) (lf 3375473) (lf 96218878664843)) (node (lf 7852204085) (lf 15235342503) (lf 102266795671606) (lf 7852204085)))) (node (node (node (lf 2617434119) (lf 66524816023607) (lf 1630362445917470794) (lf 117660629778496)) (node (lf 100615985488019) (lf 14430052551) (lf 13724918087124272185396) (lf 100615985488019)) (node (lf 35736342749213) (lf 1089988771796639890) (lf 3309863) (lf 35736342749213)) (node (lf 15906218155) (lf 139103053766861) (lf 1523770) (lf 15906218155))) (node (node (lf 11476885643) (lf 103366643761306) (lf 132507057873101) (lf 131955757547606)) (node (lf 50029859676187) (lf 129206509478091) (lf 991287) (lf 50029859676187)) (node (lf 1368103) (lf 5839151127) (lf 3408193) (lf 1368103)) (node (lf 1450033) (lf 14967038159) (lf 119856968712216) (lf 1450033))) (node (node (lf 927837191354310794) (lf 139100906021045) (lf 16040943823) (lf 138555109113976)) (node (lf 120409073901723) (lf 14027432077) (lf 1711436585663037500) (lf 120409073901723)) (node (lf 7046897705) (lf 14564384921) (lf 3490139) (lf 7046897705)) (node (lf 133602810945683) (lf 1859683) (lf 100066161770526) (lf 133602810945683))) (node (node (lf 14161436819) (lf 1441187618913452080) (lf 1085498367650955440) (lf 14161436819)) (node (lf 8117414157133615939724) (lf 16174948559) (lf 3482023) (lf 8117414157133615939724)) (node (lf 129204227498123) (lf 121510733439179) (lf 3539313) (lf 129204227498123)) (node (lf 12685058197) (lf 127558517047462) (lf 119858981978166) (lf 12685058197)))) (node (node (node (lf 11208417415) (lf 66524816023593) (lf 130307900334251) (lf 133053792796736)) (node (lf 118208171532423) (lf 963883583378350214) (lf 139104664576213) (lf 118208171532423)) (node (lf 10805829789) (lf 7852433429) (lf 3408175) (lf 10805829789)) (node (lf 15906349229) (lf 14832738461) (lf 1785946) (lf 15906349229))) (node (node (lf 112710479093899) (lf 68723839311931) (lf 130307900154029) (lf 128657491050586)) (node (lf 87421711769739) (lf 120410416439435) (lf 1684412238985347126) (lf 87421711769739)) (node (lf 100616656707719) (lf 119311441748119) (lf 3547567) (lf 100616656707719)) (node (lf 106114751783081) (lf 14967087313) (lf 86871887822876) (lf 106114751783081))) (node (node (lf 1812127763) (lf 106115557138589) (lf 1974385) (lf 1812127763)) (node (lf 8043492070650799079562) (lf 1504246261309063238) (lf 139104664527037) (lf 8043492070650799079562)) (node (lf 15637815465) (lf 16711885013) (lf 3195235) (lf 15637815465)) (node (lf 133603213598867) (lf 16040927459) (lf 117658348077086) (lf 133603213598867))) (node (node (lf 1237015) (lf 106115557105825) (lf 134706483716275) (lf 1237015)) (node (lf 10551681742394114621454) (lf 1728595) (lf 3375389) (lf 10551681742394114621454)) (node (lf 129205167022219) (lf 999920078253867162) (lf 3187075) (lf 129205167022219)) (node (lf 3825655859) (lf 66528037642281) (lf 136351656640566) (lf 3825655859)))) (node (node (node (lf 1138699) (lf 1414163272303001626) (lf 1071986469458690218) (lf 119860592590926)) (node (lf 7895918115861830975622) (lf 14564270279) (lf 139104933028021) (lf 7895918115861830975622)) (node (lf 12953329821) (lf 14295916693) (lf 3162419) (lf 12953329821)) (node (lf 1360113478899417102) (lf 9298154428528259072156) (lf 2031736) (lf 1360113478899417102))) (node (node (lf 96217938911371) (lf 68723839311925) (lf 139104127393965) (lf 138553095848026)) (node (lf 120407060603027) (lf 981897982156300426) (lf 136905641238745) (lf 120407060603027)) (node (lf 11745419399) (lf 999917878962176150) (lf 3408207) (lf 11745419399)) (node (lf 1080961229026328744) (lf 14966988961) (lf 113260167282716) (lf 1080961229026328744))) (node (node (lf 10403094675) (lf 139101174472861) (lf 1657386792527724592) (lf 10403094675)) (node (lf 85837127663781805736280084) (lf 114912858300615) (lf 139104597278908) (lf 85837127663781805736280084)) (node (lf 58827831894059) (lf 14564270233) (lf 3359083) (lf 58827831894059)) (node (lf 4094074931) (lf 16040927399) (lf 133051511095326) (lf 4094074931))) (node (node (lf 100615582834835) (lf 12953452704) (lf 134156727894194) (lf 100615582834835)) (node (lf 1288046537603203086) (lf 133605092925651) (lf 3473695) (lf 1288046537603203086)) (node (lf 3288703019) (lf 1810525) (lf 3416479) (lf 3288703019)) (node (lf 3691307031) (lf 16175145129) (lf 117660227125306) (lf 3691307031))))) (node (node (node (node (lf 1204359) (lf 12282282134) (lf 132506789159081) (lf 136351925076026)) (node (lf 100615582834823) (lf 14228750536) (lf 68727329415253) (lf 100615582834823)) (node (lf 999886538786652302) (lf 133605092909203) (lf 3260709) (lf 999886538786652302)) (node (lf 7315234829) (lf 14832853197) (lf 1294366) (lf 7315234829))) (node (node (lf 10403045515) (lf 103916399583387) (lf 68727060930637) (lf 138552290541646)) (node (lf 972865490711117960) (lf 15638143177) (lf 1135043461982617780) (lf 972865490711117960)) (node (lf 1482921) (lf 16443416725) (lf 3522875) (lf 1482921)) (node (lf 1071953480082866318) (lf 14967070935) (lf 102264782405656) (lf 1071953480082866318))) (node (node (lf 783713206178758790) (lf 106115557187741) (lf 1974511) (lf 136355548954736)) (node (lf 120407194820755) (lf 13758980237) (lf 16712007896) (lf 120407194820755)) (node (lf 3825541159) (lf 119311441764505) (lf 3359067) (lf 3825541159)) (node (lf 100617462112403) (lf 122060556337312) (lf 133051376877596) (lf 100617462112403))) (node (node (lf 14161207443) (lf 9298010295745849426076) (lf 1085498367919587536) (lf 14161207443)) (node (lf 121508719730829) (lf 62127843434569) (lf 3293443) (lf 121508719730829)) (node (lf 129204361732267) (lf 1558296054712647706) (lf 3408241) (lf 129204361732267)) (node (lf 12685058227) (lf 16040648871) (lf 105565330604086) (lf 12685058227)))) (node (node (node (lf 10134610055) (lf 66524279136281) (lf 1630362445917470762) (lf 119859653066816)) (node (lf 118208171532435) (lf 118210990497927) (lf 139104933028083) (lf 118208171532435)) (node (lf 35736342749209) (lf 1089990970819895442) (lf 3162411) (lf 35736342749209)) (node (lf 12685025453) (lf 16980353237) (lf 1572928) (lf 12685025453))) (node (node (lf 13624369291) (lf 102816283967642) (lf 132507057873069) (lf 133055269191766)) (node (lf 50031738724379) (lf 129207314784459) (lf 942167) (lf 50031738724379)) (node (lf 1324087979945549830) (lf 5839052823) (lf 3473729) (lf 1324087979945549830)) (node (lf 62126769446959) (lf 14967038111) (lf 128653061865496) (lf 62126769446959))) (node (node (lf 927837191354310790) (lf 103916399599773) (lf 16040943791) (lf 927837191354310790)) (node (lf 120409073868947) (lf 15906611405) (lf 1711436585662906428) (lf 120409073868947)) (node (lf 11879653543) (lf 136903762043081) (lf 3539291) (lf 11879653543)) (node (lf 102816619585683) (lf 23757471843) (lf 102265185058846) (lf 102816619585683))) (node (node (lf 86321931657363) (lf 1441187618913452064) (lf 1990771) (lf 86321931657363)) (node (lf 8117414155484147122316) (lf 16174948557) (lf 3514795) (lf 8117414155484147122316)) (node (lf 102816082649227) (lf 121510733439131) (lf 3342709) (lf 102816082649227)) (node (lf 16443220149) (lf 130857454583974) (lf 128655075131446) (lf 16443220149)))) (node (node (node (lf 13355901063) (lf 66524816023577) (lf 130307900137643) (lf 136352327729216)) (node (lf 118209782210711) (lf 1646665) (lf 139104664576181) (lf 118209782210711)) (node (lf 10805829785) (lf 14564368595) (lf 3457327) (lf 10805829785)) (node (lf 8707709976289488486540) (lf 16980353181) (lf 1917034) (lf 8707709976289488486540))) (node (node (lf 112161729912970) (lf 68723570860085) (lf 139104396091597) (lf 131956025983066)) (node (lf 102815008792731) (lf 129206509461643) (lf 2039929) (lf 102815008792731)) (node (lf 12282306727) (lf 119311441649815) (lf 3293509) (lf 12282306727)) (node (lf 132503030849705) (lf 14967087265) (lf 100066027552796) (lf 132503030849705))) (node (node (lf 3422740499) (lf 139101174472885) (lf 62129722499121) (lf 3422740499)) (node (lf 8043618171440365453450) (lf 1504246261309063182) (lf 139104664395965) (lf 8043618171440365453450)) (node (lf 15637749897) (lf 14564368537) (lf 3342691) (lf 15637749897)) (node (lf 837769598330101906) (lf 15638225095) (lf 119857371365406) (lf 837769598330101906))) (node (node (lf 30238650343447) (lf 12953551024) (lf 134706483585203) (lf 30238650343447)) (node (lf 1288047087694594070) (lf 50033618231379) (lf 3522845) (lf 1288047087694594070)) (node (lf 837765199746654346) (lf 999920078253801626) (lf 3219847) (lf 837765199746654346)) (node (lf 3825655847) (lf 1621361843598065704) (lf 138550679928886) (lf 3825655847)))) (node (node (node (lf 2885902347) (lf 1414163272302936090) (lf 1071986469458493610) (lf 128656685744206)) (node (lf 7896026202252887867526) (lf 15638012103) (lf 136905641074869) (lf 7896026202252887867526)) (node (lf 12953329817) (lf 14832836821) (lf 3326259) (lf 12953329817)) (node (lf 1360113478899384334) (lf 1827035) (lf 2064508) (lf 1360113478899384334))) (node (node (lf 113810124955787) (lf 68723839311917) (lf 1080994218401956012) (lf 131957099724906)) (node (lf 102814874558603) (lf 1053955576194228362) (lf 136905574121688) (lf 102814874558603)) (node (lf 12282290311) (lf 999917878962077846) (lf 3457359) (lf 12282290311)) (node (lf 1080969475564863656) (lf 14832836817) (lf 117658213859356) (lf 1080969475564863656))) (node (node (lf 12013707411) (lf 139100905971869) (lf 1657386792259289136) (lf 12013707411)) (node (lf 85837127663781805736280076) (lf 131405666967751) (lf 139104060407996) (lf 85837127663781805736280076)) (node (lf 58827026554891) (lf 16711884953) (lf 3391851) (lf 58827026554891)) (node (lf 3557187605) (lf 15637995687) (lf 136350046027806) (lf 3557187605))) (node (node (lf 118207768879251) (lf 178126521466952) (lf 134156727763122) (lf 118207768879251)) (node (lf 88521357615255) (lf 133605361361107) (lf 3490079) (lf 88521357615255)) (node (lf 4094009387) (lf 68725718605909) (lf 3539325) (lf 4094009387)) (node (lf 100617327796375) (lf 16712016073) (lf 119859250413626) (lf 100617327796375))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x193e2c481af0b1d 0x13e2328c2a1050d 0x195629586538b02 0x3da32bc5810a55) (w 0x13c429946598162 0x9cc27785308a67 0xf441f4453189fe 0xd461a882868cb7)) (q (w 0x2a32ec5810a25 0x148232fc065001e 0x195c28945218b02 0x198e0a984088cc3) (w 0x1592332c2c10ca1 0x13c428046678b02 0x19a60b881aa8a03 0x9ca335c65d0ac9))) (q (q (w 0x15ac27e466d835e 0x12ac2ce466f8a2e 0x19ce25586468ce3 0x3e233ac089067d) (w 0x12cc2fa46778162 0x12b42f546798956 0x6722f5c6790c62 0x15d428e467982ba)) (q (w 0x147609181c30a06 0x9b233dc097020d 0xa8419f467d846a 0x19bc07c467f8536) (w 0x1a0e290852a8d03 0x1992342c42b08cd 0xdd41e283c7062e 0x131a332c39f06ee)))) (q (q (q (w 0x195407d468786a6 0x214082468984e2 0x1a3627985788d17 0xf2229fc56b0a7d) (w 0x154c2a0468f85e2 0x95c09545418a32 0x13e634684f88d23 0x1a362bd857d0a59)) (q (w 0x1a4e05d80bf0015 0x149234ac5810a8d 0x15f4291469789de 0x153234dc4fb0d33) (w 0x1a542bc46978d2e 0x9f40c782668d3b 0x13ac29c469f84f2 0xa1a350c50904fe))) (q (q (w 0xf241c9838f05d6 0xba41e346a3878a 0xd741ab82870726 0xa1a351c3a30d46) (w 0xd42352c393071e 0xc0c19d4347868e 0x145e276851686a3 0x67a353c52f033e)) (q (w 0xa1a289c4f30a26 0x32c00546a985d2 0x70410e40c7818e 0x18cc255864c8d57) (w 0x189425685e88d5b 0x183425985e68d5f 0x146e278851a8d63 0x822359c4b30bed))))) (q (q (q (q (w 0x15f42bd46b58276 0x13be27784fe8af7 0x32401fc03f0205 0x1ade1d284e289ff) (w 0x17f62fe84ab0c0d 0x1ae62e684ad0bbd 0x13ae09184eb0a11 0x402284c0270355)) (q (w 0x130a03dc0c500f6 0xb411446bb891e 0xa411746bd8456 0x1b06182833c8d7f) (w 0x1b0e06480c50015 0x1b1630b84a90c29 0x1b1e2f384ad0c2d 0x183630684af0c29))) (q (q (w 0x9c2364c3d10839 0xe8c27146cb8d4e 0x14ee2c0853a8d9b 0x12fa367c57d0a91) (w 0x14fc27e46d1891e 0x7bc0aa812a8da7 0xd7c0c784c3098e 0x1b5608f827904fa)) (q (w 0xdca36bc1e70401 0x4ec0d542b5856a 0x8d411985ca8db3 0x171c11986048db7) (w 0x14c629880fa8dbb 0x13840b785090459 0x1b7e0f480728a13 0x1b860cf866f01f5)))) (q (q (q (w 0x1b8e12181c50451 0x1b9615082a708d9 0x107a373c4ed0ad1 0x1572374c18b032a) (w 0x57410f45818b02 0x1a9c13946eb8476 0x1576333855c8ddb 0x11b423482cb0881)) (q (w 0x21408981008ccf 0xdec16182be8227 0x1a3413746ef86ea 0x1bce17d82868de3) (w 0x5e237ac1890255 0x1bde115822f0316 0xc281857509c9 0x198413844e58246))) (q (q (w 0x23400546f9833a 0x15ec2b346fb8126 0x1bf60c4817a8acf 0x148c37fc57d0a29) (w 0x6ac37e81a88a47 0x1c06125812a8dfb 0x836105820d0b65 0x87a381c68304dd)) (q (w 0x5742f146838d06 0x13c429345e38c0e 0x149e290857889e3 0x1082022c0450209) (w 0x1082382c02d005e 0x14ba383c0290056 0x128a276c56909da 0x15ac2b045698642)))))) (q (q (q (q (q (w 0x137c0f784d88e13 0x62c0c781a68e17 0x1c3e0ae84108e1b 0x10fa388c57d0abd) (w 0x19ac0ce446388c6 0x157e37f855e8cd7 0xf0a37fc32509bd 0x6bc2cc471385da)) (q (w 0x1c5e32785988e2b 0x11f238cc42509a1 0x83c30b471b894e 0x1c76181837a841f) (w 0xa1a38fc42508b9 0x8ec2dd4721870e 0x1c9618f82868e47 0xa1a393c3d307d1))) (q (q (w 0x98a394c3430692 0x4541e3472b831e 0x1cbe03580d68e5b 0xa1a398c35b050d) (w 0xe1439047338632 0x1cde1f984c68e6b 0x10fa39cc155098d 0x136439dc4dd032a)) (q (w 0x1aa617586a88e7b 0x1cce17582e90e65 0x1cfe1e482df0675 0x13ce279857909a1) (w 0x1d0626b81ef094d 0x822178c2f1050d 0xb241e2474383a2 0x74411747458792)))) (q (q (q (w 0x1d26122822c8e8f 0xf12350c6a10245 0x13623a5c3c70542 0xa7414a474d8642) (w 0xd1e1a386748e9f 0x2a33ac32508f5 0x1ea3a8c0270022 0x1b2203dc3a5022e)) (q (w 0x26400546c98896 0xb0c1ba47538122 0x1e407b437b86f6 0x1d5e0e884808eab) (w 0x13ea0e3c1c70405 0x1a6c10f457d8afa 0xcf23acc0ab0eaa 0x65426c475b8696))) (q (q (w 0xdcc01782be8ebb 0x654095475f86ea 0x1d8e120826e8ec3 0x1d960f584770945) (w 0xa0c3b3c2f30785 0xb3c2204769850a 0x1db6066822a8ed7 0x13ce1b284f30a8d)) (q (w 0x10323b7c1bb08d1 0xfe42364771884a 0x15262be85488ee7 0x15f605883690cb2) (w 0xd761ae8357050d 0xbc2398c3550e61 0x2b41b442ef85de 0x6443b542f18556))))) (q (q (q (q (w 0x152a3b5c46d08ce 0x104c1b285610ad6 0x10ec14345618556 0x8a221dc6e508d2) (w 0x3da2b5c1eb03de 0xa441a047758156 0x6c422d4777875a 0x1dee0e8847c8ef3)) (q (w 0x40a1fac3f50ef1 0xff41f547798172 0x1dfe12e82788efb 0x9fa3c0c18d02ed) (w 0x4e43be45398a72 0x80209cc12b0886 0x1a34268477d88ea 0x1e1600d80a68f07))) (q (q (w 0x1e1e221818d0841 0xcf23c4c00902ed 0x8723c5c33b002e 0x47c13c478d8476) (w 0x1e461a583c28f1f 0xa1c16782cb0785 0x1e5603382028f27 0xfaa3cbc401098d)) (q (w 0x11f23ccc401026e 0xa523cdc4930392 0xa523cec2bd000a 0xfa43cfc3eb0032) (w 0xfa433183f08f43 0x1e8e1fc84be8cc7 0x8823d2c48f09b1 0x72423f42218162)))) (q (q (q (w 0x2c41b447a78926 0x9fe29b827e8f53 0x11ec24081eb094d 0x1eae08c87448a6f) (w 0x151a2a6c5530a99 0xa1417945478cae 0x106c01882bc8aa7 0xe3c26c4657883a)) (q (w 0x1c4a3d6c49509b3 0x19400547138746 0xa46148833a8f5f 0x1d9a3d8c3f908cd) (w 0x9c08247678632 0x9ca3d9c4e10202 0x5410047b58416 0x17c36f47b78406))) (q (q (w 0x1c761d3871c8dbf 0x1d02135c26b0e2d 0xe943d54717864a 0x1e461d087908e83) (w 0x1da215ac3a90569 0x139c00147698722 0xe274800289cf 0x48a274c5030245)) (q (w 0x141c09145038a0a 0x14162b884b48247 0x13da25ac5730969 0x15d428744f78a6a) (w 0x143e2bb85548a0f 0x48a281c5770a05 0x154427341238ac6 0x9fe2a8827e89cf))))))) (q (q (q (q (q (q (w 0x147a288c5290a21 0x14a4001451f8a52 0x14a618d87648007 0x1d62231c2cb08c5) (w 0x2bc3c645358216 0x1556119826e8aa3 0x1bda2b1c02d02f1 0x11722b8c00900d6)) (q (w 0x152407c457389da 0x15de18c86748aeb 0x19d623e831b0901 0xb6e16d86d301f1) (w 0x11023acc44709c5 0x1106233846d0322 0x13aa26cc73b09b1 0x1a741b4473b847e))) (q (q (w 0x8ec1c180af09a2 0x1e3624887a28ecb 0x13423d5c13f0015 0xe0c17844f989f2) (w 0x1eee033830a8f73 0x12023dec06d0615 0x7b403847bf879a 0x40407480ed00b6)) (q (w 0x1f06014817883db 0x13322b9c57304e1 0x52c28e45678ace 0x1f1617a847e8f87) (w 0x1efe0e082f50f7d 0x1f1e0e9808d0405 0x99e0de812704cd 0x1daa3e4c3d90401)))) (q (q (q (w 0x704101476b87f2 0x1f3612484de8f97 0xdca3e7c7530681 0xe7c3c883030582) (w 0xc1c1a047d1870e 0x1f5614983408fa7 0x4aa3ebc3550f19 0x15ec26747d987fa)) (q (w 0x1f7634684ce8fb7 0x1f7e21282ab09e5 0x1a2a13fc27f0ab1 0x109c3504559822e) (w 0x63c0de44298852 0x1162345c27d04f2 0x113427146a1884a 0x126c39e444d8746))) (q (q (w 0x1f8e1fc87a08fc3 0x13b613984ed08bd 0x1f96056838306cd 0x1f9e32b82c30835) (w 0x1fa61d780850679 0xe661cc839b050d 0xc3a1cdc31f0e99 0x1d3619f833b00ce)) (q (w 0xa3422383fb07d1 0x1fb614683e88fd7 0x14da32dc44b0cb5 0xf4420d47ef87a2) (w 0x81a3f9c44b0fe3 0x19c00547f5826e 0x1a1622286848fef 0x156a3eac0990fa9))))) (q (q (q (q (w 0xa3419d47f989d6 0x1ff609f82088ff7 0xde23ffc1eb0255 0xfaa1bcc0d10572) (w 0x8b2400c3f1053e 0xb0c32b48038492 0xcfa402c3d10fe2 0xa9c34248078526)) (q (w 0x2fc11648098542 0x80a406c1751017 0xbbc1e3480f80d2 0x6c410a867c9023) (w 0x15c603685709027 0x10a410a81b104d9 0x1344267848b0912 0x20441a183c48363))) (q (q (w 0xa6c3a642158742 0xa343a644298506 0xfec22044898506 0xdda40ac281088e) (w 0xc34004806b057e 0xfec34242bf8ebe 0x1a160e88200861b 0x294053805b00e5)) (q (w 0x205e128812a80e7 0x205a369c6d305ad 0x13ac2b74817849a 0x206e04a88069033) (w 0xfda40ec28f067d 0x640a0427f84fe 0x81a40fc3eb07d2 0x1daa410c093027e)))) (q (q (q (w 0x112c271476b888e 0xd3c1a282869047 0x1fb61ff87ec868b 0xa1a412c099100d) (w 0x131a1acc36106b2 0xb24328482787f2 0x10b42334651863e 0x20ae11a826e9053)) (q (w 0x20b619f83df040d 0x9c205ec0bd06e9 0x139c286482f846a 0x10cc12884de89cf) (w 0x20c60f784a48a1b 0x20ce219826109bd 0x4aa41ac405098d 0xb0c3c84837893a))) (q (q (w 0x73c00548398582 0x20f60e2812a9077 0x20a241fc0170e9d 0x124c261482985de) (w 0x1bc637884ce9083 0xdca421c07701ed 0x1e92422c2cf058a 0x21141a2438d871a)) (q (w 0x8aa422c303074e 0x21141c6484783a2 0x1ef423e438d868a 0x91413b47bd88f6) (w 0xf4422587ec908b 0x212621682868fdb 0xa1a156c2ad050d 0x1f84143484b8636)))))) (q (q (q (q (q (w 0x1a4612d86908fc3 0x1232392c2c30e49 0x24419e48199032 0x124423d484d860e) (w 0x2146183833c909f 0x10ac404839b050d 0x1dbe1fe876e8737 0xc3a05ec3090179)) (q (w 0x18c3bb4809862e 0x1004260477780d6 0x2156142843e90a7 0x3a40758193006d) (w 0x215e0468100806f 0x80234bc697043d 0x127426148598382 0x2176192828690b7))) (q (q (w 0x1ee242fc49709b9 0xb3c23345758aea 0xc842524467850e 0xd9a431c4c110c3) (w 0xf443314865815e 0x1fde00a87f690cf 0x10822fac2170be9 0x9042fb486987a2)) (q (w 0x1c06127870090d7 0x8f413781e5099d 0xe541c8828683cb 0x16da437c3c310db) (w 0x21ae1ca839310d6 0x21c6190831708f5 0xc5c185487387a2 0x21de0f384dc90eb)))) (q (q (q (w 0x1c8243cc1330255 0x20a43984721863e 0x4cc1f5482986aa 0x1eee18b87ba90f7) (w 0x108420e82c50579 0x21fe0ea822a90fb 0x3c6076805d01e1 0x1e1e3f883d10f0d)) (q (w 0x8a23f8c1330349 0x3e2440c22d00d2 0x149c38c4883815a 0xcfa293c23b0dd6) (w 0x19aa3fbc33b0fee 0x9c2335c71f02ba 0x7ac0eb46838d06 0x4aa442c48108f6))) (q (q (w 0xc0c2404887831a 0x5fe0bf84e49113 0x502272c13b040d 0x222e1f483f102a6) (w 0x106a291c5230435 0x10423c0c4210f02 0x23c080488d8abe 0x22461468286911f)) (q (w 0xfcc241856708b5 0x13a22b3c4c70986 0x6bc3da44e98a0e 0x1ed6330819a8a0f) (w 0xfc2418c4d71061 0xcfa449c0110026 0x1b6c2c64895851a 0x14004809e912f))))) (q (q (q (q (w 0x41e37d8106813f 0x1aa237dc3f907d5 0x22661e283c90722 0x212244dc43d09bd) (w 0xb1421048498dca 0xec2c342c5883a 0x6bc298489d8b22 0x228605b8100913f)) (q (w 0x16f2451c6e708b5 0x22962fd85d30156 0x208c198839f0f79 0x1072198c87108f6) (w 0x18a2453c445085e 0x18ca454c5ed0966 0xcc426146b38d66 0x182c01d85d08663))) (q (q (w 0x22b6066822e9157 0x692457c453034d 0x1123a8c1a70ea2 0x58c09540458762) (w 0x8b444087509163 0x62c115416382c6 0x200414a4751845e 0x22d61e883f09167)) (q (w 0x128a45bc3190615 0x59c37e46ff8dfe 0x10cc20e48b98356 0x128245dc44f02ce) (w 0xbbc23644a18dfe 0x13ac2ab83ce8dff 0xb5615582d489d7 0x223a2abc2ab05ad)))) (q (q (q (w 0x31444748bd8166 0x113c43e488f875e 0x230622583ee917f 0x8b2461c2ab0b2d) (w 0x231606481030052 0x231e1e287450739 0x197e081865f0455 0x197a464c48f09b5)) (q (w 0xb3c21f465f918a 0x22fe0b888be918b 0x1f12334c44f0cd1 0xa0c1ce47c58906) (w 0x1ac23f48cb8502 0x10942ec487f90fe 0x136c46284dc919b 0x233e1b788b6918b))) (q (q (w 0x23461cf83a10615 0x234e00780150351 0x6540c8844f02c5 0x23560b388a682c7) (w 0x30615c80c106ed 0x15ac46bc02d0455 0x69246cc1eb03de 0x236e270818d0322)) (q (w 0x23760d4802902f5 0x205246fc24904ed 0x11a240ac28305de 0x1d7a470c3f9088e) (w 0xbc06948e3873e 0x239615585d681a7 0x1372473c2ab06d1 0xa7432d425f84be)))))))) (q (q (q (q (q (q (q (w 0x102440f429d854e 0xa54003830a91d3 0x10b41fd828691d7 0x10b622884e287f7) (w 0x2172476c0930015 0xf243a283c50546 0x217626184c7074a 0x190a477c2830aa5)) (q (w 0x7ac10048f18556 0x1b6622986d891e7 0x9da47ac1190b0d 0x69247bc1b304b6) (w 0x1940ec40298052 0x6a20ecc2070402 0xd7434740298052 0xc84424468f8502))) (q (q (w 0x199e26386670982 0x210a33dc6c30cf5 0xa7c26348438216 0x5bc3d748498676) (w 0x138a3d7c22b045a 0x52413f48f988a6 0x23ee123827884ff 0x1aa2332c38b0cc9)) (q (w 0xf2247ec3c70686 0xd2439048ff8e52 0x118e0c884628e43 0x20c219ac3350f75) (w 0xe9c1a847bb864a 0x1ec622387b086a3 0xa423b7c4470edd 0xebc2ac4291875a)))) (q (q (q (w 0x1de61d587788ab3 0x1cfa3f8c4530fe1 0xa84214473f875a 0x20c61a788488853) (w 0x13a222c4451051 0x21fa026c04d000a 0x112c3c3404f83aa 0x19ee1d7867a83ab)) (q (w 0x219a3c3c44b1009 0x63421f48058896 0x1c6e33a871a887f 0x1e7a414c2410de1) (w 0x9da3cfc65b07a2 0xaac3b2484984ae 0x21fe0f3820290cf 0x215a480c00f040d))) (q (q (w 0x109420740b38166 0xfac40084089207 0x2344078856920b 0x203e05a8102811b) (w 0x1d9a42bc5770f79 0x5da3b3c283050a 0x5de20e841b0062 0x1c23fcc7f907ed)) (q (w 0xf8c23e4907864e 0x242e0e482009213 0x243620e82c50885 0xdaa459c8b307e1) (w 0xc6c19e490f8556 0x244e03180d49223 0x3d607a82ab0da5 0x2a369c39f06ed))))) (q (q (q (q (w 0x18c11540bb8176 0x158e2b1822a922b 0x1b8e12181290dc6 0x80a48bc1bb04ed) (w 0xe8427149198116 0x247621c84de9237 0x8a248fc1370d09 0xe543944921831a)) (q (w 0x6ce0d988449247 0x352492c31b0949 0x249e440822d005e 0x20f2288c5110a71) (w 0x14e6117822d049e 0x8a2494c44b083d 0x54101492b83a2 0x272496c1d10d0a))) (q (q (w 0x234c005492f866e 0x128426d48d380ca 0x128442a84a28943 0x444804855918a) (w 0xa8c15084c69203 0xd2c1af809c9263 0x7440e284a49267 0x8bc013870c926b)) (q (w 0x4dc09549378452 0x24ee03182029273 0x1c1a49ec44f0841 0x2a334c669089e) (w 0x644250493f9202 0x64420e494190aa 0x2441014943921a 0x251e09d8200928b)))) (q (q (q (w 0x1f161b387c5099d 0x138a431c863098d 0x100443143ad875a 0x252e22886cc9293) (w 0x8aa4a6c09709c9 0x1a9c136494f849a 0xcbe19780fa92a3 0x17023aec75d09b9)) (q (w 0x3e433b89538156 0x574446867892ab 0x136c23084c0911b 0x6e448b883704ee) (w 0x1a46348883784ee 0x8740ae80ab0b85 0x255427d86990436 0x130426a876e922f))) (q (q (w 0x10163488837080a 0x165a26ac48f0981 0x2c44a9469182ba 0x20de155857c8edf) (w 0x254e05780b10b69 0x19da4abc0ad0b71 0x9e24acc19d0cde 0x150416b495b84ae)) (q (w 0x12a42ce4541833a 0xd424afc59b12bb 0xd424b0c29f054e 0xd42150c29b0542) (w 0xa1c392857707ae 0xdd41bd871d12c2 0x24aa4b0c303074e 0x3c080496382d6)))))) (q (q (q (q (q (w 0x259e0d7827092cb 0x2a1fbc14907ed 0x540f788d9122a 0x23660f582010406) (w 0x15ba4b4c03b0dc1 0x7840e1848d0a3e 0x7861af885c8387 0x123638a864f0c25)) (q (w 0x75a28fc7830cf9 0x5a4495456f8012 0x74423f464f848a 0x114c20c81788e2b) (w 0x1a5e34b83688833 0x1cea3c1c13b11b5 0x197c080473b847a 0x148e291819a8cbf))) (q (q (w 0x21e09f8087040d 0x1216242848b09d5 0x24da0a6c14d0ff1 0x2004143448b82de) (w 0x1fe603a80f689d7 0x130a46dc3f90981 0xfec235493786be 0x120433a830a87f7)) (q (w 0x1344205836892d7 0x102e3eb82ee86d3 0x1f162bd86cf0f89 0xd7246ec8dd0fe1) (w 0x152417842e985d2 0x25be177846a92db 0x13724b8c39f06e9 0x7d410e4973891e)))) (q (q (q (w 0x100426a497584de 0x66c0fd821a92ef 0x7ee190843a8337 0x66e32e85210335) (w 0x19f40fa81f70a45 0x66e11a819b0a56 0x11ac37282cf050d 0x11ae39883c88877)) (q (w 0xf1c1e483950e61 0x19f603681d68a47 0x112c1e8849509d5 0x10ee18f843a89d7) (w 0xfb2176c2ed08d9 0x672236c8c107a6 0xf44459466f8cde 0x6240c8841e8dcb))) (q (q (w 0x70e02c81c29183 0x234a10dc15d0435 0x4ec27282010052 0x18be254862e91a7) (w 0x13544b982a70731 0x10c427542a78d76 0xffc1b084c68733 0x10c601d867686c3)) (q (w 0x1c3a203c407050d 0x1d410344eb8556 0x11a2387c0fb025a 0x12bc32544698cce) (w 0x5bc405464b8956 0x8bc0c582688ccf 0x634116480b8456 0x25ee3e284fa92f3))))) (q (q (q (q (w 0x162a197c32f05b1 0x8c077497d8966 0x10d420f4023845a 0x12cc25785f2883f) (w 0x17ce12085bc886b 0xcc23edc4830fb5 0x238223bc47708f2 0x166a4bfc195031e)) (q (w 0x5ac20f4981895e 0x21140c48748883f 0x261648f812a9307 0x24d24c3c40107dd) (w 0xec44f4989864a 0x8342fa85a4913f 0x83410785a88beb 0x83e01d80fa841b))) (q (q (w 0x123c3de498b80f2 0x1674256858a931b 0x24861288920931f 0x25e22b1c5630451) (w 0x94448e497984a2 0x7444bc84a0923b 0x494128822b0256 0x171412086488943)) (q (w 0x1714056863692f3 0x264e256859c9323 0x24624cac4a90b35 0x1404441499783a2) (w 0x266e4be85929333 0x16f24cec2330b09 0x7624cfc61d015e 0x19c42c949a1826e)))) (q (q (q (w 0x16dc25685c88ce3 0x131c1f9845e9347 0x269e496800a934b 0x26a6002800701a9) (w 0x253a317c62f0c61 0x1932318c12b107a 0x3624a7c5c90482 0x130a4d5c005000e)) (q (w 0xd8414349ad8936 0x26864bb89a0935f 0x19020a8c151040d 0x7e44b449b18bc6) (w 0x7f428949b383ee 0x9cc289c5310a56 0x12a431149b59366 0x26de0e882028c47))) (q (q (w 0x194c34c852b12e9 0x72448c497589f6 0x26ee25685ec9373 0x164a4dec4ad0bc9) (w 0x151c1b249bf8966 0x21f6270887c8a8f 0x136c26e841510ad 0x136e325862e882b)) (q (w 0x18be30f84250c41 0x64e132819301d1 0x138420e818b02ed 0x11ec33e847c82ef) (w 0x192e24988da84cb 0x13020a8c1510149 0xa04402467d8926 0x8860ae822090af))))))) (q (q (q (q (q (q (w 0x162a4e0c0ab01f1 0x26642a749c38962 0x26ee4dd863a9333 0x23124e2c6910b19) (w 0x9e24e3c12904ae 0x7bc23e49c98492 0x19e430f49cb83ce 0x57431f49cd8bf6)) (q (w 0x19ac2cc49cf8c06 0x19ae2c685970b3e 0x17de2fb84ad0c99 0x81a4ccc9990f71) (w 0x7ac46d49399272 0x17ec01d85ce93a3 0x27561e889ca93a7 0x181a4ebc8830b0d))) (q (q (w 0x16124ecc5e5095a 0x91413c49db8156 0x276e4ed858c93bb 0x23124efc1370401) (w 0x352462c129092e 0x172235ec22b0d7a 0x18ea4f0c5bf0956 0x12b432349e38956)) (q (w 0x26042c949e58be2 0x12ac03c85b293cf 0x27ae489820293d3 0x27b631284ab0c35) (w 0x146c280870f033d 0x18a64f186288e1f 0x218a311c6230c49 0x49c0a781550d0a)))) (q (q (q (w 0x189c01d888293c7 0x19cc31649ef8b96 0x189c31784d08ce7 0x1e643be885293e3) (w 0x18342558617026e 0x9144b1460d89c2 0x191625786448efb 0x1e6610083e30901)) (q (w 0xf9e10383e70681 0x3ec07b803b1149 0x258e1ee84c6914b 0x27ce26383db0675) (w 0x27d614482d90b21 0x18f21f2c3e50681 0x16524fbc6090162 0x149c2de49f98162))) (q (q (w 0x18240ae864293f7 0x1b8e0e286e293fb 0xdbe070836f1351 0xec4e980b10c39) (w 0x128a4ffc0fb01ee 0x2a488c5691222 0xdbe3e6827b06de 0x20f24a0c94111bd)) (q (w 0x237c1018207029e 0x634035836e9403 0x24ac3ab822b0312 0xdbe12481d10c9e) (w 0x1d3a501c3dd09c5 0x6f2502c017066e 0x2b42ff4a078322 0x96413c4a098b72))))) (q (q (q (q (w 0x71e03e81c69417 0xcf4051831d0dbd 0x24e236fc08b1232 0x1a1a48cc08b1372) (w 0x1702343c08b105a 0x4aa416c7750cb2 0x278c09549398c9e 0x9e413e8243048a)) (q (w 0x24e649c800a8487 0x2802340c6810339 0x92413c84c70142 0x26e638c86368143) (w 0x24fa01fc0b5007d 0x23b40808105016a 0x54400d47c78f8e 0x23449f401b814a))) (q (q (w 0x2360808105004e 0x17042e184eb0b79 0x12c3bb800a82a3 0x25c0808105004e) (w 0x12360cc848c8eef 0x1e7a434c44b10d1 0x19448a479f8896 0x2456093894891db)) (q (w 0x1282469c45311a5 0xca430644a18252 0x13661c784d88c1b 0x161a18bc3170ecd) (w 0x13841f3476793b6 0x24fe1e8847a87cf 0x147a26cc49509b1 0x49c4d0451f846a)))) (q (q (q (w 0x18b6322862c9293 0x170a322c4af0b25 0x25c04649a1815e 0xdbc1f18208811b) (w 0x1f341c480d500c6 0x8ac0168179031a 0x35612481d11256 0xdd41b981d301a5)) (q (w 0x1114413436f8902 0x175425785dc888b 0x1a64348821e8bbb 0x1802348c23109f6) (w 0x42c2c247cd8e3e 0xd5c40849db8b06 0x5544314357878a 0x2bc2934811824e))) (q (q (w 0x28060ca890c93c7 0x2412506c6d70255 0x1622507c13b08a6 0x113c20e4a1191a6) (w 0x3d605680f49427 0x35e08087b301ad 0x1b8c04c80911271 0x74422989b713be)) (q (w 0x1f123d9c82309c6 0x1bac0e086350706 0x1a6411d80ab122e 0x542375c95509f6) (w 0x1c4437585c3084a 0x8720a8c95509f6 0x1614375c23b0156 0x70445284fb0d32)))))) (q (q (q (q (q (w 0xc0c1f3879900ea 0x22742c3858d02a2 0x54641184e3085a 0x16d42eb838313c5) (w 0x5421f3c5cf0bb2 0x1ecc2c481190212 0x167c2cc867112be 0xf9c2ed415191f2)) (q (w 0x9f40c7826687cf 0x1a444aa426784f2 0x6b42c6876704f6 0x257c3d982668d23) (w 0x54647c81510ce2 0x544123811d04f1 0x99e08e8150848f 0xcdc19c87690a6d))) (q (q (w 0x8743e6433787da 0x13ec27e86990dce 0x3a417180a901fa 0x1c41ca8035078e) (w 0x11e419d83430e52 0x1d40e0833707c2 0x22742c3859f0b32 0x264271842d0016)) (q (w 0x55448c820703a6 0x9540d681370402 0x9f4345823104b2 0x1624046882304f2) (w 0x95644a828681d3 0x19c212cc7fb050d 0x91c133899501d2 0x3a62ce88f902a2)))) (q (q (q (w 0xa1a0a8c34d0dbd 0x40974247902a 0x6281851d0a16 0x6840c281dd028a) (w 0x57433c8221043e 0x13ec27e86990a2e 0x1d6407441858162 0x924371894081d3)) (q (w 0xc0c1c4836e83bb 0xcde4ed858684cf 0xce64a9876f0bad 0xdbe01d81850861) (w 0x208c27180d503b9 0x35608e811901d2 0xdcc1f0802f0f9d 0xc0c1c4826706ea))) (q (q (w 0x16441b78594805f 0x165c237810911ea 0x138c4a5858d005e 0x3542c4867112be) (w 0x208c0f98119023a 0x1dbc34040d581d2 0x22740ae85870d22 0x54401783370b2e)) (q (w 0x19c4271808d0b1a 0x208c06a89c90b12 0xbe074895f1296 0xf1c13d846309bd) (w 0x354017839704ba 0x1d6447c80e91046 0x3560e78944805f 0x18c2048c0910d81))))) (q (q (q (q (w 0x18c20a8c22d04a2 0x1be20a8c15102d2 0x8bc11581590462 0x7763da827082d3) (w 0x117a12ec08b0b05 0x1202133c2730976 0x2a184c1d30612 0x1b43ca405180a2)) (q (w 0x118e0f5887680db 0x1a6034806b0901 0x11e629287cb0439 0x19aa25dc1c10435) (w 0x1b4a281c89d091a 0xc1c240450b8562 0xac41b9452583a6 0x19ae49882f28c63))) (q (q (w 0xdda065c0cb0a15 0x1a9a158c2b101a2 0x1f4a1bbc66d035e 0x142e1e9800b0ea6) (w 0x116a318c6310ebd 0x32435f4691835e 0x17ea33dc67b03a2 0x1a9e2e985bd0dd6)) (q (w 0x149e31a85270bfd 0x214235fc1110b09 0x20402246c1811e 0x1b7e12087188103) (w 0xd42040c0810015 0x109420843519122 0x180c36f86088ebf 0xf123b3c5b90c02)))) (q (q (q (w 0xd2c3c64795822e 0x1ed608c83c48f33 0x160a3e5c86d0789 0x6bc4f246bf8d7e) (w 0x1f360d681a70b12 0x18f2106c20d0bcd 0x1f3e321862711ce 0xaea3e9c097131d)) (q (w 0x1c0c10f42bb8586 0x1fee4dc86348e07 0x15ec36787cf06ce 0x15140a581228f9f) (w 0xbe441781e502fa 0x48e13784cf0626 0x4e009800f067d 0x186417cc42510cd))) (q (q (w 0x16ec30786110c16 0xbe42ed43138c26 0x175c2e985d90b6a 0x87402c812285f3) (w 0x1a6436d821f0f9e 0x13ec329852b0af6 0x48e17c876f12aa 0x19022a2c10d0b09)) (q (w 0x162c15586db895a 0x205605883668f9f 0x6c2428c6590a92 0x1844320863f046a) (w 0x194c155857b0a56 0x6c632c857d09f6 0x16642c782350e31 0x205434a85790b2e))))))))) (q (q (q (q (q (q (q (q (w 0x6c403a833d05ea 0x15f636d85ee8363 0xda202bc0570a39 0x14ac29686950af6) (w 0x85c4cf87031056 0x8d431285ab10da 0x182c1a5834d0692 0xdf430f86270c3a)) (q (w 0x1c0e34a88e68db7 0x20bc4d1852b015e 0x6b4417858e90cf 0x1864119827090ef) (w 0x153c29988770b96 0x165c0d6895311ce 0xd2421d886d0b2a 0x219a1dfc37d077e))) (q (q (w 0x15340ac84790f9a 0x1ea434b803900ea 0x254c11a8123106e 0x48e155831305f2) (w 0x21b42d581110b79 0x10ee305834d0692 0x1a5a2a6c86d0625 0x17422d5c2ab12a6)) (q (w 0x42e2dd85a90216 0xd341a4886d066d 0x1ea608785a08b53 0x1a5e057823b0d2d) (w 0x8d43fd47cd8556 0xbc2be47fb8c1e 0x21de1d0875890cf 0xf4416785770739)))) (q (q (q (w 0x1a5c2c248958f0e 0x16242cb82ab02ba 0x16ae0ae85aa914b 0x10c447ac1c112f5) (w 0x170c01d810d122e 0x8d44a985ab0bb2 0x5140fe80009233 0xec33c80fd0342)) (q (w 0x140427885b50442 0x1a5c11b82390a36 0x239c0ae85ab0a9e 0x11bc43389530556) (w 0x1e64177876a8003 0x51635587c481fb 0x86c20987bf06c9 0x1a5429082ab02ba))) (q (q (w 0x124c3d1421b8b02 0x8de2a488e68443 0x14ac29685210289 0x182c11a89f0828b) (w 0x45447c88a48827 0xe841be898f011a 0xe5444845ab8b22 0xbd44d1833b0722)) (q (w 0xaac21287df0eca 0x1b1c4f282350afa 0x962355c3a106fa 0xe5411a87df05ea) (w 0x176c2e885d90722 0xdf42c885ab05f2 0x129a2d5c3a110ee 0x11fc28e832503b6))))) (q (q (q (q (w 0x56c0e0805905ea 0x204c10f821d102a 0x15e429984f10d2a 0x104c11a84ad0afe) (w 0x188430f860b0c4a 0x166058846f06fa 0x162422981230b2d 0x3cc23789190a8a)) (q (w 0xcfc087825c8247 0xa1c14b828d0362 0xca40918391072a 0x48e1d0887706fa) (w 0x12142c48143141d 0x13ac2658239079a 0x1c242bc87df081a 0x9642a5869505ea))) (q (q (w 0xe54155842511ce 0x184c30b86110722 0x16435581230626 0x21dc1be85ab0162) (w 0x23e413540598742 0xe840468109105e 0x162403a86b48247 0x149c08687750382)) (q (w 0x8643b785c1043a 0x85c415415b846a 0xcfc04585ad021e 0x175c0ad886d051a) (w 0x140427889bb0246 0x1fec31d857f0a66 0xdf402c86370c1e 0x9ea02cc3a110ee)))) (q (q (q (w 0x8c4373871f035a 0xb8c1b284f30a96 0x47412c83c905ea 0x1d944d18391072a) (w 0x279421286af0556 0xdf41d0802f10ce 0x13aa02cc05910ee 0x1642ca41238e12)) (q (w 0x19640a5805680b3 0x208a02bc82b105e 0x16602c815b8742 0x6c631089fb0c3d) (w 0x18fc2e289cf0f99 0x42442e41db8432 0x6c40ed81af105e 0x15e211cc235028a))) (q (q (w 0x170c2e287190436 0x8d411c80af133e 0xdf446588950a9a 0x8e61ff84c68437) (w 0x162410d825d90da 0x1641d0887711f2 0x77c0c080568437 0x37c353821f03f2)) (q (w 0x13c4416876301ba 0x15fc086850109ee 0xbe410c84130b7a 0x162202bc23512a6) (w 0x15c14bc91911f2 0x254c2a68235028a 0x11bc1be88cb112a 0x97410d83a110ee)))))) (q (q (q (q (q (w 0x1a74473405780b2 0xf5425f421b8e32 0xa1a1eac3250aee 0x1d041e483d51262) (w 0x15c1d784e30232 0xebc40d441380b2 0x255447a891689e7 0x231c0d881090076)) (q (w 0x138c47c83d50b12 0xbe44a983a106fa 0x1094091854a85f3 0x8ec0ed85c311ce) (w 0x22544a982f90362 0x1624209887706fa 0x48e02c83a111f2 0x47443689310791))) (q (q (w 0x16402b83a10246 0x12fc1eb847a80af 0x48e46685da80b3 0xcea0d8c73904f9) (w 0xc6419282f980b2 0x15c2ca43258742 0x10ec36d40578b3e 0x51421289a087ab)) (q (w 0x6bc2fa826d0a3e 0xc4c04681db046a 0xdf447c85890eb2 0xf541a583c1069a) (w 0xefa0a2c057112a 0xefe1ea84470b52 0x5141df82970625 0x15c44a83d506fa)))) (q (q (q (w 0x15ec3ac87fa828b 0x85c08887630a5a 0x18ec2d6860f0b82 0xd2c1be8895028a) (w 0x15c4918057069a 0xa5e08687a8828b 0x219a1dfc02f0d5d 0x1d640ed89a313c6)) (q (w 0x23e42c48001011a 0x401789ba8003 0xd2c1be8895077e 0x248c0a280570782) (w 0xaac3b8400180ae 0x76e2728588828b 0x167c02b83b30001 0xa343e9833e8003))) (q (q (w 0x174a02bc0010d4a 0x1ae21dfc61d10a2 0xf564dd857d106e 0x176c299823312cd) (w 0x21442a785b50ba2 0x227a1ebc95306ce 0x183c2eb8637042e 0x16241eb863b0b5a)) (q (w 0xcfc03a83bf11f2 0xcdc12c828d05ea 0x22c1ea83be87af 0xa3417a833f00ea) (w 0x22c4c743bf84b2 0xefc08483c90cfe 0xdf402b875907ae 0xe5c352838f0726))))) (q (q (q (q (w 0xa3c1a340578002 0x76e03a81da851f 0xe8441183a100ad 0xd1e04c881c80af) (w 0x123c25f83ff0d49 0x435d8056877f 0x11fc03f81d680af 0x1a9400043d5867a)) (q (w 0x219c0ae856087af 0x1624209c6af0b2a 0xbd423e8453079a 0xa6c04b833b03ae) (w 0x46427183c901ae 0x35e4e382190d82 0x11fc1ea80650135 0x104a032c33d0f16))) (q (q (w 0xc1c0eb847d079a 0x23e42c4806505ea 0x35c01789c70432 0x41be875907ae) (w 0x196000839700ae 0x1c5c02b811904f1 0x115c16b40d780ca 0x574275803b033a)) (q (w 0x279415588f90b12 0x1c2443386af0d72 0x153c2a5851b0a7e 0xbd42ca895306ce) (w 0xf5c017828104b2 0x15c1be875901ae 0xe5c0008065092a 0x87202bc8230002)))) (q (q (q (w 0xe8402b406592a6 0x1a9202bc0010d76 0x6b413640d78692 0x15c06b800084db) (w 0x15e2fa82728003 0x2b429587030af9 0x1abc4d1858704e2 0x14dc1e6814481af)) (q (w 0x1f7c2bc82f50b02 0x17e430182410ece 0x17ec30086090b72 0x279436f89a28693) (w 0x14b42bd85f70afa 0xd9e36385f504de 0xf5643584ad129d 0xd9e1be83670b1e))) (q (q (w 0x1f1429643d78212 0x176c4c882170ec6 0x104e32385c50b62 0x2a4091803b02d1) (w 0x15ec3e289f109a2 0x104c0d782710a5a 0x17844b689ee82d3 0x104e31385cb0c86)) (q (w 0x16ec2e880ad0435 0x5a430586130c22 0x235c49541698826 0x2c33d81690462) (w 0xf5c426882503a2 0x16241ce88c70212 0xdf4000834911f2 0x25c3fe43d78742))))))) (q (q (q (q (q (q (w 0x354005443b8eee 0x24ac11589a9005a 0x74421d81690462 0x23e42c4839d06ce) (w 0xe841be80010692 0x5a643b83d70782 0xd9e2d181110b69 0xd9a22bc6bf0d8d)) (q (w 0x10ec085c10b052e 0xf040b4845703a2 0xd241d088f907ae 0x5a61be800110ee) (w 0x163a14bc5f30c4d 0x4c36143678d7e 0x45c04285590202 0x35a1ebc34d0742))) (q (q (w 0x265c1be86c707aa 0xe8447c8589091a 0xd240b4839d07ae 0x35e1be88770002) (w 0x1b1c4d1810d0d71 0x5a41eb80d7132e 0x21dc000837d0692 0xcec1f0891a81af)) (q (w 0x35c18c85770686 0x42c640d78742 0x165444a80d682d3 0x181c07489bc81af) (w 0x3a606b83a10002 0x3a41d087b3131d 0x220c2e940d781ae 0x3f406b40e98b7a)))) (q (q (q (w 0xd264f984e281fb 0x14ac34a88c306c9 0x163c1eac24104e2 0x151c33643d7891a) (w 0x17142d082ab0416 0xf5c2e185bb0b6e 0x4241a4859105ea 0x19ec00543498b3e)) (q (w 0x1b04279858d0692 0xd261d0834b022e 0x18bc14b84f901d1 0x1f6c29640e98c16) (w 0x90417a827105f2 0x3a42c2858f07aa 0xd24209848d113a 0x41be88f90b12))) (q (q (w 0xd2c08480fd0742 0x1a344b340e981ae 0x23e412086df0b12 0x170430786350c6e) (w 0xe841be80e90c7a 0xc92074c10901fa 0x26442ba40fd8696 0x161a17cc63f0bb6)) (q (w 0x14044eb42f185e2 0x42444e82f10a9e 0x16542c885850b2e 0x1d041d088f90b12) (w 0x3f41ce88c701d2 0x35c1a583a106fa 0xe5412340d7912a 0x72c45840e98722))))) (q (q (q (q (w 0x91e044880681fb 0x3f611680fd0455 0x35a178c13b0d09 0x8dc07c40e981d2) (w 0x4fc04c8742846f 0x211c01680ba864b 0xebc08940bb9256 0x132c1fa84848227)) (q (w 0x1b9c3848579028a 0xd9411f854b0d2a 0xd2621282ab0fbe 0xe441ca892304b1) (w 0xd2417a82598742 0x18242fc86030c0e 0xd261be85fb0c02 0x27942a587090289))) (q (q (w 0x17dc2be82ab06ca 0xbd41be83cd0d5e 0xd961d088f8828b 0x2ec125824f1309) (w 0x51612c8145064a 0x1b1c0ce866100ad 0x8b4246889d02b2 0x38c07081150236)) (q (w 0x1f3c2a040578212 0x197c116889d02b2 0x1b1c2fa895081c3 0x88c01980a70072) (w 0x38411880e701ca 0x2fc0a081270e36 0xfb409687f7002a 0xb8c15182a5091a)))) (q (q (q (w 0x162435780570792 0xa3419f814506ca 0x561d0892310da 0xc943bd87170175) (w 0xaec1a48145002a 0x5600080d701d2 0x103a019c34b04b9 0x15e313861f0c5e)) (q (w 0x29e2298133130d 0x52070c077041d 0x562ca80d70066 0x47401788fb13b1) (w 0x1dc2c140e38742 0x35c00080e281cb 0x56c06b8033002a 0x5647285d88003))) (q (q (w 0x44c7834b077d 0x211c016892a8067 0x135c484868481af 0x4192800b01ae) (w 0xcc0b484e303a2 0x14941f0850a8003 0x138c00080070012 0x2ea000c3a10066)) (q (w 0x38e1298033925a 0x61d088230001 0x1222073c5450b0d 0x1042074c86d1246) (w 0xe0c34b41418556 0x5a6110812a828b 0x255a110c3bb0985 0x24f212cc0f70cb2)))))) (q (q (q (q (q (w 0x19b212ec171124e 0x6bc4d981af0a26 0x90426742bb8076 0x3a61c580e88693) (w 0x15021b2c34b0789 0x20aa1ddc2ab02ba 0x20ba1eac6770caa 0x28421ebc6530a56)) (q (w 0xf861388967035a 0xa521fac8f30985 0x29c1ad84e5002e 0x1d3c1f6440f8f2e) (w 0xfc2209c4010f2e 0x100c425443b87a6 0xb62201c4c70986 0x19bc07d42d98076))) (q (q (w 0x14004809c88af 0x340a3817e88fb 0x67c0ce8055003e 0x140428d80fb01f2) (w 0x111c3b9417f83c6 0x3400f8002890b 0x3e40cf819d00aa 0xec329865d041e)) (q (w 0x1ec40c884848007 0x9cc0bf8270803f 0x9044b3417f8a66 0x9ce08a88a08323) (w 0x18e0e78063045d 0x104a117c6cf06d5 0x199c12e4413826e 0xe8c1cf83a5117e)))) (q (q (q (w 0x132e2a4884284bb 0xaf21b5c54906d5 0x17d410644eb8586 0xafe1c482be841b) (w 0x19da27cc37d11cd 0xb5a1b5c0b106d6 0xdf429f83c305c6 0xaac07c823709fa)) (q (w 0x14063b7858c846f 0x96641682590bfd 0x142e20d82c10cad 0xfa2289c3a30b21) (w 0x1ef21f4c7a10536 0xe8c3c3838f09a6 0x146e1e883a1073e 0x19a438689cb10f1))) (q (q (w 0x21a443e825d0056 0xe7c1d184e107a2 0x474505425d82e2 0x149608787548a3f) (w 0x149e0e8893b134d 0x8e2196c32d01ed 0xa0c25185378e62 0x1f8426d45418252)) (q (w 0x94426f843d0742 0x7bc0f3847e887b 0x81c41f84c683cf 0x151e47781ec8a8b) (w 0xd5e347886d06ad 0x152631584b30bdd 0x7e60fc81fd0dd9 0xc2a0fec03b1369))))) (q (q (q (q (w 0x120433a806b06e2 0x8ae0e589cb0456 0xf0c26e849b0d51 0xd5e08d835686e3) (w 0x152e46d8861104d 0x72c07e88cf08fd 0x682027c04f024e 0xf4443e40fd938a)) (q (w 0xdcc06983748343 0xda61b4821e81a7 0xa21b9c10d0aa9 0x28140534029837e) (w 0xe0c2e140a78f2e 0xf9c2f041bf8c86 0x185c08685c887cf 0x153634d86ea821b))) (q (q (w 0x9522aac3a10c89 0x15c4377425585f6 0x3ba067c009019e 0x4543a542fb863a) (w 0xe5c08d83c6863b 0xd2c49b809c8ac3 0xa443c7809c8ae3 0x1340138803124a)) (q (w 0x6cc1228189008e 0x130c3cb812b108a 0x3c0e281cf03a2 0x11c0138748809b) (w 0x4ac42281b30312 0x11b2023c00f038a 0x245420080a1125e 0x3c0268047024a)))) (q (q (q (w 0x11e0e881cf03fe 0x1eba020c041014d 0x234c2a58029031e 0x104013800f08a6) (w 0x11c0ff81c503a2 0x247421e4029807a 0x116c316403d8a1a 0x20ec04c89e68083)) (q (w 0xbe431b404783a2 0x3dc2ee404d8b8a 0x6bc38f40998ca6 0xe4c128889a8143) (w 0xf4c22386fa8313 0x209a0d9c1ff03a2 0x10ac49482b30736 0x6ce02381b302ea))) (q (q (w 0xa461a283590139 0x7140e881b30a95 0xace05f85388367 0xbe604b81d113cd) (w 0x23e218dc31b061d 0x162402381ff0a12 0x5bc01486d886b3 0x29c0a84029808e)) (q (w 0xa40238359044a 0x150414340298b12 0x62414884c30936 0x7140e781d10256) (w 0x29e17c8047000a 0x126c263815700e5 0x424085893706be 0x8b4168843e80e7)))))))) (q (q (q (q (q (q (q (w 0xe5c05f84df01da 0x7140538073101a 0x9e417c81b3008e 0x19ac1e540738212) (w 0x3b401a8291014f 0x55e00280bf10da 0x24d44c485530795 0x55c085893706be)) (q (w 0x744039886307fe 0xbe402381c5039e 0x1ce08482790366 0x9c20abc8610ae1) (w 0x116c0b7c61312f2 0x13f432986e70a56 0x182c14b85668523 0xa4410786210c4e))) (q (q (w 0x18bc1bc861c8523 0x83c2de8627015a 0x64430540f781ee 0x64631085bd0c4e) (w 0x109c173851102c1 0x167c0c1845f084a 0x64401d845702de 0x13f432986e70a56)) (q (w 0x1d410c829101ee 0x6bc30c40f7803a 0x123407b416f8c92 0x130c492886307e6) (w 0x1e4207bc00502ae 0x64636a809d0cd6 0x24d414289890366 0x1417c81570986)))) (q (q (q (w 0x7440e781c5008e 0xde449389288523 0x159c211812302ea 0x16d42f08241035e) (w 0xa407b85db0ba2 0x262449280730366 0x55c26189350622 0x714023800505f2)) (q (w 0xa4614881d1039e 0xa4419380bf0045 0x55c26189351312 0x140e281cf03a2) (w 0x104a011c2f9008e 0x10fc1e982cb0f22 0x140e88175110e 0x11c01184df0366))) (q (q (w 0x159402040bf838a 0x131c24683f30132 0x1d4045835f0daa 0xe8441887928083) (w 0xc6c020809d0696 0x2fc11680a901a2 0x137426f849b0846 0x11c00281cf03a2)) (q (w 0x1cc0d9802905f2 0xd6c11c40418046 0x8e01180410d4a 0x143dd85710985) (w 0x202418d84c28083 0x10408480a680e7 0x24d414281b30046 0x1417c81570986))))) (q (q (q (q (w 0x7440e781c5008e 0x259c1c187dc8133 0x17442da85e10bae 0x130c24180f70bb6) (w 0x14e204ec00502ae 0xc44431809d0802 0x25c449a82310132 0x140ab84c3124a)) (q (w 0xa41118041038a 0x73c02381b305f2 0x644011822503a2 0x55c2618935050a) (w 0x8c0208005038a 0x73c02381b305f2 0xd544d6402983a2 0x54449987968083))) (q (q (w 0x73c01182250052 0x8e17c8047000a 0x8c1698513085a 0x279a014c2070047) (w 0x5c450940478742 0x6bc21286108133 0x27622f845902de 0x194c056832d0fc9)) (q (w 0x14ac2c380a78d2a 0x74401689ea817f 0x16e4016c8471256 0x259c417823101ef) (w 0x3da0a8c5c5035e 0x11a207bc231046a 0x6b446d882703f6 0x111c1fc80f704e2)))) (q (q (q (w 0x206207bc4c902a2 0x7942688187062a 0x15e406f80dd0692 0x161c05680a709ea) (w 0x52c1c184ab095e 0x52e3b1824104e2 0xaa43bd81450bf1 0x1b243f983d102b2)) (q (w 0x109446d8612828b 0x108c24181450c22 0x185c1c184d1099e 0x8ec01685f8828b) (w 0x29c2bc81450462 0x2fc0a585e70ba2 0x12ac4c084b301b6 0x61407c40a786c6))) (q (q (w 0x93c01940bf8162 0x244a0a2c9810067 0x52e22986b50916 0x14ac10186530ff1) (w 0x2a40a5858901ee 0xd8c0a285b51016 0x4a42c780a70992 0x172207bc98103a2)) (q (w 0x29c25580f70066 0xce259858b1302 0x53207bc40b003d 0x1b44b541458532) (w 0x26020a5c1d10eae 0xf444c0414d85e2 0x171446d85c882a3 0x4ac0d7824b03de)))))) (q (q (q (q (q (w 0x8c4096813703ba 0x12ac3a3868502b2 0x26040e885630b12 0x1e9c19a84c482af) (w 0x4ac2e4856b10fe 0x4fc09b83d90d26 0x158c0ab82270d0a 0x744255814d02a2)) (q (w 0xca44c0814b1302 0x29c1b1803312fa 0x19f409540338b1e 0x16320a6c13707b2) (w 0xd7c26340338066 0x1444988b882a3 0x55e09d84531166 0x209c242832105dd))) (q (q (w 0x6bc2cc817591b6 0x162a0c2c1ad0b12 0x82c0d6818511a6 0x90a0c2c2170b3a) (w 0x1dd20c3c2790492 0x4743bf41918a9a 0x71621685908367 0x81c0e080750321)) (q (w 0x4ec36b41918402 0x27042c241cf8d16 0x7960cf851909de 0x8020e2c5130389) (w 0x62c47640298052 0x12ac30b41ef80c6 0x7bc20c875683f7 0x26dc004806300ce)))) (q (q (q (w 0x1cc41b882be80c7 0x1bfa0f7c4e10712 0x4d40144223880e 0x222418183e4826b) (w 0x39e073858e844b 0x229a048c3a70121 0xa1426c422782d6 0x2361d7808c8473)) (q (w 0x32a121c3a90859 0x112417640cb870e 0xa5e1d2831c8523 0x18c2154c45310f5) (w 0x1433d42b5856a 0xbb61c187cc857f 0x262147c281051d 0x3cc4ff409982c6))) (q (q (w 0xbc61d088fe82c7 0x131a0f2c33703c9 0x114410383ed140a 0xbe6200813707d6) (w 0x2322188c3f908d1 0x205c14384dd059e 0xc56247840107fe 0xcea18ec2b50015)) (q (w 0xc5426a432188e6 0xcb608e83c4862b 0x19c21a4c88d0b9d 0xbe01783598742) (w 0x8ba1b8c0790b59 0x8be27d82db0656 0x13e212bc25710bd 0xb8c28a83c70d9e))))) (q (q (q (q (w 0x136a1bcc3bb0cf2 0x2524017439b8742 0x256c1ddc12b0753 0x1aec50181d887cb) (w 0xe841a584c710b6 0x281c46443eb805e 0x96c47b81d904ee 0xbc0148129024a)) (q (w 0x2814229843a83b3 0x714169885b0392 0xfb601782070402 0x9f40c781cf0255) (w 0x11d417c418f84f2 0x204410081550982 0xbc0c7827d029e 0x11f40d08980831f))) (q (q (w 0x208c1d0839f0b26 0x3f40e081590406 0x1a6428b86eb043e 0x22744e084fb09fa) (w 0x644096813b0b12 0x167c2c380ab0476 0x71416985850b1a 0x464084802f0daa)) (q (w 0x2602055c18f023a 0x164c46c812b0efa 0x4dc41183a10442 0x63c01780ab0052) (w 0x4ac327886281fb 0x138c371800b07ba 0x26642ca839f019e 0x4dc0e282d30b2e)))) (q (q (q (w 0xbc014813b027e 0x162444e80fd0b3e 0x71416985850b0e 0x63c08e81190212) (w 0xbc05580290276 0xf044b184e28157 0x4ec50384df076e 0xa40c38249029e)) (q (w 0x2602067c0ab005e 0x79450385d51192 0x46413a858d113a 0xbc0d986d505a6) (w 0x2ac1f583a9035a 0x1a2c0e280cf0b12 0x2ac06783a9025a 0x3f40ec81bc81fb))) (q (q (w 0x3f605580cf0752 0x12741f682211045 0x23dc09d83e50256 0xbc06783a901fa) (w 0x96c1dd40cf8156 0x33c13b884911be 0x25fc18840ab8156 0x192c5028726819f)) (q (w 0x80c1fc8447104e 0x4ac01781c505a6 0x111405581b90376 0x2744055802f07f2) (w 0xbc0dc81bb0256 0x111c06740fd8156 0x2ac20280fd04ee 0x124402c402f805e))))))) (q (q (q (q (q (q (w 0x2ae231812a80b3 0x235409583fd0551 0x6842b7871a819f 0x283c0b380991176) (w 0x33e1e880cf0256 0x8b207ec4430cad 0x61e270887d0e0a 0x18220c7c19301d5)) (q (w 0x1784321863d06de 0x85c30341918c4e 0x5543f841938b4e 0x248426f41558552) (w 0x2c448741b384a2 0x59e0b381a08373 0x138416882c70835 0x4d609a812a8343))) (q (q (w 0x6ee4aa8a0901f1 0x6aa0dec70501b1 0xdaa0b2c6fd02ca 0x18f430486430556) (w 0x5920d5c6270bc2 0x24024416589c2 0x23c431e4049800e 0x6e636781b8839f)) (q (w 0x7664b987610f49 0x7964b981950f49 0x179210fc075136d 0x17342f685ef06de) (w 0x21e446e42498bd2 0x6d60da812509c2 0x108212fc49704bd 0xf2a13ac41b110e)))) (q (q (q (w 0x9de1e484e10fce 0x119a13ec3470015 0x131a154c31f0ca2 0x124c19842c78e62) (w 0x24aa188c27505a3 0x19920bcc0d702f2 0xaa4413431f8186 0x1e52154c3f9088e)) (q (w 0x10541144347874a 0xea612681cb118a 0x19c21ddc8ed0d79 0xf0635283a106c2) (w 0x16e21eec3a50b0d 0x1dbc2ff80ad12a6 0x96e12d827887cb 0x19c213cc3b712b5))) (q (q (w 0x96c13c812b0362 0x6c61d083b70766 0x17ac25080d70a4d 0xffc368425b84a2) (w 0x4ac35283b304b6 0x26c212dc3a1008e 0x162444e86810956 0x17f441b864084f3)) (q (w 0x164c255862913d2 0xdf428983bf07d7 0xf040d8810b0766 0xf7412d83a1008e) (w 0x96e1d2839f072e 0x96c21983d104ed 0xecc1db83b50746 0x96e1cf80470256))))) (q (q (q (q (w 0xe7c1d083eb0a25 0x6b40db827884ef 0xdf413b41b78446 0xf741e081b10216) (w 0x1d0a111c3a5072e 0x1c5409b830b00ce 0xe841c7839f0bd6 0x11c12d86bb0446)) (q (w 0x4c410440678766 0x17ac0e881790776 0xe94111806709ae 0x4941cb839f0742) (w 0xecc023825b0d76 0x19c28d804680cf 0x260424b83a880cf 0xe842c98067073e))) (q (q (w 0xed418686a48263 0x13c2b141318262 0x4c402384970396 0x19c09483a1049a) (w 0x1aec13b8586809f 0x6c408583b306fa 0x13c1cb83c1074a 0x142027c0470a36)) (q (w 0x11f40e0851d0f6e 0x11e4138806502fa 0x1724028c2330a6a 0x13bc10681930c76) (w 0x194c29584fb0d32 0x42c1f285930eaa 0x85c10982110416 0x1a64277805080cb)))) (q (q (q (w 0x1d54329852b09f6 0xf6436b40518b26 0x25cc26a898d04c6 0xe84302806783ca) (w 0x4c6020804f073e 0x4c402880670b8d 0x82c08583e5009e 0x19402082130422)) (q (w 0x1061d283a1073e 0x11e413183350f4d 0x8cc0f289730d76 0x4c402085c10c72) (w 0x13c10580650b16 0xe842c9875509de 0xe94085839f07ca 0x17241b986068083))) (q (q (w 0x8c436e89730956 0x14ac027804104de 0xe842c987550ca6 0xe94085839f07ca) (w 0x1061d08593095e 0x4ac4e5814d0dad 0x18344b981e500a3 0x185425586b10c2e)) (q (w 0x164c02780410aaa 0x252402840418742 0x16cc2d2897303ca 0x26042c984ab0966) (w 0xe842c9804f0082 0x16f4119860a8083 0x1960ae861e80a3 0x98c0c581950d91)))))) (q (q (q (q (q (w 0x1902033c04713aa 0x12ac259810d017e 0x42e2c986290bfa 0x4ec2f5410d8076) (w 0x62c0868589034a 0x1384131872b03ca 0x144c237804f0742 0x4360338047073e)) (q (w 0xc2c49b81c70bd5 0xe84086849703ce 0x11c11c839f0082 0x25cc1ac406780ce) (w 0x19e023804f00ce 0x10dc24a80e7036d 0x137c26e89730856 0x1384093812504c6))) (q (q (w 0xe842c9804f0746 0x11c1d2839f07ca 0x2274085410d80ce 0x16244a385ea8217) (w 0x11fc1ae84030216 0x10e409580ab092e 0x13c1d1842b086e 0x1041d2839f0742)) (q (w 0x434033804708de 0x1eb4395896e8083 0x19c02084df0e16 0x161c02784e1008e) (w 0x123c2f54041874a 0x19e020802f0742 0x6d42c484b30491 0xe842c983a307a2)))) (q (q (q (w 0x99423783a5073e 0x19c3ae812b005e 0x2ae027804104ae 0x1041d0802f0bd5) (w 0x42c49b83368217 0x19e03383a50156 0x19c2c9802f0869 0x270a020c0410742)) (q (w 0xe7c4fc4067805e 0x42e017858a8157 0x1d54084877f0b1d 0xe842c980ab0a4a) (w 0x502055c3dd0082 0x20cc3c186410bc6 0xf340aa410d8846 0xaac208840d1362))) (q (q (w 0xe6423e864102f6 0x43409581370fea 0x108c2f589ed0c52 0x97c26f84dd12e6) (w 0x872086c5930956 0x18a4058813710b2 0x98409589770bd6 0x1a64388810d0462)) (q (w 0xe941d180ab09f6 0x11c02083dd04be 0x2ae1d0839f009e 0x16942d9894903b1) (w 0xe842c984ab0156 0x104023804f04be 0x16341d085930966 0x2ae35d80468083))))) (q (q (q (q (w 0x106020835906be 0x2ac1aa8047062a 0xa0c251873c8157 0x2ac1cd410d8502) (w 0xe8448f85ea8263 0x93409581310156 0xe842f541418082 0x11d40c340ab8156)) (q (w 0x38c016414d8452 0xe9409881410156 0xf2016c041073e 0x10401681b303a2) (w 0x14dc086403d809e 0x62405581d1007a 0x4a448e850d0366 0xb60278041005a))) (q (q (w 0x1d7418d875b13cd 0x63411480231102 0x8e016825109be 0x7bc3f0873104f9) (w 0x126c271802301a2 0x14343ae8189005a 0x63411688810872 0x238a011c25109be)) (q (w 0x14a428681890486 0x94426f818d0452 0x136a01ec75d0046 0xec07a40418046) (w 0x177c31d86410b92 0x16242cd86230952 0x1d4c16f82b308a6 0x138c19d807501fe)))) (q (q (q (w 0x42401e80411222 0x15a41e183c505c6 0x4a401680230a52 0x8a4286875d024a) (w 0x94426f818d045a 0x1a9439484888047 0xe240c4802d13ce 0x18c4d340238046)) (q (w 0x94401184e301ae 0x43c2c14023805a 0x14c0ef87c2807b 0x37413782710302) (w 0x10627b853301be 0x12cc1e687570b15 0x15e417a85810ee2 0x163c12086df0fbe))) (q (q (w 0x10943b2858d0706 0xbc4be404f8556 0x1672027c04f00a7 0x12b400083a106ca) (w 0xd8c169804f0b26 0x164a027c02f0b16 0x162c031c4b310ee 0xbc2cd804f0b32)) (q (w 0x13e017858b0962 0x160c05684cb0f71 0x13c08c811f0b0e 0x39a027c02f0b16) (w 0x1d8c2c586b5012e 0x167433884b9095a 0x160a055c58f01b6 0x7cc0208111126e)))))))))) (q (q (q (q (w 0x9b447040418b1e 0x2ac020858b03ea 0x133c0e0848308e2 0x14cc27885790aa2) (w 0x16242a786950b32 0x574473821b0846 0xaac17680af0eca 0x13c2c782410706)) (q (w 0x167c15385848083 0xbc2c782350466 0x43c019404f8462 0x21c2c385930b06) (w 0x2ec05b8595064a 0x167c12085850186 0x211c49588871192 0x163c027858d123e))) (q (q (w 0x1212027c231005e 0x66a055c8e10596 0x21b439640db82ba 0x37e22588b481bb) (w 0x38e439829d050d 0x2e41d589650ef1 0x3fe017858e81eb 0x24c42618327050d)) (q (w 0x43e1a485d8821b 0x2432088ca010839 0xba41e240998132 0xb8c3c84119878e) (w 0xa6c19087ea8263 0x111c1d08441050e 0x1e8c36882870fda 0xfe405583450f1a)))) (q (q (q (w 0x50611a89748157 0x167a0aac34b0791 0xd2c4c941799056 0x5f6259859302f7) (w 0x6062ca80410b09 0xd1414380590675 0xe9405941878742 0x7244b540b3822a)) (q (w 0x64e1d788bc8313 0x2660b8844f0131 0x4661d1811f0231 0xfe4242829107d1) (w 0x240c2ae86a082e3 0x66e22586e4832b 0x1cd20d2c1c1128d 0x19aa0d8c0010542))) (q (q (w 0x37c2cd41b38592 0x15240ae85e481bf 0x166a0dac5930966 0x1e1c2cd41b78902) (w 0x71e00087a48383 0x186a00fc01f02d1 0x189c30e85bd014e 0x726053859282d3)) (q (w 0x1b640d4890b0de9 0xec2c4840f0276 0xe8c1d084e10072 0x72c11788828397) (w 0x1acc35681cf0c66 0xe7c1d080ad0392 0x1c9805a 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1094496220117393614),(1,124836680667673518697349151),(9,999917878961627271),(10,8634058098081557733406),(13,65289373781066162262687878),(15,9187573055922456101032),(17,139100771770541),(20,136901748514982),(22,2072799),(23,1581239),(25,58034269075629479643529248),(27,66498447071048940483936394),(30,83567246057503),(31,8191286701821508427915),(32,4612167953620597694493),(34,932333094467453063),(35,1982687),(36,113260302065807),(38,39881586497184346132241155702384754702),(39,1121529910160425021),(40,7600923335263932358715),(41,1581143),(43,896344759624742151614636867626),(44,9187573042178359443655),(49,1974327),(50,8634004010904221769771),(51,1581171),(52,133605830647955),(54,14161469587),(57,1121529362753675410),(61,102815008759955),(64,7637672709877576908938),(67,12282175623),(70,118209782218911),(72,986407080079843475),(76,9298240006267967332527),(78,7464550728467797665528642026471471),(79,963870386017198219),(80,111225787599529898595065903),(83,58034269075629479643316253),(85,1121529914053025968),(89,100615985537171),(93,8965964399369407144070),(94,8966117539901095518355),(95,2312459641489936854962547059843086),(96,8670969634721742692491),(99,120407194820742),(101,120410281861259),(103,5030639291597327092066838312771752),(105,549711876443407409131537268882),(106,118210050842771),(107,1094478076094898315),(109,37782879758955350617096239),(110,999913479908614301),(111,129205905178738),(112,86441110935733452277014553),(113,133606435135692),(114,83566574952471),(115,105563720744993),(116,1089993170447163549),(120,8117414157133615882380),(122,986376289995956359),(123,136905507086509),(126,5111761503278835184085114667237548),(127,1499200),(131,8191178614880360054922),(133,1581110),(134,1121515068498477205),(135,4746544408705659745456456798027790),(136,76171182144862937689858218),(137,968361341596418201),(140,120960172171417),(145,8855491084563197567006),(152,136903963369553),(154,9187320822455069933703),(156,623993719630873345601433862279),(160,86745039536134485736423450),(162,4427691500185212846124),(165,8966135553199758074039),(166,4969792062786372080794997095882922),(168,16712007833),(170,1121518367436046496),(171,68312204942533886161051821),(173,1925335),(177,708167596529302768272017711126),(178,70730388533078430749868174),(179,601709891712826927919658279050),(180,5111707026662481645353592867635232),(183,9298239982621621100591),(184,9187564047074605056176),(186,16712081584),(187,71335294344913888814252206),(188,11807051150018298183712),(189,14564384823),(190,1777719),(191,130868618266211813188427790),(192,8043483046405892333627),(194,35737953509401),(195,9187573041628402254024),(196,73450582451812417874075794),(199,5111711971772808855189187672096916),(200,343043510197258061073494111458073199894560),(201,968361891486474387),(202,37783101309060161378844714),(205,8966176083396844109958),(208,1058470172212961421),(210,12282355763),(213,41875428490876228158385511650449162254),(216,1094496219916017870),(217,1121528263443357902),(218,8634040099083123023915),(219,124258908258418),(220,126034464707929516676702239),(221,86446239720617418101612558),(222,589330491430653578616667070610),(223,9298212941231439978587),(224,8707921670214006718578),(225,36272091640008665855344691),(226,78),(227,76473745663678469111472334),(228,40380047007993365920534446209377755165),(229,75264598393033816486961167),(231,9298212975317508284491),(234,9298253519816232632522),(237,12281298967),(238,19647258394225192691089440),(240,136899936379033),(242,1139547611231649965),(246,4503239689706928515274841466798220),(252,19647073926784454924361742),(253,136352327458880),(254,23878683261842879380979743),(263,10551893420373096783894),(266,132505916858528),(271,133603213631511),(272,136905574047905),(274,73450434882363977245188246),(275,1085496717980688557),(277,8966135555948537143477),(283,4503229754449765456309756597846030),(291,999917878961709191),(298,67103463635411935153455254),(300,86446239720617418101612566),(302,1094503917034102959),(307,911220587444230069240163860512),(309,131953072807985),(313,999901932285042838),(314,8781708649256550039720),(319,4427691501835755520039),(327,999917328266371207),(331,120959769239709),(340,136905372704968),(342,1058462474557808840),(344,8191345281055344517259),(346,8634076146574324023435),(349,34155069282441135797829663),(351,8966085996559346163851),(354,1071985919098724522),(355,16712007884),(360,1121529913650462901),(362,12322906976431257542726),(364,12322785372643577421855),(365,23879015370781403396653070),(375,16174973137),(376,118211460300960),(380,136904365760681),(381,66498779342142890883367052),(388,1094498968963309715),(392,75264598460616408066244776),(393,5111761502069282085085689812615227),(395,1080985970655518926),(398,70730351792736862400036998),(399,120409073909917),(402,1094492919501873287),(406,999920078052401309),(407,827030387648830269847115128846),(408,1121530463943221474),(411,86871888822305),(412,981871590654828571),(418,136903762043084),(419,120960775872665),(424,8966104026902922166476),(427,132506050601113),(428,2031839),(432,16711753881),(435,105563586494497),(436,63145348290970494991996903881989120026),(437,27506087995559712257204238),(439,2312459641490674747247342876098591),(440,8043465012764586795031),(443,34154552733070276633559054),(444,36889322333514674124667391540679884814),(445,999919527894032538),(454,9335174031209609765079),(470,15973671119),(490,309512515282083774287235506190),(491,10588994084000791658528),(496,11806740428032691372064),(498,8043618172539943247899),(499,5111761502069281994995005567393822),(506,1121515066753458342),(507,1621361843598065703),(509,72846562340434513288102064),(527,8781708637711678005421),(532,8929224050653896777929),(536,86441553765684210439553055),(550,1925327),(555,14508844018487257410486286),(565,1121518366966251680),(571,1121529913650340019),(582,131954280636463),(602,1837534626315943990),(605,11585361481450796834863),(626,12282355862),(627,162179173138438),(628,164380478373928),(629,995415378242396298),(630,34155991687204313848217632),(633,118761685508231),(639,8191286716664982528139),(640,981886983817388059),(641,5111761502068839300174227599654959),(642,1765477032278016054),(643,96718234826095207838384153),(645,71939794188743398680830158),(647,3219811),(649,1826894),(651,3481903),(655,12953428125),(656,3383611),(657,1121518366965891229),(659,1094477526070419594),(664,19647110820264355939139598),(669,3383631),(671,3481935),(674,75264192524144450668519590),(675,326707962783631590345684870419375683993740),(676,128657223237738),(680,11585118278274758623261),(682,1826931),(683,12322906976431257542670),(684,118208171548814),(687,2973999),(688,1139532765475348633),(689,8633923006042299809964),(697,34156139261156903793066016),(699,133605831188693),(701,3416445),(702,136355146809450),(704,3383659),(757,16644751542),(763,138555109589116),(788,136354073329754),(802,1753203),(809,3383583),(811,71939794188743398680805580),(812,10551947470165694996502),(813,133606435258566),(814,3383599),(817,9150666055327558467782),(818,120407261946010),(822,11806425149669892284448),(824,2031830),(825,136355549724784),(826,133605831123122),(827,10551947470165694996494),(828,11142315338119512449038),(833,19647258443765338347929626),(834,133603213631654),(835,9187478466586318659737),(836,19647258394216945615552526),(840,13577312604388730609711),(841,102814874558598),(842,3383643),(844,3416379),(847,9298028310144358809756),(849,139102113759385),(850,16980353224),(852,14228791503),(855,136353267761230),(857,138552827887740),(859,1949855),(861,139104933011672),(863,85772108046369),(866,136355683762240),(867,136352328237120),(868,133606502391978),(869,19647258394225192422604814),(870,1949903),(871,3416411),(873,120960977551514),(875,103916131229862),(880,14508844000472858901004302),(883,3481969),(884,1071985917487980717),(888,37783211921949166198521888),(889,986406530055766216),(891,8633918497494601515146),(892,19647258394225192691040270),(895,1085498367650988208),(896,103916399558813),(898,1071985919098314891),(899,1071985919098216587),(903,130872971697813208642609166),(905,132505916866767),(908,14020088508102268911676),(910,1094495120404332698),(911,13577366650333239574576),(912,121510733488343),(913,7084252354570109820987),(914,121510599155912),(916,14564384972),(919,8043730777923791315082),(921,121510196551887),(922,14832853192),(923,16711876713),(925,1842040971433844776),(927,8818516562964272242848),(929,1094477526070509718),(930,122060287877280),(931,1094477526070542490),(933,122060556279968),(934,73148203422957272563351750),(936,102816283992218),(937,118209782145162),(940,1974494),(941,1121518367436062870),(943,13356005721448724906026),(948,8855437073259412701341),(950,986391685037965471),(956,986376289995956366),(960,71939757254709658328088714),(962,65289373713512167852114054),(964,837765199746654355),(968,136903963369680),(971,16711876777),(973,1121529913046130869),(974,65894353303314524758671559),(975,8966176093292985958600),(979,1121529911972389045),(981,100616522317962),(986,999920078052401311),(987,12282380423),(988,104576695564619044209549341),(990,9003105606939157643476),(992,1053937981860438159),(995,73450434720204152814936202),(996,128108339847346),(997,999917877955133597),(1000,1121529912576630989),(1002,999917328870596743),(1003,136905507086549),(1004,132506788987052),(1009,75264524673635164620439752),(1012,972895731106177177),(1015,9298276039463636992210),(1017,133606502392010),(1023,134702188298408),(1024,130857051955366),(1026,9150679567226556186822),(1031,8191075032089131860107),(1035,139100906021032),(1039,8781695138456325701800),(1040,12282224775),(1041,1925342),(1042,999917878961954951),(1043,16712081624),(1044,37783211921949165929889821),(1047,11806479192865622065184),(1050,136905372663977),(1052,136903627743435),(1054,842273747646120104),(1056,136905506881717),(1059,1094478076094898330),(1063,1121529913046376658),(1065,16712106153),(1066,626472622208523650349258932396),(1067,9150679567226556227782),(1074,12765561280206010277917),(1076,133606435012778),(1078,14832697501),(1079,999917878492332189),(1080,133605831155925),(1082,981904030141407378),(1083,1974487),(1086,71032730835103358228185226),(1090,8966135548799832473746),(1093,8781668101465398689926),(1095,968376734960574611),(1097,130857051480199),(1099,1135009371148263485),(1100,999917878424895645),(1102,113260301246479),(1105,1914091971288039472),(1107,1085496717980573866),(1108,119861130215514),(1109,7600923336362504347663),(1110,986391134678106271),(1111,96768768688270),(1115,995415378779332754),(1116,71937949244090909535092874),(1120,1071985917487882413),(1128,122609775304850),(1129,12282364079),(1136,136905372827824),(1140,614090803816393596665358303400),(1141,65894353330339971014918343),(1143,131955691233486),(1145,134702456807590),(1148,1818799),(1150,8191345279956504141984),(1152,12282093703),(1154,9150666055327558205606),(1155,1103480874954039442),(1167,133603213631657),(1169,121510599254173),(1173,1094478076094898346),(1176,16711819465),(1179,16712106137),(1183,134156727967954),(1185,76171182144862937689759914),(1189,207),(1190,118209782341791),(1196,225322920576877649162462814222),(1198,2031731),(1200,1094502817254269082),(1201,136905238446247),(1203,11806425149670160719904),(1204,23878056036510077672480790),(1205,8966135553199758000274),(1209,1139547611231649980),(1217,106115422855322),(1221,86441406191725022686732313),(1222,76473745663672971553325268),(1223,2031798),(1225,2031671),(1228,309517351944682983435171766286),(1229,1753270),(1230,85766269542459),(1231,8043708243427744768027),(1233,136351656935452),(1234,13577925153312284999728),(1236,981871590655615111),(1237,981886983952621703),(1239,136903426408601),(1243,133603213631638),(1245,136354073067610),(1247,1753143),(1249,1491059),(1254,747786513489713412628992614414),(1257,7600896314764337471503),(1262,106115422855328),(1264,136353804419100),(1267,1982678),(1274,1504315538594725902),(1275,9298140900131283918875),(1278,9298212957725321977899),(1286,851280946431066278)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2573931,get4 s2573931 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2573931 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0xf840d681750099 0x3ea026c24104e2 0x14ac32981bb043e 0x18a431e81cb009a) (w 0x5a42c781c91152 0xe841d1839f005a 0xcac16d404d81ce 0x16dc19c81cb06d6)) (q (w 0x170c25980330556 0x27842df85c10b96 0xe840738169009a 0x161c016839f0746) (w 0x3e40e5859c809b 0x18dc05385c482eb 0x5c42ce416f82de 0x234c2c4896702de))) (q (q (w 0x194c2958271035a 0x39c0b484ab02ea 0x225c2c984e10746 0x52c1f2802d0b1e) (w 0xe7c1d0804d07a2 0x1184457404d8b0e 0x5cc38386630cae 0x1ef40058283050a)) (q (w 0x138406781eb039a 0x66c1ef813307a2 0x215c07e40cf8742 0x1f6207ec3d109c2) (w 0xf441d0822b044e 0x22a405385b68267 0x1342c984b30d66 0xe84073839f005a)))) (q (q (q (w 0x14e0298592809b 0x1acc0da81950be1 0x29e2c984b30a92 0x1f8a0b4c49f126d) (w 0xa0c1d084e107a6 0x23bc3eb83a311de 0x10bc470416f8746 0x20d40b4816f0256)) (q (w 0x5a61dc83a311de 0x119425f8491008d 0xee41d188ef02d2 0x5a623a87c8808f) (w 0x5a424081ff07e1 0xa5400d807d11a2 0xe841d184e1010e 0x129415183bd0772))) (q (q (w 0x54449b8047005a 0x7c43db87848037 0xa8c00d812703d6 0xee41de8151126e) (w 0x36200dc3a11336 0x3c40cb80ed02da 0x11c13d804c808f 0xb3420f88c10dd2)) (q (w 0xe9427082cb0582 0x11e1de83b5073e 0xe9412782450099 0xe7c1d1816b029a) (w 0x3661dc882680fb 0xf640b280a70b11 0x1d440248047079a 0x18408682030902))))) (q (q (q (q (w 0x1c402d805f00ba 0xb8c1d2802d0746 0x4ac06c83f30036 0x131c20084930742) (w 0x6e1dc84c30922 0x162403481bd0a05 0x5a40a58157031e 0xe8c270851f1336)) (q (w 0xed417183a5005a 0xe8409580d9077a 0x131c2008493073e 0x6e00d83b90986) (w 0x6c02689dd0d3d 0xb41d284930256 0x131c20084c3077a 0xd641d089e70772))) (q (q (w 0xf601e85868037 0x11e05882350439 0x1263f78499127d 0xb4202dc6c90b35) (w 0xc0c2cd405d87a2 0x1c60e6859a80bf 0x166a053c47b0b35 0x11bc18740d987a2)) (q (w 0x436247859a81e3 0x166a0a6c2fd0b35 0xc042cd415185fe 0x596183859a82af) (w 0x166a0b4c1d10b35 0x74c2cd416b8922 0x5be23786c482db 0x166a0b8c71d0b35)))) (q (q (q (w 0x1e9c2cd41738e86 0x63e3e8859a82eb 0x1d320cac7ef0b35 0x1f5c2cd419788de) (w 0x6d632d859a8337 0x166a0dec5770b35 0x1fcc2cd41c98cea 0x7461c6859a839b)) (q (w 0x166a0e9c46f0851 0x21042cd41d98f7a 0x79e402859a83bf 0x166a0f7c8710b35) (w 0xcc42cd40bd817a 0x7560ea859a83e3 0x166a0fac79f0b35 0x1a142cd42039256))) (q (q (w 0x83648f859a8413 0x166a108c46f10a9 0x25842cd4213910a 0x8764b9859a8437) (w 0x166a10fc6bb0b35 0x25ac2cd42238f36 0x8a6434859a844f 0x166a115c7c70b35)) (q (w 0xafc2cd422d8612 0x1a6034859a845f 0x166a000c0010b35 0x35c2cd4239864a) (w 0x2ee05d859a81af 0x166a120c3510b35 0x1d1c2cd424388ee 0x9264c6859a848b)))))) (q (q (q (q (q (w 0x166a128c5270b35 0x211c2cd425784ba 0x1ce237807284b7 0x166a07bc0f70b35) (w 0x8942cd425d936e 0x16602c859a844b 0x166a12fc84f0b35 0x59c2cd41e583ca)) (q (w 0x986168859a82cf 0x166a027c04f0b35 0x6242cd42638622 0x38e071859a8313) (w 0x166a0c3c1870b35 0x52c2cd40ab8156 0x3a623780e88297 0x166a0d8c1b10b35))) (q (q (w 0x7c2cd41c7838e 0x72e0e5859a803f 0x166a067c0cf0b35 0x4cc2cd40fd81fa) (w 0x136026859a8267 0x166a03ec07d0b35 0x1742cd40498092 0xf1400d83ca80bb)) (q (w 0x9b618b80f084cb 0x2bc1c1823b06d1 0x8ee08f80e4815f 0x51622e814508b5) (w 0x9be14382cd03d9 0xd0c191809f006d 0xf1c080826f050a 0xe9405c838b052e)))) (q (q (q (w 0x2e43324037822a 0x47447e832c84ef 0xe5417582f084f3 0x9e608e827910da) (w 0x213bc11504ed 0xb2c26f427b8716 0x94e01682530ac2 0x6da04cc099103d)) (q (w 0x228c297406180c2 0x18ea13ec967035e 0x1c8c30c42918556 0xe941394297912e) (w 0x5860c1816084e7 0x163a14ec34d0fd1 0x225c2fc42a1807a 0x1ccc1e44297852e))) (q (q (w 0x13fa08cc11f0232 0xdb445b42a38762 0xaae08e8744854f 0xfa159c02d11f1) (w 0xd5c179403f8762 0x1d2c3518253078e 0x75a129c397005a 0x7ae0f587ff00fa)) (q (w 0x79c15e81330f01 0x7ac0ec8283050a 0x113427183a1044e 0x6d40a980d90896) (w 0x1c06f813d027e 0x7ac113413d800a 0xb0441c82c30786 0x98c0b584bd050e))))) (q (q (q (q (w 0x112c09e81f107fe 0x1c0da815301b2 0x208a09ec0df027e 0x23e444541e7805a) (w 0x7ae09e844b01b2 0x90c06741f18742 0x33e06c8213044e 0x1740e483fb01f9)) (q (w 0x21f409581a300e2 0x95c067800902ce 0x7ac00d83a3005a 0x364225888b03e2) (w 0x4f406f81b502a6 0x1a403080ee80bb 0x2c0d0817702da 0x21f415e84eb082e))) (q (q (w 0x1861d0814b0f02 0x1a646882a705f5 0x3b4077811b120d 0x21b41ff84a680e3) (w 0x1a40538071037a 0x9401888a70222 0x1c140c482750256 0xb402680610012)) (q (w 0x112c1d083a50746 0x4f40da815301b2 0x37c02e813b005e 0x10cc0ca40259046) (w 0x16c09b87ff058e 0x112c16282871002 0x134c1e1405d81b2 0x7c04c4061805a)))) (q (q (q (w 0x84c03081950f2e 0x24113830b00ba 0xa7c14682bd03b2 0x16c143828b0536) (w 0x112c16280e30452 0x97a00fc02501b2 0x36400f81c90486 0x2c15b81f480bb)) (q (w 0x49448284090032 0x18606c844b0886 0x53403087130f39 0x38c114805b02ae) (w 0xa0c012844b058a 0x17406c801f037a 0x4e443b829480d3 0x38c02d88a70e26))) (q (q (w 0xa0c012844b058a 0x12406c801f037a 0x84a024c05d00d2 0x241420481ff0132) (w 0x18409283a1067a 0x8a402d80490886 0x9422582c501c6 0x36400f81c90506)) (q (w 0x23a2024c06900ba 0x110c4a181a7024a 0x5b415e82e10e26 0x8a402d80490012) (w 0x9422582c501c6 0x7c0de81c90506 0x7e0f3805d01b2 0x23aa024c6a90a15))))))) (q (q (q (q (q (q (w 0xa2c156405b8666 0x1e4425e81f480bb 0x36402d80a7032a 0x75a02dc1e7004a) (w 0x1c00c8017040e 0x23ac14a807d036e 0x1e441e1812b03b2 0x9406c82610f2e)) (q (w 0x594005400780b6 0x1c0ca88eb0526 0x17432b81c10502 0x9406c844b0092) (w 0x7c0e6803103ce 0xe8c16e83c2802f 0xa140f781bd0cae 0x36422581cd002e))) (q (q (w 0x6a43c04017804a 0x224c00c84610266 0xe8414a81f5000a 0xa0c012844b0786) (w 0x79c14281d50e26 0x6f400f8017082e 0x138a00cc0d903de 0x6622580190036)) (q (w 0x65447583a10785 0xb3c165805b000e 0x5c0f38025050e 0x52c3c440078032) (w 0x68c3ff881f044e 0x75437f81d9029e 0xa04400829f051a 0x79c01280d90896)))) (q (q (q (w 0x7c00b818d082e 0x1b3400340178032 0x19c2003c44b002e 0x93c34981350472) (w 0xfba00bc2030496 0x100427081370a8a 0x661d083a31336 0x96a00fc7010175)) (q (w 0x28a012c0d704a2 0xc6037834d0236 0xb41788393078d 0x5ac35482f28093) (w 0x24dc1e487451262 0x91202dc11f06be 0xe843ad4017802e 0x186016856080bb))) (q (q (w 0x1ed2026c3a50099 0xe8413c4069874a 0x1c61d280dc80df 0x89203ec3a101d1) (w 0x115404e4099874e 0x28e02f8374813b 0x29e0e789f705b5 0x77c0ba806d10e9)) (q (w 0x7a4075406d8256 0xfd411087b70766 0xe7c4d586d711e6 0x43a05dc359074a) (w 0x1a2200ac0150246 0x144c1358015009e 0xa8400380f70322 0xb40f98075113a))))) (q (q (q (q (w 0xd641d2839f0746 0xe842c984af010e 0x22e42c48129005e 0x81c2708901000a) (w 0x1405d812a800b 0x12bc0268019027e 0xd641d08593005e 0x1554104400581fe)) (q (w 0x302002c005027e 0x2c42fc404f874e 0xbc4c740878c1e 0xd0c49181ec8163) (w 0xaa40d940bb8742 0x6c44ae80c19262 0x1a408483a10792 0xbc2c5817b1296))) (q (q (w 0x162c258827a819f 0x33c19b806f005e 0x1bc0bd83c480df 0xbc2c581090742) (w 0x46439f83ac80df 0xd341e483c50362 0x1bc03380cf8742 0xd4c009406f8212)) (q (w 0x81c4c740138742 0x41404a80130022 0x4608483a1012a 0xd9a009c8211385) (w 0x4241d08101016e 0x46008809500de 0x16442ca83790b2d 0x8542c4848d0b1a)))) (q (q (q (w 0x41400080390086 0x1bc08483a1008a 0x56c0548011012a 0xe84149834100be) (w 0xe840808013012a 0x21b2008c0950212 0x4241d083cb051e 0x4e008806f0542)) (q (w 0xe6008806f0541 0x44037801301cd 0x4403782a1069a 0x39c1a687ca8027) (w 0x1bc08483a10542 0x4600982a50022 0xe4044834d0149 0xf12008c0110212))) (q (q (w 0xe841c58109069a 0x39a009c06f0542 0x4c073403980de 0xe84080401380de) (w 0xe2c01b83c48087 0x1160378366806f 0x2141d08097006e 0x4406381090086)) (q (w 0x4240c940138026 0x21b201bc0110016 0x22641e2800103a6 0xd9a021c3a10e52) (w 0x1bc1ce8319053a 0xfc25480008113 0x64c008859d0016 0x1bc2c740958212)))))) (q (q (q (q (q (w 0xf2c04a8088814b 0x1241d0872908d6 0xd405d40498212 0xf2c005834d016a) (w 0x4408483950326 0x404013872e806b 0x114042829d0ab2 0x22608483a1004f)) (q (w 0xd604480350091 0x44c1d082150a8d 0x12406080948093 0x2d401f880f0042) (w 0xd408483a1006e 0x4c08483a1004e 0xd60d780da804f 0xf12018c07f0061))) (q (q (w 0x4c08484b10002 0x9c1d082a1069a 0x6e42c3403780de 0x165c2c682d50a7a) (w 0xa2417a80f1000e 0x162c045833f067a 0xc41ab88ef006e 0x39c2ca8591069a)) (q (w 0x4c03783a10542 0xc64a582e3004e 0x39a01bc3a102a9 0x4241e5800100fa) (w 0xc4013801300de 0xe8434340139296 0xa841a680128063 0x10a009c06f004e)))) (q (q (q (w 0xf243a28039063e 0x4241d0803d069a 0x122013c0a50026 0x264c258803704f6) (w 0x21402281030042 0x32408080970b16 0x9c08483a10026 0x42444780110016)) (q (w 0xbc2010c013004e 0xa8c00540398086 0x4c013888f0042 0xcf2008c0110212) (w 0x902009c305011e 0x861a281870506 0x132013c3a10b25 0x1b2002c005003e))) (q (q (w 0x29a00fc0190742 0xf607981ab0656 0xcc1ea8185105d 0x3ec329852b01e6) (w 0x8d41f0403f80f2 0x14ac01f85ff0c6e 0x3fc03c80fb0ca6 0x3dc28981cb007a)) (q (w 0xb41d18007003e 0x14013855506b2 0xe7c2aa83590032 0x161c01384b30b16) (w 0x161d282a1074a 0x1200cc3a100a5 0x162c183a100a6 0x26ba00fc1fb0b25))))) (q (q (q (q (w 0xd7c1e58391072a 0x13408d801b06b2 0x1600c80050aaa 0x1d427240198eb2) (w 0x1a640d280468037 0x6e00d865909f6 0x1912013c0190b31 0x1447c402d8022)) (q (w 0x14411403f8b12 0x6c159859e8087 0x1842e1401b8b1a 0x8cc4fe82e30b5e) (w 0x20bc4ac8267042e 0xec33689670c82 0x6c2c4836f035e 0x13f432986e70a56))) (q (q (w 0x7cc4ae8007004e 0x76c32c401b8b1a 0x16442c6801b0862 0x163c4a5898f0b2a) (w 0x11600886708037 0x2f418e401b8036 0x2641024047800a 0xe1c39082408093)) (q (w 0x5b4024404d870a 0xad402380d30ea6 0x1402f87d5009a 0x6c4ae80430ce2) (w 0xd5a00dc98f01e6 0x142714047800a 0xffc1a784c68093 0x1b60e8821e80c3)))) (q (q (q (w 0xa04141834f0481 0xa1c0a8805880df 0x2c09f80df1002 0x9d415782b901c6) (w 0x36417c822d0446 0xc641ce40598896 0xcf41e287450072 0x1e600280750476)) (q (w 0x96408e82ab0071 0xd2c10f800500f2 0xcec0b2809a8073 0x167a03cc005067e) (w 0x16142ca85970082 0x4196821f000e 0x19c25985930696 0x16f2020c0050162))) (q (q (w 0x1874313861f015e 0xcb410f80070082 0x1b3c34c834b0002 0x164c01c84fb0af6) (w 0x1405880670966 0x18243dc85b88083 0x1042ff85fb0c02 0x87c19684fb0d9e)) (q (w 0x164c1a580010072 0x19c00380b10966 0xe6017858b000a 0x8602f818f0041) (w 0xe4058802f1336 0xe6017858b0962 0x10600282550679 0x14a01cc94b0071)))))))) (q (q (q (q (q (q (q (w 0x26fa01cc0390022 0x19e2c580538022 0x91a01cc0390b0d 0x1419f4085800a) (w 0x23e00283c88113 0x41204ac0050785 0x1419e4099800a 0x29600281008137)) (q (w 0xdea053c0050205 0x143b440a9800a 0x2c60028744815f 0x7b205dc005032d) (w 0x1441240bd800a 0x31e002886e8183 0x148a064c005020d 0x1411540d3800a))) (q (q (w 0x36600282b481af 0x8da06ec0050561 0x1419640df800a 0x3a6002826e81c7) (w 0x16a075c00504d9 0x14051405b800a 0x1600280128147 0x4e1a5800100d1)) (q (w 0x190c2e185510c69 0x12e0cc804a80d3 0x1f02076c94d0b11 0x66437b40ef8332) (w 0x3ce0cc856281e3 0x26fa07bc0110b25 0x264c07ec4b10042 0x12c400989be8203)))) (q (q (q (w 0x264c4a580390202 0x6c2c340398216 0xe42c7401b8072 0x109411f81448203) (w 0xce40a081ba8207 0x22742cf83e70626 0x10c01f80390236 0x41a58265043e)) (q (w 0x12c42c680211296 0x41625985931326 0x21c30588ab01bd 0xe430885d10c1e) (w 0x194c2958178810f 0x82c10f80e502c6 0x844a5834b010e 0xfc4c984b10b1a))) (q (q (w 0x164c08285830086 0xd42f040e58966 0x21c07285db0bb2 0x844a5834b043e) (w 0x12c44c984b30b26 0xd6021803f0b1a 0x2c649880b105e5 0x36c37881bf0c69)) (q (w 0xfcc25f84830b3e 0x9c429786e7013a 0xa5c189820b0b32 0xb8c2c18115091a) (w 0x43c8834704ca 0x164c10f80211296 0xd4259899302fa 0x12c40218039007e))))) (q (q (q (q (w 0xd603180530b1a 0x19dc1b840538b16 0x78c081406381f6 0x77414c827e813b) (w 0x57413e838106fe 0x170c21287190142 0x36e0d785cb0b82 0x219426782f70385)) (q (w 0x1a631a8069037e 0x39602980ed0ce1 0x1964a580650bf5 0x267c03280510d05) (w 0x1464a580390bf6 0x4b429084bb0401 0x6bc4b381dd0a56 0xac02540fb82ba))) (q (q (w 0x2e43bc80f50da6 0x6a015c1150716 0x267407d40b981ca 0x45404640e58b2e) (w 0x10c338808d81ca 0x2e402981010b1a 0x37a00dc5990036 0x274c2ff86010a02)) (q (w 0x13a05cc94b0b9e 0x2c401b404f80fa 0x13c00540378696 0x164c1a580c10122) (w 0x2692027c01b095e 0x27d405d40918aca 0x252c44e84af0b26 0x19e402785968177)))) (q (q (q (w 0x24432e853b0176 0x48403e80af0262 0x123444e858d006e 0x12bc2c9834b0062) (w 0x14c00d894b0072 0x19402b4031807e 0x2442c085870006 0x1e441e781af05c6)) (q (w 0x1c000850f010e 0x8428284b5043e 0x252c01a83290696 0xc401f801b096e) (w 0xde02c80068007 0xe4118821d052d 0x161c19789cc809f 0x244329865d0a76))) (q (q (w 0xe424680030b26 0xc401b894b113a 0x15e01f801b00a6 0xe2c39a83610241) (w 0x15c171808f012a 0x160a02bc01b0072 0x8742cf40599316 0x14ac1f0882f0462)) (q (w 0x7142c680590ca6 0xd7c39a858700b3 0x1234080805706b6 0xc400185930072) (w 0x15e00d803f00a6 0x22ac30780bf0c21 0xd401c85f90ba2 0x1a9402740659296)))))) (q (q (q (q (q (w 0x165a027c039052e 0x6bc02880b90302 0x252c10f819100ca 0x14c0188037006a) (w 0x14602b803f0036 0xd8408d886d04c9 0x16341eb806280fb 0x18e4a5889d035e)) (q (w 0x1f403180150ba5 0xd410f819100a2 0x1940d780030b26 0x6c029803700ae) (w 0x252c01f889d0062 0x18c352803c802b 0xd7c2c381c500b2 0x6bc44e801506b6))) (q (q (w 0x164c01b805700ca 0xfc02980310006 0xe2cc801b1296 0x164c00180ed00a5) (w 0x32c0204015895e 0x1402980970016 0x12bc2c9834b09e6 0x322002c0030036)) (q (w 0x3ac004806b0096 0x14029809700ba 0x164c1a584f3002a 0xc00d894b095e) (w 0x163407d8596800b 0x2602980370202 0xfc13b821f052e 0xe400280030036)))) (q (q (q (w 0xd6c0278008802b 0x6c13b803f002a 0x21b2004c0050006 0x45406982651262) (w 0x164a00ac01b0006 0x3ec04680db00d2 0x15ec373858d0b3e 0x14b429785210d2a)) (q (w 0x5414b89670a56 0x12dc01a821f0202 0x6c01f80530072 0xc0028009000e) (w 0xf8c4298a0c802b 0x12435281e5043a 0x35a018c249021a 0x21b403880e9016a))) (q (q (w 0x36a01bc053022a 0x16342cf80fb00d2 0x148434a857b0dce 0x259c295852d0a5e) (w 0x4040188037052e 0xd541ad835f0b26 0xfc02980150696 0xe40028009000e)) (q (w 0xc00d84b7006a 0x1602280038b32 0xa84069835f0161 0x4244a5803901ce) (w 0x262003c003000a 0x2d400580931202 0xbcc43682cd017a 0x23bc05981e11262))))) (q (q (q (q (w 0x14003894b01a6 0xc08480350b16 0x1400381e106ce 0xe00181090072) (w 0xa002c19b05dd 0x1e10c80038032 0xa004c24d0005 0x30c001401581a2)) (q (w 0xc606680028037 0xa01ac0b70005 0x5a40014037818a 0xf603d80028073) (w 0xa020c1730005 0x8240014045907a 0x1461068002809f 0xa029c8170005))) (q (q (w 0x260c00140578e02 0x18e06a800280b3 0xa032c0dd0005 0x914001406981e2) (w 0x1c6079800280d7 0xca03dc25b0005 0xa40014033800e 0x1f612e80028053)) (q (w 0xa043c76d0005 0x52c00140238046 0x2461178002811b 0x582049c8ad0005) (w 0xa8c0014007800e 0x2661398002812b 0xa057c2530005 0x940014017802e)))) (q (q (q (w 0x19043af864c8007 0x26004812a804b 0x9431282910c81 0x5600a800a804b) (w 0x164c35980331151 0x60c27480068067 0x1542734007828a 0x2c609b802880ab)) (q (w 0x1a059c0ff1385 0x14c411e823f028e 0x15b4344896908ae 0x1e01d81af02fe) (w 0x6bc365809d06ed 0x1140048070813b 0x19437940098046 0x172a022c73501b2))) (q (q (w 0x37c17180ad018e 0x1140e7863d05ae 0x190c005817f0a86 0x2a032c03f0076) (w 0x1cc02e4045808a 0x2c00e800700ea 0x1cdc3484007896e 0x15b40228007084a)) (q (w 0xd2c032803b02fe 0x18c060803f035e 0x1332003c34b00c2 0x9fc2ad84870e76) (w 0xb9c17283f70292 0x1094050809d0d22 0x1c31586330017 0x12bc387856d0afe))))))) (q (q (q (q (q (q (w 0x12dc01d80b3035e 0x270c02180b10012 0x5ba003c591007e 0x764e18007005e) (w 0x194c097805501f1 0x1a24295815f001a 0x8c413886f90d96 0x2409381430422)) (q (w 0x190401d81f30046 0x1932004c1af0952 0x15fc32080090016 0xec38784a90ada) (w 0x270c00e8591035e 0x16640038043007e 0xb44a580190b0e 0x294007804a800f))) (q (q (w 0x131a004c09f014e 0xf6c024400b8696 0x25c1a580890016 0x1c4e1864512ba) (w 0x83c03a807c800f 0x2e00381c5007e 0x155a006c00700d9 0x14fc000860f0262)) (q (w 0x1b1c07084fd0042 0x179c30586111156 0x1672007c007007e 0x7f42cc81ad0156) (w 0x1c01f84ad0576 0x160c00785910b16 0x161c150899b0086 0x67c096804e801f)))) (q (q (q (w 0x76003803f035e 0x2c27e8517004e 0x8e0e2803f0076 0xec27e85170039) (w 0x2e0e2803f0016 0x3c2c782a10045 0x4c42b9400f8b0e 0x421184dd0462)) (q (w 0x44086800d038e 0xfc0038599035e 0x1c940b584c4801b 0x28c10d80a9050e) (w 0xc402f817100de 0x3f42c5401d800e 0x1c02680a28047 0xb6011898e804f))) (q (q (w 0x20a2006c00d137d 0x120c2e18635037e 0xfcc2cf84bf0e3e 0x45429784ed0dce) (w 0x9940d7850705c6 0x42cc820b0f22 0x1c01f85830696 0x10c007858f001a)) (q (w 0x2404c400d805a 0x3600689be8013 0x441b380350011 0x3c01f800d0212) (w 0x264c780190b16 0x1a402080370f55 0x3601f8091012e 0x13c001813700a5))))) (q (q (q (q (w 0x32001c0070012 0x1b5a006c0070072 0x123413481dd025a 0x5640c582310056) (w 0x1c01c8093010e 0xf8c027402b807e 0x34015808d0d6e 0x3c00380030086)) (q (w 0x3ba001c0090b1e 0x1ac03d80a70316 0x1afa006c007007e 0x424021800d006a) (w 0x163c00480190006 0x162001c94b001e 0xb6414480791352 0x1e4407182e30256))) (q (q (w 0x840ef87970002 0x1c001802f0696 0x13f429f89bf007e 0x164403b803f041e) (w 0xbc2c3858b0b06 0xbc2c589930006 0x4a004c94b0006 0x26fc003894b003a)) (q (w 0x42c00489930006 0xc01780670006 0x1b840fb85308007 0x59403f809a8013) (w 0x22006c0070006 0x1c028400983f2 0x1c1af821e801f 0x123400440138006)))) (q (q (q (w 0x252c43b889d003b 0x4c2f5858f007e 0x162a009c5870b16 0x1e44002848d0012) (w 0xfc4a5889d0002 0xcc011858f000e 0x9a000c0130046 0xd34042800d002a)) (q (w 0x1600085eb0006 0x268c2c580470039 0x26ec2fb86af1332 0xfc4a5889d0afa) (w 0x400980430006 0x19c2c3858f000a 0xa44b180488003 0x19ca002c00306be))) (q (q (w 0x4002801f0016 0x24045807c8013 0x2600380010006 0x2e00d805700f5) (w 0x6bc012855f0339 0x2c00f86730956 0x2bc00b800f02b2 0x42400880f701ce)) (q (w 0xb4c00180190012 0xfc01d8043000a 0x161c0038001038a 0x1604a80808003) (w 0x45c04781b11335 0x4001835f068e 0xf4002898f000e 0x160018001022e)))))) (q (w 0x4002808300f9 0x17aa000c003000e 0x1c067801900b6 0x4001811f005e) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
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
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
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
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h8 h59 h72 h92 h95 h112 h115 h125 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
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
  have u17 := (R (R Z3898 u8 8) u72 72)
  have u81 := (R (R Z3899 u8 8) u72 72)
  have u33 := (R (R Z3904 u8 8) u72 72)
  have u97 := (R (R Z3905 u8 8) u72 72)
  have u50 := (R (R Z3910 u8 8) u72 72)
  have u114 := (R (R Z3911 u8 8) u72 72)
  have good : Claims4 f s2573931 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z1389 u92 92) u95 95) u123 123),(R u115 Z2682 115),Z4060⟩,⟨Z543,(R u98 Z1735 98),(R (R Z2964 u123 123) u125 125),Z543⟩,⟨(R Z773 u95 95),Z2100,Z3467,(R Z773 u95 95)⟩,⟨(R u18 Z1082 18),Z2337,Z3881,(R u18 Z1082 18)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z1473 u31 31) u61 61),(R Z2752 u125 125),Z4110⟩,⟨Z598,(R u98 Z1836 98),(R Z3013 u114 114),Z598⟩,⟨(R Z824 u72 72),(R u98 Z2157 98),Z3589,(R Z824 u72 72)⟩,⟨(R (R Z1155 u31 31) u55 55),(R u127 (R u112 Z2414 112) 127),Z3918,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨Z342,Z1516,(R Z2804 u114 114),Z4160⟩,⟨Z653,(R u98 Z1932 98),(R (R (R Z3119 u92 92) u123 123) u128 128),Z653⟩,⟨(R Z964 u81 81),(R Z2222 u123 123),Z3686,(R Z964 u81 81)⟩,⟨Z1235,(R u112 Z2474 112),Z3951,Z1235⟩⟩,⟨⟨(R u65 Z441 65),Z1546,Z2898,(R u65 Z441 65)⟩,⟨Z701,Z1997,(R u127 Z3260 127),Z701⟩,⟨(R Z1048 u17 17),Z2269,Z3806,(R Z1048 u17 17)⟩,⟨(R u18 Z1297 18),(R u115 Z2632 115),Z3980,(R u18 Z1297 18)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z1393 u95 95) u123 123),(R Z2699 u114 114),Z4064⟩,⟨Z547,Z1746,Z2977,Z547⟩,⟨Z777,Z2109,Z3496,Z777⟩,⟨(R u82 Z1103 82),(R u112 Z2358 112),(R (R Z3900 u8 8) u72 72),(R u82 Z1103 82)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1495 u95 95) u125 125),Z2768,Z4114⟩,⟨Z618,Z1852,(R u63 (R u59 Z3019 59) 63),Z618⟩,⟨(R u82 Z910 82),Z2170,Z3613,(R u82 Z910 82)⟩,⟨(R Z1180 u95 95),(R u127 Z2422 127),Z3925,(R Z1180 u95 95)⟩⟩,⟨⟨(R Z348 u72 72),Z1530,(R u127 Z2840 127),Z4164⟩,⟨Z658,(R u98 Z1942 98),Z3177,Z658⟩,⟨(R u18 Z974 18),(R u112 Z2254 112),Z3735,(R u18 Z974 18)⟩,⟨Z1265,(R (R u112 Z2486 112) u128 128),Z3959,Z1265⟩⟩,⟨⟨(R u65 Z449 65),Z1552,(R Z2907 u128 128),(R u65 Z449 65)⟩,⟨Z719,(R u112 Z2039 112),Z3327,Z719⟩,⟨Z1057,(R (R Z2300 u47 47) u61 61),Z3829,Z1057⟩,⟨(R u82 Z1322 82),(R (R u115 Z2641 115) u123 123),Z4038,(R u82 Z1322 82)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1406,(R (R Z2724 u55 55) u61 61),Z4074⟩,⟨Z554,(R u115 Z1789 115),Z2994,Z554⟩,⟨Z789,Z2117,Z3525,Z789⟩,⟨(R u82 Z1115 82),(R u112 Z2368 112),(R (R Z3906 u8 8) u72 72),(R u82 Z1115 82)⟩⟩,⟨⟨(R u65 Z239 65),Z1500,Z2787,Z4122⟩,⟨Z634,Z1887,(R u63 (R u59 Z3031 59) 63),Z634⟩,⟨Z948,Z2197,Z3618,Z948⟩,⟨Z1200,(R u127 Z2428 127),Z3936,Z1200⟩⟩,⟨⟨Z406,Z1535,(R u127 (R u115 Z2849 115) 127),Z406⟩,⟨Z664,(R u98 Z1950 98),(R (R Z3201 u61 61) u64 64),Z664⟩,⟨(R u82 Z999 82),Z2258,Z3756,(R u82 Z999 82)⟩,⟨Z1274,(R u115 Z2525 115),Z3966,Z1274⟩⟩,⟨⟨(R Z509 u66 66),(R (R Z1630 u31 31) u64 64),(R u59 Z2916 59),(R Z509 u66 66)⟩,⟨Z723,(R u112 Z2054 112),Z3339,Z723⟩,⟨Z1064,Z2315,Z3852,Z1064⟩,⟨(R u82 Z1334 82),(R (R u115 Z2646 115) u123 123),Z4046,(R u82 Z1334 82)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z1447,Z2739,Z4078⟩,⟨Z558,(R u34 Z1811 34),Z3001,Z558⟩,⟨(R u112 Z813 112),(R u98 Z2148 98),Z3542,(R u112 Z813 112)⟩,⟨Z1129,Z2374,(R (R Z3914 u8 8) u72 72),Z1129⟩⟩,⟨⟨Z300,Z1509,Z2794,Z4130⟩,⟨Z648,Z1898,(R u59 Z3075 59),Z648⟩,⟨(R u115 Z953 115),Z2211,Z3641,(R u115 Z953 115)⟩,⟨Z1223,(R u112 Z2466 112),Z3945,Z1223⟩⟩,⟨⟨(R u1 Z426 1),Z1540,(R (R Z2880 u55 55) u64 64),(R u1 Z426 1)⟩,⟨Z670,(R (R Z1983 u47 47) u55 55),(R (R Z3224 u125 125) u128 128),Z670⟩,⟨Z1023,Z2265,Z3799,Z1023⟩,⟨(R Z1286 u81 81),(R u115 Z2624 115),Z3976,(R Z1286 u81 81)⟩⟩,⟨⟨Z519,(R (R (R Z1655 u92 92) u95 95) u128 128),Z2958,Z519⟩,⟨(R (R Z748 u31 31) u47 47),(R Z2088 u33 33),Z3460,(R (R Z748 u31 31) u47 47)⟩,⟨(R Z1072 u81 81),(R Z2327 u125 125),Z3873,(R Z1072 u81 81)⟩,⟨(R u59 Z1351 59),(R u115 Z2678 115),Z4050,(R u59 Z1351 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R Z1390 u92 92) u95 95) u123 123),Z2690,Z4061⟩,⟨Z544,(R u98 Z1736 98),Z2965,Z544⟩,⟨(R Z774 u95 95),Z2102,Z3488,(R Z774 u95 95)⟩,⟨(R u18 Z1083 18),Z2339,(R (R Z3895 u8 8) u72 72),(R u18 Z1083 18)⟩⟩,⟨⟨(R u65 Z226 65),Z1478,Z2753,Z4111⟩,⟨(R Z614 u92 92),(R u98 Z1837 98),(R Z3015 u114 114),(R Z614 u92 92)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z2158 98),Z3591,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1156,(R u127 (R u112 Z2416 112) 127),Z3919,Z1156⟩⟩,⟨⟨Z343,Z1527,(R Z2805 u114 114),Z4161⟩,⟨Z654,(R u98 Z1936 98),(R (R (R Z3120 u92 92) u123 123) u128 128),Z654⟩,⟨Z970,(R u112 Z2250 112),Z3688,Z970⟩,⟨(R Z1259 u17 17),(R (R u112 Z2482 112) u128 128),Z3956,(R Z1259 u17 17)⟩⟩,⟨⟨(R u65 Z443 65),Z1547,Z2901,(R u65 Z443 65)⟩,⟨Z713,Z2011,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z713⟩,⟨Z1051,Z2276,Z3823,Z1051⟩,⟨(R u18 Z1299 18),(R u115 Z2633 115),Z4032,(R u18 Z1299 18)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1400,Z2710,Z4067⟩,⟨Z548,(R u115 Z1778 115),Z2978,Z548⟩,⟨Z778,(R Z2112 u97 97),Z3500,Z778⟩,⟨(R u82 Z1107 82),(R u112 Z2359 112),(R (R Z3901 u8 8) u72 72),(R u82 Z1107 82)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1496 u95 95) u125 125),Z2781,Z4119⟩,⟨Z621,Z1866,(R u63 (R u59 Z3024 59) 63),Z621⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u59 Z2184 59),Z3614,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R Z1181 u95 95),(R u127 Z2424 127),Z3928,(R Z1181 u95 95)⟩⟩,⟨⟨(R Z349 u72 72),Z1532,(R u127 (R u115 Z2843 115) 127),Z4165⟩,⟨Z659,(R u98 Z1943 98),(R (R Z3198 u61 61) u64 64),Z659⟩,⟨(R u18 Z981 18),(R u112 Z2255 112),Z3738,(R u18 Z981 18)⟩,⟨Z1268,(R (R u112 Z2487 112) u128 128),Z3960,Z1268⟩⟩,⟨⟨(R u65 Z450 65),Z1606,(R Z2909 u128 128),(R u65 Z450 65)⟩,⟨Z720,(R u112 Z2042 112),Z3328,Z720⟩,⟨Z1058,(R (R Z2302 u47 47) u61 61),Z3830,Z1058⟩,⟨(R u82 Z1323 82),(R (R u115 Z2642 115) u123 123),Z4039,(R u82 Z1323 82)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1411,(R (R Z2726 u55 55) u61 61),Z4075⟩,⟨Z555,(R u115 Z1792 115),Z2995,Z555⟩,⟨Z804,(R u34 Z2125 34),Z3536,Z804⟩,⟨(R u82 Z1119 82),(R u112 Z2369 112),(R (R Z3907 u8 8) u72 72),(R u82 Z1119 82)⟩⟩,⟨⟨Z244,Z1503,Z2788,Z4123⟩,⟨Z645,Z1888,(R u63 (R u59 Z3037 59) 63),Z645⟩,⟨(R u115 Z950 115),Z2198,Z3619,(R u115 Z950 115)⟩,⟨Z1210,(R u112 Z2462 112),Z3938,Z1210⟩⟩,⟨⟨(R u1 Z414 1),Z1536,(R u127 (R u115 Z2850 115) 127),(R u1 Z414 1)⟩,⟨Z665,Z1958,Z3220,Z665⟩,⟨(R u82 Z1000 82),Z2259,Z3763,(R u82 Z1000 82)⟩,⟨Z1277,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3969,Z1277⟩⟩,⟨⟨(R Z510 u66 66),(R (R Z1631 u31 31) u64 64),Z2946,(R Z510 u66 66)⟩,⟨Z724,(R Z2060 u72 72),Z3341,Z724⟩,⟨Z1065,(R Z2323 u125 125),Z3857,Z1065⟩,⟨Z1341,Z2647,Z4047,Z1341⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u72 72),(R (R Z1469 u31 31) u61 61),(R Z2747 u125 125),Z4103⟩,⟨Z559,(R u98 Z1826 98),Z3003,Z559⟩,⟨(R u112 Z816 112),(R u98 Z2151 98),Z3543,(R u112 Z816 112)⟩,⟨(R (R Z1151 u31 31) u55 55),Z2375,(R (R Z3915 u8 8) u72 72),(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨Z320,Z1510,Z2795,Z4131⟩,⟨Z650,(R Z1899 u97 97),(R u59 Z3080 59),Z650⟩,⟨(R u115 Z961 115),(R Z2217 u123 123),Z3680,(R u115 Z961 115)⟩,⟨Z1226,(R u112 Z2468 112),Z3946,Z1226⟩⟩,⟨⟨(R u65 Z434 65),Z1541,(R (R Z2881 u55 55) u64 64),(R u65 Z434 65)⟩,⟨Z671,(R (R Z1984 u47 47) u55 55),(R (R Z3225 u125 125) u128 128),Z671⟩,⟨Z1032,(R u112 Z2266 112),Z3800,Z1032⟩,⟨Z1288,(R u115 Z2626 115),Z3977,Z1288⟩⟩,⟨⟨Z539,(R (R Z1656 u95 95) u128 128),(R (R Z2959 u123 123) u125 125),Z539⟩,⟨(R (R Z749 u31 31) u47 47),Z2091,Z3462,(R (R Z749 u31 31) u47 47)⟩,⟨(R Z1074 u81 81),(R Z2328 u125 125),Z3874,(R Z1074 u81 81)⟩,⟨(R u59 Z1356 59),(R u115 Z2679 115),Z4053,(R u59 Z1356 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z1391 u92 92) u123 123),Z2691,Z4062⟩,⟨Z545,(R u98 Z1739 98),Z2966,Z545⟩,⟨(R Z775 u95 95),Z2103,Z3489,(R Z775 u95 95)⟩,⟨(R u18 Z1087 18),(R u112 Z2356 112),(R (R Z3896 u8 8) u72 72),(R u18 Z1087 18)⟩⟩,⟨⟨(R u65 Z227 65),Z1479,Z2755,Z4112⟩,⟨(R Z616 u92 92),(R u98 Z1838 98),(R Z3016 u114 114),(R Z616 u92 92)⟩,⟨(R u82 Z906 82),(R u98 Z2160 98),Z3595,(R u82 Z906 82)⟩,⟨(R Z1177 u95 95),(R u127 (R u112 Z2418 112) 127),Z3923,(R Z1177 u95 95)⟩⟩,⟨⟨Z344,Z1528,(R u127 Z2834 127),Z4162⟩,⟨Z656,(R u98 Z1937 98),(R (R Z3121 u92 92) u123 123),Z656⟩,⟨(R u18 Z971 18),Z2252,Z3703,(R u18 Z971 18)⟩,⟨Z1262,(R (R u112 Z2484 112) u128 128),Z3957,Z1262⟩⟩,⟨⟨(R u65 Z446 65),Z1548,Z2904,(R u65 Z446 65)⟩,⟨Z716,Z2014,Z3317,Z716⟩,⟨Z1052,(R (R Z2297 u47 47) u61 61),Z3826,Z1052⟩,⟨(R u18 Z1303 18),(R u115 Z2636 115),Z4034,(R u18 Z1303 18)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1401,(R (R Z2721 u55 55) u61 61),Z4068⟩,⟨Z550,(R u115 Z1780 115),(R Z2989 u50 50),Z550⟩,⟨Z780,(R Z2114 u97 97),Z3505,Z780⟩,⟨(R u82 Z1109 82),Z2363,(R (R Z3902 u8 8) u72 72),(R u82 Z1109 82)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1497 u95 95) u125 125),Z2782,Z4120⟩,⟨Z622,Z1881,(R u63 (R u59 Z3025 59) 63),Z622⟩,⟨Z917,(R u59 Z2186 59),Z3615,Z917⟩,⟨Z1182,(R u127 Z2425 127),Z3930,Z1182⟩⟩,⟨⟨(R Z350 u72 72),Z1533,(R u127 Z2846 127),Z4167⟩,⟨Z660,(R u98 Z1944 98),(R (R Z3199 u61 61) u64 64),Z660⟩,⟨(R u18 Z985 18),(R u112 Z2256 112),Z3739,(R u18 Z985 18)⟩,⟨Z1271,Z2488,Z3964,Z1271⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z1628 u31 31) u64 64),(R Z2910 u128 128),(R u65 Z452 65)⟩,⟨Z721,(R u112 Z2045 112),Z3335,Z721⟩,⟨Z1059,Z2307,Z3832,Z1059⟩,⟨(R u82 Z1331 82),(R (R u115 Z2644 115) u123 123),Z4040,(R u82 Z1331 82)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1412,Z2733,Z4076⟩,⟨Z556,(R Z1794 u97 97),Z2997,Z556⟩,⟨(R u112 Z807 112),(R u34 Z2137 34),Z3538,(R u112 Z807 112)⟩,⟨(R u82 Z1120 82),(R u112 Z2370 112),(R (R Z3908 u8 8) u72 72),(R u82 Z1120 82)⟩⟩,⟨⟨Z282,Z1504,Z2789,Z4128⟩,⟨Z646,Z1893,(R u59 (R Z3042 u51 51) 59),Z646⟩,⟨Z951,Z2200,Z3620,Z951⟩,⟨Z1213,(R u112 Z2463 112),Z3940,Z1213⟩⟩,⟨⟨(R u1 Z417 1),Z1538,Z2859,(R u1 Z417 1)⟩,⟨Z666,(R (R Z1979 u47 47) u55 55),Z3221,Z666⟩,⟨(R u82 Z1009 82),(R u112 Z2261 112),Z3767,(R u82 Z1009 82)⟩,⟨Z1280,(R u115 Z2621 115),Z3970,Z1280⟩⟩,⟨⟨Z512,Z1646,Z2947,Z512⟩,⟨(R Z746 u47 47),Z2064,Z3451,(R Z746 u47 47)⟩,⟨Z1069,(R Z2325 u125 125),Z3866,Z1069⟩,⟨(R u59 Z1345 59),Z2665,Z4048,(R u59 Z1345 59)⟩⟩⟩,⟨⟨⟨Z194,(R (R Z1470 u31 31) u61 61),(R Z2748 u125 125),Z4104⟩,⟨Z560,(R u98 Z1827 98),Z3004,Z560⟩,⟨(R u112 Z819 112),(R u98 Z2152 98),Z3553,(R u112 Z819 112)⟩,⟨(R (R Z1153 u31 31) u55 55),Z2380,(R (R Z3916 u8 8) u72 72),(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨Z340,Z1513,Z2799,Z4132⟩,⟨Z651,(R Z1900 u97 97),Z3111,Z651⟩,⟨(R u115 Z962 115),(R Z2219 u123 123),Z3682,(R u115 Z962 115)⟩,⟨(R Z1231 u72 72),(R u112 Z2470 112),Z3949,(R Z1231 u72 72)⟩⟩,⟨⟨(R u65 Z437 65),Z1542,(R (R Z2883 u55 55) u64 64),(R u65 Z437 65)⟩,⟨Z694,Z1985,(R (R Z3226 u125 125) u128 128),Z694⟩,⟨Z1038,(R u112 Z2267 112),Z3801,Z1038⟩,⟨(R u18 Z1293 18),(R u115 Z2627 115),Z3978,(R u18 Z1293 18)⟩⟩,⟨⟨Z541,(R (R (R Z1657 u92 92) u95 95) u128 128),(R (R Z2960 u123 123) u125 125),Z541⟩,⟨(R (R Z750 u31 31) u47 47),Z2093,Z3464,(R (R Z750 u31 31) u47 47)⟩,⟨(R u18 Z1077 18),Z2329,Z3875,(R u18 Z1077 18)⟩,⟨(R u59 Z1361 59),(R u115 Z2680 115),Z4054,(R u59 Z1361 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z1392 u92 92) u95 95) u123 123),Z2692,Z4063⟩,⟨Z546,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2971,Z546⟩,⟨(R Z776 u95 95),Z2106,Z3493,(R Z776 u95 95)⟩,⟨(R u18 Z1095 18),(R u112 Z2357 112),(R (R Z3897 u8 8) u72 72),(R u18 Z1095 18)⟩⟩,⟨⟨(R u65 Z231 65),Z1481,Z2767,Z4113⟩,⟨(R Z617 u92 92),(R u98 Z1839 98),(R Z3017 u114 114),(R Z617 u92 92)⟩,⟨(R u82 Z907 82),(R u98 Z2163 98),Z3596,(R u82 Z907 82)⟩,⟨(R Z1179 u95 95),(R u127 Z2420 127),Z3924,(R Z1179 u95 95)⟩⟩,⟨⟨(R Z347 u72 72),Z1529,(R u127 (R u115 Z2837 115) 127),Z4163⟩,⟨Z657,(R u98 Z1938 98),(R (R (R Z3122 u92 92) u123 123) u128 128),Z657⟩,⟨(R u18 Z972 18),Z2253,Z3733,(R u18 Z972 18)⟩,⟨Z1264,(R (R u112 Z2485 112) u128 128),Z3958,Z1264⟩⟩,⟨⟨(R u65 Z447 65),Z1551,(R Z2906 u128 128),(R u65 Z447 65)⟩,⟨Z717,Z2017,Z3325,Z717⟩,⟨Z1053,(R (R Z2299 u47 47) u61 61),Z3827,Z1053⟩,⟨(R u82 Z1319 82),(R u115 Z2639 115),Z4035,(R u82 Z1319 82)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1404,(R (R Z2722 u55 55) u61 61),Z4069⟩,⟨Z551,Z1781,Z2992,Z551⟩,⟨Z783,(R Z2115 u97 97),Z3517,Z783⟩,⟨(R u82 Z1113 82),(R u112 Z2367 112),(R (R Z3903 u8 8) u72 72),(R u82 Z1113 82)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1499 u95 95) u125 125),Z2783,Z4121⟩,⟨Z628,Z1886,(R u63 (R u59 Z3030 59) 63),Z628⟩,⟨(R (R Z941 u17 17) u51 51),(R u59 Z2190 59),Z3617,(R (R Z941 u17 17) u51 51)⟩,⟨Z1191,(R u127 Z2427 127),Z3935,Z1191⟩⟩,⟨⟨(R Z351 u72 72),Z1534,(R u127 Z2847 127),(R Z351 u72 72)⟩,⟨Z663,(R u98 Z1948 98),(R (R Z3200 u61 61) u64 64),Z663⟩,⟨(R u82 Z997 82),Z2257,Z3741,(R u82 Z997 82)⟩,⟨Z1273,(R (R (R (R Z2512 u17 17) u33 33) u50 50) u51 51),Z3965,Z1273⟩⟩,⟨⟨Z486,(R (R Z1629 u31 31) u64 64),Z2912,Z486⟩,⟨Z722,(R u112 Z2051 112),Z3337,Z722⟩,⟨Z1063,Z2309,Z3849,Z1063⟩,⟨(R u82 Z1332 82),(R (R u115 Z2645 115) u123 123),Z4045,(R u82 Z1332 82)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1413,Z2736,Z4077⟩,⟨Z557,Z1799,Z2998,Z557⟩,⟨(R u112 Z810 112),(R u98 Z2145 98),Z3540,(R u112 Z810 112)⟩,⟨Z1126,(R u112 Z2371 112),(R (R Z3913 u8 8) u72 72),Z1126⟩⟩,⟨⟨(R (R Z296 u66 66) u72 72),Z1507,Z2793,Z4129⟩,⟨Z647,Z1894,Z3071,Z647⟩,⟨(R u115 Z952 115),Z2205,Z3639,(R u115 Z952 115)⟩,⟨Z1215,(R u112 Z2465 112),Z3944,Z1215⟩⟩,⟨⟨(R u1 Z420 1),Z1539,Z2875,(R u1 Z420 1)⟩,⟨Z669,(R (R Z1982 u47 47) u55 55),Z3222,Z669⟩,⟨(R u82 Z1012 82),(R u112 Z2262 112),Z3774,(R u82 Z1012 82)⟩,⟨(R Z1282 u81 81),(R u115 Z2623 115),Z3971,(R Z1282 u81 81)⟩⟩,⟨⟨Z518,(R (R (R Z1654 u92 92) u95 95) u128 128),Z2948,Z518⟩,⟨(R (R Z747 u31 31) u47 47),Z2065,Z3458,(R (R Z747 u31 31) u47 47)⟩,⟨(R Z1070 u81 81),(R Z2326 u125 125),Z3868,(R Z1070 u81 81)⟩,⟨(R u59 Z1350 59),(R (R Z2671 u50 50) u51 51),Z4049,(R u59 Z1350 59)⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R Z1471 u31 31) u61 61),(R Z2750 u125 125),Z4109⟩,⟨Z562,(R u98 Z1828 98),Z3007,Z562⟩,⟨(R u112 Z822 112),(R u98 Z2154 98),Z3561,(R u112 Z822 112)⟩,⟨(R (R Z1154 u31 31) u55 55),(R u127 (R u112 Z2411 112) 127),(R (R Z3917 u8 8) u72 72),(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨Z341,Z1515,(R Z2802 u114 114),Z4158⟩,⟨Z652,(R Z1901 u97 97),(R (R Z3118 u123 123) u128 128),Z652⟩,⟨(R u115 Z963 115),(R Z2221 u123 123),Z3684,(R u115 Z963 115)⟩,⟨(R Z1234 u72 72),(R u112 Z2472 112),Z3950,(R Z1234 u72 72)⟩⟩,⟨⟨(R u65 Z440 65),Z1545,(R (R Z2884 u55 55) u64 64),(R u65 Z440 65)⟩,⟨Z695,Z1990,(R (R Z3227 u125 125) u128 128),Z695⟩,⟨Z1039,(R u112 Z2268 112),Z3803,Z1039⟩,⟨(R u18 Z1296 18),(R u115 Z2630 115),Z3979,(R u18 Z1296 18)⟩⟩,⟨⟨Z542,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R Z2961 u123 123) u125 125),Z542⟩,⟨Z751,Z2096,Z3465,Z751⟩,⟨(R u18 Z1081 18),Z2335,Z3879,(R u18 Z1081 18)⟩,⟨Z1381,(R u115 Z2681 115),Z4055,Z1381⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
