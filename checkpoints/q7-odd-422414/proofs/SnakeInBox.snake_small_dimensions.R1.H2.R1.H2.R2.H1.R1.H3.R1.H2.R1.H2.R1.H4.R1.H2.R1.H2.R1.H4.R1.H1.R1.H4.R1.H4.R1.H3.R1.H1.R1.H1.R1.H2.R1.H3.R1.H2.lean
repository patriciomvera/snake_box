import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2394832 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 11879686285) (lf 4353854987594686316566) (lf 136349106503696)) (node (lf 113811198713999) (lf 12416508055) (lf 6376054815) (lf 16107462768)) (node (lf 14429642899) (lf 811075) (lf 132507057627309) (lf 14362230870)) (node (lf 35736342749201) (lf 114912858300615) (lf 1056887) (lf 35736342749201))) (node (node (lf 11208417415) (lf 96768768688270) (lf 53332287234073) (lf 136349643374616)) (node (lf 114910844559503) (lf 16711622837) (lf 15101264080) (lf 131953073193006)) (node (lf 828746454143238280) (lf 127008023109831) (lf 4722875450107926216752) (lf 16108003440)) (node (lf 1859747) (lf 62128917192777) (lf 8658034785) (lf 1859747))) (node (node (lf 11476787339) (lf 97318524493969) (lf 123709622395033) (lf 10469916700)) (node (lf 10403111059) (lf 279256166205636634) (lf 128108608413863) (lf 113262583201856)) (node (lf 10671579275) (lf 15638077641) (lf 68727597867123) (lf 16107061360)) (node (lf 15503532199) (lf 132505178546321) (lf 3195205) (lf 15503532199))) (node (node (lf 1171471) (lf 1466419) (lf 120960373571738) (lf 131951999451166)) (node (lf 1237015) (lf 4228341807) (lf 132506789404841) (lf 16643981379)) (node (lf 3468267126628559306766) (lf 6241755211) (lf 4722911483303528562776) (lf 3468267126628559306766)) (node (lf 12416524425) (lf 14832804051) (lf 3219847) (lf 12416524425)))) (node (node (node (lf 1204363) (lf 15906218125) (lf 118211661586583) (lf 10939990040)) (node (lf 96217938911367) (lf 12349489302) (lf 53332555800609) (lf 16644333688)) (node (lf 14429642887) (lf 1876169) (lf 7584211047) (lf 15369764960)) (node (lf 35736342732825) (lf 114363102478534) (lf 974959) (lf 35736342732825))) (node (node (lf 84122371432583) (lf 35737416622125) (lf 136903762043093) (lf 95667980976156)) (node (lf 936828446616682632) (lf 12416524441) (lf 860261) (lf 12885426234)) (node (lf 972878684850667656) (lf 963883583378350214) (lf 132507057660081) (lf 16644874360)) (node (lf 1482915) (lf 114912858316945) (lf 8657838145) (lf 1482915))) (node (node (lf 13624500363) (lf 132503030849681) (lf 8265118743802991411352) (lf 10940039198)) (node (lf 14161240211) (lf 68723839311931) (lf 1044962122311188646) (lf 15369502784)) (node (lf 103914386186389) (lf 15638012041) (lf 134705476960436) (lf 1015922)) (node (lf 15503515783) (lf 8855378520966094717072) (lf 3162443) (lf 15503515783))) (node (node (lf 25840603750411) (lf 12416622771) (lf 68725987057693) (lf 11678277678)) (node (lf 10256777027746147745798) (lf 4722659250934311747632) (lf 136905372803241) (lf 15369617486)) (node (lf 87421510402190) (lf 15906480331) (lf 136905641238745) (lf 87421510402190)) (node (lf 1400875) (lf 16443449557) (lf 10939924496) (lf 1400875)))) (node (node (node (lf 1105927) (lf 4058562945784431820814) (lf 118761685827734) (lf 113259898847256)) (node (lf 6420178585566483398790) (lf 1515577) (lf 4722803383716721328160) (lf 11677491246)) (node (lf 84122774184073) (lf 125358554317000) (lf 7449960527) (lf 15033319520)) (node (lf 53330676293661) (lf 113813011087502) (lf 909375) (lf 53330676293661))) (node (node (lf 900812294652502150) (lf 62125695688721) (lf 123709622509721) (lf 113260167282716)) (node (lf 936845489248239752) (lf 136902151184565) (lf 2007269) (lf 15033172026)) (node (lf 32437673615379) (lf 7047028807) (lf 132506990543024) (lf 131956831289446)) (node (lf 1482925) (lf 132506252353743) (lf 3326211) (lf 1482925))) (node (node (lf 112709673787531) (lf 106114751733905) (lf 1810643) (lf 10603749406)) (node (lf 117108257235091) (lf 68723839311901) (lf 66528037642343) (lf 12885835840)) (node (lf 846763051944411276) (lf 12175202411205714526218) (lf 7986896999) (lf 846763051944411276)) (node (lf 7046897705) (lf 14430150867) (lf 3277145) (lf 7046897705))) (node (node (lf 87420906365067) (lf 12685090997) (lf 14832803997) (lf 13825761358)) (node (lf 87421443301511) (lf 106115557171377) (lf 495455339820105802) (lf 13825359950)) (node (lf 87421510402190) (lf 14027432077) (lf 136905573990584) (lf 87421510402190)) (node (lf 96218878664843) (lf 16443416725) (lf 113259361976336) (lf 96218878664843)))) (node (node (node (lf 13355786375) (lf 97318524477583) (lf 53332287348761) (lf 126454038577176)) (node (lf 1187857) (lf 66524816023593) (lf 123709823844560) (lf 11677769774)) (node (lf 101715094446217) (lf 127007486189767) (lf 7449731119) (lf 15436914790)) (node (lf 53330676293649) (lf 62128917192783) (lf 8658067569) (lf 53330676293649))) (node (node (lf 10403029131) (lf 106114751783085) (lf 136904298930389) (lf 15369207836)) (node (lf 10134659219) (lf 136902151184537) (lf 4353927054535982596166) (lf 16107044922)) (node (lf 10671595675) (lf 14564270279) (lf 531488535422451794) (lf 16107044970)) (node (lf 1368103) (lf 123709085556881) (lf 3309861) (lf 1368103))) (node (node (lf 112710479126669) (lf 7084346957107568115856) (lf 1728715) (lf 10604027934)) (node (lf 117108525703317) (lf 103915929829532) (lf 108807456308923179341512744) (lf 15435874371)) (node (lf 8117414155484147122316) (lf 13758980235) (lf 2039929) (lf 8117414155484147122316)) (node (lf 15637749927) (lf 117661972979858) (lf 3285391) (lf 15637749927))) (node (node (lf 96216999387271) (lf 16443220149) (lf 6510338135) (lf 15435874339)) (node (lf 118207768879239) (lf 12953551024) (lf 1941613) (lf 15369683030)) (node (lf 53328528793629) (lf 8707854109071898132620) (lf 576529479565672540) (lf 53328528793629)) (node (lf 12684992683) (lf 4353854988144777773126) (lf 126453501706256) (lf 12684992683))))) (node (node (node (node (lf 1138823) (lf 15906250925) (lf 119311441748167) (lf 9664692240)) (node (lf 96217938911371) (lf 12013854871) (lf 6375989279) (lf 933923)) (node (lf 10671546503) (lf 11953940565911115726914) (lf 131957302001836) (lf 136353804124246)) (node (lf 53328528793617) (lf 114912858300559) (lf 1056879) (lf 53328528793617))) (node (node (lf 13355901063) (lf 96768768655502) (lf 66526963769369) (lf 10201563160)) (node (lf 97316510998665) (lf 12953526441) (lf 1859683) (lf 11677876270)) (node (lf 972861642219094152) (lf 118211393151111) (lf 4722875450107926020144) (lf 933989)) (node (lf 10773348927599370633250) (lf 62128917192721) (lf 8658034753) (lf 10773348927599370633250))) (node (node (lf 13624270987) (lf 132503030849705) (lf 136904298930329) (lf 136349911810076)) (node (lf 12013723795) (lf 279256166205571098) (lf 127558852821190) (lf 117660629778496)) (node (lf 711654513434574986) (lf 14027399305) (lf 68727329415253) (lf 136355548954736)) (node (lf 11745419399) (lf 132506252353681) (lf 3260741) (lf 11745419399))) (node (node (lf 25840603766799) (lf 12148170899) (lf 1810525) (lf 10604134430)) (node (lf 17044108140563) (lf 4228341791) (lf 136904835915977) (lf 1015875)) (node (lf 3468267126628559273998) (lf 7315628109) (lf 4722911483303528562744) (lf 3468267126628559273998)) (node (lf 15637881001) (lf 16443416787) (lf 83572547584016) (lf 15637881001)))) (node (node (node (lf 1335435) (lf 1433647) (lf 118761685926086) (lf 95667712540696)) (node (lf 113810124955783) (lf 101167016493206) (lf 53332555735073) (lf 1335420)) (node (lf 7895918115861830975622) (lf 1745101) (lf 7584211023) (lf 126458870415456)) (node (lf 53328528777241) (lf 936862535504150670) (lf 974943) (lf 53328528777241))) (node (node (lf 92919001391241) (lf 35737416622121) (lf 119311441764505) (lf 10469457948)) (node (lf 7674638247921714299016) (lf 16711622825) (lf 1876195) (lf 548922)) (node (lf 972878684850651272) (lf 1035941177416278150) (lf 132506789224625) (lf 1015909)) (node (lf 1417385) (lf 123709085573321) (lf 3162371) (lf 1417385))) (node (node (lf 7453250302387237781643) (lf 106114751766673) (lf 9150562459341049888920) (lf 95668115193886)) (node (lf 14161436819) (lf 68723570860061) (lf 127558852591782) (lf 126456722931776)) (node (lf 121506572230805) (lf 8560262142083443769480) (lf 8121147507) (lf 16644014200)) (node (lf 8486285992611741450374) (lf 8855446076609772716176) (lf 3342667) (lf 8486285992611741450374))) (node (node (lf 25840603750407) (lf 12685058227) (lf 15101305045) (lf 1335354)) (node (lf 87421443301523) (lf 4722659250934311747616) (lf 8855486620552901755048) (lf 126457662455886)) (node (lf 10671571094) (lf 13758980237) (lf 136904835801273) (lf 10671571094)) (node (lf 58827026571307) (lf 14564368533) (lf 95667175669776) (lf 58827026571307)))) (node (node (node (lf 2617434119) (lf 4058562945234340462606) (lf 118211594469526) (lf 117657945423896)) (node (lf 7600770206283894702214) (lf 35737953542169) (lf 4722803383716452892704) (lf 113261375242286)) (node (lf 101715094462613) (lf 1630279) (lf 7449960495) (lf 136354475212896)) (node (lf 35736342700049) (lf 1712209) (lf 778303) (lf 35736342700049))) (node (node (lf 1138699) (lf 62126769446957) (lf 136903762043081) (lf 117658213859356)) (node (lf 1812127763) (lf 136901614280857) (lf 1892455) (lf 1876026)) (node (lf 32437673615371) (lf 7047094345) (lf 132506722107568) (lf 15435972710)) (node (lf 1876141) (lf 123709085573265) (lf 3350935) (lf 1876141))) (node (node (lf 112710479093899) (lf 132504104607913) (lf 14832787611) (lf 113260301500446)) (node (lf 99516339626131) (lf 106115557138589) (lf 62129454243913) (lf 136352327729216)) (node (lf 990878240020267148) (lf 12175328511995280900106) (lf 7986896983) (lf 990878240020267148)) (node (lf 11879653543) (lf 118211795902611) (lf 3318163) (lf 11879653543))) (node (node (lf 96216999387275) (lf 12416622741) (lf 14832738461) (lf 14362632278)) (node (lf 10671562903) (lf 106115490054320) (lf 495455339820105770) (lf 136353267253326)) (node (lf 18144022470681) (lf 15906611405) (lf 1121530463204868280) (lf 18144022470681)) (node (lf 95669055742114) (lf 1761367) (lf 117657408552976) (lf 95669055742114)))) (node (node (node (lf 10134610055) (lf 96218744414351) (lf 66526426882073) (lf 10201415704)) (node (lf 97316511015053) (lf 66524816023577) (lf 123709823844560) (lf 15369355310)) (node (lf 119307280490633) (lf 113812943986823) (lf 1974385) (lf 868453)) (node (lf 1368227) (lf 53331750412305) (lf 8658067553) (lf 1368227))) (node (node (lf 11476770955) (lf 97318524526737) (lf 123709622493337) (lf 126454307012636)) (node (lf 10403094675) (lf 136901614182553) (lf 4353927054535982596134) (lf 933946)) (node (lf 10537361555) (lf 15638012103) (lf 531488535422451762) (lf 933994)) (node (lf 11745435815) (lf 132505178579089) (lf 3326245) (lf 11745435815))) (node (node (lf 112711552868493) (lf 8855301943827497320616) (lf 14161633435) (lf 15369224222)) (node (lf 117110136316053) (lf 4362592315) (lf 108807751456828358694338600) (lf 868419)) (node (lf 990895282651824268) (lf 13893197963) (lf 66528440393785) (lf 990895282651824268)) (node (lf 12416589993) (lf 1744981) (lf 3162487) (lf 12416589993))) (node (node (lf 113809185431687) (lf 16443154581) (lf 6510338127) (lf 15436374118)) (node (lf 14429659287) (lf 12953518256) (lf 68727060930667) (lf 126458199326806)) (node (lf 18144022437905) (lf 1695823) (lf 576529479565672508) (lf 18144022437905)) (node (lf 11611234445) (lf 3468384250458863616022) (lf 9664544784) (lf 11611234445))))) (node (node (node (node (lf 1204359) (lf 12684992653) (lf 119311441748119) (lf 85772107743256)) (node (lf 113810124955787) (lf 101167016493206) (lf 1843297) (lf 1335410)) (node (lf 118208171532423) (lf 1679561) (lf 130307430383788) (lf 14362312790)) (node (lf 53330676293663) (lf 114912858267791) (lf 1056863) (lf 53330676293663))) (node (node (lf 13356032135) (lf 96218677297294) (lf 103972048106303450790821912) (lf 86871887822876)) (node (lf 114910844559497) (lf 12953526425) (lf 63229100089443) (lf 136351119769646)) (node (lf 972878684850667668) (lf 127007486173319) (lf 4722875450107657584688) (lf 1876082)) (node (lf 1384611) (lf 123709085573325) (lf 8657969249) (lf 1384611))) (node (node (lf 11476885643) (lf 106114751783057) (lf 136903761928345) (lf 10469998620)) (node (lf 14161207443) (lf 1548349) (lf 127558852821158) (lf 123158187999296)) (node (lf 1286173) (lf 15638143177) (lf 68727329415221) (lf 16107143280)) (node (lf 15503581351) (lf 8855446076609906966728) (lf 3293509) (lf 15503581351))) (node (node (lf 43432789811215) (lf 98968060313746) (lf 68725987057749) (lf 136350046027806)) (node (lf 17044108140551) (lf 4228243487) (lf 136904835915945) (lf 117661569302606)) (node (lf 3468267126078467915790) (lf 14027432139) (lf 4722911483303528431672) (lf 3468267126078467915790)) (node (lf 15637749897) (lf 14295916693) (lf 85771570872336) (lf 15637749897)))) (node (node (node (lf 1335443) (lf 4058562945784431853606) (lf 118761685926038) (lf 10201022488)) (node (lf 113811198697607) (lf 12349390998) (lf 4722803383716721393744) (lf 11677417518)) (node (lf 1253401) (lf 1876173) (lf 7584210991) (lf 15033253984)) (node (lf 35736342732817) (lf 114363102478478) (lf 974911) (lf 35736342732817))) (node (node (lf 110511187435657) (lf 35737416622097) (lf 123709622509769) (lf 105563585773596)) (node (lf 936845489248256140) (lf 16711622809) (lf 1908965) (lf 13825065018)) (node (lf 1269787) (lf 1035945575462789254) (lf 132506990739664) (lf 1876092)) (node (lf 1482921) (lf 132505178595529) (lf 3187075) (lf 1482921))) (node (node (lf 86321394720907) (lf 132504104607917) (lf 9150593986187708924056) (lf 10603675678)) (node (lf 7748434236364146507923) (lf 68723839311925) (lf 127008761233574) (lf 12885770304)) (node (lf 103914386137229) (lf 1663051) (lf 8121147495) (lf 103914386137229)) (node (lf 7046766631) (lf 1728595) (lf 3162451) (lf 7046766631))) (node (node (lf 43432789794823) (lf 12148170901) (lf 15101305037) (lf 12885426211)) (node (lf 10268893331) (lf 4722659250934311682080) (lf 9150634525732254580904) (lf 13825294414)) (node (lf 10671571086) (lf 14832771277) (lf 136905574121688) (lf 10671571086)) (node (lf 58827831877675) (lf 16443482325) (lf 9664151568) (lf 58827831877675)))) (node (node (node (lf 9597689991) (lf 97318524510375) (lf 1777753) (lf 123155503644696)) (node (lf 7600842263877932630150) (lf 66524816023605) (lf 4722803382616941264928) (lf 117659421818926)) (node (lf 119307280507029) (lf 56630687948871) (lf 7449927759) (lf 15033401440)) (node (lf 53328528744465) (lf 53331750412365) (lf 576525630872207422) (lf 53328528744465))) (node (node (lf 2885902347) (lf 62126769446953) (lf 119311441666201) (lf 123155772080156)) (node (lf 5570256915) (lf 106115288604825) (lf 65427989127267) (lf 15435874362)) (node (lf 87421711769747) (lf 7047159881) (lf 1085497268139327664) (lf 136354877866086)) (node (lf 1876149) (lf 132505178595473) (lf 3162391) (lf 1876149))) (node (node (lf 112711552835723) (lf 132503030800529) (lf 1810635) (lf 117658348077086)) (node (lf 117108525670547) (lf 106115557073053) (lf 62129454243881) (lf 12885917760)) (node (lf 990895282651873428) (lf 13893214411) (lf 7986798679) (lf 990895282651873428)) (node (lf 12416524455) (lf 14295916691) (lf 3211625) (lf 12416524455))) (node (node (lf 113809185431691) (lf 16443187381) (lf 123709890928797) (lf 15033720928)) (node (lf 118208171548823) (lf 106115490054320) (lf 495455339819909162) (lf 13825441870)) (node (lf 18144022470673) (lf 14832738445) (lf 136904768684216) (lf 18144022470673)) (node (lf 94569476931722) (lf 52232775721031) (lf 123154966773776) (lf 94569476931722)))) (node (node (node (lf 11208351879) (lf 792729753094504590) (lf 53332287332377) (lf 131951596797976)) (node (lf 97316511015049) (lf 12953526453) (lf 15101296856) (lf 126455514972206)) (node (lf 119309428007061) (lf 127008023060679) (lf 62129856946257) (lf 1876074)) (node (lf 1400995) (lf 62127843434513) (lf 8658067521) (lf 1400995))) (node (node (lf 13624254603) (lf 132503030849709) (lf 136903762026649) (lf 10469851164)) (node (lf 12013707411) (lf 9150449853405299277976) (lf 4353927054535982366758) (lf 16643981370)) (node (lf 10537361547) (lf 13490512009) (lf 531488535422320690) (lf 16643981418)) (node (lf 127005338443943) (lf 132506252353737) (lf 3350935) (lf 127005338443943))) (node (node (lf 774704907479523466) (lf 8855234388183685070992) (lf 1728667) (lf 126454441230366)) (node (lf 954862087250813074) (lf 4362592303) (lf 136905372803303) (lf 16107044931)) (node (lf 1302559) (lf 113263389532298) (lf 66528440295513) (lf 1302559)) (node (lf 11879653513) (lf 6241820755) (lf 3342711) (lf 11879653513))) (node (node (lf 96217938927759) (lf 12416606375) (lf 6510338079) (lf 1335402)) (node (lf 10671546515) (lf 614467) (lf 62129722712141) (lf 14362165334)) (node (lf 35736342749209) (lf 4058707078566841499662) (lf 576529479565541436) (lf 35736342749209)) (node (lf 15906218155) (lf 4353854988144777773078) (lf 131951059927056) (lf 15906218155))))) (node (node (node (node (lf 1335431) (lf 15906349229) (lf 119311441649815) (lf 86871619387416)) (node (lf 113811198697611) (lf 12349489318) (lf 53332690018385) (lf 16643981347)) (node (lf 14429708439) (lf 1745097) (lf 7584211051) (lf 15033213024)) (node (lf 18143888220177) (lf 113813078204559) (lf 1056831) (lf 18143888220177))) (node (node (lf 7305658333200028598407) (lf 1450033) (lf 123709622509781) (lf 10940022812)) (node (lf 792713258540826760) (lf 16711688377) (lf 15302680738) (lf 11677958190)) (node (lf 7969822186296669536392) (lf 127008023044231) (lf 132507057856689) (lf 16643981413)) (node (lf 1417379) (lf 132505178595533) (lf 8657969217) (lf 1417379))) (node (node (lf 13624369291) (lf 132504104607919) (lf 9150593986187843240136) (lf 10603487262)) (node (lf 12013756563) (lf 35738222026781) (lf 1044962122311188646) (lf 12885729344)) (node (lf 51131384569883) (lf 14564270217) (lf 136905641074869) (lf 16643981426)) (node (lf 127005338427527) (lf 8265082710607389065360) (lf 3342661) (lf 127005338427527))) (node (node (lf 43433863553039) (lf 1482805) (lf 68725987057741) (lf 10604216350)) (node (lf 47830836387863) (lf 1581121) (lf 136905372803273) (lf 123159127523406)) (node (lf 87421577519247) (lf 14832738507) (lf 4722911483302723125304) (lf 87421577519247)) (node (lf 8560118009301034123400) (lf 14832836821) (lf 86871082516496) (lf 8560118009301034123400)))) (node (node (node (lf 89070240874630) (lf 4058562945784431853582) (lf 972895731106496662) (lf 105563317338136)) (node (lf 113811198828687) (lf 11946737814) (lf 4722803383716721393696) (lf 105564793733166)) (node (lf 48932092846103) (lf 1876181) (lf 7449960551) (lf 131956428636256)) (node (lf 53328528777233) (lf 114363102445710) (lf 909407) (lf 53328528777233))) (node (node (lf 900812294115631238) (lf 62126769446959) (lf 136904298930391) (lf 10469531676)) (node (lf 936845489248256136) (lf 106115288703129) (lf 1941733) (lf 14362001466)) (node (lf 32437673631771) (lf 1646665) (lf 132506990739632) (lf 15435907174)) (node (lf 1876137) (lf 114912858284177) (lf 3293443) (lf 1876137))) (node (node (lf 95117487743115) (lf 132503030833297) (lf 14832787659) (lf 105563719991326)) (node (lf 86321931657363) (lf 68723839311917) (lf 1908841) (lf 131954281152576)) (node (lf 121508719730837) (lf 58829174317131) (lf 8121147479) (lf 121508719730837)) (node (lf 7046832169) (lf 12470386349580669698066) (lf 3178841) (lf 7046832169))) (node (node (lf 43433863667727) (lf 16443154611) (lf 15101304989) (lf 12886237248)) (node (lf 118207768879251) (lf 4722659250934043246624) (lf 9150666052578913616040) (lf 131955220676686)) (node (lf 10671538318) (lf 15906513101) (lf 136905574121656) (lf 10671538318)) (node (lf 58827831894059) (lf 14832803989) (lf 105562780467216) (lf 58827831894059)))) (node (node (node (lf 11208302727) (lf 97318524510351) (lf 66526963769431) (lf 15369175064)) (node (lf 7600842271574514024582) (lf 35737953443865) (lf 123709890961617) (lf 123156980039726)) (node (lf 101715094462601) (lf 118211393167559) (lf 7449927727) (lf 15435874405)) (node (lf 53330676293657) (lf 53331750412361) (lf 8658067577) (lf 53330676293657))) (node (node (lf 9597722763) (lf 62126769446929) (lf 136903762043033) (lf 10469810204)) (node (lf 5570453523) (lf 136902151184553) (lf 65427989127207) (lf 868410)) (node (lf 87421711769739) (lf 14027399367) (lf 65428660183091) (lf 15436054630)) (node (lf 1026919682631073954) (lf 132506252353741) (lf 3178789) (lf 1026919682631073954))) (node (node (lf 95118293082253) (lf 132504104607889) (lf 1810587) (lf 123155906297886)) (node (lf 99516339658901) (lf 105565801316524) (lf 66527500755017) (lf 15033172035)) (node (lf 990895282651873420) (lf 113813212455051) (lf 13798705064518622167126) (lf 990895282651873420)) (node (lf 11342766217) (lf 14430134419) (lf 3309929) (lf 11342766217))) (node (node (lf 87420906365063) (lf 12685058197) (lf 123709890863261) (lf 1876131)) (node (lf 10268893319) (lf 12953551032) (lf 495454789460115498) (lf 123159664394326)) (node (lf 35736342749213) (lf 15906480269) (lf 1121530463204868280) (lf 35736342749213)) (node (lf 11879686315) (lf 65426915254295) (lf 15369109520) (lf 11879686315)))) (node (node (node (lf 13355835527) (lf 96768768688294) (lf 66526963769417) (lf 10201481240)) (node (lf 114908697059465) (lf 12416622745) (lf 15101296848) (lf 11677810734)) (node (lf 119309428007049) (lf 118210990497927) (lf 4722875450107926216784) (lf 16107044965)) (node (lf 1466531) (lf 62128917192781) (lf 8658034801) (lf 1466531))) (node (node (lf 10403045515) (lf 106114751783081) (lf 136904298930377) (lf 131951865233436)) (node (lf 14161191059) (lf 279256166205636650) (lf 4353927053985891008550) (lf 1015866)) (node (lf 10671579283) (lf 14564335817) (lf 2007157) (lf 1015914)) (node (lf 11342766215) (lf 123709085524113) (lf 3178821) (lf 11342766215))) (node (node (lf 918828891648401546) (lf 8855301943827363070096) (lf 1663131) (lf 10604068894)) (node (lf 954862087519248530) (lf 4362592287) (lf 132506789404873) (lf 933955)) (node (lf 3468267126628559306774) (lf 1679437) (lf 66528440164409) (lf 3468267126628559306774)) (node (lf 15637815465) (lf 14564368595) (lf 3187075) (lf 15637815465))) (node (node (lf 113810124972175) (lf 12416606359) (lf 6376054863) (lf 16107044899)) (node (lf 118208171532435) (lf 680003) (lf 62129722712109) (lf 131955757547606)) (node (lf 53328528793625) (lf 4058707078566841466894) (lf 576529479028670524) (lf 53328528793625)) (node (lf 12685025453) (lf 4353854988144777674774) (lf 9664610320) (lf 12685025453))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d362fa82310d2d 0x1d3e11882370d1d 0x1d3c2f5822f0bdd 0x142428586ea8e9f) (w 0x1d4e19f83108ea3 0x1d561c883370719 0x14923abc54d0971 0x143434e47598e9e)) (q (w 0x145c350475b8e62 0xbba3adc75b0a12 0x1344389475d845a 0x108c30c475f8e16) (w 0x1c3c211861c8ec3 0xea41c647638e86 0x1d8438547658102 0x8dc17747618e6a))) (q (q (w 0x10d621a83108ecf 0x1da6268854d0ac1 0x1dae0c2847d0925 0x58a3b6c2370a49) (w 0xe8c2fc476f85be 0x14242ca47718e62 0x1dd614882888ee7 0xe3a3bbc1d909dd)) (q (w 0xd943a947798036 0x3a3bec38f0ef7 0xc5c191831106ae 0xea41d783108eff) (w 0x1e0e1ab83108f03 0x124a3c2c31307f1 0x8bc17747878726 0x1e2e14885648f13)))) (q (q (q (w 0x1e3625f81b9051d 0x124a3c7c4cf0ac1 0x10423c8c3a3032a 0x153c37d479381f2) (w 0x143c39847958a9a 0x155438147978a0e 0xe423cac7950e6a 0x13443ac477d8efa)) (q (w 0x1e660f7820e8eb3 0x1e6e0c281810be9 0x1e7616e82db0d19 0x5c23cfc3b3071d) (w 0x130427647a1820e 0xb2417447a38676 0x14cc1b7852e8f4b 0x1ea600b80308f4f))) (q (q (w 0x1eae19b833f0821 0x1eb6012831d0395 0x159a25ec4d10979 0xe9c18847af89a2) (w 0x1ece19b832b0f63 0x14b23dac2c905d5 0xf7c3bd47b78762 0x1eee0e284c48f73)) (q (w 0x1b3c34786cb09ba 0x10dc2ba47bd8da6 0x1f0616f82ec8f7f 0x12823e1c2af036d) (w 0xec425047c58882 0x1a5407a816a8f8f 0x23c0b647c98c96 0x1f36339800e8f97))))) (q (q (q (q (w 0xb6c17647cf8106 0xae422185768fa3 0x15de25684b10e52 0x12823e9c25305f5) (w 0x167438a47d5877a 0x1f66345800e8faf 0x3a3edc66f001d 0x19ac00747dd8cea)) (q (w 0x1f7e0ff82d88cd7 0x171a3f0c2f705f6 0x1f8e2dd83030b66 0xe223f2c3ab0621) (w 0x11b43f247e78642 0x1f0e15a87c28fcb 0x10d23f4c35b0d81 0x71410f44358856))) (q (q (w 0x1f7404286e68fd7 0x1b94042800e8fdb 0x1fbe3f684790ce6 0x1fc623d847f0ded) (w 0x11e436147ef8fde 0xe9418847f38d8a 0x1fde36486c10feb 0x1fe633384810e09)) (q (w 0x1fee32984810dc9 0x1ff632784810d85 0x1fec241847f0ca9 0x19de33b800e8ff7) (w 0x50400747ff8622 0x11fc3398801827e 0x201613082c09007 0x201e382854f0e95)))) (q (q (q (w 0x202616d82e30c9d 0x202e15280f30241 0xbe2406c1f10441 0x714147480f8472) (w 0x204e21b85709023 0x5b240ac46b0621 0x8e40db4817810a 0x206e04782209033)) (q (w 0x19ce37c8673036d 0x6da40ec5bf0605 0x1992345c72d0d16 0x136240fc6550a9e) (w 0x16ea410c50d0a2e 0x5b22d9c1a30b66 0x3ac0b545bb8106 0x120423c86569047))) (q (q (w 0x206611f8818904b 0x1f6a413c3d70819 0x20c3494829810a 0x67c147482b810a) (w 0x20c0b8482d8336 0x20a641486c0905f 0x1b42418c08f02e1 0x1b42419c6d30a96)) (q (w 0x5aa41ac6c30aa6 0x165c3694837827e 0x13743a248398b3a 0xc841c7483b8e6e) (w 0x1a9c1238744907b 0x1bfc26e86fa907f 0x166c2cb87129083 0x1a7426e86a09087)))))) (q (q (q (q (q (w 0x9e40ef81b6908b 0x211e0ff85710aea 0xa1a424c24d05f1 0x211c425c19b033e) (w 0xbec2ac84430aee 0x37a2bbc2a505ee 0x211e13b83ef029e 0x213632584810d29)) (q (w 0xe3c1c480430121 0x196c24086f88123 0xe241b38310909f 0x9ac1434851893e) (w 0x21561d2885090a7 0x127442bc0b9108d 0x1a3242cc12b0252 0x193242dc64b05c6))) (q (q (w 0x216c42ec2e505c2 0x714429881890b7 0x52406f484b9096 0xfac13b885f8176) (w 0x3cc405885902d6 0x192a42cc2a505ee 0x197a430c6930906 0x132a431c6610a0e)) (q (w 0x7141124865838a 0xe34196804910cf 0x194a434c087071e 0x197a435c65d0a2a) (w 0x1912436c6530a22 0x18ea437c2c9058e 0x1aea438c6b5058e 0x1b02439c641058e)))) (q (q (q (w 0x7f410f48758a32 0x21de1d8823d0a62 0x12f632e84bd0cc1 0x21e633284830de5) (w 0x21ee33284810e05 0x197433085090979 0x21f6334800e897b 0x21fe401813f1051)) (q (w 0x37a416c82d001d 0x52e05d83ef0296 0x1952338c671001d 0x209641286f708fa) (w 0x2206385847d0cb9 0x220e33184a50cbd 0x11f438884a50e19 0x9b406f48859106))) (q (q (w 0x196c23e8708910f 0x19d423e86489113 0x19942a684bc8ceb 0x222e1728210897b) (w 0x1e9a3d9c7b30a65 0xf4c206488d847a 0x72a448c42b111f 0xd0427641cb8336)) (q (w 0x1ce2449c5310a5e 0x99244ac50f0a12 0x1544380489784de 0x4bc31d48998aaa) (w 0x15ba44dc6b50cba 0x14ca44ec4ad0962 0xf2a44fc33f068a 0xe3c1c8833f06ca))))) (q (q (q (q (w 0x1ce428986a09143 0x1434283869e9147 0x105c35248a39146 0x144c38648a58d2a) (w 0xf2a454c697114f 0x1592455c3070616 0xc941c748ad8a82 0x22c616882ea915f)) (q (w 0x22ce16581ef0585 0x96245ac41b0ac9 0xc8c01348b783b6 0x22ee168857c9173) (w 0x15e245ec58508d2 0xf4418848bf89f6 0x230e0f1834a9183 0x3a462c27105b1))) (q (q (w 0x1412463c10501fe 0xb2c16148c9895e 0x2336165857e9197 0x163c467c1ef0425) (w 0x177c2d548d18b26 0x235604587ec91a7 0x84246bc5410cc9 0xb142be48d9844e)) (q (w 0x23761a3802e91b7 0x83a46bc8d70ccd 0x237e2c9858f045a 0x11a4470c2cb0af9) (w 0x16b42d5800091c7 0x16b619b832c8b57 0x15fa472c5410af9 0x8c1c748e789f6)))) (q (q (q (w 0x23ae2c982c291d3 0xe32476c13f0fb9 0xd6c2d6c3910b5a 0x23c60fb81f491df) (w 0xbb2479c2250446 0x89c17748f5844e 0x23e625284f691ef 0x94c47dc2d905e9)) (q (w 0x23fe0d581ad11fb 0x240635e81ef0d49 0xc42481c4690af9 0x3040074905875a) (w 0x161447149078036 0x242e045816e9213 0x1b92470c8e10c69 0x1492486c6e708f2))) (q (q (w 0x163c2c283a30462 0x11ec23e8652921f 0x1b9c24186569223 0xb1c17549119222) (w 0x24562c985851227 0x245e26883a30a49 0x2466303847d0c29 0x243248dc74d041d)) (q (w 0x246c34b47f18fe2 0x3a486c5930b1e 0x91c33046758cea 0x1a5c23e864a9237) (w 0x1c3423e865e923b 0x24860e98220923f 0x19c2491c4f909e1 0xe3a492c7dd08f6))))))) (q (q (q (q (q (q (w 0x163c27b4927875a 0x164c2c7820e9253 0x17362ef85cc9257 0x1722491c9230a59) (w 0x11ac3f245c98bbe 0x24b624e84a10fcb 0x21f2497c3b10931 0x19aa498c08b011e)) (q (w 0xd1c0584933827e 0x1ff4047868e926b 0x1a8411685fc926f 0x24ee105822f1273) (w 0x15b249cc74f1271 0x1d6429286d3099e 0x11ac1ea84608eb3 0x20a41d583a50622))) (q (q (w 0xe441c4808b10fe 0x1b043fe87f30d92 0x1ff243fc6c308fe 0x1b0443f838502da) (w 0x126249ec6c308fe 0x11843f9893d07be 0x1ff443f80251002 0x233c49b493d8cde)) (q (w 0x31449fc17100c2 0x163c230893d07b2 0x11fc36081b90b26 0x21fc01288010d9a) (w 0x1b0c354866f0ffa 0x184468893690ff 0x11b418883ab071a 0x1b24354887f08d6)))) (q (q (q (w 0x11fc36087f30372 0x24a243fc6cd0d86 0x840b8492983de 0x3f449f493d8116) (w 0x117c354893d001e 0x1b04366887f06b6 0x163c36187fd08fe 0x21fe0dc866f0b26)) (q (w 0x24fe21683550621 0x109c1884941884e 0x250e209840d062e 0xd6c1aa800f07ae) (w 0x1f6a4a2c66f0d92 0x25144a3c10106b6 0x20040b5494590fe 0x120c32781071293))) (q (q (w 0x21fc33786c11297 0x253e1c38412929b 0x253a4a2c9451299 0x2004007817107ae) (w 0x1b04327835b128e 0x251e337847b08fa 0x253621683170821 0xf8424c83810821)) (q (w 0x25344a1831107be 0x251c4a286c4929b 0xf7c49f494590fe 0x21fc01284110826) (w 0x24fe36489450042 0x120c327845b02e1 0x193c22d893c928f 0x1b0449f86c508fa))))) (q (q (q (q (w 0x840128413128e 0x116e43f8945003a 0x24f6012801d0722 0x193c49fc45d02e1) (w 0x104c49e86c10906 0x21fc00e8021004a 0x251627d8522927b 0x24f443f866f1295)) (q (w 0x1b3446786a8928f 0x5c4030808f0d1e 0x19bc2c9858f1002 0x251c360893d0372) (w 0xe424a5c87f020e 0xeac3fb494f8642 0x11b424c49518d82 0xf4418b84030622))) (q (q (w 0x1b241e889510712 0x11b418849538d82 0xfc18b846112ab 0x12624abc38d0712) (w 0x127a4acc42708d6 0x4044a1895b88da 0x255e4ac8957001e 0x109c4acc46b0939)) (q (w 0x1b144a9895712a2 0x1b044a5864f08fa 0x1b2422d893d128e 0x18b222dc87f0cde) (w 0x13442b1487f8596 0x840128412927b 0x252e1f38310928f 0x254e1b687ab081a)))) (q (q (q (w 0xe224abc08f0719 0x1b044a8895d862e 0x1b04045882892bf 0x258609f81709053) (w 0x14fc2a0856d0da5 0x259622c840a92c7 0x13b23dcc7b90821 0x259e296853103be)) (q (w 0xc42465c5931195 0xa324b4c427085a 0xc8c209496b8522 0x25be0b8864e92db) (w 0x22e24b8c45f0906 0xc443ed8411068e 0x1b241e883d70efe 0x1dfe1aa835b0cde))) (q (q (w 0x250c362847d12dd 0x117c22d86c90efe 0x1dfe4b886c106aa 0xc4245cc3b10a61) (w 0x5c43fe496f887e 0x14e23bfc45f0efe 0x23e436549718a82 0x163c36884a7099a)) (q (w 0xd3422d866f0d92 0x23e6366877f070e 0x23e44b9c1ef0d51 0x115424c8969126e) (w 0xe0c36483550d9a 0xf5c41448f98efe 0x1b14209847d0c9e 0xdec1c388f90fe6)))))) (q (q (q (q (q (w 0x6ac15e48f98efe 0x1b0c22c8412926f 0x25d647c86c108fe 0x1b444bbc8ad0da9) (w 0x105421786d312d6 0x3c1eb8979881a 0x162c2c28975003e 0x1dfc021845b0cde)) (q (w 0x11fc361847b0d8a 0x10423bfc8f90d82 0x25ac4bb48f992d2 0x1b4422d858b0b0a) (w 0x104421786d3082a 0x2004045839092d7 0xf54414497588c2 0x1b041c4839112a2))) (q (q (w 0x11fc360897512ef 0x19bc4b586c30ffa 0x20a41c8496b8efe 0x11f41eb86c10c9e) (w 0x1fcc362841308f6 0xc424b5c77f12d6 0xdb420987ab07c2 0x1b041c4896b0d92)) (q (w 0x11b447c497b8efe 0x1b244bd847b0d8a 0x25441c448f992d6 0x1fcc23f86c108d6) (w 0x1dfc4b588f90d86 0x15d413a854891f3 0x258c2be496b8ada 0x7bc46549638da2)))) (q (q (q (w 0x162c2c289789197 0x11ac4aa497988b6 0x118c2c2896292f7 0xb2c47c833b0672) (w 0x11ac23683110d52 0x1b54237862d0d92 0x232c3474963893e 0x163c2c287589197)) (q (w 0x1b2c36783930e9e 0x19bc0078045044a 0xecc22d88f9070a 0xf8c0b889630762) (w 0xc8c213894307a6 0xe144a886c90642 0x258c36083a511f2 0xc47988ca87a7))) (q (q (w 0x1aa422d866f065a 0xc9440047598d9a 0x4e431686d50eb2 0xe141e98171025a) (w 0x258c19b866f0d82 0x11744bc43d391f2 0x1d661e9847f0d86 0x1d6423084030939)) (q (w 0x1dfc1e9847f0d86 0xf444a143d391f2 0x120c3608951074a 0x1b241e9864f0ffa) (w 0xdb440a43d392c6 0x1b244b1833707a6 0xc8c4a443d391f2 0x1b04337847d0c9e))))) (q (q (q (q (w 0x1fcc47c86c508f6 0x5040b643d387a6 0x193c46380850eb3 0x1b1423d847d0d82) (w 0x257a3bfc3d30cde 0xdec18b840b089e 0x11b44b4846b0622 0x193a227c6c90efe)) (q (w 0x1b04479c483020e 0xe2a227c3d3089e 0x25a43fb88f986aa 0x8c205842d084e) (w 0x1b2448380c10fb6 0x102a3fbc6c10cde 0xd544b484990702 0x120c36087f708c2))) (q (q (w 0x19bc36488c70c9e 0x1fde227877f07a6 0xd64483c9690939 0x113c3bf86c908c2) (w 0x232c36649438fee 0x1aa431682250daa 0x4b409e8045007e 0x1fde22d87f71286)) (q (w 0x1dfc24c88f312a1 0xf441e98405089e 0x1344290444f8fee 0x15c40f184ea8eff) (w 0x77c2ba47f78ada 0x23ce2c2857e9197 0x117c24f838302d9 0x11fc36087f308aa)))) (q (q (q (w 0xe0e22787fd0d86 0x133c4a1c4fb0a3d 0xe4c1d884c50d9e 0xc1c011838d065a) (w 0x3141ec89771052 0xf4c22d858f0b0a 0x11fc36087fd0fe6 0x1b2433784a70706)) (q (w 0x113c36186cd0daa 0x25d4011880088b7 0xce4250480188c2 0x11b44a883110712) (w 0xe0c22d880108d6 0x1fcc3fe847f0d82 0x19bc1e9844f0d86 0xeac3fa43838d92))) (q (q (w 0xecc03f838a87a7 0x116e0478390889f 0x72a337c3b10711 0x1fce147828903aa) (w 0x1fd607e816b018e 0xbe2304c609001d 0x2a23fec2fb04e2 0x1c405682510062)) (q (w 0x446985be9003 0xf8424e45bf8606 0x3a4a4c40d11a7 0xef418841a5834a) (w 0x15b4258896a92a3 0x258e038816c92bf 0x25d6250836d0939 0x25de182830b0896)))))))) (q (q (q (q (q (q (q (w 0x8424bcc4d10a49 0x3040b7497d8462 0x1ba24c0c16d12ff 0x1f324c1c6f908fe) (w 0x68a4c2c67108fe 0x7fc17b47e38fc6 0xcfc24e498785f6 0x11fc37e4989893e)) (q (w 0x11fc2f8498b8dda 0x11fc34a498d8be6 0x11fc377498f8d26 0x16a436a49918dfe) (w 0xce419449938b36 0x265e1d18492932b 0x1f423c9c4350f25 0x39c0af4999858e))) (q (q (w 0xa7440c499b8902 0x267e1318288933b 0x13ba40cc819133a 0x133419d81e3054e) (w 0x26760e284c5050e 0x16524d0c3b9093d 0x166c2ca49a38a96 0xd0419b84ca934b)) (q (w 0x266e097899a934f 0x22c24d4c42f0819 0x168c17548b18b3a 0x14161b985049357) (w 0xdf24d6c5a70b29 0x13c24d7c50b0732 0xc2278c50709f6 0x78419ec019067a)))) (q (q (q (w 0x26c626e853283c3 0x26ce220843b0621 0x25424b7c43912dd 0x80c2824951876e) (w 0xc424dac5330a5a 0x26de44f852f0a02 0x57a4dcc06502c1 0x18124ddc2e3025e)) (q (w 0xc24dec5e302ea 0x26fe05880ad002a 0x8924e0c3210825 0x7404849219242) (w 0xfc1c649c3871e 0x14642ca49c5808e 0x27262a68594938f 0x5b24e5c07f071d))) (q (q (w 0x1c40b449cd8272 0x274607083fe939f 0x1dba4e9c06502c5 0x138426249d580ca) (w 0x108c24749d78382 0x276e12882fa93b3 0x16524eec4cf0971 0x74c0e549df90b6)) (q (w 0x278e0bf860a93c3 0xc0a4f2c469091d 0x1da435045c78b8e 0x1d5e268875693cf) (w 0x12424f4c08502e1 0x1f0c17d49eb8726 0x279e4f3869c8f87 0x27b620580230819))))) (q (q (q (q (w 0x27be1c6801f0711 0x15c24f8c3930919 0x6c1c849f3855a 0xe424fac96d0646) (w 0xa4417d49f78046 0x27ee0f182fa93f3 0x27ba4fec3930a3d 0xcac20549ff8762)) (q (w 0x1fc3254a0193da 0x27bc1964a038bd6 0x15542ca4a058712 0x2826267851e940f) (w 0x1262505c42f0fed 0x840e54a0d885e 0x1f0a507c2870512 0x1a3c2f5860b04ae))) (q (q (w 0x19a40c2818302fe 0x31414447c38d36 0x13140ea85749423 0x7042624a1389ca) (w 0xca250bc4e5142b 0x286626184c5004a 0x133250dc3250999 0x15b23bbc4c30eee)) (q (w 0x741c74a1d89ba 0x28864fe8498943f 0x288e34782a70519 0x3bc4f1c9e30c95) (w 0x2896334800f118e 0x13aa513c75b0b29 0x28ae2ba8a2983b2 0xc0a516c9dd0ae9)))) (q (q (q (w 0x167c2b045c58b8a 0x2802517c4d10a9a 0x6645014a31885e 0x1dc0074a03830a) (w 0x4dc463816f026a 0x1f2432586290bd6 0x19a40c281910332 0x2774296466987e6)) (q (w 0x28ce20a848e918f 0x245251ac3150971 0x63c24749158312 0x28e62318490946f) (w 0x28ee24f83e70941 0x14b251ec3210815 0x16642ca4a3f89ba 0xa9c3ce868e9483))) (q (q (w 0x291614d89aa9487 0x1ea2523c2a70ae1 0x2f444347a983ae 0x9960cf8264910f) (w 0x129a2a4c4b10a91 0x6740f944a78342 0x7d60ce81f483e7 0x13aa3d1c4ad0f45)) (q (w 0x12b427744eb895a 0x140e257850289df 0x225a276c4ad09d9 0xb9c49c4897833e) (w 0x24c604289309273 0x1eb2478c19d11e1 0x12a426c47ad8336 0x1dae2d4876a89b3)))))) (q (q (q (q (q (w 0xd421a9c2fd06a5 0x12a426d435185fa 0xf3e17f83ce89b7 0x20823f7c7ef1049) (w 0x3bc44844a98952 0x1e462d287909043 0x265a3d2c2db0f49 0xbc442548918b4a)) (q (w 0x206600688189097 0x266a524c47907fd 0x16a4247499b85c6 0x293623d84929497) (w 0x57a4dcc4831371 0x142428f4a4f88fa 0x12f625e865c94a3 0x242ac30510a9))) (q (q (w 0x16c400045af8b5e 0x16c62db81a28003 0xc0a0d1c5b90345 0x170c18145b78b82) (w 0x16e62ee85568607 0x16d22abc5db0aad 0x177c2ab45b58bbe 0x16de2f085b68aaf)) (q (w 0x16ba181c5d90605 0x174c2e245af8ba6 0x62de80008b83 0x3a0cdc19b001d) (w 0x68400741a98352 0x6760ce800e8343 0x3a0cfc19f001d 0x192400741a7834e)))) (q (q (q (w 0x170e33d800e8b7b 0x3a2e2c685001d 0x189c00745d38d02 0x176e344800e8bb3) (w 0x3a2eec67d001d 0x1c0db400f8bd2 0x2e00581b6800f 0x129a006c00d036d)) (q (w 0x7643d141b78956 0x177e2ce87a4894f 0x26ba2f0c2e11165 0xc43445e988f6) (w 0x19260b9899a8c4f 0x215233dc1831371 0x143c2ca467d861a 0x6ac27685328d03))) (q (q (w 0x259c342c8c90406 0x1e8e00b81ca8d13 0x1e960058007033d 0x278242ac3730a61) (w 0xbec14482870206 0x21a63ce885b0d1e 0x22ce00280c50fe5 0x28124cdc2c90fa1)) (q (w 0x228c2ca49af86aa 0x2956288859494a7 0x14b429982031191 0xb3e16785b294af) (w 0x54a52aca550d3d 0x296609b816d006e 0x37252dc2d505f1 0x54c0ab80b904ee))))) (q (q (q (q (w 0x72414640b982d6 0x297e23b89a094bb 0x21f247bc8f70a61 0x2986005800d000e) (w 0xbe415a82af049a 0x1592531c69b05ee 0x13744da4a658536 0x1dd6130877494cf)) (q (w 0x23d626e88f50a65 0x104a534c1d3050d 0xa943054a6b864e 0x29be083885a94db) (w 0xe3a51ac50f1469 0x1a6c40a4a71865a 0x40c07e887c94e7 0x29de498816c94eb))) (q (q (w 0x104253cc50b0b29 0x15044f34a7b81c2 0x29f600e819a93cf 0x21f253fc5c10bad) (w 0x1dc0b74a818086 0x2a162a08a2e9507 0xbba543c3cd07f1 0x27bc43e4a898522)) (q (w 0x2a3627d857a9517 0x27ee27781df13f5 0x1272547c10302dd 0x7fc12e4a9194e6) (w 0x2862549c2fb05ee 0x2a5635289e713f6 0x9ac54bc00d04c9 0xbdc43481ff04a6)))) (q (q (q (w 0x133c1488a1905f6 0x152c34d85610aca 0x2a543ce868f0d46 0x1a8c2a0879d0d1e) (w 0x1a4c28885950d4a 0x21a635286a30a96 0x2a560a0813f10f9 0xe04192846113be)) (q (w 0xec445189e70eee 0x1a7c0db86a710d2 0x1a942a58a73093e 0x109c1ef84150d46) (w 0x21a634d83111522 0xe041928a9508c1 0x6dc35389e70eee 0xf7c426898f0762))) (q (q (w 0x127424f8415084e 0x29cc34d83110d46 0xbea434c8690d4a 0x39c0b149df8a56) (w 0x29ce2a9859493cf 0x15442ca4a998d2a 0x286254ec69d1537 0xa042064a9f89ba)) (q (w 0x21a421c8a909543 0x1272434c69b0622 0xa9c2ba4a918872 0x22ce06588b29547) (w 0x216a552c2a505ed 0x4540a94aa782ba 0x77412e411582d6 0xa9417b82fb03fe))))))) (q (q (q (q (q (q (w 0x1a6c5304aa990b2 0x7460e884d894c3 0x130a26cc6690c15 0xbe2334c31d09be) (w 0x65c26c4aab84ae 0x14c41a0852e89b3 0x2abe12b8532955b 0x1042558c2270fa1)) (q (w 0xda41ae4ab381f6 0x15840e88564956b 0xa220e8c5b70baa 0xa44070853d04c2) (w 0x14e405b83ce8a7b 0x4f443e40b78a76 0x41407c89e2879f 0x42453545b7944a))) (q (q (w 0x29542a586a28bab 0x14f41fe49e38d4a 0x14f60c282ea87fb 0x79a45fc541117d) (w 0x221c09341e78056 0x133419d84c4944b 0x2ade1cc849294d7 0x104255cc29105d5)) (q (w 0xc7c1884abb864e 0x2afe0638288957b 0x295a560c951093d 0x215c0954ac3868a) (w 0x127242bc2f70252 0x21a2562cac1084e 0x2b1e24c83bd076e 0x2b2618284df14ad)))) (q (q (q (w 0x18a2565c4690921 0x11c41884acd8272 0x95c17d4acf88e6 0x23d64f588f495a3) (w 0x25aa569c1051575 0x175454a4ad58676 0xe6424845d588a6 0x1c40ca85ea95af)) (q (w 0x1f240b685b70c16 0x1f2634a864b02d6 0xbd253fca7f09b5 0x100c2304ad9854e) (w 0x2864185836912d6 0x130c564852d14ae 0x5aa56dc1b709ba 0xcdc50c8add820e))) (q (q (w 0x130c0128a9515b6 0xdec34d84dd098a 0x5aa56fc1b713c6 0x2b2c3148ae18272) (w 0x16542a98695020e 0x1a8c56f86a10732 0x1a9c34f85110d2e 0x144432586a3153a)) (q (w 0x745114adf8d3e 0x5ac0b784d9152a 0x29542a98695020e 0x1a8c56f864b13c6) (w 0x9a413244d98d2e 0x724511c28f051a 0x299c3504adf8206 0x2b8e34d83930732))))) (q (q (q (q (w 0x1a5451c85d50f91 0x278c5718a550aa6 0x1a7c2888a9d0c96 0xc7421984108bab) (w 0x1a8c2ea84d89473 0x139c18844d98d2e 0x10cc21483108bab 0x2b9e27184c295cb)) (q (w 0x286255dc1091575 0xc42574c4c30672 0x1522575c445087a 0xab42b7828904de) (w 0x2bb607080e70c16 0x25aa577c2b905f5 0x137450e8af187da 0xf9c1b6875295e7))) (q (q (w 0xc1c273896a8ea7 0x2bde271896a95eb 0x5e43148471159e 0x2be623184910d36) (w 0x2a8257dc2b90ae9 0x28642ba84c507a2 0x2bf626e8af512d6 0x148c19a81cf14fd)) (q (w 0x124c23284670a3e 0x156434886990922 0x278c35383990966 0x1044260828c839f) (w 0xab453fc0fb0aea 0x73c0bf860b15ff 0x1a842ca85530d2a 0x278c34d837b15fa)))) (q (q (q (w 0x2bf435084fb0d46 0x1a9c288837b0d36 0x4ec1e741cf93c6 0xe4c2348adb0c52) (w 0x1a9c34d8493091e 0x10dc193860b02fe 0xdec26e8ae90986 0x6dc0e7841513c6)) (q (w 0x10dc54c43cf8d3e 0x124c4f1817f0c16 0x10541e786a10732 0x14440db86a3039e) (w 0x144454d41cf8d3e 0x73c54e43cf8d3e 0x144426c86970d46 0xa0426441cf8d3e))) (q (q (w 0x2b8c57c44c98822 0xf3c34e4adb93c6 0x12321e7c6a315b6 0x105423189e315c6) (w 0x144435183cf153a 0x13242ba43cf8d3e 0x1a5c1e781ce8993 0xd044b541cf89b2)) (q (w 0x28244b543cf860e 0x1a6c1e788690616 0x142c4f184990726 0x1a84353869f09f6) (w 0x1a8a26cc1cf158e 0x2bdc34e85151536 0x1364235846d10d2 0x136634d89e3039e)))))) (q (q (q (q (q (w 0x10bc34a855314a9 0x1a8c4f181cf09b2 0x136613c8548839f 0x13944f1c2ab0ae9) (w 0xc1c18588689413 0x1454285884494ab 0x13ac0d68548908b 0x2b1e1508a60953b)) (q (w 0x23d256dc12d02d1 0xcfc56448f58592 0x293e0708a4e95c7 0x5b252ec0f714b9) (w 0x137434e4af980fe 0x2bf634f850f1146 0x62c3258acd0f91 0x182c24787c982fe))) (q (q (w 0x2a6420a83f3086e 0x1a8c34b8afd159b 0x2c0e19084c29603 0x18a42f5813915f1) (w 0x5fc0c581950c96 0x15bc26c82f6960b 0xe34501868f0572 0x111421e831106aa)) (q (w 0x2c1e34d8b050c16 0x192a566cacd0d45 0x11841858a9515da 0x14b44da8a5706d2) (w 0x2c1c5194a958d36 0x182a583c1cf0d26 0x17ac21e8b09832a 0x2c1c1d383b50622)))) (q (q (q (w 0x228c34e8ae31466 0x2c0434f8acd0a1e 0x1a5c0e786930d36 0xe2419c8a049467) (w 0x2b362a38570940b 0x1de619187790821 0x2bf42878b030d39 0xc42580c69f036e)) (q (w 0xc845594b0787c6 0x13a426e81ca9617 0x2bec15c89de961b 0x6540cc860b0d1e) (w 0xe243e489ea95f7 0x21f407d835b0c16 0xc8455d83d70822 0x154434a869d147a))) (q (q (w 0x27ae0e786930aa6 0x14cc2ba8203158d 0x284c4518afd0a5a 0x2b1e15685749427) (w 0x1a32587c9eb0b29 0xa9c57d868f11ea 0x284c1da85750bd6 0x1a9c58788a315fa)) (q (w 0x1a5c0e78693036e 0x1242509ca330d46 0x1a7a57dc3a3031e 0x27ac509869d0d02) (w 0x27ae51986a30d2e 0x1f9c3bc8a81071d 0x3142084a138642 0x284e51e83211426))))) (q (q (q (q (w 0x10423c2c7850711 0x1041c645b78b6e 0x104407d860a9467 0x2702540c4150846) (w 0xc4443e83d10202 0xd141aa835b003a 0x1a6c50987e7071e 0x2a044f88a138642)) (q (w 0x1a5c1908b03099a 0x1a4c0db89eb0d4a 0x152c5294b0f839e 0x1a3c46d8a629623) (w 0x123c5828a030c16 0xe3458886a70a82 0x236e35181cf0d26 0x1a9c52b85410f1d))) (q (q (w 0x236c1aa8b110a96 0x27c435181cf0d26 0x1a9434b8b0f114a 0x10d42db48db93d6) (w 0x1a6c1c4835506b6 0x16de1f987c90c16 0x236c3e4c6810d39 0x27ac352854b0d3e)) (q (w 0x8d42d948db8d46 0x14742bc42338466 0x29da11ac541091a 0xa9c17b451d81d6) (w 0x252e1b3894a8af3 0x10324f5c33b0711 0xda429649f18202 0xe9c26e87e71407)))) (q (q (q (w 0x24161d3890494c7 0xc441d684e714ad 0x2c3e1d6895c94ef 0x111a588c3550fcd) (w 0x5b2223c3050616 0x1a12589c391008e 0x81c17c468586d2 0x280e5018a56962b)) (q (w 0xffa342c68512cd 0x27f45094b178626 0xc8458184cd099e 0x284e4518a9a93fb) (w 0x2a640e789fd0d25 0x228c27d8a130d3a 0x2c0a4fec69f0d42 0x1a9434e8a1389ba))) (q (q (w 0x295a54cc54b0aa2 0xc4c1aa84b9099e 0x118258cc38f071a 0x2c762098b1b870e) (w 0x2c0654c8b010b29 0x1a8c35381b713fa 0x2c0a58fc1cf0d26 0x1654287869d0f1e)) (q (w 0x1a7c58f86a50a82 0x1a9c0db89fd1532 0x2c7e0e786930d46 0x1a4c35181b71601) (w 0xc845404b01839e 0x1a7425280b69503 0x107c40e85cd1502 0x2c7c58086a50a82))))))))) (q (q (q (q (q (q (q (q (w 0x1a4434c86951532 0x73c349846708ca 0x236c0db89fd0d3e 0x2de35386a30d2e) (w 0x2b1a2e6ca730d45 0x39c576860b087a 0x1a7426183131492 0x1a7c2e6850f15fa)) (q (w 0x17363518553036e 0x7442b083311491 0x2a0628d86910d32 0xba3c7c78f0d49) (w 0x35c0938a99813a 0x14041c68a61053e 0x14b4299844706aa 0x704249839314ae))) (q (q (w 0x130c2628319064a 0x384073860b0f1e 0x1654287869d1502 0x11942e686a50a82) (w 0x1a4c234862908ce 0x6dc4fe869f039e 0xfcc353869711b6 0x111e35180b70aa6)) (q (w 0x182c5398afd158d 0x111c20a88a50832 0x1a8c34b80b707e6 0x3fc1eb8b1c816f) (w 0x111e09c816d1262 0x2a522e6c55314a5 0x3841e68171070a 0x1a8c2a983ff07f2)))) (q (q (q (w 0x130c192831309ba 0x4e42e681b709ba 0x2dc32584470d2a 0x1a4c23184690c52) (w 0x1a9c46d86a3039e 0xe1c0b843f98d2e 0xffc1e680e108c2 0x133c19883fd0986)) (q (w 0x1a642b081d10aca 0x150425985530d22 0x146c0db83f90d4a 0x111c34a81390b9a) (w 0x11a431480b70c96 0x1a8c0e7869308c6 0x1a9c46d846508ce 0x154c34f87c90d2e))) (q (q (w 0x2dc32584470d2a 0x1a4c23184690c52 0x1a9c46d86a3039e 0x14740b541d18d2e) (w 0x1a540e884190c16 0x73c3498463088e 0x18a405b864b0272 0x1a5c46d86a708d2)) (q (w 0x7460e48a1a816f 0xc8420880c51479 0x32406089c08663 0x130c1a2877687f3) (w 0x139415d857487fb 0x147618c8ae6888f 0x1a9434a84371615 0x294c2b2c54b0aa6))))) (q (q (q (q (w 0x2dc582860b0d46 0x1a460e786930d2e 0x192a2dbc3210b6d 0x8143e1805f15f2) (w 0xc4406c815302aa 0x1a6c230835b06aa 0x2a2a34ccb050c16 0x1e3e4e2813b08be)) (q (w 0x1a641e684590f09 0x2b242db86950f1e 0x11a4314848908c6 0x2c1430586a30aca) (w 0x1a5c46d86a7016e 0x122634881cf0d26 0x5ac34c80c51261 0x60c325813902da))) (q (q (w 0x12241da83ad0bd6 0x18a405b84630d22 0x1a5c46d86a708d2 0x1a0205bc1cf0d26) (w 0x2dc34e84898aa2 0x127a05bc6a30d3e 0x3f40b5456588de 0x1a4616981508b6f)) (q (w 0x29541e9895b12d1 0x1a6c0e78693016e 0x1a642e686948d33 0xf4c56188688b9b) (w 0x17344ad869b14aa 0x1a4c05b8a5507a6 0x2bd22e6c69b039e 0x173425046998d36)))) (q (q (q (w 0x1a4c05b8a5507a6 0x2de351869b039e 0x14b20e7c3ed0621 0x1a9a2e6c31106e6) (w 0x1e3e05b87858b36 0x2b023e1c4dd0985 0x1a944b7843908da 0x1a6c2cc85970d42)) (q (w 0x2dc3c786970d4e 0x1f261d2896e8f1f 0x1a942cc86990d41 0xc4405b86a70b2e) (w 0x1a5c24c846b08da 0x1e3c05b869b0f0a 0x1a844ac89508d33 0x1e3c34c869b0b32))) (q (q (w 0x2dc353859b0d2e 0x1a6615b8574816f 0x21f43c2c0710eb1 0xa1c14481c901fa) (w 0x2984549826b10b6 0xbdc0ef81ff09d6 0x2dc2b5834505f6 0x1e3c1a289fa8f1f)) (q (w 0x236e1f485488f1f 0x9e42b749598ade 0xa3407e826492b7 0x27f642d89fb850e) (w 0x28de3148469146d 0x7fc53081d313f9 0x27f605b895b05f6 0x148e2c885870a45)))))) (q (q (q (q (q (w 0x290c3c789fd05ed 0x3cc0b7478f816e 0x3cc584889093fb 0x74c128828d0bd6) (w 0x2dc169885b14c2 0x11a42bf4a8183fe 0x1a7c27d8a810c52 0x105405b858705f6)) (q (w 0x1a8434b82f7058a 0x2a2e55380b69503 0x22b62c685871159 0x1a8c05b8291082a) (w 0xb541518a60952b 0x161c4724aa784e2 0x2b9e03f816e958f 0x2a02576cac70d45))) (q (q (w 0x1a9c3c786a5152a 0x2a064fe860a8f1f 0x2a0254ac17f14d9 0x216c314807f0316) (w 0x17ac1288a6105a6 0x12341cc83a30d26 0xbec0ff8587091e 0x1182540c0b705ee)) (q (w 0x296402180dd07ca 0x16dc079801b10fa 0x216c4e6813902d6 0x118c234862905a6) (w 0x2bf642d80b690fb 0x15c413c88cb14c1 0x232e17b82fb03fe 0x5bc0ee809d1525)))) (q (q (q (w 0x108c30580f50252 0x2bf446586a5114a 0xbec17b887d1502 0x1a5c35386a1016e) (w 0xa74530478f8f1e 0xe8c2f5824b114b 0x161c17c81db091a 0x81405648cb816e)) (q (w 0x1a4c15a807f14c2 0xe6432585eb0c16 0x2a540c7818b0726 0x2a9c314848f091a) (w 0x161c46582f104e2 0x26c12e448d816e 0x4e44e681570402 0xbe40ed8a8b0c96))) (q (q (w 0x118c234887d0c52 0x123635080b7091a 0x290c352842314d9 0x1a9c3c780b7091a) (w 0x3140cd448d8d2e 0xc8c208464b8042 0x1e3e2348a4a8d27 0xc8c20883df0ef9)) (q (w 0x108c448487d92da 0x251628389449197 0x2525c22f05d9 0xbaa536c1310266) (w 0x16c214ac295059a 0xc422d8c2290456 0x68a540c47708ea 0x15d2545c2290456))))) (q (q (q (q (w 0x2a5619e81e103ca 0x88a57ec86f1205 0x9241104b0180f2 0x2c26116899a960b) (w 0x5c258fc23d0441 0x130a590c13f01d6 0x21c1c84b23836e 0x2c9e1d8849e964b)) (q (w 0x8924aac3e712a9 0x88a594c22311e2 0x6f42624b2b8492 0x2cbe047838e965b) (w 0xbda598c3b3093d 0x296a599c2d3055e 0x297c4d94b358496 0x2ce616982f6966f))) (q (q (w 0xcf259dc5a90b29 0x2cf605480ad03ba 0x2c40f28349137d 0xd3e1a784f4967f) (w 0x17a27ac1bd043d 0x17e0a98155040a 0xf9c5718a670895 0x2d0616588e694cf)) (q (w 0x133c1d3890f0cc1 0x132c2f3891d0622 0x1ec04683d10f56 0x19d44fa801b003a) (w 0x1f9c1908391007e 0x2444412888907f2 0x63c31244cb88fa 0x1ddc5428880921f)))) (q (q (q (w 0x102c20a8ae50cca 0xf4433089110702 0x199c41288890622 0x22025a1c1b70cc6) (w 0x199446b84cb0ed2 0x10543a98ae508c2 0x195c41288890b0a 0x22f41538382968b)) (q (w 0x30433a813d0c4a 0x15d429f83ed08c2 0x133c26886650fee 0x103451e888114a2) (w 0x13ec5a189f5168a 0xf44333891f0cc6 0xebc1da83110cc2 0x22242c283930752))) (q (q (w 0x22f632b8911104a 0x1d423080c10ce9 0x22243fb838d07da 0x10344f689110fce) (w 0x121c52849f5904a 0x13442c288d7145e 0x247c27d86630cca 0x1f9c4408657090f)) (q (w 0x198441288bd1222 0xc4433388bd13ea 0x2b9424349f59112 0x1f9c440865713ea) (w 0x198441288bd1222 0x1892243c8890cce 0x19d4475813b0596 0x27bc4e2864d03de))))))) (q (q (q (q (q (q (w 0x2444230891f025a 0x19345a0891e91d7 0x118c56786250b0a 0x121c3b2891d11d6) (w 0x22f433088890cce 0x2444412895d1222 0x7bc2794487917a 0xe324aec4f911d7)) (q (w 0x27d645e891100ea 0x2946191807b0715 0x11844da888513b9 0x1f9c440858b0b1e) (w 0x209448883890626 0x178448f4b419112 0x4ec32686251687 0x24743338b41025a))) (q (q (w 0xf5c243838d0102 0x121e41288bd1222 0x294424389f50ce9 0x121e45e8911104a) (w 0x27d6191807b071d 0x29462c5858f1631 0xe3c1908881110a 0x2c664128911117a)) (q (w 0x1a1446881b90999 0x247c56181b70c9a 0x2b94040891d00c2 0xe1c44483550816) (w 0x27d433a83d71632 0x121c1ad8825117a 0x42433a48d19222 0x13c258cc8250202)))) (q (q (q (w 0x20941908881110a 0x19843338911069a 0x2d16243891f11a2 0x2b943328a850cc5) (w 0x2d1e1eb840b082a 0x22245a389f50ce9 0xd6c1aa88bd104a 0x234433084871222)) (q (w 0xff25a3cb450cce 0x19d41988ae5036e 0x2444412888913ea 0x2d245a388809693) (w 0xd541ad88d1168a 0x121e48888bd090e 0x22f64128b190825 0xe443a9803f08c1))) (q (q (w 0x22f4468c35b0712 0x209420589111112 0x12561c98494917b 0x14c41bc820100b9) (w 0x17427c88f280bb 0x11a44738661092a 0x179c31282cb031e 0x235c484405d8b0a)) (q (w 0x189402e8ae5092b 0x118409d864d0cc6 0x199c24386571112 0x24441918675123e) (w 0x17641288bd082a 0xb2c47388c70cc1 0x18941b988850c9a 0x254c1f38acf0622))))) (q (q (q (q (w 0x1614203805d08c6 0x199c444858b0b1e 0x22f418b8313123e 0x103202ec911104a) (w 0x176412805d1632 0x1254463caf10ad9 0x163c20384b9099e 0x189418986670b16)) (q (w 0x20944888317159e 0x221433186571112 0x239c5a08660892b 0x1934165849512a6) (w 0x118c48f86670b0a 0x22f418b8acf0c4a 0x115c44488251222 0x8942f0891c892b))) (q (q (w 0x162c2c784bf0372 0x1894333864d0626 0x4f4022803f110a 0x17424a8461025a) (w 0x244202ec8bd123e 0x13c4330449594a2 0xe041c38885092a 0x244445e805d069a)) (q (w 0x1fda02ec91f0cce 0x14e224ac96b153a 0x147a484c58b11ae 0x1f8a28fc58f0b0a) (w 0x14e40f685450a86 0x7b62c5858f09e6 0x14e6043808d0ce9 0x147c26a84d303d9)))) (q (q (q (w 0x191c444831106be 0x19341e886590ca2 0xe8c48f866709f6 0x198432b84870bce) (w 0xf344128663110a 0xf3c1c441ed80ba 0x24240f683170866 0x198c1e689111112)) (q (w 0x17422c8825110a 0x24744ae837883db 0x27bc33a8087006e 0x2c3c18883a7071a) (w 0x114422c864d03da 0x247c48888890b1e 0x17444283d107ae 0x192c208405d904a))) (q (q (w 0x235c2b041ed8816 0x7b420a8ae50cca 0x6dc26184cd099e 0x22242c585850cc6) (w 0x209402e865d0642 0x121e488835b06aa 0x1d4c33a83d708c1 0x1f9c44481ed003a)) (q (w 0x244441283210722 0x17432e84870996 0x6dc26644cb8cae 0x244419084cb09a7) (w 0x132e412805d0cba 0x1974412832109a5 0x247a26ac91100ba 0x163c2c9864d119e)))))) (q (q (q (q (q (w 0x132c043891d00c2 0x209419084870722 0x6e4488805d0cba 0x234458c405d89aa) (w 0x27044448321147a 0x1e32243c911104a 0x13da265c58b0b1e 0x2d0c31a44d583de)) (q (w 0x1ac438a812d0276 0x1a1227bc05d08fa 0x7f411045438702 0x224a294c8c90a52) (w 0xe0a2a2c1ab047a 0xa2440c82911356 0x14a42a281f50442 0x5cc1658689070a))) (q (q (w 0x4ec27b8635123a 0x1c3c2a18461018e 0xf9c3898541145e 0x164c206841515ca) (w 0xc2c38883171112 0x208448c84871102 0x244445e83230cea 0x11f43588715104a)) (q (w 0x238227bcb1900ba 0x28b2294c46308e2 0x2214189858b0b1e 0x10a445e84871102) (w 0x16145464543904a 0x18c46f46478596 0x93448e838303de 0x14bc0ed800b047a)))) (q (q (q (w 0xed42fa857b09f2 0x18d416586470e1e 0x151c230813d138a 0x16142b688c70a7e) (w 0xd6c2a184290e2a 0x17423e88251222 0x277448f84f71112 0x2214189858b0b1e)) (q (w 0x150e45e84871102 0x17423e85850a51 0xd4449445298a82 0x207411285c9123a) (w 0x12e425f84d70372 0x24441bd858b0b1e 0x17423e87070dae 0xb2c2be857b06c6))) (q (q (w 0xfc022813d0c6a 0x1c4c2a0852908c2 0xd6c38a86b10a86 0x247c44284f70066) (w 0xc4c24388810b0a 0x11f43888911117a 0x20121a8c3db00ba 0x221418984cb0b26)) (q (w 0x1ac416584871102 0x17423e88bd0e2a 0x4f409d867486c7 0xd541918acf08c2) (w 0x22f418b83510622 0x132e4888889104a 0x101c24a875f0971 0x162c2c7870f06c6))))) (q (q (q (q (w 0x121c44088850626 0x1ac42658635025e 0x244445e831706a2 0x17423e8889104a) (w 0xa3c063846086c7 0x12fc26781b9136a 0x21c33a8b190972 0xe9c1c68b43123a)) (q (w 0x132c31a812f06c6 0xd5438a88850d62 0xc8c18b83510622 0x162c2c788bd0626) (w 0x11f448888251112 0xd46243888100ba 0x244444485390ef9 0x209420183d107ae))) (q (q (w 0x251438a436386a2 0xe243a68393090f 0x24442c2835b00ea 0x11f448f83630806) (w 0x12fe412835100ba 0x1d3448f8585090d 0xd8e02e847d06c6 0xd8c1c984590711)) (q (w 0x244425f867500f6 0x20941a8840307ae 0xf4448888890efa 0xd8e1a888250806) (w 0x2204442858f1245 0x6dc1888669068a 0xd341aa877b123e 0x22241e883630e1e)))) (q (q (q (w 0x209402e847d1222 0x2c3c3d844bf86a2 0xd8c38784bf0712 0x11f448888890806) (w 0x20941a883d100ba 0x1d34243891e86c7 0xe4400d8675010e 0xd441eb85850822)) (q (w 0xea41c98363104a 0x11f448883a70e1e 0x13ec28f448780ba 0x222424a87150ebe) (w 0x1c3c412835107a2 0xc8448f805d08fa 0x24441c983a7090e 0xd441e8831106c6))) (q (q (w 0x1ac2243c889104a 0x247c44284f911d6 0x21c01b891d06f2 0x1f9c1c686751102) (w 0x163c18884870ef2 0xf441eb89111112 0x17423e882506a2 0x7bc486448786c6)) (q (w 0x21c48e891f0d62 0x18400d83af0cea 0x10441c883890e1e 0x24442438317161e) (w 0xd441eb805d08fa 0xd4202ec363104a 0xd44228805d08b2 0xd4607f883680bb)))))))) (q (q (q (q (q (q (q (w 0x25821b1c0ff02d5 0x30c0cf447d81fe 0x12fe0108b28890f 0x132e11280451651) (w 0x249226bc7b9071d 0x5bc0b681050282 0x11f63f8805d08fa 0x104c20683390655)) (q (w 0x249228fc3d709ef 0x14a602e8141027e 0x118229cc2371335 0xc2c1f3854386ba) (w 0x70c59445c9889a 0x19460e2828c8c8f 0x89232cc36d08c1 0x14ba33ac19d0336))) (q (q (w 0x21458946d783fa 0x1d7e0c689988e0f 0x10423bec0cf0249 0x1ec6191896d07be) (w 0x5b23dcc14111d9 0x1741bd85b711aa 0x20160458a8e8fc7 0x1ee602e87e30f72)) (q (w 0x1fc23f1c3270999 0x992410c05d15ba 0x2096147828d053a 0x59c00f845d0825) (w 0x11f441085298a52 0x11f63dc805d0fe2 0x1ee630980ff0c11 0x59c08385b70fdd)))) (q (q (q (w 0xc84266482180ba 0x221618e83109103 0x4fc22f89f70f99 0x22260b6816f0282) (w 0x1fbc45ec13f0b6d 0x1743f888890116 0x208223ec47d08f2 0xe0a3f7c05d0116)) (q (w 0xb64113822d05f2 0x4e40d381a91256 0x3c0f787ef02d6 0x1fc045866b0bba) (w 0x11f41a88931010a 0x1723f7c06100ba 0x14a63f7847d0a52 0x14a40b5801b1041))) (q (q (w 0x41c0b7452980ba 0x17423e85290fdf 0x754132828880bb 0x11f651181cb035a) (w 0x17b2294c22f0fa1 0xc5c24a47f18462 0x15d426785209043 0x235644e8728919f)) (q (w 0x12ac2568b030e31 0x253c26b89c091bf 0xcec20844d78642 0x19c10848e1868a) (w 0x11f400e8a2291db 0x7400f84cc9213 0x2446117820e921b 0x1f3248cc0cb0819))))) (q (q (q (q (w 0x1bf248ec10301fa 0x40c243491f928a 0x249a491c28d050e 0xcec1c7431b8636) (w 0x1312492c3ad14ae 0x74c47d492789ba 0x40c0e581ad0356 0xcb2494c289050e)) (q (w 0x11d41e943ad875a 0x1282495c49d0942 0x184108499987a6 0x12743e4849e93ef) (w 0xcec1964a5180ba 0x2b7659e844e953b 0x5b2578c3390659 0x219c1964b13826e))) (q (q (w 0x5b40018707008a 0x14ee252853a8e0f 0x142c2d3839d0ed9 0x19c03785e68edb) (w 0x194c03185f09633 0x218405b4b199632 0x17421787fa967b 0x2d0e18a837e9683)) (q (w 0x58a5a2c39d0a49 0x169455b4b4780de 0x193c0c185ee9693 0x4bc3184b4b8d8a) (w 0x18fa5a6c6ad0ca6 0x2d3e35c8661025e 0x193a5a8c5a70e89 0x1af25a9c6c100de)))) (q (q (q (w 0x183435486b10aee 0x17fc12286d096ab 0x2c00385c496af 0x8e40034b598e4a) (w 0x8e45ac4b5b847e 0x8e43d24b5d847e 0x1acc00647a5847e 0x2c003866a96bf)) (q (w 0x2d7e5af8b618d66 0x2d8e078808902dd 0x87a5b2c13f1045 0x2c003819d0336) (w 0x87c01f8a7c96cf 0x345b34a7d8442 0x1c00585bc96cf 0x2da632d800d0cb6))) (q (q (w 0x2dae15288090c99 0x24f25b6c00d0fb5 0x2db249ec58d0b0e 0x2db636480070016) (w 0x20245b582df0d51 0x2243ed4b6b854a 0x2b1e2348ac696df 0x14bc299836f1191)) (q (w 0x20c04481a896e3 0x1b442a0853a96e7 0x1b4c365858d04c2 0x2b1a29dc2a5055a) (w 0x14ec1474ac78596 0x2dba29dcb6b01e6 0xb843544b6f8106 0x3245b74b758d1e)))))) (q (q (q (q (q (w 0x72a5bbc16b02de 0x2de60b7890b011e 0x1f6c17081c30d1d 0x2c840b881410d52) (w 0x2d945b74b2181e6 0x2dac590801d0396 0x14ee29d81d5054a 0x14ec15281c516e9)) (q (w 0x2c8619280268a77 0x1aa25bdca6b0651 0x31c2db4b7d854a 0x2dbc5c0c28f16ff) (w 0x14ec5be82e10d1e 0x2dac07982a516d6 0xa943668b6b13fa 0x76c0ea821e8a77))) (q (q (w 0x2dee5bd84d296fb 0x14ec36a4b838d96 0x150449e453b854a 0x2e160b58b6a927b) (w 0x2e125c3c08902e1 0x1bba5c2cb6b01e6 0x8925c4c39b0746 0x5044994b8b8386)) (q (w 0x1ad448b85ec971b 0x16442c386bd0d72 0x2e2c5c6491785b6 0x2dac5c2853b05b6) (w 0x2dac09f8b84971f 0x2e3c04480830cd6 0x1e745b5853b05b6 0xb6c5af4b8f8a76)))) (q (q (q (w 0x2e4e04482229723 0x2e440fb879d0386 0x2dac29d829f0552 0xb6c4994b91971e) (w 0x2dac29d8b85008a 0x20b229dcb91171e 0x182a5b5c107027e 0x18125c2c6290316)) (q (w 0x2dd25c7c6430846 0x5045b54b758f3a 0x2e4647084ec96d7 0xdfa5cac9510a65) (w 0xce42e44b97873a 0x13d22e4c3d70826 0xaf40d581db03ea 0x2e660e2828f04d2))) (q (q (w 0x27025cdc0cb04c9 0x2dac0b54b9d87ae 0x2b7a5d0c107173f 0x9a41474adf800a) (w 0x14ec5ba82bd0386 0x7545c98b749747 0x2d825c9c2a303b6 0x144124b6185aa)) (q (w 0x41c5d08b931746 0x7449f8946904b 0x20965d08107104a 0x2dd449fc1c31445) (w 0x2e840028825054e 0x6dc2624825820e 0x2e9621187909727 0x56a1b1c13506c5))))) (q (q (q (q (w 0x2e9e23b849f06e2 0x22403e8083001d 0x2e1e0828b869753 0xa3a5d5c1071059) (w 0x1dc4164bad8386 0x27625d7c10700e2 0x108c45649d988d2 0x16442c38524915b)) (q (w 0x2ece15b82fa9763 0x2ed627d85870af5 0x22fa5dbc4fb0cbd 0x2ee62c3849f08c6) (w 0x27662c9858713b1 0x24345ddc1c70445 0xee41df8310977b 0x6c0108222977f))) (q (q (w 0x2dc0e2865c9783 0x163c2c885130a1e 0x15c41a28a289787 0xc1c5154bc58ade) (w 0x28ae5e2854907d2 0xf1a5e3c50d0a49 0x196c4bd4bc98616 0x88c02081f49797)) (q (w 0x7540d58b7d179b 0xb409141d583b6 0xc1c4a88ac896fb 0x2f4626e852e979f) (w 0x19525e9c9510931 0xf041884bd58816 0x21c046848697af 0x2f661118287051a)))) (q (q (q (w 0x12e25edca9b0cc5 0x16644a144b98aa2 0x78c1a284ee9287 0x118c2be4bdd8ad6) (w 0x2f86286859497bf 0x2f8e1d980810719 0x210c38a85a10e95 0x264c3eb86c49087)) (q (w 0x264e15382868faf 0x18325f2c53b0249 0xb625f3c6bd0836 0xd042774be984f2) (w 0xa3410c82fa97d7 0x2fb6083882502de 0x87617d82810439 0x20565f686f91029))) (q (q (w 0x105424e845702d9 0x182420d85da97df 0x6cc103889297e3 0xa3c46281c517e7) (w 0x3f42db80c7026a 0x91c17d82a717e2 0x20c047807d0792 0x25d42508bef0112)) (q (w 0x40c5f84bef882a 0x23c383816f01fa 0x91c12282a70792 0x20545f782f905ee) (w 0x12744ba84a117da 0x6e44294707882a 0x7fc42584bd16d2 0x196c17b82fb048e))))))) (q (q (q (q (q (q (w 0x8760f8821c897b 0x103414081f9043d 0xa745b4823905f2 0x19542058313097a) (w 0xf8452386650836 0x196c303831107da 0x12744ba82e30e0e 0x24f433144bd882a)) (q (w 0xa4415386650cce 0x2f52383c65d05f6 0x15d4332841b08a2 0x1c1c11c8b69053a) (w 0x219420a86070cc2 0x115c10c816c8e0f 0xa7417b826b050e 0x19cc0068bf0902b))) (q (q (w 0x7fc40a8b5b0016 0x214e18482f705f6 0x22408181c3004d 0x5bc11c821c804f) (w 0x1f3210ec0830016 0x9c45e821d17e2 0x2fb45518853053a 0xd0419b83430e0e)) (q (w 0x127425e8309077a 0x9e17184150942 0x2c006819b1245 0x9e40ff8b5b16d2) (w 0x22742b882f705f6 0x106c30a44bd854e 0x10643894707882e 0x1c0a383c7070c42)))) (q (q (q (w 0x184a429c66517da 0x181a5eac6f70846 0x2f545f686570846 0x9c25e870710a6) (w 0xbea013c2e3082a 0x214e11f84bd8546 0x6b44fd4027804e 0x1b0c20d86d293f7)) (q (w 0x6ec4fd88250556 0x1f6c5b7875893f7 0x2e0607e8b8097db 0x2dbc0b7810317d9) (w 0x2d0c3604bed9702 0x1b2c0b78b7900c2 0xe4c5f681c50502 0x1b0c20c86c50942))) (q (q (w 0x164c2c88415104a 0x12741a081ce96f3 0x10320e7c4a112ea 0x15d25bbc10716ee) (w 0x1b4c3628571039e 0x2ddc361841b0832 0x1b2430789fb16f2 0xb6c20a80271012)) (q (w 0x27ee1378b9a804f 0xd04275852b0441 0xc1c18583c896ef 0x231c4b5849916f3) (w 0x4fc0a0819a97db 0x1c0a5f8c17117df 0xa1a5eac70717aa 0x27ec1444bf584de))))) (q (q (q (q (w 0x3242064bf7881a 0x2fee08085bc97f3 0x2ff6236835908c1 0x28025ffc35b08c1) (w 0x1c42600c40b0676 0x87a601c61f0832 0x30c1324c058082 0x1eaa603c28d050e)) (q (w 0x1a9420d8695020e 0x128418883411546 0x1a6c20a8a5512ea 0x291c0838bf68837) (w 0x106435286951486 0x182c20d86970846 0x10540138b7510b6 0x2982013c2e10b0e))) (q (q (w 0xbec0ff827703ba 0x3cc5f2812905ee 0x106e29d841516ea 0x5bc05e80830335) (w 0xa3414481c317ca 0x106c29d841501e6 0xba20dc02705c2 0xd0c2504a438686)) (q (w 0x2f9409580f7005e 0x8e41228b6904ee 0x14ec17b82fb047e 0x105c551866497ef) (w 0x3ec01786550692 0x9dc5f2812b01ee 0x8fc11c824516d2 0x195c29d82f705f6)))) (q (q (q (w 0x193c013841517ee 0x106c42d82db05c6 0xb541698b68804f 0x2f9660282228837) (w 0x2fde18289b30fa9 0x30161d883c31631 0x30260ef81d90445 0x2dde54e8b77071d)) (q (w 0x2dc2492c3051249 0xcec2ba4c0b89d2 0x11242b64c0d8816 0xc24258830f095a) (w 0x179c0cc8656981f 0xe8c5e3479b8f36 0x304e4b484a09823 0x97260ac12f0bc1))) (q (q (w 0xb0260bc951177e 0x165260cc2cb025e 0x144c3cc4c1b8a26 0xb1c0c882ec8f33) (w 0x307e2168954983b 0x28a2282c4af0a09 0x14644224a29895a 0x2476083891c908b)) (q (w 0x266a3cdc79b1695 0x16644a2499b8b3a 0x23962cb88e49697 0x2a0a473c59911cd) (w 0x4245d64c2181e2 0x2bd61848af4975b 0xa52246c05d0919 0x169456b42958b2e)))))) (q (q (q (q (q (w 0x2d162858b4495af 0x19f2606c4331819 0x169c29c467d8616 0x244616e89108a73) (w 0x2f120e7c4ad039d 0x6443c74bc5913a 0x302e0d58c0a8f1f 0x268a400c0031001)) (q (w 0x6cc4db4c238b2e 0x26be18289ae936f 0x15f253cc5a514f1 0x16642924c258b3a) (w 0x240e2cd8902984f 0x279a614c2dd041d 0x141c4a149e78902 0x30ae2d084929287))) (q (q (w 0x8d23c4c2dd0f11 0x168c47b42358b1e 0x233e2cc88ce91ef 0x2b5a47ac2db11e9) (w 0x144c4754ad788f6 0x22fe2cf88be91d7 0x2c225a4c47b1691 0x6cc2a24b098b3a)) (q (w 0x11ee23d8a788a8b 0x1e2253cc59b1595 0x160c11a47898b4e 0x2b2e4908b76846b) (w 0x191247ac5a911e9 0x50a5bbc71502f2 0x1ada0a1c003000a 0x1d5a616c6b50a1e)))) (q (q (q (w 0x2d9c53047578a12 0x14cc29884ad040e 0xbe43fe82a3185f 0x30c61c982e105f6) (w 0xa4415385670d49 0x180a619c58d0b0e 0x18c261ac6f50736 0x7d261bc5e50736)) (q (w 0x8840248c3983fa 0x30e261dc08f12ae 0xbd261cc21f17ca 0x2a741c44c3d853a) (w 0xa8c14e8b66987f 0x310e4b78a469883 0x2b2622c3051191 0x8840fe81f50076))) (q (q (w 0x1140b64c4780fa 0x312e04182211893 0x98c27682a10511 0x31364648b6d060a) (w 0x13b4627c96f0941 0x2dd40dd81c50d92 0xd142504c5185b6 0x3f4626850118a2)) (q (w 0xe6c3628c4b0fb6 0x6ec0e18c470bde 0x30ec61c86c1038a 0x20241c985330a62) (w 0x30c661882db16ea 0x12ea61dc0fd133d 0x16442c684bb899e 0x1b34252852f0d96))))) (q (q (w 0x1b4436582230372 0x8840e281f503fa 0x245ba82db0446 0x16445a186ca988f) (w 0x1b040308c310b26 0x2dd44048c47011e 0x6dc5354c4b85b6 0x714194c4d30652)) (q (w 0xfcc623808f1896 0x311e404800516ea 0x7140b8808f09ed 0xa2449180cb018e) (w 0x3f462386c3104a 0x202416d80050012 0xc4796ea 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,15089733908562725388294),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(19,5973205051),(46,1835103),(47,66498447057536491931697290),(72,62871780463815627174445190),(91,95663820357678),(92,66498742214450520209424524),(138,66498926681891257304948876),(161,86871888846983),(165,121508115734677),(205,91819019944070),(206,94018043199622),(207,98416089710726),(208,124804368777350),(209,14905419600110310195234),(210,92918531571846),(211,95117554827398),(212,99515601338502),(219,227),(229,1035923583082487942),(231,134705812611288),(232,127008761307271),(234,12416573609),(240,109413823348873),(243,70124486732194071539032209),(246,972895730300936330),(249,11678351531),(250,11544125578),(270,68915892971990466314887307),(281,123616834470152191827386402),(282,309521584070648515997811310680),(306,12081062034),(330,4612230989720588820512),(359,1012672734756945604285477224482),(385,14794739153262386675778),(397,1085481323139809415),(404,1040449175492542598),(408,1040450275608486035),(414,109412682498185),(423,4058770143805031686186),(424,14429708435),(425,1486246156249423882),(433,118208171581587),(449,12885680192),(470,72846267097940547285344390),(487,1121521666038046921),(489,1026944424327389391),(508,1040449725315375251),(510,74962256293719262833090758),(525,7121294485151041167390),(538,1026940026482163865),(547,1121523315305160857),(551,8301967189356127182993),(557,932356186829086879),(573,531486884946894910),(574,1035923581874356358),(579,98416425255046),(580,4722884455657577889854),(582,1080987068824666158),(586,75264487744119319828267208),(595,136355079839911),(596,13282155690358707970088),(604,4243246590093725286470),(605,8596714223584733315110),(606,12953452713),(607,788212957448323207),(612,75264192600716640591208646),(613,96218408771726),(617,15503769766),(618,4058765635257266298927),(619,8523422700980246069390),(620,16443408573),(621,13282196222757367775272),(629,1080992019110232232),(630,1117020816129196200),(631,1117024664621220008),(632,563012083009732682),(634,1040428282691272873),(635,8486470663288824971398),(641,16108069036),(642,15906611372),(654,1121523315976560841),(655,8486470661086043594886),(657,508966136889991216),(660,38689795484595757036986400),(668,4612194960923368357905),(669,12416393279),(670,38689205188786497910145055),(673,8117513261617339646090),(674,9150670557827942441133),(676,16443408564),(683,14352107386729908715606),(690,15101198493),(699,136904298733721),(700,16711688380),(725,14351864145614343323654),(726,8486466158039661658246),(727,14942159955973048975366),(728,117269494144196338226946082),(729,15089887040847405711394),(730,3186967),(731,10671571091),(732,15053083661530871677014),(733,96217939001483),(734,711649014735487006),(735,2028448957264014187361744988487686),(736,14942313105852063088706),(737,1035908187906162790),(738,80273610948722),(739,15052993570294320398402),(740,41210611666414574447604504961240686730),(742,72846340947973834312122568),(745,1080944184179867760),(746,9187564044325960188108),(748,702641815480746012),(749,1116972981198831736),(750,80273610948714),(751,562985691509096496),(752,4612167936026263920666),(756,508960089509019662),(772,684627416971264024),(787,7896143326083057836171),(803,96216798019719),(804,391845605254864921),(805,116009685147786),(808,127005942472854),(812,945870834471878810),(820,1085494518957662409),(821,80273610948666),(823,1085491219147604166),(824,927821796849270862),(825,963869287847886934),(826,788210208669253766),(827,125903880405126),(829,3579024168757156331537),(830,123708951339206),(832,4722897966456460001342),(834,74962293182703809416749256),(836,74962293182703809416757448),(837,98967590600828),(840,7121258450306439741580),(841,972895730904776839),(844,1121523865061171369),(875,1085495065357689003),(899,1117015863091470423),(934,8264925050529462878257),(935,864786795631353905),(936,126457662546031),(937,125359158403281),(938,113813011112078),(939,544997684231815238),(940,10671472779),(941,131956831797359),(942,38688024583651682209234961),(943,4722659249284238778385),(944,9150621011629736509529),(945,9150666047626010296409),(946,932357836364963985),(947,38689795484596856347164689),(948,4722911482203815600216),(949,436897547735801887),(950,508963937799643153),(951,3468280637427441385486),(952,8855473062466563088465),(953,4722897969754994884670),(954,10066796595),(955,74962256293719262832951494),(956,972895730972352647),(957,1026940026280878283),(958,7969822188495894134931),(959,38690090848701209583083568),(960,1026937277300465809),(961,8412670174545636294795),(962,10671497355),(963,7711315536895518900256),(964,508942495779250208),(965,6825871834553210798168),(966,53802733527558347222171718),(967,4612122919274195460125),(968,4169401061505165893649),(969,8412683683694915035271),(970,136354878636151),(971,131956831281259),(972,3947882487389555646478),(973,1008911880251637793),(974,11677474879),(975,1013423728900579470),(976,118208171557006),(977,1035923583082487945),(978,68915892971992665942253714),(979,132506722082992),(980,109962371203209),(981,118211527385238),(982,7933005284633293947047),(983,38690090871220856651710520),(984,968391031765778567),(985,596757225119620152176533700742),(986,38690238206454625577926688),(987,1085497268139466959),(988,48060409819999336426815512),(989,127558852821167),(990,68311392898444387619962926),(991,1121523864993988761),(992,4722659249833994616863),(993,1121528813870399686),(994,123709018415257),(995,132506252411087),(996,9187505493132019638479),(997,113811198828698),(998,963850593868234838),(999,64683988425961073888247894),(1000,4722659249834732945440),(1001,132504104665257),(1002,132506252411081),(1003,15033958529),(1004,80273610948732),(1005,864771402066083904),(1006,1008886590141939808),(1007,103915929870492),(1008,106115221586076),(1009,1040455773166289031),(1010,1026944424931369167),(1011,1040449725382910154),(1012,914336286801248320),(1013,127005405601962),(1014,67705712620638843091812430),(1015,14429708430),(1016,648580472641036335),(1017,1035925782508257414),(1018,1035923582478344326),(1019,75264635363109006095352008),(1020,117658348388447),(1021,117661569892447),(1022,12953493680),(1023,7822338331537795268742),(1024,515043509754858294182025461899),(1025,7895922621109584519247),(1026,13892837511),(1027,136353804157047),(1028,105563719983163),(1029,869282149525782664),(1030,792729753295634571),(1031,106115489980589),(1032,127005539819670),(1033,1121530462063755417),(1034,8154330174825386336415),(1035,113810125045899),(1036,8412584589658162380947),(1037,932341891634380959),(1038,14315123807345938333762),(1039,1117010365936230430),(1040,5050914272049770234129337491775687),(1041,87421510426771),(1042,118209916428351),(1043,118761685434515),(1044,7084265876919165763648),(1045,716150965162065966),(1046,82473171107974),(1047,788217356300238987),(1048,932341340804694166),(1049,136352327721024),(1050,117660630048832),(1051,10671538323),(1052,136352327803005),(1053,1121524408642306150),(1054,1040449725382910094),(1055,869292043183980590),(1056,9187528005075795230806),(1057,16644833409),(1058,1121524411997741135),(1059,121508719665298),(1060,132504104698029),(1061,8523422688884410425519),(1062,963865988372881454),(1063,125908443971679),(1064,68917073707744516361486534),(1065,12953444521),(1066,1085489020191482032),(1067,8154433764214355206280),(1068,1013416029702004872),(1069,11678236735),(1070,10603716655),(1071,954867036932235413),(1072,927837191353917486),(1073,131951999442974),(1074,127558852591791),(1075,127005338452110),(1076,8301953677456122576942),(1077,1035941174596984862),(1078,113260301770782),(1079,85766269542459),(1080,1035913683047817277),(1081,85769557909565),(1082,927847083804196911),(1083,8892344067255361183910),(1084,1117005967889727583),(1085,1117010365936238687),(1086,8412683685340961161351),(1087,7084252354570109820987),(1088,1040455773166624934),(1089,86868331618334),(1090,8523422700980582056135),(1091,116560246309013),(1092,963884130382233686),(1093,4058499894839288782862),(1094,1085495067303862445),(1095,972895731307430035),(1096,4169401061505165950993),(1097,74962293209726508034556072),(1098,16107036775),(1099,16443138194),(1100,14362271847),(1101,1035914786183626779),(1102,16711983288),(1103,132505715417264),(1104,72543814295617704243101838),(1105,16107552879),(1106,7121276474052006182958),(1107,123152752181295),(1108,123156980162656),(1109,1080987070167130256),(1110,37783396492990287110930457),(1111,1040445877024571527),(1112,4611978786491785805853),(1113,126457998590099),(1114,38690090871222504845148185),(1115,7084382987553988771984),(1116,1085497267669557424),(1117,4722929496600915484701),(1118,1302675),(1119,4612231017211802509404),(1120,1026938926702100680),(1121,65289669010057027776749704),(1122,103916265373852),(1123,1121523865866707160),(1124,15906472108),(1125,36574175444404033942659089),(1126,4722929492202868924445),(1127,616559428347343398083524132912),(1128,8412692694193309008011),(1129,123709555384531),(1130,15369437304),(1131,1116979576859156510),(1132,6530642832140206915598),(1133,16443449524),(1134,977373487780929670),(1135,125908511481958),(1136,128107534688406),(1137,4722929496601250979869),(1138,563016481593065532),(1139,563012083009683516),(1140,936862532081139847),(1141,486447590205251631),(1142,33248374904215516744040465),(1143,8486466158035635101830),(1144,11879669898),(1145,563009333425307708),(1146,41377110001486067257503549450413891616),(1147,596758433233301061579059953696),(1148,936862535705477262),(1149,7121271973751182164124),(1150,72844901903755158689751196),(1151,1085473625417785500),(1152,1116988373153439787),(1153,563013731605774365),(1154,1085492868750647503),(1155,1026944424864309452),(1156,1035923581874356367),(1157,113810125013127),(1158,127008760782983),(1159,5829873742162616893457),(1160,4169459592354651783182),(1161,38688024583653332080656413),(1162,3505174140419945242649),(1163,614090803520876339683859619888),(1164,972895729025728659),(1165,7121240445803803050014),(1166,87421308977238),(1167,64682254278877612092293168),(1168,96218677321870),(1169,101166211129482),(1170,132505044328590),(1171,1121528813870399654),(1172,69520355899813829081817244),(1173,1026944424595808413),(1174,125359426830543),(1175,1085491220020134095),(1176,932332543839166510),(1177,716157562165182522),(1178,8006823787225169404044),(1179,9150449853405299318936),(1180,1080959577744744497),(1181,1080943079768596527),(1182,37783396492999085888364600),(1183,96217334956167),(1184,8412728726839155613899),(1185,563012083009781840),(1186,4722929494952654798896),(1187,118211594215559),(1188,1013428677844312214),(1189,1026942225639629000),(1190,68917073721254765286482070),(1191,1040449725315760270),(1192,1085492869623087313),(1193,8412710711340798976150),(1194,1026944424931434696),(1195,936862535503962271),(1196,1121523865128206516),(1197,1121523863249158325),(1198,8744252145727787458607),(1199,136904768684244),(1200,87421241942158),(1201,87421510361227),(1202,118761685868742),(1203,74962293209726508034818248),(1204,1026944424662982860),(1205,1121523865866666196),(1206,968389382498336903),(1207,1121521666642092236),(1208,4612231018861204095058),(1209,864749956622573611),(1210,15101264077),(1211,1117016417008984216),(1212,38690090848701209247350832),(1213,125359426871496),(1214,34156212967058508257304590),(1215,87421577486478),(1216,10671513742),(1217,125908444364895),(1218,7896134285344537362527),(1219,12953518253),(1220,15101296841),(1221,117661569466463),(1222,963883579619401744),(1223,963883581632667694),(1224,1080981572138434655),(1225,136902151127206),(1226,977398780709625990),(1227,38689795628729638756548625),(1228,1026944424595849423),(1229,562985691509030944),(1230,72544072599584777103098031),(1231,101167217688723),(1232,123709823754385),(1233,4722911481653858385982),(1234,4612217503663067480126),(1235,127007620407462),(1236,1121520016703504534),(1237,4464404833902378024992),(1238,4353940568632795340862),(1239,1035945575999725773),(1240,1121528813870252208),(1241,1026944424662892697),(1242,1085495068847743184),(1243,8892375597952793968813),(1244,2914864804417272758289),(1245,3468253615829677219862),(1246,5756068777307792465944),(1247,62871522110316104501043340),(1248,1040449725517127830),(1249,62871780463815627778539664),(1250,114363102093451),(1251,4722897959308023545903),(1252,4722911478904609554494),(1253,936862535235395729),(1254,10671595662),(1255,716157013214765195),(1256,5571448186699267104838),(1257,28412671625748202878320657),(1258,28412671639259001760432145),(1259,132506655146153),(1260,37783396411906800039993369),(1261,106115221495953),(1262,8596714223584733315142),(1263,1085495617328259256),(1264,1035925232752582790),(1265,136904768684201),(1266,38690238350587407785787421),(1267,3210012709596625575950),(1268,932332544376094859),(1269,1049453076279804105),(1270,118761685926023),(1271,114363102478471),(1272,118761685926035),(1273,136905573990553),(1274,968388282986668167),(1275,5276264235128024588326),(1276,12953452601),(1277,16443400371),(1278,10671562894),(1279,1085491219147604103),(1280,8486475169637500305608),(1281,132506722107595),(1282,8486479672687237652682),(1283,4722861935459813744702),(1284,136904701575337),(1285,616567892894588977933727752392),(1286,1121520017039089872),(1287,1035929081311772840),(1288,116010826219667),(1289,9187564043226314367183),(1290,127558852821161),(1291,136904701657257),(1292,8560329705974331457736),(1293,1040455772629418119),(1294,1121530463808970968),(1295,936862535235461255),(1296,557139516568069891033834291304),(1297,11141300370),(1298,534854176828931903333271257224),(1299,72544035462848368702373950),(1300,1080992019110232231),(1301,75264487744119317680521383),(1302,616559428347311871236395253830),(1303,544999334170386520),(1304,75264118786712700272099528),(1305,936862535503929483),(1306,35667259750294327170621519),(1307,3529525547017886042999998036426769),(1308,1121523315238314134),(1309,15101239504),(1310,1040450275608510671),(1311,1121528814205984976),(1312,4612217505313207337022),(1313,941344690761965702),(1314,4464404833902377828377),(1315,136905573990593),(1316,4353868498943659786262),(1317,38689795484596856615723040),(1318,4722803380417381130272),(1319,5571353593511147724826),(1320,1121521666306465887),(1321,8855220852092411035710),(1322,1013427025824710702),(1323,132506722107596),(1324,990879339733221515),(1325,106114684657821),(1326,127005942292615),(1327,123708816728209),(1328,810743601982406702),(1329,9187564043225576104141),(1330,38690090871222504912330777),(1331,596756922814346749776796188824),(1332,101167016583337),(1333,127008761258150),(1334,123615100291544634567647238),(1335,118209178165311),(1336,69521130771167260603170950),(1337,4722884457306241294398),(1338,783713756471443502),(1339,9187564041576107335884),(1340,4612122919273658318877),(1341,118761685827607),(1342,792729753094414482),(1343,9187518998982965002393),(1344,1026944424931295389),(1345,87421241925767),(1346,4612231017211802476632),(1347,7785057475544413298758),(1348,6825871803763126566944),(1349,122105197422654854925770786),(1350,4722929496602325114940),(1351,10671472775),(1352,136904298954965),(1353,8855306451275415355536),(1354,1121515067826962569),(1355,1026919683100868776),(1356,7379494858986439647366),(1357,4722884457306845331518),(1358,1049465171377447046),(1359,75264524642109967228846280),(1360,972895731106390183),(1361,136904768684225),(1362,12953551001),(1363,7121294494497963745326),(1364,72543851081001316046282896),(1365,132504104698001),(1366,132506990485680),(1367,1085495067505336465),(1368,6530723898583639613472),(1369,118761685827737),(1370,130305953980554),(1371,38689795628729638756933664),(1372,6825871803763126665248),(1373,127008090284167),(1374,8412683688093364576391),(1375,101165472858259),(1376,1085492869623152852),(1377,1085486821168218313),(1378,1085492869623152855),(1379,37783396492990287110955037),(1380,132506654998729),(1381,576949579437753854169768378502),(1382,1121515068766748853),(1383,125359158263965),(1384,132504104665233),(1385,1040450275608092807),(1386,9187505488183881703623),(1387,508960090381475872),(1388,136902151209136),(1389,87421241901083),(1390,4564057206447332929401241392496780),(1391,15503450247),(1392,10671595670),(1393,132506655072457),(1394,1121521666105204940),(1395,113810125013137),(1396,8560329705974532849870),(1397,1121521666105114777),(1398,52592885384240933162680366),(1399,136902151110809),(1400,1035947225669755014),(1401,9187564043226448634072),(1402,136905372664009),(1403,9187519005580102107337),(1404,113810125045905),(1405,38689795628729639024959505),(1406,386275982495474803216956743709),(1407,1121523315305537689),(1408,792729752825897095),(1409,1044962122311327951),(1410,1085463728873414798),(1411,1103507267192979656),(1412,4611978784841914384401),(1413,1040450275608486041),(1414,9187564044322335940742),(1415,1085485721589465289),(1416,1040449725382910157),(1417,87421711663243),(1418,130305081344173),(1419,7342335617775384059926),(1420,927828394320977935),(1421,8117513262166759915663),(1422,66498853124626031253307535),(1423,1085463729074946190),(1424,69823103782471361639809159),(1425,15571148998),(1426,932356186829086859),(1427,132506252443855),(1428,96218408665226),(1429,1085463728604979342),(1430,1044962122311000233),(1431,936862535235526815),(1432,123709823770769),(1433,106115020071065),(1434,106114483200145),(1435,8412728726835262857361),(1436,106115221594269),(1437,4353927050687087648830),(1438,927837191353647150),(1439,8597119583838369095820),(1440,1121515618052587615),(1441,33249260492067685570043918),(1442,4722875446807444717585),(1443,28412671625756449282711574),(1444,508960090113040416),(1445,563012083009585200),(1446,927828395126538267),(1447,1080950782457413659),(1448,131950053392449),(1449,7600923336362504347663),(1450,540484736138035224),(1451,797233348962942992),(1452,810742502202163314),(1453,8412584591307564245127),(1454,7121253957703337918578),(1455,98967590600762),(1456,58337644476406022330794042),(1457,96217938993287),(1458,10671562899),(1459,8412526042313250930856),(1460,810742502202261534),(1461,118208171565190),(1462,864790096045736000),(1463,7084337941660231131200),(1464,132506721845420),(1465,815247750492995727),(1466,12886327359),(1467,1008892086759727135),(1468,1080981022584717456),(1469,8523413693231168536710),(1470,7969898747490334834833),(1471,12013789331),(1472,11141374099),(1473,559613582889264607680499859520),(1474,6420169582762187407393),(1475,968370137823658119),(1476,1080977166776803345),(1477,96218677100679),(1478,87421577379898),(1479,9150287705671201398812),(1480,9150634525731381903510),(1481,15571148966),(1482,8892375604000980631728),(1483,34156213111191290666688526),(1484,614088082036014347637805465738),(1485,14161445043),(1486,1040449725315334291),(1487,118208171524230),(1488,14429708422),(1489,74960485199089613407313983),(1490,4464621025928226742289),(1491,1013422628717961364),(1492,788217355763310608),(1493,968361340858089606),(1494,118209446797447),(1495,968361340858146959),(1496,508963937866735664),(1497,136902151110825),(1498,4612208498113751015484),(1499,711637468185468958),(1500,557135886433272101633493131327),(1501,1040428282691043463),(1502,1040455770549117063),(1503,1026944424327389329),(1504,96768768532615),(1505,752188006639427614),(1506,9187577558973266985127),(1507,4722875446807511826479),(1508,8265100726655300206736),(1509,1013431425616298014),(1510,792729753228763302),(1511,1085494519091962057),(1512,1121528814205984944),(1513,8892357587952868196564),(1514,1117015867252736089),(1515,8892357580805304320145),(1516,932346289748041894),(1517,47757292736713312214433822),(1518,131957033476281),(1519,995365894782615612),(1520,4722897969754390642735),(1521,1013423729169260689),(1522,96768768655499),(1523,1116976276444995642),(1524,134702859387036),(1525,1117024664621293736),(1526,616566683673612449276073984144),(1527,91819892498566),(1528,752188559012774022),(1529,74962293182682366792278184),(1530,134702523916454),(1531,1085492869622997145),(1532,972895727415115923),(1533,7932811603458621751326),(1534,1013425378637856907),(1535,990907380635222155),(1536,8597218685024632193230),(1537,1008889887065841751),(1538,8892344068353730928655),(1539,12349505702),(1540,128104850071694),(1541,136905372336297),(1542,1121514518809747640),(1543,1121522216330772632),(1544,38689795660256482731352081),(1545,1026944424528707788),(1546,4612167936026263937053),(1547,564568667813847565138505597096),(1548,4611965274043233591325),(1549,4722897966455855759407),(1550,38689205188786497842970653),(1551,1026944424931434711),(1552,87421443252359),(1553,4612231017211601076286),(1554,563013731270271036),(1555,4612194985665400274992),(1556,4058576456583313965070),(1557,4464548966684519170080),(1558,15435948090),(1559,72845455328595368381579310),(1560,1085464272655867963),(1561,58337496875396645886877742),(1562,927820696397815889),(1563,7600761199081552486428),(1564,130303940485286),(1565,101167217762451),(1566,106115490029744),(1567,70428415458710739180142726),(1568,8412584594056276205740),(1569,9187577552375861838017),(1570,15906447532),(1571,8892195431423347777595),(1572,94018915647627),(1575,1121521666642018508)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2394832,get4 s2394832 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2394832 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc544e881711011 0x1b2c01385930b1a 0x1143d086c3038a 0x88411181c30fb6) (w 0x20245ba8c4716de 0xeb422d4c4b85b6 0x312c36043ad92ae 0x11402487a1075a)) (q (w 0x8840e281c30fb6 0x2dd46238b6f0446 0xffa623c2db1012 0xa221ffc5930b1a) (w 0x29e43824c4b84d6 0x13da626c6330dee 0x2094144882d0196 0x229615188a498a3))) (q (q (w 0xbec29d8b850925 0x30c401385930b0e 0x2e1634b82e1188e 0x2a9e17d8aa705f1) (w 0x30c613280050395 0x314e25684af0a5d 0xbea62ac7fd188d 0x7142768c57854e)) (q (w 0x81c10f852f155a 0x314c62a8b6703f2 0x12f462382f9188e 0xef44344aad988e) (w 0xa8c1538c2f12ee 0xbe43fe853b104a 0x311c170858705f6 0x2ab45538b85155a)))) (q (q (q (w 0xbe2553cc4705c2 0x71410f8aad83f2 0x310458a8892970b 0x2a9c42d82a30cb6) (w 0x31045c282e3188e 0x2a9c42d82e30cb6 0x1fac2a24b85988e 0x224a617c20703f2)) (q (w 0xa3262ac1c50376 0x2f3410f4c598036 0x30bc32d8c55179b 0x198c46b857a98b7) (w 0x311662284ec98bb 0x316c27c8c5d0ccd 0x161c5c282f5058a 0x2a9c42d82e3188e))) (q (q (w 0x1b0a553cc4718ae 0x2d0e41286cb1686 0x2f125c2c1350b6d 0xc545cb4c47838a) (w 0x23c03e86c10bde 0x2e5e2c9859100c2 0xa3c14481c51685 0x3f403085930b22)) (q (w 0x1f42f7839d16de 0x2dd4404808f0d82 0x2e5c4044b4385b6 0x6dc5c182db16ea) (w 0x2dfc5a14b838d86 0x2dd45b78aa70d9e 0x20225a1c80905b6 0x2dfe5ba81c317e2))))) (q (q (q (q (w 0x164c2c6831513a2 0x88c0e286cb004e 0x2e5e16d8b751686 0x41c3d0804518a1) (w 0xb6c1bd8b970d86 0x70c0e282211012 0x2e5e5ba8b430446 0x41c3ed80490b59)) (q (w 0x2e5c3608b7f01fa 0x714110880905b6 0x2dd45a182230386 0x66a5bfcc571687) (w 0x62c3164b978016 0x316e0228a7c97e3 0x13be2628a6b09dd 0x22433b4c5d836e))) (q (q (w 0xa741518c4116d2 0x16342c387ae98bf 0x2d0a630c0270f5f 0x317a631c21f155a) (w 0xa746318b691702 0x88c5a182e30546 0x9ac1794c5f97ca 0x317c1438c0718c7)) (q (w 0x31843324c5f9686 0x1974553866116fe 0x27e41718c5f038a 0x30ec00649f99686) (w 0x1cdc268874a98c3 0x3f455f85b698cb 0x31a60418b1298cf 0x66a635c2fb1685)))) (q (q (q (w 0x20dc0b5816f007e 0x317c63582810386 0x2462849f993f2 0x15044814c5181fa) (w 0x992635c2cb18bf 0xf2424c4c6d84d6 0x31be183830b07c2 0x2d0a638c0f302d5)) (q (w 0x27e41708aa7091a 0x31ce473869e954f 0x21a44c4846315d9 0x14ec41282c512ee) (w 0x161c55382fb05f2 0x27e4352885b1686 0x27e435382e116fe 0x1214246486985c2))) (q (q (w 0x27e617082db0d1e 0x89c5a54aa78a36 0x2ee43514aed90d2 0x1a9434f8aed0726) (w 0xb8416d868f054e 0x21a40ff82f70d4e 0x2a9c34b82db0d1e 0xb14639469f85c2)) (q (w 0x1a3c45286a705ee 0x301a353c2e105b6 0x127c60b81ad03a6 0x1a7c45286a708c6) (w 0x161c553869714aa 0x1a6c16d868f10d2 0x254452b469f85c2 0xa2453780f312ee)))))) (q (q (q (q (q (w 0xbdc13c826b0ade 0x1a6c42d858714aa 0x94c53088a5099e 0x1a3c34f86a1049a) (w 0x2a9e170886905b6 0xbdc41f82d3146d 0x17ac01385930b0e 0x94c53088a504ae)) (q (w 0x1a3c34f86a1049a 0x17ae34b886905b6 0x200234fc2e1154e 0x1f7c17b4a378072) (w 0xb8416d868f10d2 0x1a3c0138c32954f 0x15ba576c2e105b6 0x2b1c3528b4389ba))) (q (q (w 0xb2c481853f0d46 0xb84314869713f2 0x1a5c4fc851b107e 0xb8416d868f10d2) (w 0x3cc5378a668c53 0xa2460b849f0942 0x295443482f704d6 0x6b40d8869b0b0e)) (q (w 0xb6c3478629154e 0x1a8241fc85b05c2 0x127c231883f0d4e 0x6c43148a55182e) (w 0x21a42c38aa7035a 0x1a7c57682e10d36 0xb844fc86968c53 0x118c52c8a748d2f)))) (q (q (q (w 0x2164353828d01ba 0x7fc53081dd03a6 0x21a459c8c6705ee 0x1a8416d868f0c52) (w 0x161c34b8a5510b6 0x1a5e34f8aed05c2 0x94c4528b3914c1 0x21a43148697049a)) (q (w 0x18a617082db0d1e 0x1a5e17b826b1251 0x94c5308b390c52 0x1a3c434824d114a) (w 0x1a6e170885b05b6 0x1a5e14e8b390d2d 0xa9c35284d115d9 0x21a41138bb08d3f))) (q (q (w 0x17ae17085ea8d4f 0x24c462c80370129 0x273442c85b70172 0x7740e9846f0272) (w 0x7fc53082d904a2 0x229623188e4907f 0x1a7c17b8697107d 0x1a6c35085eb14aa)) (q (w 0x1a3c42d88690b0e 0xb84314869d05b6 0x248c0e1819a85c3 0x30ec314c35b0bd7) (w 0x8ec5b688090d82 0xb6c43482e10482 0x1a6e14082248d2f 0x255c4e280491062))))) (q (q (q (q (w 0x20240818ba28d3b 0x2e643d786ca8d3f 0x9c34f87db01fa 0x14ec148880905c2) (w 0xa8434e82db0da6 0x90411d8b6d00fa 0x202417082db10d2 0x3f408186748d43)) (q (w 0x255c35086968f5f 0xb6c40485ef0d82 0x3184314469785c2 0x17c42fb823f0472) (w 0xb8443482450bce 0x1ebc0b7462985c6 0x255c314869d0d43 0x9142f385f1011e))) (q (q (w 0xb8c1d183990d2e 0x18a61c982e110d2 0x3a34bc08f0d41 0x1a760b789810206) (w 0x1a745d482191701 0x8645c086708d3b 0x19c2350c089011e 0x1a5c0b789810206)) (q (w 0x191c3ed46a18d42 0x1a741ce86a0907f 0x1f6a34ec2e110d2 0x1f40b780fd0206) (w 0x21a416d869d048a 0xd1c250469d85c2 0x17bc12080a90062 0x3cc4ab86c1073a)))) (q (q (q (w 0x5b40b780470072 0x1b1404180030726 0xb84314886905b6 0x1ba41ce85f68d43) (w 0x11c4ab8815043a 0x20c1c9849f02da 0x1a74350823f048a 0x1bda10ec86905c2)) (q (w 0x20c43d080e107fe 0x1b9c59789c50626 0x91410e85f5073a 0x9c34e80830d42) (w 0x18a41c982e110d2 0x17d41ce86e6843b 0x1a8614e82848d3b 0x16f240ac07d02dd))) (q (q (w 0x240e1c6835b0c8e 0x24c604680870b79 0x235c51749039206 0x260601382e30cca) (w 0x89c2c885870a41 0x21a432f866709f6 0x29c24fcc2e3043a 0xa2414380210432)) (q (w 0x15bc551826f087e 0x133c4fc4a55853a 0xe4c259898114aa 0x198c11f823916d2) (w 0xe7432986290cae 0x21a440482450bce 0x2606171821d05c2 0xa343138023090d))))))) (q (q (q (q (q (q (w 0x7144ce8a6b099a 0x146c0db89810cba 0x2da414e865b0726 0xe74329823f0472) (w 0x21a440482450bce 0xfcc171821d05c2 0xe341ab894c9303 0x206410c81c30b7a)) (q (w 0x2da414e865b051a 0x240a40cc23f0472 0x260432a88190202 0x9142f3839d0ca6) (w 0x18a410e88090cae 0xb8443482e30726 0x18a61318286843b 0x20662b7826f0511))) (q (q (w 0x2e4a481c41b05ed 0xb8c5db494d838a 0x87411386670a46 0x3172291c2e310d2) (w 0x3433a4981838a 0x8fc5ad800b133b 0x87435349f98472 0x2c00685c28d4f)) (q (w 0x295611f823916b6 0x298638c86cb053a 0x176a533c29d0019 0x1ca4003800b001a) (w 0x8e414e82a714df 0x2dbc41f4a7183b6 0x20fe29182db05c2 0x148c170869b02e1)))) (q (q (q (w 0x2dbc0fb883f0282 0xa845b682e10a46 0x1a6e16d886903b6 0x148c170808f1705) (w 0x2ca4002882505b6 0x148c170869b0012 0x20fc10c8960907f 0x29c4369869b01fa)) (q (w 0x148c170886905b6 0x20fe07e8abe8d37 0x23c2f587af1062 0x2586360808f0eb2) (w 0x97c538c1ad180d 0x7dc478804512c6 0xb8428d8523042a 0x27440b84a7590d2))) (q (q (w 0x164c2c680830282 0xc5429182e1004e 0x2a9e07e817093a3 0x248c0cd821917de) (w 0x2b1e00285ea957f 0x27443654abf957e 0x1b0c4b08a7510ce 0x2afc04181410f42)) (q (w 0xb6c29182e110d2 0x20c3ac49618d36 0x29d629182e113a3 0x1ca455fcc610bd5) (w 0x2bb444e8abe95db 0x148c11f869b14ea 0x21a417089610472 0x258613582f68d37))))) (q (q (q (q (w 0x5ba53ac29d0512 0x2afe17085230106 0xa3c26284ab152d 0x133c2688a61038a) (w 0x8e434d82db0d4e 0x2bb643482e1047e 0x17ac10c883f02e1 0xb842918aed051a)) (q (w 0x8640b74aed90d2 0x2afc576829d051a 0x2afe17088690a46 0x19444bcc9790d95) (w 0x89c16d85910b0e 0x2afc10e82e110d2 0x7143654aed8d36 0x1a9c13484d1051e))) (q (q (w 0x2bb429d81db057a 0xb8443482db157e 0x292255fc69b0ab2 0x2c5c4324a498626) (w 0x164c2c68c5d03be 0x38428d8869004e 0x1a6c2ac81070d86 0xb6c1708523157e)) (q (w 0x89c2c8858712f2 0xb6c34d821d10d2 0x21940e2897890cb 0x89c16d85910b0e) (w 0x1a6c10e82e110d2 0x13445a5872e90cb 0x161c292855918ca 0x1a6c10e82270b22)))) (q (q (q (w 0x8761708869038a 0x25e638085410e09 0x8e438c89610015 0x29841438865047e) (w 0x170c10e82db10d2 0xb8455f80fd0206 0x1a6c35384d10a46 0x219411f821d18ba)) (q (w 0x21a428d869b0ab2 0x22ac224421d85c2 0x2dec52389570f92 0x9bc0db8a6b09de) (w 0x194414387a101e6 0x89414e8049008a 0x71400180830016 0x17ac14e8b5a8a47))) (q (q (w 0x1a6e12387210ba6 0x148c34d8a671245 0x91c11c823f0e42 0x6a2291c1c5048a) (w 0xa84147869f01fa 0x8f45b6892304d2 0xb8410e86cf0486 0x255a34dc2db10d2)) (q (w 0x1a7e2628b7b0a56 0x12402287a1036e 0x1a6c0018083044a 0xb6c0e285230d9e) (w 0x148e10e82e110d2 0x1a9e296837714ad 0x1b0c18a802707fd 0xb6c29186cb0f42)))))) (q (q (q (q (q (w 0xffc070817087ff 0xb841d686c107ff 0x1e84291821d0d9e 0xffc3f443ad85b6) (w 0xb841d681710f5e 0x4fc33a43ad85b6 0xeb40a083ad05c2 0x4fc54380cc875b)) (q (w 0xa143618273062a 0x3f41318c510d82 0xeb45b7808f0432 0x1b2c01385930b1a) (w 0x90c11e8b6d0a46 0x21a4170821d0d9e 0x70c34d402785b6 0x9e17080270006))) (q (q (w 0x1a8216dc5bb05c1 0x3f41d6c00d04c6 0x5b404482190ba6 0x1c8411f823905b6) (w 0x21a41708027048e 0xeb42e942db843a 0x8e4044821902ce 0x59e1238721047e)) (q (w 0x91c16d813f0ba5 0x9c43482e1043a 0x59c4fc829d158e 0xb8401382470e42) (w 0x50416d821d10d2 0x246c404402785b6 0x21a4170821d004e 0x59e326802785c6)))) (q (q (q (w 0xbe462082a7185d 0x8761238c5305f6 0xa2216dc3490061 0x87442d42e181f6) (w 0xb8e2688b44843b 0x31021d6c39d1695 0x150439643ff8956 0x2d62291c7290e4a)) (q (w 0x342ed87d90a82 0x1a6e29180070016 0x1c005800d0341 0x340cd46a18956) (w 0x1522404c00b0fd3 0x15043a0486587c6 0x8fc17a48698e8a 0xd044f542b7856e))) (q (q (w 0x941c7491b89d6 0x299e2348ad693d7 0x2bea543c0e50001 0x198255fc5930b0e) (w 0x12942794ac795ae 0x2bee5d68bfa95db 0x15d258bc01d18b1 0x14c2597c341067e)) (q (w 0x25bc21c89510a02 0x2dfe4f2862496b7 0x2d125c1c0fb0c0d 0x15045da4b998462) (w 0x2ec611885e69747 0xa225dacc4516e1 0x7141434bb78202 0x2fee4ac8aa29773))))) (q (q (q (q (w 0x1992617c1090519 0x236c2ba4c3391ca 0x77442b4c418ade 0x15ea622c2fb093a) (w 0x314627d85990a82 0x1a7a62cc1070ca1 0x219c1118b290092 0x2b7c0e28b7b011e)) (q (w 0x9c306469f836e 0xc6422a838898cb 0x31ce235846d0622 0x1ee61f981050f71) (w 0x31d607e81030c11 0x185c005800d0c11 0x177263bc617000e 0x1c74006800b000e))) (q (q (w 0x34003819c98f3 0x2c003867098f7 0xb0a338c6e9001a 0x144c39742c3804e) (w 0x9c3464c7d8a2e 0x28d263fc0b70d1b 0x1e6251ac551094a 0x18c4454c81804e)) (q (w 0x32166298b669907 0x1652643c0670de1 0x1c3ee4c898b42 0x178a645c00b001a) (w 0x1aba646c18f0316 0x323e306864d01ce 0x32460bd817f0be9 0x322a649c00b001d)))) (q (q (q (w 0x1c2e14c8b8e12 0x1c64005800d192b 0x32660068b58992f 0x165264dc0630f31) (w 0xed42994c9d80ba 0x32860138a40993f 0x136a651c0270581 0x1a620e6c4b7039a)) (q (w 0x1bc37344db89ca 0x1464037888a994b 0x32a6031876e994f 0x15d2655c2df02cd) (w 0x32b62218571039e 0x27e1a1809f005d 0x12c625884ad0ad9 0x1d3e49d874f0d9d))) (q (q (w 0x177e2ef8b5105d1 0x24ee28c85130dd9 0x26ca657c4fb11d5 0x1be43198cb188ee) (w 0x2f944914cb38862 0x32de12582f8996b 0x58249bc1b1126d 0x11942e04cb980c6)) (q (w 0x32ee0cc899a8b83 0x1f32166c2cd059d 0x32f65b182cf826e 0x148265fc2cf02d9) (w 0x11942e344b5896a 0x119c2e0446588ce 0x17060e38a1a8a43 0x286e2628c0909dd)))))))) (q (q (q (q (q (q (q (w 0xba2411c1351045 0x1f40b64c098522 0x330e4bc857a9983 0x882662c5071941) (w 0x11a43194cc7810e 0x332e09b89629993 0xbaa666c35b0c95 0xe322adc57d0ab6)) (q (w 0x334603a8ccf86b6 0x266a2d5c1330b55 0x110c2b84cd3844e 0x167401382ea99ab) (w 0x4bc3194cd78592 0x336e013859499b3 0x14ca64ec0271939 0xecc2504cdd8786))) (q (q (w 0x2efa59bcb3719bf 0x1284670c49d08ea 0x339652f89b319c7 0x17cc673c1810a71) (w 0x33943194ce98766 0x11ac53b4ceb8be6 0x1be41d8892f135e 0x126423188e699db)) (q (w 0x33a667686ff19d2 0x6040bb8ceb0ded 0x5f430986f9030a 0x184c411863299d7) (w 0x17cc3e68193031a 0x33b603e80890106 0x33be075813502d1 0x2240418b650f99)))) (q (q (q (w 0x184c65e863296cb 0x5b40608193031a 0x222265ecced02de 0xb543394889811e) (w 0xb5415a867299e3 0x33ce59982f905f6 0x19ca67ac3a5135d 0x33cc599823f0472)) (q (w 0x33c61698cf099e7 0x2d8c4018b6502d9 0x2d961658ca29007 0x306267bc3a51365) (w 0x16a45584c19804e 0x26cc24e4ab18dee 0x48400b88dc99f3 0x23761388277024a))) (q (q (w 0x9c37b85a905d9 0x33f62d382ee99f7 0x307267fc3d30931 0x3ac3e74c1d8b52) (w 0x2b023e7c16b02da 0x2d8c65f4a919522 0x4d43e64d0199de 0x2d8c68087cf0106)) (q (w 0x127c21d8bbe8f9f 0x1a0437e4d01893a 0x340e117899a8d03 0x2ae2682c5130df9) (w 0xb242ce8d07804e 0xfa44db4d09830a 0x342e5a18b710aea 0x343637d86ff1082))))) (q (q (q (q (w 0x23aa682cd050d29 0x4d416744a38946 0x184c2f98af91842 0x6440cb81990c66) (w 0x23ae1648c24859f 0x14c444f83730621 0x2c410485049a1f 0x25541a283470a6a)) (q (w 0xf0c51d8ac10942 0x11ac4a84d118be6 0xdd459f85349a27 0x127c4b7844306e6) (w 0x1bfc2f983c30942 0x1be4113822f045a 0xafe01382be967f 0x16aa68ac257193d))) (q (q (w 0x22e437f41318262 0x25ba2d5c4f909f6 0x11bc52848b988da 0x346615882f69a2f) (w 0x313a68dc0271835 0x313e23a847707a6 0x127c250847712dd 0x347e1c98b4a9a3b)) (q (w 0x327637b85a91939 0x343a690c3c3093d 0x93437f4d0f87ce 0x34961d885329a47) (w 0x14f264ecc9d0d5d 0x23ac357453d8b52 0x184c0cb89aa91d7 0x3322693c7030dee)))) (q (q (q (w 0x195437b88eb0f9e 0x9c37b82c90a7a 0x341464e453d8d5e 0x25e42a58d270a7a) (w 0x1c1416480270e02 0x2cea29ec7030d5e 0x148454547cf804e 0x25e616488e491d7)) (q (w 0x2cee37d850f0df9 0x13bc5bd852b0c4d 0x6dc5f287bb14d6 0xa1c07b81ad090e) (w 0x2cec0e28651180e 0x1f3e2a587ce9677 0x1743e78b3b1a09 0x1c0438186af0dee))) (q (q (w 0x14f4148829b0c26 0x14042ea453d8e06 0x2f5a2eac5310a66 0x2cee2ea87cf8776) (w 0xb245ebc5a91a0d 0xb245eb86f6993b 0x17aa5ebc6af0e0a 0xb245584cc9826e)) (q (w 0x3432558c6af0e0a 0x2ac417582910912 0x16a402e80270dfa 0x1abc38282c90dee) (w 0x341e28d87010a7a 0x1abc38282c919f5 0x327664e86ae99f7 0xa1c5f28bc1090d)))))) (q (q (q (q (q (w 0x1bea693c1c50ca2 0x9c64e8d271536 0x1abc37b85a900ba 0x1bf428386950e02) (w 0x1bfc67d82270e0a 0x2ac43614c9d9a0e 0x33ee28b8a9a9563 0x9c5588bd71a1a)) (q (w 0x1abc37b85a900ba 0x1b0c64e87010a7a 0xb2437b85a90a52 0x1b0c64e86af0e0a) (w 0x2ac60138a9a8a53 0x1f46778cc902d1 0x2ba42ba416981e6 0x346c44c86fb1082))) (q (q (w 0x16a402e86fd036e 0x210615686af0dee 0x2f5e5e2826f1455 0x844160806115b5) (w 0x2104164822f004e 0x6e40b486951a0a 0x3cc144828d04c2 0x184c2f982cf055a)) (q (w 0x65c0cc86550c66 0x14f429481850322 0x1bdc36186af0e0a 0xb0662a821e82d3) (w 0x1f32167c54b0e01 0x78c50a452981da 0x137c1e085328a7b 0x138c22285748783)))) (q (q (q (w 0x118c56b4445855a 0x1dce01387729083 0x28561358271050d 0x9c37d87950d01) (w 0x1b0c35787050b3a 0x89c1488d268d03 0x1674013899b05d6 0x1c143408adb8592)) (q (w 0x23ca340c6c30d5e 0x16ac4d9892f08c6 0x1fea2d5c6f919ea 0x184c2d586e51006) (w 0x266c17582270536 0xb242ce8169004e 0x1c0c36186af0e0a 0x330a2d5c6fd0d02))) (q (q (w 0x1bf42d586ff09f6 0x1abc38282c90b3a 0x2b6c34a87030d86 0x1b0c35787050d2a) (w 0x1a0616482c28b57 0x3442401cc1b0df9 0x266c58486ff044e 0x1bf416486f918a2)) (q (w 0x1c1438185ab0e02 0x16ae35786c302d2 0x1222479cb3f1335 0x2b6c37d8b3f804e) (w 0x1b0c35787050b3a 0x306e34a87010dfa 0x343429884a512b9 0x17cc14886ff0786))))) (q (q (q (q (w 0x2c241758227045e 0x5a401387011336 0x1abc38282c90b3a 0x1bf428985ab0d86) (w 0x25bc674495d9836 0x1c1416486f919ea 0x5743fd8adb0dfa 0x1b0c357870502d2)) (q (w 0x2ff256dc5ab12ba 0x1be44b7843907b2 0x247449f87cc9837 0x2dea628c13f0282) (w 0x6dc0e28adf1112 0x163c25d85749113 0x17aa25dc4a50b16 0x2d6c5154c1b9836))) (q (q (w 0x12ec60d8c3b18c2 0xa4465a81b90376 0x1bec4cd82eb044e 0x19543808c511112) (w 0x5a401386f915b6 0x1abc38282c90b3a 0x257437e85ab0d86 0x12ec47986948977)) (q (w 0x1b0c35787050b56 0x6ec60344bb82d2 0x22264b7849c8b57 0x23ce24f88b90941) (w 0x184a4aec0671851 0x2b042f9843b0326 0x2b6e37c8d21093a 0x2d6e23a89511a39)))) (q (q (q (w 0x184a60dc54b0ac1 0x254418881890f8a 0x11bc235846d0c66 0x5a425d86f915b6) (w 0x6243194adb8d86 0x340448e8613026e 0x33b42f9816f02da 0x33ac32a86f9197a)) (q (w 0x1c142d3891e98a3 0x2b6c37f849f0726 0x1a5411786c302d2 0x12ec0b486c318a2) (w 0x1f1234acadb0dfe 0x63430985f3177e 0x11b431983110312 0x1a5437c846f08d6))) (q (q (w 0x5a625d81690d86 0x9ac0d688dd0509 0x33c465b86728977 0x1a560b4829d0546) (w 0xbdc17d825119e1 0x283a34ac1690d2a 0x237615384dd048e 0x22563cb88950e5d)) (q (w 0x247e39d85110de1 0x2b6e2a785530e8d 0x29ca628c4e1193d 0x8b43e04c558a26) (w 0x2eee0468bba98c3 0xc4264eccab0b29 0x7fc5e84cb586be 0x18c0b14cb7840e))))))) (q (q (q (q (q (q (w 0x144428386ee997b 0x198411a86629987 0x332644a8594846b 0x17f21a4c349005d) (w 0x2e265c485f10732 0x1464674c5170dd5 0xe8c20b874299d7 0x2afa676c491091e)) (q (w 0x31543864abf88d2 0x341e2cc870e9a0b 0x271e2ca89c719d1 0x14ca674c1db0445) (w 0x34361da84e904aa 0x88a0d1c2970345 0x31ea688c2410376 0xaec0934c7b8016))) (q (q (w 0x31f42ca42bb8056 0x32663928c989a53 0x124a695cab70cc1 0x8b44ae4d2d9712) (w 0x146428686ee92bb 0x2ad60248ab49a5f 0x17ba698c19b050d 0x2d4a699c6c100ce)) (q (w 0xb443e04d35845e 0x34de1b683c68f83 0x34e631f82d10e89 0x5822afc55f05dd) (w 0x154c3204d3b825e 0x34fe0e08c069a7b 0x15d26a0c9e50c55 0x7245904d4389ba)))) (q (q (q (w 0x2c8601480f700f6 0x2c26a2c02b014d 0x308c3004d478726 0x324a6a4c6030bfe) (w 0x1902649c007001a 0x3640a94d4b88d2 0x67c6984d4d88e2 0x2406480873c9a63)) (q (w 0x31426a7c54b0de1 0x6642f24c5184aa 0xb3c3814d518322 0x3b42de42cf95b6) (w 0x355640f85949aa7 0x2c003800d0bb1 0x1bec2a987329aaf 0x34f431948999132))) (q (q (w 0x356616e82ec9a7b 0x356e332854d0cb9 0x174a6aec137139d 0x357e0058007001a) (w 0x54a0ebc1d70f45 0x16523d1c2d7040a 0x145c4e44d6196ea 0x35960bc862c9ac7)) (q (w 0x31ea297c2070a5d 0x2c641084d6783ee 0x1af40f7873c9ad3 0x5e40c185e49ad7) (w 0x2ec65d886609adb 0x1d2c3218c150cc9 0x279461b4d6f8d7a 0x26e261ac493186a))))) (q (q (q (q (w 0x26e63018667025e 0x30de2d2859b0e89 0x1ce25bbcb770ccd 0x180a6b8c6b903de) (w 0xb3c2ca4d738462 0x3ec51282e09aeb 0x6b40d8825c944b 0x35b448785e684bb)) (q (w 0x1bb4653865e921f 0x199c5a586609adb 0x1fc63f886b89aef 0x17c26bcc5510e5d) (w 0x18d26bdc6ef0462 0x153c3794d7d82ea 0x336666c86ae9aff 0xb0a6c0c5131845))) (q (q (w 0x14342e94d838596 0x361e69e85949b0b 0x362630e81970d9d 0x362e0c2817f0c1d) (w 0x36360c281970c0d 0x154c3a087910bfd 0xa745374d8f8832 0xbe417b824b04a2)) (q (w 0x5fc0bc86049b23 0x181c0c586249b27 0x1c846af4d939b26 0x365603789e69abf) (w 0x365e30884230de5 0x1af264ac00b1929 0x108c2f14d998846 0x12446cb839b0c02)))) (q (q (q (w 0x22443304d9b891e 0x6542f94d9d8bce 0x17dc6494d9f8c26 0x18140ca85e49927) (w 0x2f406e4c8d991a 0x188c211874a9b43 0x36666cc860c9b47 0x190a6d2cb1902c5)) (q (w 0x11a437a4da788d2 0x10643824da98c62 0x95c6af4dab8c46 0x369c3a54dad8496) (w 0x17cc65c86549b4f 0x36be10480aa9973 0x1d8a6d8c2511765 0x123c2488d970732))) (q (q (w 0x6543034db3890a 0x5fc2f14db58306 0x1f4a6dbcdb50bce 0x35fc37247d38546) (w 0x36e620c86189aff 0x301a6ddcc231931 0xfbc06e4dbd942a 0x42a6dfc15102ae)) (q (w 0x283c14382890392 0x370e46a8a969b83 0x32626e2c24b05e5 0xbdc16a8dc785a6) (w 0x34f61f98d3d0aa6 0x21742fd806313cd 0x16546e5c5131b93 0x16526e6c85d15a2)))))) (q (q (q (q (q (w 0x144c32f4dcf90ba 0x34f46e68dcf1ba3 0x82c69e8a5308d2 0x2b6a69ec46910ba) (w 0x296c63c4dcd854e 0x144c6e582570c7a 0x82c529885d0b2a 0x34f46e6829d08d2)) (q (w 0x37446114a5b90ba 0x296c332885d0cc6 0x355252dcd3d054e 0x37441f98903054e) (w 0x217452d8d9302fe 0x34f62478a5b821a 0x2aac33082351941 0x19342bc881f0cca))) (q (q (w 0x36d40bf841b0bce 0xfcc52d8d3d1b26 0x154c3a44235821a 0x34f6289873e94b7) (w 0x217411a8a5b0b2a 0x296e5748aa2846b 0xb3a65ec17f1979 0x363a6aac2531816)) (q (w 0xb3c1f98d551b62 0x355620c823507e6 0xbda6c7c4190469 0x2d0c26e8bfb04f2) (w 0x363a6e6c2a71b97 0x21741058a530fa6 0xb543194a539aaa 0x1abc1268c1905ea)))) (q (q (q (w 0x13da6aac6730e0a 0x363e1468413004a 0x31341138cf105e9 0x1bf437f83991696) (w 0x313624287050dca 0x58c0af806f1699 0x1bfc5ea8ab69ba3 0x2d2a372c4850dca)) (q (w 0xbd255bc3a30462 0x374e12580ab040a 0x2a4a6e2c2d51b89 0x15a42614dd58416) (w 0x14bc17a45698816 0x13043d34dd7849a 0x93422683110822 0x18023d3c1b30cd2))) (q (q (w 0x108c3b1873d156e 0xb4c5cb4dd99b46 0x10425cbcdc505ee 0xd1c2084ddb87fa) (w 0x2aa6eec03103c2 0x20b46ee8075009e 0x377e185844c9bbb 0xa9c62684dd14b5)) (q (w 0x1f0c2038aa294b7 0x17843184de189ba 0x2d3635686f5169a 0x18f26b6cd6d194e) (w 0x1cfc376873914ce 0x299c5a38b4c94cf 0x2edc6f08dd5172e 0x283c44e885d14b6))))) (q (q (q (q (w 0x840db82a70416 0x178252dc0e11326 0x17cc34a863319b2 0x1bf46e686ff156e) (w 0x2a4a533c7050d5e 0x30542ec4b4d854e 0x378e33587d90bba 0x378c1ad8075129d)) (q (w 0x2edc6f08b4d172e 0x840db8a5b14ce 0x5fc1058993141e 0x296e153889d14a6) (w 0x3786132826b0af1 0x369252dca5b0186 0x29ba6d2c17f10ba 0x37426ddc68b1b76))) (q (q (w 0x379642e8dbb166a 0x15343994de782fe 0x89c17d4de98a96 0x3742445cb191116) (w 0x35bc39e4dd190ba 0x352e6a587489adf 0x222e49d8ad11115 0x24265eccbd0be5)) (q (w 0x32f41908b0313be 0x384529885d0416 0xe224efc021036e 0x130410388c906aa) (w 0x95c68a853105ea 0x6e444589df076a 0x277e5a386e89117 0x37544ef8b971ba1)))) (q (q (q (w 0x5fc42e8c4d0202 0x277e01080e114a6 0x102c5f584590fcd 0xc8458188df07fa) (w 0x222c45189df1aea 0x82c1438a0f0966 0x222e0db8a5b10ba 0x32f24efc0e11b49)) (q (w 0x3522626c1b71102 0x5fc42e816300c6 0x277c6268c7d197b 0x296c0708a5310ba) (w 0x379a4efc88b0502 0x35d2626c93b01c2 0x25926a4c6fd0a26 0x13b45878317113e))) (q (q (w 0x313468a8d491102 0x294c42e89df04ae 0xa0414e81b714b6 0x12146ec49659116) (w 0x38465e49df821a 0x3792626c20b1146 0x32f60bf820b1146 0x2aa6d2c5510e8d)) (q (w 0x124c1c9838b067a 0x378c1ad8075009e 0x21746dd824b166a 0x3312027c20b1146) (w 0x1d1c39e8dd18aa2 0x368c21187630ec2 0x32f4440804f1b32 0x31346a481010212))))))))) (q (q (q (q (q (q (q (q (w 0x222c14e828112ca 0x43442e8485036e 0x296c0708a5302fe 0x1d8e09e8460809f) (w 0x17fc445c54b0c01 0x296e50a82f692cb 0x30c13f828304ca 0x20645fd404f809e)) (q (w 0xe6c2ff427f854e 0x270c6b44c4d8de2 0x2b6411382570a56 0x14012826504d6) (w 0x82c26e8b0d18fa 0x378265ec1b910ba 0xa9c14484130196 0x32f45eb84c114ce))) (q (q (w 0x2274144828d04fe 0x236461e4a67854e 0x6e4144885d04d6 0x236658c893b051a) (w 0x11346eb830f152d 0x104c20686690982 0x355400283d70396 0x121410588d904ca)) (q (w 0x9840868a5314ce 0x6dc027828d0512 0x1f9c2958b0291b3 0x32f60e4882d06b6) (w 0x32f40e5890910f9 0x9ac1318c3d1a92 0x21f60db820b036a 0x141eb89c10395)))) (q (q (q (w 0x82c43e82651aaa 0x30f61448261051a 0x217461e8ad111b1 0x2366529804f14ce) (w 0x270c20883df1209 0x12cc4e0832111be 0x1c0c6c08700987b 0x150a65ec7050dfa)) (q (w 0x11822a1c1b71102 0x2e442998d498702 0x2a5c126854309ee 0x11341f3830f0616) (w 0x32c209840d0672 0xa3c0028009018e 0x130429945439446 0xc2c1e883c70826))) (q (q (w 0x24ec6dd824d0f4e 0x2174242820b187a 0xf1e0db8669021a 0x130420a8787155d) (w 0x1e9c1e88413081a 0x43442e84851b76 0x37723d3c3c7036e 0x31e41da89c107ae)) (q (w 0x95c3d385131276 0xa742a181c9078e 0x26da1e3c485021a 0x251c126841107be) (w 0x72c5c88dbb004a 0x32f42a183c718fa 0x121410588d9053a 0x294c0278a6710ba))))) (q (q (q (q (w 0x374a1e3c10d02fe 0xc3c1858a97078a 0x103419e87ad089a 0x2406580970826) (w 0x1d021e2c28904ca 0x36a2226c7451846 0x150e24784930732 0x123c2a1844d1b4d)) (q (w 0xf1c4ef8d2c8a87 0x5fc529804f14ce 0x72453a83c48f4f 0x82c3728485051a) (w 0x294c0278a67078e 0x369a1e2c10d02fe 0x2cd46d985430846 0x21741e2829d1b76))) (q (q (w 0x5fc529804f14ce 0x82c1e388a3021a 0x1a5431943c58f4e 0x2adc24785f308d2) (w 0x1c1437e8bd50dfe 0x237c6ed4543890a 0x12cc1e286e58642 0x299c1e38543036e)) (q (w 0x4340bf8a53009e 0x1cf455b8742878b 0x16522a1c74b0c02 0x21742a187a79bd2) (w 0x228c529804f14ce 0x1eb61e2820b078e 0x72c002896104c9 0x23661058289051a)))) (q (q (q (w 0x26de24787a71b4d 0x2e3c09785e10e79 0x26dc6cc8da30846 0x236414e8dbb166a) (w 0xf1c45183c50f5a 0x2174105804f14ce 0x13e529817f021a 0x2fac51e8ccd0fcd)) (q (w 0xc8446f8b0307fa 0x1d0a1e2c4ef0966 0x1d1c39a873d1ba2 0x1e9c1e3c6bd0e96) (w 0x288c0e4882c8f5b 0x1b9625986e491b3 0x288c48489eb08f9 0x288c012847c936f))) (q (q (w 0x6b469f49df9166 0x7643c3853293d7 0x94c0d6817f180e 0x1eb23c3c04f0546) (w 0x1d6c0d7885d1456 0x301c10589eb0f0e 0x1e1e02782a3035a 0x1eb623e88b30819)) (q (w 0x2a8c3b08cfb0e8d 0x10542118c0703b2 0x6b415189eb0f0e 0x43442e8485009e) (w 0x37a46d28734809f 0x294e25684c28f0f 0x1652226c44d0e85 0xa8c4f54a678f0e)))))) (q (q (q (q (q (w 0x2abe2a5874294eb 0x1cc25f5cd4f0de5 0x15443784c3d8aa2 0xc842084cbd8dd6) (w 0x2c00387e8999b 0x283c0e982f48fd3 0x2b442f34cfb850e 0x194c15384930736)) (q (w 0x308c3314d2d809e 0x199c42e8d2d0cca 0x34ac02786530a32 0x106a695c04f0ca6) (w 0x34b65688aab0546 0x34fe2bc8db10835 0x13c17b89db0835 0xa8c59a8b689a9f))) (q (q (w 0x179c0278d4f053a 0x4346958d931b6a 0x27ec5004d2b809e 0x13a427384dd141e) (w 0x2a8c2b88ac71a9f 0x19542118665054e 0x82c69584150832 0x2f1a563c04f0ca6)) (q (w 0x11a43128d3f1762 0xe642678667158e 0x2a8c2b88d4f0cc2 0x19542118665054e) (w 0x82c69584150832 0x179a563c04f0ca6 0x353e6c98db51a7e 0x34ac2118665158e)))) (q (q (q (w 0x2f6a563c04f021a 0x37345edc65d0a2e 0x3672695c04f10ba 0x34fc5bf4d55809e) (w 0x13c69586671aaa 0x27ec4f8889696ff 0x2a8c6e684e9141e 0x2d324f8c2a70ae2)) (q (w 0x116418887e70752 0x136c2718a3d07a2 0x179a695c9f11546 0x2a8c2678bb11822) (w 0x106432a89f10cc2 0x4346a78b7f082a 0x3032608c04f0416 0x276c50784eb13f6))) (q (q (w 0x19544f88d2b1822 0x105420c8aa30ae2 0x82c1538d4f16fe 0x2b1c027865b021a) (w 0x94c2708b7093b7 0x270c44049f18356 0x19541c983211387 0x29d40db82351856)) (q (w 0x276c33284230416 0x306a11acac7009e 0x3454267866311ae 0x19942118ac7046a) (w 0x197211ac04f13b6 0x199442e82351ac6 0x179a11ac04f13b6 0x8d46c98db51a5a))))) (q (q (q (q (w 0x199a11ac04f021a 0x217433186651846 0x276c11a86610a1a 0x268c331404f809e) (w 0x1ce464d85fc846b 0x17924edc85d0d72 0x2b1e44885ed182a 0x357a5bfc8910c05)) (q (w 0x18fa606cb3305aa 0x1ce46068b4f0bc2 0x31e2608c7450d72 0x18f260dcb3305aa) (w 0x306e39f8c1b13ca 0x1c006819b1325 0x2ccc16a800b152e 0x18c11887989937))) (q (q (w 0x1e6656386bf0c06 0x2b1e01184071329 0x190a68ac2611831 0x32e2695c73d182a) (w 0x188265cc85d19b2 0x186c2898dcd1346 0x15e266cc85d0c3e 0x144c4d14d2d84f2)) (q (w 0x31e464c8a6f1a7f 0x353e59982f705aa 0xb8435d8d150c81 0x34562ca82cf0a96) (w 0x123a6aac9a30e91 0x34546aa4d639b4e 0x18f26b1cd4f1ac6 0x1adc39d873d18d6)))) (q (q (q (w 0x358a6b4c5131a7a 0x372c6a78d69121e 0x13c42e8cd915a2 0x2ce463b4cd993d6) (w 0x30542f186051b8a 0x188c30e861b156e 0x326c17b4d638c1a 0x21743cc4d81913a)) (q (w 0x35b44688de28f33 0x10f426080ed07b2 0x291c2b7828905c2 0x9e413581b90392) (w 0x89c12582d9142a 0x306c608879905f6 0x358c6c0889d0af2 0x35b64f5804f19b2))) (q (q (w 0x89c46784371b0d 0xbec31f863d09f6 0x36046b6817916ee 0x358c10588a3090a) (w 0x217402789eb19b2 0x276c68a8b7e919f 0x150c10588a3044e 0x1e64608454390ba)) (q (w 0x353c2a182f51836 0x150e42e804f1ac6 0xb843ccc2cf1b9d 0xbec12582d904d6) (w 0x82c451854305ee 0x33646b188cf1a9e 0x150e42e89eb009e 0x89c472848b1289))))))) (q (q (q (q (q (q (w 0x190c31e8641058a 0x2ddc17b82fb0c7e 0x233c6a7854302f2 0x21742428cd91ac6) (w 0x267a245c9eb009e 0x152c662454381da 0x251626e8aa2919f 0x187c3108d3f0c35)) (q (w 0x10544a2804f10ba 0xf44512499f8916 0x2aec334840d005e 0x105c65c49db81f6) (w 0x353c48789db1ade 0x27ac0db899f15a2 0x122c20a885d128a 0x97413c8ad8933f))) (q (q (w 0x15e40ff8be893b7 0xf944434a2595de 0x3ec170840d024a 0x2b4655b8704910f) (w 0x15c46b18d811449 0x122c20a804f09b6 0x2b4437f44db933e 0x1af2512c6fd0be6)) (q (w 0x1aba568c74b1a56 0x1bf43198705182a 0x2b464438ad1082e 0x186c31088cf0c3d) (w 0x233e30686230c3a 0x233c56889eb1a9d 0x122c20a899f09b6 0x2bba245c04f10ba)))) (q (q (q (w 0x2ccc5fd8d8103be 0x22745158c0689b7 0x267e1358a0e919f 0xa34568c0250395) (w 0x94447d4aef8822 0x301a47dc1ad0356 0x187a5bbca0f1862 0x13c42e86191536)) (q (w 0x17e254dc48b18fa 0x1cc439b872f156e 0x3ec5038a24956f 0x94c0e98ab7051a) (w 0x6ac16c8c7d05ea 0x15045464a07835a 0x1cdc399872f144b 0x136c5334a8d8e62))) (q (q (w 0x2a6c2458c7d10ba 0x283c4b08b7689b7 0x122c42e820b140e 0x299a4b0c4db1536) (w 0x283c5bb826b0af2 0x82c26d896111f6 0x122e2458c7d10ba 0x136e24589eb1205)) (q (w 0x195247dc43714fd 0x198428688fb14e6 0x30cc331885d1b96 0x136c31284690596) (w 0x199c02786070cc6 0x122c5ed848b0c9a 0x308c310448b90ba 0x240e289861a89b7))))) (q (q (q (q (w 0x187c027885d09b6 0xa9c02782a50c46 0x77c262404f8916 0x18e46ab448b8382) (w 0x25862a9865489b7 0x281e59c8b6105ed 0x33c247ec1ab11f9 0x41c63c8b5918aa)) (q (w 0xbdc013816b05aa 0x2e1459c8a070272 0xfa42038448940f 0x2d0c3e18ae304fe) (w 0xfa60db894509ba 0x34c2224c35b1a61 0x2516224838d010a 0x29fe1678d690b29))) (q (q (w 0xfa40278a75140e 0x152c6a54a9b890a 0xf5c1324ab79b4e 0xfcc53a89c110fa) (w 0x366c55b859490fb 0xa24146887d1276 0x281c6468a9b020e 0x12141f4804f14ea)) (q (w 0x18ac4ec86bc90fb 0x2766013860d0d7e 0x281c64683e910fa 0xfa6027848514ea) (w 0x2ce417d825316ed 0x26dc081894490fb 0x15bc20a852b186a 0xbd41378c3b148e)))) (q (q (q (w 0x24a447f8b7704d6 0x23fe027820b10fa 0x323447f89d914cd 0xfa463e820b10fa) (w 0x21f666d8b5e87d3 0x17b435e8ba50d71 0x18fa47fc0270c1a 0x205a4a2c5e50746)) (q (w 0x155437f49d9826e 0x10643574a078e62 0x27944a24a9b8c1a 0x265c3a24ab78926) (w 0x18ca4cbcab70c06 0x265a571c6050832 0x2d66646848517aa 0x23fc1058787144d))) (q (q (w 0x2ce454989eb119e 0x318a47fc3e90416 0x299c467892904ba 0x2fec4ed856e9253) (w 0x18ac55f86b8944f 0x2d8601386bf0bda 0x2a6c6d588e315c5 0x152426083e30ad2)) (q (w 0x15c429f89db180e 0x82c5138997082a 0xfa447f81b7191a 0x238e6468ab68ad3) (w 0x1d2c3a283a31855 0x238e64688e30c06 0x41c20883211b35 0x368c5c78bd508d2)))))) (q (q (q (q (q (w 0x12142b488e3082a 0xfa447f8c8d009e 0x23fc5b088a31252 0xfa6027820b07d2) (w 0x248a2b4cb171a61 0x2a0a471cd310392 0x1e1469848ff8206 0x176a494cc6711fe)) (q (w 0x17143ec85d918be 0x13c49483e8932f 0x1764165899687d3 0x1fba494c66b0fb2) (w 0xfc2b447ef975e 0x2e14079816b02de 0xbec25d87de8ad3 0x1f7e079856905ee))) (q (q (w 0x1f642ec826116c9 0x4b463382890cd6 0x15a40b5816f007e 0xfa407987df1842) (w 0x40c57043e9809e 0x93429782f88ad3 0x2541fc882c8a5f 0x72c5c043f9807e)) (q (w 0xd0c01847df800a 0x308a4cbc0a7015a 0x19ac3ec89db804e 0x1af2513c5c50bb6) (w 0x183435f86bb115a 0x29fe53f88ad804e 0x21451385130bb9 0x5ac0db828116f6)))) (q (q (q (w 0x2e1456f89cd0272 0x212616a88489537 0x41c46c813702d5 0x2a6e1538b851536) (w 0xa4415282a714fd 0xfe40b74a7f87d2 0x29fa1fcc10702d6 0x2b7c1fc83e91536)) (q (w 0x289a55bc20b009e 0x9c6dd4ae39b0a 0x36fc69782d516be 0x4dc0b68037010a) (w 0x32525b0cb8515c6 0x9c2ca85170e32 0x13c5c2884916be 0x2adc3c382a3053a))) (q (q (w 0x29fe53f83e9054e 0x1f7c5b2c90902dd 0x15a45b047df820e 0x2adc3ef8a7f16b2) (w 0xa9414e804f0416 0x29fe1f482a3054e 0x1fba55bc93b1ae9 0x1fc4568ab706a2)) (q (w 0x2a6c4628205132e 0xa8c15382a50522 0x13c55588ff07d2 0x170a1a8ca7f04ae) (w 0x2e146658a270a2e 0x2fcc4624a9b91fe 0x2aac12b83511536 0x29fc1f482a3054e))))) (q (q (q (q (w 0x23fc5b04351809e 0x2ade45e804e9537 0x92c6d6850d1b75 0x1c40b68039132e) (w 0x22b447f8ab71252 0xa8c53f83511536 0xa94153804f053a 0x17fa01cc3e90522)) (q (w 0x79416d4351990e 0x27e00a809e85b7 0x1d3a1f4c08f1261 0x3d43dc474f8416) (w 0x24a60798c748f73 0x2952498c309179d 0xa8440c49978e32 0x22d62a788b49033))) (q (q (w 0x2bea52ac2b51889 0x13a446e4a7f820e 0x1dfe2cf877e91bb 0x224a3aec2dd0eb9) (w 0xc241e7489398a6 0x2a6e1388c4a879f 0x177a55bc3df18dd 0x9c425d45df804e)) (q (w 0x257628c895c8977 0x32a257dc18118c1 0xab447d4b598302 0x1ece62987b291f7) (w 0x1725b0c519041d 0x6cc2ea4b7f9a2e 0x2cee0d98b3a8bab 0x33b25a3c483168d)))) (q (q (q (w 0x15342b3447988f2 0x2e961538bfa971f 0x156a515c89d1455 0x22745eb455b8b02) (w 0x2f5e1848bf6979f 0xf3a3bfc5090efd 0xb946ca43cf867e 0x2fa60138c1c97b7)) (q (w 0x2cea5f9cc531a1d 0xb945a34b3b849e 0x156e2c6855a97ef 0x22d25e4c3071791) (w 0x18743a186ff10d2 0x30460fe8c7a97f7 0x306e2f9854f0c01 0x363a25ec2510979))) (q (q (w 0x319a5cdc2891736 0x5bc3ef89090546 0x2c5c41647df820e 0x5ac0b7803f18ce) (w 0xe46824c1d820e 0x1c4437b86b1004e 0x30ce66d86b09863 0x197c2898dc90c35)) (q (w 0x200c1678dcf0a26 0xeb2401c2cf10ba 0x22a46194c3b8462 0x30c601c8c30988b) (w 0x312e32a85530cc5 0x238a3bfc4fb0efd 0x28ec2254c6198ce 0xf24637c4a118c7)))))))) (q (q (q (q (q (q (q (w 0x29640d24c7592ee 0x12744c4844b07d6 0x994142810308de 0x9740e982d9170a) (w 0xbdc17d8a9303fe 0xa161058c311552 0x1afa3f8c9db0fe1 0x1dfc35b49db99b6)) (q (w 0x1d6c4ed8ca10d6a 0x1fc46b94c7b8416 0x2fec16783c718f6 0x30c4554820b0eb6) (w 0xa1614282910416 0x1d6c1428cdb0d75 0x2a4a142c20b059e 0xa042774aa993d6))) (q (q (w 0x31ee151816b17f7 0x2b7c63d814115c5 0x6dc45e820b1552 0x321e286821098f7) (w 0x19ca142cc7b0509 0x31dc34d8a6f116a 0x5bc04e82fa916b 0x27607982a510b2)) (q (w 0x23fc3c288bd15c5 0xb3c43e4285850a 0x5404e802e90fb 0x3cc5eb885902de) (w 0x93445a402f8fa6 0xbdc17c8291053a 0xfc04a409d8fa6 0x40c58b816e916b)))) (q (q (q (w 0x318e44f8c6295c7 0x112c1f58a590129 0x127c24e89890762 0x26d263bc9cd08de) (w 0x128424f8c6f068a 0xf7c2304c7b836a 0x11ac0b6849d0086 0x323633589510282)) (q (w 0x5040b6804308c1 0x112c1ef81a9192b 0xef46898ca9893a 0x31dc16c81b518f6) (w 0xbec57181ff04ae 0x22f4017820b05ee 0x21f42898c7895c7 0x14d41a28c6e98ef))) (q (q (w 0x2b7c5b24c7b8942 0x9c6ba4cb98206 0x32e449d8c7b191a 0xbe41038c7b0762) (w 0xa7463b81b3049a 0x1f4c01788bd15c6 0xa161058c31050a 0x21f2571c17b0bc9)) (q (w 0xa143cc4c318546 0x26f64de86068f33 0x31de33081730c7d 0x29ba63dc1731375) (w 0x32363218b3505a6 0x1e6265cc2d305e5 0x36ea662c20b1146 0x61c4014cd9853a))))) (q (q (q (q (w 0x181c2f3841b0c4a 0x106e66287d3050a 0x26f64de817315c5 0x106e20d82851006) (w 0x200e24e843b1581 0x128204ec09d1989 0x2b8e1e1825718c6 0xc2419c80070121)) (q (w 0x19c43e383b118de 0x106c571884905a6 0x82c04e88a715c6 0x33143e982850072) (w 0x127a048c7990a32 0x150449d83b117be 0xe445482c51a7a 0x24415282f70416))) (q (q (w 0x144c39d8cc50f32 0x1e64289873d0f32 0x154c2868c328123 0xe437b87110e1e) (w 0x6b40ef8ba4813b 0x1c0068b96850b 0x200220dc2d9180e 0x1466218bbf00a2)) (q (w 0x10e42bb889d0cd6 0x24723ccc2a70ae2 0x10e42bb889d00a2 0x9c53982a70ae2) (w 0x72404e8c670f32 0x15bc50a84e30512 0x106c1358a0f04f2 0x15e444e81ff1526)))) (q (q (q (w 0x82c15382fb050a 0x25c05440518122 0x2efc4d083750cfa 0x22746e080091886) (w 0x10e42bb856f05b6 0x258a33ec2a70ae2 0x1e662e28bbf146e 0x319c3cc88a300a1)) (q (w 0x130427184390cfa 0x283c2b785710392 0x106c1358279142a 0x82c04e85771526) (w 0xa142bc81ff113a 0x14604882a705f6 0x9ac13c88dd0add 0x13745bb409d854e))) (q (q (w 0xa14028809d174a 0x244153857905f6 0x22d40b540518416 0xeb4356409182de) (w 0x1ad417186ac8837 0xb8e35e86b90bda 0x19f62508935137d 0x1bf437d84fb15d9)) (q (w 0x225438287010dfe 0x1c0c23c86008f33 0x2ac435e44798e26 0x13ba45ac7470e6a) (w 0x224435848dd838a 0x24d601386b90bda 0x2b8e35784170d61 0x1bba49ac027126a)))))) (q (q (q (q (q (w 0x1d463a887310a2a 0x1af43a187730e69 0x1ae43bf86b495db 0x2a325efc6b70d7e) (w 0x2f7a546c7370596 0x2f9c5424bdf99b6 0x1afc35d86b90d6a 0xb3c2ca80270d5e)) (q (w 0x336c35e4be7912a 0x2f9e167889517ce 0x1ac42f68abf0c55 0x1e9c01386bf0d72) (w 0x22b435847a7912a 0x2f0c32f48ad804e 0x1cec2878732957f 0x1cfc28787369787))) (q (q (w 0x2ed65da88929867 0x318e38585150dcd 0x298443e85091abd 0x8e411f82e7053a) (w 0x18840c5847890fb 0x1e9c3898da70c86 0xa7417b47a7848a 0x237425586a11096)) (q (w 0x1652530c239047e 0x35f432b4935926a 0x11e2487c90f0bea 0x225449a87131b4e) (w 0x12ec079890f059e 0x1e9c15282f705b2 0x11e6122823914c2 0x22b425dc2cf1991)))) (q (q (q (w 0xa4415281f90fd6 0x1ff417c82fb05b2 0x28bc4cb42d988f2 0xb4c6af8a6f0d36) (w 0xb645ea887d05ee 0x11e65308239047e 0x1a6c4cb8417145d 0x2ccc6068c8b14de)) (q (w 0x298423c8aa519e6 0x11e616c823f0472 0x2374284871916cd 0xa8c1ff8c311abe) (w 0x1ff417c82fb05aa 0x14424682d908f2 0xffe44a8bde85b3 0x31fc1138a61059e))) (q (q (w 0x29845f3447980a2 0x4aa34dc05118fe 0x2d523d3c4a11486 0x11e43a187350ee6) (w 0xb9c530869b021a 0x31fc16c8485059e 0xa945f342d980a2 0xa8c4c082d905f6)) (q (w 0x14463f82d905f6 0x91c3fe8c8485b3 0xb0223cc7d318fe 0xbe463f820703f2) (w 0xb6423c81b3049a 0x3504358405180a2 0x105c38242c18d7e 0xb5440742d98e2a))))) (q (q (q (q (w 0x2ed40ec8bcc8d37 0x8742ca477396e2 0x18ec287863c901f 0x22b663b861c90fb) (w 0x1c3c38a8a250e19 0x19437849358e22 0x289668f838c932f 0x18ea521c31314f5)) (q (w 0xffa53dc6b5151a 0x225445a82270f0e 0x1ae45d186b687ff 0x22542ca80270d76) (w 0x276a546c2c50f0e 0x22d24edc787112a 0x225417a89db151a 0x209442d42f587fe))) (q (q (w 0x1ae449e86b487ff 0x165401386bf0d76 0xbd41488787112a 0x307442d42f5878e) (w 0x22d62a68cda878f 0x183435888cb0bd9 0x16ae0d685aa9197 0x220437281d90789)) (q (w 0x268c64c41d99606 0x2fac61d873a878b 0x24d2372c54b12ca 0x1c5431a86b10596) (w 0x1b963728be0926b 0x1afc32289b90de9 0x1b960db81d90dca 0x179c329839d1aed)))) (q (q (q (w 0x17b249ec65f1762 0x329c5f5441b8836 0x5cc32049b99b9e 0x26e411a49db8c3e) (w 0x31fc0db88a303b2 0x89c1e38dbd0372 0x14460e82f705f6 0x24f433043c785ea)) (q (w 0xfe409f87ee9373 0x2a3656f810702d6 0x26e44de86e50899 0x3202372c1b703b2) (w 0x31e43388b5f00de 0x25225aac2270496 0xee61dc8bbf12d2 0x8140d9867d17f6))) (q (q (w 0xa745aa82f9118a 0x76463f82a3054a 0x2a343728235036e 0xa9417a88a3126a) (w 0xe402883c707fe 0x106c35b423598fe 0x87c0fc88c4878f 0x71453082fb05f2)) (q (w 0x268a11ac2f5046a 0x4dc41643ff8a1a 0x2b7c0838b8502d6 0x32041ff873a8837) (w 0xf1e58c885d078e 0xf1c3f882310bfd 0x11346aa8c7f1146 0x21740db88a303b2))))))) (q (q (q (q (w 0x31fc02882350836 0xb4c1e243c785ea 0x29d44518cd905ee 0x14417a841b10ba) (w 0x8d41e38b3518fe 0x10444ba8884846b 0xa8c11f8d26878b 0xbd41ffc981078f)) (q (w 0x30546464235846a 0x1bcc61d86011b22 0x2a3439e81d90cca 0x29d43528743036e) (w 0x221a20dc74b0d7a 0x142152c2a50862 0xffc11a82f50836 0x34a463f423585ea))) (q (q (w 0xffe3c3880e85eb 0x2b1220dc29d1671 0x198c33382cb114a 0x113632686250cb6) (w 0x1443ef83ff0469 0x2c621ffcc7f18fa 0x1a960308c05107a 0xe4388854b1889)) (q (w 0x34ec33146e598fe 0x270a3efc6410d76 0x6dc49d83210762 0x26f44d187de8fe3) (w 0x87422682a50d4a 0x14c410488c4889b 0xf041e182fb137e 0x11321e0caab04ae)))) (q (q (q (w 0x1b9415283c10fe2 0x1441ff8a8d14ea 0x152c40742a5846a 0x237c21388508783) (w 0x19c43e383210762 0x1a8433483c10a32 0x212420d8c991916 0x29d42598039054a)) (q (w 0x14411a83ff151a 0x11b44988310854b 0x14456283c188d6 0x8d401c87130e52) (w 0x2a3410e80b7054a 0x14611a805107fe 0xa960d682a311f9 0x11e21ffc5110dd5))) (w 0x82c4298893162a 0x113611a8051048e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,15089733908562725388294),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(19,516155),(23,1085491218207727769),(28,869265103337013295),(39,7121154851568265969711),(40,1116998822137954398),(46,1835103),(47,66498447057536491931697290),(72,7600842272124739649670),(78,9187564022333110132913),(79,114910240563337),(91,95663820357678),(92,66498742214450520209424524),(138,66498926681891257304948876),(152,117570471193471488694116358),(161,86871888846983),(165,121508115734677),(179,10603716638),(180,14362869846),(205,91819019944070),(206,94018043199622),(207,98416089710726),(208,124804368777350),(209,1000285777286411091199117246489),(210,92918531571846),(211,95117554827398),(212,99515601338502),(219,227),(229,1035923583082487942),(230,13282196230454150496295),(231,134705812611288),(232,127008761307271),(234,12416573609),(235,126455515504777),(236,9150666051479267893455),(240,109413823348873),(243,70124486732194071539032209),(246,972895730300936330),(249,11678351531),(250,11544125578),(270,132504104452159),(281,123616834470152191827386402),(282,1117024661936275550),(302,1080963428250927248),(306,12081062034),(319,136904768495766),(322,136902151119017),(330,4612230989720588820512),(338,132504104542364),(347,1121502422705234089),(349,75263602025642968384438417),(351,32989308665898),(352,67705601859082666419634208),(353,32989308600346),(358,123617277192009961460531234),(359,16644751479),(364,1008923972597653593),(365,128103306305670),(368,118209849475225),(369,614090803521155588703507660848),(378,8486285970618220003390),(385,14794739153262386675778),(397,1085481323139809415),(404,1040449175492542598),(408,1040450275608486035),(414,109412682498185),(420,1049431081818857606),(423,4058770143805031686186),(424,927820695726317583),(425,1486246156249423882),(433,118208171581587),(449,12885680192),(470,4612194984014454849553),(476,8412728725739240865937),(480,1085494519091962077),(482,69823878811471124239122582),(483,127006546452649),(487,16711819465),(489,1026944424327389391),(500,932341339932188702),(508,8523364131641880608902),(510,74962256293719262833090758),(511,1035941171442835558),(525,12953493661),(538,1026940026482163865),(546,136904701452441),(547,1121523315305160857),(548,932356735645139078),(550,1117019164378136670),(551,8301967189356127182993),(557,932356186829086879),(562,123315045737123898500644930),(572,1085473624611864622),(573,531486884946894910),(574,1035923581874356358),(579,98416425255046),(580,4722884455657577889854),(581,127008761061545),(582,1080987068824666158),(586,75264487744119319828267208),(593,1022376496222134319),(595,136355079839911),(596,13282155690358707970088),(600,16711983320),(602,316948619769650501590033653808),(604,4243246590093725286470),(605,74962256289207960046649406),(606,12953395345),(607,788212957448323207),(612,75264192600716640591208646),(613,96218408771726),(617,15503769766),(618,4058765635257266298927),(619,8523422700980246069390),(620,16443408573),(621,810742502202245148),(629,1080992019110232232),(630,1117020816129196200),(631,9150666051479267508390),(632,563012083009732682),(634,1040428282691272873),(635,8486470663288824971398),(641,16108069036),(642,15906611372),(654,1121523315976560841),(655,8486470661086043594886),(656,122408351372412926619615298),(657,16644874357),(660,7895895597313065795670),(663,132506721984685),(668,4612194960923368357905),(669,12416393279),(670,127008761127081),(673,101167217713299),(674,9150670557827942441133),(676,16443408564),(683,14352107386729908715606),(685,37783396511001936975593504),(687,316949224453826638554708967456),(690,15101198493),(692,10671595655),(699,136904298733721),(700,16711688380),(725,12349464745),(726,8486466158039661658246),(727,14942159955973048975366),(728,117269494144196338226946082),(729,15089887040847405711394),(730,3186967),(731,10671571091),(732,15053083661530871677014),(733,96217939001483),(734,711649014735487006),(735,2028448957264014187361744988487686),(736,1040455772629491847),(737,1035908187906162790),(738,80273610948722),(739,15052993570294320398402),(740,41210611666414574447604504961240686730),(742,72846340947973834312122568),(745,1080944184179867760),(746,9187564032779745624237),(748,702641815480746012),(749,1116972981198831736),(750,80273610948714),(751,8854729922345672572976),(752,4612167936026263920666),(756,508960089509019662),(757,828758549375107210),(772,684627416971264024),(787,7896143326083057836171),(788,101167217819795),(803,96216798019719),(804,391845605254864921),(805,116009685147786),(808,127005942472854),(812,945870834471878810),(820,1085494518957662409),(821,80273610948666),(823,1085491219147604166),(824,927840490828922958),(825,963869287847886934),(826,788210208669253766),(827,125903880405126),(829,3579024168757156331537),(830,68009751991583457846370444),(832,562985691508981786),(834,74962293182703809416749256),(836,74962293182703809416757448),(837,98967590600828),(838,11677458478),(840,7121258450306439741580),(841,972895730904776839),(842,117658281451606),(843,113811198828682),(844,1121523865061171369),(845,106114617548957),(846,8265069165717538734161),(847,1085494518152028319),(848,124806650757288),(851,132506722107533),(875,1085495065357689003),(899,1117015863091470423),(934,8264925050529462878257),(935,1080969473349263407),(936,131956832059503),(937,125359158403281),(938,113813011112078),(939,544997684231815238),(940,10671472779),(941,131956831797359),(942,4722659247634904252433),(943,4722659249284238778385),(944,9150621011629736509529),(945,990907380299702411),(946,932357836364963985),(947,38689795484596856347164689),(948,4722911482203815600216),(949,436897547735801887),(950,508963937799643153),(951,3468280637427441385486),(952,8855473062466563088465),(953,9150670554525783679148),(954,10066796595),(955,74962256293719262832951494),(956,972895730972352647),(957,1026940026280878283),(958,7969822188495894134931),(959,4612231016111888195632),(960,1026937277300465809),(961,8412670174545636294795),(962,10671497355),(963,16644882551),(964,508942495779250208),(965,6825871834553210798168),(966,53802733527558347222171718),(967,4612122919274195460125),(968,4169401061505165893649),(969,8412683683694915035271),(970,136354878636151),(971,131956831281259),(972,1080990368768114730),(973,1008911880251637793),(974,11677474879),(975,1013423728900579470),(976,118208171557006),(977,66498004479808205233537172),(978,68915892971992665942253714),(979,557138306461838821665126088838),(980,109962371203209),(981,118211527385238),(982,8486475169635083927686),(983,788217356098846858),(984,968391031765778567),(985,72846340956976084891861126),(986,38690238206454625577926688),(987,1085497268139466959),(988,968361341193633816),(989,127558852821167),(990,68311392898444387619962926),(991,1121523864993988761),(992,38690238206446927184388125),(993,1121528813870399686),(994,123709018415257),(995,132506252411087),(996,9187505493132019638479),(997,113811198828698),(998,963850593868234838),(999,1085492868750647441),(1000,4722659249834732945440),(1001,16174817449),(1002,132506252411081),(1003,15033958529),(1004,80273610948732),(1005,864771402066083904),(1006,1008886590141939808),(1008,106115221586076),(1009,1040455773166289031),(1010,1026944424931369167),(1011,1040449725382910154),(1012,1026919682631073959),(1013,127005405601962),(1014,67705712620638843091812430),(1015,118208171491473),(1017,1035925782508257414),(1018,1035923582478344326),(1019,75264635363109006095352008),(1020,117658348388447),(1021,117661569892447),(1022,12953493680),(1023,7822338331537795268742),(1024,515043509754858294182025461899),(1025,1085492869623152793),(1026,13892837511),(1027,136353804157047),(1028,8412526040113757872262),(1029,869282149525782664),(1030,792729753295634571),(1032,127005539819670),(1033,1121530462063755417),(1034,96217938968721),(1035,113810125045899),(1036,136904768397462),(1037,932341891634380959),(1038,14315123807345938333762),(1039,1117010365936230430),(1040,5050914272049770234129337491775687),(1041,87421711753363),(1042,118209916428351),(1043,118761685434515),(1044,7084265876919165763648),(1045,716150965162065966),(1046,82473171107974),(1047,788217356300238987),(1048,932341340804694166),(1049,136352327721024),(1050,117660630048832),(1051,10671538323),(1052,136352327803005),(1053,1121524408642306150),(1054,1040449725382910094),(1055,101165741334675),(1056,995357646566055968),(1057,16644833409),(1058,1121524411997741135),(1059,121508719665298),(1060,132504104575133),(1061,8523422688884410425519),(1062,963865988372881454),(1063,125908443971679),(1064,68917073707744516361486534),(1065,12953444521),(1066,1085489020191482032),(1067,8154433764214355206280),(1068,1013416029702004872),(1069,11678236735),(1070,10603716655),(1071,954867036932235413),(1072,927837191353917486),(1073,131951999442974),(1074,16443400372),(1075,127005338452110),(1076,131949516464240),(1077,1035941174596984862),(1078,113260301770782),(1079,85766269542459),(1080,1035913683047817277),(1081,85769557909565),(1082,927847083804196911),(1083,8892344067255361183910),(1084,1117005967889727583),(1085,1117010365936238687),(1086,126454307086364),(1087,7084252354570109820987),(1088,1040455773166624934),(1089,86868331618334),(1092,1121521666642116812),(1093,1116971880411979792),(1094,1085495067303862445),(1095,972895731307430035),(1096,4169401061505165950993),(1098,16108011631),(1099,16443138194),(1100,15436791927),(1101,1035914786183626779),(1102,16711983288),(1103,132505715417264),(1104,72543814295617704243101838),(1105,16107552879),(1107,123152752181295),(1108,123156980162656),(1109,1080987070167130256),(1110,8855148809893817745441),(1111,1040445877024571527),(1112,4611978786491785805853),(1113,126457998590099),(1114,4722911478904609554491),(1115,7084382987553988771984),(1116,1121521666642125017),(1117,4722929496600915484701),(1118,1302675),(1119,4612231017211802509404),(1120,1026938926702100680),(1121,65289669010057027776749704),(1123,1121523865866707160),(1124,15906472108),(1125,554643082094203009975424860192),(1126,4722929492202868924445),(1127,1121528264047132852),(1128,8412692694193309008011),(1129,123709555384531),(1130,15369437304),(1131,1116979576859156510),(1132,127003660533898),(1133,16443449524),(1134,9150666051479267565736),(1135,125908511481958),(1136,128107534688406),(1137,1040432679663845514),(1138,563016481593065532),(1139,563012083009683516),(1140,936862532081139847),(1141,170157800778040553344717729201773397532706),(1142,33248374904215516744040465),(1143,8486466158035635101830),(1144,11879669898),(1145,136904500322512),(1146,41377110001486067257503549450413891616),(1147,596758433233301061579059953696),(1148,936862535705477262),(1149,136904701567129),(1151,10671497351),(1152,136351119769643),(1153,83570333179928),(1154,1085492868750647503),(1155,1026944424864309452),(1156,1035923581874356367),(1157,113810125013127),(1158,127008760782983),(1159,1008893188419747873),(1160,4169459592354651783182),(1161,38688024583653332080656413),(1162,3505174140419945242649),(1163,614090803520876339683859619888),(1164,972895729025728659),(1165,8855486620551492485288),(1166,87421308977238),(1167,13825359983),(1168,96218677321870),(1169,101166211129482),(1170,132505044328590),(1171,1121528813870399654),(1172,87421308977176),(1173,1026944424595808413),(1174,125359426830543),(1175,1085491220020134095),(1176,132506655137993),(1177,716157562165182522),(1179,1116998273120706712),(1180,1080959577744744497),(1181,13825335343),(1182,72543149947084032363061278),(1183,96217334956167),(1184,8412728726839155613899),(1185,563012083009781840),(1186,8855139796093801996316),(1187,118211594215559),(1189,1026942225639629000),(1190,15571148975),(1191,1040449725315760270),(1192,1085492869623087313),(1193,8412710711340798976150),(1194,1026944424931434696),(1195,936862535503962271),(1196,1121523865128206516),(1197,1121523863249158325),(1198,355820107844632593),(1199,136904768684244),(1200,963857189662777374),(1201,87421510361227),(1202,136349106495504),(1203,74962293209726508034818248),(1204,1026944424662982860),(1205,1121523865866666196),(1206,968389382498336903),(1207,1121521666642092236),(1208,4612231018861204095058),(1209,864749956622573611),(1210,15101264077),(1211,1117016417008984216),(1212,4612231017210392879163),(1213,125359426871496),(1214,34156212967058508257304590),(1215,87421577486478),(1217,125908444364895),(1218,7896134285344537362527),(1219,12953518253),(1220,15101296841),(1221,117661569466463),(1222,963883579619401744),(1223,963883581632667694),(1224,1080981572138434655),(1225,136902151127206),(1226,977398780709625990),(1227,927804197481619471),(1228,1026944424595849423),(1229,562985691509030944),(1230,564555066033151200969620537478),(1231,8486353555403184652456),(1232,123709823754385),(1234,4612217503663067480126),(1235,127007620407462),(1236,1121520016703504534),(1237,4464404833902378024992),(1238,4353940568632795340862),(1239,1035945575999725773),(1240,1121528813870252208),(1241,1026944424662892697),(1242,1085495068847743184),(1243,8486439136440018452626),(1244,8855364983774905753630),(1245,3468253615829677219862),(1248,1040449725517127830),(1250,114363102093451),(1251,69520835262925175679074351),(1252,4722911478904609554494),(1253,936862535235395729),(1254,10671595662),(1255,716157013214765195),(1256,11745353867),(1257,28412671625748202878320657),(1258,28412671639259001760432145),(1259,132506655146153),(1260,113810125070475),(1261,702645112404189215),(1262,8596714223584733315142),(1263,1035943926128033942),(1264,1035925232752582790),(1265,136904768684201),(1266,38690238350587407785787421),(1267,3210012709596625575950),(1268,932332544376094859),(1269,15503655081),(1270,118761685926023),(1271,114363102478471),(1272,132506654875817),(1273,136905573990553),(1274,968388282986668167),(1275,5276264235128024588326),(1276,8412584591307564245134),(1277,16443400371),(1278,10671562894),(1279,1085491219147604103),(1280,8486475169637500305608),(1281,132506722107595),(1282,8486479672687237652682),(1283,1080990368768385136),(1284,136904701575337),(1285,616567892894588977933727752392),(1286,1121520017039089872),(1287,1035929081311772840),(1288,116010826219667),(1289,9187564043226314367183),(1290,12685058214),(1291,136904701657257),(1292,8560329705974331457736),(1293,74962256293718159898493070),(1294,1121530463808970968),(1295,936862535235461255),(1296,557139516568069891033834291304),(1297,11141300370),(1298,62569364289242712597422128),(1299,9150242661980829499486),(1300,1080992019110232231),(1301,9187559539074112323751),(1302,616559428347311871236395253830),(1303,544999334170386520),(1304,75264118786712700272099528),(1305,936862535503929483),(1306,4243233079294843084879),(1307,515043509754858295831762706571),(1308,1121523315238314134),(1309,15101239504),(1310,1040450275608510671),(1311,1121528814205984976),(1312,4612217505313207337022),(1313,118761684787223),(1314,4464404833902377828377),(1315,136905573990593),(1316,7342335619424651501590),(1317,38689795484596856615723040),(1318,4722803380417381130272),(1319,5571353593511147724826),(1320,1121521666306465887),(1321,127008962789574),(1322,1013428676367556761),(1323,132506722107596),(1324,990879339733221515),(1325,106115221594278),(1326,127005942292615),(1327,123708816728209),(1329,9187564043225576104141),(1330,38690090871222504912330777),(1331,9150620958850359738430),(1332,101167016583337),(1333,127008761258150),(1334,123615100291544634567647238),(1335,1116991675178483832),(1336,12349415590),(1337,4722884457306241294398),(1339,9187564041576107335884),(1340,4612122919273658318877),(1341,8855473069065377882214),(1342,792729753094414482),(1343,7932901688646181142558),(1344,1026944424931295389),(1345,87421241925767),(1346,4612231017211802476632),(1347,1012654900665982928595003260938),(1348,6825871803763126566944),(1349,122105197422654854925770786),(1351,10671472775),(1352,1121528813669064924),(1353,8855306451275415355536),(1354,1121515067826962569),(1355,1026919683100868776),(1356,7379494858986439647366),(1357,12685058198),(1358,1049465171377447046),(1359,75264524642109967228846280),(1360,972895731106390183),(1361,136904768684225),(1362,12953551001),(1363,87421510377614),(1364,8855477593009728897168),(1365,132504104698001),(1366,106114684657835),(1367,1117024656970113136),(1368,4722884457306845331515),(1369,118761685827737),(1370,130305953980587),(1371,8855450582408893153424),(1372,6825871803763126665248),(1373,127008090284167),(1374,8412683688093364576391),(1375,91819825029150),(1376,1085492869623152852),(1377,1085486821168218313),(1378,1085492869623152855),(1379,119310837670039),(1380,132506654998729),(1381,576949579437753854169768378502),(1382,1121515068766748853),(1383,125359158263965),(1384,1035937327380496551),(1385,1040450275608092807),(1386,9187505488183881703623),(1387,508960090381475872),(1388,136902151209136),(1389,16643973207),(1390,4564057206447332929401241392496780),(1391,15503450247),(1392,10671595670),(1393,1008923972396064826),(1394,1121521666105204940),(1395,113810125013137),(1396,8560329705974532849870),(1397,1121521666105114777),(1398,74962256289160680509980766),(1399,69521204589656106704634006),(1400,1035947225669755014),(1401,9187564043226448634072),(1402,136905372664009),(1403,9187519005580102107337),(1404,113810125045905),(1405,4722659249833927499793),(1406,386275982495474803216956743709),(1407,1121523315305537689),(1408,792729752825897095),(1409,1044962122311327951),(1410,1085463728873414798),(1411,1103507267192979656),(1412,4611978784841914384401),(1413,1040450275608486041),(1414,9187564044322335940742),(1415,1085485721589465289),(1416,1040449725382910157),(1417,87421711663243),(1419,12349202567),(1420,927828394320977935),(1421,8117513262166759915663),(1422,66498853124626031253307535),(1423,1085463729074946190),(1424,1040445323644903559),(1425,15571148998),(1426,932356186829086859),(1427,132506252443855),(1428,96218408665226),(1429,1085463728604979342),(1430,1044962122311000233),(1431,136903225057464),(1432,123709823770769),(1433,106115020071065),(1434,106114483200145),(1435,8412728721337704718481),(1437,1121528812594897041),(1438,927837191353647150),(1439,4722884455657577889851),(1440,1121515618052587615),(1441,1121530463808970936),(1442,4722875446807444717585),(1443,2914864812663677116438),(1444,508960090113040416),(1445,563012083009585200),(1446,9187559518732476022928),(1447,1080950782457413659),(1448,131950053392449),(1449,7600923336362504347663),(1451,797233348962942992),(1452,3468280645673778593809),(1453,9187564041576979865757),(1454,7121253957703337918578),(1456,2914864813214439653390),(1457,96217938993287),(1458,1035923582478368914),(1459,8412526042313250930856),(1460,810742502202261534),(1461,118208171565190),(1462,864790096045736000),(1463,7084337941660231131200),(1465,815247750492995727),(1466,12886327359),(1467,1035929081445990568),(1468,1080981022584717456),(1469,8523413693231168536710),(1470,7969898747490334834833),(1471,1121521665433641055),(1472,11141374099),(1473,968360791436935192),(1474,10671595667),(1475,968370137823658119),(1476,1080977169931051089),(1477,96218677100679),(1478,87421577379898),(1479,4722911475606074622008),(1480,9150634525731381903510),(1481,15571148966),(1482,8892375604000980631728),(1483,4624867290104531573915252033724550),(1484,4722875446807444709393),(1485,8486470661088325566614),(1486,1040449725315334291),(1487,118208171524230),(1488,14429708422),(1490,136904768495796),(1491,1013422628717961364),(1492,788217355763310608),(1493,968361340858089606),(1494,118209446797447),(1495,968361340858146959),(1496,8855148803289835233310),(1497,136902151110825),(1498,9150670554525783654568),(1499,118209849475219),(1500,127005942497455),(1501,1040445325188653191),(1502,1040455770549117063),(1503,1026944424327389329),(1504,96768768532615),(1505,15435972719),(1506,9187577558973266985127),(1507,4722875446807511826479),(1508,1008923428546789520),(1509,1013431425616298014),(1510,96768768704678),(1511,9187559539074112315559),(1512,1121528814205984944),(1513,8892357587952868196564),(1514,1117015867252736089),(1515,132506252288153),(1516,932346289748041894),(1517,3210089279036695240729),(1518,131957033476281),(1521,1013423729169260689),(1522,96768768655499),(1524,436884901942657053),(1525,136353267245134),(1526,616566683673612449276073984144),(1527,91819892498566),(1528,7084252339176946802713),(1529,1085489020795486384),(1530,134702523916454),(1531,355810211233259542),(1532,972895727415115923),(1534,1013425378637856907),(1535,990907380635222155),(1536,8597218685024632193230),(1537,1008889887065841751),(1538,8892344068353730928655),(1539,12349505702),(1540,6825871803763126665264),(1541,136905372336297),(1543,1121522216330772632),(1544,1067478468093370536),(1545,1026944424528707788),(1547,564568667813847565138505597096),(1548,562982392370028573),(1549,1117010364996706320),(1550,14429913247),(1551,1026944424931434711),(1552,87421443252359),(1553,4612231017211601076286),(1554,563013731270271036),(1555,4612194985665400274992),(1556,4058576456583313965070),(1557,4464548966684519170080),(1558,15435948090),(1559,118209849376903),(1561,15436054639),(1562,510078449605780451109529911328),(1563,16107184225),(1564,130303940485286),(1566,1080990362393010288),(1567,70428415458710739180142726),(1568,136904768422068),(1569,9187577552375861838017),(1571,9187577558970179903655),(1572,94018915647627),(1573,117658348347422),(1574,927820695726727249),(1575,9187505493132288057501),(1576,1085494517682217105),(1577,16175112368),(1578,38689869460741929801596975),(1579,16711688368),(1580,1040449723772035231),(1581,792729752087707787),(1582,1117024664486740134),(1583,4612231017210728382493),(1584,127005942341770),(1585,1035951073422860384),(1586,10201063448),(1587,12349333651),(1588,96217939026059),(1589,4612231017210728374301),(1590,12685041810),(1592,10671571097),(1593,8523422706478744207567),(1594,614090803336724210853124178064),(1596,98967590600810),(1597,3468253615279787155478),(1598,15435948079),(1599,11677712430),(1600,481917598943272974),(1601,4058499894839288782865),(1603,4169243410226689130510),(1604,4464643551073391067198),(1607,963857191876902935),(1608,1008885483583037465),(1609,810742502202146832),(1610,120960373219467),(1611,1035926881885814886),(1612,98967590600818),(1613,75264044855606920887902361),(1614,5829747652923090518081),(1615,1085495067438088337),(1616,4612217505313207337019),(1617,32989308665882),(1618,8265069139324829949967),(1619,355810761995763743),(1620,41210631956251515882292979054442332294),(1621,10603733055),(1622,136904298659993),(1623,4612194984015730008111),(1624,8412728729038312677529),(1625,8302030247994227081244),(1626,125358554284109),(1627,1121528813870096557),(1628,869295895300407453),(1629,4612122903329330561041),(1630,126457662595150),(1631,64683398121143515860746326),(1632,96217939001489),(1633,131955220668523),(1635,932341891634380939),(1636,8855473053671543783486),(1637,87421711687819),(1638,1040450275608486038),(1639,114363101986955),(1640,114363102011531),(1641,797205857883873312),(1642,1121530462734844057),(1643,562985691509096480),(1645,576525630872207419),(1646,1085495068646047889),(1647,123709555335313),(1648,8412728726288996737169),(1649,1026944424595398801),(1650,1026944420635943057),(1651,4612194960923368349713),(1652,833262149673730190),(1653,126457662529583),(1655,716158662683549838),(1656,7896075762190894997590),(1658,1035951623716331725),(1659,8412728726838752960665),(1660,1026944424864219289),(1661,8486371572000918749358),(1662,4169256928722756698144),(1663,8412728728488490205391),(1664,1026944424863801489),(1665,4612194960923368480800),(1667,1080987064529297504),(1668,6825858310556631916575),(1669,9187564043776405471408),(1670,1121528812259319953),(1672,96218610016398),(1673,1085492869623161041),(1676,136902151209141),(1677,4722897966455855734831),(1678,1121521666642018461),(1680,132506252443793),(1681,7896075755594160406614),(1682,1085495068646301872),(1683,127005942481071),(1686,136905640911029),(1687,131955220668463),(1688,101164868780166),(1689,7600923328665922953231),(1690,62266763971508573785415695),(1691,8265136755452319170704),(1692,1080949679992610877),(1697,1121528813870317752),(1698,6494015106405159256204),(1699,792713258406576209),(1700,8117513263266808783002),(1702,959353042628714636),(1704,702640713217089569),(1705,5829860261057596014622),(1708,4722659249833994739744),(1709,1117019162029252638),(1710,716158662482206859),(1712,7084333421016294211678),(1714,7084252339176946802719),(1715,1026919682966642856),(1717,136347495292971),(1720,131948911910955),(1724,126451824091242),(1725,8855364976073895190575),(1727,1117010369157455950),(1729,562982391833141274),(1732,8855301930079440609313),(1733,864774697848676383),(1734,711652310518341665),(1735,8486470663288825249942),(1739,9150512885652569923662),(1740,1116976276981882938),(1743,7895891089862395871265),(1744,954862089062776981),(1747,1116978477548707933),(1749,963853891463290969),(1751,71636529450430093679771784),(1755,711652313672720417),(1756,8486186877131357364311),(1758,12685082790),(1761,6789212565475876470904),(1762,869295894763380881),(1763,7121294487350735511666),(1767,5829747652923090518063),(1775,9150593986187239162008)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2394832 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x349c14e8aad16cd 0x11340e2821f078e 0x8d4028824718a6 0x8d65348a0e80a3) (w 0x1af202ac05506f1 0x26ec31d437995c6 0x209460e43c78cba 0xbce12882f2889b)) (q (w 0x1ae2352cbef02d9 0x2f92372c6bd1196 0x40441347df8376 0x362c6c6864e8fe3) (w 0x1b5454286d0901f 0x209e0ca85ee904b 0x22161068d350425 0x209636588250d9d))) (q (q (w 0x6645d4488785be 0x2e14513489396de 0x59c4f2862b1996 0x164444386bf0dca) (w 0x12145ea8051004e 0x65c30644bb8976 0x142430c46e58d52 0x9c412819714ce)) (q (w 0x14425d8d890dca 0x332225dc48517aa 0x11340b346e58f0e 0x14401386a905be) (w 0x20b2226c4bb0dca 0x1d6c6b044bb81f6 0x245a412c78700a2 0x3cc40a85ed046e)))) (q (q (q (w 0x1aa435c82df02ce 0x113441286e5004e 0xb2435d444d80a2 0xa3c0658a228dcb) (w 0x221e1488b8e904b 0x354a294c0fb0a51 0x15745e348a581e6 0x183a462c22f0b2a)) (q (w 0x31c44b18827904e 0x16f4452816a9197 0x10340b448fd8c12 0x183a48bc415082e) (w 0x5bc31680f30316 0x193a49ac03f026e 0x247441649499aca 0x14a43044981827e))) (q (q (w 0x3cc30249a38182 0x12ec30449bd826e 0x6a408682bc8977 0x12ee25d8d31034a) (w 0x25240c881850c49 0x1b040c286529293 0x1b2c0c2865c937f 0x23f60cb88fc9387)) (q (w 0x289e3ed81850b79 0xb0a530cd030e95 0x11345764a699202 0x29d604187a0889b) (w 0x20c2226c7870899 0x143c3664a8d81fa 0x1245194aad8d96 0x2b8e0398b049467))))) (q (q (q (q (w 0x2bb62e1850f0bb9 0x1b2c36884890d99 0x2c5614f800a960b 0x186a59ccc330b29) (w 0x1f7a3b0c7610a1e 0xa5447547df8486 0x2dd43c382f4852b 0x2ab42ca42f580a2)) (q (w 0x1ab2475c6a9004e 0x18325aac6b50a2a 0x59c2a08c7114ca 0x9c16f86bb0d7e) (w 0xf4448242df91d6 0x2842532c5ad071a 0x21c5324a118196 0x145438e86ed14cb))) (q (q (w 0x29943754b5f8a1e 0x2d7c38c872f0a22 0x29962308a111a62 0x1514104820702b1) (w 0x33c2a18c790413 0x145430d86ed0892 0x82400645458a1e 0x1bac22480cf0a86)) (q (w 0x1c6439786190a22 0x21f42d58a650a8a 0x118c23482910536 0x30b4164848f1356) (w 0xbd416f88eb14ce 0x2ce4028844d0f0e 0x826028878705be 0x1fc425d8a751939)))) (q (q (q (w 0x82420b8169082a 0x1443c382f511d6 0x124669822085bf 0x8f458a45458086) (w 0x1c643d9845114ca 0x10441e8854516be 0x1d8407d89171722 0x1f7c16f8c2d1866)) (q (w 0x108c0b487f10976 0x23ac1048415082e 0x1134242805105ea 0x22cc23e42098f0e) (w 0xbd61ff872e85bf 0x1aa21ffc9050711 0xb0225dc0271956 0xb062428c7d19b6))) (q (q (w 0x124c61a83931389 0x4f41608c7f15c6 0x24cc25d42c1808a 0x2bb445a4545804e) (w 0x2bf23b0c66b0b86 0x30b4556887d0a82 0x4ec2ca8bc31866 0xb0616085450ec2)) (q (w 0x151602884bb14cd 0x150416484691849 0x30cc6168aad10fa 0x50409e85451786) (w 0x3424145454580a2 0x19ac3ec87db0b7a 0x26044d1819f0336 0x108c0b487f10a8a)))))) (q (q (q (q (q (w 0x1441608415082e 0x8263c38209089a 0xbd428785150dd9 0x1974287865e8517) (w 0x11c01f85ac8583 0x6640cb85e285eb 0x232c07989630a8b 0x1d8447e87da8ec3)) (q (w 0x1d860ae85b702d6 0x5bc0c881971379 0x48a3d9c03f126a 0x6442ec40bb8176) (w 0x1d843d987db0272 0x2ac43264761917a 0x17ba3d9c1850cc6 0x1f7e6a8862d031e))) (q (q (w 0x22d632d81850d91 0x232e0288aad1391 0x1d844e184bb0f66 0x61416080510412) (w 0x1d8425d89c31196 0x3342104c0510412 0x1dd46514761876a 0x6c594477585d6)) (q (w 0x1ece00280031446 0x232e02e842f1575 0xc960e4832509a5 0x18c435689150c21) (w 0xab41c1816908fe 0x238c09c8291054e 0xc46583250ff6 0x213c5bf4383800a)))) (q (q (q (w 0x1ece0e187b288ff 0xe420a1c47f0285 0x14511802508be 0x50e0a181030116) (w 0x40c1c1800516c9 0x50e3d981430ff6 0x10321c1c92d00b9 0x50c084842f08ba)) (q (w 0x40c0b5414380ba 0x120437e41438286 0xd544b7447f8cbe 0x1fec4b783828dfb) (w 0x1fec67a805d109e 0x6dc0e8805d0286 0x12520a1c1430ff6 0xc7c188846d17a6))) (q (q (w 0x103420884b107a2 0x50c084842f1196 0x740b7414380ba 0x232e08180051446) (w 0x1d72471cab707b1 0x32bc3fc48eb8536 0xec418d868491fb 0x23f218dc05d13fe)) (q (w 0x198432e8663094a 0x23f6465847f0c9a 0x120435781ef0f31 0x50c427831b11fa) (w 0x232c3fd847f109a 0x232c3fd81b703a2 0x7400d8a228637 0xc6e3d980050636))))) (q (q (q (q (w 0xfd62c783f50971 0x12e61aa89090715 0x1c643908523145d 0x105402e89690e52) (w 0x1abc1d284b88d5f 0x104402e8143000a 0x12e618d81090646 0x1abe0e1808d1651)) (q (w 0x1ba225cc0030972 0x2af23ccc65b0906 0x25a44f6841107a2 0x120c37548cb80ba) (w 0x35ec3bf48fd8cba 0x120c37686ef0dea 0x21e402e89a11372 0x50e43088fd0286))) (q (q (w 0x50a3bfc17d0c21 0x1e64465846d127e 0x424002805d0972 0x120c37741438636) (w 0x1449f44b98cc2 0x11743d048618212 0x145118909128e 0xc6c43089158212)) (q (w 0x11644ff41438286 0x17418d810912da 0x11b41858ac0925b 0x1743cc81091196) (w 0x24540a1892d0636 0x134a0a1c31b0f66 0xc6c0a181c9064e 0x1d2c58486bc8287)))) (q (q (q (w 0x5044f4431b8c02 0x232e0478674864f 0x245633384830de9 0x109c20383d30711) (w 0x10c1c7492d80ba 0x27e4406800a9267 0x24d606e8158901b 0x24fe3e684810b79)) (q (w 0x1bee37d84810cb9 0x251e37f84810cc1 0x235c1fac3f5145d 0x120426886631106) (w 0x2a14394488390f6 0x1ca246bc7250e5a 0x1c9438e872d117e 0x10bc25849818e42))) (q (q (w 0x26e624186f09347 0x272632f84830dd9 0x28024dcc9b90cc5 0x27e624a89e987a2) (w 0xe0c4ffc4151509 0x1fe443d88830e02 0x213c3fd86fb128e 0xe2418987568df7)) (q (w 0x1d244b484a506aa 0x1d5e02e873f0e5a 0x20b406388870511 0xe242018461007e) (w 0x25a41aa838d125a 0x10540a1805d0b0a 0x21ec542872490f7 0x1d5e26884150eae))))))) (q (q (q (q (q (q (w 0xf4c2c285230ed1 0x17421384150eae 0x176c063878c8a47 0xc4c2018461007e) (w 0xd541c6892d0712 0x1d1c1e98969094a 0x163c29187290e7a 0x17421381430b16)) (q (w 0x148c46b89548a47 0x148e02e842d082a 0x20b4063878b0511 0x24b42018b1d007e) (w 0x25a41aa838d0712 0x50c02e858b0b0a 0x21a44aa83d3082a 0x109c29187210e86))) (q (q (w 0x29ea291c05d085a 0x2c7401f882d0276 0xe341c4892d0806 0x1742c2896906aa) (w 0x25541e987190286 0x10b429187350e32 0x148e37d805d084e 0x148c2c5c49d00b9)) (q (w 0xc5c4c083108eaf 0x11b423584510816 0x148c3ab805d08c6 0x27fc51045238df6) (w 0x134445f84fb08c6 0x27244dc891510f2 0x161429188fd0972 0x2942291c05d0b1e)))) (q (q (q (w 0xe0a2c7c523109e 0x1742c7842f0962 0x30fc4b543838a46 0x17442783d312de) (w 0x102c25888208b1f 0x114422a858f085e 0x1741c1846d08d6 0x30021c1c5230286)) (q (w 0xf3c4b5849908a2 0x1e645a089f9060e 0x17429183830ff6 0xa3c07982bc8707) (w 0x6940cd819f1a62 0x12941fa45238352 0x170c2e2854109a2 0x174c3e685db0bba))) (q (q (w 0x22f41c143f58fb2 0x163e04288ee89a3 0xe0c0a184d107ea 0xfd61c181431742) (w 0xe0a37dc8e300b9 0x50c26889850eb2 0x32044c5475787ea 0x20c4c7823105c6)) (q (w 0x258c4c6875700c2 0x264426889850282 0xfd41c181430b0a 0xb8e1c181431742) (w 0xb8c0a1867714a1 0xfd61c181430b1e 0x176427d88cd0cd5 0x16143ec85d30bba))))) (q (q (q (q (w 0x163c02e846f08c6 0x22f41c1814307ea 0x1fc441643f58706 0xfd4083842f064e) (w 0xb8c1c1814300ba 0x12841e783c887eb 0x1bec5fe896f09a3 0x1744c2814112c6)) (q (w 0xe0c0a188bd1306 0xcaa2c2c3f505c6 0x12c420883d115aa 0x1614083842f09ee) (w 0x50c02e82e307ea 0x2b0c4aa42e38706 0x26bc42787c7093e 0xe0e171805d0762))) (q (q (w 0xfd634284ad1405 0x161652b84ad0d11 0x1dca2c7c2271851 0x31c3f9828f0432) (w 0x140458e803f105a 0xe3449689670806 0xfd4186846d0cde 0x50c217842d0b0a)) (q (w 0xe0c171805d0762 0x2c3c2568310885b 0x11b4235845514ae 0x1741d8842d125e) (w 0x280a1c1c38305c6 0x25bc50283f5068a 0x2a741c48455125e 0x50c67a8a57095a)))) (q (q (q (w 0xfd6171805d0762 0x10b60838143173d 0x14b21c1c38307ea 0x16121fac4ad095e) (w 0x127c23689b5068a 0x1722c2c98300ba 0x10fc4aa8677893e 0x260c02e82e30b0a)) (q (w 0x161602e84a10706 0xf7c45e8c951309 0x17423587fb0286 0x2544235849d0d0b) (w 0x17417189830b0a 0x40428f45858706 0x114460089b48a3f 0x1e6433b846d12d2))) (q (q (w 0x16141c1805d05c6 0x20b404189088d13 0x41c5b5851f0f42 0x16140a186890df7) (w 0x25a44f446898706 0x16141c1879912a2 0xb8c34483b7077a 0xe0c2c286fb00ba)) (q (w 0x31cc33b42e38286 0xb8c3fd884f00ba 0xff652983fc8707 0x21418c85b70ffd) (w 0x115422b838d0712 0x11ac23682e30286 0xe0e1c1867700ba 0x6dc250899507f9)))))) (q (q (q (q (q (w 0x1740a1838305c6 0x161421f8af68b0b 0x19dc236846b0622 0xe0c4c182e300ba) (w 0x1a261e0849e8b0b 0x1741c189830b0a 0x684440438385c6 0x7b6190833103da)) (q (w 0xc841c780431282 0x50c02e88df0fce 0xcc61c182e30966 0x120c6bd8c810d59) (w 0x2c644e484b9127a 0xc74228840a8907 0x11ac4b484b98622 0x1743cc867708da))) (q (q (w 0x2e84198838305c6 0x1fea198c3830286 0xef4188846b120e 0x1741d883b70f32) (w 0x2f7432843838662 0x101c2418b3d0f76 0x10bc21383fd177e 0x1742c981b7093a)) (q (w 0x1fec1c1833105c6 0x11ac25c44838f32 0x1e64241849708da 0xcc4171805d0ff6) (w 0x28f41e883d28907 0x1740db81d9085e 0x12cc46f83830662 0x17ca25cc48305c6)))) (q (q (q (w 0x251c1188bb10902 0x219c240c84d1696 0xecc1c982e3008a 0x251c198805d0906) (w 0x71424045858706 0x24fc06080c7051e 0xe141c084610b0a 0x50c3e483fd07be)) (q (w 0x251c1d982e30726 0x17419883d30706 0x11821c0c84f0906 0x12721c1cb29008a) (w 0x1fe423f81b70702 0x1f921c0c05d0972 0x17417184b311be 0x213c3f243fd8662))) (q (q (w 0x120c198805d07fa 0xff621683818702 0xf644c2814108c1 0x50c34288bd0ef6) (w 0xff44c183810662 0xcdc591442d8b16 0x11b423583110682 0xb8c02e8983085a)) (q (w 0x2ffa216c3fd0662 0x11fe3ff83d90282 0x1a941438bdd0989 0x1ddc654838504ca) (w 0x11fc187843b0872 0xb8c1d883fd0286 0x6dc21683a50756 0xe0402e8331117a))))) (q (q (q (q (w 0xff629e89ea85c7 0xb8e02e82e30939 0x115c0b680850ffd 0x50c171846b117a) (w 0x10b41d283ab0702 0xfe202ec05d0662 0x6dc0ec41438fde 0xb8e1688d5883b3)) (q (w 0x2a0a198c18d0bc5 0x4d405c4381820a 0x3d607a88148757 0x127a216c45302d5) (w 0x64c2f2445392f6 0xcc430244578312 0x17f40c9861c8663 0x1206078890a88ff))) (q (q (w 0x120e0cd81a509dd 0x29da25cc4dd15d1 0xcdc205453d87ea 0x162e0a085c48b0b) (w 0x3722c9c08f1399 0x25ec67c40bf817e 0xcc206ec3bd076e 0x1742ca433188ae)) (q (w 0x167c2cb87448b2b 0x330c28587388cef 0x1a96100825e8d0b 0x104237dc1ef16c1) (w 0x1d0a3abc01f0036 0x17923b4c5970b32 0xcaa2f2c18102ee 0x41c3d084110eae)))) (q (q (q (w 0x185464886568ee7 0x26fc37347779b6e 0x1c340c286cc8ef7 0x1e360cc85fa8f17) (w 0x197a3ccc0270f69 0xb4c68c478b8f16 0x183c0b9864e8f6b 0x5f430247f98c5a)) (q (w 0x208602e8ca08ff7 0x20b636681970c35 0x1c32247c05d091d 0x64c2fa478d8f1a) (w 0x14c22a2c5450c2a 0x94c5d9484d99a6 0x1b0428886cc909f 0x21e602e8cda90d3))) (q (q (w 0x1b2a1b6c36d10a9 0x269242ac6c10a2a 0x13a44f1487b80ba 0x1b4c2a686ca9107) (w 0x330c34286ec910f 0x22fe1df84a08ddb 0x1fda170c2ad05c1 0x167436747f78962)) (q (w 0x19dc3a548cd8b32 0x1fee0bb87fa8cef 0x2eca46bc54d0e61 0xc7c3c948e3847e) (w 0x20b6416870c91df 0x1b1431a81770cad 0x144438648fd9292 0x2ae432849078dce)))))))) (q (q (q (q (q (q (q (w 0x57e02e815e922b 0x57a46bc8d70e85 0xe64330492d81c2 0x1cc513493d8ca6) (w 0x151441386c4927f 0x1d2c2d186d4904f 0x62431245a39072 0x1fe63fc87fb0c0e)) (q (w 0x19da3fdc2dd1495 0x71c58046778ed2 0x58602e8160838f 0x1b52248c05d0921) (w 0x28023b4c8cd16a2 0x271a41cc3e107ce 0x341c38a48cd80ba 0xfb43fb4941986e))) (q (q (w 0x259e0898150928f 0x27524b5c06f02c1 0x174644498180ba 0x26161c98bc69307) (w 0x262e312818d0bcd 0x263631f81910e1d 0x263e38981850cc9 0x10322f2c5e51315)) (q (w 0x144439e498b885a 0x144439f49918de6 0x4040ce49958dea 0x58a4d2c28f175a) (w 0x174249416380ba 0x59602e81648927 0x10023c8c05d0f21 0x1741fd440180ba)))) (q (q (q (w 0xdf602e837c87f7 0x1dba1bfc05d06fd 0x174448476f80ba 0x26e602e8c229123) (w 0x23d24ddc05d1375 0x17453c48f580ba 0x271e02e8ab0937f 0x1e3a05bc05d016d)) (q (w 0x174244478f80ba 0x272602e8c2a8913 0x31fa4eac05d14e5 0x17468d49e380ba) (w 0x27ae02e8b3e93d3 0x31524fcc05d1481 0x1745ac49ff80ba 0x274e02e89d29443))) (q (q (w 0xe24d6c05d1359 0x174027403980ba 0x28be02e8c7a809f 0x11e24f2c05d13c9) (w 0x1746e7447980ba 0x14602e80509483 0x2c12104c05d0411 0x1742264a4b80ba)) (q (w 0x231602e88c4889b 0x2e2a02ec05d078d 0x143c2ca43c78036 0x294e2cd874894a3) (w 0x295e24f872512f5 0x25ea532c1db1931 0x10bc5068a6795ea 0x23ca539c7250e02))))) (q (q (q (q (w 0x1ed464c4a798e4a 0x1b42427c84f1092 0x29ee3a4859d18ae 0x2b3234cc4e90d31) (w 0x93453d42b18562 0x10e434c82b11932 0x1b443928a7912a2 0x58234cc7490b3a)) (q (w 0x16743614a79825e 0xfd437e4a7b8e0a 0x281621783b1140a 0x2a0e39b859d0d95) (w 0x2a16396859d0d91 0x193c4f3c17b13cd 0x1bd40338602953b 0x1b02558cd330b3a))) (q (q (w 0x17ba55bc6f50b3a 0x167439f4ab982f6 0x2b0e0708162957b 0x2b36507826b16ed) (w 0xef41db897b1111 0x25ec24c4ad591e6 0x2bb64bd849c95d3 0x190257bc06302c5)) (q (w 0x11a43a44afd99ca 0x290e521837e9603 0xf12582c99b0d75 0x21921e2c49d07c2) (w 0x2c5650e8d4304ea 0x1b942c6858105d5 0x54a58ec2911633 0xfc2e24b23809a)))) (q (q (q (w 0x2ce60b7816b0192 0x8bc2b882910bbd 0x2cf6237849c8bbf 0x171a59fc1590c81) (w 0x124a5a0c41d0842 0xb343a44b518b02 0x1e663cc86ba859b 0x2d66032817b02c5)) (q (w 0x5bc08280ff0b89 0x25d42684b5f9626 0x1e1403b85c489a3 0x16043cc874896c3) (w 0x13145508a188f33 0x2bd4579892f036e 0x13743928575162a 0xe340dc89f69543))) (q (q (w 0x12e426282270d46 0x6dc5ca8a030f76 0x10bc4b78439076e 0x16242c687251542) (w 0xf4451849f789ba 0x2bd439283b112a2 0x29cc4fb8899085e 0x27de4fb87330aaa)) (q (w 0x1d9a501c2a7119d 0x15c40ba86d10522 0x11d41f68641148e 0xecc1e9849d0bfe) (w 0x16342c087250f92 0x2da1f6c9f70e82 0xa441138a739a4e 0x1c941f688f29543)))))) (q (q (q (q (q (w 0x89c1188a7287db 0x29ce030816291e7 0xbb43fd8aa105d5 0x2d96030876e9543) (w 0x1db21f6c3ed0cc5 0x110c2ba876d899e 0x17fc5ed861f055a 0xfb437889f70e82)) (q (w 0x9ec2a44b6f8cc6 0x2d1c070812507e2 0x187c156844319aa 0xfb4378858d17b6) (w 0x187a5b8c7010cc6 0x2dc40be817715fa 0x2dba5b8c6630e4a 0x1c045b885ff0302))) (q (q (w 0x11bc3204b6f8cc6 0x2dd60bb849d16e3 0x1d2423787c10c81 0x1d041178581093a) (w 0x2dbc2178b7513ee 0x10bc5f647c18cc6 0x1d0439285ff0eda 0x1db61f686f113ee)) (q (w 0x15c41438101112d 0x24625b7c1c50ca2 0x87c2e289a50202 0xa8464c491997ca) (w 0x24643b68b6f0476 0x7142178abb1412 0x1db62c687c1016e 0x24661508bf50ae1)))) (q (q (q (w 0x71e11d81c70651 0xf1a4d2c99b0e91 0x110c085800311e2 0x18a448c86511a4e) (w 0x1f0405b81c50542 0x349a1e3c76d0b1a 0x71c64c82ab0482 0x71460341c7838a)) (q (w 0x2604073861e9413 0x71c2ff8a09055a 0x198c3b68701078e 0x1f0405b83ed0de2) (w 0x8ec64c41c78b1a 0x110c2238d271232 0x60430f85ff055a 0x2dc0e281c702fa))) (q (q (w 0x71e331858d0f82 0x349c0708b5916ad 0x1b44153858d0ca2 0x89c0dc8ca6878f) (w 0xa9c2bc82fb142a 0x15dc30f83c70d46 0xfb437881c70da2 0x7fc64c43c78cc6)) (q (w 0xa9c25e857905f6 0x1f061538aa88edb 0x23cc5a284cf1749 0xa9c1e3876d0bfe) (w 0x16342c081c70da2 0xfb437889f70e82 0xf1e26c8a46838f 0x13ac1a084511419))))) (q (q (q (q (w 0x2a8c4fb83c7056e 0x22642178a4707c6 0x1db45cc85fe856f 0xadc351857904f2) (w 0x2a8c52384cf1802 0x1bc44fb87410b02 0x71c44c842f07da 0x1c945978494856f)) (q (w 0x1d2445d86408683 0xd04506846308de 0x15d429f8c0107c6 0xfb44fb85810ae2) (w 0x1b440e38899085e 0x22c432043c7856e 0x1634237876d8e92 0xab430f817d0522))) (q (q (w 0xadc3688663078e 0x17fc07089809163 0x17fa45dc3bf0f56 0x282c1f18bbf0ece) (w 0x22c450688bb1462 0xa44156861f02fa 0x226415b86d1078e 0x198c1f686f1038e)) (q (w 0x1d042c685810e4a 0x9451141c793ee 0xf4c3b9832b0192 0x1c943d58a0b07c6) (w 0x41c206841113ee 0x128444c842f038e 0x1032064c899085e 0x64c3ae42b7878a)))) (q (q (q (w 0x1c94463849c878b 0xb442ef86ba878f 0x291c3a486410da2 0x12740e786a31502) (w 0x27dc3a08725102a 0xfb606484e3038e 0xab417781930c3d 0x8dc2c685810522)) (q (w 0x1a8c1a882108bbf 0x177c14686510372 0x17fc2c4858d046e 0x1b440e78a468bbf) (w 0x1d041e383ed0bbe 0x2420e7c0c913ee 0x2f7414686510392 0x73c06481c713ee))) (q (q (w 0x5bc01f8c60878f 0x25621f6c2a702d6 0x2a240e783c71032 0x16042ff82370326) (w 0x187c4fb87410b1a 0xfb436881cf0886 0xb8a1e3c1c70192 0x190411787490312)) (q (w 0xf1c40a8a5f0d46 0x25bc30f83ed0da2 0x160439281cf0886 0x3240e389f70e82) (w 0x219c3fd86a2839f 0x1904022818910e6 0x1604665896300e2 0x171406489f70e82))))))) (q (q (q (q (q (q (w 0x3cc30f810301fa 0x2c143a442e3838e 0x64c4fb8741046e 0x3cc30f82e30bfe) (w 0x1f021e3c1c7039e 0x15e417d884b0f0a 0x17141e386d1054e 0x1c940e7810301fa)) (q (w 0x73e06481c713ee 0x1f040b683b31389 0xbec630884b010a 0xf1e39282a70af2) (w 0x1b4403f82e302dd 0x71c06481cf078e 0x3f42c542e393ee 0x71c0b7816d0206))) (q (q (w 0x115c4398d5887db 0x17141568b850c3e 0x21404586a318c2 0x8dc2c083ed011e) (w 0xf1c36882e30bfe 0x1d040e380c9039e 0x262c24e40c993ee 0x2e043f741c78862)) (q (w 0x16346048c1c839f 0xb3c2c080510da2 0x13845b342e38192 0xa3c5c9893704d2) (w 0x2dc0e28c59038e 0x1c9411b822d0e82 0x14436887870b1a 0x32416781070b02)))) (q (q (q (w 0x2e543a041c7844e 0x104c1178427094e 0x73c59c86a3081a 0x71c2ff88ff102a) (w 0x1443688725044e 0x32416781070b02 0x1fbc5c28872838f 0x2e040e283f8839f)) (q (w 0x5ac01f88d9000a 0x73c083878702de 0x14436881c705c6 0x71e06482cf0b02) (w 0x270415e809319d1 0x209413480050012 0x714328828f1446 0x24c3ae86a28127))) (q (q (w 0x71c33181810f0e 0x144368861f0536 0x25943a38581059e 0xd6c4a740938192) (w 0x58c2e286f100c2 0x384084810113a6 0x10c415b40938126 0x163404941cf81f6)) (q (w 0x1b444b281810f0e 0x160406482cf00a2 0x1c940e781c70cc6 0x24e06482cf0f0e) (w 0xb3c3c38725039d 0x33743a041cf8192 0x129c1778227045e 0x198c0be80930b1a))))) (q (q (q (q (w 0x144368829b038e 0x71435187470b02 0x1db215bc0c90f0e 0x198c0be858d14be) (w 0x144368829b038e 0x24c4b487470b02 0x187c15b84110e4a 0xb8e0e780c9059e)) (q (w 0x184037879f0de1 0xb8c0708163078f 0x16340e286a3056e 0x198c0be80930f0e) (w 0x1b440e7861f038e 0xade064858100a2 0x16342c0887305d5 0xa6c0e3866302fa))) (q (q (w 0x1d1c2c080510da2 0x28546d042e38192 0x3840a98157051e 0x1640b08163025a) (w 0x11bc24d842712d2 0x5f4049858d0e4a 0x73c30f81c70cc6 0x160416780510da2)) (q (w 0x187c17182b70192 0x290c0b142e3839e 0x1bc41f6c5890b1a 0xe4c5df83b3084e) (w 0x1c9403082e385c6 0x71c331817d0126 0x14436881cf0c3e 0xfe60648581059e)))) (q (q (q (w 0x5f4049872505c5 0x73c30f81c70cc6 0x160416780510da2 0xc8437841cf8192) (w 0x3172171c06f078e 0x2dc68882230492 0xadc1fc81cf05c6 0x32416787870b1a)) (q (w 0x24e04981c70cc6 0x1bc2064cbf30941 0x71e030806f107a 0xab40f08daf1931) (w 0x10441f185710542 0xb6c05741cf881a 0xc440e780fb0212 0x139c298872515ca))) (q (q (w 0xb820f0c53309d2 0x24642b887a904de 0x1ea461742b78542 0xa8415b843705b6) (w 0xddc28080ab1932 0x13a4273853103c2 0x98c5db41e18a66 0xb8e080888e856f)) (q (w 0x160401c822f0da1 0x350a1e3c0930e22 0xfe61678c03055a 0xe34457835b0b89) (w 0x126e0c1816288af 0x269c1e584490cb1 0x24c22b88ab07b2 0x121c02289971132)))))) (q (q (q (q (q (w 0x219c328828701ee 0x18403180b7038a 0x1c442c685ff0936 0x22641568d430126) (w 0x194407b83288893 0x1bc403780b7038a 0xa1a24dc8990b1a 0x15d42b884c1112e)) (q (w 0x162e44c835b0722 0x17122efc919180d 0x22641568b210b16 0x2b6c60183f70892) (w 0x105433183f30126 0xbdc25e8c9a8b17 0x6140bc86d10c82 0xab404987110e4a))) (q (q (w 0x126a32cc58d02c6 0x112432c80610b16 0xfcc1fb8663082a 0x2b6c0498c03055a) (w 0x26ec3be86408893 0xe436881850d76 0xab407686510d46 0x112404987110b02)) (q (w 0x2b6c60183f71132 0x198c20a809307e6 0x4c05980e887ef 0x3a60b1821102c2) (w 0xf942b982bb09d5 0x1bc418b831107c6 0x3a4031806f0bfe 0x155c18184b306be)))) (q (q (q (w 0x10442e785d10b6a 0xab407d8425081a 0x1b7c3918725021a 0x1c0420a85890b1a) (w 0xe4368818507ee 0x24c38886630b02 0x1a4a074c5590a36 0x135c16f42bb8212)) (q (w 0x1841058725081a 0x198c03786f10576 0x12dc61387488893 0xe7c02581e9041a) (w 0x20742dc804d06b6 0x28bc0988a6d0c82 0x162434186df0e46 0x18c2ff806b00c2))) (q (q (w 0x57c096806f0de2 0x1b440c2858d01c2 0x24c38885810072 0x112408085c50d76) (w 0x1bc415d861f0ab2 0x836380866300de 0x8340b1810f05dd 0x10542c680e90c3e)) (q (w 0xe4368818507ee 0x24c38886630b02 0x187c58586f081d3 0x1d1c46284230732) (w 0x16242c680e90f0e 0x1b441fb8701082a 0x24c38885810072 0x16342af874681d3))))) (q (q (q (q (w 0x160401c86d1030a 0x24c388810f8cc6 0xf8c65a8302841b 0x15c420684e70ba2) (w 0xab407d87bf084a 0x4362ac8415021a 0x15d42b884e7160d 0x1634392835f1512)) (q (w 0x160401c86d1030a 0xc0e20680930e22 0x1521afc06f06fd 0xa5c16640558a02) (w 0x1a0c39182ef05da 0xc0c2e3858d0b02 0x160401c86d1030a 0x187c20a87110cc6))) (q (q (w 0x3a43a0820d021a 0x1b7c04983f70e02 0x78214bc7250e46 0x1bc12786f1076a) (w 0x1dbc64c85ff00c2 0x1b440c282a11442 0x24c38885810072 0x151c64c41e181c2)) (q (w 0x2bc1ab824f0622 0x1bc37883b5071a 0x58c331872500c2 0xe436881850b1a) (w 0x24c38886630b02 0x15d427385711106 0xb3451085fe859b 0x17140f0857505b6)))) (q (q (q (w 0xa5c07081090202 0x198c2c080390da2 0x43420a88830e22 0x1c040748741041a) (w 0x1c8c36f809307ee 0x3843b740e98e4a 0xa343288bce821b 0xe405b80fb05c2)) (q (w 0x163404987110b02 0x2f3c14441e1854e 0x2dc106c28d0ca2 0x24c38885810072) (w 0x2b0c14bc2a70b1a 0x1c440f0861f02fe 0x1b4428d858d0126 0x22640e285de83c3))) (q (q (w 0xe405b81e1059b 0x163404987110b02 0x15e20f0c6d1054e 0x1c94181cd271096) (w 0x1c442c08039016e 0x1b44153858d0126 0x2b643c88b5686af 0x1b4401c80b704f2)) (q (w 0x24c388858d0b02 0xd5c44c84370c3e 0x13ac2b788db082a 0x146c1ab88990866) (w 0x349a1abc6d1054e 0xe405b8a0316ba 0x163404987110b02 0x109614b8101054e))))))))) (q (q (q (q (q (q (q (q (w 0x784032838f0de1 0xd0419d8b570432 0xac40e28a2915b2 0x198c212891904f2) (w 0xe405b8297020e 0x163404987110b02 0x2a8c52382a70a36 0xe405b82cd0da2)) (q (w 0x163404987110b02 0xd5a0f0c6d1054e 0x2dc15381e10b56 0x1c442c086d10072) (w 0x1b420f0c58d0126 0x78414bc58100a2 0x91c62b829683c3 0xe405b81e10e82))) (q (q (w 0x1c442c685810da2 0x41c5cd41e18126 0x175214bcd27011e 0x10342098429070a) (w 0xa241328a111b1e 0x226411081bb1932 0x198c0c28ac31a4e 0x24c388858d052e)) (q (w 0x184693889903c2 0x163456142978442 0x54432042b18cc6 0x9b435d867b025e) (w 0x1bc4158828904d6 0xdc33185ff0f36 0x29f45b98ae3010e 0x24c388858d0336)))) (q (q (q (w 0x1840e181e105ce 0xa5c15b82970442 0x123a14bcd271132 0xdb40ac86411602) (w 0x9b42b8841515ca 0x1604392826b04de 0x24c38881e1030a 0x10141b6846084db)) (q (w 0x2cfa158c72515ca 0xb242be836d1602 0x9ec2a387490622 0x15c4273853f04f2) (w 0x160439282b10aea 0x78435d8d271132 0x9b414480930e22 0x11402487a10cc6))) (q (q (w 0x226415b819b0076 0xa5c10d81c31a4e 0x190460c874884db 0x198c206875302b2) (w 0x31c05e82610f42 0x66c0808bb71422 0x7e40f885310d76 0x9b464c8c1103f6)) (q (w 0x6ec0e182970436 0x2f669388990e4a 0x2c5c10dc1010b89 0x2f41118be5051a) (w 0x29ca05ecd271132 0x13f41a7426d8b1a 0x57c0368a6d0b8e 0x10842c4858d02c6))))) (q (q (q (q (w 0x246c2ba406d883a 0x1c8c20a806d0de2 0x24c38886830dbe 0x1b602481e90e82) (w 0x246c14bc4070ae9 0x6ec11080490722 0x4042e2826d17ca 0x784173880f0212)) (q (w 0x198c07d80930e22 0x2f40708899020e 0xe643b542b19a4e 0x1cec03682b10de2) (w 0x2f940dd82210d76 0x42408085c504da 0x1c440f082e7101e 0x198c07d861f0126))) (q (q (w 0x3846938899020e 0x2f12036c0bd0e82 0xa3405e826504de 0x24693806d0512) (w 0x98c05e88ce84cb 0xa240e182650336 0x1b6036828d1a4e 0x171409b8be90c81)) (q (w 0x22643d086bb107e 0xa3432881c30432 0x89c0f080930e22 0x20c6248224817b) (w 0x40c44c85c5038a 0x1b405e810701fa 0x86e084821a817b 0x99635d89a503c1)))) (q (q (q (w 0x2f43318185044e 0x1b4049871103c2 0x2f647084ea80db 0xab430f81971639) (w 0x784049871100da 0x76c2d5406d8e92 0x198c407876e84db 0x316407082b181f6)) (q (w 0xb9c04987110ca2 0x219c03082cf03c2 0xac2166c06d0f0e 0x24c38880e1020e) (w 0xbba158c1e105ce 0x326411d85ff0332 0xac414781db04d2 0x18411382cd0522))) (q (q (w 0x16342c08867043e 0xb3c0f080930e22 0xac60368787038a 0x7820fbc1f714c9) (w 0x71414682910f32 0x17fa166c06d0f0e 0x6140cc866300fa 0x9a40fb8223059a)) (q (w 0x24c388828d051e 0x1b43c381c503c2 0x9242ff41f78562 0x1dbc46e86f100ca) (w 0x203c13681b7129e 0x1045f280490cc6 0x38410d810701f6 0xb3c0e282b103ee)))))) (q (q (q (q (q (w 0x24c388806d0f0e 0x2d0a036c1e105ce 0x3a20fbc2a117ea 0xf1c1ed84930842) (w 0xac61d487410622 0x42a166c3930925 0x187a1a0c0030012 0x65c331834f81e6)) (q (w 0x7840498711030a 0x1c422b86f086af 0x124c2ff83930732 0x24c38885811122) (w 0x40c2e2889906ae 0x41c3808c0301fa 0xdb633180f30126 0x1c44320878f0e91))) (q (q (w 0x24c3808c0303c2 0xf6e331810701e6 0x80c12c81b70915 0xb9c1c98533147e) (w 0x124c26e806d03c2 0x1c442c083db1996 0x3f408185c506ae 0x3cc04987011806)) (q (w 0xb3c44c836d0e82 0x14ca1b6c663020e 0x24c3888581059a 0xdcc0ad43db86ae) (w 0x28fc564831106ee 0x9ec3c786410f9e 0x2d0c3a482790a8e 0x93c12a8c990542)))) (q (q (q (w 0x1c4439284dd07b6 0xb3c44c81e10126 0xdb40ae870107ee 0xf7405a85be84ab) (w 0x1bc4189838e816b 0x1ac03480b507f6 0x1c8c0af816300c2 0x3845a386830dbe)) (q (w 0x123c2c6806d0d46 0x1604249839f0742 0xd5c1b6815d07ee 0x1d0416680930e22) (w 0x160438083f704aa 0x5741ab80930e22 0xebc158406986da 0x16043928393076a))) (q (q (w 0x5741ab80930e22 0x1bc403480fb0c3e 0xdb403686a300de 0x108420e80e880d7) (w 0x1b435180930e22 0x13fc25a84f2816b 0x3a62c4858103d6 0x1b7c39185210e91)) (q (w 0x1e2414981a282bf 0x784341872302be 0xf1c05a8581091e 0x3ec30f806d0d46) (w 0x1c441b6815d00d2 0xe8407483570126 0x1c441e380b516a2 0x187c0ae83570126))))) (q (q (q (q (w 0x1a8c034873b01f6 0x1d02074c36d00da 0x86c39980e90ec2 0x1b4351806f0de2) (w 0x1ac0e3806906da 0x1a41b6806d0d46 0xd5c070858d02c6 0x2bdc2ff406986da)) (q (w 0x3841ab836d00d2 0x1a603686a30b1a 0x135c16784dd193d 0xb6c57581ce80d7) (w 0xc5c05783690622 0xe341c78c9f0a62 0x22643c389f51a1a 0x89c034872500d6))) (q (q (w 0x1a8c11685ff076a 0x1c42035c1e100da 0x156a074c09316a2 0x16c3c9415f88ca) (w 0x99c1498c990c3e 0xa3202dc1e10e4a 0x4c435d41a380d2 0x74055805b0b62)) (q (w 0x2b440e580170022 0x1b7c39182910346 0x78403686a30d06 0x13a411389b11132) (w 0x16457284108023 0x72c00b801d0156 0x1a4036872515a2 0x7c055405b9132)))) (q (q (q (w 0x15c208832b0032 0x68c150856b1932 0xbac0a3864100b6 0x160427384e90022) (w 0x226403481e10b1a 0x89c29982271362 0x1d1c14a87488023 0x1b7c391848f0022)) (q (w 0x7842c685810d06 0x31341c9806d0d46 0x1c4407486f1072e 0x1bc2c681610126) (w 0x46378806d0d46 0x2cc00980350001 0x2d1c0b08211041e 0x44132400180de))) (q (q (w 0x26c45ce82ce8023 0x1eb2009c5c500d2 0x14cc0e581a30ad6 0x4c44c87871816) (w 0x1ac2ff807500f6 0x441328227045a 0x1a8c0f080e90726 0x46331806900da)) (q (w 0x1044206832113bd 0x1c0420a806900da 0xcaa009c01107ee 0x2a54057875715ea) (w 0x1044568828d055a 0x89c3c3888300d2 0x1b4351822d0bfe 0x4c1fb870103c2))))))) (q (q (q (q (q (q (w 0x2bba00cc011082a 0x6405a861f055a 0x1a403687871106 0x441fb8701082a) (w 0x103458a810e8033 0x1b435180930e22 0xfdc380841500d2 0x1c9428088c0806b)) (q (w 0x57a02dc069081a 0x326413385b30dca 0x1c4434186df0e46 0x14c2035c1e10126) (w 0x89c208831d00b6 0x6420a8069006a 0x16e00883f70e02 0x70427082a903cd))) (q (q (w 0x8ac03587488167 0x187c059841f0452 0x1c444d887470846 0x1a8c11685ff0126) (w 0xd411381e100da 0x6602d80190022 0xfdc380841507d9 0x198c03686a300de)) (q (w 0x4400986f10726 0xfe438040118032 0x1032009c4150126 0x4c00ccad31672) (w 0x4e20a801100d2 0x226420889df0819 0x1a40368013006b 0x80c4d84013882a)))) (q (q (q (w 0x3264166805b947e 0x160426e88831032 0x4c03480930e22 0x1ac00c82ce80d7) (w 0x1b401a801100d2 0x22cc4db401980d2 0x1ae58c81e0806b 0x236c4918b0d0add)) (q (w 0x1ac00482630522 0xd44b687f3136e 0x1a40368725120a 0x6444c84290022) (w 0x22cc27b40358f0e 0x4b43ba406b800a 0x1aec164890902e2 0x1ac0f0858d0b02))) (q (q (w 0x1a40088899006a 0x2e7a01ac74900da 0x4401a8adf00d2 0xb3c0db84b88023) (w 0x327c1278c988167 0xb3c26e80b318a2 0x236c45b8b428167 0x2cc16689b100b6)) (q (w 0x4416784dd1032 0x16040098019006a 0x78417380930e22 0x1d22008c06900da) (w 0x1fec0f086bb0592 0x443a081e10b02 0x1712008c06d0d46 0x357463881351842))))) (q (q (q (q (w 0x198c30f86410bfe 0x6140cb81910332 0x78403480110027 0x1652008c0930e22) (w 0x442ca40198a1a 0x1bc428c8594806b 0x3c466585c480d3 0x19042ff801301d6)) (q (w 0x6440cc86630c3e 0xd3a009c185032e 0x1b666585ff032a 0x24e07880eb0b89) (w 0x6542ff8b611399 0x1b603680930c3e 0x44059c87b0e91 0x1b607e806c816b))) (q (q (w 0x187c2ff87850125 0x1b4320818b031e 0x37141288c9880db 0x44408980d7014e) (w 0x43e1578c9881d3 0x43a088c47b0de1 0x3dc2e2410f856a 0x190430f80c1027a)) (q (w 0x51e08782fa8263 0x1694027415f80ae 0x91412b86a30e82 0x3512027c64102be) (w 0xb541698c9904a2 0x190402780e902a2 0x326406b8690809f 0x26e0a3809b04a2)))) (q (q (q (w 0x15c16a89671b89 0x1904098804f0136 0x60c0bc861f0bfe 0x1b44036866302fe) (w 0xea4088404f8026 0xcfc3e783110e82 0x1aec09480b1004e 0x35c64c82510056)) (q (w 0x43c008872501b2 0xac6e3406d966a 0x43c036812102a2 0xbcc64c406d966a) (w 0x43c06b814d0137 0x28c65c8c9881d3 0x1b407481210056 0x17fc3208b35021e))) (q (q (w 0x5ac331818302f2 0x1b602780130da2 0x4840158b331931 0x35c04d402b821e) (w 0xae087802b0292 0x26e09187530161 0xaa051c06102c9 0x5e42ff8641166a)) (q (w 0x13c00986d10306 0x4fc5b0401380da 0x4e4320818f0bfe 0x1b4009866302de) (w 0x2d840b74013809e 0x17fc320816b026a 0x5fc0ca818b0cc6 0x4e02780130c3e)))))) (q (q (q (q (q (w 0x1a8a015c59f0b29 0x2fcc24f404f8032 0x592036c2570786 0x159438840e9825a) (w 0x167c02841118026 0x25bc3a387410263 0x4c3888a5f19c6 0x1c94671806d0e4a)) (q (w 0x13a036c0130e22 0x238c64c404f804e 0x31d20a3c69b0f6a 0x17120a6c33f0b26) (w 0x20c04483710756 0x5345af8969084e 0x198c0098711028e 0x187c03685ff02f6))) (q (q (w 0x1c9408887530a36 0xdc409c80b8828f 0x4c3888969084e 0x1d4c30f817b0cc6) (w 0x1b42ff87250222 0x296409c805e829b 0x25dc225815f87d6 0x5ec33180130e22)) (q (w 0xcfc39287530c3e 0x53403685ff0222 0x1aec640873a829b 0x4c38887c906a2) (w 0x1a8c11887250222 0x53403685ff028e 0x2b044bb815e8223 0x1d044278725158a)))) (q (q (q (w 0x198c00987110222 0x187c03685ff02f6 0x4461298bf280db 0x1b2034c01100d1) (w 0x1b6009871108de 0x51e009846f0e21 0x12720a6caa300a1 0x4c388806d028e)) (q (w 0x51e01386ba80db 0x1bc42858035806a 0x5fe2cc874882bf 0x25bc1b3837515b9) (w 0xecc66f8b3100a2 0x1c940bf815f00fe 0x276c33180130e22 0x1b432081870bfe))) (q (q (w 0x81433e415f8c3e 0x1ff425081111932 0x95c1e18d211556 0x61c2ff815f0e82) (w 0x1c4430f806d0c82 0x2f5c52b406d8026 0x44603680130e22 0x49609280f10f4d)) (q (w 0x1c4439280dd0221 0x1d1a06ec06d0026 0x3743a082b90056 0xae036853b0022) (w 0x1bc4088c50b0b29 0x167c29d801102bf 0x1d0403682b90e8e 0x26cc05d417f81ba))))) (q (q (q (q (w 0x5fc24083a50b8a 0xfc0368725013e 0x4c388816f02d6 0x255c37840bb8356) (w 0xac286850b016e 0x12843e2849f1296 0x1d0400987110e4a 0x2ec036853b01ba)) (q (w 0x12740a581228057 0x52e5a5873a8177 0x142c05b882b1019 0x16540d581b10a1a) (w 0x1d1c2cf802b0126 0x44392853b0572 0x261c06e874100da 0x5fe28385948057))) (q (q (w 0x167c0a380110e76 0x68e3a380dd0e82 0x215c42380a50249 0x110c24e84a114aa) (w 0xbdc17d80eb0346 0x1c44036802b021e 0x27c42b41258026 0x27e24e84a114aa)) (q (w 0x9dc09080151531 0x217c09041a39932 0x10ec0d181ad03ba 0x5bc0b5809f0882) (w 0x43c17d82f7024a 0x1b400987110056 0x127c1d280688057 0x19042cf814f00d3)))) (q (q (q (w 0x4840ba874705ca 0x17fc22189b30d46 0x94452a823f03ba 0x3743a0806d0e4a) (w 0xbdc17d802b0cc6 0x13a04fc0130e22 0x1d240ba859916ae 0xb4c027c6bb0c82)) (q (w 0xbdc0ff809f1932 0x1d04173801105f6 0x27e015866301ba 0x2e9c2ff81750c81) (w 0x26cc08782f10496 0x47400987110e4a 0x26c680412180da 0xb5432081750bfe))) (q (q (w 0x47c09082f9040a 0x4c3888725023a 0x27c087802b0cc6 0x337c0af409b80da) (w 0xb5432081750bfe 0x2dc208ec6630022 0xbe412585ff02ea 0x167c04d849d023a)) (q (w 0x14ec15c810f0e8e 0x1b40098711013e 0xac33180dd0e82 0x190407481508137) (w 0x1a8c2ff817500c6 0xbc411c824b0402 0x14ec070802b0cc6 0x1b404d8113021e)))))))) (q (q (q (q (q (q (w 0x17fc05180a6813f 0x1aec320812f02ea 0x27c17c820505aa 0x1b429d810f022e) (w 0x26c070802b0cc6 0xb9c008804e8137 0xac33180dd0e82 0x1a2015c09b05f6)) (q (w 0x16644d986a308ee 0x1d240138a55047e 0xac59986bb1932 0x26c17d82f703fe) (w 0x1b400987110e4a 0x22fa015c0dd0e82 0x6345b8404f8882 0xac36880130e22))) (q (q (w 0x1b63c280698bfe 0x1b404988370b89 0x2bf2036c0691842 0x1b44036866302ee) (w 0x1c4439280690056 0x2462d40698026 0x54c08d80b080db 0x1c443928d008127)) (q (w 0x45204dc0690026 0x19040c0866306e2 0x26cc04d85ff031a 0x1c44034849d0e4a) (w 0x127c01586d10026 0x4e403480130e22 0x604331818d0c82 0xac368809b0bfe)))) (q (q (q (w 0x1b442ce803480d3 0x272c378409b8056 0x22fc19c809b0a32 0x1c9423a8a81177e) (w 0x5f433180130e22 0x62432081930bfe 0xac36880690c3e 0x1d04286809a813f)) (q (w 0x4c388809f1a42 0x1a430f81930bfe 0x26e3a4802b0da2 0x2dc03e87af1029) (w 0x64c2ff81470136 0x1a430f817d0cc6 0x2dc204dc02b0da2 0x1b44034861f0312))) (q (q (w 0x27e00987110056 0x26c026813702a5 0x27c24f8bbf07d6 0x198c2ff864119c6) (w 0x187c0be81930312 0x1c4401586d100d2 0x26b2009c7250026 0xd1c018402b85ba)) (q (w 0x26e5e1859480d3 0x14204fc2d10ff5 0x143401540a38aee 0x2c6073876e8057) (w 0xdfa06ec17b0c1d 0x71426640e9873a 0x44e01386a8821f 0x168a08ac96b016d))))) (q (q (q (q (w 0x127c3eb8a851172 0x2a142d1896f076e 0x24ba08bc7d70ed2 0x45c1d88a85136a) (w 0x25ea08dc7d70ed2 0x2a14497811b09ce 0x45c3eb85a30ed2 0x47655e86cc8237)) (q (w 0x29ec4da84cf146a 0x2bcc541811b156e 0x1f5c34c8a850932 0x47e2d18769022e) (w 0x48600580071339 0xc4c18a87c31505 0x2adc53d85a30ed2 0x6dc1bf81258236))) (q (q (w 0xf0c5588ab70b06 0xe4c08d87d70ed2 0x1b5c58f414f823e 0xdfc0308121047a) (w 0xe4c55b858303aa 0x6dc0a780b7024a 0x15b42a385870236 0x47c4a885a3022e)) (q (w 0x27743eb8a850ed2 0x129409285830b02 0xef40db8a9f1506 0x1a6408e811b023e) (w 0x28b43eb85a30ed2 0x49454f8a83094a 0x46c08b85830b02 0x1a640db811f077a)))) (q (q (q (w 0x4743eb85a30ed2 0x2b1457988388237 0x2bd454283b112a2 0x168c08b87d70236) (w 0x45c57a8ae90ed2 0x1f5c3b485a3150a 0x28cc043804a822f 0x1eea08dc35b138a)) (q (w 0x47639886510ad6 0xdf208fcbbf093d 0x18c0b041258726 0x57e0428cce829f) (w 0x130a0d1c50f0e19 0x1bd20d5ca19066e 0x5dc31841b18b32 0x1e401480ae838f))) (q (q (w 0x1c0c2cb8050839f 0x95c38282fb054e 0x28c30941e182d2 0x18cc0bc81730dee) (w 0x79e37f87050b32 0xa9c63387850f99 0x79c32a805111fe 0x1bfc34a87050b32)) (q (w 0x32fa0f0c16903c2 0x18cc0c1865519de 0x1bdc6cf85f3031e 0xfc63841e783c2) (w 0x195441181e70f9a 0x17cc0c786330306 0x79e0f086f71b3e 0x5440581491549)))))) (q (q (w 0x79c078816b02de 0x60c36186330caa 0x1bdc0cc818f1b3e 0x5a20a4c1e10be6) (w 0x3c40b7801510b2 0x4c437f41838292 0x10ec65987031582 0x5140a486f90886)) (q (w 0x6043618b3d0263 0x7842f981830caa 0x5442c41838292 0x1b0c32a80f102de) (w 0x60c319818d02ea 0x3c60a481e10be6 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,67959012545174701456679958732821757983),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(8,974962),(9,933921),(12,576525631073271855),(19,516155),(21,64878769872943),(23,1085491218207727769),(26,8590868590),(28,106111462809647),(39,123708548259985),(40,16644579456),(42,72845898136035275971076235),(45,1121528813870252205),(46,69519064501586090686414870),(47,66498447057536491931697290),(52,977373488317800582),(53,8486470661087654232211),(54,96768768565387),(72,7600842272124739649670),(73,4462667441651053929332178511077516),(77,1035898290959171646),(78,9187564022333110132913),(79,38690238422629056153649181),(81,123708011389056),(88,3210026220395507687438),(89,531487435575271486),(90,62679545552958),(91,11677450286),(92,66498742214450520209424524),(93,68010047157495888950247560),(94,8855486620552029077654),(95,954879131560116373),(100,1085491220087177392),(110,7084234306634415071249),(116,4169459600052776476686),(120,963854441957212193),(122,968370137823649937),(134,680079280008585230),(135,127008761233583),(136,576525631073411134),(137,12885426239),(138,6419822756108494430234),(139,1572993),(141,936862533691736203),(142,616566683452201953303437639782),(143,1026944424864284817),(144,8412526041763293757582),(146,941312800562167822),(152,65592121789838230429548577),(161,8523364131641880625286),(163,933951),(164,123159664312353),(165,563012633168052272),(166,127557845917824),(167,2287607951916737445905),(175,114363102126219),(176,279240771163602958),(177,279240771163570190),(178,279240221072211982),(179,10603716638),(180,14362869846),(191,576525631073640510),(205,91819019944070),(206,94018043199622),(207,98416089710726),(208,124804368777350),(209,123152752238688),(210,92918531571846),(211,95117554827398),(212,99515601338502),(213,8560329705974331482318),(216,113258355630158),(219,227),(227,7600761162795520892959),(229,1035923583082487942),(230,13282196230454150496295),(231,7674638264415126954119),(232,127008761307271),(234,12416573609),(235,126455515504777),(236,1117024664487125199),(240,117657475661857),(246,8523368657784717525126),(249,11678351531),(250,11544125578),(251,1121528813870031014),(260,9150620962150102802529),(262,1121528260960051350),(270,132504104452159),(281,123616834470152191827386402),(282,1035929081311797422),(302,1080963428250927248),(310,11879702697),(319,136904768495766),(322,136902151119017),(325,15436726383),(331,9187523502031762817175),(338,132504104542364),(347,118209849499795),(349,118761685901447),(351,32989308665898),(352,126454441304094),(353,32989308600346),(359,16644751479),(364,1008923972597653593),(367,1035943924450115718),(368,136903627522201),(369,118761685950611),(378,8486466158036507517062),(385,9187519005578558374063),(397,9150233644881339080736),(402,15503843463),(403,113810125013131),(404,1040449175492542598),(408,702645114417717281),(414,109412682498185),(416,963857191877664907),(420,1049431081818857606),(425,1486246156249423882),(431,4058644027621698297887),(433,118208171581587),(444,1117015867252219962),(447,495439944778039310),(448,118208171483271),(449,66498668621138906093764750),(470,4612194984014454849553),(476,8412728725739240865937),(480,1085494519091962077),(482,4722659247634904195089),(487,16711819465),(489,1026944424327389391),(500,932341339932188702),(506,16175112400),(509,396364601467912214),(510,15503999145),(511,8892357580805170086086),(512,531472590289027094),(525,12953493661),(534,121510196142230),(538,1026940026482163865),(546,136904701452441),(547,1121523315305160857),(550,9150666050923337351265),(551,8301967189356127182993),(553,125359426765000),(557,932356186829086879),(562,123315045737123898500644930),(572,132504104566830),(574,1035923581874356358),(575,8855121781696299016225),(576,113810125037703),(577,74962256293718157952106630),(579,98416425255046),(580,576523981403512894),(582,1080987068824666158),(583,576514084792107040),(584,576514084792041504),(585,576514084523606048),(586,75264487744119319828267208),(593,1022376496222134319),(595,136355079839911),(596,13282155690358707970088),(600,16711983320),(604,75264524642109967430238414),(605,12886196287),(606,12953395345),(607,788212957448323207),(612,75264192600716640591208646),(613,96218408771726),(616,9187559536327480950928),(617,15503769766),(618,4058765635257266298927),(620,16443408573),(621,810742502202245148),(629,1080992019110232232),(630,1117020816129196200),(631,9150666051479267508390),(632,563012083009732682),(634,1040428282691272873),(635,8486470663288824971398),(641,16108069036),(642,15906611372),(654,1121523315976560841),(655,1035946125620830342),(656,122408351372412926619615298),(657,9150449839109366169734),(660,689133765377704022),(663,132506721984685),(668,4612194960923368357905),(670,9187564032779745878220),(673,101167217713299),(674,1008889889078911009),(676,16443408564),(690,15101198493),(692,10671595655),(699,136904298733721),(700,16711688380),(706,972895731106586825),(711,6530642833789474390030),(714,70376663924798),(725,12349464745),(726,8486466158039661658246),(727,14942159955973048975366),(729,15089887040847405711394),(731,10671571091),(733,96217939001483),(734,711649014735487006),(736,1040455772629491847),(737,1035908187906162790),(738,80273610948722),(740,41210611666414574447604504961240686730),(742,72846340947973834312122568),(745,1080944184179867760),(746,9187564032779745624237),(748,702641815480746012),(749,1116972981198831736),(750,80273610948714),(752,4612167936026263920666),(754,711654512695713825),(756,508960089509019662),(757,828758549375107210),(772,684627416971264024),(787,7896143326083057836171),(788,101167217819795),(803,96216798019719),(804,391845605254864921),(805,116009685147786),(808,127005942472854),(820,1085494518957662409),(821,80273610948666),(823,1085491219147604166),(824,927840490828922958),(825,963869287847886934),(826,788210208669253766),(827,16644964481),(832,562985691508981786),(834,131955220668495),(836,1085494519091962064),(837,98967590600828),(838,11677458478),(843,113811198828682),(844,1121528813466951794),(845,106114617548957),(846,8265069165717538734161),(847,1085494518152028319),(848,124806650757288),(850,8855301943827094438029),(851,132506722107533),(855,113811198656647),(886,16107815023),(893,32341680539510592244146190),(894,9187505493132019622091),(899,1117015863091470423),(934,8264925050529462878257),(935,1080969473349263407),(936,131956832059503),(937,125359158403281),(938,113813011112078),(939,118761685377159),(940,10671472779),(941,131956831797359),(943,4722659249284238778385),(944,132505043869835),(945,990907380299702411),(946,932357836364963985),(949,436897547735801887),(951,292751570045681678),(952,8855473062466563088465),(954,371420699810197736351775064090),(955,1008893188151312417),(956,972895730972352647),(957,8265069192108837552161),(959,7600743148397011410975),(960,1026937277300465809),(961,8412670174545636294795),(962,10671497355),(963,16644882551),(965,1008911880251326497),(966,1008885488482263073),(970,136354878636151),(971,131956831281259),(973,1008911880251637793),(974,11677474879),(976,118208171557006),(977,66498004479808205233537172),(978,68915892971992665942253714),(983,788217356098846858),(984,968391031765778567),(985,1433735),(987,1085497268139466959),(988,968361341193633816),(989,127558852821167),(990,68311392898444387619962926),(991,1121523864993988761),(993,1121528813870399686),(995,132506252411087),(996,9187505493132019638479),(997,113811198828698),(998,963850593868234838),(999,1085492868750647441),(1000,4722659249834732945440),(1001,16174817449),(1002,132506252411081),(1004,80273610948732),(1005,864771402066083904),(1006,1008886590141939808),(1007,864776900026572833),(1008,106115221586076),(1009,1040455773166289031),(1010,1026944424931369167),(1011,1040449725382910154),(1012,1026919682631073959),(1013,127005405601962),(1014,67705712620638843091812430),(1015,118208171491473),(1016,14497276051),(1018,1035923582478344326),(1019,9187577558973267247304),(1020,864778000343957537),(1022,12953493680),(1023,7822338331537795268742),(1024,515043509754858294182025461899),(1025,1085492869623152793),(1026,13892837511),(1027,136353804157047),(1028,8412526040113757872262),(1030,68915892971990466314748043),(1031,864778000075071521),(1032,127005539819670),(1033,1121530462063755417),(1035,113810125045899),(1036,136904768397462),(1037,932341891634380959),(1039,1117010365936230430),(1040,563014832191553595),(1041,87421711753363),(1042,14161330326),(1043,1008911879848984609),(1044,7084265876919165763648),(1046,1008911879848673313),(1047,788217356300238987),(1048,932341340804694166),(1049,136352327721024),(1050,117660630048832),(1053,1121524408642306150),(1055,101165741334675),(1056,995357646566055968),(1057,16644833409),(1058,1121524411997741135),(1060,132504104575133),(1062,72846488431801645016768544),(1064,68917073707744516361486534),(1065,12953444521),(1066,1035941176878686272),(1068,1013416029702004872),(1069,11678236735),(1070,10603716655),(1072,14429839495),(1073,131951999442974),(1074,16443400372),(1075,127005338452110),(1076,113262583472192),(1077,1035941174596984862),(1078,113260301770782),(1079,85766269542459),(1080,1035913683047817277),(1082,927847083804196911),(1083,8892344067255361183910),(1084,70376663924795),(1085,563014831990120510),(1086,126454307086364),(1087,7084252354570109820987),(1088,1040455773166624934),(1089,136905372663977),(1090,4178651795084069027727252813856806),(1091,1117019164310954048),(1092,1121521666642116812),(1093,1116971880411979792),(1094,1085495067303862445),(1096,508960090112655377),(1097,58034896418080613427060769),(1098,16108011631),(1100,15436791927),(1101,1035914786183626779),(1102,16711983288),(1103,132505715417264),(1104,72543814295617704243101838),(1105,16107552879),(1106,689133765377703966),(1107,123152752181295),(1108,123156980162656),(1109,1080987070167130256),(1110,8855148809893817745441),(1114,1031429878388105249),(1115,7084382987553988771984),(1118,1302675),(1119,123709555286161),(1121,65289669010057027776749704),(1124,15906472108),(1125,7637740263871517638790),(1126,8486430085806295597103),(1127,1121528264047132852),(1128,8412692694193309008011),(1129,123709555384531),(1130,15369437304),(1131,1117024664419229808),(1134,9150666051479267565736),(1135,125908511481958),(1138,563016481593065532),(1139,563012083009683516),(1140,936862532081139847),(1141,38690090632493787752112145),(1142,33248374904215516744040465),(1143,8412683683695116361863),(1144,11879669898),(1146,5050916748228279694518374927654944),(1147,596758433233301061579059953696),(1148,936862535705477262),(1149,136904701567129),(1150,1008911880251736097),(1151,10671497351),(1152,136351119769643),(1153,83570333179928),(1154,1085492868750647503),(1155,123159127646304),(1156,1035923581874356367),(1157,113810125013127),(1158,127008760782983),(1159,1008893188419747873),(1160,4169459592354651783182),(1161,38688024583653332080656413),(1162,571981194189053545633246838816),(1163,7748497284557959864409),(1164,136903694655654),(1166,87421308977238),(1167,13825359983),(1168,96218677321870),(1169,101166211129482),(1170,132505044328590),(1171,1121528813870399654),(1172,87421308977176),(1173,1026944424595808413),(1174,680077630741143578),(1175,1085491220020134095),(1176,132506655137993),(1177,936862535571259531),(1178,4462655056206179551408873255616652),(1180,1080959577744744497),(1181,13825335343),(1182,8855364983771751915550),(1183,3894655970672827581642032573849633),(1184,16107962497),(1185,563012083009781840),(1186,8855139796093801996316),(1187,75264487744115471537578184),(1188,864778000343506977),(1189,1026942225639629000),(1190,15571148975),(1191,1040449725315760270),(1192,1085492869623087313),(1193,8412710711340798976150),(1194,1026944424931434696),(1197,1121523863249158325),(1198,355820107844632593),(1199,136904768684244),(1200,963857189662777374),(1204,1026944424662982860),(1207,1121521666642092236),(1208,4612231018861204095058),(1209,864749956622573611),(1210,15101264077),(1212,4612231017210392879163),(1213,125359426871496),(1214,34156212967058508257304590),(1215,87421577486478),(1217,545000433480638526),(1218,7711315545692282683439),(1219,12953518253),(1220,15101296841),(1222,8855446047466539458593),(1223,9150593953745940783137),(1224,136353267253359),(1225,136902151127206),(1226,13825441903),(1228,1026944424595849423),(1229,562985691509030944),(1231,8486353555403184652456),(1232,123709823754385),(1233,136904567431383),(1234,513446095607955488),(1236,1121520016703504534),(1237,4464404833902378024992),(1239,1035945575999725773),(1240,1121528813870252208),(1242,1085495068847743184),(1244,563016481593212990),(1245,265729972281516054),(1246,5866762756404336099352),(1247,563003285104230429),(1248,1040449725517127830),(1249,8486367051903113371681),(1251,576523981604839483),(1252,544988887132012576),(1253,936862535235395729),(1254,10671595662),(1255,716157013214765195),(1256,11745353867),(1257,2914864804417272725521),(1258,576523981604708414),(1259,132506655146153),(1260,113810125070475),(1264,1035925232752582790),(1265,1425454),(1266,4722929486155286315037),(1267,3210012709046467043342),(1268,576525630670594095),(1269,576523981403512891),(1270,118761685926023),(1271,114363102478471),(1272,132506654875817),(1273,136905573990553),(1276,563014832191553598),(1277,16443400371),(1278,10671562894),(1279,4722884455656503885871),(1280,8486475169637500305608),(1281,1121528264047206580),(1282,9187564042676491460815),(1283,1080990368768385136),(1286,1121520017039089872),(1287,1035929081311772840),(1288,14161477779),(1289,9187564043226314367183),(1290,12685058214),(1291,136904701657257),(1292,8560329705974331457736),(1293,74962256293718159898493070),(1294,1121530463808970968),(1295,936862535235461255),(1296,292759816382890001),(1297,11141300370),(1298,62569364289242712597422128),(1299,58034269170230913495998497),(1300,1080992019110232231),(1301,9187559539074112323751),(1305,114363102224523),(1307,515043509754858295831762706571),(1308,1121523315238314134),(1309,15101239504),(1310,1040450275608510671),(1312,711639117788463151),(1313,65289926854581615318982670),(1314,4464404833902377828377),(1315,136905573990593),(1316,7342335619424651501590),(1317,1035933476001939518),(1318,4722803380417381130272),(1319,5571353593511147724826),(1320,576525630670954558),(1321,8657977441),(1322,1013428676367556761),(1325,106115221594278),(1326,127005942292615),(1327,123708816728209),(1328,74957828543627195104747552),(1329,9187564043225576104141),(1331,9187564041576979865816),(1332,9150368752869824749594),(1333,127008761258150),(1335,1116991675178483832),(1336,12349415590),(1337,644048833722179606),(1338,968370137823658123),(1339,9187564041576107335884),(1340,2287661995112265916430),(1343,7932901688646181142558),(1344,1026944424931295389),(1347,1012654900665982928595003260938),(1349,122105197422654854925770786),(1350,932341340804694163),(1351,10671472775),(1352,1121528813669064924),(1353,8855306451275415355536),(1355,1026919683100868776),(1357,12685058198),(1358,475416730865482536701816610830),(1359,75264524642109967228846280),(1360,69820188958170200666505248),(1363,87421510377614),(1366,126456723005504),(1367,1117024656970113136),(1369,118761685827737),(1370,130305953980587),(1372,7084198277837396107289),(1373,127008090284167),(1375,91819825029150),(1376,1085492869623152852),(1378,1085492869623152855),(1379,119310837670039),(1380,132506654998729),(1381,576949579437753854169768378502),(1382,1035931830493495464),(1383,125359158263965),(1384,1035937327380496551),(1386,136905372762337),(1387,508960090381475872),(1388,136902151209136),(1391,15503450247),(1392,10671595670),(1393,1085463728873414795),(1394,1121521666105204940),(1395,113810125013137),(1396,1026944424595816648),(1397,1121521666105114777),(1398,125359426830536),(1400,1035947225669755014),(1401,9187564043226448634072),(1402,136905372664009),(1403,2287607951916737413137),(1404,113810125045905),(1405,4722659249833927499793),(1407,1121523315305537689),(1409,1044962122311327951),(1412,4611978784841914384401),(1415,1085485721589465289),(1416,1040449725382910157),(1417,87421711663243),(1418,1121528813870317779),(1419,12349202567),(1421,8117513262166759915663),(1425,8117274542246028517515),(1426,932356186829086859),(1427,132506252443855),(1428,96218408665226),(1429,1085463728604979342),(1430,1044962122311000233),(1431,136903225057464),(1432,123709823770769),(1435,8412728721337704718481),(1437,1121528812594897041),(1438,15101264029),(1440,123314123386405014953541657),(1441,1121530463808970936),(1444,508960090113040416),(1445,563012083009585200),(1446,9187559518732476022928),(1447,1080950782457413659),(1449,7600923336362504347663),(1450,126457662529594),(1451,797233348962942992),(1452,2914864803867114258449),(1453,9187564041576979865757),(1457,96217938993287),(1458,644050482989621270),(1459,8412526042313250930856),(1460,810742502202261534),(1461,118208171565190),(1462,864790096045736000),(1468,1080981022584717456),(1469,8523413693231168536710),(1470,7969898747490334834833),(1472,11141374099),(1473,968360791436935192),(1474,10671595667),(1475,968370137823658119),(1476,1080977169931051089),(1478,87421577379898),(1483,4624867290104531573915252033724550),(1486,1040449725315334291),(1488,14429708422),(1492,788217355763310608),(1493,968361340858089606),(1495,968361340858146959),(1498,9150670554525783654568),(1500,127005942497455),(1501,1040445325188653191),(1502,1040455770549117063),(1503,1026944424327389329),(1504,96768768532615),(1505,15435972719),(1506,9187577558973266985127),(1507,4722875446807511826479),(1508,1008923428546789520),(1509,1013431425616298014),(1510,96768768704678),(1512,1121528814205984944),(1513,8892357587952868196564),(1514,1117015867252736089),(1515,132506252288153),(1516,932346289748041894),(1518,131957033476281),(1521,1013423729169260689),(1522,96768768655499),(1524,436884901942657053),(1525,136353267245134),(1527,91819892498566),(1528,7084252339176946802713),(1529,1085489020795486384),(1531,355810211233259542),(1532,972895727415115923),(1536,8597218685024632193230),(1537,1008889887065841751),(1538,8892344068353730928655),(1539,12349505702),(1541,136905372336297),(1543,1121522216330772632),(1544,1067478468093370536),(1545,1026944424528707788),(1547,564568667813847565138505597096),(1548,562982392370028573),(1549,1117010364996706320),(1550,14429913247),(1551,1026944424931434711),(1556,4058576456583313965070),(1558,15435948090),(1561,15436054639),(1564,130303940485286),(1566,1080990362393010288),(1568,136904768422068),(1569,9187577552375861838017),(1571,9187577558970179903655),(1573,117658348347422),(1575,9187505493132288057501),(1577,16175112368),(1579,16711688368),(1580,1040449723772035231),(1583,4612231017210728382493),(1584,127005942341770),(1585,1035951073422860384),(1586,10201063448),(1587,12349333651),(1588,96217939026059),(1589,4612231017210728374301),(1590,12685041810),(1592,10671571097),(1596,98967590600810),(1598,15435948079),(1600,481917598943272974),(1601,4058499894839288782865),(1603,4169243410226689130510),(1607,963857191876902935),(1609,810742502202146832),(1611,1035926881885814886),(1612,98967590600818),(1618,8265069139324829949967),(1621,10603733055),(1622,136904298659993),(1624,8412728729038312677529),(1627,1121528813870096557),(1629,4612122903329330561041),(1630,126457662595150),(1632,96217939001489),(1635,932341891634380939),(1637,87421711687819),(1638,1040450275608486038),(1641,797205857883873312),(1642,1121530462734844057),(1643,562985691509096480),(1647,123709555335313),(1648,8412728726288996737169),(1650,1026944420635943057),(1651,4612194960923368349713),(1653,126457662529583),(1656,7896075762190894997590),(1658,1035951623716331725),(1659,8412728726838752960665),(1661,8486371572000918749358),(1662,4169256928722756698144),(1663,8412728728488490205391),(1664,1026944424863801489),(1665,4612194960923368480800),(1669,9187564043776405471408),(1670,1121528812259319953),(1672,96218610016398),(1673,1085492869623161041),(1678,1121521666642018461),(1680,132506252443793),(1681,7896075755594160406614),(1682,1085495068646301872),(1683,127005942481071),(1686,136905640911029),(1687,131955220668463),(1688,101164868780166),(1689,7600923328665922953231),(1691,8265136755452319170704),(1692,1080949679992610877),(1697,1121528813870317752),(1699,792713258406576209),(1700,8117513263266808783002),(1702,959353042628714636),(1708,4722659249833994739744),(1709,1117019162029252638),(1715,1026919682966642856),(1717,136347495292971),(1720,131948911910955),(1724,126451824091242),(1727,1117010369157455950),(1729,562982391833141274),(1732,8855301930079440609313),(1733,864774697848676383),(1734,711652310518341665),(1739,9150512885652569923662),(1740,1116976276981882938),(1747,1116978477548707933),(1749,963853891463290969),(1756,8486186877131357364311),(1758,12685082790),(1761,6789212565475876470904),(1775,9150593986187239162008)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2394832 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x144339859f1a45 0x15e415181838e06 0x1b0c20d82f905ee 0x184c0c386330326) (w 0x79e0f085f301e2 0x79c67882a3162d 0x18cc32a891d02de 0x64c0c3817b0d86)) (q (w 0x17cc00180f10c26 0x2de405c40f183c2 0x14468e8575092e 0x2c4c01f8037010a) (w 0x2e1438287cd0b32 0x216430981870c66 0x5240f085f30df2 0x7743e986ff01e2))) (q (q (w 0x3c615182fb03be 0x18cc309813114a9 0x3c432a817502f6 0x3c60a481e10be6) (w 0xbc2bb86770145 0x5d40c386550c26 0x17cc0788cf10c66 0x60a017c14903c2)) (q (w 0xbdc2bc82a3053a 0x200a017c02f05f2 0x5a2051cbd71502 0xfbc06f402f805e) (w 0x3c6138895a81bf 0x25f2098c3a30921 0x141c4fc41498a1a 0x14cc1c284c68307)))) (q (q (q (w 0x144c2ca41dd8446 0x79e28b859483c3 0x252a0f5c59b13c9 0x8061c6838f0672) (w 0x1ce2101c987022d 0x5dc48942059902 0x219a107c15d1956 0x5f40b1421b921a)) (q (w 0x40408485d28473 0x233c6968c46847f 0x9461008cde8497 0x9560d381a504b5) (w 0x337c680804f12a9 0x1b4c0bb864284af 0x98e6c586c484b7 0xf2a132c2070a09))) (q (q (w 0x15440084271867e 0xaa61a284ea852b 0xabe467856f035a 0x165c3a086990e8d) (w 0x3dc29442b18b32 0xae64c2838e856b 0x2fca166c4151691 0x335408542d58ea6)) (q (w 0xb940b142db885e 0xc5611e8a9685e7 0x185432b817d04c5 0x10642f14263901e) (w 0xcde1178b4a8657 0x165419cc5530021 0x2a0452f8888867f 0xb7616e8112868f))))) (q (q (q (q (w 0xd3e3678d3905d9 0x1c2216dc2db0ae1 0x1a743874351916a 0xab460743579712) (w 0x152c2ca4367913a 0x17d43a68c8286db 0x110c2ba43738a1a 0x24345944377855a)) (q (w 0xdf60e28b7b0006 0x19d21cfc24505f5 0x8433543a186b6 0x23c4bf87ca874b) (w 0xd6c1d28b288753 0xfc33543a5804e 0xa9c41f8027162e 0xeae2c3805102de))) (q (q (w 0x72c12e84c1089d 0x6b450a809d01e2 0x19ac09b80470fc2 0x1ac42bc82fb0d5a) (w 0x9c41f83ab0206 0x11e2c38051054e 0x3f435688170cd5 0x5ac02380270206)) (q (w 0xb742c38039008e 0x15d2023c1670d1a 0x292422d425d92de 0xebe00182f48757) (w 0xbd21dbc08f02dd 0x1f2c17ac04510ce 0x23c08181070f5e 0x1ab40238167076e)))) (q (q (q (w 0x264c0284047804e 0x11c0ae84bb0b0e 0x1e9450a857882cf 0x1acc0b38bd90186) (w 0xa9c42d80270d5a 0x57425d858700a2 0x8641d240c3808e 0xa9c623827915b2)) (q (w 0x161c25d8051043a 0x2bc40a6416790b6 0xe3c0b381011596 0x8540e28021071a) (w 0x311c13c8ad90432 0x12ec028821d054e 0x2bc20a6c85b0b0e 0xf4c24a88a1080e))) (q (q (w 0x864122814d165e 0x1acc2a3827915b2 0x311c0e28021004e 0x216c2c38051054e) (w 0x71446784bb043a 0x87402882a70186 0x12ec42d80270d5a 0x30e023815d0b0e)) (q (w 0x216c02882a70419 0x57425d821d0186 0x1654023c587008e 0x2f320a6c2950187) (w 0x92a0b3cb670376 0x83602882a7038a 0x83410acdbd0af1 0xe3a106c051054e)))))) (q (q (q (q (q (w 0x15e210ec39106ca 0x22740e9880903fe 0x9160108051054e 0x9161228c5700a1) (w 0x92e0d68b4d00a1 0x89c26784c10571 0x1442bc87fd01e2 0xecc1288b308573)) (q (w 0x72c12582b90e1e 0xa9c44e8245035a 0x8405b803900a2 0xa9c0e08a92848b) (w 0x2f1413c8a028497 0xa0c153824b19f6 0x18d40b981628497 0x3b424f86150cae))) (q (q (w 0x2841c481a91296 0x291c1a284c10ffa 0x72c13c80f105a6 0xe4153889d035a) (w 0x18401080e1016e 0x92c2bc807500fe 0x2022122c051048a 0x94625e82fb03fe)) (q (w 0x841258579048a 0x91602882a7113a 0x14410ac2a70429 0x7fc6e14245848a) (w 0x156417d81d30497 0xa24146857904d6 0x9161228051054e 0xae617d81d31525)))) (q (q (q (w 0xe961d98a3b10a1 0xbec25e826b0495 0x92e15385590af2 0xa9c2bc82b91b79) (w 0x26821dbc051041a 0x19c413c8c4308da 0x15e417d84bd03fe 0xe412286e7076e)) (q (w 0xa9c44e820d016e 0x1bba106c04700a2 0x13041d241b18362 0x94411a843f01e2) (w 0xe7c2bc82fb19be 0xa9c1448021113a 0x8340d889411326 0x6c610686770496))) (q (q (w 0x29c415181bb0571 0x8320ddc2a30362 0x3844dd420d8cee 0xa9c6968bc4848b) (w 0x246413782ae8497 0xa9c501824b1326 0x2a4c153889d0606 0x6c40dd820d054e)) (q (w 0x6ee14e8a5a8363 0x83653785970d15 0x127c5f9824d0376 0x85442183b10f8e) (w 0x9346e1424b8362 0xa9c4c981bb05f6 0x6c412580510ab2 0x8465b88088497))))) (q (q (q (q (w 0x2b32157c289141e 0x2b641578dc3196e 0xabe153889d0ab2 0x2274157824d0fd1) (w 0x27417d42af854e 0xabe15382af0af2 0x80400e83c113c1 0xec41fa87c7093e)) (q (w 0x80615780511086 0xe3c00e86890395 0xfd41008d25094e 0xabc02888430762) (w 0x287a100c1b10496 0x1d220e5c1cb15a2 0x210c028424b8562 0x6c43e98200855f))) (q (q (w 0x1442cb86f28403 0x27412686708563 0xa9c3e9857905f6 0xac60d886f50562) (w 0x227c49742018402 0x71433784ed08aa 0xa9c6928877094e 0x314c14e82a316ce)) (q (w 0xa9c0288843048e 0x80412382b105f6 0x130451441b18362 0xa8e08b80c28403) (w 0x1e6c0ca89291215 0x194a158c0030bde 0x2bdc2f742b98efe 0xe7e2578c108607)))) (q (q (q (w 0x17ba1d2c22f1ae1 0x1794316864f02ea 0xef63c285dc876f 0x22921e3c37b0d09) (w 0xa7c2a143cb81ee 0xf6e4de8928853f 0xd7a1eec0050a3d 0x1694098435f8a32)) (q (w 0xfae0138a788263 0x822074c50b01d1 0xc1447742098b42 0x27e2d3809e87db) (w 0x26d216acc5305a9 0x44c52543ef87ea 0xfe600287f487ef 0xbd220ec0270df5))) (q (q (w 0xb7444242f5807e 0x107e2d38aa085bb 0x12521a7c117069d 0x146400044218962) (w 0x109601387748003 0xbb2224c0271229 0x822176c2e7022e 0xc241f642098ab2)) (q (w 0xfde08b83f687db 0xb7217ac00305e9 0x40403542dd8a1a 0x6172800080d7) (w 0x14d2172c99f0fc1 0x12841a282e505e2 0xa94157893104ca 0x832132c0510cee))))))) (q (q (q (q (q (q (w 0xbdc17c829d049a 0xa9413282f78cee 0xc44689846f04cb 0x165c236846b0e5a) (w 0xa9615780510cee 0x1ca41888d1304c9 0x11b4237846b054a 0x99615780510cee)) (q (w 0x314c4bd82d50fa9 0x14433b8265048e 0x106c1724265855e 0x2ed4537820b05e2) (w 0x13b417b852f08f2 0x19dc3e982651312 0x242152c2af00a2 0x24656f8b7b0502))) (q (q (w 0xdf432186490cca 0xbec3fe820d1092 0xa940db8a190a56 0xf0c21d86210d7a) (w 0x12743e989890e06 0x1ca45628ac1093e 0x19dc13281b106f6 0x199a152c2af00a2)) (q (w 0xdf432286490122 0xbec3fe820d1092 0x10ec1e1852b0c46 0x2b0424f87051432) (w 0x9940d8837b158a 0xa942cb86bf0e5a 0x19dc0db89f11262 0x99424e82af00a2)))) (q (q (q (w 0x9ac11a4091855e 0x1a2c5da820b053a 0x165c17b852f08f2 0x9944c484ed054a) (w 0x14433b87d30122 0x1fa41434051855e 0xa9c2ac88d51b86 0xcec100409180a2)) (q (w 0x2a41ba811e8403 0x19e03385fc841b 0x8d62c385830421 0x305c11a80610419) (w 0x10e403480b71526 0x291c6218c470042 0x9ac13c81b90512 0x1f842bb81ad0376))) (q (q (w 0xbec10182271282 0x156446a81450af2 0x8362c38051054e 0x8d632285990c7d) (w 0x80c0e980910836 0x83402882a705f6 0x99620d8c068407 0xa9c101820d046a)) (q (w 0x305c51b420380a2 0xcfc32a816d18c2 0x156446a806100de 0x6c442285770406) (w 0x278c21c842f068a 0x6ec5e28c471526 0x24413c8a4701e2 0x15e415382fb03fe))))) (q (q (q (q (w 0x21144f1821100a2 0x6e40788279188e 0x15e40ff80910376 0x14415382fb044e) (w 0xdd4400420d8362 0x47c6308c1712de 0x15dc2ac88d510b6 0x291c21c80f1068a)) (q (w 0xbec0ff809104f2 0x8340288579054e 0x9e45e28c471526 0xbec0ff80910376) (w 0xa140288579054e 0x47e02882a705f6 0x23b20ddcb171651 0x2082106c5f50e9a))) (q (q (w 0x104c35886f70aaa 0xa9c0d68a2a846b 0x27ec11a41ad80a2 0x6b45078ad10506) (w 0x146402882a7178a 0x1c2c38a870f0362 0x80c08f848d0072 0x18d20d6c051042a)) (q (w 0x1ac432b8c1904ca 0xa9c4c9892304c2 0x123401c871500a2 0x208211ac11f0406) (w 0x80420986f70672 0x1464141827f0d62 0xe438a870f0362 0x284408f8203091a)))) (q (q (q (w 0x942130c051054e 0x5cc2bc863505a6 0x144153855911aa 0x195c037837302c6) (w 0x3b407e861510ba 0x1f74130828901c2 0x6b411a81b90392 0x6c424680390e1e)) (q (w 0x47c1018051054e 0x19440dd848682e7 0x14415381c51772 0x2464154856e835b) (w 0xa9c467885304de 0x1444c98173035a 0x2f146968a2a8377 0x6ec02881ad054e))) (q (q (w 0x21ec6d5417382e6 0x85402841ad8926 0x74c13c880c8377 0x23545e289e10432) (w 0xbec10a80030ab2 0x5cc02882a70af2 0x14640dc820c83a7 0x1ac4013870f0362)) (q (w 0x6ec0e2848d0072 0x83608f820303a6 0x9c037812f02c9 0x5943c2865682cb) (w 0x18d42bc8a9b01c2 0x2400181c1172e 0xa9c2ac88d502e6 0x80c01c86b1041a)))))) (q (q (q (q (q (w 0x6ec0e981c5091a 0x1f8402881b1023e 0xc0e0820d172e 0x156446a81730012) (w 0x74c0dd8051054e 0x47e62b80508073 0x94c048809d0af1 0xe4028811f049a)) (q (w 0x19742aa86548073 0x42408081a680a3 0x2763d181548123 0x47e59681df09e9) (w 0x1b4a0b2c15711f9 0xe425d4173931e 0x198411b85e68363 0x329432b41bb8c9e))) (q (q (w 0x77e1cc837e83a7 0x1afa101c0ef0199 0x836437862b05a2 0x1f6a10ac2430629) (w 0xdec5c288291626 0x50409f87da8433 0x6560ca8492846b 0x18b43cd82b10431)) (q (w 0x63e36285ef031e 0x86636785090d95 0x9361f387530b99 0x17d20b4c03902d1) (w 0x1f7c31a86c5031a 0x94e1f3894684a3 0x1992130c3990d71 0x2e0a132c6070536)))) (q (q (q (w 0x24cc587426f820e 0x25ea13cc317120a 0xa0e680827f809e 0xa1668e83bf068d) (w 0x337c680804f1295 0x13c229429d97c6 0x304c4b48ce0854b 0x281457442a794be)) (q (w 0x13741268af28553 0x1fe42218cde855f 0x145430842b18bca 0x4a4139812285a3) (w 0xb4e2888c7884e7 0xb5633081770c7d 0x1f9c1c7804303d9 0xae436042e58ef2))) (q (q (w 0xbc61568a5c8573 0x26c217bc37b0185 0xfaa17dcbd106de 0x18d432b831580c6) (w 0x198219dc099121e 0x18fa1a2c3151122 0x243c19d83451122 0x250452043458132)) (q (w 0x11a4473865e868f 0xc5433386610596 0x175c0e681488597 0x14942ae83350a42) (w 0x18dc11880630262 0x251431286450c5e 0xcec1a282cb0c7e 0x264487885d068e))))) (q (q (q (q (w 0x6040a741319282 0x64430741498b1a 0x18d20e6c6050c2a 0x21a42ca42318312) (w 0x186413f85f88597 0x9fe38c8189031a 0xc5631d809f0e6d 0x18ec39b827f013d)) (q (w 0x1f54398409f88de 0x11b44bd896f013e 0x7941a4409f8e32 0x17f40c0866083cb) (w 0x28c06e427f8d9e 0x28a06ec6c90bde 0x5f40c085e30bee 0x9444df40dd81ba))) (q (q (w 0x183c21189c8866b 0x6561cd81948677 0x1b321a2c0391069 0x201413143478a0e) (w 0xdec15143498072 0x105c4e442a38072 0xdec02381e086df 0xdce01c86cd022e)) (q (w 0x11c1b986af016d 0xd1401c87db06f6 0x2340018646868b 0xab407b828c811b) (w 0x15c41f8831086e7 0xd9c5758127165e 0xab407b81cb043a 0x6fc0e4801d011a)))) (q (q (q (w 0x761b98017004a 0x6fe35a8d030e6d 0x1ac43878d030e29 0xd9e21782ba8397) (w 0x22542ca833902d1 0x11c01c8117064a 0x14f21b9c36706f6 0x28144978cf508d6)) (q (w 0xc941b383730762 0xdce44c82a286cf 0xa8a00dc01b11d1 0xc9463e81690672) (w 0xdec023808d016e 0x27bc1aa8ae48673 0xce61fa83390576 0x10dc38483490925))) (q (q (w 0x45c15d841515ca 0xe9c1c983670072 0x79c30c43758672 0x1c2a1bec1690832) (w 0x11c44c837d03ce 0xdfe01c811706f6 0x11c385855503cd 0xd241bf849306f6)) (q (w 0x5a4046801d016e 0x11c19c839306ea 0xc9401c811706f6 0x746dc41e786ce) (w 0xc9420a82bb02d2 0xe408b849306ce 0xa5419281e70ee2 0x79c105875b0546)))))))) (q (q (q (q (q (q (q (w 0x1e0447c4339864a 0xbdc14a871915ca 0xaec08483230f62 0x82c3ad8039022e) (w 0xce403d832503ce 0x79c105875b06e6 0xdec0a642f7864a 0x1c2c3ad8039022e)) (q (w 0x79c1b382f7064a 0xdec023808d016e 0x7421b82ba829b 0x761b3814d0692) (w 0x1b240a6c1770c71 0x128424e83b91796 0x1fe421883b7009e 0x53432d41e791fa))) (q (q (w 0x3ec0f3414d8d92 0x17620f3c0390ff2 0x95c47e417782ee 0xbde0a683b70ff2) (w 0x5dc3ed43238072 0x13e0278aec82ef 0x13ba192c19707b5 0x8220f1c4c503c6)) (q (w 0x33dc24e4017802e 0x250c3304339893e 0x28341ab43498cce 0x1a8449343578726) (w 0x87418843678fd2 0xdce2c28a00843b 0xbbc3a282370c05 0x8de2c6858119ae)))) (q (q (q (w 0x1f642e98d030fb5 0xc8446f821c86eb 0x71456f8b7a843b 0x16ec044866a86ff) (w 0x22454743b982da 0xee62db83b8877f 0x1d04283824b0069 0x446088874087b7)) (q (w 0x1c4205ac1470169 0x26844b740b38166 0x51c0f043e7893a 0x25ec40143f58022) (w 0x92c1fa441397ae 0x1cec28980b287eb 0x1cec1fa8011028e 0x92c38840b38d46))) (q (q (w 0x45c01a424b94a6 0x106e0cb88ea87eb 0x772064c0c9093d 0x77627081bd0486) (w 0x6c263852b0e81 0x6dc48f8bc30a0e 0x2f0401080230e76 0x92c01a401b8166)) (q (w 0x77411e8c988043 0x1cec48f85070e82 0x1cea011c0b3036e 0x58433140358a0e) (w 0x2cc0a38061011e 0x91c1ed873a83bb 0x2cc16182c505f2 0x108e34086d087b7))))) (q (q (q (q (w 0x91c08843db87b6 0x1b4416182c505f2 0x51c00886f10d02 0x52a088c24b0166) (w 0x91c5ab87410746 0xf6c38880b3044e 0x774088414b85ce 0x1a6c3fe8c988223)) (q (w 0x2cc0888223037a 0x360c32041118296 0x4404d41118222 0x44404dc24b028e) (w 0x350a088c7490846 0x300c20b87470566 0x6aa0a5c485082a 0x20420dec05b09ba))) (q (q (w 0x23c43341dd84d2 0x2d4059891f1786 0x4c08881e90497 0x52c1ad83aa8587) (w 0x442e281070e02 0x141c3a08bc30046 0x20c400d80e10e76 0x1aec161812d123e)) (q (w 0x92a00dc0b50166 0x6e00d800911e2 0x4c088812d0f95 0x1aec059881b03d2) (w 0x6e05a891f0036 0x5420a5c1c517c9 0x7d406781f903f6 0x4bc320814b0b8a)))) (q (q (q (w 0x198c00986bb0222 0x247c5e18bbb0036 0x4460f480b50166 0x2f0c05981c50445) (w 0x51c0738a73016a 0x187c00d86630026 0x1c04190810e8037 0x2f0c0db81110036)) (q (w 0x6e05a80b3123e 0x26c426e83850985 0x2f0c3f580b281cf 0x2d200dc01b016a) (w 0x31c40841119786 0x1b45dd85c50182 0x247c08880b30036 0x4c4d2401b816a))) (q (q (w 0x2cc12386d1044e 0x1cec28387410d76 0x1c0200dc0b50036 0x6c3888725158a) (w 0x6c38887250782 0x2d401a8740816b 0x141c3a040358042 0x2dec0fa859510ee)) (q (w 0x7145de821f17ca 0x6c38881470022 0x6dc01a83f30166 0x4617381170e76) (w 0x4600880390da1 0x91c3a085070041 0x8639d80110166 0xa4447b40b587ea)))))) (q (q (q (q (q (w 0x1d1c31385c50c52 0x7440fb8a6b0a4e 0x1d041d881c50f76 0x2d42838023123e) (w 0x6c3888013028e 0x6dc01a83f30166 0x8436880110e76 0xe1429840118136)) (q (w 0x349c0e281e3021e 0x6dc08981170596 0x2dea009c0390d1e 0xe434781c50fe2) (w 0x15640bf87bc8037 0x12cc08981170026 0x4e01c81b70d9a 0x20d42b588810035))) (q (q (w 0x7d40d380131066 0x1044868d271872 0x6dc3dd81c5042e 0x2462009c0390d1e) (w 0x6e08781c5158e 0x6c44089d50d85 0x45c2ac87bd0a0e 0x4436684b30226)) (q (w 0xe434781c5036e 0x14ac08d82ca8037 0x288c00d84ef1066 0x2ca46b380090076) (w 0x45c1fe80130446 0x1eec0e286c90226 0x4e01c868f036e 0x6e0b180811571)))) (q (q (q (w 0x3ec0f380dd0eed 0x1b045bd864f13a6 0x219c08980870106 0x9242f780e10436) (w 0x87c0db811f09de 0xe434781c50026 0x1b0c54e860e8043 0x6a408080ed01fa)) (q (w 0x8f42f78b6d0042 0x87c08984ef0492 0x6dc10d811f038a 0x1a3c009886700c2) (w 0x6c32740218072 0x3b407e8b7b0c1e 0x71401c81130202 0x17ba00dc0e100c2))) (q (q (w 0x21c03986c101d2 0x15643de801b0fb6 0x43c18984b30042 0x219c03081b70436) (w 0x6e01c868f0026 0x220432789e70d85 0x183c07486c1011e 0x1b3c0f185ef055a)) (q (w 0x9a45b682150476 0x18400d86511022 0x4c433821f023e 0x44c0db810f0626) (w 0xe434781c50d92 0x143c4dc86228027 0x10bc00886190c42 0x25a4588861b008e))))) (q (q (q (q (w 0x109c30b861107a6 0x15042cb85608037 0x8e1b680108043 0x186c2888c650b29) (w 0x152c008401b8036 0x10bc310801b006b 0x6c2cb86228037 0x60a00dc42f0c42)) (q (w 0x294430d403b8a96 0x18842a686230b2e 0x26e30680270c32 0xdca059c30704f1) (w 0x185c5068bd307a2 0x185c533809b0036 0xaa205ac09b0036 0x26c05a83b115ea))) (q (q (w 0xb9204dc01b0c2e 0x3a61d880b58642 0x26c30b83c10931 0xa0449341118036) (w 0x8a08fc40d1a86 0x1884308861b0a22 0xf440db80e9023e 0x6c04d811112a2)) (q (w 0x47c31085970c2e 0x25441e88623036e 0x26c00d86170222 0x141c30d409b98ca) (w 0x24e420e861a81d3 0x21404186110c16 0x26c3ac806100e2 0x5aa088c60d0c1e)))) (q (q (q (w 0x182208fc1110f72 0x1ee40b7414797f2 0x1d5c0a3414b8222 0x4443dc811f0296) (w 0x2cf43fc41118036 0x21e200dc1110036 0x45c04d861d01d2 0x188c164841e81d3)) (q (w 0x183c632809b0c3a 0x3a42a886190036 0x274a00dc60d0022 0x6a04dc0651486) (w 0x240c30540e98072 0x30425f86088223 0x31a4660807d02de 0xd8c30441118222))) (q (q (w 0xcfa08fcccb0702 0x184c63281110b52 0x73430a8d8d0a8a 0x36340e6811f05ce) (w 0x44630a82e70a8a 0x183a08fc2d10c31 0x1bca0a3c1110072 0x45a0a5c60100ca)) (q (w 0x27ec20641178072 0x18c0ba83ea82ff 0x69e1d8838c80c7 0x16520e6c42f09a1) (w 0x95c1db41e3822e 0x110c02741f7829a 0x5a42a7825b03f3 0xedc0a6864f03ce))))))) (q (q (q (q (q (q (w 0x1b020f3c8fd0ff2 0x23f43fc850b03ee 0x1fe40a6841283ef 0x79c2ca41fb91fa) (w 0x12ec0fd86cf03ee 0x71c36041e7822e 0x1fe402788fc838f 0xa92027c14d076e)) (q (w 0x10ec1db814d177e 0x1fe447e804f809e 0x446088860e83ef 0x7ee2f3817d0bc5) (w 0x7ec0c981810c0d 0x8560bc89be83f7 0x85e1ad8acf0ec5 0x8540a380f50cb9))) (q (q (w 0x85c31d89bf0316 0xe4c3c083d10e6e 0x1c2c2d6838d0eaa 0x1d4001871917c6) (w 0x178439740f586b6 0x3d405b87370d6a 0x19e03386ee81eb 0x30a0a3c11710f1)) (q (w 0x45c46640c3822e 0x86e08b82ee842b 0x124a123c11705d1 0x45c247424b822e) (w 0x96e08b856684af 0x158a134c1170ac1 0x45c2bf4279822e 0xb0e08b857a854b)))) (q (q (q (w 0xbaa162c1170921 0x45c29242cb822e 0xb9608b87d085a3 0x271a173c1171499) (w 0x45c3af42e9822e 0xbbe08b8bc685d7 0x275217cc1170911 0x45c4f4436d822e)) (q (w 0xeae08b89ea8703 0x2bea1edc11713fd 0x45c6ac43f5822e 0x108e08b844c883b) (w 0x1122212c1170849 0x45c1e24427822e 0x83e08b820e878b 0xcfa0f0c11703c1))) (q (q (w 0x45c0d6433f822e 0xdf608b837c835b 0x6220dc1170835 0x45c0ca4019822e) (w 0x8e08b8022832b 0x5fa08bc1cb0d89 0x204c17080fb086e 0xba4358417f855a)) (q (w 0x1944008870b18c6 0x20c3ee80fd011e 0x9c35841cb8112 0xa3c063817085c3) (w 0xa540f1428f81fa 0xb8638582e10873 0x1c2a21dc28f038a 0xa3c0e281a38346))))) (q (q (q (q (w 0x11262a881e2851f 0x1c2a147c28f0875 0x223411b443b852a 0x1bdc206856b15ca) (w 0x204400880cb0aa6 0x151414880fd0876 0x3435880390d8a 0xab438482ab0542)) (q (w 0x72e147807d0396 0x1ac40e58907028d 0x9420e5c28f011e 0x5bc0b5807f026a) (w 0xa3e27c82a4846f 0x2a152c54104f1 0x66a11dc2410476 0x1ada120cb87105e))) (q (q (w 0x6c221dc6ad0a22 0xc2c1ec81e314ea 0x2324004804508c2 0x7f40fa81f30a0a) (w 0x13cc29b82be8363 0x1b2c35a87370592 0x2ad40d885510072 0x6c627c81e90516)) (q (w 0x2324230830b07b1 0x11400481fd0a0a 0x35e40a386b683d3 0x23720d8c28b0362) (w 0x101c1cf85271232 0x43c1fe82231446 0x240db81c50f76 0x1060fe81f30082)))) (q (q (q (w 0x7a2069c0d302b1 0x2ad40fe81f50082 0x149c26240418362 0x144c05b41599872) (w 0x10400841b18b22 0xe9c51981f48083 0x10602081fd1192 0x7a631e82f90c75)) (q (w 0x7ce35b82f90d69 0x1060fe80410a05 0x78a0fac89503c5 0x62c0f541fd9146) (w 0xafe27c82c28317 0x2e2161c3051bbd 0xb5a05cc31106e2 0x32c449542f983fe))) (q (q (w 0x31f40f143398672 0x101e28b81e2873f 0x1b12118c1970461 0x8c6088823117e2) (w 0x112e30b81890c71 0x2db4649818d09b5 0x18040c68642889b 0x114e1c9824a889f)) (q (w 0x20c04488930fb9 0x1f740cc87da88af 0xcac2fa445b801e 0x287413a83668657) (w 0x11ae121823d1a86 0x1bb412182d30ce1 0x2a7c25c8af48487 0x83443f86d485a7)))))) (q (q (q (q (q (w 0x11d63db86e888db 0x78a23bc5070e39 0x332c3ff44798a1e 0x12263c287fe88f7) (w 0x2da245c0270d65 0x122c0f1448d87b6 0x2e1423d8c92891f 0xc240da844b0326)) (q (w 0xc3c18681b3035e 0xb24396444b8c2e 0x124e3dd87188923 0x8b429a83c31925) (w 0x6cc0d781b5044e 0x8bc39084af095a 0x145423a8720892b 0x11d625784ad0a12))) (q (q (w 0x125e25784ad0f6d 0x96224dc22718a5 0x6bc2968c530786 0x129625784ad0366) (w 0xec390849b1335 0x2db4359871d0d16 0x122c0d981b5035e 0x126e00889a30e52)) (q (w 0xbb223ac47503c5 0x2db435984910916 0x12460d781b50366 0x1eec64b855508e9) (w 0x19cc2488495016e 0x2db425684ab0936 0x122c0d981b5035e 0x112c0be8b6888eb)))) (q (q (q (w 0x6cc0d781b50c2e 0x22f447f84888897 0xc240da814d089a 0xc3c18681b3035e) (w 0x15a43ff414d88ea 0xc3c1868309117a 0xddc0118728889b 0x11345b4817d0c2e)) (q (w 0x2db42458475095a 0x5340d981b5035e 0x13416b815686ef 0x31c45b481811926) (w 0x2db4001813d0896 0x6d40d981af08ea 0x5361bb814d08de 0x2dc252850d0e41))) (q (q (w 0x11dc39043778916 0x314c24b82428897 0x6cc0da83770896 0x1544203414d829a) (w 0xdde04682088487 0x89c1248cbb0bed 0x5343848b6d18a6 0x6d40d981af0d16)) (q (w 0x27341a8444d8d66 0x1ca4635899b0c72 0x1a2c5b6814d0e12 0x11d60da81b3035e) (w 0x11d444e8291048d 0x1a2c5b682c90916 0x440da81b3035e 0x314c11382590142))))) (q (q (q (q (w 0x1acc25784ad0a5a 0x28622681b3035e 0x123a123c5510925 0x91a225c0a10896) (w 0x112c00884ad0956 0x2e1447f847a848f 0x6641a886391926 0x91c05b8d030322)) (q (w 0xc3418486b30d16 0x6d40d78b6d061e 0x534384848b0366 0x1efa050c0a10e42) (w 0xe4050414d855a 0x6be51387dc8143 0x420d9c79b00ea 0xdec02380b70486))) (q (q (w 0x6d606283e90cba 0x197a061cc4b0185 0x30e06182438362 0x284c0dc8c870cc1) (w 0x6dc1bd80471102 0x30c137841b0cca 0xe4327822d036a 0x3141f480b70bce)) (q (w 0x30e030837b008e 0xdec02382c103c5 0x14ac330405180a2 0x6dc33384c51696) (w 0xf2c519865f0726 0x714111822710ce 0x14602880c507d2 0x314028808d0215)))) (q (q (q (w 0xdec02381e30486 0x2f2c5e940519896 0x10e20dac0a10166 0x19740da86610a12) (w 0xdec02383d3016a 0x14420282bb0b7a 0x99205ac0a1018a 0x6ec67e829105b6)) (q (w 0x198424c83b303f6 0x2d41f183e1125e 0xe4327837b008e 0x14420282bb01f6) (w 0xf4402840b5818a 0x2cc3c183fe836b 0xd6c2de40b38142 0x14406284050576))) (q (q (w 0x195c0618390845b 0x144204822d016a 0x1d43c0838a816b 0x16f40da822d016a) (w 0x14420282bb0812 0x1822028c0a1018a 0x18403a87db0472 0x3841bd80470722)) (q (w 0x101415d8039018a 0x97c10f40b581f6 0x192c0ce81a50122 0xaec01c80c5010e) (w 0x7bc6bc4091880a 0x1e6a061c5510d6a 0x2dc17980a11332 0xdec02383ff0122))))))))) (q (q (q (q (q (q (q (q (w 0x2d4202803901c2 0x246050806100a2 0xdc0b18153076d 0x3841bd8047007e) (w 0x18402880b50072 0x24604883e107ca 0x2443ed81fb0edd 0xe406280e100c2)) (q (w 0x2d407d84050576 0x3a048c39100a2 0x11c1818a2106b6 0x3a205ac03906f6) (w 0x3a63cd81fb1572 0x3ec0488039016a 0x31402884050576 0xe8405b40b581c2))) (q (q (w 0x2441bd8047016a 0x2d606284050576 0x184021876f0fb5 0x31407080e9016a) (w 0x101415d80510072 0x6205ac09101f6 0x2dc008823f0aa2 0x11c1c78675076a)) (q (w 0xaec0f685c306f6 0x5f45b280c5080a 0x31407087db0c12 0x101415d80510072) (w 0x2441ad80b501f6 0x2341cf80b68123 0x11c085801d0f2a 0x2d604880c506f6)))) (q (q (q (w 0x15541bd8047080d 0x29cc33a40e98b86 0x2da085c37b008e 0x3dc15a810b01d2) (w 0x3841bd8047016a 0x192c2698051018a 0x7ec1d98564816b 0x3a074c2630ff2)) (q (w 0x3dc0bb87dd166e 0x2d40c2818101d2 0x14401c80c5068a 0xce205ac0a10122) (w 0x6cc1c840e98142 0xe41ad832301d2 0x29cc1c8410b8006 0x42c070837b008e))) (q (q (w 0x2d41ad80510682 0x1aa2028c091018a 0x1002048c5ef0262 0x3840b480110aa6) (w 0x1442048313079a 0x2d60c286ce80a3 0x1aa2085c2d90e95 0x195a0bbc46d041a)) (q (w 0x179c33083490746 0x7842fd41818cbe 0xf4c1ef88d2833b 0x6d622884988367) (w 0x3140da83df07b1 0x5a20dac051020e 0x97a0f6c051020e 0x6cc0da420d84da))))) (q (q (q (q (w 0xbd40b641b38142 0x40c062808f0cea 0x45a0dac051020e 0x228c0088553035a) (w 0x11c0da80b703da 0x8c4083839306f6 0x3cc01c81b31996 0x1c1c1fd411780a2)) (q (w 0x45c45583d8843f 0x14408381b3018a 0x10640cb824a822f 0x31449483450fba) (w 0x14408381030366 0xe4c08b822d83da 0x8e6028815f022f 0x1fc1c7833d015d))) (q (q (w 0x95411683a3001e 0x8e43ee81a50ba6 0x6cc06281b5022e 0x14408180f30072) (w 0x6961488286822f 0xf34070831307f5 0x14449481ed0832 0x272c1e2800e836b)) (q (w 0x11c46580b7036a 0xd1424381a506f6 0x40c3258929020e 0x65c22980c500a2) (w 0x31449483450832 0x6960f68051020e 0x287430c855506f9 0xf7c1f18bd50832)))) (q (q (q (w 0x11c1c989050496 0x57c050819906f6 0x209c195824a836b 0x87a116c393076a) (w 0x8b40af421f943a 0x7b407980390366 0x8b602881a5022e 0x2f5211cc35b0721)) (q (w 0x8e4196824b143a 0xf7c1f186270726 0x6d405b83d9060e 0x6cc1bd80470332) (w 0x45c0f6810301e6 0x14408381a5010a 0xe32023c22d018a 0x183c20c835b08a6))) (q (q (w 0x8b404c8047104e 0xe40d981a5010a 0x11e0f6805101e6 0x24141ef83e3043d) (w 0xf34070838d0b5a 0xdec3f6811703da 0x6cc081804701e6 0x2840628051020e)) (q (w 0x11c1ad87dc8133 0x6cc0288103018a 0x1f7411c83130132 0xdec08180470fda) (w 0x11e0d98051018a 0x42a028c0a1054d 0x26613c825b0a82 0x10d2085c0a10621)))))) (q (q (q (q (q (w 0x2844a941178142 0x69605089688333 0x320d9c0a112a1 0x284005400d8142) (w 0x1e05080068017 0x2bca0dac0a114ed 0x28457241ed8142 0x8b60508ac4843f)) (q (w 0x2b3a11cc0a10ea5 0x28457542438142 0x92e05087c8848f 0x2efa12ac0a111a1) (w 0x2843f2425b8142 0x9b6050890484cb 0x3472137c0a1189d 0x28467242878142))) (q (q (w 0xad605083c0854f 0x25ea15dc0a10df9 0x28454042d98142 0xbd605087ce85b7) (w 0x28a090c0a10241 0x2846b340a38142 0xc2605087808607 0x1fa20b3c0a102cd)) (q (w 0x284154430d8142 0x936050824c8553 0xa1212ec0a104b9 0x28414e42858142) (w 0xabe05082ae853b 0x33fa187c0a106cd 0x28420943118142 0xce60508ad48657)))) (q (q (q (w 0x2a4219ec0a107cd 0x28414143458142 0x7e605081f88507 0x85a1a4c0a116b5) (w 0x28411d42178142 0x2e605080b88477 0x11aa1a8c0a1183d 0x35c0a840a18142)) (q (w 0xd9e2018af082a3 0x1b8c17f830112e1 0x278c0d884d485ff 0xdee355830105fa) (w 0xdf651e80471999 0x6621c5ca63043e 0xdec36d4199949e 0xe7e217837c86f7))) (q (q (w 0xa8a1d0c4f10db9 0x3cc57043a38aa6 0xdf411c87e68783 0x1b842a582fe8473) (w 0x249c1d042ff8022 0xc0417e86db036e 0xbfc371837b038a 0x1aac1d586da85fb)) (q (w 0xbf600882fd0db2 0xbfe17e80e3150d 0x2e1447f8ccb0fb5 0xdee17a85308603) (w 0xe8627282ab1881 0x193a1b1c3630fdd 0x7ec30785ef02f6 0x1c3c67386b082f7))))) (q (q (q (q (w 0x1b1432b85f50e2a 0xf2e0808b9c878b 0x7f21e6c1b10e7d 0x10a410e43d38416) (w 0x2e3210ec4b306fa 0x9c25d83b9077e 0x9e01c81130f3a 0x16aa089c82508c1)) (q (w 0x9c0f142ab8556 0xee21dfc8690773 0x226c0b043d98516 0xdbc33243e1804e) (w 0xf963148c0687c7 0x102c03a81a504e1 0x2aba0d2c3910712 0xa44107427191f6))) (q (q (w 0x30401c86cf0512 0x18fc35c8661018e 0xee2060c13b027e 0x83e2a880c7912a) (w 0x5d438782830bf9 0x18fc33088ad02f2 0x6dc08e811482eb 0x1fc411f89c10dde)) (q (w 0x154c55786ff07ae 0x9c25980090022 0x5e661e8010822b 0x2ac6b8806f0b1d) (w 0x1a405b809706ae 0xd941fe811d05ce 0x1bbc23081b706d6 0x87c4e082430e1e)))) (q (q (q (w 0x1054219842f086e 0xf5c3f8823f0d9e 0x154c55786ff0072 0x1408a8b4f0022) (w 0x12cc2c480c10012 0x1a6013815d02f2 0x1c3c5c281eb0c7d 0x1fc43a289a9082a)) (q (w 0x2abc37f810707ae 0x1a433080110aa6 0x9c4217826280d3 0x1bfc01c85b70fe2) (w 0x5e40608553155e 0xcfa034c01100d2 0xf1c1dc4097804e 0x2c6a08ac0690dde))) (q (q (w 0x23742718b290486 0xff43dd81c5021e 0x4760fa81b70012 0x2ca20bcc02703f9) (w 0x7ae08781c5070e 0x1ae403483810e71 0x78a05bc027016e 0x204439c80270f2e)) (q (w 0x2dc06280cb00d2 0x22544968426818b 0x1a40ba8b4f0772 0x30405b8a8d0cc2) (w 0xe436787450592 0x2dc08e80270d72 0x9c06080c500d2 0x2de69783b880d3))))))) (q (q (q (q (q (q (w 0x452060c6ed0771 0x35402f406980d2 0x316013821080bf 0x86a065c0270425) (w 0x9c17640d5804e 0x4760138162822b 0xb2a0b0c02702c1 0x9c4d54163804e)) (q (w 0x7d601388f683c7 0xdb20fec2fd0b5d 0xbf42904211804e 0x86e17e84648427) (w 0xf6a11fc0271305 0x9c20f4271804e 0xb2e17e8b408507 0x53a000c2fd0001))) (q (q (w 0x9c0c1414f804e 0x78601381e08307 0xd3a0d6c0270359 0x9c00c42e7804e) (w 0xbb60138a448033 0x26a07ac02701e9 0x9c5ac409b804e 0xee013803a85fb)) (q (w 0x7a2011c0270045 0x9c10a41e9804e 0xcfe0138448842b 0x7ca1a7c0270919) (w 0x9c0ce41f3804e 0xd5e0138478833b 0xf4a0ccc0270331 0x1a42e94027804e)))) (q (q (q (w 0xdb60c6863e86cb 0xc8a1c0c039068d 0x143c19f432382ba 0xc0601c8300870f) (w 0x245a1a2c3490689 0xe429143498072 0xe462a783b88713 0x18b204cc2cf0131)) (q (w 0xfac316406380c6 0x15541dc43c78d52 0x5a450986bc87a7 0xee21edc5530a96) (w 0x14ac1c643e78362 0x71404387bb17ca 0x1adc1ed83e687f7 0xd6c00881b707f6))) (q (q (w 0xd6c1fd83e687b7 0x69c3c68b0887cf 0x197a1ffc0390d9a 0xb241ff808507ea) (w 0xe41f3873f0d9a 0x6dc1fd89e30ec2 0x1d840ce83db06b6 0xd6c0db83fb13c6)) (q (w 0x2cc1ef8254833b 0x5a2059c32106fa 0x44059819d0aa6 0x67663e82a28167) (w 0x16b412ac08713c6 0xd6c00183f30aa6 0x3741db43218022 0x31f41dc40dd8f36))))) (q (q (q (q (w 0x2afc097819887b7 0x1b45f287a108c2 0x278c0d18be9044e 0x30b45568c7d10fa) (w 0xf4410b82510772 0xe40d3838d04da 0xc840b48b0f0ec2 0x2cc12a835b0166)) (q (w 0xb7c029811a80db 0x11c1e8810b04da 0xd6c5878003042e 0x21c0a489e28237) (w 0x57c1c6865d1136 0xcd4385414986b6 0x18ec0a483930762 0x1b2c2fc87370236))) (q (q (w 0xc840b4806d0aa2 0x2cc3b080110072 0x193c172864c80db 0x17b2059c1410072) (w 0x2cc096814f05ca 0x17ba08dc0390e9e 0x2cc08d86a900c6 0xe40bb806d0e9e)) (q (w 0x17e429c873680c7 0x7cc1dc8c3d0aa2 0x278c433889507ee 0xe4036801100c6) (w 0x3d2031c03f008a 0x22540f483b90aa2 0x4b4036801110ce 0x30f2059c03f008a)))) (q (q (q (w 0x15440b4894f037e 0x5e401f835b0aa6 0x2cc4f1806d0022 0xe04410406380c6) (w 0x20d44a786ca8167 0x1aa436a80b30aa2 0x441ad80630d9e 0xbdc01f803900da)) (q (w 0x1992031c0390282 0x199c32f81f90076 0x5d447e83b70ff2 0x2ce191803902da) (w 0x2cc03a8085076d 0x2ce03680110072 0x4c4332839f0cb9 0x14342a5855112c2))) (q (q (w 0x193c330864d0056 0xe7c0b440f58bce 0xac61485530186 0xe41e3850d0022) (w 0x1af417586428187 0xf1c015854b1116 0x30e00880390186 0x1ae431f82eb0bf9)) (q (w 0x1074048411b8d9e 0x3d408d850d0186 0x21404389e30e9e 0x1b4008806100ea) (w 0xe40bb80630166 0x1b5451286cc80eb 0x197444d814e810b 0x5a44a787a10bf2)))))) (q (q (q (q (q (w 0x21401585530aa2 0x2f92015c0390e9e 0x286c50b81f104be 0x21601c8867038a) (w 0xa5a048c0390419 0x51a061c8190542 0x28a40f980c30f0e 0x7c40488be502ce)) (q (w 0x1a9466340f5912a 0x16b407a804b1242 0xc5928755010a 0x440db803906b6) (w 0x1d3c01582e68097 0x441ad804b13c6 0x1d401c80b300da 0x25c0b4402b80c6))) (q (q (w 0x228c1ad894f0097 0x16b2042c07500da 0xb8207ac35b0006 0x1184129811b8846) (w 0xecc184813187a2 0x21407a8755071a 0x1b41ad80031146 0x216015806300ea)) (q (w 0xc44a813101e9 0x452098c10b06b6 0x4c0e28be5044e 0x1d945f187550262) (w 0x1d401580850416 0xd6c0bb80630166 0xf12015c06d0072 0xc4418484210846)))) (q (q (q (w 0x71407a836707a2 0x90c0238825064e 0x2c943aa838d042e 0xe41ad8003010e) (w 0x692031c02b00da 0xd6c10b8305062e 0x1d402382de80eb 0x22641dc40858006)) (q (w 0x2163ad80850167 0x440b4855302f1 0x55a07ac06d00c6 0x2c0c5ee828918da) (w 0x1d401b8047036e 0x3d44a7837d0472 0xac09e8063010a 0xae036835b0012))) (q (q (w 0x1fe2031c7870771 0x1b647e83b7053a 0x47203ac1e10cbd 0x27ec507408581c2) (w 0x220c2ba85711802 0xbbc25b80c481eb 0x127413284a08263 0x53e40f83b88293)) (q (w 0xee20afc5150771 0xa9c30e41679276 0x9fc0c2817d0e1e 0x5b6367866105aa) (w 0x232a0bac9730d99 0x5f64ec84810752 0x24fa05ac0b50cc1 0x614326419980f2))))) (q (q (q (q (w 0x61436a41a58d52 0x13451341a78cce 0x252440780ad039e 0xbd4242879b0332) (w 0x32a0ccc4850f36 0x145c19f41cf8372 0x35614880d483d3 0x28720f9c54b0771)) (q (w 0x8fa106c2fb043e 0x137468542178a96 0xbec10f8d428473 0x8fc13a820c847f) (w 0x7760ee8650847f 0x278a0f1c2c903c5 0x8bc16842539a4e 0x7260e487e284ab))) (q (q (w 0x9ca12fc1f30e25 0x662132c0f90052 0x22fc16c41998492 0x9fe2188b3c84eb) (w 0x2ea144c28f0a61 0x41457040bb8862 0xa3e01c807704a2 0xe405d8ae104a1)) (q (w 0x4140b5801500ee 0x9cc218828e8177 0x5600a81050176 0x2ee0578371014d) (w 0x56082801502dd 0x414207842d0939 0x278c0458214851f 0xa3c21787870112)))) (q (q (q (w 0x5403b8827003e 0x18b200acadf0072 0x7e19885ef030e 0x56082801502dd) (w 0x90a03bcb2913c5 0xe413188fd07da 0xd44250408b802a 0x5ca045c49f0116)) (q (w 0x416008843703e6 0x1dec03c89e30a32 0x45c02c80a900f6 0x1e6c131802911fa) (w 0x1e600a808b0072 0x42c003831f1185 0x2a202bc05900ae 0x4a406c80570eae))) (q (q (w 0xa403c82650246 0x98c47e879b01f2 0x15e00a80390116 0x1ac203cc9c30e15) (w 0x1440bd407b834a 0x12720c3c7f90117 0x1e6c1db843105b6 0xd0c00a803902f6)) (q (w 0x1443fc41a580ae 0xe40d2802904c6 0xe40c34029802a 0x76c1814187802a) (w 0x61a0d2c223044a 0x37c24e421584fe 0x10c41398123042a 0xa4002818701f2)))))))) (q (q (q (q (q (q (q (w 0x27b422e8164800b 0x76c00381ff06e2 0x42c05d82650252 0x48c06c875707da) (w 0x23f4131802901f2 0x1401c879b00ae 0xfb40858473002a 0xa407c812301b2)) (q (w 0x5400288fd04c6 0x142c08240078072 0xc243bd82f502da 0x1e6c13180070856) (w 0x54002803900ae 0x1e01d878a800b 0x561eb813b08c1 0x133c08c8d471285))) (q (q (w 0x5cc21b895f1026 0x81c1bd816d000e 0x35c26c82f905ae 0x1e2c5918d4d02ae) (w 0x540d7804d027a 0x23f413180050022 0xd2a003c0390f36 0x1c3c26f831d05ea)) (q (w 0x1ec0a3850b18c6 0x1dec3cd8263005a 0x6644f140298072 0x51c2858519016a) (w 0x1dec3cd807b0052 0x11cc08b84710072 0x1c01582630486 0xe447e8005035e)))) (q (q (q (w 0x1e407d8a388053 0xa42a5855102e6 0x23f413182430022 0x2df2014c0070072) (w 0x3bc0678243022e 0x1c23980290077 0xe43cd88fd04c6 0xa60d38714800f)) (q (w 0xa2003c039000e 0x2d2c0b640578072 0x29c1c982f5044e 0x1e2c085802d0152) (w 0x13402183591a9a 0xe43cd88fd04c6 0xee239803a805b 0xec0aa826b0139))) (q (q (w 0x6bc06783d70406 0x23f41318005005a 0x6ba016c0390f36 0x15c016813d0276) (w 0x1401c88fd000e 0xe4045827f000f 0x13c3fc402d800e 0x1e003802d0072)) (q (w 0x1600380051741 0x278a003c3090719 0x364591402d82ce 0x13e6ad83b88077) (w 0x1e202bc08113c5 0x804511408b82be 0x3ec55982ad0aea 0x29e12489e2813b))))) (q (q (q (q (w 0xef2054c29b0025 0x2ee0b580eb0ad2 0x2ec09b81350bb9 0x1e340c8863d0ad2) (w 0x1214366878b105a 0x3fc20640bb8072 0x8f44f140cf87ae 0x37e16783b881b3)) (q (w 0x2372075c2c90505 0x68c1dc40ef87fa 0x1cd4287873c81f3 0x4160d2865081ff) (w 0x1e208bc93d07c5 0x334c299411987a6 0x32c1d280c48247 0x32e21389e2818b))) (q (q (w 0x4160e281dd0209 0x4340308b2b0295 0x37a086c1c5084e 0x20941a440df800a) (w 0xa6c66b412981f6 0x1bcc0948d96826b 0xb2415f884c8253 0x28c0e3414b8a82)) (q (w 0x5560ae82b90ef6 0x1b3204cc4cf0131 0xdf41bc415f83c2 0x7641674165882a) (w 0x61e08289e282d7 0x54206bc0d71645 0x1140268341142a 0x2ca443381050476)))) (q (q (q (w 0x11604081c50446 0x4161ca84670589 0x335c1498a8b0839 0x39616480e503fa) (w 0x1afc315817718bd 0x17c458486f482a3 0x105c09481688323 0xb2420e41298de6)) (q (w 0x69607789e28333 0x69e0ae8d2101b9 0x6be35e81510d61 0x190c097810d14d1) (w 0x23944ca412f8a96 0x5dc09783b91322 0x1ac20d7c463035e 0x1d2a0e3c6bd042e))) (q (q (w 0x1c4c3218399137e 0x51c2a58beb155e 0x6be0d786ed038e 0x137c16787bb0059) (w 0x278a016c1b70cd2 0xc7468181d9821e 0x152c1678aaf0e96 0x1bb40e383b9036e)) (q (w 0xb60d78243005a 0x5cc0c289790e29 0x574231802d00f6 0x5ce01186bc805b) (w 0x5cc0bb812f0771 0x92403980ac825f 0x89c144404d809a 0x278c480806f1852)))))) (q (q (q (q (q (w 0x2aec44585db009a 0x10541c9839b0fe2 0x2fac1678257058a 0x1362a5874b0592) (w 0x2aa056c4091049 0x42c01d8031024a 0xd64021803d069a 0x24a018c13d0ec6)) (q (w 0xd741b582c30776 0x176c00a87f10276 0x1884165876a8077 0x16cc109839701ae) (w 0x15400582671516 0xf4422c810b05ea 0x72401d813d0062 0x222c113822b0452))) (q (q (w 0x2404037895d1852 0x134233810d13c6 0x1a1c389874b0592 0x152c1678beb0e4e) (w 0x2e0b981b713ae 0xc643380491651 0xb4097800b0771 0x137c0d58ac88017)) (q (w 0x2e0db800b0cd2 0xb6480806f1221 0x8c4f186f30e86 0x2e00581b701de) (w 0xee1648245084d 0x194430d80fb02d1 0x9a4148829b082e 0x133c2c4851104f2)))) (q (q (q (w 0xf62a081b70f76 0x150401e812904d1 0x1eec0e284cf132a 0x278c4c88589036e) (w 0x2e00589071276 0x1e2c3bd851101bd 0xefa005c15d0016 0x2e005803d9066)) (q (w 0xf2c021c21102d1 0xac0db81d10bb6 0x22041e5819a8093 0x122026c1d10056) (w 0x1afa024c00b0046 0x6c43dd84cf0042 0x162435e86b702ca 0x11c0894021836e))) (q (q (w 0x190c09d824308c2 0x7ac18c874b0076 0x176c0d8810f038a 0x840e8802b0e7a) (w 0xf946984047836e 0x175c2544055838a 0xdbc13483330426 0x150447284170b12)) (q (w 0x278c0d8873f0592 0xac148829900aa 0x6dc026816903a2 0x13404c87ba8127) (w 0x24c0f183cd036e 0x78a049c0470042 0x6c402a872b0522 0x74401580930e36))))) (q (q (q (q (w 0x8602381b70042 0x133c38a82910549 0x8445487bb00aa 0x7442c4802b008e) (w 0x860058049036e 0x140178045069d 0x2c47e879b0f16 0x8a005c02102ba)) (q (w 0x1b3400980218a26 0x2e008800b0da6 0x6dc33482d90459 0xb44f14047859e) (w 0x2fac023874301de 0x6ca016c1b70a96 0x3ec24c840d07a2 0xb41dc40478862))) (q (q (w 0x2a40b1402d8016 0xb6416480470036 0x1ecc535899516f6 0x10ec49d89e3038a) (w 0x2c01686ed1322 0xb6008803d036e 0xb3c06082b5034d 0xb601680050016)) (q (w 0xf649882d9164d 0x5e2005c02d0016 0x6dc005816b01de 0x2cc40bd400b805a) (w 0x30b4011402d81d2 0x2c03140478d7a 0x18e43082088093 0x278a049c8610845)))) (q (q (q (w 0x30cc011406380c6 0xcfa04cc00b0e96 0x2a6005873501fe 0x31f406bc37713c5) (w 0x1e1c05483b90516 0xeac38540a98016 0x2c054870d0d62 0x1cd41ab873c8153)) (q (w 0x52a06fc00b0f0e 0x11c024828b0762 0x264054800b01be 0x11c44a8048808f) (w 0x2ab402440478016 0x278a023c00b008e 0x11c008408d811a 0x26628a8630808f))) (q (q (w 0x7dc23781a71129 0x5740c280490346 0x1b12054c0470016 0x2cac06480af002e) (w 0xed44f180810492 0x86442a851701ba 0x2a436986cb0092 0x2e0ae800b008e)) (q (w 0x26c46a180a1116d 0x13740d581bd0972 0x11e07586f4802f 0x12626789430d6d) (w 0x1ad2040c2610d59 0xa8415b40a1867e 0xabc21981ec8153 0x87c432840c815f))))))) (q (q (q (w 0xd7a06fc2fb041a 0x30c186805b0726 0x1eec4f18a17124e 0x13740db84c30626) (w 0x1ab40db82d30187 0x1243dd40e98016 0x12419b89e28093 0x1ae435b81b70d7e)) (q (w 0x12a024c0e90102 0x37a040c00b0186 0x89c11c823f0502 0x1eec4f180c3883a) (w 0x1bd416481b7124e 0x2c040804b09ba 0x18401840818092 0x4f4121876f08c2))) (q (q (w 0x288c01d80e10c7e 0x12cc034883b0ba6 0xe0a01dc1c509c6 0x77c03088670062) (w 0xc4c056803b1082 0x6dc0e28861021e 0x7241b2403b8016 0x2b605684cc81d3)) (q (w 0xbcc071c0e301c9 0x3a4019817f0c3a 0x12cc33f871f1076 0x278c037800b036e) (w 0x39602480810076 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,123615579857358102141861919),(2,1761313),(3,954876934013198478),(5,16644571167),(6,98967590600851),(7,657604719695413264),(8,114),(9,15502671918),(10,990910129078771859),(11,616566985868164851538708660368),(12,7919771695),(13,1013428126544494616),(14,16711803015),(15,7084252369418885275673),(16,8121049135),(17,991342),(19,16107094063),(20,1008911880251473953),(21,1695883),(22,68010194853066009866379297),(23,14362001441),(24,1040443126098215054),(26,991351),(28,193),(29,21925122911235806522641077420075103977450844192799),(30,132506655137999),(32,1941675),(33,14362239086),(34,69823362221549723264983185),(35,69823066650252846383456288),(36,69823067006047662306181151),(37,1753198),(38,127008761372879),(39,1117019162029178910),(40,123709487816849),(42,1040432680737521798),(43,113809185431598),(45,1121528813870252205),(46,69519064501586090686414870),(47,544758000112440531846423511178),(49,1035946119916167214),(51,8855364976076176875535),(52,16107331696),(53,1035946125621051539),(54,7637816833862081413153),(58,86869337825310),(59,91268995694638),(60,8486511185786645037089),(61,1008911880250933281),(64,4888632705044966173185287607549983),(66,83015275634702),(69,69521499633964197217951777),(70,13892640814),(72,1080961229093437584),(73,9150666050928773554273),(75,901207),(76,927827292595216412),(77,534855080792732592693710151697),(78,9187559531379611082898),(79,75264118786715991558070319),(80,126451555614778),(81,132506251927705),(83,132503030603822),(84,136903627546771),(86,1040455773166657702),(87,1121528813870358743),(88,3210026220395507687438),(89,15436791918),(90,8855301933377975492641),(91,131955220725807),(92,544757698065646726459652522136),(93,7114334241),(94,8855486620552029077654),(95,954879131560116373),(96,16107815030),(97,5050916748231600423688772820262944),(98,8854932587076877860878),(99,16108011638),(100,132506252345520),(101,69821000398733912792481824),(103,118761685508243),(105,66497856869814173953056908),(106,101709188038688),(107,1035941721869656110),(108,132503030833198),(110,8892195421527541555231),(111,75264524642103917632946326),(113,170157800128919258548225756934284276588554),(114,2598351272263033581629946732553772941256687647),(115,75264524642109966758838415),(116,8855477611153750835312),(117,8522958774134003687456),(120,136904768463029),(122,616566985831226327944771600558),(124,126458870546528),(130,563003285037490208),(133,14228750536),(136,1008911879848075288),(138,35738154827808),(139,614090802635495674542060470302),(140,69521499633964196681146401),(141,9150666050929377198190),(142,17594266599438),(143,1035941174194331672),(144,810744151738220686),(145,72846340857849055340355616),(152,294663885563072229661584252942),(154,4612230989720387321881),(161,8523364131641880625286),(163,7919747131),(164,15101264079),(165,596749967690404270427043487776),(166,136904768675993),(167,1117010365936156702),(168,7084252352374509412410),(170,8892258490609593229343),(172,8892398123648451731622),(175,105561035636783),(176,17594266632206),(177,35738154893344),(179,13825392687),(180,1753174),(182,1080969474289303585),(186,105557411618859),(189,864778000075456545),(190,932341340804718745),(191,16711868569),(192,8855446048568198889502),(193,68727396507755),(195,127003660501038),(197,563003285641076761),(199,8265073695707525283873),(200,62264992723763139870842912),(202,436897547668365329),(204,4611978784841981616160),(205,91819019944070),(206,126457729695791),(207,98416089710726),(208,124804368777350),(210,1117024664487215150),(212,99515601338502),(214,64683139691066304229933088),(218,1121528812595175628),(219,227),(221,8855301933380122583070),(223,8486011236743742087200),(229,9187487451241826639968),(230,9187559536327413842064),(231,752161614064861198),(233,8265069173412978876431),(234,12416573609),(235,126455515504777),(236,127008761233454),(238,127005741146262),(240,7919722543),(242,128102769434758),(243,864778000343236641),(244,7718363183),(249,8121114734),(250,72846488431799445993488416),(252,136904298406033),(253,711652313672458273),(258,8854941590977664901134),(263,131956831314023),(264,7718420567),(269,15053106169082507141192),(270,9187518998432672448654),(271,136903762043084),(278,132506252443863),(280,1008911880117485601),(281,123616834470152191827386402),(282,864778550032515136),(283,67707483715244299234992161),(287,9187564043225575891120),(288,64986219916900675764797586),(289,14832697501),(291,136903761952921),(293,1121520016837714127),(294,1085495068377948360),(296,1008911880117420065),(297,127005942480942),(298,4169459613797343305775),(299,53332488683552),(301,123709286916241),(302,1121523865665241272),(303,1117015860608614496),(305,1008911880251703329),(310,132505379938511),(311,1121520017106133149),(312,63229099958319),(314,123709890953361),(322,136904298438801),(323,136904298856605),(325,15436726383),(330,974951),(335,12147957907),(337,13892501614),(340,75264524637605817443016904),(341,16711540905),(343,1121528813870358728),(344,616562149279289524306938699809),(346,132506655138013),(349,1121520016837697739),(352,126454441304094),(357,15052993577442018426905),(358,977343248056573984),(359,16644751479),(361,9187564043226314358990),(364,15101305032),(366,62266763971508573651157030),(369,118761685950611),(372,63229301415995),(374,544971293066526745),(376,136904701059207),(377,211686776753012750),(378,132505379938449),(382,355801414670401553),(383,15089589791725851959306),(384,87421711687744),(385,98967926169768),(388,116562259992721),(391,9187564043223227007144),(392,1013430876934668495),(394,69518990520955012274053152),(397,9150233644881339080736),(401,113809922727967),(402,48060520500441234064810012),(404,1040449175492542598),(405,16175079577),(408,702645114417717281),(412,16712081633),(413,58034047696689494684598304),(414,136904298954897),(415,7718420583),(416,963857191877664907),(418,136905372737693),(419,105560700477504),(425,1486246156249423882),(431,360331405596942367),(433,118208171581585),(434,131950657454192),(438,8855139778499468075025),(441,8486475169637500330190),(442,594269252683394874094970593312),(445,1085497266796888209),(447,8523413693231168610463),(451,7718396007),(452,1116980128561315974),(453,1121528813870309583),(456,8121073751),(464,136904701280425),(465,113807171895383),(470,4612194984014454849553),(471,1035945575932190859),(475,864778000343892001),(476,966766),(480,10671595673),(487,16711819465),(492,15436726390),(493,15436005423),(494,126458267287699),(496,69519064501586088874467342),(500,932341339932188702),(501,265729972281516046),(503,132506722214096),(507,15436611648),(508,126455515439251),(528,9187559539076260069576),(529,1117024664419352673),(530,5534315989077953085466),(546,136904701452441),(547,1121523315305160857),(551,9150287701274698194977),(555,67706930236360894014677025),(557,67706930105748257946779681),(574,1035923581874356358),(575,8855121781696299016225),(577,74962256293718157952106630),(579,98416425255046),(593,1022376496222134319),(612,75264192600716640591208646),(613,96218408771726),(629,1080992019110232232),(635,8486470663288824971398),(654,1121523315976560841),(668,4612194960923368357905),(676,16443408564),(726,8486466158039661658246),(731,10671571091),(733,96217939001483),(736,1040455772629491847),(737,1035908187906162790),(740,41210611666414574447604504961240686730),(745,1080944184179867760),(746,9187564032779745624237),(748,702641815480746012),(750,80273610948714),(756,508960089509019662),(757,828758549375107210),(772,684627416971264024),(787,7896143326083057836171),(821,80273610948666),(826,788210208669253766),(843,113811198828682),(847,1085494518152028319),(851,132506722107533),(886,16107815023),(935,1080969473349263407),(936,131956832059503),(941,131956831797359),(945,990907380299702411),(962,10671497355),(963,16644882551),(965,1008911880251326497),(970,136354878636151),(973,1008911880251637793),(976,118208171557006),(983,788217356098846858),(989,127558852821167),(993,1121528813870399686),(995,132506252411087),(997,113811198828698),(1004,80273610948732),(1005,864771402066083904),(1006,1008886590141939808),(1015,118208171491473),(1016,14497276051),(1019,9187577558973267247304),(1020,864778000343957537),(1026,13892837511),(1027,136353804157047),(1032,127005539819670),(1036,136904768397462),(1041,87421711753363),(1042,14161330326),(1043,1008911879848984609),(1048,932341340804694166),(1049,136352327721024),(1050,117660630048832),(1056,995357646566055968),(1066,1035941176878686272),(1072,14429839495),(1073,131951999442974),(1075,127005338452110),(1077,1035941174596984862),(1078,113260301770782),(1080,1035913683047817277),(1082,927847083804196911),(1086,126454307086364),(1088,1040455773166624934),(1091,1117019164310954048),(1098,16108011631),(1100,15436791927),(1105,16107552879),(1107,123152752181295),(1118,1302675),(1131,1117024664419229808),(1146,5050916748228279694518374927654944),(1150,1008911880251736097),(1151,10671497351),(1156,1035923581874356367),(1170,132505044328590),(1171,1121528813870399654),(1178,4462655056206179551408873255616652),(1181,13825335343),(1190,15571148975),(1198,355820107844632593),(1199,136904768684244),(1200,963857189662777374),(1210,15101264077),(1220,15101296841),(1222,8855446047466539458593),(1224,136353267253359),(1236,1121520016703504534),(1239,1035945575999725773),(1247,563003285104230429),(1255,716157013214765195),(1256,11745353867),(1260,113810125070475),(1265,1425454),(1273,136905573990553),(1278,10671562894),(1280,8486475169637500305608),(1282,9187564042676491460815),(1283,1080990368768385136),(1286,1121520017039089872),(1291,136904701657257),(1297,11141300370),(1305,114363102224523),(1308,1121523315238314134),(1328,74957828543627195104747552),(1333,127008761258150),(1343,7932901688646181142558),(1363,87421510377614),(1367,1117024656970113136),(1373,127008090284167),(1387,508960090381475872),(1391,15503450247),(1392,10671595670),(1393,1085463728873414795),(1395,113810125013137),(1402,136905372664009),(1404,113810125045905),(1407,1121523315305537689),(1412,4611978784841914384401),(1418,1121528813870317779),(1431,136903225057464),(1437,1121528812594897041),(1441,1121530463808970936),(1444,508960090113040416),(1449,7600923336362504347663),(1450,126457662529594),(1457,96217938993287),(1461,118208171565190),(1468,1080981022584717456),(1469,8523413693231168536710),(1472,11141374099),(1474,10671595667),(1488,14429708422),(1492,788217355763310608),(1493,968361340858089606),(1495,968361340858146959),(1508,1008923428546789520),(1509,1013431425616298014),(1514,1117015867252736089),(1521,1013423729169260689),(1522,96768768655499),(1527,91819892498566),(1531,355810211233259542),(1538,8892344068353730928655),(1541,136905372336297),(1549,1117010364996706320),(1550,14429913247),(1556,4058576456583313965070),(1561,15436054639),(1566,1080990362393010288),(1568,136904768422068),(1580,1040449723772035231),(1584,127005942341770),(1587,12349333651),(1588,96217939026059),(1589,4612231017210728374301),(1592,10671571097),(1598,15435948079),(1600,481917598943272974),(1607,963857191876902935),(1611,1035926881885814886),(1622,136904298659993),(1627,1121528813870096557),(1630,126457662595150),(1637,87421711687819),(1651,4612194960923368349713),(1653,126457662529583),(1658,1035951623716331725),(1665,4612194960923368480800),(1670,1121528812259319953),(1672,96218610016398),(1687,131955220668463),(1688,101164868780166),(1689,7600923328665922953231),(1691,8265136755452319170704),(1697,1121528813870317752),(1700,8117513263266808783002),(1717,136347495292971),(1724,126451824091242),(1727,1117010369157455950),(1732,8855301930079440609313),(1740,1116976276981882938),(1747,1116978477548707933)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2394832 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x278c072839904a9 0x20402484cf0076 0xcc0718bf68077 0x1c7c3a280e90c3a) (w 0x1322071c1b70cfe 0xd7c5a48313082a 0x278c0a680e30732 0x2c01d81b70f76)) (q (w 0xee02580810092 0x20401d80470ddd 0x5741f0403b8092 0x924020837a808f) (w 0x1062fc85c315c6 0x95c20a8af51401 0x2802024c46308a2 0x2fa040c3d10852))) (q (q (w 0x11840ab815304ee 0x42c1ac813d00a6 0x2bd2029c5c30102 0x19402340bf8866) (w 0x2c04080530082 0x21840bf804905d2 0xec05f83dd0142 0x75c05540418016)) (q (w 0x3d2024c9091446 0xa840d48763080a 0x12464b83690212 0x16459d837b1816) (w 0x90c2fc822705ea 0x7bc023895d1852 0x42c1ee85511af2 0x278c03780bf0102)))) (q (q (q (w 0x28400580410772 0x10601d80b30076 0x2f40f888190241 0x34441108461080a) (w 0x20408583590842 0x58a024c073027a 0x27411986190526 0x12419784330436)) (q (w 0x89c4208ad70093 0x11c29c81150bf2 0x19e438b87370592 0x154443085c3187a) (w 0x89c024405387ba 0x2b5c08a863b08c6 0x17e439b82c9137e 0x21842e1805300ca))) (q (q (w 0x1c5c1ee80a10016 0x30f41cc85510cf2 0xd4a024c0410076 0x172c56b813306c2) (w 0x40b08c810bd2 0x1244f1806f045e 0x2842a88c3d0cf2 0x2cc1dc803b0082)) (q (w 0xba435640018076 0x601d80010dd6 0xee12184e70245 0x2532000c0010021) (w 0x38406f404189ba 0x30a411382f3047e 0x278c0e9870d03de 0x1ac4005815d0082))))) (q (q (q (q (w 0x3ac38a40418002 0x435880410e1e 0xba438540418096 0x4400086b10082) (w 0x10613a849c8003 0x126373850b0e1d 0x52416c824b093d 0xcf421f82d880a7)) (q (w 0x26241e440658082 0x2ec386406f893e 0x2062e085d280e7 0xee204cc0990c75) (w 0x36640ca40a18582 0x2ae30685ed0d5a 0x14e0a4843f00a5 0xaa424c84e707dd))) (q (q (w 0x120a05dc3b1140a 0x70c4f140e38342 0x22604489e281cb 0x278a04ac20b0129) (w 0x82c12c40e98446 0x3be11289e281d7 0x1d6a07ac1c513c5 0x20c4f140fb8416)) (q (w 0x1f603e89e28107 0x278a043c08713c5 0x7c44f1408f811e 0x42610588a281ff) (w 0x11f2086c62713c5 0x19d44f1410f8416 0x48610589088227 0x278a091cb6313c5)))) (q (q (q (w 0x2ea44f1412583aa 0x4be5f189e28253 0x278a099cbe513c5 0x20c44f1413d87d2) (w 0x5362f589e28293 0x278a0a9c7af13c5 0x1a7c4f1415790ce 0x5863dd89e282bb)) (q (w 0x278a0b1cc5913c5 0x82c1fc416594fe 0x5ce2dd89e282d7 0x1aa0a1c20b0285) (w 0x1f2c4f1406b8416 0x5e640889e282ef 0x278a0bfc37f13c5 0x9044f1418598d2))) (q (q (w 0x5660ac89e2832b 0x278a0d1c1cb13c5 0x132c4f141a788ae 0x24604889e28353) (w 0x278a036c06d13c5 0x5f44f141ab83ba 0x24e04989e282fb 0x278a0d7c2ab13c5)) (q (w 0x1544f140318062 0x6c634b89e280ab 0x278a040c08113c5 0x27444f141b390c2) (w 0x11602289e2837b 0x44a017c005005d 0x208c12841c3834e 0x48e09185d2838b)))))) (q (q (q (q (q (w 0x71e32e85090cc1 0xb20e4cd030ccd 0x4326402d84de 0x5220e5c0390d52) (w 0xacc187413f827e 0x5261238d43088e 0x74601c802d03cd 0x17e2036c02d00d9)) (q (w 0xac04041d38a72 0x714413408180d2 0x1b3a03ec07d034e 0x5f405a41a7868e) (w 0x141c387898d1b12 0x1ce0d386ed00e6 0x1bb4431806d0015 0x48a039c03900e6))) (q (q (w 0x17f41b68069030a 0x78439e40b588fe 0x36606c85d48247 0x5f613689af0369) (w 0x29e1e180a70191 0x3522064c3550719 0x249a0d3c26d07aa 0xba20d0c1a10336)) (q (w 0x2c32e864d038e 0x35c32b41c58072 0x35e01c800b0cca 0x46a0e3c787018d) (w 0x69208dc895011a 0x46e08d81d5836e 0x87c1aa800703a5 0xac08987f10852)))) (q (q (q (w 0x1b2c35a8737003a 0x15c0e940078072 0x1ad43658737000e 0x31c61e88990aa2) (w 0x44a003c11b0072 0x23c0158153027e 0x1e0038010827f 0x36c052843d0255)) (q (w 0xc0c0488309055a 0x3a407f8a330682 0x6bc0c3815700ee 0x29607a81b71102) (w 0xee428380b10c35 0x60402a82ad0102 0x2940308057010e 0x220426781690aa6))) (q (q (w 0x3d400981b7098a 0x20608d8007003a 0x3d4058c1a902ed 0x440038081011e) (w 0x2061d78172800f 0x6c206dc3a3005d 0x42040c0050102 0x46e003889501b6)) (q (w 0x143cd804511f9 0x1f405840458072 0x1c08d80f5008a 0xf5c4d440078072) (w 0xa04066407d8202 0x1fdc12e83f104fa 0x126418883cf09d6 0xaec22f845908aa))))) (q (q (q (q (w 0x44c03e85ad19ea 0x6bc046802b00ee 0x339c00740cd800e 0x4f433587d90fb6) (w 0x3e04380570072 0xd94007807d0165 0x1c0e380cd010e 0x3a2007c08d112a)) (q (w 0x45411381bb00ae 0x2c32686670592 0x3c00980f50072 0x1542b584a080fb) (w 0x7640b08087070a 0x1f404681b7014a 0x24203ec00f000e 0x3a401880ff025e))) (q (q (w 0x1f404780ef00ee 0xc6007800701ea 0x1b4039800b029d 0xc400280070072) (w 0x1c04780b0800f 0x42a003c00f01ea 0x3e05f821f05c6 0x15240f280d1024d)) (q (w 0x27cc14f80ed1882 0x13a018c2ad048e 0x13e01c800b0582 0x6b461989bf10f9) (w 0xed4018805f01f2 0x115422f838f0726 0x3c44c85ad065a 0xac0898925036a)))) (q (q (q (w 0x1ce0468007009e 0x1c03983a70191 0x66c0428a2280e7 0x184015808d027a) (w 0x4ec121805e80fb 0x323c08e405f860e 0xfac43e40878c9a 0x10640c540918772)) (q (w 0x195c30386670c4a 0x226402f80870122 0x6d4018800f02d2 0x2a400640318056) (w 0xc2c1d3817d01b2 0x18402b807d0062 0x13c0d7808d00e6 0x1c02780bb000e))) (q (q (w 0x34046813e801b 0x1c0ac81f4801b 0x2c33280f50026 0x340ec83850072) (w 0x23403b80550522 0xc600680f5036e 0x13e099852b0219 0x13c03b808f0061)) (q (w 0x6dc0b0888114d6 0xc600680f5000e 0xc402ac1b7124d 0x3600680f5000e) (w 0x127c0fd84411795 0x193c1d880a70f8e 0x34003808101ae 0x127a018c0390016))))))) (q (q (q (q (q (q (w 0x6c41c280451796 0x584535804f00ee 0xc407a81b703b2 0x1400380390016) (w 0x143c06d4031801a 0x20403680790f16 0x3600680310072 0x34022c0f500a9)) (q (w 0x1e00880070062 0x18d2006c03902e9 0xc641387dd1996 0x1e1c027c19d000d) (w 0x1f7407e823680ab 0x144c1514057900a 0xe400580070cbe 0xe40058665006a))) (q (q (w 0x1c01c815e80bf 0x31ac570863c80db 0x1adc2ee873f01fa 0x15456f80070042) (w 0x1c091802b00be 0x229c01187128043 0xb3a010c0070042 0x6dc0108023809a)) (q (w 0x9c003402180aa 0x860108010804f 0x1ce00381e10d6d 0x5a40a582710e7d) (w 0xec40db8007009a 0x9c039806d00aa 0x1c09180110042 0x840db80228043)))) (q (q (q (w 0x27f4118402180aa 0x8e0c7807f0602 0x20145c289d901c5 0x8c40798ae680db) (w 0x27641c4407d84a2 0x206402807d170a 0x1c0848391005d 0x27f431040878042)) (q (w 0x190c227818900fe 0xe403680870da6 0xf402a802100be 0x15402f80210102) (w 0xcfc36540218072 0xf600380fb0072 0x6fa02ac2e90d95 0x1c01e80270aa2))) (q (q (w 0xac010801d06ca 0x13441a403d8022 0xf40138039036e 0x6e403080c4809b) (w 0x14740b48881043a 0x42401081b70aa6 0xf40268027000e 0x25c01740278022)) (q (w 0x1c0848146807b 0xe4017855300f6 0xb4026c011004e 0x9c01080390646) (w 0xb601682b080bf 0x9c02f864f009a 0x52026c0210072 0xe3403080470076))))) (q (q (q (q (w 0x170c00783a706aa 0x226435a87370d96 0xe4015804f0aa2 0x3e0268021003a) (w 0x56010838b0085 0x1a9c18780f101a5 0x18f409d81a700b6 0x1b3439f88f508d2)) (q (w 0x1cc00a8513114e 0x1474261819b055e 0xac0db8927142e 0x5a42a984dd003a) (w 0x134003800f0716 0x3e00880390042 0x1c00781e90cb9 0x258403a40158022))) (q (q (w 0x3c00a80110716 0xce402680070042 0x42007c021009a 0x5603c878b070e) (w 0x9ec02c80f102b5 0x2d0c1268149061e 0x137402d84451a86 0xab41da8d0d002a)) (q (w 0xe413188fd0f36 0x560078021009a 0x3c00a802d03a1 0x2eaa007c0210072) (w 0x3c00e8b6b0b6e 0x31f4059802b0042 0x16c0754015800e 0x2a9c0d3807f01ce)))) (q (q (q (w 0x14745f7819b055e 0x544938a170f86 0x1c01c81b70056 0x840078027003a) (w 0x2b9c1928af8800f 0x2e144ec845b00ae 0x201403e8023028a 0x761568cac802b)) (q (w 0x3c00380530029 0x152003c0390042 0xe400386ed0026 0x5617f811c801f) (w 0xcc00a81050595 0x2bfc55d83750c1e 0x1b545a484150fe2 0xee42a888350d96))) (q (q (w 0x1b14005800f16a6 0x1b1c367864f0d82 0x1bb40e580390cda 0x18c0b4400f800e) (w 0x1c3328117034a 0x10342438164802b 0x19840c186668043 0x6cc05680208047)) (q (w 0x4cc2b5896101ea 0x197407a816104a6 0x45411380230aa2 0x6dc00a86670592) (w 0x432b865f0396 0xe400386ed001e 0x3c00086610392 0x1c37680390396)))))) (q (q (q (q (q (w 0x754049400f8022 0x3940448076802b 0x5fc21180038006 0x3c00a8007036e) (w 0xf745b58194802b 0x13dc4128021820e 0x8e08381b3000e 0x15ac2064027801e)) (q (w 0x3d40b18161015a 0x540078107004e 0x1c376804b036e 0x288c07a8020802b) (w 0x8600381b3020e 0x12c01081a304bd 0x3c00380150092 0x662a98018802b))) (q (q (w 0x9e00380b70029 0x288c01282cd0821 0x1c035810f197a 0x2b7c5d04025820e) (w 0x540078027004a 0x9400c8168804b 0xba43984019802a 0x1c35c80151a5e)) (q (w 0x6643a240258032 0x2dac3d08baf0e9e 0x1a435c80390d9e 0xae0968424804f) (w 0x540128adf004d 0x12a007c019001e 0x5400780071a5e 0x1ac40cc8714801f)))) (q (q (q (w 0x1b1411780390d8a 0x54007870f0072 0x20c0cf400f8022 0x560c381790112) (w 0x257a00cc141139d 0x10bc4d480bd07a2 0x1ad4028805c804b 0xbf42fc4027801e)) (q (w 0x83c32e86eb004e 0x27400d802501c2 0x10bc0d780390fe2 0x2cc0078007038e) (w 0x6e01180070ea2 0x127c638830b0171 0x11bc09c806f1312 0x1d4400d80b2804b))) (q (q (w 0xe2200dc011000e 0x9e5c281850006 0xf4412d809b0bf1 0x10bc50683730726) (w 0x32f432e86cb013e 0x71406385511132 0x1c3a8800f0072 0xe22016c0110036)) (q (w 0xce45e878511fe 0xb43ca80d51839 0x221c00d88d7045e 0x1b2a01dc0c70072) (w 0x5a45038555062a 0xe4142816b0fde 0xec063802d0036 0xe74098403b801e))))) (q (q (q (q (w 0x1b0436585ef1a66 0x1d3c00387510d9e 0xec01240438072 0xc54003800f005a) (w 0x31c14a803b0086 0x31c14a87310036 0xb600380c08037 0xb401ac0350cc9)) (q (w 0x32a01dc0390016 0x1af43218107058e 0x6c009854b059e 0x44016803b004e) (w 0xb401c88328037 0x152c53086bc8087 0xb400d80430022 0x6c55780108037))) (q (q (w 0x1040e6401b805a 0x154c0b4842f000e 0x44007801b005a 0x2e146658388801f) (w 0xb645e83888037 0x52020c0330075 0x9c5c0833101e6 0x1cf200ac0f50026)) (q (w 0x306c6bf8807075a 0xbc00283b90a9e 0x543a780071a5e 0x104007803b038e) (w 0x62430e40158072 0x6c038863f13fa 0xee03488ff0ba6 0x2d4033874f0409)))) (q (q (q (w 0x1b3c35c86610076 0x1c01c800b002a 0x3941464015801e 0xe408c403b81ee) (w 0x1c3a8800f005e 0xa140fc87f88083 0x5401c80410087 0x25d40854041801e)) (q (w 0x110c1568b79165e 0x1e6c1db817b050e 0x3c00a80070072 0x3d401d8328808f) (w 0x11c0208005000e 0x3c01c8263055a 0x128c3c5403b802a 0x145bd803900f6))) (q (q (w 0x13ec178803b000e 0x5b402080290f16 0xe400a8263008e 0x6e416e4029801e) (w 0x1ec3c581ef0052 0xe40b6803b000e 0xe40238043001e 0x34c2014c00f002a)) (q (w 0x31c44fe8c67007e 0x65c018403b855a 0x8c40a28b850602 0xc647f803b0222) (w 0x27f40a68c610241 0x31c409b82ad01e6 0xc41288827170a 0xa403280318072)))))))) (q (q (q (q (q (w 0x9201fc00f002a 0x540148031000e 0x183a012c00f007e 0x740128331003e) (w 0x540148031007e 0xee2007c00f0072 0x21b401c800b006a 0x2e01c800b000e)) (q (w 0x600380390001 0xe41fb40158516 0x3a00ac007002a 0xf6200ec00b0672) (w 0x7400a401f800e 0x197414a80a1002b 0x1140074015802a 0x340e78926803b))) (q (q (w 0xe45a98875036e 0x2c00a801d001e 0x24ec000400d800e 0x2c003801d001a) (w 0x2144d44001802a 0x10bc5068b15180a 0x54000801d015e 0xb4a000c00f0016)) (q (w 0x1c000800d836e 0x600780150016 0xb240db80c3124d 0x14641dc89610cce) (w 0x2c00a800f003a 0x194c01c864f0c9a 0x433180070002 0x154c053808a8003)))) (q (q (q (w 0x1c0aa80dd005e 0x5600780390002 0x54675803d0001 0x21ac1084015800e) (w 0x1c000802f002a 0x14003800c802b 0x3c00a800b0002 0x4d430a40018022)) (q (w 0x1ac436287130e2a 0x1e1c00f400b8072 0x5441e080aa801b 0x8200ac0070072) (w 0x3d40db817f1702 0x7e0068001000e 0x9607980190059 0x641c485c9019d))) (q (q (w 0x94003810716d6 0x7cc6d340198002 0x645ea800b04ae 0x2b7c00d80251276) (w 0x7c0068001000e 0xe6c638833a8017 0x1b0436985ef046a 0x5200cc0070072)) (q (w 0x6418d854b028e 0x644356401595be 0x1c00c80150a32 0x7c005800115be) (w 0x2c2438a400d801a 0x3435886c50bea 0x2e00f80390016 0x51a006c0330001))))) (q (q (q (q (w 0x5601c86a91066 0x58c0d581250579 0xee43c382cf020e 0x2c007832b0072) (w 0x35ac4ae40198002 0x7cc37986010032 0x360068007002a 0x1c01c801310a9)) (q (w 0x47c16382ec8027 0xcac0038b550132 0x40058027001e 0x57200ac00d0026) (w 0x2c00a82b5045a 0x1c4c88001001e 0x1c006893b001a 0x28c0c986088017))) (q (q (w 0x44c0e187db0252 0x3c01c8b85030a 0xee2006c0010006 0x2c00282cf0026) (w 0x44c0c681288027 0xc0de88bd0bb2 0x2c000800d0026 0xc003893a8007)) (q (w 0x2c00282cf0772 0x2e1401080b28007 0xa2c0008003003a 0x2e0018007003a) (w 0x32dc5e48d371269 0x206401b830f00b6 0x137451c81c102e2 0x2eac0878a23026e)))) (q (q (q (w 0x2e140078363020e 0x154c1ed400d800e 0x5a009c00d02d2 0x4c0d08ccb036e) (w 0xd1401c803b001a 0x1c5c28003001e 0x5c2006c00b0002 0x2b7c08181210272)) (q (w 0x40058b85001a 0x8c44c83d88017 0xc00e8001000e 0x1e82009c3db001b) (w 0x1ad443881210056 0x1544083806b0d96 0x1c01c80131132 0x2e000800d0016))) (q (q (w 0x33ac00580050165 0x59a002c00d000e 0x252005c00d000e 0x1c0a1816f0012) (w 0x93c1874007820e 0x41c40c80df0742 0x1374005855302d2 0x40018005001e)) (q (w 0x2c2a98169000e 0x14006800115be 0x22 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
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
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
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
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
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
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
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
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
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
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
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
  intro h80 h91 h95 h97 h109 h125 h128 h136
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := posOk (f:=f) (i:=136) ((endpointIff z 7 (by decide)).mpr h136)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u27 := (R u91 Z1341 91)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u61 := (R u125 Z3124 125)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u206 := (R u136 Z3392 136)
  have u211 := (R u136 Z3395 136)
  have u213 := (R u136 Z3397 136)
  have u215 := (R u136 Z3399 136)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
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
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u126 := (R u127 (R u125 (R u109 Z3153 109) 125) 127)
  have u121 := (R u127 (R u125 (R u109 Z3162 109) 125) 127)
  have u117 := (R u127 (R u125 (R u109 Z3164 109) 125) 127)
  have u93 := (R u127 (R u125 (R u109 Z3166 109) 125) 127)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have good : Claims4 f s2394832 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u82 Z1114 82),(R Z2196 u171 171),Z3916⟩,⟨Z336,(R u91 Z1375 91),(R u63 Z2401 63),Z4010⟩,⟨(R u91 Z554 91),(R u34 (R u1 Z1669 1) 34),Z2795,(R Z4121 u121 121)⟩,⟨Z785,Z1985,(R u63 Z3233 63),Z785⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1179 u95 95) u119 119),Z2241,Z3938⟩,⟨Z389,(R u91 Z1424 91),(R (R (R Z2486 u80 80) u111 111) u128 128),Z4030⟩,⟨(R Z612 u80 80),Z1789,(R Z2881 u184 184),Z4146⟩,⟨(R u82 (R u65 Z866 65) 82),Z2028,(R u63 Z3270 63),(R u82 (R u65 Z866 65) 82)⟩⟩,⟨⟨(R u65 Z232 65),Z1214,Z2267,(R Z3958 u121 121)⟩,⟨(R u65 Z443 65),(R (R Z1470 u61 61) u157 157),Z2630,Z4067⟩,⟨(R u109 Z659 109),(R u98 Z1837 98),Z2966,(R Z4162 u121 121)⟩,⟨(R u91 Z952 91),Z2056,Z3633,(R u91 Z952 91)⟩⟩,⟨⟨Z300,Z1235,(R (R u109 Z2324 109) u111 111),Z3977⟩,⟨Z512,(R u63 Z1568 63),Z2680,Z4099⟩,⟨(R Z748 u143 143),(R u34 Z1910 34),(R Z3092 u188 188),(R Z748 u143 143)⟩,⟨(R u82 Z1010 82),(R u98 Z2148 98),Z3868,(R u82 Z1010 82)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u82 Z1121 82),Z2211,Z3921⟩,⟨Z343,(R (R (R u91 Z1390 91) u95 95) u123 123),Z2448,Z4014⟩,⟨(R u91 Z558 91),(R u98 Z1737 98),(R u63 Z2811 63),Z4134⟩,⟨Z789,(R (R Z2005 u111 111) u119 119),(R u63 Z3241 63),Z789⟩⟩,⟨⟨Z172,Z1184,Z2252,Z3943⟩,⟨(R Z401 u80 80),(R u91 Z1428 91),(R u34 (R u18 Z2557 18) 34),(R Z4050 u93 93)⟩,⟨(R Z616 u80 80),(R Z1794 u97 97),Z2901,Z4150⟩,⟨(R u82 Z903 82),Z2041,(R u63 Z3274 63),(R u82 Z903 82)⟩⟩,⟨⟨(R u65 Z239 65),Z1218,Z2271,Z3962⟩,⟨(R u65 Z450 65),Z1504,(R Z2644 u123 123),Z4072⟩,⟨Z703,(R u98 Z1841 98),(R (R Z3016 u121 121) u126 126),(R (R Z4166 u121 121) u126 126)⟩,⟨(R u91 Z963 91),Z2060,Z3661,(R u91 Z963 91)⟩⟩,⟨⟨Z314,(R u82 Z1316 82),Z2345,Z3982⟩,⟨(R Z536 u27 27),(R Z1628 u160 160),Z2691,Z4107⟩,⟨(R (R Z771 u80 80) u95 95),(R u98 Z1937 98),Z3111,(R (R Z771 u80 80) u95 95)⟩,⟨Z1023,(R u98 Z2157 98),Z3899,Z1023⟩⟩⟩,⟨⟨⟨Z88,(R Z1154 u151 151),(R (R Z2221 u111 111) u123 123),Z3928⟩,⟨Z347,Z1394,(R Z2459 u176 176),Z4020⟩,⟨Z593,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u63 Z2820 63),(R Z4138 u121 121)⟩,⟨Z793,(R (R Z2010 u111 111) u119 119),(R u63 Z3245 63),Z793⟩⟩,⟨⟨(R Z191 u66 66),Z1192,Z2256,Z3949⟩,⟨(R Z405 u80 80),Z1433,(R u98 (R u82 Z2587 82) 98),(R Z4056 u93 93)⟩,⟨Z630,(R u34 Z1802 34),(R (R Z2909 u119 119) u128 128),Z4154⟩,⟨(R u82 Z910 82),Z2045,Z3327,(R u82 Z910 82)⟩⟩,⟨⟨Z277,Z1225,(R u125 (R u109 Z2308 109) 125),Z3967⟩,⟨Z489,Z1516,Z2652,(R Z4076 u121 121)⟩,⟨(R Z718 u80 80),(R Z1874 u45 45),(R u63 Z3029 63),(R Z718 u80 80)⟩,⟨(R u18 Z985 18),(R u109 Z2091 109),Z3729,(R u18 Z985 18)⟩⟩,⟨⟨Z328,(R u82 Z1325 82),(R u109 Z2362 109),Z3994⟩,⟨Z543,Z1643,(R (R Z2721 u61 61) u181 181),(R Z4111 u121 121)⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 Z1944 98),(R (R Z3120 u123 123) u128 128),(R (R Z776 u95 95) u111 111)⟩,⟨Z1052,(R u98 Z2163 98),Z3906,Z1052⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1161,Z2230,Z3934⟩,⟨Z353,Z1412,(R (R Z2482 u111 111) u128 128),Z4026⟩,⟨Z605,Z1778,(R u63 Z2826 63),Z4142⟩,⟨Z797,Z2019,(R u63 Z3266 63),Z797⟩⟩,⟨⟨(R u65 Z225 65),Z1210,Z2261,Z3954⟩,⟨(R u65 Z434 65),Z1439,(R Z2615 u179 179),(R Z4061 u93 93)⟩,⟨(R u109 Z648 109),(R u98 Z1827 98),(R (R Z2933 u61 61) u185 185),(R Z4158 u117 117)⟩,⟨Z917,Z2052,Z3495,Z917⟩⟩,⟨⟨Z288,Z1229,(R u125 (R u109 Z2319 109) 125),Z3973⟩,⟨Z498,(R (R Z1551 u93 93) u126 126),Z2670,Z4091⟩,⟨Z722,(R u109 Z1887 109),Z3071,Z722⟩,⟨(R u82 Z1000 82),(R (R Z2114 u97 97) u121 121),Z3823,(R u82 Z1000 82)⟩⟩,⟨⟨Z332,(R u82 Z1332 82),(R u63 Z2388 63),Z4005⟩,⟨Z547,(R (R (R Z1656 u80 80) u95 95) u128 128),Z2753,Z4117⟩,⟨Z781,Z1955,(R (R Z3198 u61 61) u190 190),Z781⟩,⟨(R u82 Z1107 82),(R Z2191 u171 171),Z3912,(R u82 Z1107 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z1115 82),Z2198,(R Z3917 u126 126)⟩,⟨Z340,(R u91 Z1381 91),(R u63 Z2402 63),(R Z4011 u121 121)⟩,⟨(R u91 Z555 91),(R u34 (R Z1729 u2 2) 34),(R (R Z2801 u117 117) u126 126),Z4122⟩,⟨Z786,Z1988,(R u63 Z3234 63),Z786⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1180 u95 95) u119 119),Z2242,(R Z3939 u126 126)⟩,⟨Z391,(R u91 Z1425 91),Z2488,(R Z4031 u121 121)⟩,⟨(R Z613 u80 80),Z1790,(R Z2883 u184 184),(R Z4147 u121 121)⟩,⟨(R u18 (R Z900 u2 2) 18),Z2031,(R u63 Z3271 63),(R u18 (R Z900 u2 2) 18)⟩⟩,⟨⟨(R u65 Z233 65),Z1215,Z2268,Z3959⟩,⟨(R u65 Z446 65),(R (R Z1471 u61 61) u157 157),(R (R Z2641 u119 119) u123 123),Z4068⟩,⟨(R Z665 u93 93),(R u98 Z1838 98),Z2971,Z4163⟩,⟨(R u91 Z960 91),Z2057,Z3637,(R u91 Z960 91)⟩⟩,⟨⟨Z308,(R u91 Z1264 91),Z2329,(R Z3978 u121 121)⟩,⟨Z513,(R u63 Z1569 63),Z2681,(R Z4101 u126 126)⟩,⟨(R Z749 u143 143),(R u34 Z1922 34),(R Z3093 u188 188),(R Z749 u143 143)⟩,⟨(R u82 Z1011 82),(R u98 Z2151 98),Z3895,(R u82 Z1011 82)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1129,(R (R Z2217 u111 111) u123 123),Z3922⟩,⟨Z344,(R (R u91 Z1391 91) u123 123),Z2450,(R Z4016 u126 126)⟩,⟨Z560,(R u98 Z1739 98),(R u63 Z2814 63),Z4135⟩,⟨Z790,(R Z2006 u111 111),(R u63 Z3242 63),Z790⟩⟩,⟨⟨Z184,Z1187,Z2253,(R Z3945 u93 93)⟩,⟨Z402,(R u91 Z1429 91),(R u98 (R u82 Z2577 82) 98),(R Z4051 u93 93)⟩,⟨(R Z617 u80 80),(R Z1795 u97 97),Z2904,(R Z4151 u126 126)⟩,⟨(R u82 Z906 82),Z2042,Z3317,(R u82 Z906 82)⟩⟩,⟨⟨Z244,Z1222,Z2273,Z3963⟩,⟨(R u65 Z452 65),Z1510,(R (R Z2645 u119 119) u123 123),Z4073⟩,⟨Z704,Z1850,(R u63 Z3019 63),(R Z4167 u126 126)⟩,⟨Z966,Z2063,Z3670,Z966⟩⟩,⟨⟨Z317,(R u82 Z1319 82),(R u109 Z2356 109),(R Z3986 u93 93)⟩,⟨Z539,(R Z1629 u160 160),Z2696,Z4108⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),(R u98 Z1938 98),Z3117,(R (R (R Z773 u80 80) u95 95) u111 111)⟩,⟨Z1027,(R u98 Z2158 98),Z3900,Z1027⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z1155 u151 151),(R (R Z2222 u111 111) u123 123),Z3929⟩,⟨Z348,Z1406,(R Z2460 u176 176),Z4022⟩,⟨Z594,Z1746,(R u63 Z2821 63),Z4139⟩,⟨Z794,Z2011,(R u63 Z3246 63),Z794⟩⟩,⟨⟨Z194,Z1197,Z2257,Z3950⟩,⟨(R u1 Z417 1),Z1436,Z2594,(R Z4058 u93 93)⟩,⟨Z632,(R u34 Z1811 34),(R (R Z2910 u119 119) u128 128),(R Z4155 u121 121)⟩,⟨(R u82 Z912 82),Z2046,Z3328,(R u82 Z912 82)⟩⟩,⟨⟨Z282,Z1226,(R u109 Z2309 109),Z3969⟩,⟨Z491,Z1538,Z2653,Z4077⟩,⟨(R Z719 u80 80),(R Z1877 u45 45),(R u63 Z3030 63),(R Z719 u80 80)⟩,⟨(R u82 Z997 82),Z2094,Z3756,(R u82 Z997 82)⟩⟩,⟨⟨Z329,(R u82 Z1328 82),(R u109 Z2364 109),Z3996⟩,⟨(R u91 Z544 91),(R (R Z1653 u80 80) u95 95),(R (R Z2722 u61 61) u181 181),Z4112⟩,⟨Z778,(R u98 Z1948 98),(R Z3121 u123 123),Z778⟩,⟨(R (R Z1071 u93 93) u117 117),Z2170,Z3907,(R (R Z1071 u93 93) u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1167,Z2233,(R Z3935 u117 117)⟩,⟨Z382,Z1413,(R (R Z2483 u80 80) u111 111),Z4027⟩,⟨Z606,Z1779,Z2859,(R Z4143 u117 117)⟩,⟨(R u82 (R u65 Z859 65) 82),Z2020,(R u63 Z3267 63),(R u82 (R u65 Z859 65) 82)⟩⟩,⟨⟨(R u65 Z226 65),Z1211,Z2262,Z3955⟩,⟨(R u65 Z437 65),Z1440,(R Z2616 u179 179),(R (R Z4062 u93 93) u121 121)⟩,⟨(R u109 Z651 109),(R u98 Z1828 98),(R (R Z2934 u61 61) u185 185),(R (R Z4159 u117 117) u121 121)⟩,⟨(R u91 Z948 91),Z2053,Z3496,(R u91 Z948 91)⟩⟩,⟨⟨Z289,Z1230,(R u109 Z2320 109),Z3974⟩,⟨Z501,(R u63 Z1557 63),Z2671,(R Z4093 u117 117)⟩,⟨(R Z723 u80 80),(R u109 Z1893 109),Z3075,(R Z723 u80 80)⟩,⟨(R u82 Z1007 82),Z2117,Z3850,(R u82 Z1007 82)⟩⟩,⟨⟨Z333,(R u82 Z1334 82),(R u63 Z2390 63),Z4006⟩,⟨(R u91 Z548 91),(R (R (R Z1657 u80 80) u95 95) u128 128),Z2755,Z4118⟩,⟨Z782,Z1958,(R (R Z3199 u61 61) u190 190),Z782⟩,⟨(R u82 Z1108 82),(R Z2192 u171 171),(R Z3913 u117 117),(R u82 Z1108 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u82 Z1119 82),Z2200,Z3918⟩,⟨Z341,(R (R u91 Z1388 91) u95 95),Z2435,(R Z4012 u121 121)⟩,⟨Z556,(R u98 Z1735 98),(R (R Z2804 u117 117) u126 126),(R Z4123 u126 126)⟩,⟨Z787,Z1991,(R u63 Z3235 63),Z787⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1181 u95 95) u119 119),Z2247,Z3940⟩,⟨Z398,(R u91 Z1426 91),Z2499,Z4032⟩,⟨(R Z614 u80 80),Z1791,(R Z2884 u184 184),(R Z4148 u121 121)⟩,⟨(R u82 Z901 82),Z2039,(R u63 Z3272 63),(R u82 Z901 82)⟩⟩,⟨⟨(R u65 Z237 65),Z1216,Z2269,(R Z3960 u126 126)⟩,⟨(R u65 Z447 65),Z1500,(R (R Z2642 u119 119) u123 123),Z4070⟩,⟨Z671,(R u98 Z1839 98),Z2972,(R Z4164 u126 126)⟩,⟨(R u91 Z961 91),Z2058,Z3639,(R u91 Z961 91)⟩⟩,⟨⟨Z309,(R (R Z1286 u93 93) u121 121),Z2341,Z3979⟩,⟨Z517,(R u63 Z1573 63),Z2682,Z4103⟩,⟨(R Z750 u143 143),(R u98 Z1932 98),(R Z3094 u188 188),(R Z750 u143 143)⟩,⟨(R u82 Z1012 82),(R u98 Z2152 98),Z3896,(R u82 Z1012 82)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1151 u151 151),(R (R Z2219 u111 111) u123 123),(R Z3924 u93 93)⟩,⟨Z345,(R (R (R u91 Z1392 91) u95 95) u123 123),(R Z2456 u176 176),(R Z4018 u93 93)⟩,⟨Z565,(R u98 Z1740 98),(R u63 Z2815 63),(R Z4136 u117 117)⟩,⟨Z791,(R (R Z2008 u111 111) u119 119),(R u63 Z3243 63),Z791⟩⟩,⟨⟨Z185,Z1190,Z2254,Z3946⟩,⟨(R Z403 u80 80),(R u91 Z1430 91),(R u98 (R u82 Z2583 82) 98),(R Z4053 u93 93)⟩,⟨Z618,(R Z1796 u97 97),(R (R Z2906 u119 119) u128 128),(R Z4152 u126 126)⟩,⟨(R u82 Z907 82),Z2043,Z3318,(R u82 Z907 82)⟩⟩,⟨⟨Z275,Z1223,Z2275,(R Z3965 u93 93)⟩,⟨Z455,Z1513,(R (R Z2646 u119 119) u123 123),(R Z4074 u117 117)⟩,⟨Z714,Z1852,(R u63 Z3023 63),Z714⟩,⟨(R u18 Z974 18),Z2064,Z3697,(R u18 Z974 18)⟩⟩,⟨⟨Z318,(R u82 Z1322 82),(R u109 Z2357 109),Z3987⟩,⟨(R u91 Z541 91),(R Z1630 u160 160),Z2697,(R Z4109 u117 117)⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),(R u98 Z1942 98),(R (R Z3118 u123 123) u128 128),(R (R (R Z774 u80 80) u95 95) u111 111)⟩,⟨Z1032,(R u98 Z2160 98),(R Z3902 u93 93),Z1032⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1156,Z2223,Z3931⟩,⟨Z349,Z1407,(R Z2461 u176 176),Z4023⟩,⟨Z595,Z1763,(R u63 Z2823 63),(R Z4140 u126 126)⟩,⟨Z795,Z2013,(R (R u63 (R Z3247 u61 61) 63) u191 191),Z795⟩⟩,⟨⟨(R u1 Z211 1),Z1200,Z2258,Z3952⟩,⟨(R u1 Z424 1),Z1437,Z2596,(R Z4059 u93 93)⟩,⟨Z645,(R u34 Z1813 34),(R Z2911 u128 128),Z4156⟩,⟨(R u82 Z914 82),Z2047,Z3422,(R u82 Z914 82)⟩⟩,⟨⟨Z283,Z1227,(R u125 (R u109 Z2310 109) 125),Z3970⟩,⟨Z492,Z1540,Z2654,(R Z4078 u126 126)⟩,⟨(R Z720 u80 80),(R u109 Z1880 109),(R u63 Z3035 63),(R Z720 u80 80)⟩,⟨(R u82 Z998 82),(R u109 Z2097 109),Z3794,(R u82 Z998 82)⟩⟩,⟨⟨Z330,(R u82 Z1329 82),Z2368,Z4000⟩,⟨Z545,(R (R Z1654 u95 95) u128 128),(R (R Z2724 u61 61) u181 181),(R Z4113 u126 126)⟩,⟨Z779,(R u98 Z1949 98),(R (R Z3122 u123 123) u128 128),Z779⟩,⟨(R (R Z1074 u93 93) u117 117),Z2175,Z3909,(R (R Z1074 u93 93) u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z1176 u95 95),Z2236,Z3936⟩,⟨Z385,(R u91 Z1421 91),(R (R (R Z2484 u80 80) u111 111) u128 128),Z4028⟩,⟨Z607,Z1780,Z2862,(R Z4144 u117 117)⟩,⟨(R u82 (R u65 Z862 65) 82),Z2021,(R u63 Z3268 63),(R u82 (R u65 Z862 65) 82)⟩⟩,⟨⟨(R u65 Z227 65),Z1212,Z2265,(R Z3956 u117 117)⟩,⟨(R u65 Z440 65),Z1446,(R Z2619 u179 179),(R Z4063 u93 93)⟩,⟨(R u109 Z653 109),(R u98 Z1829 98),(R (R Z2935 u61 61) u185 185),(R Z4160 u117 117)⟩,⟨Z950,Z2054,Z3613,Z950⟩⟩,⟨⟨(R Z294 u66 66),Z1231,(R u125 (R u109 Z2321 109) 125),Z3975⟩,⟨(R Z509 u66 66),(R u63 Z1562 63),Z2678,Z4095⟩,⟨Z724,(R (R Z1901 u97 97) u117 117),Z3079,Z724⟩,⟨(R u82 Z1008 82),(R u34 Z2122 34),Z3857,(R u82 Z1008 82)⟩⟩,⟨⟨Z334,(R u91 Z1369 91),(R u63 Z2392 63),(R Z4008 u117 117)⟩,⟨(R u91 Z550 91),(R u34 (R u1 Z1666 1) 34),Z2756,(R Z4119 u117 117)⟩,⟨Z783,(R Z1982 u167 167),(R (R Z3200 u61 61) u190 190),Z783⟩,⟨(R u82 Z1109 82),(R Z2193 u171 171),Z3914,(R u82 Z1109 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u82 Z1120 82),Z2205,Z3919⟩,⟨Z342,(R (R (R u91 Z1389 91) u95 95) u123 123),Z2440,Z4013⟩,⟨(R u91 Z557 91),(R u98 Z1736 98),(R u63 Z2808 63),Z4133⟩,⟨Z788,Z1997,(R u63 Z3236 63),Z788⟩⟩,⟨⟨Z139,Z1182,Z2250,Z3942⟩,⟨(R Z400 u80 80),(R u91 Z1427 91),(R (R (R Z2539 u97 97) u117 117) u121 121),(R Z4033 u126 126)⟩,⟨Z615,Z1792,Z2898,Z4149⟩,⟨(R u82 Z902 82),Z2040,(R u63 Z3273 63),(R u82 Z902 82)⟩⟩,⟨⟨(R u65 Z238 65),Z1217,Z2270,Z3961⟩,⟨(R u65 Z449 65),Z1503,(R Z2643 u119 119),Z4071⟩,⟨Z681,(R u98 Z1840 98),Z3007,(R Z4165 u121 121)⟩,⟨Z962,Z2059,Z3641,Z962⟩⟩,⟨⟨Z310,Z1288,Z2343,(R Z3980 u126 126)⟩,⟨Z519,Z1606,Z2690,Z4105⟩,⟨Z761,(R u98 Z1936 98),(R Z3096 u188 188),Z761⟩,⟨Z1021,(R u98 Z2154 98),Z3897,Z1021⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z1153 u151 151),(R Z2220 u123 123),Z3925⟩,⟨Z346,(R (R (R u91 Z1393 91) u95 95) u123 123),(R Z2458 u176 176),Z4019⟩,⟨Z575,(R u98 Z1742 98),(R u63 Z2817 63),Z4137⟩,⟨Z792,(R (R Z2009 u111 111) u119 119),(R u63 Z3244 63),Z792⟩⟩,⟨⟨(R Z190 u66 66),Z1191,Z2255,Z3947⟩,⟨(R Z404 u80 80),Z1432,(R u98 (R u82 Z2586 82) 98),(R Z4054 u93 93)⟩,⟨Z621,Z1799,(R (R Z2907 u119 119) u128 128),(R Z4153 u117 117)⟩,⟨(R u82 Z909 82),Z2044,Z3325,(R u82 Z909 82)⟩⟩,⟨⟨Z276,Z1224,(R u109 Z2307 109),Z3966⟩,⟨Z486,Z1515,Z2647,Z4075⟩,⟨Z716,Z1855,(R u63 Z3024 63),Z716⟩,⟨(R u18 Z983 18),(R Z2086 u45 45),Z3725,(R u18 Z983 18)⟩⟩,⟨⟨Z320,(R u82 Z1323 82),(R u109 Z2359 109),Z3988⟩,⟨Z542,(R Z1631 u160 160),Z2699,Z4110⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),(R u98 Z1943 98),(R (R Z3119 u123 123) u128 128),(R (R (R Z775 u80 80) u95 95) u111 111)⟩,⟨Z1038,(R u98 Z2161 98),Z3903,Z1038⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1158,Z2229,Z3933⟩,⟨Z352,Z1411,Z2472,Z4025⟩,⟨Z599,Z1777,(R u63 Z2824 63),Z4141⟩,⟨Z796,Z2016,(R u63 Z3265 63),Z796⟩⟩,⟨⟨(R u65 Z221 65),Z1202,Z2259,Z3953⟩,⟨(R u1 Z426 1),Z1438,Z2603,(R (R Z4060 u93 93) u117 117)⟩,⟨Z646,(R u98 Z1826 98),Z2927,(R Z4157 u126 126)⟩,⟨(R u82 (R Z916 u66 66) 82),Z2051,Z3488,(R u82 (R Z916 u66 66) 82)⟩⟩,⟨⟨Z287,Z1228,(R u125 (R u109 Z2312 109) 125),Z3972⟩,⟨Z497,(R (R Z1548 u93 93) u126 126),Z2655,Z4085⟩,⟨(R Z721 u80 80),Z1882,(R Z3042 u27 27),(R Z721 u80 80)⟩,⟨(R u82 Z999 82),(R u109 Z2103 109),Z3799,(R u82 Z999 82)⟩⟩,⟨⟨Z331,(R u82 Z1331 82),Z2370,Z4004⟩,⟨(R u91 Z546 91),(R (R (R Z1655 u80 80) u95 95) u128 128),(R (R Z2726 u61 61) u181 181),Z4115⟩,⟨Z780,(R u98 Z1950 98),(R Z3123 u128 128),Z780⟩,⟨(R u82 Z1103 82),Z2180,Z3911,(R u82 Z1103 82)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z1177 u95 95) u119 119),Z2240,(R Z3937 u121 121)⟩,⟨Z386,(R u91 Z1423 91),(R (R (R Z2485 u80 80) u111 111) u128 128),(R Z4029 u117 117)⟩,⟨Z611,Z1781,(R Z2880 u184 184),Z4145⟩,⟨(R u82 (R u65 Z864 65) 82),Z2025,(R u63 Z3269 63),(R u82 (R u65 Z864 65) 82)⟩⟩,⟨⟨(R u65 Z231 65),Z1213,Z2266,Z3957⟩,⟨(R u65 Z441 65),(R (R Z1469 u61 61) u157 157),(R Z2620 u179 179),(R (R Z4064 u93 93) u126 126)⟩,⟨(R u109 Z657 109),(R u98 Z1836 98),Z2965,(R (R Z4161 u117 117) u126 126)⟩,⟨(R u91 Z951 91),Z2055,Z3632,(R u91 Z951 91)⟩⟩,⟨⟨(R Z296 u66 66),Z1234,(R u125 (R u109 Z2322 109) 125),(R Z3976 u117 117)⟩,⟨(R Z510 u66 66),(R u63 Z1563 63),Z2679,(R Z4097 u121 121)⟩,⟨(R Z747 u143 143),Z1905,Z3081,(R Z747 u143 143)⟩,⟨(R u82 Z1009 82),(R u98 Z2145 98),Z3866,(R u82 Z1009 82)⟩⟩,⟨⟨Z335,(R u91 Z1370 91),(R u63 Z2399 63),Z4009⟩,⟨Z551,(R u34 (R u1 Z1668 1) 34),Z2757,Z4120⟩,⟨Z784,(R Z1983 u167 167),(R (R Z3201 u61 61) u190 190),Z784⟩,⟨(R u82 Z1113 82),(R Z2195 u171 171),(R Z3915 u121 121),(R u82 Z1113 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
