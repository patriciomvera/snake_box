import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s2577932 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 15704809578) (lf 155655) (lf 155655)) (lf 1450033) (lf 53331750412305) (lf 508967238281003088)) (node (node (lf 100615985504407) (lf 13825065027) (lf 100615985504407) (lf 100615985504407)) (lf 101717107957911) (lf 118211661586583) (lf 16712016057)) (node (node (lf 53328528793629) (lf 128658296356966) (lf 53328528793629) (lf 53328528793629)) (lf 68723839311901) (lf 123709890977997) (lf 3277117)) (node (lf 1035923583082487970) (lf 1035945575462789314) (lf 1044962122311188646) (lf 128653061865496))) (node (node (node (lf 5033385995) (lf 15369355310) (lf 5033385995) (lf 5033385995)) (lf 106114751783081) (lf 132505178579089) (lf 4501537042520553046066)) (node (node (lf 7969714099905612644488) (lf 117661569302606) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 66524279136297) (lf 66526963769417) (lf 563017031416119388)) (node (lf 53330676293649) (lf 4228341815) (lf 6376087631) (lf 3211625)) (node (lf 15637749897) (lf 15638012041) (lf 136904835915945) (lf 15369207836))) (node (node (node (lf 95668115996815) (lf 126456051843126) (lf 95668115996815) (lf 95668115996815)) (lf 92487031301390908245950482) (lf 1089988771796639938) (lf 136905641320661)) (node (node (lf 120409073901723) (lf 128657222615126) (lf 120409073901723) (lf 120409073901723)) (lf 136901614297241) (lf 9150593986187843240136) (lf 2040049)) (node (lf 106113677861009) (lf 12953526449) (lf 15101304993) (lf 86871082516496)) (node (lf 1417261) (lf 7315529805) (lf 68727060930667) (lf 117658348077086))) (node (node (node (lf 3422773267) (lf 133053390143546) (lf 3422773267) (lf 3422773267)) (lf 12416622771) (lf 16443482325) (lf 2039929)) (node (node (lf 8117414157133615939724) (lf 131956428636256) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 103916399583387) (lf 990912328639266970) (lf 3195173)) (node (lf 1482915) (lf 1745091) (lf 1876195) (lf 136349106503696)) (node (lf 1433647) (lf 4058707078566841499662) (lf 7584211023) (lf 12885426211)))) (node (node (node (node (lf 1589410) (lf 16241680498) (lf 1589410) (lf 1589410)) (lf 35737416622097) (lf 62128917192721) (lf 16175177961)) (node (node (lf 100066162573463) (lf 14631329882) (lf 100066162573463) (lf 100066162573463)) (lf 101167352135846) (lf 118761685827734) (lf 8389615723)) (node (node (lf 35736342749201) (lf 15436054630) (lf 35736342749201) (lf 35736342749201)) (lf 106115557187741) (lf 123709890928797) (lf 3227973)) (node (lf 3825541159) (lf 5973352521) (lf 66528037642343) (lf 10201563160))) (node (node (node (lf 112161730035853) (lf 136351119769646) (lf 112161730035853) (lf 112161730035853)) (lf 132504104607919) (lf 8855378520966094717072) (lf 133605898215603)) (node (node (lf 7969822190145161560200) (lf 15369617486) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 35737953443865) (lf 136903762043093) (lf 563013732344234044)) (node (lf 123705863954589) (lf 4228309023) (lf 6375989279) (lf 3309933)) (node (lf 58827831877675) (lf 120410416455883) (lf 1925227) (lf 133051376877596))) (node (node (node (lf 1187857) (lf 136351656640566) (lf 1187857) (lf 1187857)) (lf 133603213615283) (lf 6241853525) (lf 1117027413064843444)) (node (node (lf 119859250970779) (lf 14362312790) (lf 119859250970779) (lf 119859250970779)) (lf 136902151184537) (lf 67626206978131) (lf 1974465)) (node (lf 319523) (lf 1597507) (lf 1859683) (lf 102264245534736)) (node (lf 3288702989) (lf 14832738507) (lf 68727060930605) (lf 15369224222))) (node (node (node (lf 10182981059645553156114) (lf 113262583201856) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 12685090997) (lf 65426915254355) (lf 66528440164409)) (node (node (lf 88521357615247) (lf 15435874405) (lf 88521357615247) (lf 88521357615247)) (lf 103366643761306) (lf 1810525) (lf 3326245)) (node (lf 1482925) (lf 1745101) (lf 1892455) (lf 10939990040)) (node (lf 4058562945784431853582) (lf 114912858300559) (lf 7449960495) (lf 1597603)))) (node (node (node (node (lf 4765048839) (lf 1335420) (lf 4765048839) (lf 4765048839)) (lf 62126769446957) (lf 114912858316945) (lf 16175145169)) (node (node (lf 1253401) (lf 15436636262) (lf 1253401) (lf 1253401)) (lf 100617260679318) (lf 66526426882133) (lf 8255332443)) (node (node (lf 35736342732825) (lf 15704490090) (lf 35736342732825) (lf 35736342732825)) (lf 106115557073053) (lf 1008927827197264028) (lf 3162439)) (node (lf 11879653543) (lf 14027399367) (lf 66528037642313) (lf 100066027552796))) (node (node (node (lf 43433863553039) (lf 12214362166) (lf 43433863553039) (lf 43433863553039)) (lf 106114751733905) (lf 63228026216531) (lf 133605831098546)) (node (node (lf 50031738724379) (lf 133054732320846) (lf 50031738724379) (lf 50031738724379)) (lf 106115288719541) (lf 123709622509721) (lf 1007679)) (node (lf 106113677910161) (lf 35738222010417) (lf 436900847076180048) (lf 3309941)) (node (lf 102816082665643) (lf 981897982156300482) (lf 4501501008774590709802) (lf 10940039198))) (node (node (node (lf 114908697043081) (lf 113262180548666) (lf 114908697043081) (lf 114908697043081)) (lf 1089973376486105250) (lf 6241820693) (lf 8121147447)) (node (node (lf 86322065875085) (lf 128657491050586) (lf 86322065875085) (lf 86322065875085)) (lf 1531963) (lf 4501428942933745877018) (lf 3187075)) (node (lf 1368227) (lf 811075) (lf 133606435250403) (lf 117657408552976)) (node (lf 11879686315) (lf 15906513101) (lf 110016824881924623227781164) (lf 133051511095326))) (node (node (node (lf 116560313417877) (lf 12885729344) (lf 116560313417877) (lf 116560313417877)) (lf 1499191) (lf 4353854988144777773126) (lf 66527500640313)) (node (node (lf 87971601793174) (lf 16107044965) (lf 87971601793174) (lf 87971601793174)) (lf 35738222026797) (lf 53332555816989) (lf 3162411)) (node (lf 56628540203047) (lf 56630687948871) (lf 4353927054535982596134) (lf 105563317338136)) (node (lf 97318524510351) (lf 936862535504150670) (lf 110620845065368920025317422) (lf 14362632278)))) (node (node (node (node (lf 109962438246537) (lf 13087653934) (lf 109962438246537) (lf 109962438246537)) (lf 91882494582086001678942224) (lf 132506252353743) (lf 67627817787443)) (node (node (lf 119309428007063) (lf 16241279043) (lf 119309428007063) (lf 119309428007063)) (lf 35737953558569) (lf 66526426882121) (lf 8255135803)) (node (node (lf 53330676293661) (lf 136355683172466) (lf 53330676293661) (lf 53330676293661)) (lf 4362592315) (lf 6510338135) (lf 3162451)) (node (lf 11879653513) (lf 14564335817) (lf 136905372803303) (lf 113260167282716))) (node (node (node (lf 96217938927759) (lf 119858981978166) (lf 96217938927759) (lf 96217938927759)) (lf 8855234388183685070992) (lf 133605092925651) (lf 68727597867093)) (node (node (lf 50031738740763) (lf 123159664394326) (lf 50031738740763) (lf 50031738740763)) (lf 106115288719513) (lf 123709622493337) (lf 909407)) (node (lf 106113677893785) (lf 292768064398032928) (lf 436899747296051232) (lf 3187075)) (node (lf 837765199746654370) (lf 1679437) (lf 1062978719843958954) (lf 105563719991326))) (node (node (node (lf 7674638256168252850312) (lf 12483076154) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 4094107701) (lf 16443416787) (lf 7986798679)) (node (node (lf 121508719763613) (lf 14630748250) (lf 121508719763613) (lf 121508719763613)) (lf 4501284810151336230938) (lf 121510733439131) (lf 3178773)) (node (lf 368681) (lf 1859779) (lf 827491) (lf 126453501706256)) (node (lf 12685025453) (lf 61028331806795) (lf 1067481769849749676) (lf 12214255651))) (node (node (node (lf 47830836387863) (lf 131954281152576) (lf 47830836387863) (lf 47830836387863)) (lf 4353710855362368126998) (lf 4353854987594686316566) (lf 545000433077911608)) (node (node (lf 1318945) (lf 16643981413) (lf 1318945) (lf 1318945)) (lf 68723570860077) (lf 68725987057741) (lf 3277107)) (node (lf 127005338443943) (lf 127008023060679) (lf 128108608413863) (lf 119856968712216)) (node (lf 96768768688294) (lf 1712209) (lf 62129856716849) (lf 1876131))))) (node (node (node (node (node (lf 286727) (lf 16107044899) (lf 286727) (lf 286727)) (lf 35737416622125) (lf 62127843434513) (lf 508967238281003056)) (node (node (lf 118208171548823) (lf 13826023502) (lf 118208171548823) (lf 118208171548823)) (lf 101717107859607) (lf 118761685926086) (lf 136904835801273)) (node (node (lf 18144022437905) (lf 131956831289446) (lf 18144022437905) (lf 18144022437905)) (lf 95509714816837451367415836) (lf 123709890977949) (lf 3350935)) (node (lf 1035927981128999074) (lf 1646665) (lf 127558852591782) (lf 131951596797976))) (node (node (node (lf 5033517067) (lf 126455514972206) (lf 5033517067) (lf 5033517067)) (lf 97318524493969) (lf 123709085524113) (lf 4501537042520552914994)) (node (node (lf 7969822190145161576596) (lf 119860592590926) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 66524279136281) (lf 53332287234073) (lf 563017031416119356)) (node (lf 88521357631641) (lf 4228341807) (lf 6376087583) (lf 3309929)) (node (lf 8560118009301034123400) (lf 1663051) (lf 9150666052579048063176) (lf 126454307012636))) (node (node (node (lf 113260302041231) (lf 128655075131446) (lf 113260302041231) (lf 113260302041231)) (lf 92487031319405306755432466) (lf 1089990970819895490) (lf 136905641320629)) (node (node (lf 102265185861787) (lf 131955757547606) (lf 102265185861787) (lf 102265185861787)) (lf 106115288703129) (lf 9150593986187708924056) (lf 2040033)) (node (lf 123705863905425) (lf 12953526433) (lf 15101272225) (lf 10939924496)) (node (lf 3288703019) (lf 5436448781) (lf 62129722712141) (lf 119857371365406))) (node (node (node (lf 5570453523) (lf 136351925076026) (lf 5570453523) (lf 5570453523)) (lf 12685058227) (lf 14832803989) (lf 66528440393785)) (node (node (lf 8117414157133615890572) (lf 133055940280416) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 102816351084699) (lf 120960977617050) (lf 3227941)) (node (lf 1417385) (lf 1679561) (lf 1908965) (lf 9664692240)) (node (lf 61026184060971) (lf 4058707078566841466894) (lf 7584210991) (lf 12886237248)))) (node (node (node (node (lf 2617319431) (lf 16643981347) (lf 2617319431) (lf 2617319431)) (lf 62126769446959) (lf 101553901283135817486237712) (lf 132507057856721)) (node (node (lf 117658348617879) (lf 15033983072) (lf 117658348617879) (lf 117658348617879)) (lf 101167352135830) (lf 118211594469526) (lf 8389615707)) (node (node (lf 53328528793617) (lf 131957099724906) (lf 53328528793617) (lf 53328528793617)) (lf 103916399665309) (lf 123709890863261) (lf 3260741)) (node (lf 3825606697) (lf 7047094345) (lf 62129454243913) (lf 86871887822876))) (node (node (node (lf 1171471) (lf 11677958190) (lf 1171471) (lf 1171471)) (lf 132503030849681) (lf 8855446076609772716176) (lf 134156727894226)) (node (node (lf 1269787) (lf 126457662455886) (lf 1269787) (lf 1269787)) (lf 66524816023593) (lf 119311441764505) (lf 1007735)) (node (lf 88521357598865) (lf 4228243487) (lf 1843297) (lf 3342701)) (node (lf 58827831894059) (lf 129206509478091) (lf 4501501009324950700106) (lf 136349911810076))) (node (node (node (lf 2951695242168969052172) (lf 12214829110) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 133603213631667) (lf 7852466261) (lf 8121147507)) (node (node (lf 1286173) (lf 123159932829786) (lf 1286173) (lf 1286173)) (lf 9150449853405433594024) (lf 51133398278171) (lf 1843393)) (node (lf 352291) (lf 581699) (lf 63229100089443) (lf 105562780467216)) (node (lf 7315267629) (lf 15906480331) (lf 68726792233005) (lf 126454441230366))) (node (node (node (lf 99516339658901) (lf 117660629778496) (lf 99516339658901) (lf 99516339658901)) (lf 16443187381) (lf 52232775721031) (lf 66528306077785)) (node (node (lf 88521357582479) (lf 15436914790) (lf 88521357582479) (lf 88521357582479)) (lf 102816283967642) (lf 53332555817045) (lf 3162407)) (node (lf 1876149) (lf 1026937276964864194) (lf 61029942616163) (lf 95667712540696)) (node (lf 4058562945784431820814) (lf 114912858267791) (lf 7449927759) (lf 13825064995)))) (node (node (node (node (lf 92919001391241) (lf 100067235512366) (lf 92919001391241) (lf 92919001391241)) (lf 35737416572945) (lf 123709085573321) (lf 16175145137)) (node (node (lf 3246879176145877778452) (lf 15704342595) (lf 3246879176145877778452) (lf 3246879176145877778452)) (lf 1515577) (lf 53332287348809) (lf 8255332411)) (node (node (lf 53328528777241) (lf 133057014022256) (lf 53328528777241) (lf 53328528777241)) (lf 864795044787683500) (lf 995415378645057692) (lf 3162443)) (node (lf 12416524455) (lf 14564270279) (lf 66528037642281) (lf 102265050841116))) (node (node (node (lf 43432789794827) (lf 13087719478) (lf 43432789794827) (lf 43432789794827)) (lf 132503030800529) (lf 63228026183699) (lf 2007157)) (node (node (lf 32437673615379) (lf 136353267253326) (lf 32437673615379) (lf 32437673615379)) (lf 101717107974297) (lf 136903762043081) (lf 974959)) (node (lf 123705863954577) (lf 292768064666533936) (lf 436900847076180000) (lf 3342709)) (node (lf 129204361732267) (lf 1053955576194228418) (lf 129207851638955) (lf 95668115193886))) (node (node (node (lf 7674566190327676371080) (lf 117660227125306) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 3825639475) (lf 7852433429) (lf 7986896999)) (node (node (lf 103914386186389) (lf 131956025983066) (lf 103914386186389) (lf 103914386186389)) (lf 33539064487979) (lf 4501428942933745811482) (lf 3285391)) (node (lf 1400995) (lf 1630403) (lf 8634112179769926238370) (lf 119856431841296)) (node (lf 12684992683) (lf 15906611405) (lf 132507057873069) (lf 136350046027806))) (node (node (node (lf 1237015) (lf 15369502784) (lf 1237015) (lf 1237015)) (lf 65424767508531) (lf 3468384250458863616022) (lf 545000433883349080)) (node (node (lf 87971601793166) (lf 16108003440) (lf 87971601793166) (lf 87971601793166)) (lf 35738222026781) (lf 68725718605853) (lf 3244331)) (node (lf 88859811084653856798556166) (lf 98531217821732469624815622) (lf 4353927054535982366758) (lf 13087473688)) (node (lf 97318524477583) (lf 114363102478478) (lf 1974385) (lf 14630469667)))) (node (node (node (node (lf 109962438312073) (lf 113261375242286) (lf 109962438312073) (lf 109962438312073)) (lf 106114751783085) (lf 123709085573265) (lf 64329148424243)) (node (node (lf 101715094446217) (lf 16241942642) (lf 101715094446217) (lf 101715094446217)) (lf 35737953558553) (lf 66526426882073) (lf 68727732084829)) (node (node (lf 35736342700049) (lf 16241361010) (lf 35736342700049) (lf 35736342700049)) (lf 4362592311) (lf 6510338127) (lf 3318163)) (node (lf 15637815465) (lf 15638077641) (lf 132506789404873) (lf 117658213859356))) (node (node (node (lf 113810124972175) (lf 123157516910646) (lf 113810124972175) (lf 113810124972175)) (lf 1466419) (lf 133605361361107) (lf 68727597867061)) (node (node (lf 102815008792731) (lf 14362124374) (lf 102815008792731) (lf 102815008792731)) (lf 136902151184567) (lf 136903762026649) (lf 909375)) (node (lf 123705863938201) (lf 12953559225) (lf 123709890961617) (lf 3219847)) (node (lf 1053937981860438178) (lf 5436448843) (lf 129758144315562) (lf 10603749406))) (node (node (node (lf 7674638256168252833928) (lf 126456320278586) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3825639445) (lf 14295916693) (lf 7986798647)) (node (node (lf 6936696433977169445004) (lf 15033213024) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 4501284810151336165402) (lf 121510733373595) (lf 3277077)) (node (lf 10773348927599370633250) (lf 11953940565911115726914) (lf 860261) (lf 128652524994576)) (node (lf 15906250925) (lf 61028331806791) (lf 1080994217999302828) (lf 12215148598))) (node (node (node (lf 47832447000599) (lf 133053792796736) (lf 47832447000599) (lf 47832447000599)) (lf 4353710855362368028694) (lf 119311441748167) (lf 16712114393)) (node (node (lf 18144022470681) (lf 16644874360) (lf 18144022470681) (lf 18144022470681)) (lf 68723570860061) (lf 53332555702301) (lf 3309875)) (node (lf 127005875314855) (lf 127008023109831) (lf 127008828350631) (lf 123155503644696)) (node (lf 96768768688270) (lf 53331750412365) (lf 62129722695761) (lf 15435874339))))) (node (node (node (node (node (lf 155659) (lf 16107462768) (lf 155659) (lf 155659)) (lf 35737416622121) (lf 62128917192781) (lf 508967238280806448)) (node (node (lf 118209782161559) (lf 14362894422) (lf 118209782161559) (lf 118209782161559)) (lf 100617327796375) (lf 972895731106496662) (lf 1121530463204868280)) (node (node (lf 35736342749209) (lf 133056342933606) (lf 35736342749209) (lf 35736342749209)) (lf 106115557187765) (lf 121510733455517) (lf 3178821)) (node (lf 1384489) (lf 5436416071) (lf 127008761233574) (lf 133051108442136))) (node (node (node (lf 95118293082253) (lf 128654538260526) (lf 95118293082253) (lf 95118293082253)) (lf 132503030849705) (lf 132505178546321) (lf 4501537041969656250418)) (node (node (lf 7969822186296669536392) (lf 123159127523406) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 35737953542169) (lf 66526963769369) (lf 563017031415988284)) (node (lf 88521357631633) (lf 4228341791) (lf 6376054863) (lf 3342697)) (node (lf 1400875) (lf 58829979639883) (lf 8855486620552901755048) (lf 128653330300956))) (node (node (node (lf 113261375783055) (lf 131953610063926) (lf 113261375783055) (lf 113261375783055)) (lf 102816619602099) (lf 1089990970954113218) (lf 134706483601589)) (node (node (lf 119857371906203) (lf 133055269191766) (lf 119857371906203) (lf 119857371906203)) (lf 106115288604825) (lf 1794139) (lf 2040001)) (node (lf 8265006124671490523280) (lf 12953460897) (lf 15101206689) (lf 95667175669776)) (node (lf 4094009387) (lf 7315628109) (lf 68726792478765) (lf 123155906297886))) (node (node (node (lf 3025491222364862709779) (lf 12483264570) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 12148170901) (lf 9003002018649834406036) (lf 66528440295513)) (node (node (lf 1302559) (lf 136354475212896) (lf 1302559) (lf 1302559)) (lf 103366643826858) (lf 120960977551514) (lf 3260709)) (node (lf 1482921) (lf 1745097) (lf 1941733) (lf 85772107743256)) (node (lf 61026184060967) (lf 4058707078016750108686) (lf 7449960551) (lf 1597475)))) (node (node (node (node (lf 2617368583) (lf 16644333688) (lf 2617368583) (lf 2617368583)) (lf 62125695688721) (lf 123709085573325) (lf 16175177937)) (node (node (lf 117659959230615) (lf 1876163) (lf 117659959230615) (lf 117659959230615)) (lf 828762948696850582) (lf 1777753) (lf 8389615675)) (node (node (lf 53330676293663) (lf 133056611369066) (lf 53330676293663) (lf 53330676293663)) (lf 103916399599773) (lf 1008927827197329612) (lf 3293509)) (node (lf 7046832169) (lf 7047159881) (lf 66527500755017) (lf 10940022812))) (node (node (node (lf 25840603766799) (lf 102266795671606) (lf 25840603766799) (lf 25840603766799)) (lf 106114751766673) (lf 1728595) (lf 134156727894194)) (node (node (lf 32437673631771) (lf 128656685744206) (lf 32437673631771) (lf 32437673631771)) (lf 66524816023577) (lf 123709622509769) (lf 1007727)) (node (lf 106113677910169) (lf 1581121) (lf 53332555800657) (lf 3244399)) (node (lf 90068884478223274941366282) (lf 129207314784459) (lf 4501501009324950700074) (lf 10469998620))) (node (node (node (lf 79724190736521) (lf 105565599039546) (lf 79724190736521) (lf 79724190736521)) (lf 837769598330101922) (lf 5973385237) (lf 8121147495)) (node (node (lf 3394471143134332141588) (lf 14630559834) (lf 3394471143134332141588) (lf 3394471143134332141588)) (lf 9150418326558640242840) (lf 67626206978123) (lf 136355549806784)) (node (lf 417827) (lf 614467) (lf 106993846205060452603936802) (lf 13087408144)) (node (lf 4094009357) (lf 13758980237) (lf 110016382146554406048989228) (lf 128653464518686))) (node (node (node (lf 117108525703317) (lf 119859653066816) (lf 117108525703317) (lf 117108525703317)) (lf 12685058197) (lf 65426915254343) (lf 66528306077753)) (node (node (lf 87421577519247) (lf 15704342629) (lf 87421577519247) (lf 87421577519247)) (lf 1548349) (lf 53332555817037) (lf 3211559)) (node (lf 1026919682631073954) (lf 1630279) (lf 65427989127207) (lf 100065759117336)) (node (lf 4058562945234340462606) (lf 113813078204559) (lf 7449927727) (lf 13825761358)))) (node (node (node (node (lf 110511187435657) (lf 102266258800686) (lf 110511187435657) (lf 110511187435657)) (lf 62126769446953) (lf 132505178595529) (lf 1085497268139327664)) (node (node (lf 3246879176145877778440) (lf 15705071722) (lf 3246879176145877778440) (lf 3246879176145877778440)) (lf 35737953558581) (lf 66526963769431) (lf 8255266907)) (node (node (lf 35736342732817) (lf 136355548954736) (lf 35736342732817) (lf 35736342732817)) (lf 851282596235411612) (lf 1008927826794610844) (lf 3244363)) (node (lf 15637749927) (lf 15638012103) (lf 108807456308923179341512744) (lf 105563585773596))) (node (node (node (lf 43432789794823) (lf 113261912113206) (lf 43432789794823) (lf 43432789794823)) (lf 132504104607889) (lf 102158438020455122562727954) (lf 68727597867123)) (node (node (lf 32437673615371) (lf 13825441870) (lf 32437673615371) (lf 32437673615371)) (lf 136901614297269) (lf 119311441666201) (lf 974943)) (node (lf 123708011454623) (lf 292768064666533920) (lf 436900847076114464) (lf 3252619)) (node (lf 129205167038635) (lf 1053962173263995074) (lf 129758144512202) (lf 100066161770526))) (node (node (node (lf 7674638247921714299016) (lf 119859250413626) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 4094074931) (lf 14564368595) (lf 7986896983)) (node (node (lf 103914386186381) (lf 133055537627226) (lf 103914386186381) (lf 103914386186381)) (lf 67624059232299) (lf 4501428942383386017818) (lf 3326211)) (node (lf 1466531) (lf 1663171) (lf 8929260084949279064226) (lf 123154966773776)) (node (lf 11611234445) (lf 8707854109071898132620) (lf 130307900154029) (lf 10604216350))) (node (node (node (lf 17044108140563) (lf 126456722931776) (lf 17044108140563) (lf 17044108140563)) (lf 65424767508519) (lf 4353854988144777773078) (lf 545000433883349048)) (node (node (lf 87971601760398) (lf 16241279077) (lf 87971601760398) (lf 87971601760398)) (lf 68723839311931) (lf 68725987057749) (lf 3211569)) (node (lf 88859811120682653817520134) (lf 118211393167559) (lf 4353927053985891008550) (lf 113259898847256)) (node (lf 96218744414351) (lf 114363102445710) (lf 62129856946257) (lf 14631067738)))) (node (node (node (node (lf 2885804043) (lf 117659421818926) (lf 2885804043) (lf 2885804043)) (lf 97318524526737) (lf 132505178595473) (lf 63228563054643)) (node (node (lf 119309428007061) (lf 16644595832) (lf 119309428007061) (lf 119309428007061)) (lf 66524816023607) (lf 66526963769429) (lf 68727731888189)) (node (node (lf 53328528744465) (lf 16644014200) (lf 53328528744465) (lf 53328528744465)) (lf 4362592303) (lf 6510338079) (lf 3162467)) (node (lf 12416524425) (lf 14027399305) (lf 132506789404841) (lf 119857237147676))) (node (node (node (lf 113811198713999) (lf 12214640694) (lf 113811198713999) (lf 113811198713999)) (lf 63225878470707) (lf 133605361377491) (lf 112434528969722038816768052)) (node (node (lf 120407194837147) (lf 15369683030) (lf 120407194837147) (lf 120407194837147)) (lf 101717107875993) (lf 123709622395033) (lf 778303)) (node (lf 106113677893777) (lf 12953559217) (lf 15101305049) (lf 83572547584016)) (node (lf 1053944578930204834) (lf 6241755211) (lf 129207784521898) (lf 13087522846))) (node (node (node (lf 3422724115) (lf 128655343566906) (lf 3422724115) (lf 3422724115)) (lf 7852204085) (lf 14832836821) (lf 7986667575)) (node (node (lf 8117288054694580748428) (lf 126458870415456) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 4501284809600976371738) (lf 120410684874907) (lf 3293461)) (node (lf 1384611) (lf 1646787) (lf 893029) (lf 131951059927056)) (node (lf 12684992653) (lf 61028197556295) (lf 7584211051) (lf 12482723875))) (node (node (node (lf 47830836371463) (lf 136352327729216) (lf 47830836371463) (lf 47830836371463)) (lf 4353710854812276670486) (lf 119311441748119) (lf 16712114361)) (node (node (lf 18144022470673) (lf 1015909) (lf 18144022470673) (lf 18144022470673)) (lf 68723839311925) (lf 68725987057693) (lf 3211577)) (node (lf 127005875364007) (lf 963883583378350274) (lf 127558852821190) (lf 15369175064)) (node (lf 96768768655502) (lf 53331750412361) (lf 62129722695729) (lf 15436374118))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 16241279011) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 62125695688745) (lf 62128917192777) (lf 508967238012370992)) (node (node (lf 118209782210711) (lf 14630469699) (lf 118209782210711) (lf 118209782210711)) (lf 828762948696850582) (lf 118761685926038) (lf 8389615731)) (node (node (lf 53328528793625) (lf 136354877866086) (lf 53328528793625) (lf 53328528793625)) (lf 106115557187757) (lf 121510733389981) (lf 3195205)) (node (lf 3288670247) (lf 5973286983) (lf 1908841) (lf 136349643374616))) (node (node (node (lf 112710479126669) (lf 131953073193006) (lf 112710479126669) (lf 112710479126669)) (lf 106114751783057) (lf 132506252353681) (lf 134706483585203)) (node (node (lf 7969822190145161576584) (lf 13825253454) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 66524816023605) (lf 123709622509781) (lf 563017030879117372)) (node (lf 106113677910173) (lf 4228309039) (lf 6376054815) (lf 3244397)) (node (lf 58827026571307) (lf 99740291179273090748661770) (lf 9150666052578913616040) (lf 131951865233436))) (node (node (node (lf 113261375897743) (lf 133053121708086) (lf 113261375897743) (lf 113261375897743)) (lf 133602945179827) (lf 6241820755) (lf 1103514964915290292)) (node (node (lf 119859250954395) (lf 136353804124246) (lf 119859250954395) (lf 119859250954395)) (lf 136902151184553) (lf 52233044189259) (lf 1974497)) (node (lf 1335331) (lf 869298094524989600) (lf 1013430876934635680) (lf 100065222246416)) (node (lf 4094042157) (lf 14027432139) (lf 68727060930637) (lf 10604027934))) (node (node (node (lf 29138736029715) (lf 13087801408) (lf 29138736029715) (lf 29138736029715)) (lf 16443154611) (lf 1761367) (lf 66528440295481)) (node (node (lf 88521357615255) (lf 15033401440) (lf 88521357615255) (lf 88521357615255)) (lf 103366643826842) (lf 120410617757850) (lf 3309861)) (node (lf 1876137) (lf 1876169) (lf 2007269) (lf 86871619387416)) (node (lf 4058562945784431853606) (lf 114912858300615) (lf 7449960527) (lf 1335363)))) (node (node (node (node (lf 2617434119) (lf 1015843) (lf 2617434119) (lf 2617434119)) (lf 35737416605713) (lf 132505178595533) (lf 16175177905)) (node (node (lf 117659959279767) (lf 15435874371) (lf 117659959279767) (lf 117659959279767)) (lf 101167352037526) (lf 53332287348821) (lf 8255332459)) (node (node (lf 18143888220177) (lf 136355146301546) (lf 18143888220177) (lf 18143888220177)) (lf 106115557138589) (lf 1008927827197329564) (lf 3342661)) (node (lf 7046897705) (lf 7047028745) (lf 66527500754985) (lf 95667980976156))) (node (node (node (lf 43432789811215) (lf 105565330604086) (lf 43432789811215) (lf 43432789811215)) (lf 132503030833297) (lf 63227757764691) (lf 134156727763122)) (node (node (lf 50029859676187) (lf 131955220676686) (lf 50029859676187) (lf 50029859676187)) (lf 94300641436780481642561560) (lf 136904298930391) (lf 1007711)) (node (lf 123705863954585) (lf 35738356260921) (lf 53332555800609) (lf 3285391)) (node (lf 90068884532266470469812234) (lf 129207314800843) (lf 4501501009324950503466) (lf 10603487262))) (node (node (node (lf 114908697059465) (lf 13087752250) (lf 114908697059465) (lf 114908697059465)) (lf 1089971177462849698) (lf 7852499029) (lf 8121147479)) (node (node (lf 3394471143134332141580) (lf 126458467762266) (lf 3394471143134332141580) (lf 3394471143134332141580)) (lf 9150449853405299277976) (lf 4501428942933745877066) (lf 3162371)) (node (lf 811043) (lf 680003) (lf 106994141352965631956762658) (lf 113259361976336)) (node (lf 7315365933) (lf 14832771277) (lf 110016824868412175078228012) (lf 131951999451166))) (node (node (node (lf 116560313385109) (lf 123158187999296) (lf 116560313385109) (lf 116560313385109)) (lf 16443220149) (lf 52232641470487) (lf 66528305946681)) (node (node (lf 720663361889681550) (lf 15705350250) (lf 720663361889681550) (lf 720663361889681550)) (lf 35738222026805) (lf 68725987057755) (lf 3309863)) (node (lf 1368103) (lf 47834058006599) (lf 4353927054535982596166) (lf 102264782405656)) (node (lf 97318524510375) (lf 114363102478534) (lf 7449731119) (lf 14362001443)))) (node (node (node (node (lf 109961364504713) (lf 105564793733166) (lf 109961364504713) (lf 109961364504713)) (lf 62126769446929) (lf 114912858284177) (lf 1990771)) (node (node (lf 101715094462613) (lf 16107724912) (lf 101715094462613) (lf 101715094462613)) (lf 31339772813337) (lf 53332287348761) (lf 8255266875)) (node (node (lf 53328528777233) (lf 16107143280) (lf 53328528777233) (lf 53328528777233)) (lf 864795044384964764) (lf 6510338139) (lf 3244369)) (node (lf 12416589993) (lf 13490512009) (lf 108807751456828358694338600) (lf 13087506460))) (node (node (node (lf 43433863667727) (lf 117659958689846) (lf 43433863667727) (lf 43433863667727)) (lf 8855301943827497320616) (lf 120410953392339) (lf 66528306159669)) (node (node (lf 50029859659787) (lf 119861129461846) (lf 50029859659787) (lf 50029859659787)) (lf 106115288719529) (lf 136903762043033) (lf 974911)) (node (lf 88521223381137) (lf 292768064666468384) (lf 436900846807679008) (lf 3342711)) (node (lf 129205167055019) (lf 1053962173398212802) (lf 129758144512170) (lf 102265185058846))) (node (node (node (lf 7674638256168252850316) (lf 123157785346106) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 7852171315) (lf 14832804051) (lf 7986896951)) (node (node (lf 121508719730843) (lf 136354072559706) (lf 121508719730843) (lf 121508719730843)) (lf 4501284810151336230954) (lf 121510733439179) (lf 3350935)) (node (lf 1859747) (lf 1728707) (lf 8929278099347788546210) (lf 15369109520)) (node (lf 15906218155) (lf 1695823) (lf 1080994218402152620) (lf 11678277678))) (node (node (node (lf 30238650343447) (lf 128655746220096) (lf 30238650343447) (lf 30238650343447)) (lf 4353710855362368127014) (lf 4353854988144777674774) (lf 545000433883217976)) (node (node (lf 87421510402190) (lf 16242221170) (lf 87421510402190) (lf 87421510402190)) (lf 68723570860085) (lf 53332555767837) (lf 3162419)) (node (lf 100617059377319) (lf 127007486189767) (lf 128108608643271) (lf 117657945423896)) (node (lf 792729753094504590) (lf 113813011087502) (lf 62129856946225) (lf 15033720928)))) (node (node (node (node (lf 2885902347) (lf 123156980039726) (lf 2885902347) (lf 2885902347)) (lf 132503030849709) (lf 123709085556881) (lf 4501537042520553046098)) (node (node (lf 119309428072601) (lf 1597564) (lf 119309428072601) (lf 119309428072601)) (lf 31339772715033) (lf 53332287332377) (lf 68727329366109)) (node (lf 53330676293657) (lf 4362592287) (lf 6376087639) (lf 3342691)) (node (lf 15637881001) (lf 15638143177) (lf 136904835915977) (lf 123155772080156))) (node (node (node (lf 113811198828687) (lf 15369420854) (lf 113811198828687) (lf 113811198828687)) (lf 63225878437907) (lf 981902380739748034) (lf 112434676543674628493180980)) (node (node (lf 120409073885339) (lf 126458199326806) (lf 120409073885339) (lf 120409073885339)) (lf 136901614297257) (lf 136904298930329) (lf 549504033107984446)) (node (lf 123705863938193) (lf 12953559201) (lf 15101305041) (lf 85771570872336)) (node (lf 1053944579064422562) (lf 6241787981) (lf 1941613) (lf 113260301500446))) (node (node (node (lf 5570224147) (lf 131953878499386) (lf 5570224147) (lf 5570224147)) (lf 7852236853) (lf 16443449557) (lf 113038991888536552793096246)) (node (node (lf 8117414157133615939732) (lf 128657893703776) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 103916399648923) (lf 120960977617098) (lf 3178789)) (node (lf 1417379) (lf 1679555) (lf 958565) (lf 133050571571216)) (node (lf 15906349229) (lf 4058707078566841499718) (lf 7584211047) (lf 12483584058))) (node (node (node (lf 47832447049751) (lf 12885917760) (lf 47832447049751) (lf 47832447049751)) (lf 101717107957927) (lf 119311441649815) (lf 16712016089)) (node (node (lf 35736342749213) (lf 1876092) (lf 35736342749213) (lf 35736342749213)) (lf 68723839311917) (lf 123709890978005) (lf 3277113)) (node (lf 819750800968704162) (lf 1035941177416278210) (lf 127558852821158) (lf 126454038577176)) (node (lf 96218677297294) (lf 62128917192783) (lf 62129454063665) (lf 15704342563))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x205a48fc43d0905 0x1d2a490c20d042e 0x248e49087450416 0xffc2f0851b07bd) (w 0x177c2f088aa924b 0x208c01e8758924f 0xdaa494c5df0bc6 0xe441f9492b8732)) (q (w 0x19342b7492d87ee 0x240c2f18822925f 0x177c2f688269047 0xb40f448239046) (w 0x24ce10483389263 0x239249ac1710ae9 0x1dfa49bc8dd0b12 0x12943c14939894a))) (q (q (w 0xfca49dc91511c2 0x237249ec03d0822 0xce249cc9071272 0x2ac173493f842e) (w 0x250e14e86749283 0x130a4a2c0b910ad 0x15442be49478732 0x252e25a836a9293)) (q (w 0x25362c4864d0ce5 0x253e18e831b1025 0x14da4a8c2ad0671 0x255608689538a3a) (w 0x1d624abc6990d7d 0x1afa4acc9030812 0xa7413b495b8bbe 0xebc26f495d8636)))) (q (q (q (w 0x25860ca85a692bf 0xfd44b1c3c71255 0x104420b836a92cb 0x1c2439a872692cf) (w 0x7fa2e7c35b0b9e 0x5c40f34969836e 0x25b6105833892d7 0x25be19a82f30f39)) (q (w 0x14da4b8c5870ce5 0x205a4b9c409023a 0xca43dc49758646 0x1a5c42a4977905e) (w 0xc6c41649798d2a 0x193c45f497b8632 0x1794481497d8c9a 0x1964463497f8bba))) (q (q (w 0x21224bec97d120e 0x20da4c0c64f0cba 0x26064c088c70ca2 0x21024b2c96507ed) (w 0x241a4c1c64d0ca2 0x260e4c188490cb6 0x1d524c2c1ab03d1 0x20524c3c10d0212)) (q (w 0x14da4c4c31d0632 0x19c4303498b892a 0x22338c3390a6e 0x4cc07a498d82aa) (w 0x1bde39c86f6931f 0x9060ad82410dbe 0x18aa4c8c08701ed 0x264e21c848708be))))) (q (q (q (q (w 0x19224cac2f50665 0x82c0f3499784d6 0x81c2c986029333 0xe441cc8488840f) (w 0x266e2c485728b27 0x25024cec5890cf1 0x984126494185da 0x43417a8334933f)) (q (w 0x268e09a80f49343 0xcda4d2c17d0afd 0x20c07a49a7863e 0x26ae04180f09353) (w 0x224d6c03f01e5 0x224d7c8850fe2 0x223edc8330fb6 0xcda4d8c811113e))) (q (q (w 0x147429a49b38632 0x26de28f87c2936b 0x21924dcc3210f6d 0x224ddc8550d16) (w 0x223efc84f0fbe 0x2fc3fac8890fea 0x1f8c00449bd8fbe 0x222c00447e390ce)) (q (w 0x1b5c38749bf8fee 0xdaa4e0c6e906b6 0xdec1f749c38826 0x270e28089c2938b) (w 0x26ba4a5c4ab1295 0x20c4e3c9bf0a32 0x272e09680f11393 0x23224e6c40d06d5)))) (q (q (q (w 0x22824e7c7d50a4e 0x1f024e8c7bf0a4e 0x27464e885290a4a 0xdac3fcc7f90011) (w 0x275629289ae93a7 0x275e1aa835709bd 0x24724ecc23b05b1 0x20d24edc8c90c9e)) (q (w 0x1ee24eec8b30ca2 0x20ba4efc319064a 0x212a4f0c86b0cba 0x5f414849e38cba) (w 0x20dc24a884893cb 0xa7447249e79076 0x1b824f4c83b10de 0x1bf60ad86fd0e76))) (q (q (w 0x27ae45c864f11c9 0x2044415821b02d9 0x1a1c35249ed91fe 0x90c36986f893df) (w 0x88441546d38dca 0x1fc40b646f993da 0x1c141ad47f1917a 0x23fc408816c8e0b)) (q (w 0x214c32788629023 0x1f0432787d293db 0x12c425f898093e3 0x1ed432887d2897f) (w 0x1f3c2f087be93e7 0x21e42f0886893eb 0x56c36b86e893ef 0xd6c12d870f0daf)))))) (q (q (q (q (q (w 0x1ba618d87b484b7 0x27e64df85170fe9 0x27ee0a881550521 0x122a4fec0c10fe9) (w 0x205a4ffc35306ae 0xc6c3ed4a01864e 0x16ea502c7e31407 0xc6c41d4a07836e)) (q (w 0x192c43d4a0990de 0x194443e4a0b90fa 0x19444724a0d905e 0x15442db4a0f9076) (w 0x284e21884d09423 0x22f250ac3530701 0x23423e4c7c90a4e 0x25e64bc885d0d32))) (q (q (w 0x285e44885df112d 0x28663d983251029 0x286419583230f6d 0x34e06980709433) (w 0x22da4dbc9b70f81 0x26de4db85270a46 0x286e3e785dd0f99 0x221250ec17d0b05)) (q (w 0x7fa50fc7bd0a4e 0x179c3e64a2182fa 0xbcc3d64a238f7e 0x1a1c35f4a2585ea) (w 0x1e3c180882a944f 0x28ae2f788689453 0xd642c24817902e 0x149c4634a2d86a6)))) (q (q (q (w 0xc7c19c4a2f8fa6 0x1f5c40c80089463 0x27ee4fd80088faf 0x1fb40044a3393fe) (w 0x152c3e647ed9106 0x152c46f4a358fa2 0x28e61328070946f 0x1fde3fb851d0f61)) (q (w 0x28ee2b085670c55 0x60251ec32b03d5 0x177c485418182a2 0x194c4624a3f8bca) (w 0x9141724a418cb2 0x17a44134a43860a 0x17744124a459216 0x20a2412ca450bc6))) (q (q (w 0x237a40ec81d092a 0x232a522c81f0bd2 0x291e3cf88e709e6 0x29262b283d10bb5) (w 0x9ea525c6350ced 0xc0419a4a4d80f6 0xbec0d582da949f 0x294e35e893294a3)) (q (w 0x16b252ac23d05b1 0x48c0784a578b82 0x121252dc08314b3 0x233a242c35306ae) (w 0x187a52ec83902e2 0x129433b4a5f885a 0x298e2e086a094c3 0x1762532c3f907e9))))) (q (q (q (q (w 0x9a417345d98aca 0x6ac0f64a6784c2 0x19d2534c6bd0d72 0x18d43e94a6b8b0e) (w 0x188c237827894db 0x21da237c6bd0d5e 0x1f52537c90f053a 0xbec4f74a6d94da)) (q (w 0x1b44367800694e3 0x1b461518a608d9f 0x1a9a530c6350d49 0x18d43114a738b82) (w 0x29de151827a94eb 0x1e1a53cc1d10379 0x20a253dc29b053a 0xdaa53ec8630356))) (q (q (w 0x5c40f64a7f882a 0x2a0e27486a09503 0x1a92542c5bf0d4d 0x1552543c4fd05f6) (w 0x11ba2aac1570ac2 0xa7419c446f8c6a 0x1af417983349513 0x2a360db81fa9517)) (q (w 0x181a547c23d04ed 0x1ee2548c5890812 0xa7444e4a93853a 0x8f43124a9590ce) (w 0x2a662df8604952f 0x244df851d0f79 0x5c40f547f78fee 0x2a7603b82789537)))) (q (q (q (w 0x5c45344a9f8546 0x74c0ec81fa94d3 0x2a8e0c881fa9543 0x2a964df851b0fd9) (w 0x14e252fca5f09c5 0xd5c27345398812 0x1ce438c4aa786aa 0x1c4e39c87128e33)) (q (w 0x22554c6351169 0x13fc4e14aab913a 0x2ab601f87d69387 0x19e2557c3af09cd) (w 0x1af449f4ab18b0e 0x209c104875c927f 0x2672559c1e10416 0x18cc33a4ab58d6a))) (q (q (w 0x15162a283f4956f 0x122255cc2a310f9 0x2af62568abb86ea 0x181255fc43d09cd) (w 0x150c0784ac18b82 0x6040c9828a8a87 0x2b161bd83f69587 0xdaa563c50109c9)) (q (w 0xbec3ca4ac98a02 0x2b362c486749597 0xfba567c45d06d5 0xe4c2434ad186ea) (w 0x129c256836a95a7 0x1af435a8a7695ab 0x2b5e31a861e94ef 0x1a8256cc3c909c5))))))) (q (q (q (q (q (q (w 0x13fc5644adb8b7e 0x2b7e31a867495bb 0x3ca570c1710ae1 0x8f43114ae38a82) (w 0x2b9e1f3848295cb 0x29da574c5890c05 0x1b0c4374a7782e2 0x2bb635786a695d7)) (q (w 0xfda4e6c4131399 0x2bbe1a984e701da 0xfc620d803b07e1 0xfba578c03f07ed) (w 0x6540bf4af38832 0x2ad44488a2d0afa 0x20cc3b9889d0546 0x21c041848d095e))) (q (q (w 0xd4c3f489ff0906 0x2bc4579889706b2 0xd4c444851f110a 0x1fd428f89ae956b) (w 0x2bde561829095eb 0x1da63b987690011 0x2ad61aa83571569 0x192257cc58915c1)) (q (w 0x1ad457c426f84de 0x5740044af98d72 0x1fd429087ec82bb 0x2bf6125829095f7) (w 0x22f645e85251151 0xbaa4eac9d50fd9 0x27040ad4aff8496 0x221429288829383)))) (q (q (q (w 0x1d44292874e9603 0x230c29288ae9607 0x2c1e35e8338960b 0xd541ab8aef1569) (w 0x1ad435e827c956b 0x13cc3534aef82e2 0x154e2b085529613 0x143e28783690a21)) (q (w 0x121a288c4090a6d 0x11843154b0b887a 0x2c3e21d84e3161b 0x138a588c3af07dd) (w 0x125c2994b138a06 0x2b4c2454b158d5e 0x1b4e369815a95a7 0x2c5e35786ab08e9))) (q (q (w 0x1b4256ccad909cd 0x92c31846d18ca2 0xc9417a82d89633 0x2c7632586be9637) (w 0xf8258fc3b309bd 0x16aa590c5e107fe 0x2c8e34485dd0b82 0x134a1cbc3970035)) (q (w 0x12e41b54b258172 0x2bc26944b9897a 0x16c225ec695074a 0x100429b4b27874a) (w 0x162425286789653 0x1e424b84769657 0x2cbe00d805a965b 0x134a598c37b0915))))) (q (q (q (q (w 0x7fa599c68b09de 0x1b2c18b4aa39546 0x2cde2f786be966b 0x201644b88050011) (w 0x67400c4b398bc6 0x2cee32686be833b 0xec59ec12b01e9 0x2d06125862c967f)) (q (w 0x2d0e2c584070c01 0x4945a2c0bb01e5 0xffc3004b478076 0xbc20083e09693) (w 0x2d3603f84769697 0x15fa5a7c4f10a65 0x14da5a8c17b0b3a 0x12942994b5387fa))) (q (q (w 0x2d5e277853296ab 0x1a825acc37108ed 0x13f42994b5b89de 0xd6a5afc10116bb) (w 0x1a3435f470f8e1e 0x2d8e194881296c3 0x2a72497c589125d 0x1a2c35f4a9d8652)) (q (w 0x2d9e08f853296cb 0xcd258dc0b91635 0xdfc2414b69821a 0x2db631986a096d7) (w 0x18121c0c38107dd 0x12342994b6f87fe 0x2dce0c0828896e3 0x13425bac07908ed)))) (q (q (q (w 0x145c2674b778172 0x1c3438d873096f3 0x14c25bdc35b0c7e 0x5ec2bf4b7d87fe) (w 0x1c26384835a96ff 0x16125c0c37d0af9 0x2de24b0c57d12c2 0x2de61d1868b09de)) (q (w 0xb725c1c4ef0a69 0x208c35f4b858172 0x16960ca85a4970f 0x2e2632182470c5d) (w 0x120c24580850985 0x1c36386835a9717 0x2e3634585230d7d 0x18ac31882670c91))) (q (q (w 0x2c9634c8b24971f 0x2e4634c80b109a5 0x2daa232c06d08c9 0x4445454b93894e) (w 0x2e5e1d885b4972b 0xb9a3d9cb630f65 0xdec2414b638612 0x24961b689249733)) (q (w 0xf8a5cdc2ad0669 0xa6c19c4b9d86da 0x15561ac8554973f 0x9422a9c1570aa5) (w 0x5440bf425182aa 0x10fe1ab843e82ff 0x155a323c5670c8d 0xd4c1be455782ae)))))) (q (q (q (q (q (w 0x93e0aa824e86fb 0x6e2221c3570885 0x54c0de41b982a6 0x6ee0a981ba837b) (w 0x11021d8c3550761 0xd5c222444186ae 0x60e0a88182888b 0x9321bfc35306fd)) (q (w 0x159c4cb424d82aa 0x19262b38648932f 0xed20dfc153037d 0xd541d943b586aa) (w 0xede1aa83b68767 0x258a494c929124d 0x158c2d1496386aa 0x169e2b185a68b47))) (q (q (w 0x175a2edc5650bb5 0x5544cf45d78aca 0x267e0a98a7882ab 0x6b2137c46104dd) (w 0x156c2ca41ad8296 0x18fe2af863e8b2b 0xe9a1b9c34b06e5 0x52c0d743a7869a)) (q (w 0x165e2ad8596835f 0x90a31ec55f0c79 0x15742e84243829a 0x17362ae85cc8ba3) (w 0x5d221ac34f0869 0x5240b941758292 0x153e0a7854e82e7 0x2cca2a6c14f0a99)))) (q (q (q (w 0xc644ca4a798a2e 0x20364068aaa932b 0x11ba120c14d0481 0x1a34528446f8c9e) (w 0x268618f89a094a3 0x2a7a555c32104f9 0xca413c4a9f8652 0x2e8628c84769667)) (q (w 0x2ca25d1c68b099d 0x145c5ab4ba58a52 0x2cb628e8b2c974f 0x2d325d4c51709a1) (w 0x57c0044b4d8cba 0x2eae32e86be82bf 0x56a003c6d5000d 0x1b840ad46d58dbe))) (q (q (w 0x1b86371815a8dbf 0x56a371c6e502b5 0x1c1c1ad415b8dce 0xd6e385835a8dcb) (w 0x197a2f8c72d0be1 0x1ce438e465f8e6e 0x1c1e39c87108dcf 0x1bc2375c7390dd5)) (q (w 0x1cec36f46f18e72 0x1b9639d86e48dbf 0x1c22370c7350dc1 0x1cbc37147098e6a) (w 0xd6e397835a8dc7 0x1c3236ec71b0db9 0x1c0c003470b8e36 0x5460a88008800f))))) (q (q (q (q (w 0x220b0c1610011 0x51c004415782ae 0x54e0a98008828f 0x22381c7e70011) (w 0x1ff4004470d8f62 0x1c6e40480088e23 0x2238ec78d0011 0x1d0c004472d9002)) (q (w 0x5b63f4816c8013 0x15322a7c3510a9d 0x15642a7435186a2 0xd462ac83508a9b) (w 0x154a2a7c88d0ff1 0x15842ab455386b2 0x9be2b3826e8aaf 0x51a0abc35902ad))) (q (q (w 0xd2438141478fca 0x5b6446816c8693 0x1c42381c7bd0e19 0x226c38d470d9122) (w 0x1c6e3cb871c8e23 0x2238ec8950e59 0x178c10340098e9a 0x1cb6328895c840f)) (q (w 0x2c82397c32314a1 0x148c59247358a36 0x1ce60858ba48e6f 0x2caa39dc5271699) (w 0x124438547438c9a 0xa040aa44918932 0x126634a86be82ab 0x27023c6c3a5099d)))) (q (q (q (w 0x6ea2c6c58d0b1e 0x163e17582e703a6 0x26ca3d8c94109a1 0xe9426a47e585ea) (w 0x1fa61d483808fcf 0x18c23fcc4571619 0x2cca3fec62d08b2 0xe94591480180fe)) (q (w 0x12662f384989013 0xfba446c5e70d7d 0xbfc36b495d876a 0x2c2617d8b0894a3) (w 0x1afa586c5491011 0x10b43174b218ca2 0x2cae1d183e0964b 0x187a5a6c3c709bd))) (q (q (w 0x152430f4ba58a96 0x2ebe1d28ba2975b 0x18025d8c0b109a1 0xc043524bb38bc2) (w 0x2ede0eb85da976b 0x2eee2da8bb98b7a 0x2c725dec64b1495 0x178435f4bbf8d22)) (q (w 0x2f0e156899c9783 0x73c2e6870b0e51 0x1b7c39085948e53 0x2f1e31a894c978b) (w 0x24fa5e4c12f1351 0xe941ef4bcb855a 0x13cc53843df8bce 0x17242e389c094e3)))))))) (q (q (q (q (q (q (q (w 0x17261d78bba8b8f 0x38a5ddc42d090d 0x10b43c64bcd80de 0x2f460c78594979f) (w 0x133a5e9c083090d 0x1b5c3954bd5885a 0x2f5e22184828e57 0x15f22e6c7270b99)) (q (w 0x20c244472786f2 0x2f6e2a88b8e97b3 0x10d25eec5510b69 0x17e238847700be) (w 0x10d63398bd10ced 0x16aa5e8c81d0a6d 0x1c921dec3c5077a 0xde42414bdf8dae))) (q (q (w 0x2f8e31a8a6297c3 0x254a5f2c0130345 0x5ca5f3c3ff020e 0xe542bf46ef8dde) (w 0xffc29b4be98b0a 0x2fb6149833497d7 0x15445ee83c9172d 0xba4131824e972f)) (q (w 0x26341754bef85d6 0x2fce1b6857c97e3 0x2fd610a82ab1329 0x1a925fbc3a317a9) (w 0x8541994bf98cde 0x18ec31c85c70556 0x176a5fdc6a70d4a 0x2ff62de85b5036a)))) (q (q (q (w 0x2f5a58ec6871639 0x13925ebc36506f2 0x92c1444bff8766 0x300e36b87329803) (w 0xdaa602c4fd0a69 0x2eda603c5070a0a 0x2ede2da85bd07a6 0x6b637086f30359)) (q (w 0x14d2604c6530d7d 0x5fc2bf4c0b87fe 0xa3c1308250981b 0xac5ce4c0f8522) (w 0x258a5cec0f70912 0x12a41b5496388aa 0x17540dc44b38966 0x15f22eac5b50b7a))) (q (q (w 0x167c3934c118b3e 0x11741e7892a8e4f 0x304e22084de9257 0x120a60ac24f05c9) (w 0x2ac0784925924a 0x306605c8a78982f 0x2ece1ff85c11765 0xb9a60dc3cf06d5)) (q (w 0x15443934c1d8496 0x307e09280f28e4f 0x17245db83691825 0x30861bd857c9827) (w 0x257a238c43108e1 0x75c0dc4c2388aa 0x86436f86f4984b 0x1c1438983a68433))))) (q (q (q (q (w 0x102408b85348deb 0x1c4e1d78c12822f 0x308a609cc0709c9 0xddc1f74c2388ba) (w 0x30a631a89ee984f 0x30ae10882150dad 0x18d429885f50d41 0x30b612982408beb)) (q (w 0x30be38587310c79 0x30ba601cc030c79 0x18aa618c25f0896 0x30c43504c338c82) (w 0x11ec1f74c318d4e 0x30de1d583ee986b 0x2b4253fc40f14fd 0xe8c5d14ad1882a))) (q (q (w 0x30e61da89c49747 0x257261dc5bf0c29 0x98c1264c3d86ea 0x29961b68a64987f) (w 0x110a620c6350ce5 0xe7c4b04c4388aa 0xddc6084c458afa 0x311e1fc89529823)) (q (w 0x2f62624c43108e9 0x26341734bd99296 0x11c632a84709897 0x120a626c375123d) (w 0x13c42694c4f86ea 0x314e11e8aaa98a3 0x3d262ac4fd0d49 0x1adc5254c578102)))) (q (q (q (w 0x316e01d80f498b3 0x31761cf819b0b4d 0x171e31d86390b8d 0x210a62fc5190a65) (w 0x2e9c4254c618d2a 0x179c41a4c639072 0xdec4c14c659086 0x113412d4c679302)) (q (w 0x3340c581c90786 0x12c424440cd819e 0xf8c2368536819f 0x21220e4c5250d7e) (w 0x82c338425b855a 0x11360db82ea8787 0x16f2634c4a5174d 0xc044254c6b8aa2))) (q (q (w 0x31be252851098db 0x2b0262fc49718bd 0x146429b4ac18bba 0x1a344164c71892e) (w 0x29ce3448a7298e7 0x1a63ac20b066d 0xcd263bc0b3016a 0x1a9263cc2a705fa)) (q (w 0xbf419a825d84ba 0x80c10286d498f7 0x142c284836a98fb 0xbbc152833498ff) (w 0x80c102815a9903 0xeae1d5893c9907 0xbaa49ec0c109cd 0x1e42642c2e904c6)))))) (q (q (q (q (q (w 0x2112636c50b18da 0x11543154c878d8e 0x8ac0fd4c8988be 0x323610487e49917) (w 0x7fa644c5511911 0x902647caa30306 0x1174564406380c6 0x7f44cf81fe9923)) (q (w 0x324e11581fc933f 0x325605d812901e5 0xed264bc03f07e9 0xf2c1d84c99878e) (w 0x1afa64dc5bd0b6e 0x6641cb4c9d863e 0x2cba64fc05300ae 0x328602d81a10742))) (q (q (w 0x2ee2651c1950305 0x18b25dccbdd0aa2 0x1a82321c2490c86 0x1adc33b466b8cd6) (w 0x329e0bc81f8994b 0x134a624c6551891 0xddc1b54ca9874a 0x90c346863e9957)) (q (w 0x18fe12b86fb0e62 0x16b237dc6bd0669 0x10541f745ad8356 0x1cc659188e6882b) (w 0x32b635e829b0669 0x3046254caf85e6 0xcfe19f8c4a9963 0x139c27284571835)))) (q (q (q (w 0x60c0b181bc9837 0x932659c99f191e 0x32d6318862b04ce 0x2bc464ccc9907e9) (w 0x15d62a58574996f 0x258e1fa89630911 0x122c243839306fd 0x32ee21e86309973)) (q (w 0x10f431582670c61 0x32f41268630997b 0x85c3f2424d887a 0x14e62528538997f) (w 0xa3a660c0871465 0x21c4d74cc382fa 0x1af453d8334998b 0x332631a86d0998f))) (q (q (w 0x332e0a9815103fd 0x2bc61a9835515e1 0x2bc4666c03f1995 0x33463fb8aa5199f) (w 0x15f42c2819502fd 0x335608f8b9e99a7 0x234a66bc11f0ef1 0xdb42b94cd98d92)) (q (w 0x32be0888cae99b7 0x2c1a66ec11b127d 0x93a583c2090236 0x337e17482eb060a) (w 0x30962de8c250b69 0x33264d88cc91019 0x1c42670c7db0d8a 0x33960ab8ce3849a))))) (q (q (q (q (w 0x33841758ce7938e 0x1fdc4fc89bf01da 0x3b4553898d02a6 0x271a670c7f713f2) (w 0x1612674c7f7010e 0x294c0044ceb86f6 0x294e3fb803b155a 0x1f8c08f8ced8536)) (q (w 0x33a43ed89bf19c2 0x27243b44ce1954a 0x624e4c7f719c2 0x12dc24480a706ea) (w 0x294c149829d101a 0xec00489bf0242 0x1fdc4e389ff02ba 0x203431a8a8694a7))) (q (q (w 0x1b1467387df0e36 0x272c4d880c1017a 0x1abc3ed8a530fc6 0x1fdc55289bf13f2) (w 0x271c3b48a331392 0xb341a349cb9392 0x1b2436283150472 0x30405e8ced0fc6)) (q (w 0x5840788a330fb6 0x27fc08e815d02be 0x272c04889c70012 0x1fdc552803b1392) (w 0xb364df89f919a2 0xc5616680f50fed 0x120c38884b31991 0x3cc06084dd049a)))) (q (q (q (w 0x55c3ed83f70752 0x30462987de9393 0x5c438886b501e6 0xdec240870d0c62) (w 0x20c3b480731392 0x26340ab80870fb6 0xd541fb49c98fae 0x153c4e489cb86a6)) (q (w 0x294e1bc836a9393 0xc544e389c91549 0x26fc4fc8cd10fee 0xdec66942cd859a) (w 0x271e17d89b0862b 0xb624e4c3af0b79 0x8f435786bd138e 0x28cc3ed824d0e22))) (q (q (w 0x2f438d81570fbe 0x39c4fc80ab0182 0x21ba4e3c7f7059a 0x1bc436a4a878d8a) (w 0x32c36281448de3 0x1243fb8083059a 0x1f8c4908b9e828b 0x3e435e878f024e)) (q (w 0x332636287e29243 0x514490820d173e 0xb3407c8cd10d7a 0x82c5cf41458fee) (w 0x1af436287e31243 0x28a46564ce181f2 0x1d1409881250fc6 0x3e4668814519c2))))))) (q (q (q (q (q (q (w 0x2bba0a2c7f7059a 0xbd43b782e70476 0x332435e8c7505da 0x3e466881450ed6) (w 0x1fdc0418073059a 0x20343fb89c701ee 0x29dc3b441459362 0x20c0398cd10fae)) (q (w 0x5143fb89c701ee 0x1fdc4e389910fb6 0x28a635e8920828b 0x15842b18c2111d5) (w 0xdec0ab8cd294ef 0x33444c8870d15df 0x5164e387f7028a 0xdec56289631661))) (q (q (w 0x33860b8857292c7 0x160a2b8c54b0ae1 0xbd46634ce786f6 0x1b243ef89b10fc6) (w 0x54c40282eb0d82 0x2a9c07b8083131a 0x5144fc89910fb6 0x1fdc16680f9138e)) (q (w 0x17042d74145954a 0x25c624689709323 0x7a24e3c3790911 0x272438e4ce98416) (w 0x1c343ef8a6919db 0x2ab43ed831505d6 0x28cc4c6815702a6 0x27fc074802b19a2)))) (q (q (q (w 0x51455282cd01d6 0x30f20a2c9f90fee 0x26ba166c3630b26 0x14e20a2c519028a) (w 0x5144df451989fa 0x11be11e846e828b 0xa2229cc5d50b91 0x115c22045d5931a)) (q (w 0x27e60b888dc8fef 0x1fd2534c5990afd 0x15140a24aa58a3e 0x1abc35a8ba48a8b) (w 0x30f63638144974b 0x2652668c115197d 0x1af45274cef853a 0x254635e895099e3))) (q (q (w 0x33ce2db83cb0b79 0x33d601880370e81 0x33d43df802d0e9d 0x253c500882e99eb) (w 0x234c5d388e0929f 0xc9c3da4a01922e 0x2e9c4364cf78656 0x27e64fc883a99f3)) (q (w 0x21bc3dc810b0e95 0xeb61d68ac699f7 0x2d22563c0bb01e1 0x2b43d34b498bc2) (w 0x16da67ec85f0f9e 0x197445b45d38ba6 0xdc3dc4cff9072 0x1ac46284d0190d2))))) (q (q (q (q (w 0x3041754c518d7a 0x1f6c19087de9a07 0x26e64dc87b49a0b 0x7e2538c63514e1) (w 0x34260a98d0782a2 0xb840fd4d0b82da 0x343e2188ba89a1b 0x34460a9898d05c9)) (q (w 0x1eca628c3a518a1 0x2e3c12747b399ee 0x6c41ab836105ca 0x153c0ab8d0b1a22) (w 0xc9c19087df0fae 0xca43ed4cf78fb6 0xd0419d8cf69a27 0xae416182c9058a))) (q (q (w 0x25dc18f86e899ef 0x25de21886228dd3 0x136468ac4570885 0x345e2018ac089b3) (w 0xc0468cc4f314e5 0x33de67b87e29a37 0x265a68ec703063e 0x1f8a68fc62d0ffa)) (q (w 0x30a2690c703063e 0x13bc5394d2389fa 0x349e0c181f89a4b 0x21ba56fc58915bd) (w 0x10c430f4d298d8e 0x34b620085349a57 0xdf24bac9751099 0xe9453c4d2f97d2)))) (q (q (q (w 0x34ce2a885849a63 0x34d643a837110d5 0xb9269bc5510afd 0xdb42c2426984d2) (w 0x262e200898a9a73 0x10fa687c6b11a1d 0x2a841744d3b88ae 0x262c4df4d3d8362)) (q (w 0x28cc07c812f135e 0x1fb4406800901e2 0x1af407b8039155a 0xb0467b831d1a3a) (w 0x2e7435e8bd09317 0x100407c86bd0d76 0x2ab440d812f103e 0x27c078812b0e8a))) (q (q (w 0xc7468e82c101e2 0x347407b898b19ee 0x27e67b831b0fb6 0x347404f80810fb5) (w 0x9a204fccf70636 0x280c67b426984c2 0x100420488ae9037 0x13bc27887ac9317)) (q (w 0x1f7c62889fc9407 0x2ac38e87ed0e36 0x2f4609780f4973b 0x217c42d8a910e91) (w 0xb9418c86bb10c6 0x9fc0be8bd1137e 0x2a84100821f043a 0xb0467b81fb03fe)))))) (q (q (q (q (q (w 0x2a4668e881b0102 0x226c2468bbd113d 0x6458c80710142 0xd741ab83610176) (w 0x55c0af880d0fbe 0xa4c548803901d2 0xacc04f8cf70632 0x206c04082bd0582)) (q (w 0xc743eb40719a3a 0x1c60388cf7013f 0xacc038816d13f5 0x347440d8081057a) (w 0x27ee0b6815280e3 0x2a4667b83190fbd 0x2a44550c1b10fad 0xacc67b831d13f6))) (q (q (w 0x1c6038881b057a 0x1de2548c9ff02a5 0x25d25dec8d7094a 0x100c1f149759312) (w 0x2ca635e8b289313 0x25ec4268321105d 0x33de19087da97a3 0x347642b84f10f25)) (q (w 0xc8469fccc10fb5 0x1b5c38f854c9a83 0x351636588569a87 0x120a6a0cd410fbd) (w 0xd8436586c50986 0x54c1ae835706a6 0x352601c80089a8f 0x352e2738ad90765)))) (q (q (q (w 0x35360608aa702a5 0x28126a7ca331409 0x351e0388cc11a8e 0x35466a3834103f5) (w 0x2e746a9c6cb137d 0x30405d8c9b1aab 0xfc0ab8d4705a2 0x2e3a6a8cd411aa2)) (q (w 0xd5c1b0816d058e 0xbac183898d049e 0x33046a88a6705d2 0x35046a381570a9e) (w 0xb1c6608a04858f 0x35062778ba8858f 0x1f8a6a3c0e905d1 0x13bc614409f813e))) (q (q (w 0xb1c660894e9aa3 0xc9c3ed4d578d8a 0xc9c41d4d598fae 0x13f45aa4d5b903e) (w 0x1e7427e88d896ab 0x2aa44584a039406 0x1d8c31a875e9553 0x31662528c589abb)) (q (w 0x35626afc48d0ced 0x209a6b0c2c71982 0x20a2413c845064e 0x1aec3034d638d8a) (w 0x1d1419387469acb 0x344e68987028e8b 0xd7c5788bfd1739 0x1b2c66589bf06aa))))) (q (q (q (q (w 0x3cc0ab82d10452 0x359c68683469acf 0x34366ac87e301e6 0x5b45f84d679036) (w 0x8840f882e9060a 0x2ff444a4d698436 0x574539835506be 0x26c44df8d0b09fa)) (q (w 0xbb41838305100a 0x35a41a386c90d96 0x314438e4d6b82ae 0x1b2c17089bf1936) (w 0x2ac3f68157068e 0x1c7468b89b09adb 0x8a40f888051936 0x3044fe8d6d0402))) (q (q (w 0x1c6c0ab87ed1ad6 0xfc40d8a051a92 0xc6c3b48d671ab2 0xd1a0f8cd130fb6) (w 0x2ec5028d690612 0x1da440d81f11ab2 0x359e19487029037 0x344a40dc81b1a25)) (q (w 0x7c60f8881b168a 0x3c240dcd69068d 0x206c6b08b45811a 0x2ec502830901e6) (w 0x206e0f880911ab2 0x26fa6b4c1b71935 0x26c4402880d0a32 0x43c36486c50d96)))) (q (q (q (w 0x7c46ac8d490e36 0x146650280f31036 0x16f26b5c31b0fc5 0x2ab46654d6d836e) (w 0x16f464d83551adf 0x326e0f081b702ae 0x1c72592c6331649 0x14640608d591936)) (q (w 0x2341638d0c9937 0x7c40488d5901da 0x146440d8a05065a 0x2bc4628888283e3) (w 0xb1e66589a31116 0xb44163803f1aa9 0x16a450280ab1ab2 0x1fd440d871b1936))) (q (q (w 0x7c60f885190182 0xb1e41c831b10d9 0x14663a3831b0e95 0x206e1b183650a25) (w 0x22d2501ca03148d 0x29cc4694a4794e6 0x2d5635e8b5498a3 0x121a0f8c1f11a25)) (q (w 0x108c1b54c9b8112 0x6cc2e94d0d883e 0x35562f186068ba7 0x2d9a5d8c6991761) (w 0x18926acc52b028a 0x10941b54d718862 0x15be329856e884b 0x67c6b9c39f0b4d))))))))) (q (q (q (q (q (q (q (q (w 0x103c61b46838d06 0xe7c1c98948881f 0x16862d0857e873f 0xa2a6bac5e30d7d) (w 0x7846694d779a3e 0x35ee1d783f29af3 0x35f620d803d07e5 0x35fe3db868d0fa9)) (q (w 0x1dba40ec81d103d 0x169a6c0c8630936 0x126c406439b8736 0x126c3bd4d838ed2) (w 0x125c4724d85892a 0x1dda6c2cd850f0e 0x94245cc8b9094a 0x10a2313c2670c4e))) (q (q (w 0x231a214c36506d2 0x244245ccd851172 0x189c1454d87874a 0x28cc4d74627890e) (w 0x362e12882889b13 0x1b2c3e984a50f89 0x36363dc87670d8a 0x363e3628cc11171)) (q (w 0x5f434283950b49 0x21c244828f0c4e 0x21f44358d570d82 0x1dc443784a5092e) (w 0xe562468d8f10e6 0x21f424d8cc110d5 0xe5436586c30ee2 0xc9418c82d11b1a)))) (q (q (q (w 0x12946b1439599ee 0x25d43b586cb103e 0xe5619182d1072a 0x204c3628cc11039) (w 0xd7400c45a592ea 0x29c07a803902a2 0x4b43f1462780e2 0x20414781770c4e)) (q (w 0x1c418c848d0fb6 0xc8c19083950b4a 0x1b2c3f1432185a2 0xc8618c83210b4b) (w 0x5bc0be899b0f95 0x214244828f06da 0x1f4c3e784950f82 0x1b2c36286c90f8a))) (q (q (w 0xc844dc87b91432 0xc64192839500e2 0xb4424686b70d76 0x66c0ca81fc8643) (w 0xd8c1da892c8337 0x189e10b8604872b 0x30405d8d691739 0x26fc0ab8af101ee)) (q (w 0x204e4d182d102a2 0x1f9a2bac3710ae9 0x22523f3c6bd0d62 0x226c21887e71ad2) (w 0x2bc444187db1632 0x55c4d7831b06ae 0x27f43f18d4f02a2 0x3dc40ec0ab0182))))) (q (q (q (q (w 0x2bc43f648139026 0x4843e2492d82a2 0x2d3a4c3c9870e82 0xffc41a49a38202) (w 0xf442dd49b9908a 0xbec05682d887a3 0x2d3e2f486be9433 0x32424c2c5e91309)) (q (w 0xd642ab4b9d895a 0x32461ab81508aaf 0x1f5a55acab50289 0xae43ed4d4f807a) (w 0x261e4c38cfa9aaf 0x18fa67dc03b0e05 0x147c62446198c32 0x12f629084bc8c7f))) (q (q (w 0x32025a1c5df1685 0x147464e4c818632 0x16b634b85ac993b 0x2e3a6c7c9d7163d) (w 0x1a345844b8f9476 0x36463478be29613 0x1bd2617c55f185d 0x2a9c60d434d869a)) (q (w 0x248618d89208deb 0x2d7260dc31d19d1 0xd8c3f44ce98232 0x364e28f84d48fd3) (w 0x171a6cac5170a69 0xc740f445c78aba 0x2e7e18d8b9e9b2f 0x16326ccc31916c1)))) (q (q (q (w 0x149c5ba458d8ab6 0x335618d8cd496eb 0x17d26cdc31d12d9 0x5b44c645f58d72) (w 0x11c628f84709b3b 0x16b228fc51b1815 0x146c5f545ad8bd2 0x2c9e2f38b269817)) (q (w 0x12625e0c51b1781 0x47c5cd44998a42 0x32de01f8cb69737 0xed25e1c64d1785) (w 0x4043d643b589b6 0x192431644db91ce 0xebc6be46498ffa 0x368636188629b3f))) (q (q (w 0x138a497c5df125d 0xdf44a44da389d2 0x328e2bc8ca29b4b 0x1d8a6d3c6bd16b9) (w 0x369a6d4c8b50802 0xac46854da78642 0xbec6144dab856e 0x36be1e383b09b5b)) (q (w 0x1f8a687c4ef1a1d 0xdfc2444db18632 0x36d63648db09b67 0x26226dbc6b118a9) (w 0xc64664498986e2 0xe561ca8a149b73 0xe8c6c94cb7996e 0x44c3ca4dbb87e6)))))) (q (q (q (q (q (w 0x15fc5f485a69b7b 0x7e451681529b7f 0x68c0e98d9c9b83 0x3ac2d18017068e) (w 0x1c0c1ae80390102 0xa3c1448247131a 0x1f2a00bc1f903fa 0x68e3e787d3133a)) (q (w 0x2034402899d0e19 0x36d419086b70b47 0xc9400b82931b72 0x36c46e08db91b6a) (w 0x1adc0d1401799ee 0x36e46da8321064a 0x1adc4ce41a38526 0x267638682930642))) (q (q (w 0x241c46389890ec1 0x1af435d899d1166 0x20146b0802b1b72 0x36d40d18039007e) (w 0xd1a0d1c1fd1b82 0x362c131870301d6 0x5c0d1828f0512 0x36c467b832505a2)) (q (w 0x2ca43b0401783fa 0x1adc5ac41a39166 0xf3401442638d7a 0x262619287028053) (w 0x267648485891239 0x13a450189d702a1 0x5c19086bd0a62 0x342a5accdb10d96)))) (q (q (q (w 0x26fa6e0c30f0622 0xd1c3658dc116b2 0x33dc00b81771b62 0x20343a1876896b3) (w 0x1c46a988050e1a 0x36e46da8b590526 0x33dc00b817d1b62 0x20141ff892c8e87)) (q (w 0x26243a186cb137e 0x1d0e00b8db11b6a 0x22944c4ccdb192d 0x24dc46e87550806) (w 0x5bc6dc86bb0d6e 0x4d467b801702fa 0xfe43a18db10262 0x1d3c2c48988926f))) (q (q (w 0x25641ff84090ec2 0x36d435d86b7126e 0x5c0be816f1b72 0x1d0c6d8813119ee) (w 0x24de6da880507f2 0x36c409a853711c1 0x1d0c07c83211b6a 0x5424c4c9370d7a)) (q (w 0x266a5acc01715e2 0x22941b886bb0d6e 0xc8435e853711ba 0x262449b80f902de) (w 0x5f46d88743026a 0x5e67b801716b2 0xc8400b81a311c9 0x4c409a80f91b72))))) (q (q (q (q (w 0x5e5ac87431b62 0x26bc0d1ccc51465 0x5e67b8017126f 0x36c24c4c6cb0f89) (w 0x3e46d3499b8d96 0x1d044b9876696b3 0x2d643c5813d0272 0x1af44cd87c50faa)) (q (w 0x1f3c3a18db10642 0x1f5c1928db5002e 0x20407840178646 0x1d0e5ef85968643) (w 0x3592191c3230fad 0x30a24b9c0170402 0x24b42ea499b89d2 0xd043a0874f15e2))) (q (q (w 0x5442ea4b59844e 0xc945ac87e297bf 0xc8c00b8cf70632 0x1fb25acc40907fe) (w 0xc8c0048403199e 0x336c11387e299b7 0xc6619180170632 0x263a66dc4311b25)) (q (w 0x26244ef498f8072 0xc661928b590632 0xc962db8cf30bb5 0x262648285891231) (w 0x25ca4efc16d1995 0x34bc2c249738632 0x34be362880c96b3 0x35964d78cc513fd)))) (q (q (q (w 0x1c326c9cd2f1b61 0x1aec3038da78b12 0x5f46c983190402 0xc6667b8323002e) (w 0x33de46286351191 0x25ce6c98da712e5 0xc644b981571b7d 0x364c3308db10442)) (q (w 0xc6619180170be6 0x5c6d882291009 0x7f200bc3190646 0xf2c2ec43198086) (w 0x1c4468789b08647 0xc1c1828d0a8797 0x25ce042828a8bb3 0x2b52687c24b1a3d))) (q (q (w 0x126c1314d938a16 0x23dc31a88fe84c7 0x18d43884db191f6 0x36726dac80d1362) (w 0x5b40a84245848a 0x116622c86469b73 0x244a323c54b0c49 0x1c026e1c9170c6a)) (q (w 0x29b43e846e38dc6 0x37160db8d068e03 0xd641aa835f17f9 0x372621e862a9b8f) (w 0x45a6e5c4fd0a3d 0xc0453941178d7a 0xba418682449b9b 0x92c1724dcf85d6))))))) (q (q (q (q (q (q (w 0x374e53686769ba3 0x122c4ff8393159d 0x76c2db4acf890e 0x5f41444dd5864a) (w 0x368e2168da29baf 0xa2c147817b0489 0x134459286a49bb3 0x376e3658144964b)) (q (w 0xe02653c221194d 0xe061d78b1106a6 0x1a926eec4950a65 0x6dc6534ddf8d16) (w 0x170431a86a2994f 0xa8e1518a4c9bc3 0x1752526c0871985 0x135c1f74de3833e))) (q (q (w 0x24b40fe44d78906 0x379e29f81449bcb 0x37a615d81570c91 0x37ae45581711069) (w 0x2b826f6c01705b5 0x2b862f4854b0cb6 0x37be2f685e91201 0x26126f8c0ad0f39)) (q (w 0xb451e4985802e 0x6ac05687a49be7 0x16ba6fac2d705b2 0x37de34b81ab0bd2) (w 0x37e645283a51195 0x20b26fdc69705b5 0x29526fec017064e 0x2e46f84a558d26)))) (q (q (q (w 0x37fe1d287369be3 0x3806349868f10b9 0x1dde03f80770eed 0x380e11e865704f1) (w 0x381600b8657151d 0x1e2a547c017151d 0x20da058c0b10172 0x1dde3bb876d00f2)) (q (w 0x1afa703c01703d1 0x2b3c2714e09828a 0x247a567c43d15b2 0x18ba705c3910732) (w 0x14a41f24e0d931a 0x384603f827a9c1f 0x239a709c01705b1 0x2d0270ac8df0d12))) (q (q (w 0x37a233ecd0f0cfa 0x5c41514e178562 0x386610089a68547 0x386e14d81050669) (w 0x229270ec5491a55 0xdc51e4e1f806e 0x9c2864e218bde 0x1afa06dc0df01b6)) (q (w 0x8245184e238bda 0x2b962188ae49c4b 0x384a713c32b0e05 0x13c00c4e29815a) (w 0x248c43c404f873a 0x17a4456439d9566 0x17042d649238bde 0x1dfc08287ca9c57))))) (q (q (q (q (w 0xb9413f81f89c5b 0xd5c1b08b8e9c5f 0x7c44284e3186b2 0x92c3174e33802e) (w 0x38de01c8c8a9c6b 0x38e61b885eb07c5 0x3ca71dc69909a5 0x13d43854e3d826a)) (q (w 0x294617e8a509c7f 0x151a720c0bb1895 0x6f2721c4e9091a 0x32446004e4583aa) (w 0x6ba724cb191c8f 0x13d4387401d803a 0x19f47234e4b89f2 0x19f45ef4e479632))) (q (q (w 0x39360be85d48cfb 0x760f3801d03d5 0x2d4a724cd0f1c91 0x13e471f4b538942) (w 0x18d431d8d429c7f 0x7a400681749a87 0x3c0b9400d83ce 0x15fc0cd8dbe801f)) (q (w 0x66e335853082e7 0x36fa335c2f90dad 0x378e4d2817d1bc6 0x32727c3a30e6d) (w 0x35ea006c6d50dd6 0xe40794e51807a 0x173e1e285ce9ca7 0x39562e086890d45)))) (q (q (q (w 0xcd272bc3a30e69 0x1aac35246638cc6 0xc2472046638cc6 0x204e0fa88129c83) (w 0x2d8205ac0b50d9d 0x5e42d04e59802e 0xbd400b83348b43 0x173637085cc9cb7)) (q (w 0x295e34685dd14ad 0xb6272ec0170d7d 0x1ff421f427384e6 0xa7472d42d98c62) (w 0x1fa620687e89cbf 0x2aae0b780731555 0x1cb217dc2fb1a31 0x5c50c4d1982de))) (q (q (w 0x14745c14a198d1a 0x2e0e2ef88be8a3b 0x1b524abc01712ad 0x179445f46d58dd6) (w 0x295600b8a548dd7 0x1812139c2730669 0x1a5c72e4e618bc2 0x399610587e49cc7)) (q (w 0x2fb617a801717d9 0xe946fb4e67821a 0x9d40f34e698b82 0x2a3a735c017132a) (w 0xb5a547c1e50d66 0x2cc05a4e6d802e 0x2d600b8b4e8167 0xd425a7c3f91581)))))) (q (q (q (q (q (w 0x34645f443518dce 0x137626e85bc8dcf 0x2c9268cc7770f81 0x39be34684ef0172) (w 0x354271dc3a51c75 0xbd46144d5185ea 0x2e44ec8e6e9ce3 0x16ea4ecc68d002e)) (q (w 0x10920edc1d103b6 0x18461644218842 0x18600b82db05ae 0x295a16bc02500ad) (w 0x192c46244258a96 0x2dfe0cf8b7e985b 0x147a2e8c72b0ba1 0x5c4ad472b89d2))) (q (q (w 0x18e129806292b7 0x365a737c1771b15 0x18d43d64e738062 0x28fc4804e758f52) (w 0xa7419a497f92fe 0x1a2434588d09cef 0x39ee67c887e9cf3 0x235273ec29d0f21)) (q (w 0x195448c4e7f8d0e 0x13bc46b4e818c9e 0x2e9c46b4e83923a 0x3a1e5d387f49d0b) (w 0x19da744ca030a65 0x74c18b4e8b9b6a 0x2d72746c2e705d6 0x1a1c31e4e8f892a)))) (q (q (q (w 0x1ccc1e086a70d52 0xa5464186d70e16 0x2c9231ec2030532 0x293c3d546a98d16) (w 0xd2c1a784788e67 0xd3e0fe87d68697 0x1342592c209134d 0xc0a748c53308d2)) (q (w 0x132458b43038dc6 0x13bc6ef44c98a66 0x2c5e71189088dc7 0x24326efc68b1cfd) (w 0x1e62711c6890d0e 0xdc449a4e7f8602 0x3a4e32e8800926b 0xdbe1b784931741))) (q (q (w 0x22ba5d0c5dd11a5 0x1d7274ac5e70bba 0x262e4c5874f07fe 0x377c46c86911235) (w 0x17bc2f688aa9bbf 0x45e27e81169d2f 0x210274cc6891095 0x228a74dc65d0cb2)) (q (w 0x14cc29b84ef0802 0x3a7e10e81fa9d3b 0x96e53d825b0ed9 0x2ae653d8ab90ee1) (w 0x119c3bb807b0ecd 0x88c0bb81fc9d43 0x3a9603f863e9d47 0x2a6a753cdef0d7d))))) (q (q (q (q (w 0xa744004a9b8bda 0x3aae1b684709d53 0x3a42756c29d12d9 0x2dba748c6bf0d56) (w 0x8247394b6f8416 0x17bc2f188ae9ce7 0x1d8414e87469d5f 0x3ace18e87e29d63)) (q (w 0x365275ac4990f99 0x13bc3a94d9589de 0x147c43c4eb78ec6 0x1e9c18089169d73) (w 0x36744fd82ea9d77 0x3afe24c87a49d7b 0x3b0644384991125 0x3a42761c3011851))) (q (q (w 0x26ca748c0b90d32 0x2e435682db03c6 0x3b163468b3685b7 0x25da670c37119c1) (w 0x384a4bbc6b30d5a 0x1a3446c4ec78476 0x3b2e0bd8d8a9d93 0x1a6435f82f505b5)) (q (w 0x157c2ad867285b7 0x1e4432887aa9d9b 0x22dc03f88389d9f 0x1a941e087289da3) (w 0xd4c2be47298d42 0x8bc16b4ed386b2 0xb5e0f2827a845f 0x392a76ac495174d)))) (q (q (q (w 0xc0448e4ed794a2 0x10741174ed98f56 0x3b7605c882c9db7 0x37276fc02701b9) (w 0x3b22770c50500da 0x1c5c2054ec98d32 0x111c1c284ed0e12 0xd2c23a84770a66)) (q (w 0xd2e24a89531d9a 0x235c48e84ef1d21 0x111e53e890e8817 0x3882010c021074d) (w 0xc7c19c83a784ea 0x29f632588b08e2f 0xb6a754c64f1d51 0x30b446342db863e))) (q (q (w 0x13bc4844c2d9d02 0x245c344890a9d03 0x236434a89109dc7 0x1a544694e799cf2) (w 0x197449a4ee59216 0x245c34588d2926b 0x22b42e088ae9dcf 0x39f673e87aa9dd3)) (q (w 0x3bae41a829d1165 0x3bb63ed829d1019 0x20da4f1c9e31191 0x3a6e74d88bf0cb6) (w 0x290445f86551209 0x3bbe18e83369483 0x3bc63e9864d0f95 0x2702779c1190f31)))))))) (q (q (q (q (q (q (q (w 0x1fce46687f3110e 0x221e48884ef11a1 0x77618981dd01b9 0xaba323c6550c8d) (w 0x283435f46fd8dfa 0x3bd631f886c9383 0x2e1277bc1010f29 0x13c43ca4b858356)) (q (w 0x3bee349884c9df3 0x210277ec1d113f5 0x1e4a77fc6570ca6 0x1a5c4864f018202) (w 0x2442781ce0110c2 0x2c7445a4f058d1e 0x3c266ce82d89e0f 0x355c785c6511019))) (q (q (w 0x235c32888389aaf 0x218c34b890e9e1b 0x3c46346885c9e1f 0x3c4e34b868910c9) (w 0x210a78ac4550981 0x242a78bc82d0d2e 0x1afa78cc85f0356 0x194448e4f1b9cf2)) (q (w 0x1a243ea4f1d9096 0xffc5604f1f8f9a 0x214401b87b69e43 0x3c9632989009e47) (w 0x37f60f88dfd0fad 0x26ea793c7b3025a 0x27ec19249bb9d92 0x1edc34c87c29d93)))) (q (q (q (w 0x1f7c34688109e53 0x1a4c346891a9e57 0x3cbe34388609e5b 0x22ca798cf2d10ca) (w 0x1afa590c8351642 0x19444314f339d5e 0x1a2c4674f35905a 0x3ce632788b29e6f)) (q (w 0x2d5a5b0c5e316c1 0x47c43c4f3b8216 0x1a644304f3d8f06 0x41c3b84f3f8d22) (w 0x1a4c46a4f41821a 0x1d9a79fcf3f10aa 0x24527a1c10d023e 0x1dfa7a2c8450ca2))) (q (q (w 0x13227a3c76d0cb6 0x132603c86bf092e 0x1d92784c1571e11 0x1e2a7a4c1070202) (w 0x3d267a487670226 0x3d2e3ba84a51165 0x2452654c6951951 0x3d3629588b917d6)) (q (w 0x1cf27a7c4a510c5 0x3d2c2008761094a 0x1c6a7a8c5330a6a 0x3d563b48f538226) (w 0x2f7663581d717b9 0x1acc327840b13d9 0x129448e440b88ce 0x3d3c3b74f578f12))))) (q (q (q (q (w 0x3d6627e87aa9e9f 0x3d6e3cc84fd1169 0x14dc29984ef1b51 0x245c27e87a69ebb) (w 0x14cc7ad8beb1ebf 0x3d442778f569ec3 0x1e2424b88c89ec7 0x3d9e11a88049ecb)) (q (w 0x3d727accf591239 0x193c3f84f5d9ec6 0x3d2c1ff893a9ec7 0x3da629585330a6a) (w 0x22827b5cac10e39 0x19644674f399e72 0x19644844f6d916e 0x193c45b4f6f9192))) (q (q (w 0x3ba445a4f7191ae 0x3dd613f8dbe9ee7 0x24527bbcb1d0e21 0x1a9a7bcc8c30c9e) (w 0x3ce27bdc8b51dd2 0x1b247a64f7d8d8a 0x119c7be864f0d8a 0x3df6045828a9e9b)) (q (w 0x1b24799c68d1e65 0x217a7bfce2710a2 0xffc3648e271d8a 0x14dc0488f4d1efe) (w 0x4f411683469d8b 0x3dfe3278d2e9e9b 0x35d2788cf131e21 0x2f727c0c8051e56)))) (q (q (q (w 0x3e0e4118825075e 0x3c441d789bd09c9 0x1afa7c2c4c50d1a 0x3e060f08f811f06) (w 0x389c7be82471f0a 0x3dfc274809108ce 0x1e9a7c1cec50d92 0x1b247c1879316c2)) (q (w 0x2d8627e8f7f1c4e 0x3cba7c1c3af1849 0x55c3894f2f9e5a 0x3cbc35f88251f0f) (w 0x3dfc5b086c91f13 0x3b142338e2703c2 0xaec327880c96c3 0x1a347c287929eff))) (q (q (w 0x7843648f891f02 0xac427e84e908ce 0x389c7628b611efe 0x3b1636487ce96c3) (w 0x2d865b081070e05 0x17ec3394f818a66 0x81c33545fb8d42 0x2c443e685c114e6)) (q (w 0x1c1438c805f06da 0x29b431c863b0e1e 0xfe420284070bf6 0x1f3c5e087bf0a62) (w 0x1b144f887d30d92 0x1ebc3e387b70d1a 0x2d847c081070f76 0x17e26284671c4e)))))) (q (q (q (q (q (w 0x2fac103c6c9122d 0x26c22fdc107116a 0x1b14205405f80be 0x102e083805f1c4e) (w 0x234a31ccb571145 0x102c27786c91aea 0x19ae02f8e271376 0x1c660bd808b051d)) (q (w 0x119c04886c512fa 0x102e24b840b056e 0x41c4588beb1225 0x92c7be47bb892e) (w 0x30b40488f7f16af 0x102e20586c508ce 0x17ec4dd8b370c71 0x125c0838e2700be))) (q (q (w 0x2fac42f4b618816 0x19ac46c4f7d90a2 0xd2a335c4c90a66 0x389c335434b9e76) (w 0x125c02f840b020e 0x24541a588d28cd7 0x19ac2f186c9122e 0x41c02f8b6107ae)) (q (w 0x1b142058079092e 0xd2e1b88b7480bf 0x17c1258e1716ad 0x289a02fc09108ce) (w 0x17ec36487bb1d5e 0x3c1448d466b892e 0x2d8635f87bb9c46 0x1b247c38b75904a)))) (q (q (q (w 0x119c71381e10cd6 0x244a711c05f0816 0x1b246ba88d31892 0x17c7118f059bbe) (w 0x102c03c84971c4e 0x1afc3468f7c80bf 0x41c2fd86c91d5e 0xfe458845fb892e)) (q (w 0x41c596895306da 0x3c444884b2d892e 0x209435f8e239e26 0x7842fd86c9165a) (w 0x2e1a2fdc40b1c4e 0x2440f084670e32 0x17ec4dd805f056e 0x17ee3648e270816))) (q (q (w 0xadc233809116ad 0x376238cc5fb00be 0x58c38985550116 0x119c04886c916ea) (w 0x1c643358f05056e 0x1e424b8e2703c2 0x17e2fd805f0816 0x2f6c4c982851975)) (q (w 0x10f451d85511b7e 0x102e0a8828880f3 0x38c44c685fb9c62 0x2daa38cc6c50cd7) (w 0x117e4cb836508be 0x117c31782811971 0x264e21e8e3108bf 0x265c1b484611b1d))))) (q (q (q (q (w 0x10f44c980791c1a 0x1c6415d8e31135e 0x1c6203cc05f0d92 0x2dca03cc079056e) (w 0x55c5db4993931a 0x10f436483af12be 0x2e640ab8c44965b 0x263465d4b5786f6)) (q (w 0x1b147188b570aa6 0x10f451d86c9165a 0x1e602f8079135e 0x13bc28f86c91185) (w 0x228645b88c91142 0x1f7a45bc4ef0a3d 0x2cb63fa88111832 0x2dd62958a031ed1))) (q (q (w 0x1fb438e83a51659 0x193424c4c198fea 0x23645de8e9c9973 0x37667a88f5d1d6e) (w 0x1f7c27780b91751 0x38364dd87f51022 0x3a761588d9d1bd1 0x1544782c1511b7d)) (q (w 0x3c463628e310d92 0x18e645a8f4b0c71 0xd1c188830f1831 0x4f431c8e210402) (w 0x18e6144816f1bb2 0x3c4431c86291e09 0x1b243628b751c62 0x3066048810700f2)))) (q (q (q (w 0x160c012839b1941 0x54414884811bb2 0x18a47ba4ca19c62 0xd0c1a08e0d1942) (w 0x10b45ba8c190562 0x17c03c88a10122 0x306636286c9020e 0x18c42a8863916e9)) (q (w 0x32861888f4c8c73 0x1b143648b751bb2 0x18e4706c2471b3a 0x57a31cc6c50d92) (w 0x18e474ece9d1c62 0x41c03c80911832 0x38345b946398d8a 0x41c03c809103c2))) (q (q (w 0x2446ec4c198c72 0x32406d4e0d820e 0x10e45ba806f1c1a 0x1e445080910a56) (w 0x1b14364810700be 0x306419d83430562 0x38c431c8c1908be 0x17c03c88a10d8a)) (q (w 0x12042c24079820e 0x38c40ae40db8c52 0x236203cc0790d8a 0x2e6222fc8650172) (w 0xa1406d85831ae6 0x38c44c9837b0816 0x26bc0f086c90d8a 0x122206dc05f00f2))))))) (q (q (q (q (q (q (w 0xdec53b8629188a 0x1b140c085691662 0x36c145828f0d92 0x1e402f81e1135e) (w 0x216c326886280f3 0xac41408de881b7 0x17c03c89af1466 0x1e63628e3102ba)) (q (w 0x1b140c0c1571c91 0x3ddc406407980f2 0x193448246399022 0x192c59b48a18c96) (w 0x2dd632989189327 0x24e448c85ed1811 0x247450c87aa9833 0x2c744894d7390c6))) (q (q (w 0x3c1c4584de9922e 0x392645086be9c1b 0x3c1e43281ab1221 0x244c4578f2f1325) (w 0x192c7994913922e 0xffc4588851116a 0x57c59649139226 0x2c441d1835502c2)) (q (w 0xfe4489837b138a 0x389c40684a50a6e 0xe6c1fa4993820e 0xdc459837b1842) (w 0x209422381ed0056 0x244c29b439b83c2 0x32445cc49139c4e 0x15a41bd8a77188a)))) (q (q (q (w 0x12944894b2d9b7e 0x36fc0b7839b165a 0x41c71389930aae 0x241c7968c088737) (w 0x208c43189939232 0xebc29c4c0983c2 0x14e474389b08a73 0x389c60484a51226)) (q (w 0x30260f08555020e 0x243c22384251229 0x218c48e8919120e 0x30247818e49084b) (w 0x1e40f0839b1046 0x17c71389af0d92 0x2f9c459439b8d8a 0x244e0838913122a))) (q (q (w 0x247421285391d09 0x59476544258aaa 0x244c72484248a73 0x3cc40838e270d8a) (w 0xadc29c86c91046 0x10960f080790736 0x109425286c51831 0x3cc41cd82b70a72)) (q (w 0x1e40488e270a56 0x22845ba89068737 0x228670688b2884b 0x244e14789ff02a1) (w 0x24525bac5630af9 0x22845f58be79bd2 0x1b243628e271d5e 0x2cb2450c10700f2))))) (q (q (q (q (w 0x22845f5c9af02ae 0x2286364805f0d8a 0x2532604cdc702bd 0x1d844ac875d1aba) (w 0x306621286be92b3 0x914604cc0916c1 0x1b14212882316e6 0xac4604863896e7)) (q (w 0x208c362842516e6 0x389c0f086c91142 0x2452158c39b00f2 0x29f445946398c96) (w 0x29f632989029143 0x2dce45586531161 0x30260bd8a2d02b9 0x37a621281e1170d))) (q (q (w 0x37a43dd8dc702b9 0xac436486c51812 0xac61cd80791c4e 0x2ef44de8b2b09c9) (w 0x147c27484ef1eb2 0xffc01b8f5705a2 0x3abc36289151e96 0x12941cd81070122)) (q (w 0x12221cdc6c90562 0x1b145f54b2b86f6 0x17e364805f0736 0x3d5c48c8425144d) (w 0x17c1cdc8230d8a 0x24471381e10d92 0x17e15884a500f2 0x1b14144889d1319)))) (q (q (q (w 0x1b241cd82b702f6 0x1e415884a500be 0x17e0488e2703c2 0x1e642886991145) (w 0x2b14158c35512c9 0x347442a439b86f6 0x302609e80de97d7 0x347a02fc05f0e05)) (q (w 0x10f45ab4d1d9eea 0x37a62f18b1c96af 0x1da2706c23b1431 0x28643d34e4980be) (w 0xfda742c91710be 0x38343d442b18562 0x30b4325897310c2 0x1e146f487869d0f))) (q (q (w 0x3622765c7890f06 0x192c3884f03810a 0x3cc440686bf1e23 0x55c7644f2d8d8a) (w 0x234a764c30f0622 0x1d740ed8f3b075e 0x245c7b381e10472 0xd1c79685e31d5e)) (q (w 0x3b2c09c85391d92 0x17c38c86c90d8a 0x3cc435f41db9c4e 0x192c743891a8473) (w 0x3a1c71382389d0f 0x17c76581db101a 0x1c6436486c51c4e 0x25cc11d8d728473)))))) (q (q (q (q (q (w 0x15a743cc2d1d0e 0x2d7c3d34ec9808e 0x76c11c85e3122e 0x1c6479641db8d92) (w 0x1b240ed88251c4e 0x1ac12841db83c2 0x8e604289730146 0x8e44d784951a5d)) (q (w 0x8e624681390e32 0x2926bacd751229 0xde4128801904ca 0x26bc04289730912) (w 0x12347438d75092a 0x76c3648e490472 0x1c6429c8f311c4e 0x116c51c40a58d8a))) (q (q (w 0x2144b984870146 0x26bc24a8d7492e7 0x2940a08973185a 0x8e438c8f310d8a) (w 0x76c2468e271c92 0x1b245c340a58d92 0x78438c8f31084a 0x29636280a51c4e)) (q (w 0x216c4848a190f45 0x296052870283b7 0x1e0211ccb3b0efd 0x34742a485511c56) (w 0x1dbc3c482b70576 0x29415c86c90f06 0x1e0c2f1823900be 0xaec3c38e270d92)))) (q (q (q (w 0xae43b787890d1a 0x1e0a11cc05f014a 0x8e43c286c91bd2 0x1e2415d87871c4e) (w 0x17e02f80a50572 0x2966008e3102a1 0x3c4211ccdc717bd 0x286633082b9014a)) (q (w 0x392436482b90471 0x29450c8b6100be 0x34bc72482b90cc2 0x1b2459c8e2700be) (w 0x8e60a985bc80bf 0x1984212852b1c11 0xc2409c83469433 0x2cee32a87c09473))) (q (q (w 0x2f7a5b0c35517bd 0x2e1e5b083ef06a6 0x30063c184971185 0x347639f84090f4d) (w 0x34be48186591185 0x35d63d186590f35 0x37a63b7849710a5 0x347629b8b5d1a39)) (q (w 0x38263b18511122d 0x125c3cd4d1d9a3a 0x22e468e4e2b8eca 0x244e04389129a3b) (w 0x19cc38685870af9 0x1b144068635129a 0x26bc1a98655092e 0x55c388891317be))))) (q (q (q (q (w 0x26c43b486c9100a 0x2032724c71900be 0x1c444d8871b1a46 0x3b2e04380f49d0f) (w 0xd741b084c10145 0x2f7c489825104ca 0x4b436280810516 0xd7c28a84de84a3)) (q (w 0x13061ab836106aa 0x14ac724871904a1 0xaec74e425180be 0x39261288913856e) (w 0x1f7c4d880171639 0x218a74ec711101a 0x1dbc432886118b2 0x10b45d84c59802e))) (q (q (w 0x1b2459c8e9c9763 0x94672482510576 0x1c446628c490fe9 0xf241da4c4980e6) (w 0xe760f0839c876b 0x1da2724c0830ed1 0x9c47504e9d8102 0x355e1648d569d43)) (q (w 0xb724a7cf27129d 0x5c6fd42dd802e 0x38e62928e389bf7 0x2c9a1efc52107bd) (w 0x19747084b278d2a 0x386e18d8e1a9c23 0x1fa228dc51b16a5 0xc7449947e986be)))) (q (q (q (w 0x24d62f589349267 0x350a3a1c55b0e85 0x1a445724b53829e 0x2d634b80b495cb) (w 0x173a2e6c55d0b99 0x1acc73545cf8aba 0x2dbe2f78b6e9a87 0x2a6a4d1c5171345)) (q (w 0x17bc7394a9b864e 0x2c960848b249cd7 0x3382712c1091c49 0xc9c7564ce18bd6) (w 0x2e1634a8b849ce7 0x304a2e8c55d0ba1 0xc6c5444c13954e 0x2cde2948b369513))) (q (q (w 0x191a756c64d0cf1 0x5c6fa46478d1e 0x145e28b89d88d1f 0x18aa31ec29d0c79) (w 0xca470849d98aa2 0x380e00b8e029beb 0x32a2574c5df15d1 0x157c5a945218a42)) (q (w 0x2b9632e8ae496a7 0x2e12654c65919c1 0x1ab42fa4b85802e 0x2da618f8b688beb) (w 0x378259bc32b166d 0x1adc3314ce18d12 0x290c6ce82e48cc7 0x256620489589487)))))))))) (q (q (q (q (q (q (q (w 0x110422b836917fd 0x1b1468e44419a96 0x1b24096813101f2 0x3476295805f024e) (w 0xd1c17481d10375 0x2f7a0e8c0bb0612 0x1c426f0c0c1154e 0x1c7440289b117c6)) (q (w 0x38463dd8be3901a 0x3c460788f531d39 0x3784793ca031c21 0x784362852b03a2) (w 0x3474364825100be 0xc246e38c4a83a3 0x54c5f84de18176 0x304796caa717e3))) (q (q (w 0x20346ee89ae9e5f 0x26bc50987109bbb 0x377478880ab13fa 0x1b142958a031bbe) (w 0x17c0e88de11e5e 0x1c6468e86c904a2 0x3c414082e683a3 0x3c9a38cc0bb0612)) (q (w 0x37726f0cf2f0a56 0xaec2958a031eaa 0x94479781d10572 0x94402f871900be) (w 0x37420e8c1d11a3a 0x33040e8425182a6 0x75c4fd405f80be 0x1d44327876083a3)))) (q (q (q (w 0x1d467b1880c8577 0x26fa68ec5c111bd 0xd0c5ef4ddd826a 0x2d8e05f8b628687) (w 0x345a788c05f137d 0x1b2c788420d841a 0x2ba62e08ae89a2f 0x1e4a6c0cd8110a5)) (q (w 0x2672788c85509e6 0x2382793c679163a 0x3cfc35f4f338d96 0x38e62018e389e77) (w 0x262279fc21b0489 0x36fa4cec99d0c6a 0x6dc5214f4d82fa 0x13bc4ac88d29487))) (q (q (w 0x3e42998e090a6e 0x125442b49599172 0x2e0c461485390a6 0x3cc450c8e89092a) (w 0x215c538879e9707 0x2e0c47388e31196 0x240c2f588ae91c7 0x29c635f8927924e)) (q (w 0x256c4834b838e26 0x341a4adc863122a 0x25626e3c1b71b8e 0x3cc42aa8c2d1706) (w 0x2e0e24a863e92b3 0x2622704c0c505cd 0x216a4c4c6791e4e 0x2174432885f15d2))))) (q (q (q (q (w 0x290c10d8dc695d3 0x1d2408b87929487 0x5c432885f10ae 0x20446db86be9d13) (w 0xc1c4df871b1b6a 0xbb46168309060a 0x215c6918792860f 0x1aec183886510c2)) (q (w 0xc1e17680170d62 0x1ac60be8a2d1c99 0x316600b8c5910ad 0x36de48685e51209) (w 0x3c9e48885e51211 0x2292375c6eb1181 0x22d27a8c8dd0bd6 0x177c4024f538bd6))) (q (q (w 0x26264c48be69eab 0x2f9e47384951191 0x3d8e42e85e510b5 0x3dd63d185e50f49) (w 0x3dde46785e511a1 0x119c6b28d6117bd 0xd4c1b08b8a9efb 0x36d46d386749eff)) (q (w 0x2ba26d3c425100a 0x102475b4ae9802e 0x3e0627788ce9d6f 0x1dbc42b8c6f0e91) (w 0x39be0b28e6e98df 0x234a2fac4ef0be9 0x6545964f85974e 0x137a596cc2119d6)))) (q (q (q (w 0xdc4c24f87887a 0x2f865f0836a9f13 0x2e3a5ddc48d1775 0x40ba4f8b8ff2) (w 0x53436f82410dda 0x15642ae85ac8003 0x71c12a81870002 0x26145c28dfb03da)) (q (w 0x2e42f480018356 0x5d62f388aa829b 0x39ba0e3cf531211 0x25343e54255856e) (w 0xfda2d6c7cf0fa6 0x1bb61a983550082 0x2e1647085df11b9 0x1fc44068495137d))) (q (q (w 0x10b4274895e8fe3 0x39be349885e9bf7 0x2454461849511c1 0x3e3634988629ea7) (w 0x237a429c85310c5 0x5327c7c8570d2e 0x3e4e01b8f91802e 0x1daa0a6c0370299)) (q (w 0x345c3eb476b96aa 0x2274747871a96ab 0x345e07c89af0686 0x22e440285110011) (w 0x3e468b813d0272 0xd0a68bc6c90d96 0x312268bcd17113e 0x1b2c04088b91e5e)))))) (q (q (q (q (q (w 0x7cc16f83469893 0x3c4147828b01ea 0x3782624cb551892 0x312419d82b71486) (w 0x1c643648b551a2e 0x2f7a38ccd171892 0x3cfc70444c18982 0x13061a382210982)) (q (w 0x1b2c26082ed1d0d 0x13065aa8d170e32 0x91414481ef05c9 0xd1c38cc21b0442) (w 0x2d5468b84c10612 0x290e0d889fa8983 0x31261498da71019 0x292260c6c90982))) (q (q (w 0x3dfa052c24b1c2e 0x2f7c68bc35d06ae 0x1b2c05284c11bc3 0x2943648c488983) (w 0x1c641a18346814b 0x17640bb85d48687 0x13044458343067a 0x2965aa86cb014a)) (q (w 0xcec6d581b11c5d 0x5f45168e4d0682 0x218a052cb55014a 0x25fc35f801715d2) (w 0xa140b08d8a8687 0xc941a144c1814a 0x1b2414781ef83de 0x3cc45aa821b0402)))) (q (q (q (w 0xd0e2128555014a 0x1c344028495178d 0x130444e889f1136 0xd0e4d786c90686) (w 0xd0c0f7c1ef0511 0x2d5410d82010d92 0x10942aa80a51e62 0x363438085ac8687)) (q (w 0x345c4c681ee8983 0x3cc42aa84250686 0x80405286cb0d92 0x36720f7cb550436) (w 0x86e110821b048e 0x17ea110c0810e05 0x7be5aa81ef0436 0x217c63781391d11))) (q (q (w 0x86e07c801710c6 0x3e44ac813911c5 0x177c48342478436 0x249c3898247122a) (w 0x1b2410d8c1912fe 0x37842aa8f310d96 0x2940f783470d96 0x21945af87928437)) (q (w 0x3cc445c86bf002e 0x353c1fa4247884a 0x123422a8f61128e 0x15cc1b684890916) (w 0x345c2ea816f050a 0x3a142c485df048e 0x5042608d7303b6 0x8ec10d813d0262))))) (q (q (q (q (w 0x78436586c9065a 0x7bc1a380f916aa 0x102a09ec425014a 0x4c40a0808b1a2e) (w 0x1b2c09e828b0436 0x4f633581ef068e 0x2f7a0edcdc1060d 0x1b240ed8a19142e)) (q (w 0x954798833d0d96 0x3cc44be86c912b6 0x19ac5aa813d014a 0x4f43658de0827b) (w 0x1ac45aa413d9aa6 0x2b7c3c2413d827a 0x129449c8f571276 0xc920edc4251312))) (q (q (w 0x3d5438641ef82a6 0x1b2462c81db0437 0x4f415c8293014a 0x244c09e41db8d96) (w 0x5c4c941db83b6 0x1b2448a89070bbe 0x244c0ed80a510c6 0x244c2ab40a5827a)) (q (w 0x5f40fc8dab0366 0x2d540528f4d0682 0x354c364813d056e 0x1da41568d9a814b) (w 0x76e3f18805027b 0x1f8c123c2ad0ed1 0x3d047a187b884ab 0xae608e874a856f)))) (q (q (q (w 0xc1e3f181211a91 0xc5a192c11f0ed1 0xd0e0af833d82c2 0x102e426811f0edd) (w 0x13061258ac315f9 0x3e4040830701e9 0x152c1b6856e8b5b 0x43438145d58b12)) (q (w 0x2cf22fdc7e30bb3 0xbd4692466b8072 0x14ac05286cc8e03 0x238e12582d88e33) (w 0x1c6a489c085135d 0xae43b849398176 0x1c0c11080f08573 0x121c4d749478ed2))) (q (q (w 0x1ee24acc48d092a 0x244c3b4495b9dee 0x88611087689313 0x199e19c86670c0d) (w 0xce24c9cf030ed1 0x1c422fcc5370bf2 0x55c3fa869111c6 0x28660a982ea942f)) (q (w 0xb3a50bcf2d142d 0x2f7c0ae81610122 0x119c68b89939326 0x213434c886c9587) (w 0x2ba677c886c95bf 0x1e2a2fcc5f90d7d 0x256e4ad8119021a 0x2cf6434810d0f7d))))))) (q (q (q (w 0x2d5643a810d0f95 0xc924a3c11f128d 0x2b7a2d6c7e30b5a 0x1a644694b5f821a) (w 0x1a2448e4c1990be 0x48c1904c49921e 0x14cc2778f268643 0x21d42f2887698b3)) (q (w 0x1e745018ec298df 0xd544c64d7391b2 0x362e0db82eb0b7a 0x1afa62ccc590d7d) (w 0x109462c84950dd6 0x1c342f2871c8dd7 0x36362f68b1c98b3 0x19226d5c2f50cc5))) (q (q (w 0x55c6e0c161131a 0xcbe1978ca49bc3 0x26c2652c0170fbd 0x1f8c3ef87111aa2) (w 0x12545d389b09aa3 0x14ac0528ac3135e 0x1a8c0e5858c9c13 0xbd43f28c790ce6)) (w 0x14cc1df84f50c6a 0x385e32680170a6e 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1271292218338184206718109773942146336792199182),(3,15089733908562725388294),(4,1179664),(6,1226679837741495606097674426274549346397913122),(7,10847144907794660253719),(11,516155),(14,6044430440735662447284741625708582),(16,12175328513094859710491),(20,111611974221965),(39,114910240563337),(47,869295339906777135),(48,20273039378020927273554197639621591080),(49,282280555164973319511150526504),(56,12416393279),(60,981897980947685454),(79,12886327359),(82,136352395354206),(88,711654509138894875),(89,117570471193471488694116358),(90,531483586210521135),(102,9135411188751258165245873797788206449078548275226),(103,1013428126947156118),(105,954867036932235413),(109,1117019163908300858),(139,4612194978515822813201),(158,5608355196089384951840),(162,1835103),(163,35),(166,18943669410329915909093241120251830303),(168,1589415),(169,1589419),(170,102266997989527),(171,227),(173,14905419600110310195234),(174,1589417),(175,1589421),(176,1589429),(182,107214464712872),(185,74962256293718159898493070),(186,1035941171442835558),(191,100067236446375),(192,136355750830263),(193,126456052383911),(205,2535603294400035448774229091909712),(206,109963579097225),(209,118209782210646),(214,2150183021712667094620374800023562),(215,10994736881380184383498),(220,102266259734699),(221,128654538801323),(222,128655344107691),(223,128655344124075),(227,126457662636143),(228,2474726347773807794837030472777742),(232,130304208887976),(237,8855301930080044179488),(238,4462605538907061055616509398958228),(247,1080993118353375404),(248,102816552321087),(259,12953026672),(262,4612194984014454841361),(268,2271877479334687806636249575604240),(269,16108011631),(272,100615447625752),(279,72845455256526777952116878),(284,129207784521922),(288,282280554095039643588122443794),(289,11289920815357093109778),(290,842273747646120104),(291,83571004416057),(294,8966135553749580988598),(295,133053122248883),(296,1094481374696923319),(298,105563317805113),(301,1116992773347090489),(302,4612235508163488981045),(305,36573806464478319221088278),(308,102816753819818),(311,136355885326525),(313,2474748621022185947478271648333850),(337,299617156619161784526542594073),(344,8412692695292820635790),(347,864778000075071521),(348,7084234350619175419937),(349,1117010364996706320),(355,981890284097585215),(358,8634058129426230091926),(363,292187399250492547794767044630),(364,1094498968896454834),(365,2535593382718844513869897874538527),(366,549471593488007194),(381,4612194984015260246045),(385,2515266397298923014271456770277404),(387,7084337941660029427745),(394,8523413693780991590574),(396,7600851288121161269392),(400,824246153520562329),(401,130307833028780),(402,83569393803297),(407,4464634531777360683069),(414,873803893511127196),(415,873804443132633242),(417,106665514344604),(420,67),(421,35667112104275346087731225),(422,262473514573395310948597170186),(423,96768164479022),(424,213862125977699),(429,14794739153262386675778),(439,4353868498393367126038),(441,12027736550504451858438),(446,117661570236615),(447,126457663258823),(448,71032878391039350506381512),(458,70730646931632093518160014),(459,109412682498185),(461,69823878775441777262977166),(462,1080969473349263407),(463,1094503917571219657),(467,35968457975834282608156703),(469,1058459725644292241),(470,1058469622188712090),(472,119860593524939),(473,128656686547147),(474,128657693171867),(475,128657491869899),(478,4501501008774590865485),(481,20106865620908193778685512627303866400),(485,8928661030872895971354),(488,1058460825156141226),(495,481935193277063238),(504,8301967189356127182993),(517,7084387477404552478753),(519,1085496716705767622),(522,1085481323207401670),(528,8892357580805304238225),(530,136355684073591),(532,1080981022584717456),(538,891353402645471220991630442568),(543,119861130461395),(544,8929278094399113904282),(545,133055538430163),(546,133055538446547),(547,9150639005139001606187),(550,1058448728716075162),(556,134706416476340),(559,981886981669904411),(562,73752592536779443454320793),(567,309521584070567438007828676663),(568,517963990832963654),(578,118761685803158),(584,122408203798455938494070850),(588,531483586009358398),(601,9187505488733838868674),(604,8412728726838417309849),(606,3948017612972643049501),(607,1013429225385042039),(608,8966153550553756844182),(612,19608344243072691544901774122540064793),(619,66801232180508277658476742),(620,133055739748507),(621,1008892086759727135),(622,8670987648569959596187),(647,123160135155868),(648,4169401061505165950993),(651,73446855664506345412321311),(652,864791193677455376),(653,544988886527975456),(654,4612122917624390877215),(655,508960090381475872),(656,481935743771074586),(668,8929264565456276480169),(673,1013429223841546390),(674,932353985322532959),(678,194621209362531),(679,229),(681,15705358563),(682,16242229475),(683,16242262243),(695,4243246590093725286470),(696,35667554925223303713710118),(698,292188609947429303471884066854),(710,2454431560583041301546289728946210),(711,1053945129088696474),(713,118211527385238),(714,13282160193960348811304),(715,13282196222757367775272),(720,1121523315976298665),(721,9150666050922263281720),(722,1843264),(723,1117024664621220008),(726,7084373979254215155745),(739,2535600817311215543840439949131810),(740,8855495625552529318092),(742,277331515939561726010775109666),(743,307042076882487431396084695084),(744,307042983687456028022492430370),(745,1085496717980590253),(746,60148524155869726090551399),(747,131957302050988),(748,86867928686625),(749,131957301805228),(760,119687788712478638835613742),(762,309521584070648515997811302488),(764,20273120539856966756898918692509122592),(765,105563720261665),(780,14905523218638552064018),(787,4169459615996366561297),(796,1117024656970113136),(798,93545240200359732375862656399881901963303197692256290),(799,517963990832963606),(801,1121529913046163637),(803,4243233078744013488178),(804,1117026313418735794),(815,123314861355260900778098742),(817,37783396511001936975593504),(819,2454466225927415089936242162663456),(821,788217356233130129),(824,20106865620908193778685512627303874592),(830,1094498967285620919),(833,131957033476281),(839,579403090993798741592325349407),(852,601692660903777071975251804186),(856,127005942538415),(871,14351864145614343323654),(872,544999333096251417),(873,2312442300355490579888528234397714),(874,10884029392041627942946),(875,15089887040847405711394),(878,3318037),(879,14499591230488700059682),(880,14647165183078376472610),(881,563013731606028348),(882,14499591248083033849922),(883,69823804916356201474089010),(884,105565331374143),(885,2765621836833561098775904295252225690740178976),(886,932352336927637648),(887,14905428604010761609222),(888,11031603344631304355874),(890,8412701700842472407194),(891,3186995),(892,869293696008290350),(893,427877702755090464),(894,2434136759790973803798492227059736),(896,37783101309056312618262587),(897,1294366),(898,14315123807345938333762),(899,3187015),(900,14647165200672710262850),(901,14942313105852063088706),(902,1884262),(903,15052993570294320398402),(904,1982578),(905,73148867582310617599099087),(907,294653608033182348305372545055),(908,1117024661264932958),(909,1277980),(910,1917034),(915,9187573052624927908041),(916,170161456540441796331366764112777616883778),(917,995357646566055968),(918,544971292731129894),(919,4612167936026263920666),(920,8264650310610221531210),(921,614065412204740073008740630560),(922,508960089509019662),(923,414381198463688735),(924,436897547668414481),(925,396364600662482975),(929,297137347494716228791800496162),(930,819750799357239312),(936,9150548929847785488503),(948,1245208),(949,3529515642590729821277192037072925),(955,963870386016215063),(966,36876185524866912287866959),(984,463043376393134016744292761661),(985,100067236364351),(989,16242262139),(996,125908443971679),(1003,1425454),(1005,1490998),(1007,1523770),(1009,1572928),(1010,562985691509030944),(1011,3948013104425213616154),(1012,8486515704233438339277),(1014,1687630),(1016,74961665921321318558793817),(1017,539769061058762446553242501160),(1018,1785946),(1019,133055739773139),(1020,133605831188693),(1022,133605831123122),(1024,4353823445353052389407),(1026,1966192),(1028,4612194984015730270287),(1030,2031736),(1032,98967590600828),(1033,56523739197617068433391679),(1035,927847088032440384),(1037,121510666248348),(1038,475425498824765623832872665151),(1041,131956831797359),(1042,131957100232815),(1043,1080963977804906559),(1065,9150593984536695742522),(1091,1053962166686457949),(1094,4501537037571341279294),(1104,1117025762320244814),(1115,4612194978517702271008),(1116,1117015867252736089),(1118,125908444364895),(1137,8966135553199758074039),(1161,100615582834774),(1167,1094495120471548102),(1168,4169256924873861890073),(1169,128656685785135),(1170,65289927304959721206308938),(1171,131956832059503),(1172,1035906536960811024),(1173,1026942225639678146),(1174,96218475913294),(1175,544997684231815238),(1176,33247747651866065744683025),(1177,292764765259038737),(1178,3800470679781707800623),(1179,12282224726),(1180,102815008776220),(1181,9150666047626010296409),(1182,986403780672577695),(1183,4169392038360845123601),(1184,102816283074587),(1185,4464643554372395474999),(1186,8264979067335235330075),(1187,55314259899080545090674718),(1188,1094503917638443206),(1189,8412692696941886718105),(1190,544999334170386520),(1191,100067236323391),(1192,4464539943539661078553),(1193,436897547735531551),(1194,436897547735801887),(1195,531485235478224955),(1196,945838393240854617),(1197,864778000343506977),(1198,8634058125577939419334),(1199,1058466873409683663),(1200,74962256293719262832951494),(1201,8523422700980246069390),(1202,68916778559838786648817806),(1203,8412670175645416308881),(1204,1058448728514674830),(1205,33249260347934903160397866),(1206,4169256928722756689952),(1207,539789008556097471726150418464),(1208,1049458018310078580),(1209,65289927187904618030137497),(1210,105565599940671),(1211,4280162600086766542898),(1212,128657491705979),(1213,102266795728959),(1214,136354878636151),(1215,131957100691567),(1216,136353804632183),(1217,136354878374007),(1218,481917598943272974),(1219,1008911880251637793),(1220,100615448084504),(1221,1080977169931051089),(1222,1589427),(1223,1013406134097330321),(1224,37783433377478385053810730),(1225,9150553441145336553558),(1226,562985691509096496),(1227,136355885252793),(1228,34156212980577554080808998),(1229,995364245246730300),(1230,74962330076133126856122473),(1231,1053944579131490446),(1232,4612122903329330626591),(1233,436899197539835933),(1234,1044962122311065775),(1235,292766964349403167),(1236,968361891486441614),(1237,968361891486449817),(1238,932341340871843994),(1239,1753174),(1240,124),(1241,292766965087731744),(1242,436899746758787103),(1243,119861130018911),(1244,8855364996965891448886),(1245,14631256187),(1246,86322065391674),(1247,1835104),(1248,614076294640054461014615785534),(1249,68917073748282960456048834),(1250,1040449725382910154),(1251,1040450275608436886),(1252,1058470171944542378),(1253,13893132430),(1254,8412728724089973891266),(1255,117658348388447),(1256,117661569892447),(1257,116561924391106),(1258,14362984543),(1259,14765744323),(1260,1099011915513651410),(1261,136353804157047),(1262,1117005969500332110),(1263,810744151738220686),(1264,963875885588340800),(1265,117659959001207),(1266,1040432131183337622),(1267,9150593984536427307062),(1268,9150593972441799458873),(1269,1117015867252465760),(1270,1117010367815278650),(1271,563013732813996092),(1272,1117010365936230430),(1273,1116992773750186014),(1274,1080977170870689822),(1275,1080977173152391232),(1276,8486511180284925698087),(1277,98967590625448),(1278,102815008776282),(1279,14430003350),(1280,8855446081551400108064),(1281,123159933321309),(1282,12886392895),(1283,1062978718233223343),(1284,1008911881861857343),(1285,1117025761380720704),(1286,1116998272918937664),(1287,1117015865104982112),(1288,1094504467595583658),(1289,36876480672772091640733722),(1290,126458200129735),(1291,963873136876667003),(1292,106665178710170),(1293,1080992564033478686),(1294,1044962120432017583),(1295,117660831694943),(1296,1040432130981970062),(1297,1053955573106466846),(1298,85766269542459),(1299,4612217506412718964798),(1300,34155659578251494503481369),(1301,927847083804196911),(1302,15503745190),(1303,1117010365936238687),(1304,292764765326147615),(1305,14429905046),(1306,8929278060856559296542),(1307,8634085096041432768608),(1308,7121285486749087408281),(1309,16309330130),(1310,4058499894839288782862),(1311,131957099716711),(1312,133056343752823),(1313,842272098110234792),(1314,1053965469784858720),(1315,7600567523956274872380),(1316,131957301846188),(1317,4612231018861204013112),(1318,8523364137141049614495),(1319,4611978786491785805853),(1320,123617277192009961460531234),(1321,69823878766432928203858114),(1322,517946946456313882),(1323,4612194984015730008106),(1324,716158662750707862),(1325,968361341596418201),(1326,8486484158686758821927),(1327,544759811656337900638982529122),(1328,4612235524110098858044),(1329,4612235521361185693788),(1330,113808983597127),(1331,102816753819802),(1332,1121528813870399654),(1333,1049405241550602296),(1334,1116979576859156510),(1335,9150639008432972570679),(1336,72544035606960258243346494),(1337,563012083009683516),(1338,37783433413511580656222258),(1339,125908511481958),(1340,563003285842771994),(1341,1116976274834137143),(1342,1080990362393010288),(1343,8892357580805304344770),(1344,33249260347934903093248014),(1345,995364245313847404),(1346,1067421839351578684),(1347,136904230830144),(1348,544971292731113504),(1349,3505174140419945267229),(1350,1058448728581857422),(1351,34760712756848120325087279),(1352,14429806742),(1353,7084261359569871495198),(1354,1116999922856960055),(1355,36876591447815424003498039),(1356,1067415241476407344),(1357,463901001410535438),(1358,4353683833214512390169),(1359,4464643520833666670617),(1360,102815948431406),(1361,96218677321870),(1362,14630510679),(1363,14698438810),(1364,1089984367642452046),(1365,6161892629037869097010),(1366,113810124955694),(1367,1058466323049865370),(1368,1049405241550372920),(1369,1080943079768596527),(1370,932352335920947295),(1371,1103448437078949944),(1372,1116998270905163831),(1373,972895730905194646),(1374,1013428127551529110),(1375,1094495120404332698),(1376,563012083009585200),(1377,1117015867320172727),(1378,1040449725315760270),(1379,842261101920100502),(1380,68917073748282960657318082),(1381,7084252354570109820987),(1382,4464643554372999766072),(1383,8966144560948835467414),(1384,1085485721589465289),(1385,118211594494102),(1386,8412728726839155589314),(1387,37783433413511580656353362),(1388,120410617782426),(1389,1067421839351775324),(1390,8412728729038447247554),(1391,981890284366291008),(1392,4243233079294842822703),(1393,1013431422864801934),(1394,4280162589091381600311),(1395,7969961829225159319755),(1396,8043645193034236928064),(1397,136902083346496),(1398,563009333425307708),(1399,1040449725315596462),(1400,113812541137055),(1401,1085491219147604166),(1402,14631485535),(1403,1035928531555958934),(1404,36574175471427834958241839),(1405,14631419999),(1406,1094477526070509718),(1407,1094477526070542490),(1408,117661570195551),(1409,963883579619401744),(1410,1080981572138434655),(1411,3505174138770073788433),(1412,563009333156601885),(1413,1094495120471548054),(1414,8375384821547146109007),(1415,1094498968963555482),(1416,1058466322915647686),(1417,1013430326775750810),(1418,4538335941879778246681),(1419,69517809969875489548386351),(1420,1094498968359362743),(1421,37783433278374451018612767),(1422,4612231017211601076286),(1423,70730278001252019864174786),(1424,614080525880423112216727371838),(1425,563012083009732682),(1426,292766964282286097),(1427,481939042305957930),(1428,3579064710501799034897),(1429,1040450275608486038),(1430,9150666051479267893455),(1431,515043509127709532471063355532),(1432,1040449725517127830),(1433,4353683833214512390166),(1434,1013413832088191132),(1435,549504031027224607),(1436,16107036719),(1437,963857189662777374),(1438,7600923336364719194145),(1439,932332544308986001),(1440,1099011914909311159),(1441,508966138433773641),(1442,7896026206651471315096),(1443,932347937874485393),(1444,508966138500882511),(1445,33249039131134402605867025),(1446,990912328639324365),(1447,941321049181347888),(1448,1085494518957400233),(1449,37783396502000237560561704),(1450,8486367051903113371681),(1451,614091710584567817325860544719),(1452,1040455773099507878),(1453,4612235521360850067547),(1454,4612122919274195189789),(1455,65893541556458751655157791),(1456,13624606903),(1457,986394433817034909),(1458,4612217503662866128958),(1459,3579091739248066830361),(1460,436884902009831455),(1461,69521204589670402503540930),(1462,1103450636370673756),(1463,4169450602749730758703),(1464,977334451762331680),(1465,1089997567486255182),(1466,127008962789574),(1467,36875705900513246224801823),(1468,914299450343252050),(1469,2515308503280075497729613917339700),(1470,4169401061505434845263),(1471,1040455771153162409),(1472,70126220951341723301773506),(1473,4464630033127280664598),(1474,1080990369439408224),(1475,114363102331063),(1476,1121529911972389045),(1477,614085967264501865862003212471),(1478,4612217503662664564767),(1479,1117026313418997970),(1480,3468402267055859392541),(1481,569520428081687583222958457026),(1482,3505174140419945242649),(1483,601710194387062244390360170690),(1484,1040450275608510671),(1485,4464548950739855573017),(1486,68917073748282960992985282),(1487,292764215570333721),(1488,1080983764786307162),(1489,7489941095562720534610),(1490,4280162597888548659282),(1491,563003285842886688),(1492,4501442453732627988506),(1493,4501501001627026833463),(1494,8375371313497647243346),(1495,37782879889577884168896591),(1496,7784949388054045876253),(1497,4612194984016132972623),(1498,4612235521359776063517),(1499,1080993118353596618),(1500,8966198612941531087050),(1501,118207567044691),(1502,9150566928848098377817),(1503,4464630040274307604542),(1504,4501537040870077489214),(1505,4464621029226359300121),(1506,2271889873848535090615370251567138),(1507,4612231017211802476632),(1508,1013428124329910414),(1509,36574175435380891769315345),(1510,544757697290793403921059741836),(1511,63775338472162517446254671),(1512,105565600006207),(1513,972895731106177177),(1514,7785075489943191248970),(1515,8929264583050610270409),(1516,68916704736828746720600217),(1517,74962366992199753001500882),(1518,1094503917571096749),(1519,13020627127),(1520,571997214891525551191091675330),(1521,9150675063626861068380),(1522,70124486732194071539032209),(1523,1008923972597653593),(1524,127008761258150),(1525,8265123232005697019962),(1526,833234654902837280),(1527,1089973926376063130),(1528,13020651674),(1529,127558852821063),(1530,4612231016109069262889),(1531,7785440296906305273947),(1532,37783433413497285260050489),(1533,1393962652810086960464033542832548501860614178),(1534,8855495625551522644155),(1535,8634067138824441004186),(1536,8855401009271242760281),(1537,2434178864865468816020628893401122),(1538,4612122919273658318877),(1539,8412710713539151020189),(1540,66498041368780108440174737),(1541,508960090113040416),(1542,8560329705972183711912),(1543,1089973376687325334),(1544,1121523315976560841),(1545,8412701696994047139994),(1546,8929070911221921120426),(1547,87971601760283),(1548,1080983769819603056),(1549,4169459592354651783182),(1550,1094478076094898330),(1551,716158662750642318),(1552,1044962122311327951),(1553,1058466323519676623),(1554,1058470170803519662),(1555,1040445877025063113),(1556,563016481593065532),(1557,123616834470152191827386402),(1558,136355683942519),(1559,297140974714950986839901093940),(1560,170161456621576387110593497139729249402946),(1561,1121529913046376658),(1562,8006855317922267128010),(1563,1058460275534569670),(1564,70730683825120790760251596),(1565,1085495067505197165),(1566,1974367),(1567,103916332564659),(1568,4612231018861204144216),(1569,133055538471123),(1570,74962256293719262833090758),(1571,941305654340223007),(1572,136355146326136),(1573,106665245892762),(1574,8966104026902922125513),(1575,972895731106570441),(1576,72543592520302671315025980),(1577,4353949547791886106646),(1578,4612235521360111566877),(1579,824246703410585742),(1580,15705358447),(1581,932333094467453073),(1582,1117024664621359281),(1583,436899747228549145),(1584,1053942376617959478),(1585,8043600124601765904416),(1586,1053955574717079606),(1587,1117006520397512823),(1588,4612231007314720849945),(1589,1094503917571096746),(1590,68010231737541454230691894),(1591,1053968769527701568),(1592,436896997979717657),(1593,837769594638655542),(1594,4169256928723025125408),(1595,123615100291544634567647238),(1596,4612230989720588820512),(1597,37783433282878050847334432),(1598,117269494144196338226946082),(1599,8412728729037172129949),(1600,292766414929133593),(1601,122105197422654854925770786),(1602,102816485294234),(1603,123707272855606),(1604,1094503917571219669),(1605,1085463728873414798),(1606,4611978784841914384401),(1607,1035927981598785678),(1608,1728679),(1609,1085463728604979342),(1610,1013412731167154318),(1611,936862535235526815),(1612,8634058125027915120782),(1613,7969961829223346978968),(1614,4501537039220809932831),(1615,62871485144761566481203340),(1616,869295894763380881),(1617,128106460790951),(1618,1523775),(1619,8671010152272834715817),(1620,3837386685927263756335),(1621,69823878752919380542677186),(1622,3505174140969633972249),(1623,3505174140419878133785),(1624,986394983640031391),(1625,8634112156677162000526),(1626,1094498968359354550),(1627,579425459663930110099156361358),(1628,4464594007628796518462),(1629,1094498968963571890),(1630,1094498968963571893),(1631,4612194960923368357905),(1632,14429905055),(1633,1040432681274695830),(1634,100615985487958),(1635,74959009054183119290556448),(1636,2039872),(1637,13020553358),(1638,113812474028191),(1639,13892968607),(1640,4612194960923368333329),(1641,1040455772025569454),(1642,436884901674221593),(1643,8043465016613079097377),(1644,119859720355930),(1645,4501523517975896342554),(1646,4169392038360845066257),(1647,8929093429220057890970),(1648,4612231017211802509372),(1649,8338914727845095194738),(1650,986406528377864306),(1651,1044962121573064870),(1652,4612122919274195460125),(1653,1040455773166624934),(1654,1017933926201901162),(1655,4612230989720387510320),(1656,4612113896129874362397),(1657,129207784546474),(1658,927828394320977935),(1659,1089988765688963158),(1660,65893541281724880130670624),(1661,113809185431582),(1662,8855274911783164182555),(1663,981902378725728346),(1664,7600923336362504347663),(1665,986391134678106271),(1666,12483739711),(1667,106664440488106),(1668,13020561583),(1669,810744701695393960),(1670,8412728724089973784721),(1671,9150679559526753444023),(1672,13020659899),(1673,12215107647),(1674,133055739805907),(1675,1117015867320197303),(1676,7896026205551489368087),(1677,4612194984015260295197),(1678,8634085101539662078048),(1679,1117026313418776754),(1680,12886196287),(1681,4612231017210728382493),(1682,4612194984015663161404),(1683,8486322025807343861928),(1684,132504036835392),(1685,36876591452328370553708631),(1686,3579091739247462580241),(1687,1080990368768385136),(1688,4612167956919938048026),(1689,1094503917571063974),(1690,8486466149785069477952),(1691,1094503917638443174),(1692,127008760971335),(1693,121510666354899),(1694,842269349196808334),(1695,14429708342),(1696,4612235510914348630042),(1697,309520977762821076142776508458),(1698,106115355115578),(1699,6936818038314403881103),(1700,96217938911248),(1701,1053962723422486682),(1702,120409074000031),(1703,113809185431598),(1704,8929088925066580467803),(1705,1581152),(1706,508963937866612783),(1707,106115288473719),(1708,436899747295928345),(1709,1008906383766847551),(1710,1089950282781990928),(1711,977347647512674360),(1712,118209916428351),(1713,106114550005806),(1714,107214665932886),(1715,10603716663),(1716,8670987648019868377263),(1717,12885418039),(1718,1058470170803527855),(1719,932351787238940718),(1720,36876591447815424607707186),(1721,67707889381463441189584961),(1722,1035945572509343772),(1723,9150679559526484951190),(1724,1040455772025569327),(1725,1058466322915647630),(1726,1013423729169260689),(1727,102265185591326),(1728,9150548933144977547322),(1729,136349643120727),(1730,1117015863091470423),(1731,1053910488633172043),(1732,12282150998),(1733,1058470169796796570),(1734,37783396492993587726237743),(1735,8634067138824709456076),(1736,4612231017211802509404),(1737,68917073748281861346967709),(1738,563003285842821152),(1739,4058576456583313965070),(1740,4612217503662865915963),(1741,508942495779250208),(1742,98968060395688),(1743,8670983144970063831185),(1744,123707541356602),(1745,120406858768467),(1746,73450914556265487358607560),(1747,9150675063626592624696),(1748,927820696397815889),(1749,37783396511001936975585312),(1750,4612231017210392829981),(1751,119860794867915),(1752,136355684065397),(1753,8486475169637231820950),(1754,16644980853),(1755,1089999768120082543),(1756,98967590600871),(1757,515045623493308057539496787994),(1758,7084252339176946802713),(1759,9150666051479267508390),(1760,136355751149762),(1761,1090003059340124272),(1762,1058452577610760367),(1763,1080993115735982255),(1764,1099011914909573335),(1765,4612194978516896579613),(1766,4612194984015327404061),(1767,6899906535768945041562),(1768,1094478076094898346),(1769,614066016520066948023932354590),(1770,1080993118353236138),(1771,1040432681274720431),(1772,614084153543460798323030212640),(1773,1581151),(1774,106113677910112),(1775,16242131067),(1776,16644989122),(1777,74962256293718161173700783),(1778,792729752356110414),(1779,14832771167),(1780,7896044216647773003834),(1781,8486430115490425069607),(1782,549472143847800858),(1783,128658296397871),(1784,981870484633411611),(1785,4058499894839288782865),(1786,391843957598109727),(1787,486447588594638895),(1788,8265123242997524987979),(1789,1058466322847604819),(1790,100067236380735),(1791,3948017612972643278879),(1792,128655343706227),(1793,517946396499173398),(1794,517946396499173414),(1795,4058549434985549742094),(1796,74960152869426874062430240),(1797,1094495120404390089),(1798,806213056735731741),(1799,4058639521273291726862),(1800,1117025764602888284),(1801,549472143847866394),(1802,128657893843040),(1803,11419342051820564747979923873103997478550475391008),(1804,797172872199274527),(1805,292766964819157017),(1806,68611041800172726217564247),(1807,8265069139324829949967),(1808,355810761995763743),(1809,15704998011),(1810,292764765259030545),(1811,10603716655),(1812,4501275802401721540637),(1813,7895909108658951888924),(1814,8486213926217247629345),(1816,16644989123),(1817,927841589534507071),(1818,1099011913835569335),(1819,1085463728873529489),(1820,4169428079254035374094),(1821,32342234076958386618327066),(1822,1013416029702013070),(1823,122408351372412926619615298),(1824,873804443132616861),(1825,1013424276105830489),(1826,128655344099469),(1827,133605830910135),(1828,118208171532312),(1829,123315045737123898500644930),(1830,1040438178900009135),(1831,914281307998478367),(1832,8670956117324985655441),(1833,788217906391629969),(1834,563013732679901244),(1835,914292853273387022),(1836,563014831990095931),(1837,562985691509096480),(1838,549504033107984443),(1839,4612230989720387510304),(1840,508966136890122288),(1841,531485236350664763),(1842,4612194960923368480800),(1843,6825858310556631916575),(1844,37783101309053013278023727),(1845,355820107844632593),(1846,549472143847866410),(1847,1080966173405634672),(1848,4612231017210392879163),(1849,4464621008333423632416),(1850,1089956879851757596),(1851,4464404833902378016800),(1852,15705260155),(1853,8043645160598039691296),(1854,9150404801458388541468),(1855,7600761188634916823101),(1856,1035883995898552411),(1857,1117012562409168989),(1861,9150674998198134308920),(1862,7084391996402779259034),(1864,18278852568534683501660366785822851103),(1865,391843957598208031),(1866,131955220668523),(1867,126457662529583),(1868,100063813394486),(1869,126458199982199),(1870,100615985487896),(1871,788225053955334286),(1872,711652309847171095),(1873,824254950418817166),(1874,4243161012903638130719),(1875,70730646499233745148035119),(1876,4464503914743112024095),(1877,896279553872953431),(1878,544992736429408312),(1879,131955220668463),(1880,9150404794861318774800),(1881,12885418031),(1882,70727990150057888049512478),(1883,8043428996612623147089),(1884,72542633163501801642131488),(1885,1080949679992610877),(1886,842272097908883610),(1887,70727916363081593211306012),(1888,8634058076091325112382),(1890,106113476198430),(1891,806211407535628314),(1892,515045322516465976012992290956),(1893,968374535937319054),(1894,66528373153880),(1895,1116992773615968284),(1896,8043744286519219970071),(1897,15571148995),(1898,4612231007314721300512),(1899,20771215915288153484462613428554760226),(1900,1116978477548445757),(1901,72845418363038630533013646),(1902,6863008500583537827867),(1903,66498483964537087903039633),(1904,66196547657538609962229900),(1905,131957099815024),(1906,1080992568060108912),(1907,131956026073200),(1908,8855491110951476633678),(1909,9150512902143969075257),(1910,136351656190009),(1911,292766964349526048),(1912,1117019162029252638),(1913,7600761173241754034209),(1914,65893541236683935987531798),(1917,864793391291850816),(1918,98967926169768),(1919,126456051982451),(1920,6862891410292029530143),(1922,9150666051479267721384),(1923,1053944575707963435),(1924,8966099522201434030248),(1925,16643973175),(1926,1117012566570098778),(1927,1117021362931589240),(1928,8043618171438351753274),(1929,12483256427),(1930,9150593986187843231944),(1931,1053944579600900150),(1932,8855491099955487432747),(1933,8634058076093405708350),(1934,136351656673399),(1935,128653464657950),(1936,4612194984015663063088),(1937,7600896314764337471503),(1938,1053968764628787306),(1939,128658296504431),(1940,981886983952359454),(1941,837768498281513083),(1943,14698373279),(1944,16241868923),(1945,131954348261472),(1946,1116994974384054330),(1947,1035947769452257382),(1948,1117010369157455950),(1949,73148055704835611693924414),(1950,8855301930079440609313),(1952,864774697848676383),(1954,1117024661198004336),(1955,1035927980054863896),(1956,711654513232846881),(1957,9150512885652569923662),(1958,74962256293718160435437736),(1959,9150422813660022513722),(1960,1035951073422860384),(1961,9150666047630171045977),(1962,16107036775),(1963,1116976278793887833),(1964,1116978477548707933),(1965,927827291655610446),(1966,614080524773717539839130951712),(1967,1080949679992873053),(1969,1053968769125048378),(1970,963853891463290969),(1971,106114751537264),(1972,614090802635468652944766500896),(1973,1053911039865389104),(1974,1035947775424913498),(1975,126458199507063),(1976,1117012568717582426),(1977,1080992567254687822),(1978,1053968767111782428),(1979,1053968771272532058),(1980,1117024663345487984),(1981,72544183180912846174797884),(1982,118209782210623),(1984,8486484127351483146333),(1985,8670987648569691291822),(1986,72543592520305420429623328),(1987,1094495670428688586),(1988,3947959048583220944927),(1989,1117026313419071698),(1990,1116994970424639603),(1991,1053965470590263392),(1992,2312459644815663473045342135771150),(1993,2312459644815663563120083932143647)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577932,get4 s2577932 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577932 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x38be112817703f1 0x1fd22b9c3850ae5 0x2943f14e099c12 0xc7c79787029d0b) (w 0x30ea18fce851c12 0x30ee33986a30b0e 0xc7c2128c590d7d 0x1c346c68710863f)) (q (w 0x27c3eb8b170fae 0x1554052831f1b16 0x13a452f431f884a 0x13942df8a8294bf) (w 0x3a9c3eb4a838b6a 0x29418f8975084a 0x17bc7c188aa962f 0x1f5c2aa86bf0bda))) (q (q (w 0x109418f8b1712ea 0x2a0a4bac0a51c12 0x31bc2f58869075e 0x213400b88750d7e) (w 0x155443d887f0c6a 0x18d41978a6090f7 0x217431a854b14be 0x5c42d886110ca)) (q (w 0xcbc62c8b1c865f 0x5bc2b98e3e94bf 0x6940d481f902b6 0x1a7c33683a30b5e) (w 0xcd461d84e50556 0x80427483f918f2 0xbd43f285330a6e 0x22644038db7121a)))) (q (q (q (w 0x297c430890511ea 0xaac2e84573865e 0x18dc16981a9066a 0x187c31285b10b56) (w 0x138c272842d0746 0x14dc2a584e9077e 0x219479389110a66 0x15cc484880f1236)) (q (w 0x2142169c5f3065e 0x1fb2197c85b0bd6 0x2a0c1d7870d0bd6 0x15543888635163a) (w 0x26c443d82d3194a 0x3824212831f12ea 0x26ba169c0a50e32 0xb4c24a831f9586))) (q (q (w 0x1c32169c52b014a 0x34d443445738bda 0x16be5538de08b57 0x2422169ce0905a6) (w 0x36c32688751b56 0x5d60ba890081b7 0xb4c7988ac3142d 0xfba169c0a50a56)) (q (w 0x16bc70445b194fe 0xf2c4d742d385a6 0x35ca1e5c0ab0fea 0x1bac43688d5137a) (w 0xb443dd852b0796 0xb4c29580a51586 0x2946a887f48797 0xc0469143cb8796))))) (q (q (q (q (w 0x1c6c38889b10fc6 0x13f43ca45af817e 0x51c70b45d190fe 0x26c43f183490e1a) (w 0x1eec0a3c7df0e22 0x399c14646378b5e 0x1f7c4d887e30e06 0x68c4c4898d02a2)) (q (w 0x125425289af1a2e 0x2941e585af0c6e 0x35020d1c2d30a56 0x1c444d889af0862) (w 0x2b0c0558ddf0fea 0xa36169852b014a 0xf2e16980a50b5e 0x51a11cc9d70471))) (q (q (w 0xc0462a41479e62 0x25640a984dc8b5f 0x12944d789891a2e 0xf2c1468147092a) (w 0xb4c29580a50346 0x17ac45641478aaa 0x233a0bac1750bca 0x36e32680db1d02)) (q (w 0x51e0a38e311bc1 0x1cf20d1c68d1169 0x1f8a146c121023e 0xb4e07c80e5128e) (w 0xf2e3f181191271 0x17ea26ecb5f1e51 0x18de0a380a505a6 0xe8c1d28c250e39)))) (q (q (q (w 0x33ec3f6837107ca 0x2411080f50056 0x1fd4090811f0bda 0x55c18f87e30e1a) (w 0x29407283cb0fae 0x51a110c0f90a56 0x18dc11080a50bf6 0x46438d4221828e)) (q (w 0xb4c3f180bd063f 0x2940a382210bf6 0xb4e3fc850c8443 0x322a1f2c0151429) (w 0x16b42fd4637807a 0x51e1108147014a 0x26ec72e4221901a 0x145e17a85168b5b))) (q (q (w 0x19b63e685271181 0x1a7e1d786f51621 0x1e22375ca251365 0x15ba37ac91d12a2) (w 0x2532235c6b908d6 0x15be47588f31b62 0x22ba403cad511f6 0x1692430c7cf0a52)) (q (w 0x65c521487b9b36 0x1eb244cc1fd03fe 0x1c0a482c8651516 0x1c724a3c9af0a4e) (w 0x1abc40289b114c6 0x1b0c4cb8b8692a3 0x5143fe862d139a 0x26344a38ab50aa6)))))) (q (q (q (q (q (w 0x25d62a78947156a 0x514361898d1aed 0x26264ba8553143e 0x2437581150e35) (w 0xd5455383f1017a 0x20144c6820b06a6 0x2bdc0a287d70fbe 0x333c6ed87e30982)) (q (w 0xfc64ea89751312 0x1eda260c1570b91 0x1fa426046eb932a 0xfc64ea814507e2) (w 0x137c27f86c3171d 0x18c40a2828116c2 0x27fc4c64281887a 0xa0621e86310502))) (q (q (w 0x25d638185290fd9 0x26263ea85291169 0xa061f881570501 0xfc638185230fe9) (w 0x148e24089cd07dd 0xa0457a808707e1 0x26545528d88932b 0x149c3e542818502)) (q (w 0x149c3e748bf917e 0x11ac4a649959186 0x16243e88a3514da 0x1b0c4d78a2f0a4e) (w 0x265445f8281028a 0x25362a58b2288d7 0xa042aa871308d5 0x148a235c9d1136e)))) (q (q (q (w 0x5144eb84df086e 0x148c1d1894c8a47 0x25442748d890a9e 0x20144d884670c6a) (w 0x2b9c26f45238e3a 0x148c361880c92a3 0x514388870d12ea 0x11ae1f8846b0502)) (q (w 0x54c0eb835f0bb5 0x75e1d785bd0b6a 0xa042aa852392ea 0x23ea235c3f108d6) (w 0x23dc47788ff1b22 0x14a4456499791e6 0x12345e345298f9a 0x285e5e388f6942b))) (q (q (w 0x28d61a9835507dd 0x120a521c6af0d45 0x22ca52fc35706a6 0x1c42463c8c70a4a) (w 0x2014406870d142a 0x2041674a159362 0x5444c68bdf0522 0x376c530c16102ba)) (q (w 0x2f8a541c46b13ae 0x15543898ae78d5e 0x330454184e90502 0x11ac66089d508d6) (w 0xa0657a81450d86 0x1b1c1408cc108d5 0x2dd46224281828a 0xd741a9896088d7))))) (q (q (q (q (w 0x1c4e0ab854f14c2 0x5143658a838d86 0x2bd60a286c70502 0x55c6754af7928e) (w 0xd545afc151162f 0x25d457b8281138a 0x2d86105860295ef 0x25d257acaf515ed)) (q (w 0x2bde57a81450832 0x273456a84371731 0x51457a840d13ae 0xfc4140856914ee) (w 0x2b043364b7592ea 0x106c3a0821707f2 0x1b2c3f18af512ea 0x26bc2938af7132a))) (q (q (w 0x10b45d64b87828a 0x18d45c3895f0b92 0x26bc51785270fa2 0x103435786b50d86) (w 0x26dc0a28af512ea 0x2dd65ba89cf15ee 0x2e6452f89c31a29 0x14ec140856914ee)) (q (w 0x270a5c3caf5028a 0x2e1c4db8a1f0f92 0x2dd44ba8af5028a 0x2d5c257891e936f) (w 0x29dc4db8af7028a 0x25d4140837b0ad2 0x33044dbc94707e2 0x2dfc29c4af793aa)))) (q (q (q (w 0x26dc6ed8a828a73 0x2bdc57a81450832 0x5445f442818502 0x2a0e35a8d5e936f) (w 0x2a0c2a380f90df5 0xa7431a814505ea 0x2bd65a68b1e9507 0x2b5257bc0731c05)) (q (w 0x137a5a6c3550752 0x175438e4b57986a 0x203438688050e22 0x326a2eac6b907de) (w 0x253438e46b98502 0x26c438688050e22 0x25d45af81450d8e 0x30c2714b7593ae))) (q (q (w 0x57c0b08b3496ff 0x2dfc4c6815305ca 0x2dd259ac9d7028a 0x1b1c36185d50746) (w 0x275c0a2897516be 0x1b1c5af85550a46 0x148e4eb8975028a 0xa043da8527106d)) (q (w 0x1f4629387d096eb 0x15ba291c523128d 0x2b542b088fb165a 0x15be0a2848d095e) (w 0x36c44778ba511d5 0x10b421b89cd11ee 0x10dc2b089cc91ef 0x103420c895f0b92))))))) (q (q (q (q (q (q (w 0x2cb447b8950970f 0x15bc5c385570d86 0x148c206841913ae 0x1f42291c14512ea) (w 0x15be4e78cf70c6a 0x2d7a291c523128d 0xfc23e8cb2d06b2 0x1b1c43045238a46)) (q (w 0x137c1d181451646 0x2e3c2a48523087a 0x14a44c48d8f06d2 0x2cd2294c523087a) (w 0x2d342a386b90276 0x137c51d81450a52 0x254209dc523087a 0x137c09d8af5169a))) (q (q (w 0x275c0a2843d1476 0x346209dc9470a46 0x1b0c09d45299d42 0x257c4ba413b828a) (w 0x251c09d8523087a 0xa742d2413b87e2 0x1ae652f8b5e8a47 0x12b447d889d06d5)) (q (w 0x17244cb4861895e 0x1ae41ba855506d6 0x1b1c29e8a5f09ae 0x13fc28084e90d86) (w 0x4ec4ba84d7828a 0x2b54626836a91ef 0x297a4a3c43d1476 0x251c718895f895e)))) (q (q (q (w 0x13fc28088f712ea 0x4ea47bc1450276 0x14fe47b81450a7e 0x140c3cd85270f15) (w 0x149e29f813b028a 0x51429f852316e9 0x1ad456688be8a47 0x23de29f89950ade)) (q (w 0x2c442ab8a6b0af9 0x30f429188f706ee 0x27444e186b50ade 0x13fc28087c906d6) (w 0x14fc50f81450276 0x148c3618a2e8a47 0x1692291c53f028a 0x149c2748aed0602))) (q (q (w 0x273c61e89950b82 0x19b409d81450a7e 0x24bc45f45278a7e 0x2c445dc854906da) (w 0x265429383af0b92 0x1f244e18501187a 0x5144e88a1f0276 0x1b0c29f8a2f0a46)) (q (w 0x1ad433a413b828a 0x4ec1f845238b12 0xfc629e81448277 0x212c3a38cbf1059) (w 0x1af475d83348a4f 0x4d43f1812901f2 0x1fb229fc1450276 0x201438e8009041a))))) (q (q (q (q (w 0x2192106c7d71362 0xbb451283011962 0x45439e456f8276 0x15bc08886fa8cdb) (w 0x36fc5e3870c8df7 0x57440281510f93 0x275c24689b10e22 0x55c5c748bf8aae)) (q (w 0x129c40688bf087a 0x5143638afb028a 0x1da437d871a917f 0x51425883ad017a) (w 0x4ec6ed87e313ae 0x159c6e48e8a8df7 0x1ad437d8ad50ac2 0x1f8c12d89d7091a))) (q (q (w 0x51414084b11bb6 0x218c5ca87aa8df7 0x1e1c1d680c1017a 0x1f8c12d86fb10c2) (w 0x12c409d82811bb6 0x2bec45f8145094e 0xa743ed43f187e2 0x1f8c45fc2810df7)) (q (w 0x3e467848f79bb6 0x25d666e8762925f 0x4ec099853f125e 0x18d4521453f828a) (w 0x1e0c3c285c10602 0x4bc29f87810f12 0x1d9229fc1450276 0x24be3d3873f19ba)))) (q (q (q (w 0x2c2c073c0e709c5 0x4cc497853f087a 0x151c3638129025e 0x376c3f1813b028a) (w 0x1a9229fc3f111ee 0x3724497c3011b62 0x15842b388ff0f42 0x140427f850306d6)) (q (w 0x514357853f09d2 0xfc452f8ddb0fc6 0x151c2318ac88a7f 0x96c041812f0146) (w 0x4ec14081450526 0x227447d8ddb0fc6 0x3e4094873288c7 0x4ec0a286bd0a8e))) (q (q (w 0x118c56e8ddb0fc6 0x118e47d889d123a 0x14fe1f881450a7e 0x39e09d80e7090d) (w 0x151c07c88f719e1 0xfc46ed87e3028a 0xeb406087928e67 0x1e843d4836b1506)) (q (w 0x275c6ed87e30e66 0x4ec09482810fb6 0x5142a380e7086e 0x2192399c3f10a7e) (w 0xdac1d680c11516 0x1f8c39988ff0f5a 0x3e44eb88f71bb6 0x39c21b813b0252)))))) (q (q (q (q (q (w 0xfc429f81450a8e 0x5142a380e7087a 0x24bc3d043ad87e2 0x376c3f186af11fe) (w 0x1f6c6578e488e67 0x2a9c4fe87df0e36 0xa04399836b090a 0x13146ed87e30276)) (q (w 0x28ec5ed8b6a8e67 0x140c399843d1c62 0xeb4274850109fe 0x118c1f8853f028a) (w 0xeb657d83f1028a 0x20c5e984d901e1 0xda421d8d8e87e3 0xeb61d689d488c7))) (q (q (w 0x14fe4d785251169 0x1cce088811b0e7d 0x1e8609d8ab513fd 0x3e4097825b149d) (w 0x4ec14081450d7a 0x243468d88d48d7b 0x1ea673a86351b86 0xc0475d85230f45)) (q (w 0x148e35787a90d4a 0x235651a8ccd0275 0x1df43ab8bcb0fc5 0x3e40978133026a) (w 0x245a47bc13b028a 0x1f8c36387a70d7a 0x514365813b0252 0x242468d87a28d7b)))) (q (q (q (w 0x35bc3eb492f919e 0x5124c4ca350276 0x2ae407c86bd10f6 0xa0409d87db025e) (w 0xeb44c481450d96 0x148e27985228d7b 0x21ee3d3891711a6 0x1ea635a87a90ce9)) (q (w 0x16243d489750f11 0x1b2c3f1887b125e 0x23423d4c1450d8e 0x1ea43d289110a46) (w 0x51436587e30d8e 0x1eac68d89148a47 0x1ea646b891d121e 0xeb443dca351bc1))) (q (q (w 0xfc61f8813a925f 0x1b2c3f1829d0a45 0x148e14087db028a 0x4ec07983b507e5) (w 0xec29187a892eb 0x151c63f83f112ea 0x1b2c3f1813b146a 0x1b1c1d68b2d0d7a)) (q (w 0xfc64978557028a 0x370a291c66d0ec9 0x1ad433b8679133a 0x2592336c1450d8e) (w 0x129c09d80f508fe 0x2cb4336447f828a 0x1f6c55c85570d8e 0x1ad60a286cb0502))))) (q (q (q (q (w 0x1e1c3b08b071051 0x2ae423f803b0d6a 0xfc424684b111aa 0x1f6c1d68a35125e) (w 0x1b2c3f182810276 0x285a1f8c6bd028a 0x23cc43d89971c86 0xfc447d88ff14ee)) (q (w 0xeb40a286c70d7a 0x1d8c5da873e87e3 0x7ba23fc6af1aba 0x37842aa81ef82be) (w 0x51451a86c716be 0xfc61d683f10d5f 0x10dc2ea83a913a5 0x151c0738b5f1bc2))) (q (q (w 0xfc451a86af15ba 0x39e1d681450d8e 0x3bb46e48c211b4d 0x15842b3856311f6) (w 0x2d345ab45d58502 0x1f8c2ea8add01ce 0x28d41f886c70d96 0xfca073c3ad028a)) (q (w 0xfc609d84e501d2 0x10ec58780c11969 0x36fa2eac13b0502 0x1af60a886b582ba) (w 0x20344028bc70e21 0x1af43868d831362 0xea41b581570baa 0x2b74363812f07e2)))) (q (q (q (w 0x26bc5528145146a 0xfc609d83ad01ce 0xdaa35ec1570d79 0xe043f485530baa) (w 0x51451a86c70d7a 0xeb407389af154a 0xe0435e8a148703 0x1b1c56e83f10a8e)) (q (w 0x2a941d68a35028a 0x39e2a780e7135e 0x25721c0c35d1bc1 0xd8c4d783750d5e) (w 0xeb657d8aa501ce 0x8321f8c47f0ec1 0xd745ff80e91996 0x1b1c09d813306c6))) (q (q (w 0x7ba074c1450a82 0x1b1c07481ef82ae 0x51407383ad06ba 0x1b1c1c08e1081d3) (w 0x1b1c0f7814509d2 0x51425680e90a8e 0x1e62074c0e706ba 0x2752106c79b0a4a)) (q (w 0x149445840e981d2 0x3ac55e4381918a 0xdd40a2813b07ea 0x151a075c0e701d2) (w 0x12b44a380eb09ae 0xd941b1835d028a 0x3ae07483ad01ce 0x4a407c8bcb1d75)))))))) (q (q (q (q (q (q (q (w 0x51409d81350fc6 0x4cc09483010e7e 0x51409d81350fc6 0x245c10b86f488ff) (w 0x11fc65644d78ec6 0x1b1c09a87e301f2 0xa0409d87db028a 0x4ec0a2812f0ed2)) (q (w 0x4bc07c84d688ff 0x4ec09a87e30266 0x24fc48a44d7828a 0x3e426b847f0ec2) (w 0x4d43f1825b0266 0x51414086c7025e 0x325c66941338276 0x39c09d828106ee))) (q (q (w 0x96c19c447f81d2 0x11fe0ab847e89af 0x37022eac11b0011 0x11fc073835d0aa6) (w 0x30f4073835d03de 0x126c23f866c8d5f 0x3ae35780eb135e 0x3cc01f8a291051)) (q (w 0x32bc08888630182 0x3ac42489150f56 0x3a409d828104b6 0x5142818c3d0266) (w 0x5142d28769075a 0x151c23f8a1481d7 0x30f4099814501d6 0x172457340eb8d5e)))) (q (q (q (w 0x151c35e84e90aaa 0x30f435780eb0972 0xd9c1d680e90266 0x514073835d06c6) (w 0x247c52f8a5281cf 0x20dc292883481d3 0x373443240eb8502 0x4ce3c9885d10be)) (q (w 0x39e0a286c301cd 0x96c49f43679bce 0x37821d6c2810122 0x201223fcafb0f42) (w 0x51457d85c98832 0x46c1d6466d81ce 0x3644263894c875b 0x1d8c3af8759098f))) (q (q (w 0xeb43b0875b0ea6 0x11fc2ab8b2d0836 0x39c0a28afb0832 0x123440343ad8cda) (w 0x10642ab8b2d081a 0x1e0a357c0e7028a 0x1e243bc87811a36 0x4ec094812f0eca)) (q (w 0x39c0a28afb0832 0x131c3c246f58fc6 0x1e243bf87790f02 0x10642ab8b2d0f0e) (w 0x1f8c1d680e7028a 0x131e57d847f1bb6 0x131c5ec83eb1791 0x1e84073840d0cda))))) (q (q (q (q (w 0x131e09d814515f6 0xb2c00c8083014d 0x131c0b581670efa 0x376c3f183ad0dea) (w 0x4ec140847f0d5e 0x39c0a284130836 0x2a944d78afb0f42 0x4ec55a84848033)) (q (w 0x85c5a780e682cf 0x514361801882d7 0x38c456e8af48033 0x39c0a28e0b087a) (w 0x30f440243ad8032 0x297c29d89d688ff 0x19b610b8748898f 0x1da412d8cdd07e1))) (q (q (w 0x2b74686839117b2 0x13a41e784ff0a06 0x39c09d8281028a 0xfc61d6847f0032) (w 0x85c66e8cef0edd 0x1abe14087db0012 0x164c0a886b506fd 0x5143578083019e)) (q (w 0x22fc2f980e70276 0x13941e383b28d5f 0x1eaa1d9c01901ce 0x1abc3b0886319a2) (w 0x34341d980c1017a 0x5141f88af5086e 0x155c00c80e70276 0x514263847f075a)))) (q (q (q (w 0x5142d2801901ce 0x15bc5ec8cc6875b 0x1eb41c88763022a 0x13fc2818add1a1a) (w 0x39c09d8145079e 0xa04425889f0032 0x454686876287e3 0x10dc05e87ad120a)) (q (w 0x4ec0a28af50766 0xa7444f801901ce 0x24741f882811096 0x3041d9447f875a) (w 0x6409d83f108fe 0x376c3f143ad875a 0x2b721d6c54f075a 0x514209853b02ce))) (q (q (w 0x10dc4a8416781ce 0x10343d0836b15aa 0x59c07381450826 0x32ca0b3c3ad0032) (w 0x208401f80f30182 0x23ac2a588f715f2 0x23cc6e487111842 0x158c47d883f11de)) (q (w 0x10640b385610ace 0x4ec1408145075a 0x514361801901ce 0x23cc44b836a82cf) (w 0x34346688b02875b 0xa74237838108c6 0x2c0400c80e7028a 0x16940b388bd01d6)))))) (q (q (q (q (q (w 0x26bc106852510a2 0x5141d980c1017a 0x231c1b380190276 0x14fc0b38c3d160a) (w 0x39c2e480eb82ce 0x11bc42e420d828a 0x10ec0ab8cb48703 0x275c0738281139a)) (q (w 0x5ac3f143b3828a 0xecc47787571bb6 0x3ac20d83670032 0xece10680e7028a) (w 0x39c20d816b0011 0xe04486416b828a 0x834075829d02d6 0x1f8c3ed8167135e))) (q (q (w 0x20341d982811bb6 0x151407941679362 0x30427283e907ce 0xd9c00c813b02ce) (w 0x32d200cc0e701d6 0x29ca075c35906ae 0x1b0c00c413b85ea 0x1b1c0f74019828a)) (q (w 0x644eb814502cf 0x7ba0b5c36715f6 0x51420c80190f42 0x5ac55289af01ce) (w 0x106420680190982 0x66073814502d6 0x1e4a073c7330a45 0x210a0a2c76f0222)))) (q (q (q (w 0x6435f416b8ca2 0xa06290885c841b 0x242a1b3cab9105d 0x218a1c0ce950bc2) (w 0x314446843b39512 0x1e2c17d87ce87cf 0x1e4a17dc7c30f9a 0x2154428885d097a)) (q (w 0xfc612d833487d3 0x1cfa209c0b10a41 0x1efa20cc10901fe 0x2dda237c7c31d6a) (w 0x1306216847f8032 0x131e417865b10e9 0x36ca291c0190f19 0x3c3435f4525810e))) (q (q (w 0x14fe32d84988a77 0x37e42a2c7370f89 0xa744d0456391be 0x15be59e88a48acf) (w 0x169646f810d10ed 0x3dea2e4c10d10d9 0x237a357c86905ea 0x1ad643788e10276)) (q (w 0x14d237ac5631195 0x37fc3e747338032 0x17262e487c28e7f 0x1cca3abc5a50f99) (w 0x24723afc4010242 0x1df63f2884b1512 0x26123c2c0ab0a41 0x3fc3ce479b8416))))) (q (q (q (q (w 0x3ec3dc47a18f86 0x1d9207dc7950ee2 0x645c847a9820a 0x6400b853a8fd3) (w 0x208600c8e5c900f 0xc1c3eb89850e39 0x3e404180f50056 0x3d1c08f84c69053)) (q (w 0x20fe66b886c906f 0x14ca43dc01916e1 0xbd41f348b18032 0x1abc45a48bd90da) (w 0x5ae0b5890e917f 0x147a39fc73f11a5 0x41443348c5821a 0x23565d88b6a918f))) (q (q (w 0x23de00c801716c9 0x15441e987f90a25 0x3b3c24c48fb972e 0x1a3c11d86a8920b) (w 0xbd405884130f9a 0x148443b44138032 0x243632d820c8d1f 0x24be1b183650a19)) (q (w 0x1d5249fc0191a59 0xa36146877b0236 0x243a4a3c11f137d 0x6447b86511c76) (w 0x25463608de0929b 0x14fe45a853f1211 0x257643485e710ed 0x21da4b2c0191381)))) (q (q (q (w 0x11ba4bac7b91bfe 0x26263e587b50cb6 0x642998bf916d1 0x265e2e488ca932b) (w 0x2e5c2a883d305a5 0x2676763862e85a7 0x273643485eb10e9 0x121a4e7cdff11bd)) (q (w 0xbd44ca49d197aa 0x28562a48f8a93ab 0x16b250bc9831041 0x287e00c85ad85a2) (w 0x20d2514c65b1071 0x1efc45986511982 0x290e51d8be0945f 0x294a527c019175d))) (q (q (w 0x28ec24185090a16 0x293c584842d1d9e 0x13a47a2816b0b82 0x23dc5178cc11477) (w 0x10b45214a5392a2 0x1f34284850b149e 0x23dc5178a5305f6 0x1aba17dc95109d2)) (q (w 0x13045214a2f89d2 0x378a529c5090a16 0x104c3eb8a6b82ae 0x294c16889bb09d2) (w 0x254416889bb09d2 0x28bc51d868f01ca 0x13a417d80b911ee 0xbee4a882d11376))))))) (q (q (q (q (q (q (w 0x260c530847f1de1 0x1fe45c7842d1042 0x26ec27482fb0aa6 0x254427488bd05a2) (w 0x3a541c088ac85f7 0x1a3e00c85ad0827 0x28be7a28a7302d5 0x27ce4f98dff02d5)) (q (w 0x254420982fb0d99 0x277251dc6cb05f7 0x1d0a529c019014a 0xe340c6819b1016) (w 0x170429886011582 0xbdc17c83ff0ad2 0x283c4c18f4502d6 0x294c00c80a5145e))) (q (q (w 0x26ec2748a3b0d1e 0xbec4a8841305a2 0xbee2168ba28337 0x15443fc8b8f176e) (w 0x180600c84e9124e 0x645ed8bf71771 0x2dac5d887a28d1f 0x1934274881b11f6)) (q (w 0x25440cd8601143e 0xbec5dc4a3b8032 0x23cc4818bdb05f7 0x290a479c01909d2) (w 0xbee00c84e905f6 0x223c474801717f5 0x31fc1c188750ff6 0x26ec27482fb11d6)))) (q (q (q (w 0x142428588f305a2 0x180450f864d1476 0x1922447c9510336 0x2fa42448169050a) (w 0x2e5c2a883790bb6 0x21cc506887518fe 0x28ec285888f05ea 0x66c3008a1f0c9a)) (q (w 0x23543d5487392a2 0x66c274881b11f6 0x2672447c01910e6 0xbd431984c10172) (w 0xbd427486a509d2 0xbec4c18a610fa6 0x21f444785090a16 0x26ec3008a1f10e6))) (q (q (w 0xbee0cd895105a2 0x130600c89271cb9 0x237406d8cc116a9 0x26ec26089830c9a) (w 0x145c3e940db85a2 0x20844c185250983 0x249c06d88e510fa 0x26ec17d892f05a6)) (q (w 0x36e0cd895105a2 0x249c2d642fb8d96 0x25440cd82fb05a6 0x2944c146018032) (w 0x36c17d82d30c02 0x397206dc0190336 0xbee00c88a30bc2 0x19344678a85172d))))) (q (q (q (q (w 0x26ec27482f505f6 0xbee46b88d305a2 0x16b2300c6cb05a5 0x254446988a30bc2) (w 0x233c326801901b6 0x235c17d886d0c02 0x36e4a8819b01b6 0x66e4a8841311ed)) (q (w 0x23ec169856518fd 0x36c0cd8b970e4e 0xb444dd801714e2 0x1aba0cdc01912a2) (w 0x36a17dc2d11376 0x29cc43b45658d86 0xe343a145ad90f2 0x1c9e290871c8c03))) (q (q (w 0x1f9463d818b1805 0x5c458844b1cb6 0x112e35386a50b8a 0x112c07c89ab1e79) (w 0x29cc470880311e2 0x352460f444b8c2e 0x82c10b87d70eb6 0x47c414878090e7)) (q (w 0x242c46f88730fca 0x26ec39380ab0896 0xbee17d85ad05a2 0x14c45d9818d0c01) (w 0x21dc43783ff1582 0xbe43f0886910f2 0x112e00c82f505ee 0x14c6330856905f6)))) (q (q (q (w 0x1f322d6ca730e7d 0x16b44858877118a 0x112c29886f5117e 0x15a42b2850f05a6) (w 0x254416889bb09d2 0x20d2298c0db0cc2 0x210a2d6c8ab0cb6 0x131a300c9010cb6)) (q (w 0x7bc17d46f585ea 0x36c330895109d2 0x149437a85650a1e 0x159449785310336) (w 0x10b423f87028337 0x24bc29884e916d6 0xb444dd85650336 0xbee083851e8337))) (q (q (w 0x1496481865b1089 0x66e06d86c50335 0x13a42b282d31179 0x36ca298c19b12a2) (w 0x1ccc2e4883f0106 0xffc497853109d2 0x234c45185651196 0x36c36289510336)) (q (w 0x1264347891081b7 0x26c20cdcf1d11fe 0x293c47740db81b6 0x159607f87a88a63) (w 0x1f6a2e4c53d01b5 0x3c40558ac3129a 0x1f12091c1230106 0x25d46d585d9139e)))))) (q (q (q (q (q (w 0x21f426088e48bb3 0x48e09188f70bb2 0x48c260c5e70e39 0xb4c28784e90fda) (w 0x1724497845d0986 0x2b0c403412381b6 0x48c45188d10bce 0x172416982d11376)) (q (w 0x176668e88e08247 0x17645b38bc10f05 0x3cf2347c0190d4e 0x242a37ac8b114e6) (w 0x112c35a86f516fa 0x198425b86c10d5e 0x13a42b482d30246 0x36c24682d11376))) (q (q (w 0x1dd2091c0190b92 0x64452886916ce 0x14cc66088368897 0x5c27482f50d1e) (w 0x1a3e00c84b7091a 0x3e441b802b1d95 0x20841d288b10e6a 0x1ad4347887710f2)) (q (w 0x48c22581750d82 0x12342e48de1096e 0x13a416889bb01b6 0x21b45b388ca8247) (w 0x13a4091844b8ef2 0x378425b85c9091a 0x14ca091c01901b6 0x13a42468563056e)))) (q (q (q (w 0x13a4091844b0032 0x378425b85c9091a 0x332a091c01901b6 0x1b040f7444b8072) (w 0x48e6f081230ac7 0x130c041878501e1 0x237c45281270d8a 0xe9422e84e90a8a)) (q (w 0x143c46588a511be 0x1c9c3f64545925e 0x1abe36484128d1f 0x2ac357868f0a75) (w 0x4e4052808301e2 0x29459041398032 0x5c16889bb0246 0x27cc410453b8032))) (q (q (w 0x130c09c80a50a76 0x143c091892f08ba 0xb444dd80db0b92 0x4e600c84e9002e) (w 0x228c7868bc119b1 0x26ec00b80a50272 0x1abc06d85c90a8a 0x1b1400c82d10246)) (q (w 0xffc46941398246 0x1b2449344c39146 0xb444dd80a5142e 0x4e416986c50032) (w 0x1f3a091c1230b92 0x14cc5e08783020e 0x1cfc48541398032 0x151651488ce8a77))))) (q (q (q (q (w 0x244448e8cb91211 0x12dc5b387888d1f 0x1234274887f1bc2 0x36c2e4812311ce) (w 0x2f0410340db8032 0x26ec00b80a51e3a 0x48c47388b505a2 0x48e00c80db0b92)) (q (w 0x48a103c65b1095 0x134206dc0db0d8a 0x4243a741238032 0x3da22e4c8690f7e) (w 0x3fc3e246af8032 0x1ad64ad886f0f3e 0x1bd645285e711bd 0x1f3a393c01912ad))) (q (q (w 0x11fa39ac7bf07fe 0x21ba39fc42d0d32 0x20ea146c28d0572 0x3bcc43442b98cb6) (w 0x21a46ac87748f0b 0x22a424c88ee8f53 0x16b45e7862a900f 0x20a600c85530c02)) (q (w 0xd84718895f0a19 0x36e06d883786be 0x21dc3ca84bd0f71 0x1b1c287483f90d2) (w 0x4ce099884c90e7 0xfc600c83f11381 0x3aec6368e731db1 0x244425e87d4911f)))) (q (q (q (w 0x1c6c0888768917b 0x1d9c088878a917f 0x1e6207dc0fb0aca 0x11bc26880af1d7e) (w 0x11be00c89830dd2 0x1f8c49c83011361 0x7c41f882ed1896 0x39fc45a45659982)) (q (w 0x22f618088bc91ab 0x1eb43d283a51321 0x341c0d288d5117a 0x223c75d82010fae) (w 0x7c441f83f109ae 0x15940c0841309d2 0x4cc28984131cf2 0x150427480db10e6))) (q (q (w 0x7c44b243f18a1e 0xfc407d88bf1982 0x104c73c850f0a82 0x13a406d88730266) (w 0x1c746e687e287e3 0x3c440289391362 0x143a097c12f0106 0x104c78d44d78a82)) (q (w 0x28bc78e488f8032 0x3b3c35f488f911e 0x8545a98b228d7f 0xbfc54483a514c6) (w 0x22f43d687ab0f4a 0x223c6368ebb11aa 0x143c27481f1107e 0x15ec6bb47ad9cf2))))))))) (q (q (q (q (q (q (q (q (w 0x92c04282910912 0x4bc25885690f5a 0x25ca3d6c4e90a1e 0x2dac216846f1a1e) (w 0x206c26b87ad0aa6 0x4bc25885131cf2 0x21cc06d813307e2 0x1f3a237c4e90a1e)) (q (w 0x3fc3ea87cd1b9a 0x1e6448287a48f5b 0x3e40f8883f0f5a 0x35dc2bd837e8f33) (w 0x92c04282910912 0x12c4097846f0f32 0x36c274813307e2 0x4ce439850f1036))) (q (q (w 0x2174432880910bd 0x159464d43f190a2 0x235445e86be88df 0x11bc097883f111e) (w 0x640f884131cf2 0x2f4c45f8964825f 0x135c0f8812f0f32 0x129c2a483f11c6a)) (q (w 0x4cc22b84610ff2 0x13a473c88730826 0x2e4a097c50f01b6 0x54c2dd413388ae) (w 0x144c1f8c3d30792 0x206c28788fb0266 0xc7463a412f825e 0x20c4fe80f088c3)))) (q (q (q (w 0x3fc08887c30ef2 0x13a443983e688df 0x21b446c879d0602 0x3e423044d7825e) (w 0x159423784608acb 0xf4c1e48a070fae 0x1b1c09988d30a26 0x21b418084d711f6)) (q (w 0x4bc46c88550f3a 0x1b2c287881b01b6 0x14fc425412f8a1e 0xa6c42241339222) (w 0x1b0c09743c98f06 0x6c46ce412f8a1e 0x54c71b43d38492 0x135e00c8b4a88df))) (q (q (w 0xb9a287c0191bb1 0x163a174c2e907a6 0x80451843d3931a 0x159600c89d08a7f) (w 0x20ba267c019099d 0x15ee68088751536 0x23722ddc0bb14b5 0x285440442b98572)) (q (w 0x219442f8a4f085a 0x1afe274885110ba 0x1e6600c87b11ef5 0x242c268894117f5) (w 0x1ffc476890f10ee 0x1e640cd85231126 0x15843148c7f0706 0x10b4285850909d2))))) (q (q (q (q (w 0x8ec37344d18032 0x22cc41a879918fe 0x158627488a910d2 0x66c29889b718fd) (w 0x290c21684d10ac2 0x6042a0853d03e2 0x1b34285850909d2 0x4bc73c89510d7e)) (q (w 0x30ac560418181b6 0xbf4591854d0e3e 0x215c1d28a7307fe 0x2164432884d10be) (w 0x15a43ee885110ba 0xc342d08ebc8337 0x55c3218d1101ae 0x36c30b84e90336))) (q (q (w 0x4bc0c086c312a2 0x13462ec88e68337 0x1f5c298c20b1e41 0x2194426885f10ae) (w 0x344429ec85110ba 0x35c1e945418d86 0x66c361853d0a82 0x254409780db0302)) (q (w 0x66e17683e68303 0x60446c88551a22 0x6064a880db09d2 0x1f7c1f3c3091a21) (w 0x606097818101b6 0x214442e8a4f10c9 0x10b4688853d89d2 0x6042a987f9171e)))) (q (q (q (w 0x171c485454181b6 0x1a9c35287ff121e 0x367424c8383030a 0x3dec3478ec118fe) (w 0x2d044c181f1100e 0xc3406c826f0c92 0x39e427482ed0616 0x10b429e85410aa6)) (q (w 0x6042a987f9171e 0x36609780db12a2 0x36606c89510d99 0x362137c2c51471) (w 0x4bc06d853d07ce 0x154c3fc8b8f085a 0x13a40cd40d98302 0x36442a88d91a22))) (q (q (w 0x1b0c06cc95101b6 0x14cc2dd856e8337 0x22ac5a18c310f52 0x220445a8ee9115e) (w 0xc2e00c88a5114e 0x20a21f3c0bb17e1 0x14942e08b6d1cf2 0x1ba42098e79041a)) (q (w 0x237c30081388a67 0x14f632d8bc08273 0x242448b88e71096 0x123425b81390a66) (w 0x2e3209cc6e91cf2 0x10b44c485230c02 0x1ba409c8b6b0266 0xc2c497841307ce)))))) (q (q (q (q (q (w 0x154c3fc850d0772 0x198406d87df0336 0x39e44a8818101b2 0x4ce2748617025e) (w 0x92c12880d71431 0x4cc2a9867c8273 0x1b140c080db0fbe 0x14f441c413381b2)) (q (w 0x66c4658139058e 0x228c73c812f0d8a 0x2154467895111a6 0x60406c80db0266) (w 0x36e00c814681b3 0x2daa097c2011a0d 0x3782099c45708ba 0x5c442241398d86))) (q (q (w 0xfc428641479206 0x24bc06c82d30266 0x12f443b40d98272 0x85c51841338f2a) (w 0x60675c88688273 0x66e3c581150e81 0x2292097c12f0671 0x4343e942518f0a)) (q (w 0x318441c42c791ca 0x21a451887be85a7 0x6434a878c8617 0x29600c80a487cf) (w 0x66a06cc83701b1 0x2aa4459419b8832 0x194432b891887e3 0x211c32588488833)))) (q (q (q (w 0x179c48744198832 0x179c488445d9166 0x364c5eb44bd916a 0xf6429a450d98fe) (w 0xf6600c84d30032 0x134a291c0190a6d 0x6423b44d38032 0x11e600c847888ef)) (q (w 0x135223ac01908e9 0x6423944d58032 0x14ce00c867088e7 0xf8a1f0c01907c1) (w 0x6451343e38032 0x144600c85108a6b 0x2eaa29bc0191639 0x645df453d8032))) (q (q (w 0x153600c8c048a83 0x33a22b0c0191b31 0x6473145c78032 0x19c600c8b648bb3) (w 0x1aa205ac0190169 0x6472c467d8032 0x1aa600c8e908d1f 0x3d7235fc0191119)) (q (w 0x6416d46e78032 0x132600c84c885b7 0x284a02fc01900bd 0x6479d46e98032) (w 0x1e1600c8b5c8e3f 0x17e238cc0190e31 0x641e145f98032 0x6600c82208787))))) (q (q (q (q (w 0x8863bb85290f69 0x11da294c4f30fd1 0x10b423a477780f6 0x14a61d285288f17) (w 0x2a9a3c6c1030e95 0x10c423c47998186 0xf9a3d6c3710f53 0xea44e243e789e6)) (q (w 0x1fa60b78a3c8f63 0x1fe610583a71b35 0x9ce35586b704e5 0x1432403c4e90e65) (w 0x128c387450d8a06 0x13bc49f4809893e 0xa4c72687d69037 0x155a414c461066a))) (q (q (w 0x8740fc8b590366 0x20fe08d8932906f 0x1812439cd090fad 0x22062028733078a) (w 0x1cca446c03707c5 0x1162447c3fb09da 0x99e145848704ce 0x1a22cc3ff07c5)) (q (w 0x2fc6e7400780ea 0x224e1fc852280eb 0x2f920f3c18903cd 0x5ee0bd859d057a) (w 0xaf605d812501e1 0xf0e35986b70785 0x323a1c18f0e85 0x99c342400d83ce)))) (q (q (q (w 0x99e246852283cf 0x83245ec5e30419 0x178410648eb8bde 0x23ce1498bde91df) (w 0x383a47bc31d0419 0xc0423048fb806e 0x241609680f091ff 0x2c4248cc5e311ed)) (q (w 0x13221c9c3990726 0x224a264c5e31c4e 0x4a4563492f891a 0x125c575887c9267) (w 0x32641fb493f8936 0x253606d887c9283 0x302a4a8c1b7191d 0x5f42c24957892e))) (q (q (w 0x257e11e8e9292b7 0xb72374c4f30dd1 0x1fc3d449658156 0x25ce4af883a8f53) (w 0x336a134c2691829 0x166476949758746 0x1dc403d882e8b33 0xd9e12d83669313)) (q (w 0xb724c8c2f314a9 0x297c442499d847a 0x26de7698b809357 0x237a4e0c0b909a9) (w 0x4145cf49cf8bca 0x27ce79b890893a3 0x21a2503c1b7025d 0x15444934a139dd6))))))) (q (q (q (q (q (q (w 0x6cc74f4a158826 0x285e2858ede8367 0x135a50cc4e91161 0x148a26bc3a50bce) (w 0x17fe33c83390bfe 0x8da1f4cbeb07d1 0x8320b4c16502d2 0x82c4e84a1f8d12)) (q (w 0xfd41d48caa944f 0x832514c96707e6 0x177c1064a2f8bba 0x290e0c68bc49477) (w 0xfd2527c5e90419 0x17b41064a538076 0x25ae2f6896a94b7 0x1c3a4b7c96f10d9))) (q (q (w 0x1482531c48f0926 0x17ac10644f389e6 0xe942f383e08a43 0x29636280a494e3) (w 0x332a541c5df1041 0x1e844364a85807a 0x12e625c85468f43 0x2a2e431829d1099)) (q (w 0x2a960af815d046d 0x2a1654286c70d96 0x348442a87a112dd 0x21f407f87aa92df) (w 0x2ad6327820c9553 0x2ae646980b910bd 0x1732561cf4110dd 0x283c10643c5878a)))) (q (q (q (w 0x283c04389ea8b9b 0x2b2674987c4958f 0x1dda566c6571041 0xe64215449b8936) (w 0x1dde32987108733 0x22c2573c2ef1855 0x1fc23c4aeb892a 0x2bd635681e895db)) (q (w 0xdc57a82d51365 0x2a6654c85b485ab 0x355257ac20b0c09 0x13341f04af98416) (w 0x7ec0c88968899b 0xa6c54e4191836e 0x804105834e95f7 0x1c343bb820c869f))) (q (q (w 0x2c0610f8d9c8eef 0x31642f68d6d1031 0xd540ab85690eee 0x1ddc516870c8eef) (w 0xa1412580a51a42 0x125c4df4777931a 0x2a9c3fa86c30c7e 0x92c388898d00e6)) (q (w 0x331474e80ed1607 0x1ddc343889e960b 0x1dde4c6824b0e22 0x47c2914b05960a) (w 0xffc24b87e3160f 0x1b0c445405f80be 0x331474e898d00be 0x377a02fc7770fae))))) (q (q (q (q (w 0x1b0444b4b09927a 0x220a02fc98d00be 0xd541a9805f07ee 0x2c0a02fcb05131a) (w 0x331474e81ff05c6 0x2c14142805f0eee 0x1dde411820c80bf 0x1dec3e281051585)) (q (w 0x28dc46e42b7856e 0x22c46d18474946f 0x2c0e1058ac09587 0x832582c6550e21) (w 0x2c141064b1d9bbe 0x21ae77a886a9643 0x8321e8c3c707a1 0x30044704b359d66))) (q (q (w 0x2d062f18b34967b 0x8325a1c1b70b6d 0x232a5a5ce2302ea 0x10c43234b4f8d32) (w 0x22a4441836a96af 0x220a454c4230836 0x13bc3544b5d946a 0x119c0ab82d896cb)) (q (w 0x2d9e582824b098a 0x48c2e087150041 0x11a46188709099e 0x147c2028407091e) (w 0x195435587331162 0x197441e88310c9e 0x2124360884509de 0x19745b3883b0c9e)))) (q (q (q (w 0x180c1c587428043 0x2124361802088d3 0x86327865d16ce 0x64e0c98a6713f5) (w 0x2d62384cde91161 0x843ef471582fa 0x3946b3820c8043 0x2d9e66787029063)) (q (w 0x148a5b4c31b1991 0x3e44c58b691e96 0x4b409a88a50262 0xc6c3f182711c66) (w 0x1f8c3818b670d92 0x253c3b5498b8636 0x207c093878f01f2 0x5c40a81f1026a))) (q (q (w 0x20ac18d87e304e2 0xc6c3f18d63064e 0x1dae381898b064e 0x1f6a3c7c0a51d65) (w 0x2d9c3eb878f0ed6 0x294690476b8fda 0x394689876b01ca 0x1e3e106876b8ed6)) (q (w 0xf1e1fb83c707e9 0x384c23f861b0dc5 0xfd223fc4ef0172 0x17c14746e3807a) (w 0x205608e852280bf 0x64a40fc4950a45 0x2c620c9caff03a6 0x74e0a9815706ae)))))) (q (q (q (q (q (w 0x30724a7c1571c8d 0x92c14582910326 0xd2e355834a8327 0xa22170c2e11a0d) (w 0x4ac078405f80be 0x2c7a4c5c0c10106 0x2c7e686841b086e 0x2d9e38e86891361)) (q (w 0x2da6426869710ed 0x2db611882c5068d 0x1e543dc80fd0e95 0x43447340fd8336) (w 0x66e2d2868910fe 0x21821c0c3d70701 0x107c45445a5894e 0x5060a08b6c90c3))) (q (q (w 0x5ea446c5ef1119 0xc9c4b5417b8466 0x22a609f8a168467 0x29d24b5cb290ed5) (w 0x1a644e04a178c96 0xc7618e899894eb 0x2daa4ccc65d15d9 0x20746904aed94be)) (q (w 0x98e131876a903b 0x7b20f4c32b03d1 0x1a4c7094b298656 0x2a062f68a8096d7) (w 0x24c2194c32904f5 0x52c0d6432b8656 0x24c62ad8a42835b 0xb52290c6590a41)))) (q (q (q (w 0x1f9c3b542d5802e 0x290e01f8cb68fcf 0x1322354c0170d51 0x1a4c23f44c981ca) (w 0x1c7e168871e88ff 0x18f2333c6b70ccd 0x5c000463d8662 0x106c01d83f28003)) (q (w 0x36e33080da96db 0xc7250bc687142d 0xc9c540431d8bc6 0x4e608481389503) (w 0x1c7a264c1070991 0x1acc333471f802e 0x605c80008ccf 0x210a5b8c6cb11cd))) (q (q (w 0xdc3eb4b759d32 0x2df67b28c0a96ef 0x27f2195c2090655 0x29625c0c71d0d2a) (w 0x1a5444a4a59817a 0x2a4c3da46959112 0x2e1e4dd820c9527 0x2e36473868d10ad)) (q (w 0x13f427289bd0f25 0x1c6a5c8c4c509d2 0x275a3c2c9b10f0a 0x2e4e3cc8aa701ae) (w 0x215a5cac1550c5d 0x2ba4099440b8816 0x4ce436886f10d2 0x3484574c0a51a25))))) (q (q (q (q (w 0x2e66345884a972f 0x21920eec1dd01bd 0x1f5448888d9029a 0xab4431414d916a) (w 0x19441064b9f8ede 0x1d2c3f287629747 0x17047304ba58e92 0x228c05c88509757)) (q (w 0x3d3c6054bad8f7e 0x215c32d8726975f 0x2ec646588dd1076 0x2ece436868b10fd) (w 0x5c45dac0770651 0x2efe6c388d89773 0x1512103c2071211 0xb1c43e4bc1916e))) (q (q (w 0x2f1654987d2858f 0x2452545ca8b1059 0x2f1e4228879053a 0x216a5e5cadf0419) (w 0x386a5e7c82d0cb6 0x3d3c5d34bd585ea 0x1d025ebc66110aa 0x2f863dc87cf042e)) (q (w 0x1dd25f1ce1f0f89 0x13bc45a4be59242 0x2f965f2883497d7 0x2e9a5f8cbd510dd) (w 0x60c0fe4bf7891a 0x1e4c18088648307 0x2e6452e4a25944a 0x1f5252ec9f302e2)))) (q (q (q (w 0x228a5ccc7c30d16 0x8945804beb97d6 0x22cc2f58906844b 0x4dc01380e09603) (w 0x13943fb84e697f3 0xd361dd834c8fef 0x16f21ddc02b1501 0x21b20e8c5b503a2)) (q (w 0x17a44104bfb9b2a 0x21e42ef887497ff 0x300e49689689803 0x301648b85df1211) (w 0xb7417a823d1235 0x1a4c423491b9bda 0x1a4c44d4847905a 0x31cc425489b909e))) (q (q (w 0x307610587d6982b 0x307e47e868d10b1 0x30d643c83ff10d1 0x213a0d1c1a310a1) (w 0x388a61dc89f0d1a 0xffc42f4c3d83de 0x312e61d815e988b 0x312c7958c3b02b9)) (q (w 0x18c2625cc3b02c2 0x313621e898d02ae 0x22c429183fd1c95 0x7c0e181ac98a3) (w 0x6b200fce131cda 0x1f4a120c241000a 0x33262ac767055a 0x1b1c3e740cd8712)))))))) (q (q (q (q (q (q (q (w 0x1eec325820c98c3 0x12242bc828e98db 0x32a2639c0850582 0x177442e4c758b12) (w 0x35846904c8b90be 0x2bc0588792992f 0x832057cdf110aa 0x2c1458e40b19302)) (q (w 0x13541ee8478960b 0x1de414d886c87bb 0x326e625820c89ab 0x32a643681090ea5) (w 0x1e9a655cedd1071 0x189a656c7cf01fe 0xf6c4aa46278806 0x22c21edc6b308ee))) (q (q (w 0x26cc19a8733019a 0x1d82066c2f3002e 0x16f24aac8e50242 0x6dc657c35906aa) (w 0x1d0a659ca071963 0x12ac2434cb78ada 0x26343fe4cb98872 0x350c05a4cc786c2)) (q (w 0x4443cf4cc98356 0x2b26564883a999b 0xdaa668c03f191d 0x21fa1c9cc230726) (w 0x21f43b886d10c6a 0x219c0a94cd7905e 0x3376344887e99b3 0x26342264ce990ee)))) (q (q (q (w 0x2b862c48ae099df 0x23fe3d188ff1211 0x21e43ae81090f9d 0x18d411e897699e3) (w 0x15f433f846a99ef 0x32241cf836a8afb 0x9b613680e0873f 0x1f8a33fc4011029)) (q (w 0x11540504815814a 0x237c51b87309913 0x34ac45d473191c2 0x157c2ac88cd11ea) (w 0x32a43e145599bbe 0x22ee0f087768abf 0x23d63c381050fa5 0x215c4708e6511cd))) (q (q (w 0x2be62c38af8946f 0x215a644c45b1911 0x1a2c3c44b4f969e 0x55c2de4ca98ef2) (w 0x342634389b099f7 0x3446625894f0e22 0x55c3ef869719d9 0x2145194ced9376)) (q (w 0x1c6a519c0a501f6 0x345640a8d1381fe 0x3a7268bcd130fc5 0x3acc2994d19823e) (w 0x15fa68dc20b065a 0x67c6df4d1d8c26 0x6842d3457f8afe 0x17f435141a18742))))) (q (q (q (q (w 0x17dc35343338666 0x17de01d89628743 0x17f666984811969 0x2762482c0831209) (w 0x85c43b4d238cf6 0x1b047854d2b8eb6 0x36e40ab8a689a5b 0x9cc17a8f1c9a6b)) (q (w 0x9ce17a82729a83 0x260a6a1c3c706d5 0x196c3864d498d82 0x35663628f0a9aa3) (w 0xe6e53b803f0735 0x11ee691847b0af9 0x1fd43f187011361 0x93423d88050e3a))) (q (q (w 0x34b416886570e22 0x19744d78f0b1aa2 0x1c060ab8d5904e2 0x26c44028e650fc5) (w 0x229473488e69a47 0x34b447087d7062a 0x354412688cb11be 0x1c0432b871105a2)) (q (w 0x19744d78f0b095e 0x32fc5434d5984e2 0x3564473844b0eaa 0x12bc4458d2d11c2) (w 0x1c0432e89af1e16 0x154423d470182ae 0x1c4432e89af0e02 0x3c2c6a88d2d0cae)))) (q (q (q (w 0xdec53b8d4288f7 0x32fc22587528e03 0x197423d89ab1a4a 0x201438e89b105ea) (w 0x1b0c36289bf0fc6 0x3c2c23d89ab03de 0x1c44168824d1a5a 0x9c432e89af0cae)) (q (w 0x112e5ca8684849b 0x2932126c1570499 0xf5c0be8b59192e 0x3acc5cb87d70ed6) (w 0x1f8c18d87db02ae 0x282440d85188d0b 0x7c407c8129024a 0x14665cb876b17a2))) (q (q (w 0x1d7e3b584ef0ebd 0x1cf23d6c7ad0e21 0x26bc277875f18be 0xaf43f183211efa) (w 0x329405d80f101f2 0x3c409489bf172e 0x4a65cb8ca50176 0x331415ec8e30f59)) (q (w 0x1adc094807302ae 0x2e5c6528f7d0ed6 0x204c1754129898a 0x1464094870c8643) (w 0xf9c3b541298d0a 0xa4640e829087cf 0x1c74388843107cd 0x55c6628d6911c6)))))) (q (q (q (q (q (w 0x3df43b583d7098a 0xf9e094871b172e 0x26bc3888b570e39 0x3da28cc23b0e1a) (w 0x3a34533828703ea 0x15546b4851905d6 0x1dac1eb84c50326 0xa420c9cb971efa)) (q (w 0x55c57e8d690a32 0xf5c2628193103a 0x3df409486850ed6 0xc6c3ed83e7172e) (w 0x3c4438441938fc6 0x25ec5cb8cc1098a 0x64c09487e3028a 0x2f0c42f4129802e))) (q (q (w 0x33044318d810d8e 0x1a1442d87e312f6 0x5c09488570ede 0x215c3618b970326) (w 0x4a600b81930252 0x1c400b884f17bd 0x1f8c0c9812912f6 0x1b143734071813e)) (q (w 0x7c407c8131025a 0x1c4052876b07ae 0x2946824129972e 0x4a60948071028b) (w 0x2945cb8ddd03e1 0x1c400b81291a8a 0x1c62ee8820802f 0x243c2ee8f0f1041)))) (q (q (q (w 0x37546e3412990c6 0x24c433a4193836e 0xe8c40384de850f 0x129433f431b87c2) (w 0x137e2f0882087cf 0x202228cc26113c9 0x328c1fa4007800e 0xddc20a467f83fa)) (q (w 0x11dc53285228d0b 0x10362068c368dcf 0x6f2384cc4110fd 0x55c2bf41bd82be) (w 0x5c654820c8ebf 0x1c423d6c7790f12 0x8ec6eb481398da 0x238e32b820c9037))) (q (q (w 0x188a4bdc5dd0bb1 0x8f46148a550996 0x132e34686510c6a 0x1c12311cd330e21) (w 0x327a504c4eb09da 0x293620883c7004e 0x3a2532c5e90d1d 0x29de28385050966)) (q (w 0x1d1a543ccbb0e21 0x42c4724afd8a22 0x21125abc7d30ec2 0x235a5cac78300f6) (w 0x1dc3b44bc38c7e 0x18c6318871097a3 0xd4c1aa8af31105 0x31b60b78b2898bf))))) (q (q (q (q (w 0x10b42a4861d0c61 0x325e76988908c3b 0x48a576c4af15d9 0x7540144c9f815e) (w 0x272c542805703f6 0x3f401e8d7d0836 0x1b0c55441d581f2 0x1ee451989af0c9e)) (q (w 0x1b0c5064a338d6a 0x28ce35a8a331553 0x17843eb81d510d1 0x21e410686b50bc6) (w 0x21fc3468d210d8e 0x2a20eaca330d6a 0x2a60d085a7033e 0x21420cfcd170e05))) (q (q (w 0x23ac45a88a305b6 0x1a243c441a19376 0x1a244564a338f02 0x1a244804ca3916a) (w 0x1d6408488749203 0x1ee437587d49977 0x7560ea884c8dd7 0x1cf63a081050e79)) (q (w 0x1cf408d81090ecd 0x1d0617a8a548e7b 0x276256bc43115ad 0x7a322cbdb0c8a) (w 0x7e0c5823d052a 0x1c424ecc2f508fd 0xdc4414a119422 0x10f43884d058f7a)))) (q (q (q (w 0x9261248710887b 0x1c42316c62d0e21 0x18bc388462b8c56 0x15462a887108c5f) (w 0x1c422abc6170aad 0x185c12746298c52 0x110e30b8442849f 0x1c4221cc4390e21)) (q (w 0x185c222443b8876 0x92e1258710888b 0x282a320c6410e21 0x2afc3884a0b8c2e) (w 0x155630b8554957f 0x1c4258ccb190e21 0x2e3c3884b0f961e 0x2e265c48710971f))) (q (q (w 0x1c425edcbdb0e21 0x1ff438849499292 0x247e48f87108ffb 0x303a65eccbd0e21) (w 0x190c3884c0f8c2e 0x337e30b8cde8c87 0x1c4226cc61709b1 0x343c3884d179a3e)) (q (w 0x192632487109a1f 0x1c4268fcda50e21 0x185c6e14d339b92 0x356630b8db49a87) (w 0x1c426aecdd10e21 0x32d43884d5f9c62 0x2c2e5858710996b 0x1c42567cacf0e21))))))) (q (q (q (q (q (q (w 0x19f438842d985b2 0x31ae63587108cfb 0x2902616c6171859 0x2f743884a418c2e) (w 0x109630b842497bb 0x22825b9c61716e5 0x185c38f48a18c2e 0x358e30b8f308e3f)) (q (w 0x14e26b3cde10e21 0x185c20c45398c2e 0x36606c87108833 0x1c42231c4630e21) (w 0xba43884d6d9f0e 0x3a6074871085d3 0xfc2075c0eb0e21 0x2bfc38843f18c2e))) (q (q (w 0x110630b844095ff 0x1c420f3c61703cd 0x185c1344d6f9e12 0x20de30b883684d3) (w 0x2c8269bcd370e21 0x253c3884b218c2e 0x2c2630b8b08929f 0x2fba0e9c1d30e21)) (q (w 0x185c6214bef8c2e 0x35ce30b8dde9887 0x1c423ddc6170f75 0x185c3fb4c339866) (w 0x313662687108fef 0x246a423c617108d 0x185c582491b8c2e 0x226e30b889a960b)))) (q (q (q (w 0x1c4228bc5170e21 0x185c2ac439f873e 0x17f62fe87108ab3 0x1c42225c44b0e21) (w 0x32e43884cc7998e 0x2c7630b8b1c9973 0x204a286c6170a19 0x29dc38846178c2e)) (q (w 0x285650a87109027 0x1d2a322c6450e21 0x28dc43747119d62 0x232c00b88e6946f) (w 0x8a40c94a778a1e 0x32c40db8d0702ae 0x36067ab88e69aef 0xcfa6c1c9270419))) (q (q (w 0x37e4398433f9abe 0x337a357c6af11be 0x1aba398c0a51a9a 0x35dc66787311406) (w 0x4b409380f90d92 0x3e453b46af867e 0x2cb43988131025a 0x1b246bb85570d5e)) (q (w 0x2cb4209820d067e 0x155c3dd84190d5e 0x1b246bb80a5067e 0x1fb41f38e48867f) (w 0x394c4068009137e 0xcfe19f89ad01e2 0x1f6c5b384131745 0x4d401f880d03e2))))) (q (q (q (q (w 0x35dc052833f1c7a 0x83219fc6c50d92 0x26c21f3c5e7002e 0x1c7466787ed09e6) (w 0xcfc055893913fa 0x2ec18b833f9aee 0x2634172815f02c2 0x3b44ff44f382a6)) (q (w 0x297c309857c81db 0x3b40fd8c8f1da6 0x3b6279835302ae 0x3b2309c90d0e19) (w 0x238c31840ed9982 0x179c5c080ed05c6 0x333c6b4871d0fda 0x13cc1ab81570182))) (q (q (w 0xcfc66087db1ad6 0xcfc6b586be81db 0x352a19fcccf0fda 0x32c467744f3887a) (w 0x3b419f871d0d5f 0x13cc69287f4867f 0x20140c982ed0e3a 0x1b044d882e9137e)) (q (w 0x333c38685a10d86 0x196c32b8f0b02ae 0xba669f80ed067e 0x1abc73c87bb09e5) (w 0x3b607682e9199e 0xba642885e710b9 0xcfe416897b1089 0x1686465849511ad)))) (q (q (q (w 0x2342357c5e90fad 0x32407047319742 0x210c2ee8844921b 0x11a623486049273) (w 0x36b24bdc7bb0419 0x19544bd49ad89fa 0x1a8c0e586d692f7 0x88c01c81fc94ef)) (q (w 0x14425c422382f2 0x5600a8c7f004e 0x64a028c50301b1 0xc8c30a44b98aa2) (w 0xf420e83f30cfe 0x18560558a548647 0x2233fc95510f9 0x4443b94115822a))) (q (q (w 0x22c23cbc8670f2e 0x6c469349559e9e 0x172c3534b8182c6 0x9e400782768b97) (w 0x9de2fd888a801f 0x26fc5d0c10b0011 0x337e2f18830991f 0x21ba666c11f1999)) (q (w 0x33363b48ccd1b7a 0x337a693ceaf0419 0x195c45e4cdf8cae 0x82c3f14d4d8d26) (w 0x362639184349b0f 0xb9c06f8265049d 0x99618389be81bf 0x1c72173c5e110bd)))))) (q (q (q (q (w 0x27f449689b107ce 0x18d457243078326 0x24b65d3891687cf 0x1f8a6c5c9690aad) (w 0x4843f1431f863e 0x363e00489bf1b1b 0x23926c8c15716b1 0xfc5ac4d999d06)) (q (w 0x13043f6417382e6 0x1c741d287ec8983 0x1eec05589fd19b6 0x1e0c2ee878099b7) (w 0x17741d089109b47 0x3cc66d89ae9b4b 0x336c07b4d779aee 0x333c1a28d769b4f))) (q (q (w 0x4b418380f2868b 0x19543dd8557011a 0x26bc54681fd1b4e 0xd143648ccf014a) (w 0x5e42ab8172811b 0x1b2468586c5194e 0x100c7b54173860a 0x55c00488050326)) (q (w 0x5cc10086f90fda 0x1b2401c8ccf060a 0x9a41a34173811a 0x7cc6a38269814a) (w 0xc160ab8b5903ea 0xc12183cc0b0ed5 0x236667808d02e6 0x32120b9cccf1b21)))) (q (q (w 0x341a182c9af19b6 0x7cc6dc83051962 0x333c0b9817903ea 0x32c40a8896882e7) (w 0x5e4260897a82f3 0x28144d78173199e 0x362c38a408d811a 0x333c0b9808d02fa)) (w 0x1d044d8408d8fae 0x2894565887e82f3 0xc161768ce083e7 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,18943730269941452245670600162125537294),(3,136129065463146919049809389030130734678022),(4,1179664),(6,1226679837741495613525919272475096149085470754),(7,5963320608152758503055371069145128),(10,4624946521289065194346043797512329),(11,8389353535),(12,136354878382177),(14,6044430440735662447284741625708582),(15,166076904860040403977992385416869901115438),(16,4612221996816663003168),(20,111611974221965),(39,114910240563337),(40,8302030246898272804978),(47,1121499123901980838),(48,20273039378020927273554197639621591080),(49,282280555164973319511150526504),(56,549504033309417531),(58,8080516178031825715357),(60,981897980947685454),(70,69823362131476081516896302),(79,12886327359),(82,1581239),(84,614090803631881119930512515220),(87,8043618172539943247899),(88,9150548930943941197886),(89,117570471193471488694116358),(90,64878367170607),(102,16617317568843919526204783753802522650),(103,1013428126947156118),(105,954867036932235413),(108,995415378846400626),(109,126456119107681),(111,544750443698991235197847158899),(115,702645114417717281),(116,571997215002210520882378014834),(117,107214867447922),(118,118210050777247),(125,864778000343957537),(126,864778000343892001),(138,79169199546397),(139,4612194978515822813201),(145,549489738181656602),(148,9150639005135377711217),(151,58639359377382988258410528),(153,579423646275164651110762283039),(156,508942495779119121),(157,4612194984015327404091),(158,5608355196089384951840),(160,869298093518168209),(162,12953534527),(163,8855473083357954695207),(166,318540521079520480563258710868493068582959),(168,1589415),(169,1589419),(170,102266997989527),(171,227),(173,14905419600110310195234),(174,1589417),(175,1589421),(176,1589429),(179,15772426434),(180,1080969475833340078),(181,1117021362663121002),(182,107214464712872),(185,571992982581065577735075782771),(186,128658297176175),(188,517949695235383322),(189,8892371075658583056529),(191,100067236446375),(192,72543150100180579761258528),(193,8486322025807343845518),(200,1058448728514699406),(201,1080993118353318063),(205,8634085138373972074527),(206,109963579097225),(207,105563720744993),(208,4422075381111654065543475091472415),(209,113262180917326),(214,262473513392659557448776220682),(215,10994736881380184383498),(217,1058442131310518414),(220,102266259734699),(221,128654538801323),(222,128655881093291),(223,128655344124075),(227,126457662636143),(228,2474726347773807794837030472777742),(232,1058470170803470504),(233,102816619520114),(234,7084387480707046834209),(235,1080993118353580239),(237,8855301930080044179488),(238,544751652587908354480348020884),(243,616564265231618840321659682931),(244,4058499894839557218318),(247,16108052674),(248,102816552321087),(249,864793393506000955),(259,126456052023415),(262,67078129041470),(268,2271877479334687806636249575604240),(269,16108011631),(272,963870386419859479),(273,1040427732532715665),(274,1085466478256726191),(279,72845455256526777952116878),(281,463901001410535466),(284,1058470172011749578),(288,18943649122957368540276134029824450600),(289,11289920815357093109778),(290,842273747646120104),(291,83571004416057),(292,102816485367922),(293,102816619585650),(294,6457076563563996700704),(295,100067639189619),(296,8265069192108703334433),(298,105563317805113),(301,1116992773347090489),(302,4612235508163488981045),(305,4464575984432314523670),(306,8265006132368273170465),(307,119303521828896),(308,58337607614447471222325363),(310,66497598520821549844570252),(311,7121285482350571135129),(313,37783322480813119646203930),(315,1008913531800895521),(320,70729023050632425472737306),(323,164716274055708887248057319060401356636194),(326,1008911879848984609),(328,475425499119963077404219588671),(337,299617156619161784526542594073),(344,8412692695292820635790),(347,1008911880251703329),(348,1035951071812313184),(349,1117010364996706320),(350,307651485500312209997287619699710584545302),(355,9150593972440189042721),(358,8634058129426230091926),(361,1053962171786944566),(362,304557128347483404903075020831),(363,292187399250492547794767044630),(364,1017933376915914866),(365,309520676490623888115099762719),(366,549471593488007194),(368,7158187983745028841627),(371,1080966172600033338),(372,1053955574985515066),(381,4169401060405050335257),(385,2515266397298923014271456770277404),(386,6973432276343803748459),(387,508960090112909344),(389,62266763971489332801699872),(394,8523413693780991590574),(396,7600851288121161269392),(397,542281209871246917803211751438),(398,508942495175229478),(399,105563586043937),(400,463043378348817688168171225151),(401,596757828733772546724802691217),(402,83569393803297),(404,4353683833213707083798),(405,4058576456033222516753),(407,1035941176476033082),(409,2535603292889062641679085385252920),(414,873803893511127196),(415,8855274924974753538102),(417,106665514344604),(420,67),(421,37178269378793632556113945),(422,262473514573408822846990909450),(423,747675611052908593),(424,213862125977699),(429,14794739153262386675778),(435,1116998272919207993),(439,4353868498393367126038),(441,12027736550504451858438),(446,117661570236615),(447,126457663258823),(448,131957099716687),(457,71032804604064704868483266),(458,70730646931632093518160014),(459,109412682498185),(460,8855446081008154804368),(461,571993890308614609263431770214),(462,1080969473349263407),(463,71032915325061543570718834),(464,37783433377478933802876977),(467,35968457975834282608156703),(469,1058459725644292241),(470,1080980472493310064),(472,119860593524939),(473,74960263297668294092652576),(474,128657693171867),(475,128657491869899),(477,644071375254183978),(478,4501501008774590865485),(481,299617459219596615550576746528),(482,277331515939638287204440408098),(483,113813212414094),(484,8855256894083166642233),(485,7084391984856363180065),(488,129206643695786),(489,1053948977983373466),(492,302090920856209824533436432410),(493,274852008419498889360626147350),(494,2474746159045824335052068446486550),(495,481935193277063238),(496,495439944778072078),(497,495439944778039310),(498,8486466153638326837385),(499,37783396492986990186684471),(500,579423646275164647812227350559),(504,1117005965138223182),(517,8265006138415116664865),(518,1058469621383405766),(519,1085496716705767622),(521,131957100494959),(522,1085481323207401670),(524,136351656632435),(528,8892357580805304238225),(530,136354877857907),(532,1080981022584717456),(538,891353402645471220991630442568),(540,118211795902578),(541,120410819158130),(542,120410953375858),(543,119861130461395),(544,8634062632476034154611),(545,119860996235379),(546,119861130453107),(547,9150639005139001606187),(549,616567892599378012461369319538),(550,1058448728716075162),(556,4169459609948985540622),(558,1117021364273741935),(559,981886981669904411),(560,508942496047685664),(561,8634067138824910782578),(562,73752592536779443454320793),(564,19940712121438404135620792215157440546),(565,9150666051479267909830),(567,1085474174569537681),(568,517963990832963654),(569,396364601467912214),(570,531473140380483606),(571,531473140380385302),(572,531472590289027094),(573,8006603065755599036448),(575,37783175050993310567456799),(578,118761685803158),(584,122408203798455938494070850),(588,531483586009358398),(589,4464643538427195088921),(601,9187505488733838868674),(604,8855495628299160641650),(606,128656685891695),(607,1013429225385042039),(609,8855419053355559501905),(611,1035933479626268736),(612,292188005004832083848032673817),(613,37783396492986988374745143),(614,37178527655730861717446670),(615,549489738181656650),(616,1080992568462647392),(617,549489738181591066),(618,8043645190834743615543),(619,3948040130970779901969),(620,121510196109427),(621,1008892086759727135),(622,65893541556477994853998625),(623,549504033309188155),(633,8634062633025789968498),(646,571997215223593967763821142131),(647,74961444524348241982791712),(648,508960090112655377),(651,37783138157505163483897887),(652,8523229028602338467990),(653,544988886527975456),(654,4612122917624390877215),(655,508960090381475872),(656,549495785227149374),(657,53332220182560),(658,1080990366620901488),(659,56221765875503560011464736),(660,4612167953620597694493),(664,37783101309056311812956207),(665,2454451369739769685316055043801120),(666,563014832325771326),(667,563016481593212990),(668,8523413677836462268531),(669,594281949060922034215614799931),(670,549499633517707319),(671,797172871930839071),(672,544998784213147710),(673,1013429223841546390),(674,1035947773277429850),(678,563003285104230429),(679,229),(680,129208120270962),(681,15705358563),(682,15436898419),(683,15705333875),(684,981902374430728293),(687,8043645194136902647841),(688,563014831989858363),(689,16712032450),(690,65289927034748691030958154),(691,37783396411907901363773471),(695,8265069192108837552161),(696,35667554925223303713710118),(697,15435948079),(698,292188609947429303471884066854),(701,569514684835354546158457716783),(702,1080990919330308294),(703,9150666051479267647654),(710,2454431560583041301546289728946210),(711,1053945129088696474),(713,118211527385238),(714,13282160193960348811304),(715,13282196222757367775272),(716,136905372786883),(720,9150593986729276547159),(721,9150666050922263281720),(722,1013429227600052344),(723,1117024664621220008),(725,8486466157489234174016),(726,1035941176207663182),(727,4612235521360111607837),(728,72846193301955953345216706),(733,968376734893449369),(739,563003285641371677),(740,7600923336367873310753),(741,4612235508164629856301),(742,74961665777174240484393022),(743,307042076882487431396084695084),(744,864776896872423488),(745,1085496717980590253),(746,79169199546393),(747,131957302050988),(748,64878568890427),(749,131957301805228),(760,119687788712478638835613742),(762,309521584070648515997811302488),(763,69823878766430176404488337),(764,2474746159650508610282520186388512),(765,105563720261665),(766,571996610391591634844800704626),(767,2454463750046856939858572935102496),(768,1053968768856678506),(777,1035894991886991415),(778,698121168188039223),(779,1053908840976597054),(780,14905523218638552064018),(782,97863179329587),(785,1058472919313989746),(787,4169459615996299452433),(788,124808731189362),(789,134155586912370),(790,134155586650226),(791,134154512908402),(792,124258908258418),(795,1085481321395208337),(796,1117024656970113136),(798,11419096704145475143537921923813695223855988465698),(799,517963990832963606),(800,136905641074802),(801,1121520564580032626),(802,74962071826278524663537778),(803,4243233078744013488178),(804,1117016964482875506),(815,123314861355260900778098742),(817,37783396511001936975593504),(819,36574396877382818128592928),(821,788217356233130129),(822,6862837375893064073265),(824,563014831990071358),(830,53801811172330366824841242),(831,9150593972439249518625),(833,131957033476281),(834,1085494517682487497),(839,68727396483131),(842,128657491779707),(847,71032804604059206840533146),(852,272376128488520100196657659935),(855,11677851755),(856,127005942538415),(858,1008911880251736097),(860,127008090284239),(862,136355549864130),(863,549504032906534974),(871,14351864145614343323654),(872,544999333096251417),(873,2312442300355490579888528234397714),(874,10884029392041627942946),(875,15089887040847405711394),(878,3318037),(879,14499591230488700059682),(880,14647165183078376472610),(881,936862535235526801),(882,14499591248083033849922),(883,512550097484612252087598972950),(884,37783433386475137605541914),(885,7084387480700335816734),(886,932352336927637648),(887,14905428604010761609222),(888,11031603344631304355874),(890,1053965471932342368),(891,3186995),(893,100063678832697),(894,2434136759790973803798492227059736),(896,571993285735001815661434486886),(897,1294366),(898,14315123807345938333762),(899,3187015),(900,58032903985056023025745984),(901,14942313105852063088706),(902,1884262),(903,15052993570294320398402),(904,9150449851753615007760),(905,9150666051476985929887),(906,8523413693231168676015),(907,294653608033182348305372545055),(908,136355549470817),(909,1277980),(910,1917034),(911,981849597671227451),(915,64878568759355),(916,170161456540441796331366764112777616883778),(917,995357646566055968),(918,544971292731129894),(919,4612167936026263920666),(920,1080992568060010586),(921,53332488618016),(922,8855364983771751915550),(923,414381198463688735),(924,436897547668414481),(925,396364600662482975),(926,711652313672458273),(927,950310105017442335),(928,4612203968122623287322),(929,297137347494716231541116469282),(930,819750799357239312),(936,9150548929847785488503),(939,8634085138376321482785),(943,1117024664486879398),(948,1245208),(949,639039),(955,8855473078960579854398),(958,9150404751430206750752),(962,85768417247264),(965,950324398467506198),(966,7084198277837396107289),(967,67078129041486),(971,878307490923741217),(972,986395533261389980),(973,4169446081556575019022),(976,8043645194137707954209),(980,35667554839643913395298335),(982,981868289570226200),(984,8523382168583667310797),(985,100067236364351),(989,15704481907),(996,41210936207236947227217513841905508440),(1000,1117024664487125199),(1003,1425454),(1005,1490998),(1007,1523770),(1009,1572928),(1010,562985691509030944),(1011,481935193411149850),(1012,6161707942969434431502),(1014,1687630),(1016,74961665921321318558793817),(1017,539769061058762446553242501160),(1018,1785946),(1019,986405979695562867),(1020,294663884419202946561789394975),(1022,124259109585010),(1024,4353823445353052389407),(1026,1966192),(1027,121502545084448),(1028,123314123386405014953541657),(1030,2031736),(1032,98967590600828),(1033,5050891988524341946570840460206194),(1034,1499200),(1035,927847088032440384),(1037,1040432681274695731),(1038,58035339212007522172059711),(1039,544988887064903712),(1040,67078129041467),(1041,131956831797359),(1042,131957100232815),(1043,1080963977804906559),(1044,571986937804114269992246542368),(1048,549504033107664927),(1051,571992983282041853086264336499),(1055,292764765258981393),(1059,837769594504372278),(1065,9150593984536695742522),(1072,1013426478417846350),(1077,65894353240215193989414934),(1081,13020561454),(1085,119303521927200),(1088,4169459609948851142688),(1091,1053962166686457949),(1094,360331405596942367),(1095,436899196936232992),(1097,114905475383328),(1100,6899915548466227757198),(1101,107214866964595),(1104,1117005965272440910),(1108,8301958157414907936913),(1112,53332488683552),(1115,4612194978517702271008),(1116,1117015867252736089),(1117,8855473050373008637999),(1118,549504033309048879),(1119,85772108046369),(1122,4169401060405050613791),(1123,878307482668359705),(1130,927827290380312637),(1137,549502383840280631),(1141,549504031027347503),(1143,549504033309188158),(1145,13020618809),(1146,9150296712871999447073),(1147,549504033107746863),(1149,4058639521273291857951),(1151,69518990520955012274053152),(1152,1053968765031506022),(1154,968380033428308121),(1158,544759510679549847462653173900),(1161,100615582834774),(1164,549504033309073455),(1165,36876480542149558088843290),(1167,986407080079966322),(1168,4169256924873861890073),(1169,128656685785135),(1170,65289927304959721206308938),(1171,131956832059503),(1172,1035906536960811024),(1173,1026942225639678146),(1174,8854941611871271845920),(1175,119311038160928),(1176,277330306866150144393750085666),(1177,1013412731167154326),(1178,3800470679781707800623),(1179,12282224726),(1180,1080992565644091446),(1181,9150666047626010296409),(1182,986403780672577695),(1183,864740062561566745),(1184,1053962173465280654),(1185,4464643554372395474999),(1186,8264979067335235330075),(1187,123149664657433),(1188,1058473471284658290),(1189,8412692696941886718105),(1190,9150620994039630798912),(1191,12550856818),(1192,8671005645374336917646),(1193,436897547735531551),(1194,74960263689502904633737248),(1195,4169401057656271274009),(1196,945838393240854617),(1197,1040455772025577647),(1198,1053955575388168256),(1199,4243142982560129671199),(1200,74962256293719262832951494),(1201,8523422700980246069390),(1202,698125016411553834),(1203,8412670175645416308881),(1205,436897546594680849),(1206,4169256928722756689952),(1207,65893541556477997068533816),(1208,1049458018310078580),(1209,554652147967826359132396912671),(1210,7489927596308643373082),(1211,4280162600086766542898),(1212,128657491705979),(1214,136354878636151),(1215,131957100691567),(1216,136353804632183),(1217,136354878374007),(1218,481917598943272974),(1219,1008911880251637793),(1220,7084369463005371957271),(1221,8080642281019677024401),(1222,1589427),(1223,1013406134097330321),(1224,4243043903368260198426),(1225,9150553441145336553558),(1226,2535603294399629561840217857720351),(1227,8265123235304366096417),(1228,391858252256043039),(1229,995364245246730300),(1230,4501523500381562552346),(1231,1053944579131490446),(1232,4612122903329330626591),(1233,436899197539835933),(1234,1044962122311065775),(1235,292766964349403167),(1236,968361891486441614),(1237,14497112150),(1238,4612231017210728374301),(1239,1753174),(1240,124),(1241,292766965087731744),(1242,436899746758787103),(1243,8560329705974331457736),(1244,8855364996965891448886),(1245,14631256187),(1246,86322065391674),(1247,1835104),(1248,4501415426636164587551),(1249,68917073748282960456048834),(1250,1040449725382910154),(1251,1040450275608436886),(1252,1058470171944542378),(1253,13893132430),(1254,1035941176878686272),(1255,1053965465556934752),(1256,292764215570325529),(1257,116561924391106),(1258,2535603294399629561840217790611487),(1259,14765744323),(1260,37783175050993310903001119),(1261,136353804157047),(1262,1117005969500332110),(1263,810744151738220686),(1264,963875885588340800),(1265,117659959001207),(1266,1040432131183337622),(1267,9150593984536427307062),(1268,9150593972441799458873),(1269,1117015867252465760),(1270,1117010367815278650),(1271,563013732813996092),(1272,1117010365936230430),(1273,126458467934310),(1274,1080977170870689822),(1275,1080977173152391232),(1276,8486511180284925698087),(1277,98967590625448),(1278,102815008776282),(1279,14430003350),(1280,8855446081551400108064),(1281,123159933321309),(1283,581890458266250487958012887072),(1284,117269494288334069109948482),(1285,1116998268691046464),(1286,1116998272918937664),(1287,1117015865104982112),(1288,1062978720179241074),(1289,9150512907648506642489),(1290,1080988718964031599),(1291,563016481592983602),(1292,121502545149984),(1293,1080992564033478686),(1294,1044962120432017583),(1295,563014831990202430),(1296,1040432130981970062),(1297,1053955573106466846),(1298,102265050898493),(1299,4169256924873861881881),(1300,571997215002192502084613578894),(1301,927847083804196911),(1302,15503745190),(1303,549504033309417534),(1304,292764765326147615),(1305,128653062004760),(1306,13960339651),(1307,72543814183016161840848928),(1308,7121285486749087408281),(1309,549504033309384766),(1310,4058499894839288782862),(1311,131957099716711),(1312,126458199466099),(1313,70730646931632093517963423),(1314,1053965469784858720),(1315,7600567523956274872380),(1316,131957301846188),(1317,4612231018861204013112),(1318,62569475050789542951002254),(1319,549504032906395695),(1320,123617277192009961460531234),(1321,936862535235395729),(1322,517946946456313882),(1323,4612194984015730008106),(1324,986375740105891990),(1325,549504032637960239),(1326,8486484158688973414439),(1327,14497276099),(1328,1116999373102178463),(1329,123314123386405015691821122),(1330,563014831788482607),(1331,102816753819802),(1332,1121528813870399654),(1333,9150666051477120147631),(1334,1116979576859156510),(1335,9150639008432972570679),(1336,481935193277063182),(1337,563012083009683516),(1338,409872651033993247),(1339,67959316887796712585030799994839695394),(1340,563003285842771994),(1341,1116976274834137143),(1342,1080990362393010288),(1343,8892357580805304344770),(1344,463901001343385614),(1345,549504033309384763),(1346,1013423728632406161),(1347,1017933926738837618),(1348,544971292731113504),(1349,9150449853955188408377),(1351,34760712756848120325087279),(1352,14429806742),(1353,7084369466306188484638),(1354,1116999922856960055),(1355,36876591447815424003498039),(1356,71032730740470035249758256),(1357,463901001410535438),(1358,4353683833214512390169),(1359,4464643520833666670617),(1360,102815948431406),(1361,96218677321870),(1362,1080970576083165358),(1363,14698438810),(1364,1013415481489416256),(1365,6161892629037869097010),(1366,113810124955694),(1367,1058466323049865370),(1368,1049405241550372920),(1369,1080943079768596527),(1370,549505682375368766),(1371,1103448437078949944),(1372,8855419042361449373723),(1373,972895730905194646),(1374,1013428127551529110),(1375,986406529451376754),(1376,563012083009585200),(1377,542264285204920222572702072854),(1378,1040449725315760270),(1379,9150593954297777414240),(1380,67706561224883587581935666),(1382,549502383840256055),(1383,8412701704137785655410),(1384,1085485721589465289),(1385,118211594494102),(1386,8412728726839155589314),(1387,309521886523486868736846815319),(1388,120410617782426),(1389,1067421839351775324),(1390,8412728729038447247554),(1391,981890284366291008),(1392,36574249303445074409349167),(1393,1013431422864801934),(1394,4280162589091381600311),(1395,1012669107979486760398422941730),(1396,12953305151),(1397,544988887400505376),(1398,75264118786712700272099528),(1399,1040449725315596462),(1400,113812541137055),(1401,1085491219147604166),(1402,4169459615996366561327),(1403,680106769611423799),(1404,1049400840953536559),(1405,4353724365611158724633),(1406,55011437963718945912832032),(1407,842273747041992818),(1408,1117019165250486383),(1409,4612194984014522097711),(1410,981847948068053054),(1411,436897547735801881),(1412,7748542340897749033075),(1413,986407080079573106),(1414,8375384821547146109007),(1415,1017933926604423282),(1416,1058466322915647686),(1417,1013430326775750810),(1418,4538335941879778246681),(1419,127008023109798),(1420,1017928977057505394),(1421,37783433278374451018612767),(1422,981849597671227454),(1423,38884543823237938542435237913033195665),(1424,549502383840485438),(1425,563012083009732682),(1426,292766964282286097),(1427,481939042305957930),(1428,4058495388490882342926),(1429,1040450275608486038),(1430,9150666051479267893455),(1431,515043509127709532471063355532),(1432,1040449725517127830),(1433,4353683833214512390166),(1434,864758206584176687),(1435,549504031027224607),(1436,16107036719),(1437,963857189662777374),(1438,8855446079355061403737),(1439,932332544308986001),(1440,864758206584201263),(1441,1062978719843836079),(1442,7896026206651471315096),(1443,932347937874485393),(1444,508966138500882511),(1445,8634112167672546246718),(1446,68917073739274662092333259),(1447,1008926175781675104),(1448,1085494518957400233),(1449,37783396502000237560561704),(1450,8486367051903113371681),(1451,9150593953747551846433),(1453,4612235521360850067547),(1454,13960241230),(1455,127008023109826),(1456,4169459615997977174063),(1457,986394433817034909),(1458,2535573576584910411577313244479519),(1459,1917051),(1460,1053947878404218944),(1461,517946946456272922),(1462,1013423729169129617),(1463,4169450602749730758703),(1464,12953026656),(1465,1035941171979771982),(1466,128655075270710),(1467,95662813470735),(1468,914299450343252050),(1469,2515308503280075497729613917339700),(1470,64683139718089551261589536),(1471,8117553796211801309340),(1472,8486344547104082747565),(1473,4464630033127280664598),(1474,1080990369439408224),(1475,981886981267898430),(1476,1121511768218574962),(1477,614085967264501865862003212471),(1478,123157785567328),(1479,1117016966630621298),(1480,66196141946244982651985978),(1481,986395533462945950),(1482,8855256894083166822423),(1483,1294399),(1484,119857371635742),(1485,4464548950739855573017),(1486,68917073748282960992985282),(1487,9150422813657874776121),(1488,79171347030047),(1489,549505682375163959),(1490,7084387473003217420304),(1491,563003285842886688),(1492,4501442453732627988506),(1493,4612194984014522212400),(1494,8043708259925788049435),(1495,614074480144479855103802032160),(1496,69521499751073184987594848),(1497,119859653337152),(1498,4353683833213707083801),(1499,1080993118353596618),(1500,35667111960142563678347289),(1501,118207567044691),(1502,9150566928848098377817),(1503,1053962167894270027),(1504,4665494005707749637782263225245728),(1505,74961444137018329305636886),(1506,9150449851754554531870),(1507,9150666030035837517881),(1508,1013428124329910414),(1509,65893541556456003748757566),(1510,544757697290793403921059741836),(1511,1035930181091385402),(1512,83566574952471),(1513,972895731106177177),(1514,4611978784842451247129),(1515,539798077787411095000730517536),(1516,68916704736828746720600217),(1517,74962071826278524797993074),(1518,1058472919582482546),(1519,13020627127),(1520,8855301933380122583070),(1521,8265069173412978876431),(1522,510086307918688286936800813088),(1523,1008923972597653593),(1524,127008761258150),(1525,981897974974750798),(1526,833234654902837280),(1527,842273197286178931),(1528,554655170651310261786093281305),(1529,127558852821063),(1530,4612231016109069262889),(1531,977349845126438944),(1532,66498484090637877469454481),(1533,65893541281724879593799712),(1534,8855495625551522644155),(1535,549504032906371119),(1536,1080990367291924544),(1537,8670811983991746445390),(1538,131956831387759),(1539,8412710713539151020189),(1540,66498041368780108440174737),(1541,508960090113040416),(1542,8560329705972183711912),(1543,837770147146154099),(1544,1121523315976560841),(1545,8412701696994047139994),(1546,102266796204086),(1547,87971601760283),(1548,1080983769819603056),(1549,4169459592354651783182),(1550,95665095450673),(1551,12483256421),(1552,1044962122311327951),(1553,1058466323519676623),(1554,1058470170803519662),(1555,1040445877025063113),(1556,563016481593065532),(1557,123616834470152191827386402),(1558,136353804116083),(1559,297140974714950986839901093940),(1560,170161456621576387110593497139729249402946),(1561,1121520566325100658),(1562,8855365002463449587776),(1563,1058460275534569670),(1564,70730683825120790760251596),(1565,13087752315),(1566,131954415976571),(1567,103916332564659),(1568,4612231018861204144216),(1569,119861331779699),(1570,8855274878243026100282),(1571,941305654340223007),(1572,136355146326136),(1573,1523835),(1574,120410953236594),(1575,972895731106570441),(1576,1010196854678518973768973959200),(1577,4353949547791886106646),(1578,9150296712868308394014),(1579,824246703410585742),(1580,15705358447),(1581,932333094467453073),(1582,1117024664621359281),(1583,132506252238926),(1584,123705662242846),(1585,8043600124601765904416),(1586,1053955574717079606),(1587,1117006520397512823),(1588,4612231007314720849945),(1589,1058472919582457970),(1590,6161707942419343073294),(1591,1053968769527701568),(1592,436896997979717657),(1593,75264229494199290384801945),(1594,36574175471421786570547247),(1595,123615100291544634567647238),(1596,4612230989720588820512),(1597,37783433282878050847334432),(1598,117269494144196338226946082),(1599,8412728729037172129949),(1600,292766414929133593),(1601,122105197422654854925770786),(1602,102816485294234),(1603,123707272855606),(1604,7859263322892843270280),(1605,1080992565912526906),(1606,4611978784841914384401),(1607,123154966257695),(1608,1728679),(1609,1085463728604979342),(1610,1013412731167154318),(1611,15570853990),(1612,8634058125027915120782),(1613,102262501130302),(1614,4501537039220809932831),(1615,4422025855049004122301351217217567),(1616,869295894763380881),(1617,128656685883470),(1618,1523775),(1620,119856968982552),(1621,8043618185727237677083),(1622,8855148809891133005857),(1623,15772180650),(1624,129205704024239),(1625,71031291772808704465240096),(1626,1017928976990388338),(1627,2434183813904509724143495172907042),(1628,968391028141899890),(1629,8486367044206531452959),(1630,1017933926738862194),(1631,4612194960923368357905),(1632,14429905055),(1633,1040432681274695830),(1634,100615985487958),(1635,15168348274),(1636,37782879758955350617096239),(1637,13020553358),(1638,1008911880117485601),(1639,13892968607),(1640,8486434619096563007647),(1641,1040455772025569454),(1642,436884901674221593),(1643,74960485185570016083058752),(1644,12886302784),(1645,70729761348274726951084119),(1646,105561371533376),(1647,4501523530068376543263),(1649,8338914727845095194738),(1650,986406528377864306),(1651,1044962121573064870),(1652,128655746359360),(1653,1040455773166624934),(1654,113811937116283),(1655,1058452577610752154),(1656,8855301933380123099169),(1657,129207784546474),(1658,927828394320977935),(1659,309521584070639497802768932919),(1660,65893541281724880130670624),(1661,15772237994),(1662,8855274911783164182555),(1663,981902378725728346),(1664,7600923336362504347663),(1665,986391134678106271),(1666,927848736225615887),(1667,106664440488106),(1668,1007731),(1669,810744701695393960),(1670,8412728724089973784721),(1671,9150602976892477169778),(1672,1499259),(1673,85766269313055),(1674,100615783194655),(1675,1117016964818419826),(1676,6752224486338085789729),(1677,299615645720186729164557377568),(1678,1085494518957351078),(1679,71032952232058840738758770),(1680,12886196287),(1681,1080969467644993568),(1682,4612194984015663161404),(1683,8855364963981951746095),(1684,132504036835392),(1685,8633940996796946661425),(1686,16174211127),(1687,1080990368768385136),(1688,4612167956919938048026),(1689,1099002568590942322),(1690,9187564043223227007144),(1691,1058473471284396146),(1692,127008760971335),(1693,121510666354899),(1694,842269349196808334),(1695,14429708342),(1696,614073270000958937935351382042),(1697,1080930438875078768),(1698,106115355115578),(1700,132506587676791),(1701,1053962723422486682),(1702,4243260077799910072367),(1703,113809185431598),(1704,15436013623),(1705,1581152),(1706,508963937866612783),(1707,106115288473719),(1708,16643956851),(1709,1008906383766847551),(1710,846779546565165170),(1711,16644595826),(1712,118209916428351),(1713,12483256435),(1714,107214665932886),(1715,16644587634),(1716,8670987648019868377263),(1717,12885418039),(1718,990912328974811250),(1719,8043744285425212391538),(1720,36876591447815424607707186),(1721,14630740083),(1722,1035945572509343772),(1724,1040455772025569327),(1725,1058466322915647630),(1726,1013423729169260689),(1727,102265185591326),(1728,1117015863091757145),(1729,8855473096552765898814),(1730,1117015863091470423),(1731,105560699969583),(1732,1000292126102584685182753374280),(1734,105559626096657),(1735,123158188392481),(1736,127007955992742),(1737,68917073748281861346967709),(1738,563003285842821152),(1739,4058576456583313965070),(1740,1117015867520909405),(1741,508942495779250208),(1742,98968060395688),(1743,8670983144970063831185),(1744,123707541356602),(1745,1080992563630825496),(1746,70726661961977578813620273),(1748,927820696397815889),(1751,119860794867915),(1756,98967590600871),(1757,515045623493308057539496787994),(1759,9150666051479267508390),(1762,1058452577610760367),(1765,4612194978516896579613),(1769,614066016520066948023932354590),(1777,74962256293718161173700783),(1778,792729752356110414),(1781,8486430115490425069607),(1782,549472143847800858),(1783,128658296397871),(1785,4058499894839288782865),(1786,391843957598109727),(1787,486447588594638895),(1788,8265123242997524987979),(1789,1058466322847604819),(1790,100067236380735),(1792,128655343706227),(1793,517946396499173398),(1794,517946396499173414),(1795,4058549434985549742094),(1798,806213056735731741),(1799,4058639521273291726862),(1801,549472143847866394),(1802,128657893843040),(1804,797172872199274527),(1806,68611041800172726217564247),(1808,355810761995763743),(1809,15704998011),(1810,292764765259030545),(1812,4501275802401721540637),(1813,7895909108658951888924),(1814,8486213926217247629345),(1815,1085468127255675049),(1819,1085463728873529489),(1820,4169428079254035374094),(1823,122408351372412926619615298),(1824,873804443132616861),(1826,128655344099469),(1828,118208171532312),(1829,123315045737123898500644930),(1830,1040438178900009135),(1831,914281307998478367),(1832,8670956117324985655441),(1833,788217906391629969),(1834,563013732679901244),(1835,914292853273387022),(1837,562985691509096480),(1839,4612230989720387510304),(1842,4612194960923368480800),(1844,37783101309053013278023727),(1845,355820107844632593),(1847,1080966173405634672),(1848,4612231017210392879163),(1849,4464621008333423632416),(1851,4464404833902378016800),(1852,15705260155),(1853,8043645160598039691296),(1854,9150404801458388541468),(1865,391843957598208031),(1867,126457662529583),(1869,126458199982199),(1870,100615985487896),(1873,824254950418817166),(1874,4243161012903638130719),(1876,4464503914743112024095),(1877,896279553872953431),(1878,544992736429408312),(1879,131955220668463),(1881,12885418031),(1883,8043428996612623147089),(1890,106113476198430),(1892,515045322516465976012992290956),(1894,66528373153880),(1896,8043744286519219970071),(1897,15571148995),(1898,4612231007314721300512),(1899,20771215915288153484462613428554760226),(1901,72845418363038630533013646),(1904,66196547657538609962229900),(1905,131957099815024),(1906,1080992568060108912),(1907,131956026073200),(1909,9150512902143969075257),(1911,292766964349526048),(1912,1117019162029252638),(1917,864793391291850816),(1918,98967926169768),(1919,126456051982451),(1920,6862891410292029530143),(1922,9150666051479267721384),(1923,1053944575707963435),(1925,16643973175),(1926,1117012566570098778),(1929,12483256427),(1930,9150593986187843231944),(1931,1053944579600900150),(1932,8855491099955487432747),(1934,136351656673399),(1935,128653464657950),(1937,7600896314764337471503),(1938,1053968764628787306),(1939,128658296504431),(1945,131954348261472),(1946,1116994974384054330),(1948,1117010369157455950),(1954,1117024661198004336),(1955,1035927980054863896),(1956,711654513232846881),(1957,9150512885652569923662),(1958,74962256293718160435437736),(1959,9150422813660022513722),(1960,1035951073422860384),(1961,9150666047630171045977),(1962,16107036775),(1963,1116976278793887833),(1964,1116978477548707933),(1965,927827291655610446),(1967,1080949679992873053),(1969,1053968769125048378),(1970,963853891463290969),(1971,106114751537264),(1974,1035947775424913498),(1975,126458199507063),(1976,1117012568717582426),(1977,1080992567254687822),(1978,1053968767111782428),(1979,1053968771272532058),(1980,1117024663345487984),(1984,8486484127351483146333),(1985,8670987648569691291822),(1986,72543592520305420429623328),(1988,3947959048583220944927),(1990,1116994970424639603),(1991,1053965470590263392),(1992,2312459644815663473045342135771150),(1993,2312459644815663563120083932143647)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577932 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x29521a2cb430fad 0x12c45e944038172 0xa7424a85f88983 0xb0425b81e68df3) (w 0x140c4eb4969810a 0x17ec4df497b8186 0x2a362f68820940b 0x26c2565ce5b0fa9)) (q (w 0x16c45a1c8051cca 0x194c4a784390fbe 0x1c3408285ed041a 0x353c3f18b5f0ed2) (w 0xd5c1eb876b07ee 0x153c0428d11014a 0x329e17a891696b3 0x2f7c0fc82930a7d))) (q (q (w 0x1f8c020873d0a7f 0x2941ab8c9102a6 0xfdc3818b59010a 0x253c02f842496b3) (w 0x194c4c2885a99c3 0x199c65b49859e4a 0x29fc1c18f190c0e 0xd5c4c2843906d6)) (q (w 0xdae2a7814b07f2 0xebc3ef8a750fe9 0x8340b78ce106d6 0xf5c3b5832b1be6) (w 0xa4c1d18d11085a 0x12c0e68e2504b2 0x2c9410483f9005a 0x2943f185730012)))) (q (q (q (w 0x1cf43c68768805b 0xd5c5af802c8097 0xf1c1fa80a50096 0xb6381808516b2) (w 0x1f5a0e6c9cf11b9 0xd5c01682099996 0x1f8c29f8040805b 0x12c0168c9102a6)) (q (w 0x21438180a506ae 0x82c3608804805b 0x2012020cd4f1462 0x332c20e87d712da) (w 0xa4c1eb876b07ea 0x1041ab80a50fc6 0x5843b482cf020a 0x2941ab815d0fc6))) (q (q (w 0xa4c01680850e06 0x22c016c35717be 0xf5c3b58a5a8083 0x272462c404b9a22) (w 0x34441eb876b041a 0x1c3432c815702a6 0x1061ab80411226 0x11140ab898d05b1)) (q (w 0xb601683570082 0x324401681570b09 0x1060868878805b 0x1c72167c75108f1) (w 0x574167432b8d5e 0xb3e0b0815f135e 0xb3c1b5c2c117bd 0x22c1b6842d06ae))))) (q (q (q (q (w 0xb6039802d0902 0x2132045cbe71239 0x37d20f9c1f3144a 0x1b244c342cf82e2) (w 0x14fe016808e8707 0x1fd42de8b791361 0xd5c0a98157137e 0x280c64f4573885a)) (q (w 0x1d4664787028ccf 0x1e363db81070edd 0x15cc1d7815319f5 0x3164106457386ae) (w 0x3bfc3dd83d70ed6 0x15cc2ab8c9119d6 0x25b629f843d005a 0x21924c2c35716bd))) (q (q (w 0x2a5a4e7c8d91382 0x1c7438687df0a96 0x1f6c62c8612944b 0x39e401683d70ed6) (w 0x14fc4c2857312da 0x2d9c32d88308ae7 0x1c0c3ed8c590e1a 0x14fc016835716be)) (q (w 0xb61ab857302ce 0xb401f83571995 0x1924570870c807f 0x55c40686bd0fae) (w 0x20144c681610e3a 0x59c0168357199e 0xd5c3ed86c30d8e 0x15ce3f289da8a7f)))) (q (q (q (w 0x2941ab86c314c1 0xb229fc02d0a7e 0x125c5834613998a 0x14fc74e8815137e) (w 0xfe44b6c613005a 0x1640928028930b 0xfd41f9839700aa 0x25b420480090076)) (q (w 0x57c0ae8805154a 0xd5c01f8985137e 0xb404080a50a7e 0xfe14982888053) (w 0x10b4039836d08e5 0xb474e8613092e 0x294c41f800880ab 0xfc66787d700aa))) (q (q (w 0x3a7440a8357131a 0x47c449802d1922 0xb474e8815092e 0x2b1c23a403f8c26) (w 0xa401f86c11b0a 0x10b403980810c26 0x832014c53f005a 0x19c44d8403f99da)) (q (w 0xfc02acd030fea 0xd5c0a9898d0bda 0x1dac0168ccf0fae 0x154676403f87ae) (w 0x1561eb876b0d5a 0xa2622287fd087d 0xcac10643979a06 0xa260ab828887e7)))))) (q (q (q (q (q (w 0xe5c1448f8307e5 0x26341eb876b00aa 0x1c3418a835702a6 0x55c0168ccf007e) (w 0xc54386403f8052 0xfc32e865b135e 0x1f6c0168ccf02ae 0xb662780298052)) (q (w 0x36201fc0290905 0x358c10640558886 0x19e431a808a8513 0x318c41d43978cea) (w 0x11162a7894a87e7 0x2582239c54f15a9 0x153c158453f8a9e 0x184e2a78bda8563))) (q (q (w 0x24aa259c54f0965 0x153c603483f8a9e 0x252e2a78bd89257 0x34324b0c54f12c5) (w 0x153c4e149638a9e 0x26162a78a7e92db 0x304a4e1c54f159d 0x153c2d84a5b8a9e)) (q (w 0x1a7e2a7869e8b63 0x3a253fc54f1699 0x153c56e40e98a9e 0x2a962a78d92952f) (w 0x1082563c54f18fd 0x153c4b344218a9e 0x2b3e2a78b1e92cf 0xe7a514c54f1451)))) (q (q (q (w 0x153c2fb439f8a9e 0xe4e2a783928bef 0x1432409c54f1025 0x153c322450d8a9e) (w 0x562a780148c8b 0x345a2a7c54f1739 0x12cc35c4ad584c2 0xdec61185b08967)) (q (w 0x2a1a2d8c3af0d72 0x161c55b4add931a 0x2c1e2a88f82956f 0x11ca58fc4af0d71) (w 0x12e46714b25881a 0x34443c74b4d8aa2 0xbcc714478f87ae 0x1ae441f89c496b3))) (q (q (w 0x2c5e0be8b16907f 0xdec35c84a70561 0x169c1ae815096f3 0x1b1c3118949032a) (w 0xd4c0b349498d86 0x177441849499292 0x2cbc0ec8236973b 0xd8c0f0815d046f)) (q (w 0xd7c363813f004e 0x5940b48b2e97b3 0x4fc3638bd9179a 0x9c1b4836303c2) (w 0x5a615989fa827f 0x1392597cb7110fd 0x256460540c38186 0x1c0c6658b7689cb))))) (q (q (q (q (w 0x277a4acc02b0fda 0x6dc0c88d3d190a 0x1d2c08187b88323 0x1dca081c73d0ee2) (w 0x1d3239ec7bd118e 0x231e44588670242 0x2dea5b8c9271935 0x2dde1a484ed09d6)) (q (w 0xdb41bd873b135d 0x41c0828b2e96f7 0x2adc3164b2f8faa 0x2d9c2a88ab79a6e) (w 0x9e413d823b02de 0xe7c4e34bcd8ca2 0x121a4e3c9ff13a6 0x27fc1cf89c70872))) (q (q (w 0x10e45488cf28873 0x224c47044398aa2 0x12342588445186e 0x1e0c4d78b2b06f6) (w 0x225c039807700fe 0xb5c5184893908a 0x78447b88251126 0x22ec1968bc7108a)) (q (w 0xc9c08b882a85af 0x1d146ad871b0fb6 0x37f40988135024e 0x1b2405287b3104e) (w 0x45c0768ae8822f 0x372c7154117828a 0x25aa0a2c76b060e 0x2df2183c75d167a)))) (q (q (q (w 0x1dac4df8307028a 0x4b409880f90d92 0x32940f88127026a 0x45e08b8b97014a) (w 0x45c6b58d3f1a41 0x27e08b809e824f 0x3b43eb412d8d62 0xf5c06084408263)) (q (w 0x329408b8d210ed6 0x191c2188888826b 0x92c38e881d1a96 0x22144488cb10476) (w 0x2f7c147828b06ae 0x49c096876b07ae 0x49e08b8ca5013e 0x1c3438e85751631))) (q (q (w 0x1aec35b8c91198a 0x5bc08b8d210ed6 0x329404f844d0aa6 0x5160968127050a) (w 0x2c6421887e71129 0x32446628bdf1ad2 0x2ac06089fd02ae 0x27c3b583d7028a)) (q (w 0x45c6908127194a 0x3a74131870c828b 0x1cc096880d198a 0x17c08b8d21024e) (w 0x27f2093c145194a 0x1adc0398157057a 0x3040938d610ed6 0x4b608b8d21194a))))))) (q (q (q (q (q (q (w 0x348465283d719b5 0x15546b4876b022e 0x348465280c107ae 0x5163b58569022e) (w 0x4b40a2824b0521 0x3acc3eb8ca5022e 0x1c54386412d822e 0x35843b583d702ae)) (q (w 0x27c08b8d21024e 0x34846b089af025a 0x3292096c127022e 0x2c9c3fa414583a6) (w 0x1c341ab854b1a96 0x1dac1eb81530e3a 0x35840b981a5025a 0x6c408b8d21024e))) (q (q (w 0x5160a28ca5036e 0x4b40938a671949 0x49c65281451132 0xbac652409f813e) (w 0x45c7598819131a 0x4d20a2c12d013e 0x49c6b08aa719de 0x27c57f81171a42)) (q (w 0x27e0a2812d194a 0x27c3fa80171361 0x45c1908d20802f 0x49c00b828304fe) (w 0x3acc3eb812d194a 0x45c6b587db022e 0x126204fc521002f 0x5c1064117802e)))) (q (q (q (w 0x4b600b853c824f 0x49a09ac65d1041 0x5c33841459896 0x72600b81c882e7) (w 0x9e20f8c017143d 0x1234558420d802e 0x9e664c8ac484c7 0x2cb212fc25f1261)) (q (w 0x21e213fc6b9096e 0x17b40934283844e 0x40479988788517 0xa463d387cf195a) (w 0x2c8215ec7250b29 0x5c6c14307802e 0x21e45e383348643 0x110600b8d26864f))) (q (q (w 0x208a226c97f024d 0x3ba24cc8251292 0x394a077c12b0076 0x29f40934125824a) (w 0xa8e00b82a28a43 0x15a29ec0171ced 0x106c5428059002a 0x249c4a48412802b)) (q (w 0x15d65ea885e8a97 0x2c12323c12d1089 0x5c3bb4671802e 0x1aee11e820c8d6f) (w 0xc9a38ac65710be 0x95c5bb4327802e 0xe1433b88b1174e 0x197439d89531d26))))) (q (q (q (q (w 0x95c1c58b768e4b 0x19dc33c88b1174e 0x7aa1c5c953041a 0x5c0f641eb802e) (w 0xce600b833883db 0x9ea19bc017066d 0x5c19a427b802e 0x14ce00b8532866b)) (q (w 0x14d213ec01704f9 0x5c29b4535802e 0x12461a484908a6f 0x1c2a1adc34906b5) (w 0xd24382470b8692 0x1c3e1a4870e8e0b 0x1b3a372c3490dc9 0x5c2a046cf8692))) (q (q (w 0x1cee1a48c308a83 0x2e6a3a2c349185d 0x5c63d476b802e 0x1ece00b8c788eef) (w 0x16323f3c34918ed 0x5c00e458d8692 0x20661a48e3e803b 0x2ca40ec3491c95)) (q (w 0xd242e740b38692 0x18f61a4863c8b9f 0x1afa394c3490e51 0x5c2fc46bf802e) (w 0x4be00b812e8bf3 0x20a2006c0170019 0x5c55a4827802e 0x20261a488089053)))) (q (q (q (w 0x281a415c34914c5 0x5c2ff4893802e 0x226600b8a3a8bff 0x2d2a498c01716c9) (w 0x5c659496b802e 0x53600b814c938f 0x17324fec0171745 0xd2462845cd802e)) (q (w 0x3361a480cc940f 0x2c72199c0170665 0x5c4774a1f802e 0x68600b81a091df) (w 0x2f2a51dc017149d 0x5c4754a4f802e 0x298e1a48ed691d7 0x1a504c3491411))) (q (q (w 0x5c30b40078692 0x185e00b88bc8693 0xa2237cc0170df1 0x5c0584289802e) (w 0x3e00b800e8163 0x28ba45ec0171a99 0x5c4714a2f802e 0x299e00b8b8691c7)) (q (w 0x2f32542c01716e1 0x5c45d4a91802e 0x5e00b82d69177 0x1ada16bcee5024d) (w 0x104c09346b78a4a 0x2ad654881269563 0x222574c499024d 0x12e42094aff896e)))))) (q (q (q (q (q (w 0x365448b4b05924e 0x2be07280ae963b 0x17ea313c5e10c4d 0x15469d43cb8796) (w 0x126e327849a80ab 0x2ffa2b8c6530ae1 0x41c63845fb8cae 0xa8e32682a29643)) (q (w 0xd2a530c0a514c1 0x193c56b434b892e 0x1be632786f895af 0xe5a389c0a50e25) (w 0x35445124397985a 0x1ae46218b30944b 0x230e18388c2964f 0x261a595c6af024d))) (q (q (w 0x37bc0934b318d8e 0x2d9650581269697 0x49a5b8c307135d 0x10940934b77904a) (w 0x2114293882e96fb 0x32240ce80a28a4f 0x314a0cec45508b6 0x1fc49c445580fe)) (q (w 0x1eec0934b879436 0x2e6e47187da972f 0x208219fc33f1085 0x55c11c48218d5e) (w 0x2e8e21e84e28473 0x71c5e5c653024d 0x10b453a4bcd9212 0x2f660e3812697ab)))) (q (q (q (w 0x15b66aa856d03d5 0x1c8a5edc2930669 0x170c5ffc5970e16 0x301e3038605031e) (w 0xa7433b861b0419 0x308e30b89169827 0x49a617c5e1122d 0x2f843754c3192fa)) (q (w 0x1f5c1058f8897c3 0x313e2f581269887 0x9f2628c32f024d 0x28fc0934c5380e6) (w 0x1dc38a4a3f8cae 0x25844d74c718536 0x8f438a8e9300e6 0x28fc481471590be))) (q (q (w 0x28fc13f8ab0947f 0x1e0c73785570cae 0x8f474989af18e2 0x186c5d44a3f90be) (w 0x186412180b709da 0x1b7437b86cf06b6 0x114c03486d90db6 0x24c1c7800b00ba)) (q (w 0x9ec12b8107012a 0x1dc54e86d10cf2 0xebc11c400b894a 0x1a6667874e80bb) (w 0x1a42f086c90eb9 0x474048852b051a 0x225c0f7838080d3 0x7ec66c85e10d92))))) (q (q (q (q (w 0x246034811f0072 0x1784048822b0505 0x3792048c069023e 0x2443f18039044e) (w 0x41c381811f00d2 0x246364880480d3 0x1a404ac7d70bc6 0x252034c11f0fc6)) (q (w 0xd4c29f4095999e 0x1fb208ec15706ba 0x178440242438bde 0xa0e36482578fda) (w 0x2e843814095812a 0x36340044095812a 0x2ac092428d812a 0x16644278645133a))) (q (q (w 0x6dc0be83571066 0x324c66589df034a 0xe40d982231c6e 0x1c6c3f685ef0fae) (w 0xa343f181190d5a 0x88e2a88cb48233 0x1f5a08cc11904ad 0xe0608c8ccf1672)) (q (w 0x34d43f884711acd 0x3b6c0b087f502ba 0xdb41bd89af063e 0xe0420e8a531af6) (w 0x3e408c803b1396 0x1f3a08cc52b051a 0x4343db40418082 0x43443f4381909a)))) (q (q (q (w 0x6dc669438f8faa 0x11c6075815288a7 0x1cc03f80f70f79 0x6940b7827d12ca) (w 0x3de0a9823d0cae 0x55c07b83530b09 0x1f6c23881531136 0x7d451640f78fbe)) (q (w 0x3de138815301ee 0x27fa252cc25037d 0x26bc2c2816f18a6 0x195c11e84a501ee) (w 0x1f7c1aa835302ae 0x256c25240f782a6 0xd4c0ab80f71066 0x6e207bc15306aa))) (q (q (w 0x11c44ad81bf17ba 0xd541a9815701ee 0x195459540f782a6 0x55c1a9895b1aca) (w 0x6fe62f88968373 0x55c1a9895b1655 0xac59444718caa 0xd546758ac502de)) (q (w 0x14fe1a9895b0fae 0x3414516816f03d9 0x11c623889af0a7e 0x1c0a29fcd0503d9) (w 0x1eec35781b908e2 0x74c0d281b50e3a 0xd4c4ad87d701ee 0x15f20dac15702a6)))))))) (q (q (q (q (q (q (q (w 0xd5c4d784830c12 0x6ec76983550b6a 0x54c0ab835312b6 0x182476941b9836a) (w 0x11c430b880488e3 0x1fb2238c6550d22 0x2c44343848391d6 0x22245fe860b1362)) (q (w 0xd7c0dc865508e2 0xd542da87d703a6 0x256c0dd80f71da6 0x6d40a9815706a6) (w 0x6c40ca8db8836b 0xd4c6698ed30b0a 0x6c61ff831a832b 0x179c0df41b9806e))) (q (q (w 0x1b1c2d341bb8bba 0x65476981650d86 0x275c05f851506ba 0xd7c1b08157154e) (w 0x6fe0a980f7036a 0x45a18dc2490c61 0x272c3f6831b0cae 0x334c2c2871d03ea)) (q (w 0xd5c0ab8453032a 0x1f6c07b815306a6 0x3de0df87f5036a 0x22208bc07f1705) (w 0x27fc0caca5f0962 0x114e29a89b0837f 0xd5c6828b09024d 0x194c3eb85ed06aa)))) (q (q (q (w 0xfda238c7d71502 0x1f6c2388a810056 0x3dc3868353034a 0x54c1aa84a50fae) (w 0x1a1c475447182ae 0x1fb4329857d9362 0x17b432984710f1e 0x11c607b870d0fae)) (q (w 0x1f6c0b885ed0a7d 0x26c229fc3d70fae 0x24f42c2c7f502e6 0x17b41ab81a50a7e) (w 0x12940e987db0cb6 0x11c40ab815306aa 0x14fe3eb80f70e1a 0x1f6c0d283bb1395))) (q (q (w 0x55c1aa84a503a6 0x1f5c07b870d08e2 0x74e0a9853f1106 0x18ac4d5867b1139) (w 0xeee1ab86590c9a 0xeec238cc3b024d 0x54c07b870d02ae 0x14fe5b38126894b)) (q (w 0x55c2528cb10776 0x74c0a980f70e1a 0x182640f889c894b 0x55c2da860d16b9) (w 0x316410d815306aa 0x275a252c0f7094a 0xfe46ca8889100e 0xfdc01e828d16ba))))) (q (q (q (q (w 0x86c4d88af3137e 0x220c07b835506a6 0x114a305c1d302a6 0x3dc38684a50ca6) (w 0x1c3462784a58c16 0x2bb444e460b81ee 0xd7432c864d135e 0x49a306c70d06ae)) (q (w 0x183409346199d36 0x18ae32d81268c37 0xeee0ab86530775 0x74c0a98cb116cd) (w 0x1c342f583bb024e 0x74e0a980f7094a 0x2a9a348c3bb0e19 0x1a4430546d192f6))) (q (q (w 0x74c61d815301ee 0x54467540f782a6 0x9641c6874283a7 0x182e19b83391816) (w 0x234a36cc64b024d 0x3e0236dc8a30bc2 0x1b765f581c70bd6 0x1b6c2778c2f17d5)) (q (w 0x146628c8cc28def 0xce23a1c23d153d 0x173c5a44287850e 0x1fc610a82110b2e) (w 0x181c30281cf0c15 0xdcc00187f1066e 0x1b9427787070e42 0x29c444787330e0a)))) (q (q (q (w 0xffc251849f07c6 0xf7c2e786048007 0x5642cb8606839f 0x1c1c3908373039e) (w 0x13bc2768a090dca 0xd41ff84a3093e 0x19c03241598006 0x269c0e586a680cb)) (q (w 0x19e3bb8a5102b6 0x320c0e7c6b10fad 0x165e105860686e7 0x181643680b91099) (w 0x49a0f5c16f03d5 0x1b44e946e58dea 0x1c1e78087b68e0b 0x1f6c7858069024d))) (q (q (w 0x2e644c68b628eef 0x1ef47a487771afe 0x1dda083c0a5020e 0x13bc3fa4777814a) (w 0x390467247f19362 0x201e6af871b014a 0x357c3458e410f39 0x201c3bb89b11376)) (q (w 0x2032083c1070226 0x1f6c684811393fa 0x1a60838069014a 0x1a2083c17104f5) (w 0x195c14440698d8a 0x1a8a403c2d10eef 0x22f43ed489b8c66 0x178c4fe4965814a)))))) (q (q (q (q (q (w 0x294e30b87d692f7 0x18ba034c0690ed1 0x26fa130c26b04c2 0x14dc432406980d2) (w 0x1a4c093426b90c6 0x2a76553898c9503 0xd7c23385a51355 0x2a9e0ba8126953f)) (q (w 0x2372034c6cb00d1 0x17bc2f688a519ce 0x2bce240862295db 0x39e40934b098872) (w 0x357c2b888949657 0x22442c481710b7a 0x1f5c0bf85e30b02 0x8d41138c5d112e))) (q (q (w 0x2940b6830f068e 0x3dc1aa835306b2 0x26465084b7113a 0x2664ff84671356) (w 0x8f444480b916d5 0xbb44278b9301d6 0x264118814104de 0x57404cc0a50f7a)) (q (w 0x3e405287db00d2 0xb0c01288108283 0x20420b6c34701c2 0x5b2118c30f0622) (w 0x1a40a082310192 0x13bc4df416d81f2 0x13a4365816d0fea 0x10842bf85a282db)))) (q (q (q (w 0x38c036809b00b6 0x2bdc050405b8526 0x9c02680d1088a 0x355c6dc8ce300b6) (w 0x2940af81570fbe 0xd1c16182c90526 0x1f5c4b28090809b 0x27ec6dc8ce303ee)) (q (w 0xb0c05281570fbe 0x14bc026815f00d2 0x1f6c3658099137e 0x5b42748141014a) (w 0x13603480f9068e 0xdd402c81f9008d 0x36e44e984890722 0x27404d809713f6))) (q (q (w 0x3024013802500da 0xd1c161804d01c2 0x2943ed80690132 0x96274814101f2) (w 0x1b1411e8a171019 0x18542714047885a 0x55c3ef8ce3008e 0x5b401282ed0462)) (q (w 0x50405287db09d2 0x1b14614880c804b 0xbb4118815719c6 0x11e0128141014a) (w 0x299438e8f830905 0x20443eb87df02ae 0x355c6718d631a16 0xb0c0a080a502ae))))) (q (q (q (q (w 0x1a407c8047068e 0x1f6c034809902be 0x294a023c0f9014a 0x26ec4028d571a16) (w 0xd1c16186c902be 0x2943ed80690132 0x136023814101f2 0x1f7c05c84030cf9)) (q (w 0x1c0c3fa8c3f0462 0x94023804d05da 0x960a080a50fb6 0x27ec6ce82691a2d) (w 0xc24161815f02ae 0x2640128a390d8a 0x3e405287db00d2 0x1a2c4bd40258282))) (q (q (w 0x3d9c3fa880d1022 0x1f5c11680a50fb6 0x5846ce8b63044e 0x3e405287db0132) (w 0x1b14012822d0282 0x22f4671404780d2 0x55c3ef80a50fb6 0x13bc39f8630809b)) (q (w 0x25946ce81571022 0x1c0c4df804d0fea 0x11c0b087df1ece 0x1f6c03486cb0132) (w 0x8b40a080f9014a 0x9601282270fae 0x1c6c3818101137d 0x1ef2012c6cb004a)))) (q (q (q (w 0x943a84047991e 0xa3457640258d96 0x1363eb817f024e 0x1f5202dc9fd0fb5) (w 0x1b647387630216 0x192204bcf8f024d 0x1b1404cc157131a 0x1a4012808313fe)) (q (w 0x26c4ff81608137 0x26e03480250106 0x195c3658d090099 0xb1404d80a50fb6) (w 0x136364868300d2 0x27fc026815f1a15 0x1a416280250106 0x36fc512404d8682))) (q (q (w 0x3dc0a881ef05ca 0x276216824f02ae 0xec1bf81571819 0x122c2d3804d0cd6) (w 0xcec04e8ad3090e 0x1b2468489a9058a 0x1f6c04189ff0d8a 0x1a4012809b014a)) (q (w 0x1f24402404d81f2 0x55c4d88151101a 0x20c4ff86c50d92 0x27422d80d28143) (w 0x2842468bd30146 0x3424482804d02ba 0x20c4ff86c50d92 0x9404d80a50fb6))))))) (q (q (q (q (q (q (w 0x27fc0b080f900d2 0x9603480250106 0x1361f683eb07a9 0x3c2034cd51024d) (w 0x43c3ca409b89b2 0x1f5a04ec0e70e96 0x9b445440a1933e 0x2d5446e40d1804e)) (q (w 0x3861c0885681a7 0x7f40ff81971df9 0x39e4bc812681c7 0x2812080c4dd169d) (w 0xe3c473410f804a 0x1b440f78ace8283 0x12c42a3841f084e 0x42408280090ed2))) (q (q (w 0x9407c87e30e06 0x940cf810f0a06 0x1c6c08887e282db 0x3c404187691626) (w 0x338a0bfc02501f2 0x55c38d87db1322 0x2f466087e30fbe 0x5fe012817f0156)) (q (w 0x1f7c38d89910fb5 0x2ac05e8cc10fc6 0x65e0bf843d004a 0x1c6c0888e4901e1) (w 0x44601287e301f2 0x776281806f03b9 0x5840ee808314b1 0xd5c21b81970222)))) (q (q (q (w 0x44607c802502fe 0x19ac07784830fad 0x243b48e490cae 0x48408f8ce30fb6) (w 0x26fc3f181571982 0x3be0b68111004a 0x2f4090c31f137d 0x5b408880ef02ff)) (q (w 0x9409040ef804a 0x5b624686b88243 0x1da43eb85fb1971 0x1f7c08f82650e3a) (w 0x9407c87e301ea 0x65e4df8cc10fb6 0x20c0eec3250fc5 0x3dc2de41f7804a))) (q (q (w 0xec40ffc15703fb 0x3bc0fb819706d2 0x7dc4df4197937e 0x8c614587d6845b) (w 0x333c11ac70d1aa2 0x1f6c0cb822d0bee 0x2a343eb41979982 0x333c3868d510fbe)) (q (w 0x7dc66087db0bee 0x15c0cc801a845b 0x940ee401b80a6 0x66608987da80a7) (w 0x37b421c81ab0e39 0x12244d8837f05ea 0x943f18199096e 0x19ac3eb87ed0bde))))) (q (q (q (q (w 0x1f6c0bc83631982 0x1f7c01287e31982 0x14c07c8c17045a 0xde4034405383ee) (w 0x17bc4ff894b13a6 0x1fb4192866b0fae 0x33043ed80250fc6 0x14c0cb81f7045a)) (q (w 0x946c74053937e 0x6744e9405380a6 0x3e44a5848706ea 0x1da20bcc4450106) (w 0x219c3a684c10236 0x1da20cbc02506ae 0x115c260809d813a 0x1f8a0cec0250a26))) (q (q (w 0x5e402a41dd804a 0x7742ea87690982 0x11cc2a3819d0a12 0x17543f1405581f2) (w 0x142c2a384b10ed2 0x2720bcc02501f2 0x31c078409d804a 0x27607c809d0106)) (q (w 0x65c04e817900a9 0x29c36182ca80ab 0x39242588bc9009e 0x5840ae811b0ed2) (w 0x9466087e30012 0x3bc02a80f9032e 0x584165404f80a6 0x322405180131982)))) (q (q (q (w 0x944b18bd308b6 0x12c424280f90d86 0x26c26040138106 0x4c2a38b3f01b2) (w 0x4e07c80830962 0x26c44068e710fbd 0x1b0c27480d90fc6 0x15601280f90a8e)) (q (w 0x95c04dce370fad 0x2763f680f70bde 0x26c404e85371969 0x21c406847d02ae) (w 0x4fc06340a7895e 0x3644ff84730a86 0x29c4c787d7004a 0x26c2053c01300aa))) (q (q (w 0x29c406809d0a6e 0x6a02ac055095e 0x3e42568473079a 0xed4571401b86aa) (w 0xd5400d854702ce 0x3e402a803b16da 0xd3c560401b8026 0x201452485b90e3a)) (q (w 0x3dc0a8815f1362 0xfe401287e302ae 0x16e438e4055884e 0x20141058a491582) (w 0x55c07b815f1362 0x15401c87d70fc6 0x297c21383f9004a 0x1784660805a8073)))))) (q (q (q (q (q (w 0x129c2d28861075a 0x107c2118daf0072 0x3bc00d841b084e 0x264a00dc04f00a6) (w 0xe601284670d86 0xe439e84b114bd 0x55c6634039804a 0x6c01c81bf12c6)) (q (w 0x6c01c8b9a809f 0xe6213804f04ae 0x1c0c00481090fc5 0x1d843288830809f) (w 0x33c42f081090d86 0x6c01c85c90d8e 0x2f145f04053804a 0x15843ea40558d86))) (q (q (w 0x1b1c0298054814f 0x9c4012801b0072 0x1d6a029c0250fc6 0xf7c02ac7030212) (w 0xdfc2218949102a 0x164c244848706da 0x10a402987db010a 0x157c2e484b10d8e)) (q (w 0x3bc01280390206 0x6c08783f90036 0x14e2f085408073 0x32e2063c983024d) (w 0x196c32987db010a 0x3c444c804081e3 0x9415b86b901a6 0x4fc54188e0827f)))) (q (q (q (w 0x111435c80d301e2 0x9dc208841d12ce 0x9415b898701c2 0x13a078c0390036) (w 0xe400d80250836 0xb455e403981e2 0x26ac078cac7005b 0x261c07e84b10a8e)) (q (w 0x9407c84670206 0x4fe68981d481fb 0x151c0168703158e 0x6c01c802501f2) (w 0x5e631b87d6805b 0x9400d802d1409 0x8c2016c039146a 0x9416380d30c9a))) (q (q (w 0x65e00d802d0962 0xf402b822b0d99 0x274c01380f9032e 0x3f413b84b50956) (w 0xb425886b50072 0xc4a016c01b004a 0xf411b816502c6 0x142c0138a4d121a)) (q (w 0x3c42a3405786c6 0x3ec363805708e6 0x3f401682b70e7a 0x6c077802501f2) (w 0x23d443e402d8072 0x374068806e81e3 0x129c23980270192 0x3bc5be80d90a8e))))) (q (q (q (q (w 0x1b1c49380f90072 0xadc39e810301f6 0x1be012801b005a 0x109401686c70641) (w 0x34c2f58b7c8193 0x32400d802d0ade 0x193462740c9804a 0x15bc01282c701a6)) (q (w 0x346012801b005a 0x36406884b10a8d 0x3e4016806f0192 0x2812016c03901de) (w 0xb4012801b0d86 0x143409f8702805b 0x9407c854701b2 0x1ae401c801b01de))) (q (q (w 0x1be01684671356 0x3261608c7303cd 0x8ac3eb40d1810a 0x940378a0481bb) (w 0x12c450240fd8036 0x3f600d802501fa 0xedc1ea81df0bad 0x243412b85371292)) (q (w 0x2a9401386c700ae 0x1bc2398b2f01e2 0x3ec08187690d86 0xb407e82b70e7a) (w 0x3e4077801b0072 0x31344dd401b804a 0x9439e8d63005b 0x4444dd40398036)))) (q (q (q (w 0xe601c801b00af 0xe4205868d1361 0x270a01cc01b004a 0x6c4dd802502fe) (w 0x6c6b180390106 0xb202bc01b00ae 0x12c400d84671356 0x15c6b18a050072)) (q (w 0x58200dc0250036 0xb608784b114be 0x192417283050e39 0x1b1c0b3880d100a) (w 0x3dc4c689b10d86 0x6c23389ab02ae 0xb6016810f0962 0x1f8a01cc3330ce9))) (q (q (w 0xb43b48703020a 0x4245e2402d804a 0x2f243b440578e22 0x3b400480450236) (w 0x9400d802d0fc6 0x6c4c5801280df 0x1b0c6df4013805a 0x20e0ab815d02a2)) (q (w 0x1c3404189fd153d 0x3b43eb820b1536 0x32540158d3f100a 0x943f18013117e) (w 0x2e8a077c02d0036 0x1a2c68487f500a2 0x22fc05d89b101de 0x3abc3f1806f0026))))))))) (q (q (q (q (q (q (q (q (w 0xb407687d7004a 0x3922028c6c70036 0x1f8c4998b470baa 0x9400d802d00a2) (w 0x1c6c009811480a3 0x943f18051117e 0x1f8a028c1210027 0x16ec3b489bf023e)) (q (w 0x6c016801300a2 0x2a746814013804a 0x49c69688048037 0x33043ed80130a3e) (w 0x1fc45a3809d0fda 0x2ec00d87f50d16 0x6e4df80f71362 0x33043ed86c50225))) (q (q (w 0x963ef89b10d1a 0x27410d8ccf0629 0x55c66086c9004a 0x3544145870c804b) (w 0x333c18a8234805b 0x3dc0ab87db19da 0x358c67189ba80a3 0x34b45a1406f82ae)) (q (w 0x49c3ef87db0026 0x1f8c028809d0fae 0x96660806f004a 0x1bc012824d024d) (w 0x1f6c3ef8051013a 0x6e00d8cc10026 0x1bfc17c85cb06b5 0x972012c2af0dfa)))) (q (q (q (w 0x123c249802504b2 0x9f457588b10312 0x148a012c23d1c06 0x20744158477070a) (w 0x388c093405189f2 0x2763dd8bca80df 0x1f5a076cca3024d 0x35cc47140ef843e)) (q (w 0x3f60b988e681f7 0x24d413e823b0c39 0x30b4093410382e2 0x44666b886e821f) (w 0x1c2a08ac2f11365 0x22c4447837308a2 0x24e64083390126 0x81464086d7140d))) (q (q (w 0x48617a89a70406 0x1f5a09fcecd0715 0x6443eb412f825e 0x59644987b682c7) (w 0x11d20bfc3710935 0x12e43eb41919826 0x67617a8826832f 0x23c409041bf91a6)) (q (w 0x486605885f1006 0x30ca0eacd230fad 0x271c3eb41dd8876 0x1f5c0d0881683bf) (w 0x5bc13d41a18d66 0x7de5f684bc83cf 0x2382116cba70fa9 0x19c44d74231833a))))) (q (q (q (q (w 0x8de4a288ca846b 0x49a00fc331003d 0xf6c426424f9676 0x97603f885310a2) (w 0x642134cc2b0fc9 0x6445e1426d80fe 0x1774487426f90d6 0x3d32157cf53092a)) (q (w 0x282409142c38a72 0x124c21880b911f2 0xb164d785a1092a 0x243a164c1cd024d) (w 0x210a165c9070bca 0x87c5c043058bca 0x1f9400f8e5a843f 0x52c0a481ec861f))) (q (q (w 0xbd452a87da83db 0x1ef472f81648623 0xc4e398812682cb 0x235c3d584f10d51) (w 0x193c35989eb10c6 0x322c0934325935e 0xcce0718cc28663 0x247219dc17310c9)) (q (w 0xa7439243418a2e 0x245c2ee8910868f 0x237c32e8a2e869f 0x2ac21adc83b11c2) (w 0x372c422437f92f2 0x26ba1c0c8350f22 0x3e3c372438f825a 0xeb603f87da8723)))) (q (q (q (w 0x3a1d8c401103d 0x397c25e400f8daa 0xede76688f8876b 0x1eac1e6c4f10199) (w 0x202c46b88e510c6 0x1ad43258a0b11f2 0xcca1eac0af01ca 0x49a199c17d0a32)) (q (w 0x1ac21eacd7307aa 0xfae40a83df97b6 0x283442589951091 0x280c0f983eb141e) (w 0x34b407286b50d56 0x1e941e688de87d7 0xfa4099800111da 0x39435a81ed015e))) (q (q (w 0xe8c32281d08003 0x17f4269842d16a2 0x154421c8a030cce 0x1f5c05785690002) (w 0xdcc19b400181ca 0xa4c12984fb0e16 0x146c27b82f316b2 0x20e43ce896f019a)) (q (w 0x232c42a886d11ae 0xdc0f68001119a 0xc9469683eb0fae 0x39435a83d70d56) (w 0x653383d5015e 0x239443189d91239 0x192c50588d7015f 0x20ec72f88e68267)))))) (q (q (q (q (q (w 0x35cc099812683a3 0x10e40aa8d1685e7 0x6f40fc41558aa2 0x135c3a4822b064b) (w 0x5f4358815510ba 0x2e4655884f13da 0xa021e6cd2d046e 0x219435884ef02aa)) (q (w 0xa0642b89ed1e6a 0x256c5f4815506f9 0xf562a8817d0d62 0xbd450784ef0cc5) (w 0xfa650688491e3a 0xa4c19c82010649 0x205435883d5145a 0xf3414083e902fa))) (q (q (w 0xa0669682f307ae 0x15943a48bf90889 0x10e442e83a509ae 0x2f5c06c82ed010a) (w 0x218c4f684ef0cc6 0x2e4655845f109e 0xf5c05582370c0a 0x2145eb42ed8d56)) (q (w 0x27b479a88650872 0x21f2192c85710c6 0xab404943418682 0x145c47e8f570f12) (w 0x31a443f40938a36 0x1cc04280930ee2 0x193c4d7843902aa 0x21412340938682)))) (q (q (q (w 0x239447384391cb6 0xfa4049886f13d6 0x34c442e4093864a 0x221c4ea415590ae) (w 0x3e4c46f8877121e 0x7b4049814d02aa 0xa043eb803705da 0x15a407286ab1a5a)) (q (w 0x299c179800107ae 0x40441482c68003 0x3940008013135e 0x24e17a83de8003) (w 0x1de20a6c8d910aa 0x1fca0aac0850ed6 0x814101851b0f66 0x10e446881ab1b2e))) (q (q (w 0x5343eb803702aa 0xbd433184f509f2 0x21547b88f0d11b2 0x265c4368a6711ae) (w 0x39417980011196 0x5362a088628003 0x21f442487411239 0x43e009810e82ab)) (q (w 0xf62000c6c70001 0x91e35688e51b32 0x2f9c140c085181d 0x239c3b1850f0e72) (w 0xbb605c824707ae 0x396c58d82931035 0xc9607b81f885e7 0x1ab417982ed0456))))) (q (q (q (q (w 0x1f5c3ef817d102a 0x221c1ec42ed8bde 0x128414343418dea 0x1a9433b82fd05fe) (w 0x2a2c432863509de 0x215c3ee884d10c6 0x1acc35685f30ad2 0x38140c3800e850f)) (q (w 0x295417882ef0672 0x23f4425823d053a 0x1ab41ec84ef101e 0x3e05c85ef0d66) (w 0x3c47387411075 0x13bc1ec400f8172 0xfa6437887f079b 0xa1c05c8247001e))) (q (q (w 0x4356856905da 0x7e441b8168801f 0x8ac0be817b0d62 0x1f6c03f83dc82d3) (w 0x38421880b902d2 0x4c4d78b31056e 0x1ab41eb80e5001e 0x42f787d70d66)) (q (w 0x5a605c8154801f 0x12f2007c6c7001d 0x20541ea82e905e6 0x26ba0bdc7d70d5a) (w 0x359a12ec85704ba 0x212a143c00f109e 0xbb6356883b079a 0x5bc21c8af31969)))) (q (q (q (w 0x15441c5832917ce 0x26ba1c5c8fd11ce 0xf36039807f0872 0xa741e68e5b0715) (w 0x1ab41eb83408717 0xe2c1f443418bce 0x2e412382ed0682 0x5ec35986ad050e)) (q (w 0xf5c00085ef001e 0x5f4192417b8d8e 0x10fc30942478456 0x23c051428786ca) (w 0x19140358ad51e2a 0xa1c68f859d1ade 0xadc3ab85510ba6 0x1b1c0cf801301f2))) (q (q (w 0x3c0bd8b31048e 0x1f5c2f383d701ca 0x20e2000c0010bde 0x1fd2007c2f50a7a) (w 0x1c9c42840018002 0x192c0578a0a80d7 0x23c393833a811f 0x28e0b689ae811f)) (q (w 0x22d2047c6c7011d 0x214445988351cbe 0xa047a540af90d2 0xfe475583ee82db) (w 0x10c453a85230746 0xa74564417b892a 0xa064f38495047a 0xbd41798a551069))))))) (q (q (q (q (q (q (w 0x21445d688b50342 0x6866b980e510d2 0x2e9a143c84f16bd 0xa1c363885710a6) (w 0x404781a110ca 0xb6c17987d6850f 0xc9643e891d05db 0x2c5c3eb82db1361)) (q (w 0x1b1c47342db902a 0x5ec69486b305da 0x1acc6b982db135e 0x1acc6b98287064a) (w 0x5ee000808f0342 0x12ac2228985186d 0xc9644f878905b7 0x1d0443382db0ee1))) (q (q (w 0xdec3ed8743064a 0x3aa216dc6b30d72 0xc441a0c84b047a 0x33dc43f43118172) (w 0xc464d78311105e 0x5bc2c3872d0e11 0x155c11e8ceb1842 0x1ae416d848d0fb6)) (q (w 0xa1c05c81690622 0x23c35981a102f6 0x107437640018002 0x357c6b3408f946a) (w 0xe8c5ea8b8a82f7 0x30e44e2836306d2 0x40bd41a186f6 0xd4c4ad808e8003)))) (q (q (q (w 0xd1c425428786b2 0x247447e808b11ce 0xc46357834885b7 0xd1e17a88f30669) (w 0x3082000c0010fe9 0x15ba131c6b904c6 0xe5a1b2c0e50d8e 0x1b1c502438b8b0e)) (q (w 0x21da000c00101ca 0x8bc19143979476 0x8be20e803d0456 0x2144431805310bd) (w 0xfa67578d1a87bb 0xfae20c84df1229 0x22d21f6c2170671 0x49a201c8350e82))) (q (q (w 0x41ee440b8db6 0x10860ce891c883f 0x49a211c89d122a 0x108c32582ed185e) (w 0xbb445a44239ae6 0x420f84231142 0x1d0448b441f9ae6 0x107c1ee80b9108a)) (q (w 0xf741f580530002 0x100c0008d73083e 0x420f83dd0172 0x1b6c36c88d680a7) (w 0x14e6b9800100a6 0xf7624686b910a5 0x17e41f5c2931c99 0x5342f187d707ba))))) (q (q (q (q (w 0x192c42f884f10ae 0x16cc510440390c6 0x35f4161803d0aae 0xce442783ea883f) (w 0x1f5c20f8749042e 0x217c201814d0bc6 0x14c6b9800110aa 0x23942888760829b)) (q (w 0x55c1614403891a 0x1c9c2f187d70847 0xbb448b4427922a 0x26ba21bcd730853) (w 0x123424a843f8d72 0x1d54228c5f90887 0x1ac222bc339042e 0x277a22bc4570526))) (q (q (w 0xf40d98ea302c2 0xb0c516855708ae 0x287c2f187d702fa 0x35cc0008427086e) (w 0x1fd4099814d00a6 0x109e31c84288267 0x2cb42d2840d0aad 0x192c61686b906f6)) (q (w 0x14c0998127081b 0xce2214c0011ae6 0x28b43b1821707d6 0x178c3eb817d083e) (w 0x35cc21382ed0852 0x14c099840d029a 0x32fc46c43eb8002 0x178c3eb841f0ea6)))) (q (q (q (w 0x10341f588d3024e 0x35cc000814d0266 0x84c370413380a6 0x1d7439383390be2) (w 0xbc4177803d0b52 0x29543eb8715147e 0x23c455c8017178e 0x15a4422885f1006)) (q (w 0x14c1eb8d730002 0x215a0a6c1330832 0x1c9c1f5ca8b0bf2 0x35cc11a86b9091a) (w 0x534099841900a6 0xfae1ee83ea846b 0x3a9431283510589 0x10646b989af0862))) (q (q (w 0xb16424823d11ca 0x10640a6816907d5 0xd466b980530266 0x1be4051c0a30bf1) (w 0x1bec1f687470eaa 0x1cc35d43ed8832 0x20ea213c9610fb6 0x26bc1408ea50bf2)) (q (w 0xfb401e86fb084e 0x178c3eb83eb06a2 0x35cc072814d046a 0x8d6099841900a6) (w 0x20e437c829d0145 0x8d446b88d31196 0x10640298d730002 0x2f4410640a38266)))))) (q (q (q (q (q (w 0x5a60b48862841b 0x8d635c837b1649 0x2de41b687a9135d 0x1d2420d803d07ea) (w 0x2a2c73987d70272 0x5340b48419105a 0x53602981330146 0x8320b4c6fb02d1)) (q (w 0x1ae43ed84b1047a 0x1f6c11e8800841b 0x10640b4820d135e 0x28c0998053029a) (w 0x4e609c88d2829b 0xf45bc8ed11c05 0x39cc3eb81390ea6 0x235c4698839053a))) (q (q (w 0x4cc051814d10aa 0x1c7a029c00100a6 0x30b4000885f04ae 0x2142051c0530026) (w 0x43c029413391de 0xfc430f41399ae6 0x17843eb82c30a92 0x421881390bc6)) (q (w 0x4c61689af1ae6 0x420580a300a6 0x14c0098c2d1ae6 0x17841f88ae4829b) (w 0x26bc6168133024e 0x201c42a41338026 0x5343ed81330db6 0x14c6b980010146)))) (q (q (q (w 0x393415980e28147 0x178c3eb817d007a 0x261c13b82b7021e 0x43e08688e101ca) (w 0x43c3ed89e912bd 0x35cc00080e501c2 0x14c009810d135e 0x178c183410f8146)) (q (w 0x1f5c20f804e8267 0x39440281390bc6 0x14c08780a30002 0x5401e8a52809f) (w 0x213c3a4876f0273 0x1f6c02b8e02829b 0x106c01e8dba80af 0x2e466f87d700ae))) (q (q (w 0x1fc402871b029a 0x394218804f0fb6 0x26bc07c8d730002 0x30b408280ff0212) (w 0x43c05180530026 0x157c09c8778809f 0x13c44488d30f42 0x41461680a3021e)) (q (w 0x39402980f90026 0x21a2027cd730002 0x1ae2029cd7311de 0xfe461b405784ce) (w 0x1ae41bd8057088a 0x177443b8117135e 0x20bc3a187710e4e 0x21b4433886f102a))))) (q (q (q (q (w 0x2b9202bc053109a 0x26bc7528e930cde 0x1c9c2ee8877046a 0x15c40a882f047a) (w 0x2134436886700a6 0x15e027881480a7 0x15c3ed83e710fd 0x21e40298013135e)) (q (w 0x21b4426887d1416 0x24b2027c001009e 0x447088d31276 0x5f43af8cc280a7) (w 0x10e44858f930fae 0x3de43288053010a 0x217c45785691e8a 0x13c000891511a6))) (q (q (w 0x49c50a8de280a7 0x2c2202bc8eb0fae 0x4fc1948f5302de 0x1c9c20983cd0446) (w 0x14c02b8845178e 0x217c44b88af11c2 0x448a88d31832 0xbcc48b4053809e)) (q (w 0x3d143288f930fae 0x242c09389150ad2 0x234c02989490a96 0x4457885f1832) (w 0x18a42724053809e 0x218c66189e50afe 0x2145d740a382fa 0xffc1f487d70146)))) (q (q (q (w 0x2144431885713da 0xffc30586068147 0x30ac415865e821f 0x209c17882ef021e) (w 0x15a44da895309da 0x4e61ff82710d66 0x202c44e88b311ca 0x16a40de414d91f2)) (q (w 0x2d240be85cf03f2 0x1f5c10082111356 0x14cc275848d0cca 0x302c28d83e90a3a) (w 0x193c35983ff0a3e 0x5a6051814d137e 0x29aa0dec98d13c9 0x13ac385420d9106))) (q (q (w 0x19a415588b102b6 0xfa46cd8405080e 0xbc4177820d0fae 0x1fac4538883104e) (w 0x28c0a68169114a 0xcd4573870e8147 0x13b433484a10a66 0x1acc4da895309d6)) (q (w 0x2034328883d0fb2 0x283c4ee8f3507fe 0x15446f140a38146 0x5a65de8c0a829b) (w 0x22240b480850379 0x3c3426183e90fae 0x228c46b88cb1ee2 0x133446240a38146)))))))) (q (q (q (q (q (q (w 0x25e40a687d71e46 0x213c42b83ff00ae 0x1c9c2f080a301ca 0x1f5a02bc0a30bc2) (w 0x178c2098169829a 0x15c44188510e4e 0x2a4202bc7f50146 0x8364bc81bd879a)) (q (w 0x218c4168a8b11de 0x28c2f08727009e 0x4027805300ae 0x12040b7862284cf) (w 0xf3421c8cb50652 0x26bc0358413142a 0x1e441a8a130df2 0x28c13388b3114a))) (q (q (w 0x4027805300ae 0xa74106812680d7 0x1ac36d88d71072 0x13c00080a300ae) (w 0x15246f1405780a6 0x21741d2884f1646 0x402988651292 0x33a035c04f00ae)) (q (w 0x28c41b68b9f010a 0x1ac3eb820b11f6 0xe94000854b00a6 0x13c02b894910ba) (w 0xbcc4d8406b93da 0x13c02b894912f2 0x3c1c703407980d6 0x1f5c10580370fca)))) (q (q (q (w 0x152c4a4805300f2 0x1ac000804f00ae 0x209c17a88b480d7 0x28e441885100f3) (w 0x152c093805300d6 0x15c4a489790002 0x2122029c7f5009e 0x33e05c806b9a82)) (q (w 0x33c106c6510fb5 0x14c0938f0d1e6a 0x15c4a4854b12f2 0x682029c04f0002) (w 0x12342358551188e 0x3de447086b906f6 0x16fc508405790be 0xbbc0068469034a))) (q (q (w 0x15a44138d9b05e2 0x5343eb820b04e2 0x1acc47c880b113a 0x13c02980570fbe) (w 0x2cb44d740cf8002 0x42a880cf0c9e 0x301a067c053009e 0x102428883390926)) (q (w 0x1aa42758569042e 0x1d8401e899e842f 0x5f458b89af042e 0x366a10bc90f11f2) (w 0x1f5c223820b001a 0x209c17882ef042e 0x202c47c82710ad2 0x1f7c35988e5113a))))) (q (q (q (q (w 0x4027805300ae 0xac13c400d819e 0xfe41e188df1f22 0xdec58b81a10fae) (w 0x33c006864f135e 0x42b480570fbe 0x360298271009e 0x2c5c0158f910fad)) (q (w 0x217c7bc890b16f2 0x15e4a482710ad2 0x12c43eb8b9f1b35 0x33e4f686b9162e) (w 0x1f5a0d0c89d0841 0x1ae458b84b1027a 0x33c0d0864f135e 0x13c000800d00ae))) (q (q (w 0x532006c7f500a6 0x1f5a02bc17d145a 0x33e68880571232 0x49a09ecd110661) (w 0xbb468881a1869e 0x440280cf027a 0x85e0068d11009e 0x13c18980cf11a5)) (q (w 0x410b800d1a22 0x33e01e8278801b 0x3d14201865115f9 0x2bba10bca0f091a) (w 0x1ae46338217019e 0x396c78e42179302 0x154410b84bf06ce 0x3cd463386b908d6)))) (q (q (q (w 0x14c02780011302 0x6f41f54217801a 0x218c4168a8b10be 0x85c00680530002) (w 0x3d4a0dec04f1292 0xf34014813f0872 0x23844228bc7196a 0x340298001122a)) (q (w 0x13c2a88949042e 0x9e636b882a84cf 0x1b9c204803d0e21 0x3437d428192a6) (w 0x279c2fc42ab901a 0x8ec55b42b39076 0xf341948e9302de 0x26bc34c85510566))) (q (q (w 0x99c4068b2d0556 0x44a48551037a 0x85c0068053009e 0x85c0008330837b) (w 0x1c9a133c1bd12f2 0xace48782ab8bba 0xbb614e89390e4d 0x340008ca7064d)) (q (w 0x396c488432784ce 0xacc17687270bba 0x40de8267064e 0x17fa0dec217001a) (w 0x232c59689af0b42 0xa7446989490aa2 0x25e4189426791ae 0x85c0de883904ce)))))) (q (q (q (q (q (w 0x13c0008053001a 0x20545068a4e801b 0x3443c88690bc2 0x3440a40538002) (w 0x1f5c140813e837b 0x1c9c4d785e3092a 0x15441e6886f165a 0x2134436804f1292)) (q (w 0x14c000887910fa 0x340de8a0d105e 0x14c155887680a7 0x213443c81bd141a) (w 0x36000800d10da 0x1784029c94901cd 0x2144070885f13da 0x13c07280130002))) (q (q (w 0x27ac47740e7801a 0x3944a4856f11c2 0x378a09fc10d0026 0x17046fb87d7161a) (w 0x227448783a5123a 0x26bc79c864f1ef2 0x5f44cf41bd8026 0x104c0de8126842f)) (q (w 0x40738699027e 0x14a073c00d009e 0x39c36d89971ee2 0x13c07280130002) (w 0x23bc4704053801a 0x3944a4856f0202 0x4c4c0804f0002 0x4c05840e7801a)))) (q (q (q (w 0x2604073837e827f 0x434009800100a6 0x1c140544053801a 0xe7c2a88d3717d2) (w 0x23844f58a528153 0x4c000894900ae 0x3444006810d009e 0x39e01e821680af)) (q (w 0x261c4f587571042 0x434072801301c2 0x15c0298d11001a 0xac3cd87d6837b) (w 0x3c4487801501ce 0x193c15d89ed113a 0x42400989af01f2 0x67c0de880500ae))) (q (q (w 0x394000800d00a6 0x424038875a81e3 0x39c57440719a22 0x2014078813d00e2) (w 0x46888057037a 0x15e029800d009e 0xeac054816f1be9 0x27a441885e30fae)) (q (w 0x9dc080898711c2 0x3e40008949056e 0x43402780e5033e 0x15c3ed898100a6) (w 0x1c60068013135e 0x3944708b9d0ead 0x4c3ed8981021a 0xf424c40a992f2))))) (q (q (q (q (w 0x33c43c1813f002a 0x3940cf80f9112e 0xf400a40f1820a 0x1c44bc813e827b) (w 0x1e0209fc00d00ae 0x126402a8895027a 0x2a4078813f0bba 0x14c02b807112f2)) (q (w 0x67c07c8001020a 0x14e02780e5001a 0x402789490d99 0x15624d8770809f) (w 0x193c0278a2f10ed 0x14c56f887d10f2 0x40068013135e 0x36325880c8003))) (q (q (w 0x49a027c0430665 0x13e43994053801a 0x2024503405787f6 0x15c15286d700e3) (w 0x244c7a785228153 0x1d2402784010762 0x3c6431885101ca 0x3c411581b503f1)) (q (w 0x215c2f787d702fa 0x3c66b1805310a2 0x148a049c0931239 0xec44d780851b02) (w 0x22d447387631b52 0xbd470c8318827b 0x5f40278093027a 0x323445a404f81ca)))) (q (q (w 0x1f5c2f780938e9e 0x3c46b18053009e 0x1ecc1e2404f848e 0x80c09ec6a313de) (w 0x22d417a87e5040a 0x17bc3f588b307e2 0x14c078804f0fae 0x13e2f985a91ac6)) (q (w 0x19dc2508a630e65 0x165440c872281e3 0x84c07889430d4a 0x18d433b84a11462) (w 0x10642b48d6310ca 0x20b443187dd10b2 0x215c42884011516 0x3c602785f30e92))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,9150625511933514039327),(1,89804983679604162538499791698768595262126312260837390),(3,16617317561419300461217300369379508230),(4,1179664),(5,1349355714405606949383286932245319886013956121),(6,16643973235),(7,539796867865449268948152836128),(9,1761313),(10,557135586747643543626013876366),(11,337599989024353938238641815247747604021279),(12,136354878382177),(13,1008924524702572689),(14,737845512785097024938428432422),(15,20273059675297900876215268911184486446),(16,4612221996816663003168),(18,766339072451075670992446245148741264883388055741884727318),(20,14161666199),(22,126452024926255),(28,2535603294400404433204093330620472),(31,972895730905170071),(32,8855301933377975492641),(35,1008913529519079457),(37,932345736099323951),(38,71334740857013389673750668),(39,2765620475870267221688959203920759197427564575),(40,8275532638966704342385802854268950),(41,136347630067822),(42,58034047696683996455370807),(43,563003285037490208),(45,100063746400366),(46,129207382008015),(47,1121499123901980838),(48,20273039378020927273554197639621591080),(49,282280555164973319511150526504),(50,24784934882165987991535635),(51,556769080832045752530246919826658967158815),(52,126452025376823),(53,614073270038095623761451810842),(54,1008893187614277665),(55,128655343665262),(56,1010196854678518968820970029081),(58,8080516178031825715357),(60,4685746708379375713195209364299808),(65,131956899324098),(69,1117015867252506713),(70,69823362131476081516896302),(71,1085481322737418398),(72,1581168),(73,62264992723763139870842912),(74,869273900369584161),(75,8634085135075102277728),(76,136352462438514),(77,1085460979356147758),(78,128650578870375),(79,67077122220111),(80,1053944578527313966),(81,571990564692568856685296754720),(82,1581239),(83,5829702612525750116382),(84,170157800778005888907665418252958143086617),(87,74961001739458772418019360),(88,1117010367546867822),(89,14351832620417824284678),(90,64878367170607),(97,8117553791813754798236),(99,1117019163639890030),(100,616563963000163936112596926579),(102,2028481148540480599765180678905882),(103,579425761895389517357621043345),(104,75264155639668449232494707),(105,8486511185786645037089),(108,995415378846400626),(109,126456119107681),(110,132503030603822),(111,544750443698991235197847158899),(112,8265006138415519318049),(113,833264898855452814),(115,70730683775565250262589585),(116,69823546729544850863652978),(117,107214867447922),(118,1053955570422104142),(119,132503030833198),(120,185597648390793044623982228373654731682544251861991455),(123,171),(125,119854485848119),(126,1008871195099791451),(128,67707889543628764788776993),(129,292184982321312132606376402966),(131,4353895502947090292758),(135,163354313698808549888188546031022871167008),(136,74961665822243224925659200),(137,136347630026807),(138,292766414593695776),(139,36574249231378683204657183),(140,71032915162900064906256417),(142,136355549864131),(144,326701979330544311642247713260690244624409),(145,549489738181656602),(146,788217356501598353),(147,8188248174),(148,9150639005135377711217),(150,67077591982135),(151,7158102348273845387296),(152,118210050646062),(153,549502384041812015),(154,549499633517682743),(156,11601273360482117982008413376541764370203873425830076712484895),(157,4612194984015327404091),(158,11419342051820731144905454058515598533399972954144),(160,1008911880251473953),(162,12483215470),(163,8855473083357954695207),(166,614090803705735646922770079858),(168,1589415),(169,1589419),(170,74960485185552423896703002),(171,227),(172,6026710436276775317630077617488561822109723161206476117368857),(173,14905419600110310195234),(174,1589417),(175,1589421),(176,1589429),(177,1058448727105191982),(178,39049622189089378619321477798050398238),(179,15772426434),(180,614090803705735646922769580078),(181,1117021362663121002),(182,41210429097484695157603912787048472654),(185,68727396483163),(186,128658297176175),(188,1085481321059459118),(189,2031730),(191,4464575984433388511257),(192,72543150100180579761258528),(193,8486322025807343845518),(200,299617157061888159639765704726),(201,1080993118353318063),(202,8302003214303781699735),(203,8855495628299160141870),(204,136351656657006),(205,8634085138373972074527),(206,571986937804168339576255373344),(208,1080992561751867510),(209,113262180917326),(214,262473513392659557448776220682),(215,10994736881380184383498),(216,542281209981985938386473713678),(217,1058442131310518414),(220,4442367672172428807261993669230623),(221,123708145262699),(223,39881525649966416505730583407951831072),(227,126457662636143),(228,302090618624732396830691950606),(230,1053968771675185248),(231,127005942538286),(232,67706561058250399892856864),(233,1040455773166624962),(234,1080969475362611232),(235,1080993118353580239),(237,8855301930080044179488),(238,1121520566727778418),(239,8670811923511693918240),(243,752166012715458582),(244,4058499894839557218318),(245,752161614132011022),(246,60476293931022),(247,16108052674),(248,68727396483179),(249,105565599793213),(251,70729761339241133377019936),(254,15772434634),(255,1925322),(259,126456052023415),(260,13020282926),(262,12214804599),(267,8634116660276856479886),(268,2271877479334687806636249575604240),(269,16108011631),(271,8892366574258851537069),(272,963870386419859479),(273,8671010161618616500338),(274,1085466478256726191),(278,5829608026489758154782),(279,596757828733772546174040121489),(280,39881525664821696977155150005276205088),(281,463901001410535466),(282,8671010169866900070594),(283,8265123232001669980187),(284,129207382008010),(288,18943649122957368540276134029824450600),(289,13825335343),(290,842273747646120104),(292,102816485367922),(293,102816619585650),(294,6457076563563996700704),(295,7895918099366740344862),(296,8265069192108703334433),(298,105563317805113),(299,16107815023),(301,1116992773347090489),(302,41210611658984213612433348974248124447),(303,2373319253934111589751169952874530),(304,115461137539186),(305,69823804979453879015882808),(306,8265006132368273170465),(308,8295815047059198594157581514850336),(309,1116994969887686714),(310,299617157061888159639765704735),(311,41210489964522357731604262963634429974),(313,37783322480813119646203930),(315,1008913531800895521),(316,2028481147634597968364542093492258),(317,531455546046595094),(318,531454995955236886),(319,8855477611153751400601),(321,13826007151),(323,8892371088854467666078),(324,102262501171310),(325,67078128984111),(326,79172287078433),(328,1080950782457413665),(337,4464575984431777832985),(343,5030631863654896800303048160911447),(344,977397681265098894),(347,1008911880251703329),(348,1035951071812313184),(350,15053047625036465766440),(353,614090803558139171936910303347),(354,2765597333844362201854277561251556328894586911),(355,9150593972440189042721),(356,8634112177563855929440),(357,1117021365884354671),(358,8634058129426230091926),(359,3800421123141765816351),(361,1053962171786944566),(362,304557128347483404903075020831),(363,8855491117548076662894),(364,1017933376915914866),(365,337597330710339236236772941892486374359071),(366,549471593488007194),(368,7158187983745028841627),(371,1080966172600033338),(372,1053955574985515066),(377,38385170492563711268946481878292234271),(381,4169401060405050335257),(385,2515266397298923014271456770277404),(386,1053942375812751414),(387,67077927714903),(389,62266763971489332801699872),(391,20771662172869205277412538938439352352),(392,1053937978437427307),(394,8523413693780991590574),(397,1017928977057489010),(398,508942495175229478),(399,105563586043937),(400,1080990368231538806),(401,596757828733772546724802691217),(402,596758131334310967687963967512),(404,4353683833213707083798),(405,15704899695),(407,1035941176476033082),(408,8855491099956159103034),(410,35738154893344),(411,35738154827808),(412,35737886392352),(413,837734409259671610),(414,873803893511127196),(415,8855491099960185634870),(416,450647655464916501195674574879),(417,106665514344604),(418,1062978719843835950),(419,7158160928054954123296),(420,128650981564526),(421,37178269419326029202448409),(422,262473514573408822846990909450),(423,131957099823215),(429,72544183262010626829713495),(434,8892258490609593229343),(435,1116998272919207993),(437,136902218277017),(439,4353868498393367126038),(441,8194665463790764357961313002332194),(446,117661570236615),(448,594273485252010158452210319392),(449,1085490666102980641),(453,74961998007769329879113784),(455,117655932354615),(456,8634085146074782023776),(457,8670956122272788218050),(458,70730646931632093518160014),(459,8633940984702653956143),(460,8855446081008154804368),(461,571993890308614609263431770214),(462,1080969473349263407),(464,37783433377478933802876977),(467,35968457975834282608156703),(469,1058459725644292241),(470,100061396852759),(473,74960263297668294092652576),(474,579418202529880123189724897312),(475,136347361517656),(477,13087203431),(478,4501501008774590865485),(483,113813212414094),(484,8855256894083166642233),(485,864793943195000865),(488,129206643695786),(489,1053948977983373466),(490,614089292400774581657894510706),(492,302090920856209824533436432410),(493,274852008419498889360626147350),(494,74961924220789191112073274),(495,8523220016997251645472),(496,495439944778072078),(497,495439944778039310),(498,8486466153638326837385),(505,8265123229802110042144),(518,74962256293717612289777779),(519,1085496716705767622),(521,131957100494959),(522,1085481323207401670),(524,136351656632435),(529,74962256293696170202882163),(530,136354877857907),(538,891353402645471220991630442568),(540,1058472920454709362),(541,120410819158130),(542,120410953375858),(543,127008090218582),(544,1080977168454828079),(545,1040445321497026649),(546,977399330331181209),(547,9150639005139001606187),(549,616567892599378012461369319538),(550,1080992568865407094),(552,38385657139171345671491877038555856928),(553,7919788142),(554,35667554821614120716255263),(556,4169459609948985540622),(558,1117021364273741935),(559,981886981669904411),(560,508942496047685664),(561,8634067138824910782578),(562,73752592536779443454320793),(564,19940712121438404135620792215157440546),(567,1085474174569537681),(568,107214866923630),(570,531473140380483606),(571,531473140380385302),(572,531472590289027094),(573,8006603065755599036448),(575,37783175050993310567456799),(584,14942407690241203429452),(594,1400910),(601,9187518998432672481474),(606,128656685891695),(609,8855419053355559501905),(611,1035933479626268736),(612,292188005004832083848032673817),(613,37783396492986988374745143),(615,549489738181656650),(616,1080992568462647392),(618,8043645190834743615543),(621,1008892086759727135),(633,8634062633025789968498),(651,37783138157505163483897887),(653,544988886527975456),(654,4612122917624390877215),(655,508960090381475872),(656,8855473050372807721070),(657,53332220182560),(658,1080990366620901488),(659,72542633564371650863349792),(660,4612167953620597694493),(664,37783101309056311812956207),(666,68727396524142),(668,8523413677836462268531),(669,594281949060922034215614799931),(670,544971293066715168),(671,15704440942),(674,1035947773277429850),(678,563003285104230429),(679,8302030249098034733250),(680,129208120270962),(681,15705358563),(682,15436898419),(683,15705333875),(684,981902374430728293),(689,16712032450),(691,37783396411907901363773471),(694,294663885563072229661584252942),(695,8265069192108837552161),(697,74961296558534650264682528),(698,594267438519785069531676008473),(701,569514684835354546158457716783),(702,64878904205359),(703,9150666051479267647654),(706,14630699118),(710,299613227610234533879222730786),(711,1053945129088696474),(715,4169459613797343305775),(716,136905372786883),(720,9150593986729276547159),(725,8486466157489234174016),(726,1035941176207663182),(727,4612235521360111607837),(728,72846451641947976141234370),(739,563003285641371677),(742,9150593966940214902880),(744,864776896872423488),(747,131957302050988),(748,64878568890427),(749,131957301805228),(762,309521584070648515997811302488),(768,1053968768856678506),(770,8043645209524696244251),(772,9150463315819427921952),(774,1035951623179362423),(777,9150643533480191475826),(779,67078129066031),(780,1035945574254198894),(781,8486515697085336993902),(787,508966136822898705),(789,67077592113207),(790,134155586650226),(791,134154512908402),(792,124258908258418),(798,1393932703142758196232656447911020923403493410),(799,517963990832963606),(800,136905641074802),(801,1121520564580032626),(803,8855256877590492594263),(815,123314861355260900778098742),(821,788217356233130129),(822,6862837375893064073265),(831,9150593972439249518625),(834,1085494517682487497),(839,68727396483131),(840,15436636279),(842,128657491779707),(847,8670956116774760267930),(855,11677851755),(856,127005942538415),(858,1008911880251736097),(859,8855473083362116059248),(860,127008090284239),(862,136355549864130),(863,67078129016911),(871,1751918947952836614),(872,1013430325769355422),(873,2312442300355490579888528234397714),(875,15089887040847405711394),(877,1080983771161682010),(878,8486484171882308051037),(879,14499591230488700059682),(880,14647165183078376472610),(881,936862535235526801),(884,37783433386475137605541914),(885,7084387480700335816734),(886,932352336927637648),(887,14905428604010761609222),(888,11031603344631304355874),(890,1053965471932342368),(891,8855419053356499083357),(893,100063678832697),(896,571993285735001815661434486886),(897,1294366),(899,6862900449929494741025),(901,1824012830304206920),(902,1884262),(903,1837523629186318408),(905,1117024664486863007),(907,294653608033182348305372545055),(908,136355549470817),(909,1277980),(910,1917034),(915,64878568759355),(916,20771662175346898966231294447360548936),(917,995357646566055968),(919,4612167936026263920666),(920,1080992568060010586),(921,53332488618016),(922,8855364983771751915550),(923,414381198463688735),(925,20771662185251023817211120256314605640),(930,36272091640008665385730100),(939,8634085138376321482785),(948,1245208),(955,102262299803703),(958,9150404751430206750752),(962,85768417247264),(965,950324398467506198),(966,6862900447730471485473),(967,113811735363694),(971,878307490923741217),(972,986395533261389980),(982,981868289570226200),(984,8523382168583667310797),(985,563016478237302816),(989,15704481907),(1000,1117024664487125199),(1003,1425454),(1005,1490998),(1007,1523770),(1009,1572928),(1010,562985691509030944),(1011,15089702383366206349318),(1012,6161707942969434431502),(1014,1687630),(1018,1785946),(1019,986405979695562867),(1020,294663884419202946561789394975),(1022,124259109585010),(1026,1966192),(1028,15052993577442018426905),(1030,2031736),(1032,98967590600828),(1033,616563963184649408843139489906),(1034,1499200),(1036,14942425704640249831496),(1041,131956831797359),(1042,131957100232815),(1044,67078330368087),(1045,15052993577442018517068),(1048,549504033107664927),(1055,8523391175782854901954),(1059,837769594504372278),(1065,9150593984536695742522),(1081,13020561454),(1085,119303521927200),(1088,4169459609948851142688),(1091,1053962166686457949),(1094,360331405596942367),(1100,67078129066087),(1101,1103450636370673724),(1104,1117005965272440910),(1112,53332488683552),(1115,4612194978517702271008),(1116,1117015867252736089),(1117,1080990362594361391),(1121,8855400992778769793134),(1123,1008913531800780833),(1130,927827290380312637),(1137,67077927714871),(1141,67078128787503),(1143,67078129066063),(1145,13020618809),(1147,549504033107746863),(1149,4058639521273291857951),(1151,69518990520955012274053152),(1152,1053968765031506022),(1161,100615582834774),(1164,549504033309073455),(1165,36876480542149558088843290),(1167,986407080079966322),(1168,4169256924873861890073),(1169,128656685785135),(1170,65289927304959721206308938),(1171,131956832059503),(1172,1035906536960811024),(1173,995415927595483293),(1175,119311038160928),(1176,309518258860462696725544697887),(1179,12282224726),(1180,1080992565644091446),(1182,986403780672577695),(1183,864740062561566745),(1184,1053962173465280654),(1187,123149664657433),(1188,129208120254578),(1190,9150620994039630798912),(1191,12550856818),(1192,8671005645374336917646),(1193,436897547735531551),(1194,74960263689502904633737248),(1195,4169401057656271274009),(1196,113262718074895),(1197,1040455772025577647),(1198,1053955575388168256),(1199,4243142982560129671199),(1201,1013426478418247825),(1204,9187523502030688821363),(1205,1053968770467840118),(1206,8302030249097497796802),(1208,1049458018310078580),(1209,554652147967826359132396912671),(1210,7489927596308643373082),(1211,4280162600086766542898),(1214,136354878636151),(1215,131957100691567),(1216,136353804632183),(1217,136354878374007),(1219,1008911880251637793),(1220,7084369463005371957271),(1222,1589427),(1226,2535603294399629561840217857720351),(1227,8265123235304366096417),(1228,391858252256043039),(1229,995364245246730300),(1230,4501523500381562552346),(1231,1053944579131490446),(1232,4612122903329330626591),(1233,436899197539835933),(1234,1044962122311065775),(1235,292766964349403167),(1237,14497112150),(1238,4612231017210728374301),(1239,1753174),(1240,124),(1241,292766965087731744),(1242,436899746758787103),(1243,8560329705974331457736),(1244,8855364996965891448886),(1245,14631256187),(1246,86322065391674),(1247,1835104),(1248,4501415426636164587551),(1249,986406526230118514),(1250,1040449725382910154),(1252,1058470171944542378),(1253,13893132430),(1254,1035941176878686272),(1255,65893319916306139481456671),(1256,292764215570325529),(1257,116561924391106),(1259,14765744323),(1260,37783175050993310903001119),(1261,136353804157047),(1262,1117005969500332110),(1263,810744151738220686),(1264,963875885588340800),(1265,117659959001207),(1267,9150593984536427307062),(1268,9150593972441799458873),(1269,1117015867252465760),(1270,1117010367815278650),(1272,1117010365936230430),(1273,126458467934310),(1274,1080977170870689822),(1275,1080977173152391232),(1276,8486511180284925698087),(1277,98967590625448),(1278,67078330368055),(1279,14430003350),(1280,8855446081551400108064),(1281,123159933321309),(1282,123158188507169),(1283,123315045737123898165157920),(1284,14315123814493904920648),(1285,1116998268691046464),(1286,1116998272918937664),(1287,1117015865104982112),(1288,1062978720179241074),(1289,9150512907648506642489),(1290,1080988718964031599),(1292,121502545149984),(1293,1080992564033478686),(1294,1044962120432017583),(1295,119854687215726),(1296,1040432130981970062),(1297,1053955573106466846),(1299,4169256924873861881881),(1300,69823546711526053099217038),(1301,927847083804196911),(1302,15503745190),(1303,67078129066091),(1304,292764765326147615),(1305,128653062004760),(1307,72543814183016161840848928),(1309,67078129016879),(1310,4058499894839288782862),(1312,126458199466099),(1313,70730646931632093517963423),(1314,1053965469784858720),(1315,7600567523956274872380),(1317,4612231018861204013112),(1320,123617277192009961460531234),(1322,517946946456313882),(1323,4612194984015730008106),(1324,986375740105891990),(1325,986399382491603098),(1326,8486484158688973414439),(1327,14497276099),(1328,136352462463135),(1331,119859250643054),(1332,1121528813870399654),(1333,9150666051477120147631),(1334,1116979576859156510),(1335,9150639008432972570679),(1336,481935193277063182),(1337,563012083009683516),(1339,67959316887796712585030799994839695394),(1340,563003285842771994),(1341,1116976274834137143),(1342,1080990362393010288),(1343,8302021240799134081227),(1344,64878904459323),(1346,1080990368232063094),(1347,1017933926738837618),(1348,544971292731113504),(1349,9150449853955188408377),(1351,34760712756848120325087279),(1352,69820004526785198222139414),(1353,7084369466306188484638),(1354,1116999922856960055),(1355,1013431426891710658),(1356,71032730740470035249758256),(1359,123709488128120),(1360,102815948431406),(1361,96218677321870),(1363,1053968770467315830),(1364,1013415481489416256),(1365,6161892629037869097010),(1366,113810124955694),(1367,1058466323049865370),(1368,1080992567254794358),(1369,1080943079768596527),(1370,571964872509834101765802745878),(1373,972895730905194646),(1375,986406529451376754),(1377,542264285204920222572702072854),(1378,1040449725315760270),(1381,5829463893707348770846),(1382,549502383840256055),(1384,1085485721589465289),(1386,1117016964818444402),(1387,37783433413509930248003671),(1388,120410617782426),(1389,1067421839351775324),(1390,1017933926738968690),(1392,36574249303445074409349167),(1397,544988887400505376),(1399,1040449725315596462),(1400,113812541137055),(1402,4169459615996366561327),(1404,1049400840953536559),(1405,4353724365611158724633),(1407,9187455948036211196055),(1408,1117019165250486383),(1409,4612194984014522097711),(1410,8855364999719905280111),(1411,71032915284523648158122098),(1413,986407080079573106),(1415,1017933926604423282),(1416,1058466322915647686),(1418,4538335941879778246681),(1420,1017928977057505394),(1421,37783433278374451018612767),(1422,8854941611871271780384),(1423,1121523315909517519),(1424,436896997979709465),(1427,8523377664983972364403),(1428,4058495388490882342926),(1429,128657491148910),(1430,9150666051479267893455),(1432,1085473073916936225),(1433,4353683833214512390166),(1434,864758206584176687),(1435,549504031027224607),(1436,16107036719),(1438,8855446079355061403737),(1440,864758206584201263),(1442,7896026206651471315096),(1445,1053968764830138415),(1446,594282251772267059997515833458),(1448,1085494518957400233),(1449,37783396502000237560561704),(1451,9150593953747551846433),(1452,4501298320399858393117),(1453,4612235521360850067547),(1454,13960241230),(1455,127008023109826),(1456,4169459615997977174063),(1458,9150449818766320451648),(1459,1917051),(1460,1053947878404218944),(1461,517946946456272922),(1463,4169450602749730758703),(1464,117655932395630),(1465,1035941171979771982),(1466,128655075270710),(1467,1080992565107310710),(1469,8523328116583991533599),(1470,1117019159613300846),(1471,8117553796211801309340),(1474,1080990369439408224),(1475,72544183072846247602348055),(1476,1121511768218574962),(1478,123157785567328),(1479,1117016966630621298),(1480,66196141946244982651985978),(1482,8855256894083166822423),(1483,128650780237934),(1489,990912328974418034),(1490,7084387473003217420304),(1491,563003285842886688),(1493,4612194984014522212400),(1496,69521499751073184987594848),(1497,119859653337152),(1498,4353683833213707083801),(1499,1080993118353596618),(1500,35667111960142563678347289),(1501,118207567044691),(1503,1053962167894270027),(1504,4665494005707749637782263225245728),(1506,9150449851754554531870),(1507,9150666030035837517881),(1509,67077927714919),(1510,1035941172315373683),(1511,1035930181091385402),(1512,83566574952471),(1516,1035941172315373686),(1519,13020627127),(1521,8265069173412978876431),(1522,510086307918688286936800813088),(1525,981897974974750798),(1527,842273197286178931),(1528,554655170651310261786093281305),(1529,127558852821063),(1530,4612231016109069262889),(1531,977349845126438944),(1533,65893541281724879593799712),(1535,297137347494842347175700660264),(1536,1080990367291924544),(1537,8670811983991746445390),(1538,131956831387759),(1541,508960090113040416),(1544,1121523315976560841),(1546,102266796204086),(1549,4169459592354651783182),(1550,95665095450673),(1551,12483256421),(1552,1044962122311327951),(1553,1080932088478089263),(1555,1040445877025063113),(1556,563016481593065532),(1557,123616834470152191827386402),(1558,136353804116083),(1560,1117019165787373678),(1562,8855365002463449587776),(1563,1058460275534569670),(1565,13087752315),(1566,131954415976571),(1568,4612231018861204144216),(1569,52592442599325622658883615),(1570,8855274878243026100282),(1572,136355146326136),(1573,1523835),(1574,120410953236594),(1576,8486430117692401696826),(1577,680108418610380838),(1578,9150296712868308394014),(1579,824246703410585742),(1580,15705358447),(1581,932333094467453073),(1583,132506252238926),(1584,123705662242846),(1585,8043600124601765904416),(1586,1053955574717079606),(1589,1058472919582457970),(1590,6161707942419343073294),(1591,1053968769527701568),(1594,36574175471421786570547247),(1598,117269494144196338226946082),(1603,123707272855606),(1605,1080992565912526906),(1611,15570853990),(1614,4501537039220809932831),(1617,128656685883470),(1620,119856968982552),(1623,15772180650),(1628,968391028141899890),(1629,8486367044206531452959),(1630,1017933926738862194),(1631,4612194960923368357905),(1632,14429905055),(1633,1040432681274695830),(1636,37782879758955350617096239),(1637,13020553358),(1638,1008911880117485601),(1639,13892968607),(1640,8486434619096563007647),(1642,436884901674221593),(1646,105561371533376),(1649,8338914727845095194738),(1650,986406528377864306),(1652,128655746359360),(1653,1040455773166624934),(1655,1058452577610752154),(1656,8855301933380123099169),(1658,927828394320977935),(1659,309521584070639497802768932919),(1660,65893541281724880130670624),(1662,8855274911783164182555),(1663,981902378725728346),(1664,7600923336362504347663),(1665,986391134678106271),(1667,106664440488106),(1668,1007731),(1671,9150602976892477169778),(1672,1499259),(1674,100615783194655),(1676,6752224486338085789729),(1678,1085494518957351078),(1681,1080969467644993568),(1682,4612194984015663161404),(1684,132504036835392),(1685,8633940996796946661425),(1686,16174211127),(1687,1080990368768385136),(1689,1099002568590942322),(1692,127008760971335),(1695,14429708342),(1697,1080930438875078768),(1698,106115355115578),(1700,132506587676791),(1703,113809185431598),(1704,15436013623),(1705,1581152),(1706,508963937866612783),(1708,16643956851),(1710,846779546565165170),(1711,16644595826),(1713,12483256435),(1714,107214665932886),(1715,16644587634),(1716,8670987648019868377263),(1718,990912328974811250),(1719,8043744285425212391538),(1720,36876591447815424607707186),(1721,14630740083),(1722,1035945572509343772),(1724,1040455772025569327),(1727,102265185591326),(1731,105560699969583),(1732,1000292126102584685182753374280),(1735,123158188392481),(1736,127007955992742),(1738,563003285842821152),(1739,4058576456583313965070),(1741,508942495779250208),(1743,8670983144970063831185),(1744,123707541356602),(1745,1080992563630825496),(1746,70726661961977578813620273),(1762,1058452577610760367),(1769,614066016520066948023932354590),(1781,8486430115490425069607),(1782,549472143847800858),(1783,128658296397871),(1788,8265123242997524987979),(1789,1058466322847604819),(1792,128655343706227),(1793,517946396499173398),(1794,517946396499173414),(1798,806213056735731741),(1799,4058639521273291726862),(1801,549472143847866394),(1802,128657893843040),(1806,68611041800172726217564247),(1808,355810761995763743),(1809,15704998011),(1814,8486213926217247629345),(1815,1085468127255675049),(1820,4169428079254035374094),(1826,128655344099469),(1831,914281307998478367),(1832,8670956117324985655441),(1834,563013732679901244),(1835,914292853273387022),(1837,562985691509096480),(1839,4612230989720387510304),(1842,4612194960923368480800),(1844,37783101309053013278023727),(1845,355820107844632593),(1849,4464621008333423632416),(1852,15705260155),(1853,8043645160598039691296),(1854,9150404801458388541468),(1865,391843957598208031),(1867,126457662529583),(1869,126458199982199),(1870,100615985487896),(1873,824254950418817166),(1878,544992736429408312),(1879,131955220668463),(1883,8043428996612623147089),(1890,106113476198430),(1892,515045322516465976012992290956),(1898,4612231007314721300512),(1904,66196547657538609962229900),(1905,131957099815024),(1907,131956026073200),(1909,9150512902143969075257),(1911,292766964349526048),(1912,1117019162029252638),(1917,864793391291850816),(1919,126456051982451),(1922,9150666051479267721384),(1925,16643973175),(1929,12483256427),(1931,1053944579600900150),(1932,8855491099955487432747),(1934,136351656673399),(1935,128653464657950),(1937,7600896314764337471503),(1938,1053968764628787306),(1939,128658296504431),(1945,131954348261472),(1946,1116994974384054330),(1948,1117010369157455950),(1955,1035927980054863896),(1960,1035951073422860384),(1961,9150666047630171045977),(1962,16107036775),(1964,1116978477548707933),(1965,927827291655610446),(1967,1080949679992873053),(1969,1053968769125048378),(1970,963853891463290969),(1974,1035947775424913498),(1975,126458199507063),(1977,1080992567254687822),(1978,1053968767111782428),(1979,1053968771272532058),(1980,1117024663345487984),(1985,8670987648569691291822),(1986,72543592520305420429623328),(1990,1116994970424639603),(1991,1053965470590263392)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577932 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24744d08693003d 0x4f200fc8f91092 0x1f643a3820f0426 0x1a4c02785f30b52) (w 0x159c31a80f105ea 0x3c43be801f1362 0x20ea00fc5a9009e 0x744472413d9cbe)) (q (w 0x67e34988ea827f 0x3c409f801f0126 0x19d200fc04f0832 0x1242f98219031a) (w 0xbfc17e87dd10b2 0x9ac19a85ef10ca 0x2a2c43286350766 0x10644288863105a))) (q (q (w 0xc3a049c01f009e 0x247447c86930b52 0x10644598b371092 0x72c35140f18d26) (w 0x1f9472d818b0432 0x212c17a86350f66 0x636349883d0fb2 0xbbc10c81871c09)) (q (w 0xa7402485f305e2 0x2a2429e88fd101e 0x67c0c6829d1342 0x12404980f10832) (w 0x2bc2f9804f003e 0x13c049813f009e 0x1262f0810e803f 0x22cc24a816d135d)))) (q (q (q (w 0x24e3498616809f 0x1f5a00fc01f0d99 0x20646c440f18586 0x23ac28d8aeb0d36) (w 0x21642b483d50fae 0x43e43285f310c6 0x2a2c1d6825d1569 0x214c4f6810f105a)) (q (w 0x7c0008c4d135e 0x43e42b8863109e 0x3c8c1058e571531 0x4fe2f083ff01ca) (w 0x5345a688530a45 0x217c1ff813f0fae 0x44278857021e 0x359a087c01f0aa2))) (q (q (w 0x193c475413f913a 0x1f43c58612829b 0x154405580b3161e 0x10d42278aea80fb) (w 0x148c1fe83fb0e16 0xa9c1b986df0e42 0x193c24a85690526 0xcd2059c203040a)) (q (w 0xff433b867904be 0x203c10180b30a46 0x53460f868d05aa 0xf543eb84950c9e) (w 0x17cc0878569027e 0x46af8c4d135e 0x1d1453b40b3803e 0x15c0c582951056))))) (q (q (q (q (w 0x1a3c1ed848f066a 0x247434682f50fca 0xdbc47c880b1092 0x305414e8a90827f) (w 0x4fc24a83db024e 0x26bc05983ad1302 0x7c0008d5f189a 0x122059c6cd021e)) (q (w 0xf5409e4049822a 0x239c4f58b370fae 0x7c0008c4d171a 0x2cc472888b021e) (w 0x31f403e8dec8167 0xbd415389a703c6 0x22cc45a8c9d092a 0x1f5a03ec8a70fd6))) (q (q (w 0x396c509807d07aa 0x68c45a89af1e72 0x21444418001189a 0x43e2a88adc80fb) (w 0x7c059807d1149 0x1f6495805c803f 0x125403e8a190185 0x1a1407285b1135e)) (q (w 0x266c06140b3875e 0x1f442b82f501ca 0x1a1414380b311ce 0x41d780e5101a) (w 0x24bc4e240b3803e 0x2012061c3af0d72 0x20343258d111682 0x2ce05984230fae)))) (q (q (q (w 0x1eac52d80ab02a9 0x218c424823d16b2 0xebc34280b31f1a 0x26ba08ac01f0002) (w 0xf7441685b104da 0x16f209ec419109e 0xf5c2d88359094a 0xbd41a0413f875e)) (q (w 0x30a429e884a82ab 0x26bc11c84e902aa 0x17209fc3af027e 0x4fc09e415589d2) (w 0x45400f80010166 0x4f64af89ae822b 0x4fe5968359107d 0x4fc0b6caeb135d))) (q (q (w 0x17602e83af09d2 0x27a411c813f0279 0x203402e88571076 0x7c1d780b3022a) (w 0x1294635405d8002 0xf5c1d7805d0167 0x21a200fc001003e 0x7c3f1405d91d6)) (q (w 0x39436881ee803f 0x400f81158d8e 0x4f621d8222803f 0x8e454b896d184d) (w 0x1a1403e413f875e 0x105c1f74187875e 0x4344df418b86ee 0x200fc01f031b)))))) (q (q (q (q (q (w 0x7e3f1801f022a 0x14a08ac95b0fad 0x396a029c01f0f76 0x244c3c0419f8152) (w 0xa4c15684951986 0x1acc2f386750ce6 0x18d42ab89a50b0e 0x68c02786728347)) (q (w 0x5f42c384bd0c6a 0x11743598557134a 0x12f2027c9230fae 0x13c632829d1342) (w 0x14c22e86f505d2 0x30b4144404f803e 0x257409341a38026 0x1eec02781b59416))) (q (q (w 0xa74131404f803e 0x21920dec64b0fb6 0x26942c381cb9882 0x218c42e83dd0d5e) (w 0x23ca0e8c5570d66 0x26920f1c0e5050e 0x39414381d30716 0x1abc48842198aae)) (q (w 0x7440f18e5b0432 0xb0c41241d1901a 0x74a0e8c55703a2 0x171413c41d3913a) (w 0x78e39986a70782 0x70410783230ec1 0x78c45841c18402 0x23e40e086d700a2)))) (q (q (q (w 0xbd403f890f1016 0x212414a8299123a 0x247417a87bb066e 0x74c4d7807f1c06) (w 0x239448788490d5e 0x744359855710c6 0x70600f804f00a6 0x2a2c0f1ca4b10c9)) (q (w 0x14c0e886b307ba 0x83e0e0801f009e 0x1bea10cc95f1085 0x13c0e0805303a2) (w 0x9b44254223803e 0x88c4b984951cb6 0x70410781bd135e 0x14c0e886b30aae))) (q (q (w 0x24520dec01f009e 0x20120e0c90f0bba 0xa7410c820f8bba 0x2cb464589af0382) (w 0x14c0e881bd1272 0x14e027801f0aae 0x261c3ab80e70621 0x68c11786ae81cf)) (q (w 0xb1c07c804f01ce 0x3943ab89870d6a 0xd22027c053003e 0x43402788e10bba) (w 0x39402982c70eae 0x17a41a4404f803e 0x13e02787e280a7 0x14b4415870b00cd))))) (q (q (q (q (w 0x13f44ca4067891e 0x1e4c711886503e6 0x39e00f8857101a 0x2e8c04284e912a9) (w 0x68e26289bd1386 0x39c0d189ed00dd 0xba442b8001009e 0x85c3eb40e7803e)) (q (w 0x22c42748b7e8347 0x20340f983350cd2 0x402780e5087a 0x9845168098837b) (w 0x74621e86b102fa 0x85e2318157171d 0x1414283887b01d1 0x86621e821709d2))) (q (q (w 0x13c000801f037a 0x88e00f806e837b 0x1f5c35882610131 0x3943cc82231246) (w 0x13c000843d003e 0x400f81bd0432 0x1cbc3eb41bd809e 0xbd43cf80ad07be)) (q (w 0xde463685828433 0x24ac5f181ab0b36 0x8640e882170fae 0x237c44586f511ce) (w 0x7c072843d037a 0x6ae073804f0002 0x7c0dece231939 0x20340d589af0c9e)))) (q (q (q (w 0x1f5c0fb86b083a3 0x39c00f81d11246 0x6ac4d7864f0722 0x39e366880d003e) (w 0x4344f585e7012d 0x39c00987570ade 0x6f204bc01f01ca 0x25c00f8f3505d2)) (q (w 0x388c1da805a81cf 0x203400f80e70fb6 0x1bd42e6405b812e 0x25c00f805b1f1e) (w 0x3942ec80e080b7 0x260434b86be81cf 0x4c07087570ade 0x7c072809700b6))) (q (q (w 0x25e327878e80b7 0x1ac40ab8ad50131 0x26bc00f80970656 0x13c072828716be) (w 0x200a027c05b101a 0x26ba04bc149063a 0x13c36641ab9052 0x6f651788e0809f)) (q (w 0x1f7c19a82f51361 0x13c3ed81d1853a 0x7c19f41f7901a 0x8bc52280e68433) (w 0x1d5c4c386b501f2 0x1a5c0de810d01ca 0x7dc0708757021a 0x203402d804f041a))))))) (q (q (q (q (q (q (w 0x13e3f180e5003e 0x1f5c22380371835 0x228436389150586 0x22d202dc5570c96) (w 0x16c09340e79cca 0x16e00f87bb009e 0x16c0dec6c70825 0x1eec0da801f009e)) (q (w 0x1b1c027405b803e 0x14042a780e8836b 0x10f410b80e989fe 0x6744ed41f79abe) (w 0x6d40fb89ed1ef2 0x16c6af804f003e 0x85e00f806f0002 0x21f45b481f70355))) (q (q (w 0x402d81bd042e 0x310a0dec04f003e 0x27b47bc890f14d6 0x7de6af864f1e72) (w 0x7dc10bce231561 0x16c3638013135e 0x16e00f81bd009e 0x21a443c864f11dd)) (q (w 0x1b1c711805b10fa 0x7c0de8013135e 0xb0c5bb405b809e 0x344402781b5081a) (w 0x5ec02d801f0aae 0x10640da8ab080b7 0x6f602d801f0f76 0x3a45d180ab00d5)))) (q (q (q (w 0x13c4c08f35041a 0x40de8d5f00b6 0x1ac00f821680d7 0x28a2035c7e3036a) (w 0x29fc6b641bd807a 0x16c20c821883ef 0x322c135420d836a 0x86600f81b5042f)) (q (w 0x88e5e3829d0251 0x83403f82191c06 0x10640da8b2d135e 0x7c035805b0aae) (w 0x86602d87da841b 0x3a635c80e903ed 0x7060e08e5f069d 0x3a44c08331024e))) (q (q (w 0x8346af86c70432 0x13c00f80011c46 0x21e2000c06b00b6 0x2da40da806b945e) (w 0x400f8a0d10ee 0x380c10b400180b6 0x26bc03f89810446 0x1b1c02d87db0026)) (q (w 0x3a600f804f0002 0x1b1c074806b10ed 0x2604027801f0f76 0x5ec02d80010026) (w 0x218c7b183488003 0x16e1828840809f 0x2e5a035c00116f9 0x358c03540e992fe))))) (q (q (q (q (w 0xbd46148b00836b 0x71a0fbc32f038e 0x2102106c32f068e 0x2bc17a85eb0a7a) (w 0x13a436e89d7041a 0x71c5808f5103ee 0x2be00081b5065e 0x247417a847f11ad)) (q (w 0x13a435341c790c6 0x16fc1d782f50472 0x24740e383af0b6a 0x358c000855510c6) (w 0x16f40d2891a838f 0x60a0fbc7370746 0x6141098763007a 0x3ab4250870b02b6))) (q (q (w 0x7dc27684eb0b1a 0xbbc1788a890402 0x36c425829d14aa 0x23f440785ed0fae) (w 0x155446c890908be 0x6d40e38d630002 0x3a0c1c7df015e 0x40c180db13b2)) (q (w 0x3e3ef80af038e 0x155400783af03f9 0x3e4df80af0002 0x3c48e8f270691) (w 0xb2c04e40af8002 0x60e000800f120e 0x36c0938e5f00b5 0x358c21280af0306)))) (q (q (q (w 0x13e000800f009e 0xb22057c4250899 0x10946b1800f009e 0x1aa007c6c70002) (w 0x358c000800f180a 0x13c3438b7c809f 0x4007821b0002 0x477d8b7c801f)) (q (w 0x3c43f404f801e 0x60e600812680d7 0x20bc1b68999135d 0x296c4a6841515a2) (w 0x2abc1d78795085a 0x21340558605015a 0x13c63789cd1802 0x6b2056c00f0002))) (q (q (w 0x29e433a80230542 0xe24394402385ba 0x8a0c2c7331162 0xbdc17c86210ad6) (w 0x36c417823d16d6 0x18d477d884d10e2 0x8e43a85ed0bca 0x69406d899d105d)) (q (w 0x8c43683af0b7a 0x21342128555015a 0x273443e806b1df6 0x4007804f18de) (w 0x13c0008c011a52 0x1b1c46e400f801e 0x13e0aa8aea8047 0x94c10882150481)))))) (q (q (q (q (q (w 0x37b458d87e508c2 0x1ae05c82f51cb6 0x13bc0918bbb174d 0x55606d89be815b) (w 0x6b62228abb13a5 0x1b8a007c00f02f5 0x107401e805907ca 0x2e147a887d70456)) (q (w 0x4c61840598bda 0x1b1c49341b58002 0x544948902838f 0x224436387a31c5a) (w 0x42407c80e51976 0x201200ac1c701fe 0x542ef81098d8e 0x39408081b483ef))) (q (q (w 0xadc4c38059001e 0x3e400080e501a6 0x166007810d0026 0xe6153863b0071) (w 0x7dc080c1b5001d 0x3c00080591376 0x6360c6800e80b3 0x63436881671c45)) (q (w 0x40608080e500b2 0x17b420e8e510fad 0x261c5c281cd1ea2 0x367c67840d381a6) (w 0x1b1c2ef882312fe 0x40406981c7002a 0x4072810d00b2 0x1b04000c7e3001e)))) (q (q (q (w 0x5658e88d2801f 0x16641d865711dd 0x2382069c8e31371 0x19202cc8a500b2) (w 0x1b3c6158433047e 0x13b4504870f000e 0xcc01a873302b2 0xe2518003093e)) (q (w 0x217a003c8e31071 0xce1ff891713b2 0xcc032c0a3115d 0x8c447340338986) (w 0xce2051c8571116 0x36544324101842a 0x1e220c6c85502b3 0x254c246800301a2))) (q (q (w 0x198417988fd101e 0x2e423385691896 0x1f9440780488007 0x198400187d70416) (w 0x67446c40038ad2 0x63400a80031112 0x28c019806516e2 0x238c42540039896)) (q (w 0x5428e8006802b 0x312c001805901a6 0x2142001c00f0002 0x145c48b4007988a) (w 0xffc4418078802b 0xce2618007002a 0x1661798c1d0fc9 0x203c44f8139024d))))) (q (q (q (q (w 0x5402c88b511fa 0x4625866102b2 0x22240df88d8802b 0x28c019801510aa) (w 0x5ca001c00f0006 0xffc48b801584e6 0x2e413940338172 0x1c0198127116a)) (q (w 0x402019c9b90986 0x14744d840598532 0x3c3fa8c4b0066 0x5441d40338006) (w 0x215c465823711ce 0xcea001c0030066 0x2f3200ac85b0ca6 0x147c53e40339896))) (q (q (w 0xce01984ef02e6 0x540198b730e4d 0x233a00ac00f0006 0xc62580151796) (w 0x217c45b8864802b 0x227c0f7403390a2 0x3dbc09340658a2e 0xca051c9af1262)) (q (w 0x5600a800f00ca 0x12344e7842d1249 0x1965df89171816 0x13bc28f80e50a75) (w 0x1960198c4b00ca 0x22bc45a8beb0275 0x28c0198065115a 0xc62580150066)))) (q (q (q (w 0x3a8c4ef4015801e 0x543fa40338366 0x194c03588e6802b 0x16a400788e1024e) (w 0x237442b82711896 0x5446588db0006 0x1ae04e88dc80cb 0x26cc58d821500c5)) (q (w 0x396c6f689c10352 0x236c47382f504e2 0x3c4708df91196 0x8dc03288df00d6) (w 0xc625801510ae 0x18c00a8bb080c7 0xe8c5c840038006 0x288200ac3e10e66))) (q (q (w 0xac79187d701ee 0x21440728865002a 0x1e001800f000e 0x1e9a00ac02b133d) (w 0x19667e8063819a 0x7ba035c1571349 0x2edc4eb409d801e 0xc04e835906aa)) (q (w 0x5422c409d801e 0x5f44ad836d100a 0x24ac03240158aae 0x23c440180e509d2) (w 0x33f47af806280cb 0x18e478880301ca 0x165a051c00f1009 0x543eb80a307fe)))))))) (q (q (q (q (q (q (q (w 0x5604e800f0b0e 0x365c1028203033d 0x23c478c89170f06 0x2232051c0371006) (w 0x25a405183ff17e6 0x28e2ab89a50fae 0x28a066c95b03a9 0x1c000809d002a)) (q (w 0x566258b71001e 0x220c03cc079115d 0x56003800f002a 0x154431882851459) (w 0x27621e8439021e 0x6c401580370345 0x27421e86c1100a 0x1664066409d8002))) (q (q (w 0x1ac2051c35906a6 0xdf450e40cd8d02 0x1cac03240cd819a 0x1e0c09b8ec880cb) (w 0xfe41fe80670242 0x80410280270392 0x18c7358d970eba 0x200c47889171e32)) (q (w 0xee43eb803701ca 0x18e1ff81c8804f 0x19423189d3004e 0x312c06687d7006e) (w 0x43608563135e 0xc0038015013a 0x1962cf806a804f 0x81410180610669)))) (q (q (q (w 0x245c78c82f51b2e 0xdc031803711e2 0x1b0401380650fae 0x9c40008c4b0ac6) (w 0x1c00a809d135e 0x1b0403c40158006 0x400380a3002a 0x56329870c800f)) (q (w 0x9e6258127000e 0x1d24019855315b9 0x2e240d8802b005e 0x217c32c89af087a) (w 0xbe00086c110b6 0x10f436081b11009 0x401380030067 0x148a030c0e512b2))) (q (q (w 0xd601a87e71056 0x20ac61582531c25 0x13e401a8953066a 0xbd401ac51f066e) (w 0x23a43fd81c91ede 0x26bc697865907fe 0x1c625802f00c2 0x400180270d82)) (q (w 0x225a017cc4b024e 0x1b0401789d70e56 0xca017c0030002 0x1b046974033806e) (w 0xdc62581c907fe 0x312c4758033135e 0x1c000802f0fae 0x1e3f68003004e))))) (q (q (q (q (w 0x26fa013ca2f11bd 0x2bfc52f402f800e 0xbc3ed403393fe 0x295c40740618eee) (w 0x18e0a5814f0ffe 0x247c2bb889b0895 0xbd421e8c4b1616 0xbc672800280cb)) (q (w 0x20f401a406180c2 0x211442582f50fb2 0x26e44d781c9105a 0x3c0968c4b106a) (w 0xbc6258061135e 0xd605287da801f 0x30f2030c0a50331 0x357c03080678d92))) (q (q (w 0x2943ed86c50eee 0x1ae4254870080c3 0x24e2035c9cb0ad2 0x13c05280610d92) (w 0x1e60528849135e 0x441df870b0ddd 0x148c458842f070a 0x4623a83b708ee)) (q (w 0x17a400886c9055d 0x14ac4d786b30e3a 0x11d46fd88b0813b 0x13a4012891c8147) (w 0x23e405184970472 0x62404e83af009e 0xcb474984550292 0x18435986ad0ad2)))) (q (q (q (w 0x1e411e89af00fe 0x177404840259aa6 0x2ca048c71d00f3 0x1840128091075e) (w 0x13c6a2402587ae 0x94431807910ba 0x2d7a012c061135e 0x72c431409193fe)) (q (w 0x244039827d047a 0x33ac610816f0b0e 0x1f6c24686b30aae 0x18405280250d72) (w 0x16f41ac83928123 0x2c4425283af07a2 0x1ae41bd83d70122 0x2940128ce5004a))) (q (q (w 0x11540c48010804b 0x4611e807f1666 0x9603080250505 0x318a048c2e710a1) (w 0x27629580a513ce 0x2ce46981171229 0x442d084950589 0x27405985dd0bc6)) (q (w 0x14ac35980a5135e 0x271401e83988023 0x4204ec6b9158a 0x9403085690fa2) (w 0x2ce2fa88648023 0x218c42a83dd10be 0x14ac01280610022 0xd3c1578ba68023)))))) (q (q (q (q (q (w 0x7ba066c52b0e62 0x29406680d181d6 0x440308025135e 0x34e107871c819b) (w 0x1840668b2d0aa2 0x1fb2008c6c90022 0x1ab405c86f707b2 0x9403080110db6)) (q (w 0x1b2400880610122 0x20ec4a488428023 0x1b2c00889be804b 0x19745cb40118d8a) (w 0x443ed8013135e 0x4c1c74061814a 0x218a080c7db019b 0x2094030410f93fa))) (q (q (w 0x45e32e8a8080c3 0x2dec0c589bd0d3d 0x215c383810b0e92 0x13143ed80e507ba) (w 0x26bc08b8121875e 0x1b2c59c87db0026 0x1843eb8011014a 0x3ee07d87da80c3)) (q (w 0x3d4c31f4137814a 0x4dc2f188d30d96 0x2943ed807f00c2 0x1f5c0088013135e) (w 0x4c08b89ae80c3 0x4e605280110fb6 0x1f6a030c6c500c1 0x4c4d780a5022e)))) (q (q (q (w 0x3b8472281fa822f 0x26f40de8227007a 0x1e34383810b0e92 0x4e442788570242) (w 0x4407c80e5014a 0x332a085c4c500c2 0x26fc04a803d1396 0x484362810a8243)) (q (w 0x42e36580610022 0x1cc44df82af0c7d 0x1f6c00989af00fe 0x25d42da4121814a) (w 0xf41d581b30bb6 0x1b201ec013135e 0x39401e8b5719ee 0x26bc6b981210172))) (q (q (w 0x1fd405287db0026 0x217c0598856807b 0x1b6431885507ba 0xf42a48d710fe9) (w 0x197409b806d047a 0x443ed8013135e 0x42c6b98061014a 0x9aa01ec6cb0d8a)) (q (w 0xf412b8011022e 0x1c7201ec6c90d8a 0x4d44d740618d2e 0x29400887db0026) (w 0xf405280eb00ce 0x2ce583882480db 0x25438e813d0379 0x1b403c80b3137e))))) (q (q (q (q (w 0xf400880a501d6 0x1f6c32e8a6680db 0x4400989af014a 0x344069406d80da) (w 0xf601e80a500da 0x2940088c4b0201 0x1f7c364803d04ae 0x1b144c140118d96)) (q (w 0x1cec5d3403d824e 0x1c32036c407080a 0x29401e40798022 0x312c03c8f550022) (w 0xf600981aa8023 0x6b2008c6c90021 0x274c1ba8445007e 0x1e66a88c50807f))) (q (q (w 0x2bba04ac50309c1 0x1b240f740b3814a 0xea41e78d6c8173 0x8b43e140d18f62) (w 0x1ae424680110f8a 0x34c1cd80b281a7 0x12cc35c836901a2 0x196c32e8657135e)) (q (w 0xcaa059cd511e16 0x4438140d3999e 0x39405c80d281cb 0x19e03380b3024e) (w 0x2ce4068ed50fe9 0x1f6a069c1731095 0x612033c0a500ce 0x35440a240e5893a)))) (q (q (q (w 0x42e20981128203 0x1b1405c8e2300ce 0x19e05287db0d92 0x19c05cc0f7195d) (w 0x197423d89aa822f 0x1c740308a2e8243 0x213c0908897022e 0x1b2403380110f7a)) (q (w 0x45e711806880cf 0x1f5a090c8990f95 0x6dc3eb413582ee 0x1160f08044826f) (w 0x1f5a09cc1f90fad 0x5f43eb413b8452 0x53e0f08822827b 0x1f5a0acc1f50fad))) (q (q (w 0x784412416f843a 0x5f655187d682ef 0x1f5a0c2c1e10629 0x341c3eb418995e2) (w 0x6366b487d68317 0x3e0a0ccca430fad 0x38bc3eb419d83c2 0x68e0f0858e833f)) (q (w 0x1f5a0d4c1e107a5 0x37143eb41ab93be 0x6c617087d6835b 0x1f5a0d9c66b0fad) (w 0x8943eb41b5999e 0x6fe60187d6836f 0x1f5a0e3c24d0fad 0x11bc3eb41c999a2))))))) (q (q (q (q (q (q (w 0x75667787d68397 0x1bb20c9c1930fad 0x87c3eb41f583c2 0x7e619187d683ef) (w 0x1f5a0fdc2650fad 0x4943eb41fd92a2 0x8360f086b6824b 0x1f5a107cb050fad)) (q (w 0x38c3eb416582ca 0x84e0f0832a81c7 0x1f5a047c1e1011d 0x2743eb40cf819e) (w 0x78611787d6813b 0x26ba0dec1bd0fad 0x35fc01e42158026 0x1f4c3e587cf0bbe))) (q (q (w 0x1b1436480670022 0xf605c81ee8023 0x19744b542178d92 0x4410b81b5042a) (w 0x3c4c093401180ce 0x85c38e80110bd2 0x4603382150cba 0x49a033c6170f9d)) (q (w 0x3e45a242178426 0x47435e42198026 0x4436286c9043b 0x125c21f4011806a) (w 0x1b2c0084035891a 0xbd426587c28023 0x4381421f8faa 0x60a113c011044b)))) (q (q (q (w 0x8220c1c0111aa2 0x5cc436422983f6 0x8b600886cc8457 0x89a117c0110fc5) (w 0xa2c4844231836a 0xa2c42d42379aa2 0x354411882371cbe 0x2f6211bcc4b045e)) (q (w 0x1e472f82371aa2 0x1e6625822f046e 0x8a407b809b118d 0x8b403c802d0137) (w 0x20346258011044e 0x35fc0908c60805b 0x44000802d1aa2 0x1562d5805480f3))) (q (q (w 0x1b1c0a781b5124d 0x1a6016807900d2 0x1a43638c3b03dd 0x312c0c1402d805a) (w 0x1e61d087e480d3 0x75a080c21b0201 0x8ac43f418382ae 0xd32115c14f0453)) (q (w 0x1b0408040b7816e 0xa6c72d402d805a 0x8de3498112845b 0xb408e86bd0059) (w 0x87e10f87d28473 0x9c43e98a931595 0x12546e9423f8f72 0x3c2c3e2823f042a))))) (q (q (q (q (w 0x1b1c13887d31526 0x44016801f0f6e 0x744117423f8472 0x4404d81d1901a) (w 0x8e204dc23f0472 0x217a04dc09b0d8e 0x26c431884d1ce6 0x185c43c42398022)) (q (w 0x26c78586930022 0x2a3c566423f8472 0x26c14e86930672 0x91e11f82390483) (w 0x8fc12389191229 0x8e4349809b1e16 0x217c2f1810e8473 0xebc3fb410f8136))) (q (q (w 0x91e2a4819c847f 0x350c4bb862111a6 0x8f454085e31d5e 0x26c7858d63021e) (w 0x2452087c239042a 0x3c2c08788630126 0x3bec08940938136 0x16c473d410f8022)) (q (w 0x2f43428a5a8473 0x26b44368795075e 0x8e44d7887f1daa 0x21bc0878a2b0886) (w 0x21f442680930136 0x44016801f0f72 0x9aa087c0930d8e 0x78a11ccf0b1502)))) (q (q (q (w 0x218c545885107ba 0x18f439941e38022 0x78c120880c849b 0x43c0168f0b04e2) (w 0x1b1c04d82390bde 0x464144410f8126 0x38600880e110ae 0x78e3dc811910dd)) (q (w 0x1ad410f81870add 0x188412388ca830f 0x2294473863519ee 0x8f410a81870232) (w 0x8dc0f185ef0d26 0x26c0498f0b01c2 0x44016801f021e 0x1f4c08c88e48137))) (q (q (w 0x3c2c07082370136 0x43c008802d003e 0x7e05c80930d8e 0xb623b836d1af1) (w 0x7c13880eb1acd 0x24e1268336803f 0x7e00f86c10079 0x27201ecb6f10a1)) (q (w 0x8a204dc4b306aa 0x16fc234409d93ee 0x215c048800e81c3 0x5ca048c011109a) (w 0x21fc43c886d0bc6 0x440008a6c81d7 0x380432b844c821f 0x2bec6d14119803e)))))) (q (q (q (q (q (w 0x9fc0358aad1436 0x155c2098c110cae 0x21e42ee8876830f 0xcdc0288da483c7) (w 0x177447688df04d2 0xcd414a865700c6 0x2e1c40286c305ea 0x286c0008187135e)) (q (w 0xd3c08c8e0104e2 0x1ddc0f18c8b047a 0x104a028c011003e 0x6d40284063836a) (w 0x14600f87770826 0x10208cc6c30001 0x1c742ee88e1036a 0x46450d40418826))) (q (q (w 0x2820c3c0110082 0x61c55680f51556 0x1ddc2098c8b047a 0x7c32b805101f2) (w 0x170417f846880a3 0x8a60bb8126843f 0x7c32b8e0100a2 0x21747118a2e80a3)) (q (w 0x1d2211bc85f003e 0x19b44e842398c4e 0x12a4158876f1a9e 0x24435c837b096e) (w 0x3cd442f8011109a 0x8dc5e7865d135e 0xf1c04d409184e2 0x2e8a04dcaad06f6)))) (q (q (q (w 0x13f442a8793017a 0x8f628f8d2509d2 0x8f40f9801b0471 0x2443db809b10a2) (w 0x44426805110ae 0x217442f88650b82 0x19744d78f35003e 0x1b0c1388237179e)) (q (w 0x24613882371e6a 0x61204dc73b1161 0x26bc01e81f382ae 0x170448c865d179e) (w 0x9c442b8e2310ca 0x44426801f10ba 0x368201ec09110be 0x2134048803d1ce6))) (q (q (w 0x28201ec85f0022 0x1ba048c07303ce 0x322c01e82150cba 0x25fc089403d803e) (w 0x2f409241e7803e 0x7c03081e6824b 0x18c0894061807a 0x4400087cf003e)) (q (w 0x44209800e83cf 0x8e625b86b8846f 0x9a11ec0410199 0x7c711812908a2) (w 0x8bc11181e71e16 0x3c2c00f8e2304e2 0x388c08580610022 0x388c1144027803e))))) (q (q (q (q (w 0x42e00f8f0b00c3 0x24407a4027804e 0x3e400f801103f6 0x388c02081268123) (w 0x9c0088f0b003e 0x7c03040278216 0x42e1388ce48083 0x4c094c9e1024d)) (q (w 0x12ec21d846483cf 0x6f60de86410a0a 0x1ae4068848d19f1 0x2fea0fdc8670966) (w 0x27840fd8c350216 0x21fc4378069024e 0x7c711802703c6 0x79c008827100a2))) (q (q (w 0x388c138801103c6 0x388c0d04069803e 0x7c037410b803e 0x686116878080df) (w 0x10ec38d8e0d0c5d 0x353c51481bd0c82 0x6f469587e4837b 0x177444a84130022)) (q (w 0x1a4080810b00de 0x7c028803d004e 0x388c4438078837b 0x1e62ee82f5003e) (w 0x177403c81bd0341 0xf4034810b00de 0x6d43814079803e 0x7c037841300f2)))) (q (q (q (w 0x15d43c1406f900a 0x2714727875280f3 0x148c1fc84091d6e 0x1ae406880cf091a) (w 0x4400784b306f6 0x4040348051003e 0x19744d780330d66 0x1bc0e3802704e2)) (q (w 0xf40e38703007a 0x8e403c40cf80de 0x33c48b87cf001e 0x1acc0e3865d135e) (w 0xf4008810100de 0x1dea007c069004e 0x4411c806f97e2 0x1e64738027007a))) (q (q (w 0x338c03284b700dd 0x35443e280790006 0x28bc2ee89af038e 0x237c26888e706b6) (w 0x9c4008800f11c2 0x7c711803d00a2 0x45a001c069004e 0x3e00f800302ee)) (q (w 0x7ca020c0410005 0x12445a406584e2 0x198401e880f00ca 0x82c0078569004e) (w 0x19744d7800300d2 0xf410587e50082 0x234a013c00300d2 0x6c3d3852919ca))))))))) (q (q (q (q (q (q (q (q (w 0x19445782370f9e 0x2acc59a865d135e 0x9c48b890b1992 0x1441388011001e) (w 0x5dc0348e23007a 0xc51b801f0006 0x8a411e40038022 0x197400f8e230022)) (q (w 0x44a001c003042a 0x704007c01f1c46 0x9e00f822f007a 0x9a020c1bb1129) (w 0x19e2013c0030d86 0xef4248870f0b22 0x30ac0ad844f16a6 0x29cc2b482111caa))) (q (q (w 0x1bac5fa82f50072 0x1ebc3e387d50242 0x1f4c3dc87cf0f9a 0xf41388001178a) (w 0x9c10a865d0022 0x61c361801f1c46 0xe00f80270006 0x7c71180cd004d)) (q (w 0x184001801f00c6 0x7c01382150cba 0x9e55680a08007 0x19fa01cca3b121d) (w 0x24414e8a950396 0xf60018d2d0022 0x3a024ca510579 0xa32007c0030d82)))) (q (q (q (w 0x219c3dc886f0396 0x1ad40f08a2280a3 0xf410980f9130e 0x9c40e8821300a2) (w 0x40078003003e 0x3e00186c70022 0x7e0ab815114d1 0xe00186c1001d)) (q (w 0x272c104400f8fb6 0x2465f87e2807b 0x4440287df1362 0x1aa01ec03d1a9e) (w 0x149a028c4b306c6 0x2812030c0030022 0x18e01e8011036a 0x18a034c3951281))) (q (q (w 0x1b0c112406b8d86 0x1e6031806f8022 0x86c0078d1116f9 0x359a035c06b0123) (w 0x1e40c4806b0d86 0x43c70e406b80c6 0x4fc4f887c301e2 0x6d4361800102d2)) (q (w 0x85400980630022 0x1f6c09e8a2d1a22 0xf60358003007a 0x4f401e802700f1) (w 0x9e001806b0fb6 0x9e01386c10461 0x1f3c3dc8ef11231 0x298401ec0110002))))) (q (q (q (q (w 0x2e400780271a22 0x260c78b8b3480c7 0x9c0a780110006 0xf4013406380c6) (w 0x22ea01ec0631a22 0x18e01380631a22 0x18c035cd3f12f9 0x1f2a01ec03d0006)) (q (w 0xc3da8ef10096 0x12e0088001004e 0xc42085ed018d 0xc60a4063804e) (w 0x1e63c7806380c6 0x17b448380db0045 0x9c001806b00f2 0x8e0258063007a))) (q (q (w 0x4441788471231 0xd64530403d8006 0x12e1138027033a 0x89c0118087164d) (w 0x298411340638096 0x2cc44f406b801e 0x18c4d7804b00d6 0x12e0bd89bf001e)) (q (w 0x12c01380530e39 0x344402580270072 0x74c6164039801e 0x12c2ab80390c96) (w 0x8a401340398046 0x89c6af8a608097 0x321a01cc039001e 0xc01c8027007a)))) (q (q (q (w 0x8c00185a9004a 0x210a012c0390a56 0xc4168025016a 0x14e47824025804e) (w 0x21b443f8ad70a92 0x8c08e8d110022 0xf448c8804807b 0x47411a813f135e)) (q (w 0x8c01c8d11004e 0x252401c86c7004a 0x12a01ec0390046 0x1b1c012803d1a22) (w 0x612012c80d0072 0x193c4d781571982 0x941138023004e 0x82c6608572807b))) (q (q (w 0x212443e86c7122a 0xe4012803d10c6 0x89c01380030022 0x298420e8b5c804b) (w 0xe61eb8d8f0e26 0xe4363821d0045 0x8c11380250fb6 0x212a011c0030022)) (q (w 0xe641680259cca 0xf60fa841b16b9 0x1f7a025cbcb0f95 0x9e01380111a46) (w 0x180c2c588810135 0x87a029c5c109de 0xf5c01e406384b2 0x1e61838214807b)))))) (q (q (q (q (q (w 0x1b0c0088a05004d 0x21e01186c10046 0x20bc41680251089 0x7a012c0030022) (w 0x1b04013401f8b32 0x346462d40278046 0x3e43f18d8f137e 0x9c00187db0d86)) (q (w 0x8e0088023010e 0x4405c85630d99 0x21e2e8851e804f 0x104c008802f1029) (w 0x1c0c0078023004e 0x18400d8380804f 0x9c01180031096 0xbe04081b28037))) (q (q (w 0x1860078cc1004d 0x1d6204dc0231509 0x153465f8d75024a 0x3dbc42d88ab07fe) (w 0x8bc011809b0cb2 0x2860138061135e 0x3dbc7b688b71155 0x8c050809b0cb2)) (q (w 0x364204dc061135e 0x184007809b027a 0xe441740618046 0x110201cc0030022) (w 0x1c6401c409b8046 0x94030403980c2 0x8c0738850804b 0x9c660801a8143)))) (q (q (q (w 0x184050822e8037 0x2d642785628143 0x219405a8b0310b9 0x39947b240b587fe) (w 0x2d40408c0b019b 0xe401280a1004e 0x96030801b045e 0xc407a812b1749)) (q (w 0x11b406683e30056 0x2d41ff820b0022 0x284625809b004e 0x6c4d7822f0072) (w 0x9403080231d5e 0x26fc40280a11816 0x9604886c30037 0x3a013c06f0035))) (q (q (w 0x357c007c02714c2 0x9600d86c3004a 0x3a013ce65113d 0x452007c01b0d86) (w 0x219c4278897004e 0x3c1ac83531066 0x3e0018011004a 0x1edc00989f1014d)) (q (w 0x27d400880010f72 0x3c00880010046 0x6e00187db14c2 0x2382012ceaf00f1) (w 0x251c40a40278d86 0xc3ed836b0ed2 0x6e007801b0d86 0x4413b81190f79))))) (q (q (q (q (w 0x11c2018c01b001e 0x85444e864f04ae 0xe6007801b0046 0x11471c81151121) (w 0x46c3b98c570056 0xd6410a80f90012 0x7aa004c88306a6 0x315c6c3828f0056)) (q (w 0xbe1608081005e 0x222a022c0bd0129 0x2252030c11f0c36 0xc1c4a4889f1cd2) (w 0x1144448061022a 0xd541a9835706b2 0x1dcc08f888b1106 0x2401c8c4b005e))) (q (q (w 0x225c01182570062 0x85400187db109e 0x3c008886701f2 0xe401787970036) (w 0x225c12b80310012 0x3e43ed801b10ce 0x8c0018011001e 0x3e02b80708013)) (q (w 0x1c3200dc1551019 0x1aa017c7ed013e 0x20e2018c0090d82 0x1744575403981a6) (w 0x21fa022c87d10de 0x1c3de406182e6 0xc419802304ee 0xc4445801110ce)))) (q (q (q (w 0x1a442f58144800f 0xd4c1ac81151122 0x8c44180031066 0x8c017406b8062) (w 0x20cc6258cc1135e 0x17bc00380310006 0xc4011888300d6 0x296418f8784805f)) (q (w 0x19e415682551d3a 0x22742c3864f092a 0x26bc0178599136e 0x1ac2f780071982) (w 0x20cc1ae83590012 0x220c00888670006 0x1ae018888b0046 0x42f585991121))) (q (q (w 0x2400887bd000e 0x601180311106 0x166408a814d1139 0x466089af005e) (w 0xd64004806b1376 0x220c001883306a6 0x2436380230062 0x2001c2d10003)) (q (w 0x7bc074400783aa 0x2fbc00040099dfe 0x8e12480008023 0x2017c1370001) (w 0x3040004031817e 0x1be171800080d7 0x2038c2df0001 0xc2400040818176))))))) (q (q (q (q (q (q (w 0x25617280008123 0x6ba04dc2eb0001 0x92c000409f8006 0x29e55080008143) (w 0x26f205ac30d0001 0x2c6400040bb8006 0x2fe3218000817b 0x2060c18d0001)) (q (w 0x91400040cd9a1e 0x34e6ae8000819f 0xc0a00ec0030039 0x68c00040e78006) (w 0x3c60d4800081d3 0x203ac0750001 0x6b400040f5868a 0x8600180208203))) (q (q (w 0x2085c93d0001 0x6c4000410f929e 0x17e02f80008227 0x208bc0030da5) (w 0x6fc000411983be 0x47e0c980008237 0x2090cd030001 0x37c00041258796)) (q (w 0x4ae0fb800081bf 0x2098c1310001 0x65c000408d811a 0x4fe0fe8000826f) (w 0x20a2c1630001 0xc6c000414d841e 0xe001800a8003 0x1132005c17d0355)))) (q (q (q (w 0x3a6c29f415b9306 0x7bc2a9897f15ba 0x32f404c40098012 0x5a64c6809a82c7) (w 0x30c2057cb67015d 0x25fc05780a1150e 0x7bc0048b670aa6 0xafc09a805e8143)) (q (w 0x26341a18094815f 0x54c0578075014a 0xb22004c0090142 0x18d42d740a19306) (w 0xb2c7938f7518de 0x28400486c9018e 0x183c0c540a18062 0x3dc004855501ea))) (q (q (w 0x27a408c886e818f 0x44c09d833c81eb 0x26e04a809b0062 0x26c01181b70315) (w 0x3dc004812b018e 0x1f8c54487da8047 0x4204dc13b0402 0x8c07b87bb0142)) (q (w 0x2d9c62c81268143 0x7e2011c9830046 0x1b0400440c781ba 0xcf404a40238046) (w 0x1d40c580ef019e 0x1d6052802f033e 0x2e5c16580db0399 0x1d4360810f084a))))) (q (q (q (q (w 0x1132004c0090046 0x47c22640239ae6 0x33e14e811880eb 0x113206dc98d0129) (w 0x47a077c98303de 0x3bc73c811382ae 0x55c06040ef8012 0x155477f80748233)) (q (w 0x274a03ac0091ae6 0x2c24482cd009a 0x2d433d80290bae 0xb643fe80d701aa) (w 0x1c4062862d0c62 0x2e05f816901b6 0x1d4089855302a6 0x81a026c0ef0012))) (q (q (w 0x1c629285ad1782 0x7bc0388e790641 0x502026c009009a 0x4344cb8c0102e6) (w 0x3a6c07780090d8a 0x136381804d0026 0x232c5c282b901f9 0x21b2026c009009a)) (q (w 0x1d641c8071819e 0x2d6a05ac0cf10fd 0x2d442540c58c6a 0x16fc3648075018a) (w 0xbc40685550b6e 0x20e4364807080eb 0x55c000809880e3 0x2d4000c0ad0052)))) (q (q (q (w 0xbc0b480ab101a 0x2e9c16d887e8053 0x1b2401489af092a 0x134406807500e2) (w 0x2ac00040298012 0x13bc0b6802f02d2 0x1d403880291096 0x64068009009a)) (q (w 0x1a2c42586c90169 0x24026800100e2 0x4ec0804001901a 0x2f140b287b88053) (w 0x43da87d50052 0x134360804d101a 0x1b0436480f48003 0x261a000c04d0002))) (q (q (w 0x13400086c902f2 0x15540604001805e 0x2400081188053 0x54c14e812e8003) (w 0x49c16586c918de 0x240008e79009a 0x16c0b940719306 0x403888391096)) (q (w 0x13436089830012 0x13409580c70706 0x5d4595405b8002 0x5d40048b2a80e3) (w 0x1b044c1800100b6 0x23940aa8001809a 0x47a00cc0010032 0x1554011804d8d82)))))) (q (q (q (q (q (w 0x2400c86c1002a 0x27ec15a805e8013 0x6605780a702b2 0x60008009021d) (w 0x260148aad027d 0x30c2011c1310331 0x2401181751ae6 0x359c00080a10262)) (q (w 0x16e09289be8013 0x2004c01b0011 0x1ac0034075836a 0x4c430c40998002) (w 0x2640ba80010143 0x1d604c8b6700ea 0x4c4556814500d1 0x1a4003807080d3))) (q (q (w 0x1d400081311d36 0x2ab41eb811a800f 0x3c9c3748f7480d3 0x4c44d780a11eee) (w 0x154c0e4806f05b2 0x2ac03a813100d2 0x1e00080070102 0x2ab4003811b1cf1)) (q (w 0x1e000807507ae 0x3043608a15024d 0x4c474d80090052 0x2a9c003800100ea) (w 0x40988e9b000e 0x1b040f78e78800f 0x1e03a8009000e 0xa60a9898d0241)))) (q (q (q (w 0x35cc0268023154d 0x8e09885551482 0x34c6b781d90315 0x2f7c0a982b50046) (w 0x1c01480af0262 0x5a2000c0010012 0x28cc093400782a6 0x8e0b380008013)) (q (w 0x1b1c0118b6702b5 0xa600086c30002 0x2026c05510f9 0x2d9c5be40558d86) (w 0x8c4bf8029021e 0x600086c700aa 0x28bc40240238d7a 0x7bc3dd84190e3a))) (q (q (w 0x203404d88728053 0x10c10440298052 0x2cc406e818a8087 0x54c01480230d92) (w 0x15fc0e740299ace 0x40148157027a 0x2d440b089fa80ab 0x15401780a70aae)) (q (w 0x3472017c0010052 0x4f4017813902ae 0xbe000802900aa 0xbc0e781570199) (w 0x42014c0010052 0x195c517401182a6 0x1eec40287db0e3a 0x34e4707402f83de))))) (q (q (q (q (w 0x1c0c38e8959074a 0x405d87ed02a2 0x278c0108cfe80ab 0xc40ab800a8043) (w 0x1b144c68095062e 0xbc09b815f0052 0x2e0a980070002 0x36a02ac15700a9)) (q (w 0x5bc0214069862e 0x1b1402a80690316 0x1c00081370052 0xbc005814d02a6) (w 0x8601089ae8017 0xa40058157017d 0x2e01486c1005e 0x29419c86c3056d))) (q (q (w 0x8041608293102a 0xad407180190272 0x2c09e802900be 0x57c046400b8002) (w 0x6000800b0262 0x66417898904f9 0x57c0a9816100d1 0x1b14014c0070102)) (q (w 0x359a005c00b0046 0x600580010d82 0x2e0008eff1175 0x21f44178ae110ed) (w 0x1bc400e402390ea 0x2d2c000401d838a 0x10e1458840805f 0x19d433b838d0091)))) (q (q (q (w 0x814024c29d0a7a 0x1a6145800080ab 0x1be34386c70281 0x2a038c6c90015) (w 0x2a2448340758d82 0x154038887500ea 0x3bfc00089090c6a 0x23a43fd800b0be6)) (q (w 0x1d4483807110ea 0x10c77f80010516 0x2e9a005ceff0002 0x9ea021c4ef01ca) (w 0x18d4024405583ca 0x1c608184788093 0x1182005cd090015 0x82c02c831d003a))) (q (q (w 0x52c04b87e0803b 0x15602a8a3080b3 0x114a03ac9190001 0x4757808d8cae) (w 0x28ac29a887e812b 0x25400086c90cae 0xc2c1028048812f 0x1fac453832d0cae)) (q (w 0x17bc45a8eeb1166 0x43608097011a 0x2542f9800b0ad2 0x195c61180008093) (w 0x10441ce40959a12 0x12cc3c18c3713a2 0x21e4000837b0472 0x133c05b8732812f)))))))) (q (q (q (q (q (q (w 0x266277848f0246 0x18fc4cc8387004e 0x1fc0c188d30862 0x21e400b8097135e) (w 0x16a447185e311e2 0x34241eb86570002 0x195c0008229012a 0x5e00580491a12)) (q (w 0x238424680c31f09 0x3cca013c2350d72 0x13e3628915009e 0x13c46980431e65) (w 0x24546a18027135e 0x1b1404685e311e2 0x25468480010b52 0x342432b80010452))) (q (q (w 0x5e00580170092 0x247414d89a30005 0xc9443f88d911ce 0xe246880f11fa) (w 0x15403b8a4b0f0d 0x103c222811114f6 0x1ae4360848d0006 0x42d8823506f6)) (q (w 0x12400b808d0cae 0x64448e40038016 0x9e32b887f0116 0xc04249848f0125) (w 0x202c47c80a31eb2 0x15414e89e91cfa 0x1a1403e8027008a 0x195c00083af0d8e)))) (q (q (q (w 0x2344d786c100fe 0x21bc4f480548087 0x10c44cc83870132 0x9bc2ac80270b42) (w 0x1b1c4d7865700fe 0x23400186c10086 0x34242d483d70002 0x1b240058049002e)) (q (w 0x29bc02a4003802e 0x2e09385e910ee 0x195c10b401780fe 0xe00080030f76) (w 0x1c0a013c0670001 0x2462001c7db0006 0x7ac02f40439142 0x1f52022cd9b0526))) (q (q (w 0x194c59b40498d0e 0x2ffa027c87510d2 0x11242e1818f071a 0x148c3998af51aaa) (w 0x23e447283ff1b36 0x1eec093864b121e 0x10e02185690416 0x11610580370089)) (q (w 0x82c77780631b35 0x19e528833480c7 0x11675780451029 0x22b403eceaf00c5) (w 0x1fac45a80a510d2 0x11400086610ad2 0x1160f780010006 0x194c3fd807d1211))))) (q (q (q (q (w 0x1eec75781271e4a 0x2943308045009e 0x7bc3dd80010006 0x21a45058b36808b) (w 0x1eec75780a50086 0x3abc001804516fa 0x10e0f787bb0002 0x202424680c90f05)) (q (w 0x11647088f1140e 0x13e052833510f1 0x202402280850f05 0x238402b88f1140e) (w 0x114528804e808b 0x81448b880311e2 0x22bc00080a510f2 0x2142bc8488809f))) (q (q (w 0x1e0a02bc4b712d2 0xa4c02f80570152 0x41018205009e 0x245c457880311e2) (w 0x13e47080a510f2 0xaa402f80570f05 0xcdc19c8a510526 0x200c478804f008a)) (q (w 0x29443c8917115e 0x1eec75788c2808b 0x3abc0228520809f 0x2452022c7bb0002) (w 0x13c02280578692 0x475780030086 0x1fbc031404383de 0x10a022c8c11192)))) (q (q (q (w 0x2945b2404f8d86 0x4757804f0006 0x247202fc1ef0f76 0x192c487880b00c6) (w 0x17c3dd8eaf024e 0x13c0f780010ad2 0x4757804f16fa 0x15a027c1ef0f76)) (q (w 0x13c0008eaf0d86 0x1f52021c1ef0086 0x1f343e287351606 0xc05287b903de) (w 0x1b0c00080430f9e 0x13c1a487d2809f 0x402181ef1d5e 0x2a403340438d82))) (q (q (w 0x13e0078203040a 0x10c006857d0001 0x2d8447840438fda 0x10a02bc55b0aba) (w 0x33aa02fc0030f1e 0x82c02280010fd2 0x194c32a86610002 0x1164028557102a)) (q (w 0x1140158051135d 0x10c2b1805f0caa 0x17c00a86c10006 0x5459c8000802b) (w 0x3402f40158d82 0x3c4000400d802a 0x6e0b3801a8057 0x1160008b390019)))))) (q (q (q (q (q (w 0x6c028cb5f0085 0x25c200dc0150006 0x244461086b90c6a 0x6c2ab8def121e) (w 0x17a435980150086 0x7fa00dc001001a 0x2cc4df405f875e 0x17c36389af1362)) (q (w 0x10c00d8045002a 0x400685e90e3a 0x56028824e801b 0x344400087cf0bc6) (w 0x19da00dc003001a 0x103c246844518aa 0x1163e9837b0d72 0x1f0476a805f0f85))) (q (q (w 0x29b43e2864b008a 0x1b0436387d30faa 0x29400687b90036 0x2f2a00dc0430006) (w 0x400d87cb0bda 0x6e001800d1a22 0x6c3e685e90029 0xc6888001001a)) (q (w 0x6c3e685e90096 0xc6888001001a 0x3634388308007 0xc0008d090049) (w 0x6e0378126802b 0x85432a80011456 0x9600a86c90006 0x17bc10a86550035)))) (q (q (q (w 0xc012832d06ca 0xa00ac001002a 0x96041801b940a 0x345436180ff0045) (w 0x15540eb82910e36 0xc00d8001004a 0xc40154023802a 0x942aa81d70046)) (q (w 0x178c0064023802a 0x1954000829109b6 0xc10a80a50fb6 0x4c11f400d8046) (w 0x35e2012c0310006 0x24ac1bb80250aae 0x34018809101be 0x29400180f90002))) (q (q (w 0x8c3658023002a 0x53c0eb8b96801b 0x1954000800d0aaa 0x3600a8003042a) (w 0x346b980790005 0x6a006c0011672 0x34364800d0d8e 0x9a00ac049001b)) (q (w 0x5400182150caa 0x5600d86c7001a 0x8543ea86870265 0x4001800d1d8a) (w 0x1ac50f4003802a 0x1ac07d400d8caa 0x24da00ac0030022 0x114c00a80030caa))))) (q (q (q (q (w 0x6e0008b39002b 0x852011c03b1b1d 0x1b045304025801a 0x9e008801b0006) (w 0x52015c37100e1 0x26ba01dc0010486 0x2044675801f0166 0x5840af81510e1a)) (q (w 0x1ac4df815702ba 0x42f680270006 0x5600d803b002a 0x20401285ef04a1) (w 0x540018001000e 0x3e401180f2800f 0x54003805b0037 0x29400840078006))) (q (q (w 0x2b6c4084011800e 0x280c0ab85b71ab2 0x54c0ae816102be 0xc0358d730102) (w 0x1e00880070d8a 0x4400382130019 0xc0008015042a 0x1b2c0148002800f)) (q (w 0x22421c4003800e 0x42a8802c800f 0x364c089af0006 0x1ee44178bb910e9) (w 0x560ed880c8023 0x2008c0110ee1 0xc087401f9b36 0x1dc461a8b208047)))) (q (q (w 0x13c518402590de 0x1e0c4788803122e 0x9e6cd88e1115e 0x71412c80e11421) (w 0x7a44d38149034a 0x15a400180371c42 0x20d2016c0010416 0xf2201dc7750536)) (w 0x94013803b005a 0x26bc38180011d5e 0x1b0415b8003000e 0x258cc2)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1589294),(1,1589363),(3,71032915266495503874064498),(4,1053925883608154136),(5,41210814428585498227660819492214398998),(6,614089292400810614852892164118),(7,123315045737123897560793113),(8,4665429632826924431738367568707631),(9,1761313),(10,9150666030033823719456),(11,41210814428585498227804939079343407135),(12,475423986818720162185497428006),(13,8265073695708532654113),(14,153825908883389253720705835698480384065568),(15,873760454479380512),(16,981902378725728288),(17,1589431),(18,41376988307058370283357090853833392280),(20,13020692639),(21,35667112099767346803367958),(23,1053968769662009462),(24,14698127515),(25,1121514517802959006),(26,1040445319886348313),(28,981884782244642870),(29,7600878297068635430969),(30,1013423728699359279),(31,7933054828629255012505),(32,128657961541743),(35,1008913529519079457),(38,5030607098808817812781098275962935),(39,20771215915283921985762974103427612697),(41,11419342050459269329652983311866979409298526175264),(42,2393599175566729316244602992451606),(43,1080924390486974511),(44,131954280620067),(46,7600923316574919065647),(48,864756007023894592),(50,1040449725314555951),(52,106660816142439),(53,14698143899),(54,1393962652643953775591800468245636792189591584),(58,873765405838942273),(64,10671595675),(67,58034195234613287274938400),(71,1085481322737287215),(78,8855419053361935073344),(79,1342130966025822218),(88,1117010367546867822),(92,1925315),(94,124258908299378),(104,8523382168583600185458),(108,995415378846400626),(115,307039355139001662269479469084),(116,128654807089199),(117,8855419045660387180591),(118,1053955570422104142),(120,128655880831023),(123,171),(131,4353895502947090292758),(132,1843312),(133,120410617757855),(135,1499250),(138,1040455772025577518),(139,282280554021248159845097685010),(142,136355549864131),(147,8188248174),(148,7896071254739889537088),(150,67077591982135),(152,14429708334),(163,8855473083357954695207),(167,131956831281199),(171,227),(177,9150602994486676570226),(181,1117021362663121002),(185,68727396483163),(187,131957099716655),(191,4464575984433388511257),(192,72543150100180579761258528),(194,8523413693780991590447),(196,113812541005870),(202,8302003214303781699735),(205,8634085138373972074527),(220,4442367672172428807261993669230623),(235,1080993118353580239),(238,1121520566727778418),(246,60476293931022),(247,16108052674),(248,68727396483179),(249,1040449725315596335),(259,126456052023415),(262,8855473083358626316335),(265,15704383535),(266,704545),(268,819742553691848737),(272,963870386419859479),(277,72544035661041936678518831),(281,463901001410535466),(284,1121523315238363289),(301,1116992773347090489),(318,531454995955236886),(337,4464575984431777832985),(347,1008911880251703329),(348,1035951071812313184),(359,3800421123141765816351),(361,1053962171786944566),(363,8855491117548076662894),(381,4169401060405050335257),(404,4353683833213707083798),(410,35738154893344),(412,35737886392352),(421,37178269419326029202448409),(435,1116998272919207993),(459,8633940984702653956143),(462,1080969473349263407),(467,35968457975834282608156703),(477,13087203431),(505,8265123229802110042144),(542,120410953375858),(560,508942496047685664),(601,9187518998432672481474),(611,1035933479626268736),(612,292188005004832083848032673817),(618,8043645190834743615543),(633,8634062633025789968498),(657,53332220182560),(658,1080990366620901488),(664,37783101309056311812956207),(671,15704440942),(674,1035947773277429850),(680,129208120270962),(681,15705358563),(689,16712032450),(694,294663885563072229661584252942),(701,569514684835354546158457716783),(706,14630699118),(716,136905372786883),(726,1035941176207663182),(739,563003285641371677),(744,864776896872423488),(768,1053968768856678506),(772,9150463315819427921952),(774,1035951623179362423),(779,67078129066031),(789,67077592113207),(803,8855256877590492594263),(815,123314861355260900778098742),(842,128657491779707),(860,127008090284239),(875,15089887040847405711394),(880,14647165183078376472610),(897,1294366),(907,294653608033182348305372545055),(917,995357646566055968),(982,981868289570226200),(989,15704481907),(1005,1490998),(1009,1572928),(1014,1687630),(1020,294663884419202946561789394975),(1026,1966192),(1033,616563963184649408843139489906),(1034,1499200),(1085,119303521927200),(1094,360331405596942367),(1116,1117015867252736089),(1130,927827290380312637),(1147,549504033107746863),(1149,4058639521273291857951),(1151,69518990520955012274053152),(1152,1053968765031506022),(1164,549504033309073455),(1167,986407080079966322),(1168,4169256924873861890073),(1169,128656685785135),(1183,864740062561566745),(1188,129208120254578),(1195,4169401057656271274009),(1201,1013426478418247825),(1216,136353804632183),(1217,136354878374007),(1220,7084369463005371957271),(1237,14497112150),(1239,1753174),(1240,124),(1242,436899746758787103),(1244,8855364996965891448886),(1249,986406526230118514),(1250,1040449725382910154),(1252,1058470171944542378),(1259,14765744323),(1262,1117005969500332110),(1264,963875885588340800),(1273,126458467934310),(1276,8486511180284925698087),(1280,8855446081551400108064),(1286,1116998272918937664),(1287,1117015865104982112),(1299,4169256924873861881881),(1304,292764765326147615),(1305,128653062004760),(1310,4058499894839288782862),(1315,7600567523956274872380),(1320,123617277192009961460531234),(1326,8486484158688973414439),(1336,481935193277063182),(1347,1017933926738837618),(1359,123709488128120),(1364,1013415481489416256),(1375,986406529451376754),(1377,542264285204920222572702072854),(1388,120410617782426),(1390,1017933926738968690),(1404,1049400840953536559),(1413,986407080079573106),(1418,4538335941879778246681),(1423,1121523315909517519),(1428,4058495388490882342926),(1429,128657491148910),(1434,864758206584176687),(1435,549504031027224607),(1438,8855446079355061403737),(1459,1917051),(1463,4169450602749730758703),(1466,128655075270710),(1482,8855256894083166822423),(1489,990912328974418034),(1493,4612194984014522212400),(1497,119859653337152),(1498,4353683833213707083801),(1512,83566574952471),(1522,510086307918688286936800813088),(1531,977349845126438944),(1552,1044962122311327951),(1562,8855365002463449587776),(1572,136355146326136),(1574,120410953236594),(1577,680108418610380838),(1580,15705358447),(1583,132506252238926),(1594,36574175471421786570547247),(1611,15570853990),(1617,128656685883470),(1620,119856968982552),(1628,968391028141899890),(1632,14429905055),(1638,1008911880117485601),(1642,436884901674221593),(1646,105561371533376),(1652,128655746359360),(1658,927828394320977935),(1664,7600923336362504347663),(1689,1099002568590942322),(1700,132506587676791),(1703,113809185431598),(1714,107214665932886),(1715,16644587634),(1724,1040455772025569327),(1741,508942495779250208),(1781,8486430115490425069607),(1783,128658296397871),(1802,128657893843040),(1808,355810761995763743),(1814,8486213926217247629345),(1849,4464621008333423632416),(1852,15705260155),(1853,8043645160598039691296),(1867,126457662529583),(1869,126458199982199),(1879,131955220668463),(1905,131957099815024),(1907,131956026073200),(1925,16643973175),(1934,136351656673399),(1935,128653464657950),(1955,1035927980054863896),(1965,927827291655610446),(1977,1080992567254687822)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577932 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x88401288b90019 0x2522003c003000e 0x1e003800d8006 0x20bc43a865b0021) (w 0x40038d9b0023 0x2e8a012c805056e 0x13a42e8809d0062 0x1dc443a82fb0cb6)) (q (w 0x1ee4437882f10d2 0x2972013c003100a 0xc0008e21189a 0x15b2016c0010416) (w 0xe9c15c88411372 0x3a5c01b802d024e 0xec00088050416 0x1d9c14d87b4805b))) (q (q (w 0x94013802d0087 0x1b5c0074025800e 0x5c42bd8b290386 0x21d4008829f052e) (w 0x21a43b8887f1a02 0x1f84438886f105e 0x3e15b8e970f72 0x1dfc474804f1211)) (q (w 0x28c419489f902e2 0x1db4027884a804f 0x13a016c83d1076 0x81c15c8f4711d2) (w 0x7b401680270cb6 0x1d92013c0371462 0x270c24680310b8e 0x1e240938ca91616)))) (q (q (q (w 0x1cc00180770ef6 0x352400080270fb6 0x2ed2016c0011d2e 0x1dd441a8deb0b5a) (w 0x13a016c001005a 0x43ea87c70f5e 0x1d9c3df87c50672 0x1b0412d402d805a)) (q (w 0x3c15b8025005a 0x2c52012c001000e 0x22d447b83350d3a 0x3a5c01388a50eea) (w 0x41c3e540278002 0x9e00080270f6a 0x414d802b0efd 0x1db41a588408057))) (q (q (w 0x459b802b1076 0x3a6c013803b0086 0x3c01289af0442 0x3e0038001056e) (w 0x1bcc08b8005013d 0x2ca40e186e104fa 0xa5c32d81710af6 0x21d4008829f17a2)) (q (w 0x21c441787711a02 0x3a5c00187b90fc2 0x1b1c0a340058002 0x466cd87db0652) (w 0x40088bd10fb5 0x366c363820c8023 0x1400886ab0002 0x1c0c2d48007001e))))) (q (q (q (q (w 0x44361825a8023 0x3c2d48007000a 0x1340838e2c800b 0x88474d86c306ce) (w 0x1400982150fb6 0x8c0008007001e 0x1e6cd8804800b 0x3e363801f0f9d)) (q (w 0xdb4246891f10d9 0x4446852314e2 0x1b0461a40118006 0x49c50689e10022) (w 0x21bc491887f0d12 0x1ee4680800510ee 0x4615b800110d2 0x7e00089230a7d))) (q (q (w 0x212c41d89b91755 0x201410587f91086 0x202c02740258002 0x194438b88f90f0e) (w 0x1b045078f1d0fb6 0x9600f8001004a 0xadc00089211009 0x1b0441a87750022)) (q (w 0x1400f802513ba 0x2cda00fc011056e 0x13c66a402596ce 0x1ed43e387af0faa) (w 0x7c3b387bf0f8a 0x4600082b70022 0x21dc43f868900b9 0x248c01280ec803f)))) (q (q (q (w 0x422012c001000a 0x9e3ed80010ff2 0x2aa401386c313b9 0x2012c011004a) (w 0x7c443f401f803e 0x7a015c877004f 0x414004401f8cba 0x8543ed865d003e)) (q (w 0x40028923004a 0x1d9c14d800e803f 0x3c7c096400f8f6a 0x1ed40078215004b) (w 0x248c008801f0f72 0x160118001000a 0x3e035872b1745 0x2a1c4e1823b18a5))) (q (q (w 0x204078401180d6 0x20ea00fc001199a 0x1a016c77b1242 0xd9c00087e30026) (w 0x4c001800e806f 0xee0098d9a801f 0xe432f8a5108c1 0xaa43ec883d1096)) (q (w 0x119c0008eaf0536 0x10e00188050026 0x10c3c485310f01 0x1984000800f0076) (w 0x40168569100a 0x1f8c0f788050026 0x20140098be5000a 0x13ca007c0010fc6)))))) (q (q (q (q (q (w 0x3d1c0b9402d80d6 0xec14d84d50f12 0x201400787db005a 0x475787e3000a) (w 0x4b2007c00303de 0xb64ab876d1466 0x385401dc65d1231 0x328c01d40439076)) (q (w 0xb6021802d106a 0xb47578ee30c8d 0x3abc0f78005003e 0x3c4d780010fc6) (w 0x2b0a016c037001f 0x2e5416b803780d6 0x7c45c8d9b11c2 0xd9c01689af1302))) (q (q (w 0x475781ef001e 0x3e36087e3000a 0x3c00fc0031acd 0x2016c6c3001f) (w 0x1b1c00ac02d002a 0x1ac10c403b801e 0x228c0bf88d6808b 0x8544d889f30d16)) (q (w 0x474b8f0b024e 0x1e0c63a877e8093 0x85402487750f0e 0x1b1c00740498002) (w 0xec02289490092 0xb400780050006 0x1c3f1403b8fb6 0x1403580010432)))) (q (q (q (w 0x3c363802d06ce 0x4c4c08b2a800b 0x401d8923002a 0x3c363802d000a) (w 0x21f2002c003021e 0x1dc441788750546 0x20bc3158874800f 0x2007c003021e)) (q (w 0x2c7c08783f300ca 0x123400184b301a2 0x24843da40158d72 0x54002402d8ece) (w 0xee2a881d6802b 0x2462015c9e10055 0x2cf402180351466 0x3b8c47b4035935e))) (q (q (w 0x40bb829b1b36 0x197400480458cba 0xc01d8177135e 0xc08787db0002) (w 0x5dc08780150056 0x400180050076 0xae48c87828013 0x197402280499466)) (q (w 0x248477340458002 0xaa025c00111ee 0xae000804b1952 0x211441c84c91075) (w 0xa6c02a404b8eda 0x12c01585e30f06 0x438189490fc6 0x240108221135e))))) (q (q (q (q (w 0xae001810f002a 0x8401581771655 0x43c00080150012 0x2b72004c6c10006) (w 0x337400740158006 0x2dd448c402b90ee 0x3a6c0158045108a 0x7bc2a98015135e)) (q (w 0xc0878001029e 0x3a015c6c10012 0x3e01580091766 0xe40008a270f59) (w 0x40a78003021e 0x11649080008073 0x43c01c8f470fb6 0x3c402802d0006))) (q (q (w 0xc0878001029e 0x7c360802b0012 0x3e5b388f68013 0x3443b85e903e1) (w 0x43c00989810002 0xadc361887f0006 0x85400080070012 0xadc3618003021e)) (q (w 0x17a405840078012 0x40068a330f02 0x43c15b86c30026 0x2400381050006) (w 0x341678e2c801b 0xd9c3ed82150002 0x43c00482b70d86 0x1e38180070006)))) (q (q (q (w 0x21bc4c480371cf5 0x1f6c32e8771127e 0x2cf45004009821e 0x1146548918801b) (w 0x1b04000803b001a 0x4e00189af0cba 0x366c47080370019 0x1974000829b00f6)) (q (w 0x2400980350092 0x26bc32e86c10d86 0x1c3ed800103e6 0x7c0018005021e) (w 0x26bc11d80188013 0x4035801101d2 0xc087882f000e 0x196c1158000801b))) (q (q (w 0xc087882f10ea 0x196c0b8800c8023 0x43c41788750022 0x242b185530002) (w 0x3c2006c0030d82 0x1c2b1800100d6 0x4473c802e8023 0x32008c5630012)) (q (w 0x1b042928f47008a 0xc08780090022 0x7c001810f0fb6 0x6c0408ccc8013) (w 0x34361801e801b 0x1b1400280070012 0x1e4808908800b 0x26277806d1369))))))) (q (q (q (q (q (q (w 0x21a2002c005003d 0x7a006c879010e 0x28c2008c1ef0d82 0x182009ca3d04ea) (w 0x4a200cc86d098e 0x21fc344800d0472 0x4443b85e9000a 0x2e8a006c6c10002)) (q (w 0x6e01880031026 0x4443b85e9004d 0x6c4f0801f8002 0x7a006c86f001a) (w 0x2006c00d098e 0x3d6c523401f8372 0x201400f88ad11aa 0x140018239087a))) (q (q (w 0x14fa00fc00102ee 0x5dc00f89af0cba 0x8e4452401f8002 0x82c0218717135e) (w 0x7c70a88e11232 0x7e36080050002 0x40bb865d001d 0x1b0400f801b135e)) (q (w 0x1a447f8902801f 0x154c5b380151d36 0x22d200ac00f0002 0x23ec7b98ca30d42) (w 0x18cc27483a3007e 0x2e8c55f8ad906da 0x12dc21e891f1a66 0x7740008def000a)))) (q (q (q (w 0x39a00dc0030aa6 0x7423081a70d12 0xa5402b80590466 0x5c41058d9b0532) (w 0x46f780071dc6 0x1a430b8902800f 0xc400d8e9b000e 0x3c00080150196)) (q (w 0x1f6c008800d0d82 0x1411c8180800f 0x3401080ea801b 0x21bc436887f09de) (w 0x23da006c0070002 0x1c5c3f6400f8042 0x8e4402820b1232 0x3c73c8001000a))) (q (q (w 0x4473c800102ee 0x363608007001a 0x3e0008def0031 0x23a400180091009) (w 0x1514103865b0b82 0x201403a86010572 0x34330800f1cf2 0x263608011000e)) (q (w 0x2dbc01082391069 0x211442585c11232 0x210c169882f000a 0x3636080010022) (w 0x211410580531095 0x20e441e86610006 0x1b0442080010bd2 0x20ec42182d3001a))))) (q (q (q (q (w 0x440038009105e 0x39cc77140078e06 0x1c6b340099892 0x66a003c0230006) (w 0x84c59a80070022 0x1f6c32e80110002 0x1f6c0128007042a 0x85400880010426)) (q (w 0x1e001810f000e 0x436186c70011 0x446748b75000e 0x3636180068013) (w 0xe5a007c39d0025 0x240088001141a 0x55c0b14013801a 0x5c42140158006))) (q (q (w 0x26bc4c081270bd2 0x440008015002f 0x1f6a00ac00d0012 0x2400880010016) (w 0x3c745d589dc8017 0x32e4039800b02d6 0x20141fc89630416 0x40a186c70a8e)) (q (w 0x364009800d0022 0x1c00284b10d72 0x49a005c003002a 0x4449180158012) (w 0x1425886b90002 0x1b1c0074019800e 0x2c67a80190fb6 0x425886b91246)))) (q (q (q (w 0x4c0038011000a 0x44000800d002e 0x37bc00a40058012 0x344c180110002) (w 0x2d9a002c703000a 0x1f6c32e81270022 0x4400386c702ee 0x43c0008005042a)) (q (w 0x359a000c0290006 0x600180010d8a 0xd5c000400386ba 0x1e1a98000800b) (w 0x2004c3610001 0xd7c000400b86aa 0x454019811c801b 0x3e00381570002))) (q (q (w 0x1400081950915 0x2e40004011800e 0x5605e88328027 0x1a5200bc3bb0001) (w 0x2c00080f70b7a 0x1a2c44f401982ae 0x21ec48f401b9112 0xc428a401d8f76)) (q (w 0x3400484e713ae 0x26002800b0002 0x5200fc01316cd 0x14000865d0caa) (w 0x86093801582ae 0x179c011c01f024d 0x44418013112a 0x26ac5fb889e804b)))))) (q (q (q (q (q (w 0x2444482151116 0x2600f80210002 0x220c00988950bce 0x2cdc44140278002) (w 0xa600087bd003e 0x183432580bd1af1 0x9c4428a9f0052 0x4003800502ae)) (q (w 0x22542f3801f0042 0xa600088830026 0x9430681150021 0x1c0148027110a) (w 0x7c010800102ae 0x220c00988950bce 0x35e444840118002 0x4400b80151aca))) (q (q (w 0x49c000800702ae 0x225444185e7003e 0x2212012c0010026 0x4401281310042) (w 0x7c00988950bce 0xf5c008c0011106 0x2724274801c8043 0x222c442821513ae)) (q (w 0x4407b8157000e 0x6e000801b0002 0x76008808f0001 0x30841fc8af91029) (w 0x5c44889c5030a 0x74402801b0c2e 0x2c0ab8011110a 0x44000803d0002)))) (q (q (q (w 0x20142f180228037 0x6e00d8015003a 0x14005810b0b09 0x61444885ed002e) (w 0x4400d88851982 0x225200ec1570002 0x49c00085e90026 0x42c00c801d002a)) (q (w 0x1600580050036 0x1400081890021 0x1c1fb80108033 0x1c1f7401b8016) (w 0x353a003c00b0022 0x2e00d8011000a 0x308200dc3f9000d 0x10ac0118c590c22))) (q (q (w 0x4c0ab80070022 0x46001800d0016 0x4400b8611192d 0x2c00080070856) (w 0x1822008c003001a 0x22140048c590b32 0x222c21580470022 0x2c00980010036)) (q (w 0x1c00680030032 0x40108c5e8007 0x10400040078006 0x49a001c0030026) (w 0x22140078891002e 0xc00f80010032 0x600a8007000a 0x80030045))))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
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
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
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
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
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
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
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
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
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
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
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
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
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
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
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
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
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
  intro h67 h69 h73 h95 h126 h128 h143
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u205 := (R u143 Z3460 143)
  have u208 := (R u143 Z3462 143)
  have u210 := (R u143 Z3463 143)
  have u212 := (R u143 Z3464 143)
  have u213 := (R u143 Z3465 143)
  have u215 := (R u143 Z3467 143)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3840 u214 214)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3863 u214 214)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3878 u214 214)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3885 u214 214)
  have u2 := Z3893
  have u66 := Z3894
  have u136 := (R Z3392 u206 206)
  have u137 := (R Z3403 u207 207)
  have u140 := (R Z3432 u206 206)
  have u142 := (R Z3451 u206 206)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have good : Claims4 f s2577932 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4008,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1182,Z2020,(R (R Z2880 u64 64) u184 184)⟩,⟨⟨Z544,Z4079,Z544,Z544⟩,Z1370,Z2211,(R u128 Z3115 128)⟩,⟨⟨Z781,Z4153,Z781,Z781⟩,Z1516,Z2357,Z3602⟩,⟨(R Z966 u67 67),(R Z1796 u67 67),(R Z2644 u123 123),Z3935⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4027,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1213,Z2053,(R Z2934 u185 185)⟩,⟨⟨Z613,Z4103,Z613,Z613⟩,Z1403,Z2240,(R (R Z3198 u64 64) u190 190)⟩,⟨Z797,(R u63 Z1566 63),(R u63 Z2396 63),Z3794⟩,⟨(R u82 Z1012 82),(R u98 Z1841 98),Z2682,Z3954⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z4044,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,Z1259,(R Z2114 u73 73),Z2994⟩,⟨⟨Z660,Z4119,Z660,Z660⟩,Z1430,Z2270,(R u128 (R u127 Z3295 127) 128)⟩,⟨Z820,(R u128 Z1650 128),(R u128 Z2477 128),Z3897⟩,⟨Z1076,(R u34 Z1917 34),Z2755,Z3970⟩⟩,⟨⟨⟨(R u1 Z423 1),Z4062,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u82 Z1316 82),(R u98 Z2160 98),Z3071⟩,⟨⟨Z721,Z4137,Z721,Z721⟩,Z1481,(R Z2324 u111 111),Z3489⟩,⟨(R u82 Z903 82),(R u98 Z1732 98),(R u98 (R u82 Z2577 82) 98),Z3916⟩,⟨Z1129,(R Z1982 u167 167),(R u63 Z2814 63),Z3987⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73),Z4012,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73)⟩,Z1190,Z2031,(R u128 Z2896 128)⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z4084,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,(R (R Z1389 u95 95) u123 123),(R (R Z2221 u111 111) u123 123),(R u63 Z3126 63)⟩,⟨⟨Z785,(R Z4157 u126 126),Z785,Z785⟩,Z1529,Z2368,Z3635⟩,⟨(R u18 Z972 18),(R u34 Z1810 34),Z2652,(R Z3939 u126 126)⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4032,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,Z1217,Z2060,Z2958⟩,⟨⟨Z617,Z4107,Z617,Z617⟩,Z1411,Z2252,(R (R Z3203 u64 64) u190 190)⟩,⟨Z807,(R u63 Z1572 63),(R u63 Z2402 63),Z3816⟩,⟨Z1032,Z1880,Z2700,Z3958⟩⟩,⟨⟨⟨Z353,Z4048,Z353,Z353⟩,Z1268,(R u34 Z2128 34),(R Z3017 u126 126)⟩,⟨⟨(R (R Z670 u69 69) u73 73),(R Z4123 u126 126),(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,Z1439,Z2282,(R u128 (R u127 Z3299 127) 128)⟩,⟨(R u18 (R u1 Z833 1) 18),Z1659,Z2488,Z3902⟩,⟨(R u18 Z1088 18),(R u98 Z1936 98),Z2768,Z3974⟩⟩,⟨⟨⟨(R Z484 u2 2),Z4067,(R Z484 u2 2),(R Z484 u2 2)⟩,(R u82 Z1325 82),Z2173,Z3081⟩,⟨⟨Z752,Z4141,Z752,Z752⟩,(R (R Z1497 u95 95) u125 125),Z2329,Z3496⟩,⟨(R u82 Z910 82),(R u98 Z1739 98),Z2594,Z3921⟩,⟨(R Z1153 u151 151),Z1988,(R u63 Z2821 63),Z3992⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),(R Z4016 u126 126),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1197,Z2041,(R u128 Z2902 128)⟩,⟨⟨Z565,Z4092,Z565,Z565⟩,(R (R Z1393 u95 95) u123 123),Z2226,(R u63 Z3136 63)⟩,⟨⟨Z789,(R Z4161 u126 126),Z789,Z789⟩,Z1540,(R Z2379 u126 126),Z3642⟩,⟨(R u82 Z997 82),(R u98 Z1826 98),Z2664,Z3944⟩⟩,⟨⟨⟨Z310,Z4036,Z310,Z310⟩,Z1225,Z2076,(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z628,Z4111,Z628,Z628⟩,Z1421,Z2256,(R u63 Z3240 63)⟩,⟨Z811,Z1617,(R (R Z2456 u64 64) u176 176),Z3848⟩,⟨Z1051,(R Z1900 u69 69),(R Z2726 u181 181),Z3962⟩⟩,⟨⟨⟨Z392,Z4053,Z392,Z392⟩,(R Z1286 u73 73),(R u34 Z2135 34),(R u63 Z3025 63)⟩,⟨⟨Z702,Z4128,Z702,Z702⟩,Z1447,(R Z2299 u173 173),Z3318⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 (R u1 Z1669 1) 34),Z2525,Z3907⟩,⟨(R u82 Z1103 82),(R u98 Z1943 98),Z2779,Z3978⟩⟩,⟨⟨⟨(R (R Z510 u66 66) u73 73),Z4071,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,Z1341,(R Z2191 u171 171),Z3091⟩,⟨⟨(R (R Z773 u95 95) u111 111),Z4145,(R (R Z773 u95 95) u111 111),(R (R Z773 u95 95) u111 111)⟩,Z1502,Z2333,Z3517⟩,⟨Z935,Z1763,(R Z2616 u179 179),Z3925⟩,⟨Z1158,(R Z2006 u111 111),Z2829,Z3996⟩⟩⟩,⟨⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4021,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,Z1205,Z2045,Z2919⟩,⟨⟨Z601,Z4097,Z601,Z601⟩,Z1399,Z2231,(R u63 Z3140 63)⟩,⟨⟨Z793,Z4165,Z793,Z793⟩,(R u63 Z1557 63),(R u63 Z2388 63),Z3697⟩,⟨(R u82 Z1008 82),(R u98 Z1836 98),Z2678,Z3949⟩⟩,⟨⟨⟨Z334,Z4040,Z334,Z334⟩,Z1231,Z2093,Z2977⟩,⟨⟨Z634,Z4115,Z634,Z634⟩,Z1426,Z2262,(R u63 Z3244 63)⟩,⟨Z815,(R (R Z1631 u64 64) u160 160),(R (R Z2461 u64 64) u176 176),Z3866⟩,⟨(R Z1070 u69 69),Z1905,(R Z2749 u119 119),Z3966⟩⟩,⟨⟨⟨Z404,Z4057,Z404,Z404⟩,(R u18 Z1299 18),(R u98 Z2151 98),(R u63 Z3035 63)⟩,⟨⟨Z713,(R Z4132 u126 126),Z713,Z713⟩,(R Z1470 u157 157),Z2309,Z3412⟩,⟨(R u18 Z890 18),(R u98 (R u65 Z1695 65) 98),(R u34 (R u18 Z2551 18) 34),Z3912⟩,⟨(R u82 Z1113 82),Z1961,(R Z2804 u126 126),Z3983⟩⟩,⟨⟨⟨Z519,Z4075,Z519,Z519⟩,(R Z1364 u155 155),(R Z2196 u171 171),(R (R Z3096 u64 64) u188 188)⟩,⟨⟨Z777,Z4149,Z777,Z777⟩,Z1509,Z2343,Z3559⟩,⟨Z950,Z1780,Z2630,Z3930⟩,⟨(R (R Z1177 u95 95) u119 119),Z2011,Z2869,Z4004⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4009,(R u1 Z10 1),(R u1 Z10 1)⟩,Z1184,Z2021,(R (R Z2881 u64 64) u184 184)⟩,⟨⟨Z545,Z4080,Z545,Z545⟩,Z1375,(R (R Z2217 u111 111) u123 123),Z3117⟩,⟨⟨Z782,Z4154,Z782,Z782⟩,Z1525,Z2359,Z3613⟩,⟨(R Z967 u67 67),Z1799,(R (R Z2645 u119 119) u123 123),Z3936⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4028,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1214,Z2055,(R Z2935 u185 185)⟩,⟨⟨Z614,Z4104,Z614,Z614⟩,Z1404,Z2241,(R (R Z3199 u64 64) u190 190)⟩,⟨Z804,(R u63 Z1568 63),(R u63 Z2398 63),Z3799⟩,⟨Z1021,Z1852,Z2694,Z3955⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z4045,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,Z1260,(R Z2115 u73 73),Z2995⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z4120,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,Z1432,Z2275,(R u128 (R u127 Z3296 127) 128)⟩,⟨Z821,(R u128 Z1651 128),(R u128 Z2480 128),Z3899⟩,⟨(R u18 Z1077 18),(R u34 Z1918 34),Z2756,Z3971⟩⟩,⟨⟨⟨(R u1 Z426 1),Z4063,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u82 Z1319 82),(R u98 Z2161 98),Z3075⟩,⟨⟨Z723,Z4138,Z723,Z723⟩,Z1490,(R (R Z2325 u111 111) u125 125),Z3491⟩,⟨(R u82 Z906 82),(R u98 Z1735 98),(R u98 (R u82 Z2583 82) 98),(R Z3917 u126 126)⟩,⟨Z1133,(R Z1983 u167 167),(R u63 Z2815 63),Z3988⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4013,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1191,Z2034,Z2897⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z4086,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,(R (R Z1390 u95 95) u123 123),(R (R Z2222 u111 111) u123 123),(R u63 Z3127 63)⟩,⟨⟨Z786,Z4158,Z786,Z786⟩,Z1532,Z2370,Z3637⟩,⟨(R u18 Z981 18),(R u34 Z1811 34),Z2653,Z3940⟩⟩,⟨⟨⟨Z300,(R Z4033 u126 126),Z300,Z300⟩,Z1218,Z2063,(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z618,Z4108,Z618,Z618⟩,Z1412,Z2253,(R u63 Z3237 63)⟩,⟨Z808,(R u63 Z1573 63),Z2435,Z3817⟩,⟨Z1038,Z1881,(R Z2721 u181 181),Z3959⟩⟩,⟨⟨⟨(R Z377 u136 136),(R Z4049 u126 126),(R Z377 u136 136),(R Z377 u136 136)⟩,Z1274,(R u34 Z2131 34),(R u63 Z3019 63)⟩,⟨⟨Z671,Z4124,Z671,Z671⟩,Z1442,Z2283,(R u128 (R u127 Z3300 127) 128)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 (R u1 Z1663 1) 34),Z2499,Z3903⟩,⟨(R u18 Z1089 18),(R u98 Z1937 98),Z2773,Z3975⟩⟩,⟨⟨⟨Z497,Z4068,Z497,Z497⟩,(R u82 Z1329 82),Z2175,Z3085⟩,⟨⟨Z755,Z4142,Z755,Z755⟩,(R (R Z1499 u95 95) u125 125),Z2330,Z3498⟩,⟨(R u82 Z914 82),(R u98 (R Z1745 u66 66) 98),Z2595,Z3922⟩,⟨(R Z1154 u151 151),Z1991,(R u63 Z2823 63),Z3993⟩⟩⟩,⟨⟨⟨⟨Z184,Z4017,Z184,Z184⟩,Z1199,Z2042,(R u128 Z2903 128)⟩,⟨⟨(R Z588 u140 140),Z4093,(R Z588 u140 140),(R Z588 u140 140)⟩,Z1394,Z2228,(R u63 Z3137 63)⟩,⟨⟨Z790,Z4162,Z790,Z790⟩,(R Z1548 u126 126),(R Z2380 u126 126),Z3661⟩,⟨(R u82 Z998 82),(R u98 Z1827 98),Z2665,Z3945⟩⟩,⟨⟨⟨Z315,Z4037,Z315,Z315⟩,Z1227,Z2083,Z2965⟩,⟨⟨Z630,Z4112,Z630,Z630⟩,Z1423,Z2257,(R u63 Z3241 63)⟩,⟨Z812,(R (R Z1628 u64 64) u160 160),(R (R Z2458 u64 64) u176 176),Z3849⟩,⟨Z1053,(R Z1901 u69 69),Z2745,Z3963⟩⟩,⟨⟨⟨Z401,Z4054,Z401,Z401⟩,(R u18 Z1290 18),(R u34 Z2137 34),(R u63 Z3029 63)⟩,⟨⟨Z703,Z4129,Z703,Z703⟩,Z1452,(R Z2300 u173 173),Z3324⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 (R u65 Z1689 65) 98),Z2537,Z3908⟩,⟨(R u82 Z1107 82),(R u98 Z1948 98),Z2783,Z3979⟩⟩,⟨⟨⟨Z512,Z4072,Z512,Z512⟩,Z1345,(R Z2192 u171 171),(R (R Z3092 u64 64) u188 188)⟩,⟨⟨(R (R Z774 u95 95) u111 111),Z4146,(R (R Z774 u95 95) u111 111),(R (R Z774 u95 95) u111 111)⟩,Z1503,Z2339,Z3521⟩,⟨Z940,Z1770,(R Z2619 u179 179),Z3927⟩,⟨Z1161,(R (R Z2008 u111 111) u119 119),Z2859,Z3997⟩⟩⟩,⟨⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4022,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,Z1210,Z2046,Z2922⟩,⟨⟨Z605,Z4098,Z605,Z605⟩,Z1400,Z2233,Z3183⟩,⟨⟨Z794,(R Z4166 u126 126),Z794,Z794⟩,(R u63 Z1560 63),(R u63 Z2390 63),Z3756⟩,⟨(R u82 Z1009 82),(R u98 Z1837 98),Z2679,Z3950⟩⟩,⟨⟨⟨Z335,Z4041,Z335,Z335⟩,Z1235,Z2096,Z2978⟩,⟨⟨Z647,Z4116,Z647,Z647⟩,Z1427,Z2265,(R u63 Z3245 63)⟩,⟨Z816,(R u128 Z1645 128),Z2472,Z3868⟩,⟨(R Z1072 u69 69),(R u34 Z1906 34),(R (R Z2750 u119 119) u125 125),Z3967⟩⟩,⟨⟨⟨Z405,Z4059,Z405,Z405⟩,(R u18 Z1302 18),(R u98 Z2152 98),(R u63 Z3036 63)⟩,⟨⟨Z718,Z4133,Z718,Z718⟩,(R Z1471 u157 157),Z2311,Z3417⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 (R Z1729 u2 2) 34),(R u34 (R u18 Z2557 18) 34),Z3913⟩,⟨(R u82 Z1115 82),Z1964,(R Z2805 u126 126),Z3984⟩⟩,⟨⟨⟨Z522,Z4076,Z522,Z522⟩,(R Z1366 u155 155),Z2198,(R u128 Z3109 128)⟩,⟨⟨Z778,Z4150,Z778,Z778⟩,Z1510,Z2344,Z3560⟩,⟨Z952,Z1789,Z2636,Z3931⟩,⟨(R (R Z1179 u95 95) u119 119),Z2013,Z2871,Z4005⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4010,(R u1 Z12 1),(R u1 Z12 1)⟩,Z1187,Z2025,(R (R Z2883 u64 64) u184 184)⟩,⟨⟨Z548,Z4082,Z548,Z548⟩,Z1381,(R Z2218 u111 111),(R Z3121 u123 123)⟩,⟨⟨Z783,Z4155,Z783,Z783⟩,Z1527,Z2362,Z3632⟩,⟨Z970,(R u34 Z1800 34),(R (R Z2646 u119 119) u123 123),Z3937⟩⟩,⟨⟨⟨Z287,Z4029,Z287,Z287⟩,Z1215,Z2056,(R Z2938 u185 185)⟩,⟨⟨Z615,Z4105,Z615,Z615⟩,Z1406,Z2242,(R (R Z3200 u64 64) u190 190)⟩,⟨Z805,(R u63 Z1569 63),(R u63 Z2399 63),Z3800⟩,⟨Z1023,Z1866,Z2696,Z3956⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z4046,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,Z1262,(R Z2116 u73 73),Z3001⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z4121,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,Z1437,Z2276,(R u128 (R u127 Z3297 127) 128)⟩,⟨Z829,(R u128 Z1652 128),(R u128 Z2481 128),Z3900⟩,⟨(R u18 Z1081 18),(R u34 Z1922 34),Z2762,Z3972⟩⟩,⟨⟨⟨(R Z429 u137 137),(R Z4064 u126 126),(R Z429 u137 137),(R Z429 u137 137)⟩,(R u82 Z1322 82),Z2166,Z3079⟩,⟨⟨Z724,Z4139,Z724,Z724⟩,(R (R Z1495 u95 95) u125 125),(R (R Z2326 u111 111) u125 125),Z3493⟩,⟨(R u82 Z907 82),(R u98 Z1736 98),(R u98 (R u82 Z2586 82) 98),Z3918⟩,⟨Z1136,(R Z1984 u167 167),(R u63 Z2817 63),Z3990⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4014,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1192,Z2039,(R u128 Z2899 128)⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z4090,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,(R Z1391 u123 123),Z2223,(R u63 Z3128 63)⟩,⟨⟨Z787,Z4159,Z787,Z787⟩,Z1534,(R Z2376 u126 126),Z3639⟩,⟨(R u18 Z983 18),(R u34 Z1813 34),Z2655,Z3942⟩⟩,⟨⟨⟨Z308,Z4034,Z308,Z308⟩,Z1222,Z2064,(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z621,Z4109,Z621,Z621⟩,Z1413,Z2254,(R u63 Z3238 63)⟩,⟨Z809,Z1606,Z2446,Z3821⟩,⟨Z1046,Z1886,(R Z2722 u181 181),(R Z3960 u126 126)⟩⟩,⟨⟨⟨Z380,Z4050,Z380,Z380⟩,(R Z1282 u73 73),(R u34 Z2132 34),(R u63 Z3023 63)⟩,⟨⟨(R Z694 u142 142),Z4125,(R Z694 u142 142),(R Z694 u142 142)⟩,Z1444,Z2284,(R u128 (R Z3316 u126 126) 128)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 (R u1 Z1666 1) 34),Z2511,Z3905⟩,⟨(R u18 Z1093 18),(R u98 Z1938 98),Z2776,Z3976⟩⟩,⟨⟨⟨Z498,Z4069,Z498,Z498⟩,(R u82 Z1331 82),Z2178,Z3086⟩,⟨⟨Z761,Z4143,Z761,Z761⟩,Z1500,Z2331,Z3500⟩,⟨(R u82 (R Z916 u66 66) 82),Z1746,Z2603,Z3923⟩,⟨(R Z1155 u151 151),Z1997,(R u63 Z2824 63),Z3994⟩⟩⟩,⟨⟨⟨⟨Z185,Z4018,Z185,Z185⟩,Z1200,Z2043,(R Z2908 u119 119)⟩,⟨⟨(R Z590 u140 140),Z4094,(R Z590 u140 140),(R Z590 u140 140)⟩,Z1395,Z2229,(R u63 Z3138 63)⟩,⟨⟨Z791,Z4163,Z791,Z791⟩,(R Z1551 u126 126),(R Z2381 u126 126),Z3665⟩,⟨(R u82 Z1000 82),(R u98 Z1828 98),Z2670,Z3946⟩⟩,⟨⟨⟨Z318,Z4038,Z318,Z318⟩,Z1228,Z2089,Z2966⟩,⟨⟨Z632,(R Z4113 u126 126),Z632,Z632⟩,Z1424,Z2258,(R u63 Z3242 63)⟩,⟨Z813,(R (R Z1629 u64 64) u160 160),(R (R Z2459 u64 64) u176 176),Z3854⟩,⟨Z1058,(R Z1903 u69 69),(R (R Z2747 u119 119) u125 125),Z3964⟩⟩,⟨⟨⟨Z402,Z4055,Z402,Z402⟩,(R u18 Z1293 18),(R u98 Z2145 98),(R u63 Z3030 63)⟩,⟨⟨Z705,Z4130,Z705,Z705⟩,Z1456,(R Z2302 u173 173),Z3327⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 (R u65 Z1692 65) 98),Z2538,Z3909⟩,⟨(R u82 Z1108 82),Z1955,Z2789,(R Z3980 u126 126)⟩⟩,⟨⟨⟨Z513,Z4073,Z513,Z513⟩,Z1350,(R Z2193 u171 171),(R (R Z3093 u64 64) u188 188)⟩,⟨⟨(R (R Z775 u95 95) u111 111),Z4147,(R (R Z775 u95 95) u111 111),(R (R Z775 u95 95) u111 111)⟩,Z1504,Z2341,Z3546⟩,⟨Z941,Z1777,(R Z2620 u179 179),Z3928⟩,⟨Z1167,(R (R Z2009 u111 111) u119 119),Z2862,Z3998⟩⟩⟩,⟨⟨⟨⟨(R u1 Z206 1),Z4023,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1211,Z2047,Z2932⟩,⟨⟨Z607,Z4100,Z607,Z607⟩,Z1401,Z2235,Z3187⟩,⟨⟨Z795,(R Z4167 u126 126),Z795,Z795⟩,(R u63 Z1562 63),(R u63 Z2392 63),Z3765⟩,⟨(R u82 Z1010 82),(R u98 Z1838 98),Z2680,Z3951⟩⟩,⟨⟨⟨Z336,Z4042,Z336,Z336⟩,Z1248,Z2102,Z2989⟩,⟨⟨Z648,Z4117,Z648,Z648⟩,Z1428,Z2267,(R u63 Z3246 63)⟩,⟨Z817,(R u128 Z1647 128),(R u128 Z2473 128),Z3895⟩,⟨(R Z1074 u69 69),(R u34 Z1910 34),(R (R Z2752 u119 119) u125 125),Z3968⟩⟩,⟨⟨⟨(R u1 Z414 1),Z4060,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u18 Z1303 18),(R u98 Z2154 98),(R u63 Z3037 63)⟩,⟨⟨Z719,Z4135,Z719,Z719⟩,(R Z1473 u157 157),Z2320,Z3418⟩,⟨(R u82 Z901 82),(R u98 Z1730 98),(R u34 (R u18 Z2560 18) 34),Z3914⟩,⟨(R u82 Z1119 82),Z1970,(R u63 Z2808 63),Z3985⟩⟩,⟨⟨⟨Z530,Z4077,Z530,Z530⟩,(R Z1367 u155 155),Z2200,(R u128 Z3110 128)⟩,⟨⟨Z779,(R Z4151 u126 126),Z779,Z779⟩,Z1513,Z2345,Z3582⟩,⟨Z961,(R Z1794 u67 67),(R (R Z2641 u119 119) u123 123),Z3933⟩,⟨(R (R Z1180 u95 95) u119 119),Z2016,Z2872,Z4006⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4011,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1189,Z2028,(R (R Z2884 u64 64) u184 184)⟩,⟨⟨Z557,Z4083,Z557,Z557⟩,(R Z1388 u95 95),(R (R Z2219 u111 111) u123 123),(R u63 Z3125 63)⟩,⟨⟨Z784,Z4156,Z784,Z784⟩,Z1528,Z2364,Z3633⟩,⟨(R u18 Z971 18),(R u34 Z1801 34),Z2647,Z3938⟩⟩,⟨⟨⟨Z288,Z4030,Z288,Z288⟩,Z1216,Z2057,Z2948⟩,⟨⟨Z616,Z4106,Z616,Z616⟩,Z1407,Z2250,(R (R Z3201 u64 64) u190 190)⟩,⟨Z806,(R u63 Z1571 63),(R u63 Z2401 63),Z3813⟩,⟨Z1027,Z1875,Z2699,Z3957⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z4047,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,Z1265,(R u34 Z2122 34),(R Z3016 u126 126)⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z4122,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,Z1438,Z2278,(R u128 (R u127 Z3298 127) 128)⟩,⟨Z830,(R Z1653 u95 95),(R Z2483 u111 111),Z3901⟩,⟨(R u18 Z1087 18),(R u98 Z1932 98),Z2767,Z3973⟩⟩,⟨⟨⟨Z462,Z4066,Z462,Z462⟩,(R u82 Z1323 82),Z2170,Z3080⟩,⟨⟨Z751,(R Z4140 u126 126),Z751,Z751⟩,(R (R Z1496 u95 95) u125 125),(R (R Z2328 u111 111) u125 125),Z3495⟩,⟨(R u82 Z909 82),(R u98 Z1737 98),(R u98 (R u82 Z2587 82) 98),Z3919⟩,⟨(R Z1151 u151 151),Z1985,(R u63 Z2820 63),Z3991⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R Z4015 u126 126),(R u1 Z102 1),(R u1 Z102 1)⟩,Z1196,Z2040,(R u128 Z2900 128)⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z4091,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,(R (R Z1392 u95 95) u123 123),Z2224,(R u63 Z3135 63)⟩,⟨⟨Z788,Z4160,Z788,Z788⟩,Z1538,(R Z2378 u126 126),Z3641⟩,⟨(R u18 Z985 18),(R u34 Z1815 34),Z2656,Z3943⟩⟩,⟨⟨⟨Z309,Z4035,Z309,Z309⟩,Z1224,Z2067,(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z622,Z4110,Z622,Z622⟩,Z1420,Z2255,(R u63 Z3239 63)⟩,⟨Z810,Z1607,Z2448,Z3823⟩,⟨Z1048,Z1892,(R Z2724 u181 181),Z3961⟩⟩,⟨⟨⟨Z386,Z4052,Z386,Z386⟩,(R Z1285 u73 73),(R u34 Z2134 34),(R u63 Z3024 63)⟩,⟨⟨(R Z695 u142 142),Z4127,(R Z695 u142 142),(R Z695 u142 142)⟩,Z1446,(R Z2297 u173 173),Z3317⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 (R u1 Z1668 1) 34),Z2512,Z3906⟩,⟨(R u18 Z1094 18),(R u98 Z1942 98),Z2778,Z3977⟩⟩,⟨⟨⟨(R (R Z509 u66 66) u73 73),Z4070,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,(R u82 Z1332 82),Z2183,Z3087⟩,⟨⟨(R Z772 u111 111),Z4144,(R Z772 u111 111),(R Z772 u111 111)⟩,Z1501,Z2332,Z3505⟩,⟨Z917,Z1751,(R Z2615 u179 179),Z3924⟩,⟨Z1156,(R (R Z2005 u111 111) u119 119),(R u63 Z2826 63),Z3995⟩⟩⟩,⟨⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4019,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,Z1202,Z2044,Z2912⟩,⟨⟨Z594,Z4096,Z594,Z594⟩,Z1397,Z2230,(R u63 Z3139 63)⟩,⟨⟨Z792,(R Z4164 u126 126),Z792,Z792⟩,(R Z1552 u126 126),(R u63 Z2385 63),Z3691⟩,⟨(R u82 Z1007 82),(R u98 Z1829 98),Z2671,Z3948⟩⟩,⟨⟨⟨Z320,Z4039,Z320,Z320⟩,Z1230,Z2091,Z2969⟩,⟨⟨Z633,Z4114,Z633,Z633⟩,Z1425,Z2259,(R u63 Z3243 63)⟩,⟨Z814,(R (R Z1630 u64 64) u160 160),(R (R Z2460 u64 64) u176 176),Z3857⟩,⟨Z1064,(R Z1904 u69 69),(R (R Z2748 u119 119) u125 125),Z3965⟩⟩,⟨⟨⟨Z403,Z4056,Z403,Z403⟩,(R u18 Z1297 18),(R u98 Z2148 98),(R u63 Z3031 63)⟩,⟨⟨Z707,Z4131,Z707,Z707⟩,(R Z1469 u157 157),Z2307,Z3328⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 (R u65 Z1694 65) 98),Z2539,Z3911⟩,⟨(R u82 Z1109 82),Z1958,(R Z2801 u126 126),Z3982⟩⟩,⟨⟨⟨Z518,Z4074,Z518,Z518⟩,(R Z1363 u155 155),(R Z2195 u171 171),(R (R Z3094 u64 64) u188 188)⟩,⟨⟨(R (R Z776 u95 95) u111 111),Z4148,(R (R Z776 u95 95) u111 111),(R (R Z776 u95 95) u111 111)⟩,Z1507,Z2342,Z3553⟩,⟨Z948,Z1778,Z2623,Z3929⟩,⟨(R Z1176 u95 95),(R (R Z2010 u111 111) u119 119),Z2863,Z4000⟩⟩⟩,⟨⟨⟨⟨(R u1 Z211 1),Z4025,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1212,Z2052,(R Z2933 u185 185)⟩,⟨⟨Z610,(R Z4102 u126 126),Z610,Z610⟩,Z1402,Z2236,Z3194⟩,⟨Z796,(R u63 Z1563 63),(R u63 Z2394 63),Z3774⟩,⟨(R u82 Z1011 82),(R u98 Z1839 98),Z2681,Z3952⟩⟩,⟨⟨⟨Z346,Z4043,Z346,Z346⟩,Z1254,(R Z2112 u73 73),Z2990⟩,⟨⟨Z654,Z4118,Z654,Z654⟩,Z1429,Z2268,(R (R (R u63 Z3247 63) u64 64) u191 191)⟩,⟨Z818,(R u128 Z1648 128),(R u128 Z2475 128),Z3896⟩,⟨(R Z1075 u69 69),(R u34 Z1916 34),Z2753,Z3969⟩⟩,⟨⟨⟨(R u1 Z421 1),Z4061,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u18 Z1306 18),(R u98 Z2157 98),Z3042⟩,⟨⟨Z720,Z4136,Z720,Z720⟩,Z1479,(R (R Z2323 u111 111) u125 125),Z3488⟩,⟨(R u82 Z902 82),(R u98 Z1731 98),(R u34 (R u18 Z2561 18) 34),Z3915⟩,⟨(R u82 Z1120 82),(R Z1979 u167 167),(R u63 Z2811 63),Z3986⟩⟩,⟨⟨⟨Z531,(R Z4078 u126 126),Z531,Z531⟩,Z1369,Z2205,(R u128 Z3114 128)⟩,⟨⟨Z780,(R Z4152 u126 126),Z780,Z780⟩,Z1515,Z2356,Z3585⟩,⟨(R Z964 u67 67),(R Z1795 u67 67),(R (R Z2642 u119 119) u123 123),Z3934⟩,⟨(R (R Z1181 u95 95) u119 119),Z2019,Z2878,Z4007⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
