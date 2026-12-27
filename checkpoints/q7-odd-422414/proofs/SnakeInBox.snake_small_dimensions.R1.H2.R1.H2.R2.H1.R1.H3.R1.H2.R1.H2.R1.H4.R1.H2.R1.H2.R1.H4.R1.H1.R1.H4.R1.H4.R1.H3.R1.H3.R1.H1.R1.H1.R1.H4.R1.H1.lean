import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1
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
private def s2568015 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 12282388631) (lf 127008828350631) (lf 133055940280416)) (node (lf 3422773267) (lf 118211393151111) (lf 549502933931933778) (lf 3422773267)) (node (lf 14832607389) (lf 132505178595529) (lf 139104597409980) (lf 14832607389)) (node (lf 12684992683) (lf 136904298930329) (lf 128653330300956) (lf 12684992683))) (node (node (lf 7305658333200028598407) (lf 4501284810151336230938) (lf 4501501009324950700106) (lf 7305658333200028598407)) (node (lf 30238650343447) (lf 15638012041) (lf 139104933028021) (lf 30238650343447)) (node (lf 15100780697) (lf 5839151123) (lf 8658067577) (lf 15100780697)) (node (lf 96218744414351) (lf 8389369885) (lf 138549069316126) (lf 96218744414351))) (node (node (lf 918820095555379338) (lf 103916399599773) (lf 132507057873069) (lf 918820095555379338)) (node (lf 100615985488019) (lf 14832738507) (lf 2039929) (lf 100615985488019)) (node (lf 127005875364007) (lf 9003002018649834406036) (lf 3178821) (lf 127005875364007)) (node (lf 1080961229026295952) (lf 6510338079) (lf 117660227125306) (lf 1080961229026295952))) (node (node (lf 96217938927759) (lf 1745101) (lf 7449927759) (lf 96217938927759)) (node (lf 1946378259) (lf 113813078204559) (lf 8389615675) (lf 1946378259)) (node (lf 58827831894059) (lf 66526426882073) (lf 102264782405656) (lf 58827831894059)) (node (lf 12416622771) (lf 1859683) (lf 2064508) (lf 12416622771)))) (node (node (node (lf 9799024774) (lf 66524279136281) (lf 66528037642343) (lf 131956831289446)) (node (lf 12013723795) (lf 1035941177416278150) (lf 16443662515) (lf 12013723795)) (node (lf 423372451913875470) (lf 132506252353741) (lf 1139544861982818492) (lf 423372451913875470)) (node (lf 15906250925) (lf 549490837760393290) (lf 138548935098396) (lf 15906250925))) (node (node (lf 1812062219) (lf 103916399583387) (lf 129207851638955) (lf 1812062219)) (node (lf 30238650327047) (lf 7181295691) (lf 1135041812513849524) (lf 30238650327047)) (node (lf 123155772539024) (lf 117661972979858) (lf 8658034785) (lf 123155772539024)) (node (lf 96218677297294) (lf 139103322218701) (lf 138550143057966) (lf 96218677297294))) (node (node (lf 43431850270727) (lf 139100905906333) (lf 139104396091565) (lf 43431850270727)) (node (lf 118209782210711) (lf 15906611405) (lf 576527279736946744) (lf 118209782210711)) (node (lf 1035927981128999046) (lf 423386749323591702) (lf 3318163) (lf 1035927981128999046)) (node (lf 63225878437907) (lf 6376054863) (lf 131953878499386) (lf 63225878437907))) (node (node (lf 113810124955787) (lf 56630151028807) (lf 132507057856721) (lf 113810124955787)) (node (lf 3959676955) (lf 114363102445710) (lf 1007723) (lf 3959676955)) (node (lf 102815948431499) (lf 123709622509781) (lf 123155503644696) (lf 102815948431499)) (node (lf 16443187381) (lf 16242229475) (lf 128656685744206) (lf 16443187381)))) (node (node (node (lf 11208302727) (lf 136901614297257) (lf 136905372803273) (lf 131957099724906)) (node (lf 14161436819) (lf 5436416009) (lf 2007157) (lf 14161436819)) (node (lf 10671546511) (lf 132506252353681) (lf 1056831) (lf 10671546511)) (node (lf 1433647) (lf 549490837089239066) (lf 113260301500446) (lf 1433647))) (node (node (lf 13624254603) (lf 103366643826842) (lf 129758144315562) (lf 13624254603)) (node (lf 87421443301523) (lf 128656686547147) (lf 2039991) (lf 87421443301523)) (node (lf 12081004712) (lf 14564368595) (lf 3227907) (lf 12081004712)) (node (lf 132503030849709) (lf 1135030266232471756) (lf 117659958689846) (lf 132503030849709))) (node (node (lf 25840603750411) (lf 4228341807) (lf 1135039063399170220) (lf 25840603750411)) (node (lf 396347555212083220) (lf 44535523139655) (lf 16712016089) (lf 396347555212083220)) (node (lf 15637749927) (lf 14564384919) (lf 3187075) (lf 15637749927)) (node (lf 102816485367955) (lf 53332555800657) (lf 1687630) (lf 102816485367955))) (node (node (lf 113811198697607) (lf 56630151012359) (lf 132506990739664) (lf 113811198697607)) (node (lf 102814874558603) (lf 62128917192783) (lf 4722929499901061333084) (lf 102814874558603)) (node (lf 129204361715851) (lf 136904298930391) (lf 136349643374616) (lf 129204361715851)) (node (lf 279253966913945638) (lf 495453140528414758) (lf 123159664394326) (lf 279253966913945638)))) (node (node (node (lf 13355835527) (lf 833265998702641304) (lf 1080992019110232232) (lf 133057014022256)) (node (lf 117110136316053) (lf 14564335817) (lf 139104933028083) (lf 117110136316053)) (node (lf 15100797085) (lf 1728595) (lf 909407) (lf 15100797085)) (node (lf 4058562945784431820814) (lf 8389402717) (lf 128653464518686) (lf 4058562945784431820814))) (node (node (lf 11476885643) (lf 68723570860077) (lf 13429734148749316948012) (lf 11476885643)) (node (lf 100615985504407) (lf 5436448843) (lf 1892567) (lf 100615985504407)) (node (lf 96218610196615) (lf 16443449557) (lf 3162391) (lf 96218610196615)) (node (lf 132503030833297) (lf 1135028616360984732) (lf 131953610063926) (lf 132503030833297))) (node (node (lf 81605370723237347941498886) (lf 4228243487) (lf 7584210991) (lf 81605370723237347941498886)) (node (lf 7969822186296669536392) (lf 4058707078016750108686) (lf 1121530463204868280) (lf 7969822186296669536392)) (node (lf 12416524425) (lf 1777753) (lf 136349106503696) (lf 12416524425)) (node (lf 133603213598867) (lf 15101305049) (lf 1917034) (lf 133603213598867))) (node (node (lf 7674638247921714299016) (lf 127007486189767) (lf 1085497268139327664) (lf 7674638247921714299016)) (node (lf 837755303000948874) (lf 62128917192721) (lf 139104664527037) (lf 837755303000948874)) (node (lf 1053937981860438154) (lf 123709622493337) (lf 1277980) (lf 1053937981860438154)) (node (lf 101717107957927) (lf 15638257863) (lf 138552827412566) (lf 101717107957927))))) (node (node (node (node (lf 1138823) (lf 12282290327) (lf 15503777959) (lf 136354475212896)) (node (lf 10403094675) (lf 127007486173319) (lf 549502933931802674) (lf 10403094675)) (node (lf 8117414155484147122316) (lf 132506252353743) (lf 139104597278908) (lf 8117414155484147122316)) (node (lf 15906218155) (lf 136903761928345) (lf 131951865233436) (lf 15906218155))) (node (node (lf 900812294115631238) (lf 4501284810151336165402) (lf 4501501009324950700074) (lf 900812294115631238)) (node (lf 47830836387863) (lf 8560262142083443769480) (lf 139104664330421) (lf 47830836387863)) (node (lf 15100780689) (lf 7718199315) (lf 8658067569) (lf 15100780689)) (node (lf 96768768688294) (lf 68725987057693) (lf 1425454) (lf 96768768688294))) (node (node (lf 918828891648401546) (lf 139100906021037) (lf 139104127639757) (lf 918828891648401546)) (node (lf 118208171532435) (lf 15906480331) (lf 576527280542384216) (lf 118208171532435)) (node (lf 127005338427527) (lf 1761367) (lf 3293509) (lf 127005338427527)) (node (lf 1080961228892078224) (lf 778327) (lf 123157785346106) (lf 1080961228892078224))) (node (node (lf 113810124972175) (lf 14228750536) (lf 7449927727) (lf 113810124972175)) (node (lf 1946378251) (lf 114363102478534) (lf 8255332459) (lf 1946378251)) (node (lf 58827831861259) (lf 66526963769429) (lf 1245208) (lf 58827831861259)) (node (lf 12685058227) (lf 63229100089443) (lf 117661569302606) (lf 12685058227)))) (node (node (node (lf 1543626759) (lf 101717107974297) (lf 136905372803303) (lf 133056342933606)) (node (lf 14161207443) (lf 1035945575462789254) (lf 134706483716275) (lf 14161207443)) (node (lf 423372451913842702) (lf 132505178579089) (lf 1056891) (lf 423372451913842702)) (node (lf 15906349229) (lf 549490837760393242) (lf 100066161770526) (lf 15906349229))) (node (node (lf 5033287691) (lf 102816351084699) (lf 129758144512202) (lf 5033287691)) (node (lf 47830836371463) (lf 58829174300683) (lf 2040051) (lf 47830836371463)) (node (lf 1417385) (lf 133055135768722) (lf 8657969249) (lf 1417385)) (node (lf 1450033) (lf 139103322218653) (lf 102266795671606) (lf 1450033))) (node (node (lf 25840603766799) (lf 851282596235411612) (lf 132507057627309) (lf 25840603766799)) (node (lf 118209782145159) (lf 15906480269) (lf 16712114409) (lf 118209782145159)) (node (lf 1035927981531652230) (lf 423386749323493398) (lf 3178861) (lf 1035927981531652230)) (node (lf 11289668611578937106450) (lf 6376054815) (lf 133053390143546) (lf 11289668611578937106450))) (node (node (lf 113811198697611) (lf 56630687899719) (lf 132507057856689) (lf 113811198697611)) (node (lf 87421711769747) (lf 113813011087502) (lf 8255266875) (lf 87421711769747)) (node (lf 129205167038635) (lf 136903762043093) (lf 126454038577176) (lf 129205167038635)) (node (lf 12685058197) (lf 16242262243) (lf 131955220676686) (lf 12685058197)))) (node (node (node (lf 13355786375) (lf 136901614297241) (lf 136905372803241) (lf 133056611369066)) (node (lf 7748434236364146507923) (lf 14027399367) (lf 68727597867123) (lf 7748434236364146507923)) (node (lf 87421510402190) (lf 8265082710607389065360) (lf 1007727) (lf 87421510402190)) (node (lf 34637770711055) (lf 1810525) (lf 117658348077086) (lf 34637770711055))) (node (node (lf 10403045515) (lf 103366643761306) (lf 129207784521898) (lf 10403045515)) (node (lf 100615582834835) (lf 113263389532298) (lf 1990887) (lf 100615582834835)) (node (lf 1368103) (lf 14832804051) (lf 3293443) (lf 1368103)) (node (lf 97318524493969) (lf 1008927826794610844) (lf 123157516910646) (lf 97318524493969))) (node (node (lf 25840603750407) (lf 4228341791) (lf 7584211051) (lf 25840603750407)) (node (lf 396347555212083208) (lf 4058707078566841499718) (lf 16712016057) (lf 396347555212083208)) (node (lf 12416589993) (lf 14430134471) (lf 83572547584016) (lf 12416589993)) (node (lf 133603213615283) (lf 576514084926357592) (lf 1753174) (lf 133603213615283))) (node (node (lf 113811198828687) (lf 56630687883271) (lf 132506990739632) (lf 113811198828687)) (node (lf 102815008776339) (lf 53331750412305) (lf 4722929499901061201980) (lf 102815008776339)) (node (lf 129205167022219) (lf 136903762043081) (lf 138548666662936) (lf 129205167022219)) (node (lf 279253966913945622) (lf 495453140528185382) (lf 126458199326806) (lf 279253966913945622)))) (node (node (node (lf 11208417415) (lf 1116994424628740264) (lf 1117020816129196200) (lf 136355548954736)) (node (lf 810733705035423890) (lf 15638077641) (lf 139104664576213) (lf 810733705035423890)) (node (lf 10671562897) (lf 5839167571) (lf 909375) (lf 10671562897)) (node (lf 4058562945234340462606) (lf 6510321693) (lf 131951999451166) (lf 4058562945234340462606))) (node (node (lf 13624369291) (lf 68723570860061) (lf 13429788193594314162220) (lf 13624369291)) (node (lf 118208171548823) (lf 6241787981) (lf 1892535) (lf 118208171548823)) (node (lf 127005338443943) (lf 14564368533) (lf 3309875) (lf 127005338443943)) (node (lf 132503030800529) (lf 794719) (lf 136351656640566) (lf 132503030800529))) (node (node (lf 96216999387275) (lf 178126521466952) (lf 7449960551) (lf 96216999387275)) (node (lf 1269787) (lf 114912858300615) (lf 8389615731) (lf 1269787)) (node (lf 15637881001) (lf 53332287348809) (lf 138548129792016) (lf 15637881001)) (node (lf 1089971177462849682) (lf 15101305041) (lf 1966192) (lf 1089971177462849682))) (node (node (lf 1204243) (lf 113812943986823) (lf 1990771) (lf 1204243)) (node (lf 1286173) (lf 123709085573325) (lf 139104664395965) (lf 1286173)) (node (lf 1053944578930204810) (lf 136903762026649) (lf 117658213859356) (lf 1053944578930204810)) (node (lf 12416639155) (lf 15638257831) (lf 126458870415456) (lf 12416639155))))) (node (node (node (node (lf 1204359) (lf 828762948696850582) (lf 1044962122311188646) (lf 138553498501216)) (node (lf 12013707411) (lf 1035945575865450695) (lf 549502383035138098) (lf 12013707411)) (node (lf 34636696870935) (lf 123709085573265) (lf 139104060407996) (lf 34636696870935)) (node (lf 12685025453) (lf 9150562459341049888920) (lf 133051376877596) (lf 12685025453))) (node (node (lf 900812294652559497) (lf 4501284809600976371738) (lf 4501501008774590709802) (lf 900812294652559497)) (node (lf 47832447000599) (lf 1663051) (lf 1135043461982863540) (lf 47832447000599)) (node (lf 15100747921) (lf 118211795902611) (lf 8658067553) (lf 15100747921)) (node (lf 96768768688270) (lf 139103322218709) (lf 126455514972206) (lf 96768768688270))) (node (node (lf 918828892453707914) (lf 139100906021021) (lf 139104127639725) (lf 918828892453707914)) (node (lf 100615985488007) (lf 14832771277) (lf 576527280542384184) (lf 100615985488007)) (node (lf 127005875298439) (lf 48934106587159) (lf 3342661) (lf 127005875298439)) (node (lf 1466419) (lf 778319) (lf 126456320278586) (lf 1466419))) (node (node (lf 113811198713999) (lf 1630279) (lf 7449731119) (lf 113811198713999)) (node (lf 3959660571) (lf 936862535504150670) (lf 1007731) (lf 3959660571)) (node (lf 102816082665643) (lf 66526963769417) (lf 113259898847256) (lf 102816082665643)) (node (lf 16443154611) (lf 133606435250403) (lf 123159127523406) (lf 16443154611)))) (node (node (node (lf 2617368583) (lf 136901614297269) (lf 132506789404873) (lf 136354877866086)) (node (lf 12013756563) (lf 5436416071) (lf 16309313715) (lf 12013756563)) (node (lf 10671579287) (lf 132506252353737) (lf 1056879) (lf 10671579287)) (node (lf 15906218125) (lf 549490837760327706) (lf 102265185058846) (lf 15906218125))) (node (node (lf 9597722763) (lf 846779546229620890) (lf 129758144512170) (lf 9597722763)) (node (lf 47832447049751) (lf 129206509478091) (lf 2040039) (lf 47832447049751)) (node (lf 1482921) (lf 5973385299) (lf 3162371) (lf 1482921)) (node (lf 62125695688721) (lf 139103053717661) (lf 1490998) (lf 62125695688721))) (node (node (lf 43432789811215) (lf 1135011022027194524) (lf 1080994218401956012) (lf 43432789811215)) (node (lf 7896026202252887867526) (lf 8707854109071898132620) (lf 16712114393) (lf 7896026202252887867526)) (node (lf 11879653543) (lf 423386199232135190) (lf 3309933) (lf 11879653543)) (node (lf 11289920815357093109778) (lf 6375989279) (lf 136351925076026) (lf 11289920815357093109778))) (node (node (lf 96217938911367) (lf 56630687948871) (lf 132507057660081) (lf 96217938911367)) (node (lf 102815008792731) (lf 1712209) (lf 1007675) (lf 102815008792731)) (node (lf 102816082649227) (lf 119311441764505) (lf 128653061865496) (lf 102816082649227)) (node (lf 16443220149) (lf 1892455) (lf 136353267253326) (lf 16443220149)))) (node (node (node (lf 10134610055) (lf 136901614280857) (lf 132506789159081) (lf 136355146301546)) (node (lf 99516339626131) (lf 14564270279) (lf 66528306159669) (lf 99516339626131)) (node (lf 10671595673) (lf 8855378520966094717072) (lf 1007711) (lf 10671595673)) (node (lf 4058562945784431853606) (lf 6510321749) (lf 123155906297886) (lf 4058562945784431853606))) (node (node (lf 11476787339) (lf 102816283967642) (lf 1941613) (lf 11476787339)) (node (lf 118207768879251) (lf 128656552321162) (lf 1990871) (lf 118207768879251)) (node (lf 56628540203047) (lf 16443416787) (lf 3326211) (lf 56628540203047)) (node (lf 132503030849705) (lf 1135030266232471708) (lf 126456051843126) (lf 132503030849705))) (node (node (lf 43432789794823) (lf 4228309039) (lf 7584211047) (lf 43432789794823)) (node (lf 12416393367) (lf 4058707078566841499662) (lf 136905641238745) (lf 12416393367)) (node (lf 11879653513) (lf 14430036119) (lf 102264245534736) (lf 11879653513)) (node (lf 102816619585683) (lf 576514084926357584) (lf 1835104) (lf 102816619585683))) (node (node (lf 11879456911) (lf 12027736546106405347334) (lf 132506990543024) (lf 11879456911)) (node (lf 102815008776331) (lf 62127843434513) (lf 4722929499900524331068) (lf 102815008776331)) (node (lf 837765199746654346) (lf 119311441666201) (lf 100066027552796) (lf 837765199746654346)) (node (lf 279253966913847318) (lf 495452590436827174) (lf 128657222615126) (lf 279253966913847318)))) (node (node (node (lf 13355901063) (lf 1531963) (lf 1117024664621220008) (lf 138554706460786)) (node (lf 954862087519273109) (lf 15638143177) (lf 139104664576181) (lf 954862087519273109)) (node (lf 15100797081) (lf 7718215763) (lf 778303) (lf 15100797081)) (node (lf 97318524510375) (lf 6241820701) (lf 133051511095326) (lf 97318524510375))) (node (node (lf 13624500363) (lf 103916399665309) (lf 139104396091627) (lf 13624500363)) (node (lf 100615582834823) (lf 7315529805) (lf 1761463) (lf 100615582834823)) (node (lf 100616656707719) (lf 16443482325) (lf 3326259) (lf 100616656707719)) (node (lf 797232803100295312) (lf 6510338135) (lf 138550679928886) (lf 797232803100295312))) (node (node (lf 87420906365063) (lf 1679561) (lf 7449960527) (lf 87420906365063)) (node (lf 32437673631771) (lf 114912858300559) (lf 8389615723) (lf 32437673631771)) (node (lf 1400875) (lf 66526963769431) (lf 86871619387416) (lf 1400875)) (node (lf 1089973376486105234) (lf 15101272273) (lf 1982578) (lf 1089973376486105234))) (node (node (lf 1812111379) (lf 127007083520135) (lf 64329148555315) (lf 1812111379)) (node (lf 12684861595) (lf 132505178595533) (lf 139104127525053) (lf 12684861595)) (node (lf 1053944579064422538) (lf 136904298930377) (lf 123155772080156) (lf 1053944579064422538)) (node (lf 12416639143) (lf 128108608413863) (lf 128657893703776) (lf 12416639143))))) (node (node (node (node (lf 1204363) (lf 1515577) (lf 1908841) (lf 128658296356966)) (node (lf 10403111059) (lf 963883583378350214) (lf 16443662563) (lf 10403111059)) (node (lf 423372451913875478) (lf 132505178595473) (lf 1139544861982818492) (lf 423372451913875478)) (node (lf 11879686285) (lf 5570650139) (lf 136349911810076) (lf 11879686285))) (node (node (lf 1138699) (lf 103916399648923) (lf 130307900137643) (lf 1138699)) (node (lf 47830836371475) (lf 58829174317131) (lf 1117027414004367540) (lf 47830836371475)) (node (lf 86871888822416) (lf 133055269994707) (lf 8658034801) (lf 86871888822416)) (node (lf 96768768655502) (lf 123709890928797) (lf 131953073193006) (lf 96768768655502))) (node (node (lf 1171471) (lf 139100905971869) (lf 139104396091597) (lf 1171471)) (node (lf 118208171532423) (lf 15906513101) (lf 576527280542253112) (lf 118208171532423)) (node (lf 1035923583082487942) (lf 423386749323591750) (lf 3162439) (lf 1035923583082487942)) (node (lf 63225878470707) (lf 778271) (lf 128655343566906) (lf 63225878470707))) (node (node (lf 96217938911371) (lf 47834058006599) (lf 1974385) (lf 96217938911371)) (node (lf 2080595979) (lf 114363102478478) (lf 8255332411) (lf 2080595979)) (node (lf 129204361732267) (lf 66526963769369) (lf 117657945423896) (lf 129204361732267)) (node (lf 12685090997) (lf 15705358563) (lf 126457662455886) (lf 12685090997)))) (node (node (node (lf 4764917767) (lf 101717107875993) (lf 132506789404841) (lf 138553901154406)) (node (lf 14161240211) (lf 5973352521) (lf 1099011914909499570) (lf 14161240211)) (node (lf 10671579279) (lf 132505178546321) (lf 1056863) (lf 10671579279)) (node (lf 8707709976289488486540) (lf 549489737577611290) (lf 1294366) (lf 8707709976289488486540))) (node (node (lf 11476770955) (lf 103366643826858) (lf 1062978719843958954) (lf 11476770955)) (node (lf 84023517546404981246148614) (lf 129206509461643) (lf 2040023) (lf 84023517546404981246148614)) (node (lf 1482925) (lf 6241820693) (lf 3187075) (lf 1482925)) (node (lf 97318524526737) (lf 139103053652125) (lf 113261912113206) (lf 97318524526737))) (node (node (lf 43433863553039) (lf 4228341815) (lf 1135037413930401964) (lf 43433863553039)) (node (lf 1253401) (lf 1695823) (lf 16712114361) (lf 1253401)) (node (lf 12416524455) (lf 14564384967) (lf 3252619) (lf 12416524455)) (node (lf 102816619602099) (lf 1843297) (lf 138550948364346) (lf 102816619602099))) (node (node (lf 113810124955783) (lf 47834057990151) (lf 132506789224625) (lf 113810124955783)) (node (lf 102814874558611) (lf 53331750412361) (lf 2072701) (lf 102814874558611)) (node (lf 129205167055019) (lf 123709622509769) (lf 131951596797976) (lf 129205167055019)) (node (lf 1499191) (lf 495453140528414790) (lf 138552290541646) (lf 1499191)))) (node (node (node (lf 11208351879) (lf 136901614182553) (lf 136904835670185) (lf 138554169589866)) (node (lf 99516339658901) (lf 15638012103) (lf 68727597867093) (lf 99516339658901)) (node (lf 10671595665) (lf 8855446076609772716176) (lf 1007679) (lf 10671595665)) (node (lf 4058499894839557275662) (lf 6510321741) (lf 126454441230366) (lf 4058499894839557275662))) (node (node (lf 13624270987) (lf 1548349) (lf 68727060930667) (lf 13624270987)) (node (lf 87421443301511) (lf 1679437) (lf 1990839) (lf 87421443301511)) (node (lf 100617059377319) (lf 14832836821) (lf 3244303) (lf 100617059377319)) (node (lf 132503030849681) (lf 1135030266232406172) (lf 128655075131446) (lf 132503030849681))) (node (node (lf 43433863667727) (lf 4228309023) (lf 7584211023) (lf 43433863667727)) (node (lf 12416393353) (lf 4058707078566841466894) (lf 136905641238713) (lf 12416393353)) (node (lf 15637815465) (lf 972895731106496662) (lf 1179664) (lf 15637815465)) (node (lf 133603213631667) (lf 576514084926324816) (lf 1884262) (lf 133603213631667))) (node (node (lf 14027202705) (lf 118211393167559) (lf 132506722107568) (lf 14027202705)) (node (lf 711654513434574986) (lf 53331750363153) (lf 139104664527069) (lf 711654513434574986)) (node (lf 1053944579064430763) (lf 136904298930389) (lf 102265050841116) (lf 1053944579064430763)) (node (lf 279253416822489110) (lf 128108608643239) (lf 136353804124246) (lf 279253416822489110)))) (node (node (node (lf 13356032135) (lf 32439015923739) (lf 1925227) (lf 138555109113976)) (node (lf 1237015) (lf 14564270217) (lf 139104933028053) (lf 1237015)) (node (lf 15100797073) (lf 7718232147) (lf 576527829895462974) (lf 15100797073)) (node (lf 97318524510351) (lf 6241755165) (lf 136350046027806) (lf 97318524510351))) (node (node (lf 774704907479523466) (lf 139100906021045) (lf 132507057873101) (lf 774704907479523466)) (node (lf 118209782161559) (lf 14027432139) (lf 1117025763931635894) (lf 118209782161559)) (node (lf 100617059360903) (lf 14832803989) (lf 3350935) (lf 100617059360903)) (node (lf 1080961229026328720) (lf 6510338127) (lf 1523770) (lf 1080961229026328720))) (node (node (lf 96216999387271) (lf 1745097) (lf 7449960495) (lf 96216999387271)) (node (lf 2080612379) (lf 114912858267791) (lf 1024123) (lf 2080612379)) (node (lf 58827831877675) (lf 53332287348761) (lf 100065759117336) (lf 58827831877675)) (node (lf 3825639475) (lf 123709823844560) (lf 2031736) (lf 3825639475))) (node (node (lf 5570224147) (lf 127008023109831) (lf 67627683438675) (lf 5570224147)) (node (lf 14832345243) (lf 123709085573321) (lf 139104597410012) (lf 14832345243)) (node (lf 11879686315) (lf 123709622395033) (lf 126454307012636) (lf 11879686315)) (node (lf 12282388647) (lf 15504007335) (lf 131956428636256) (lf 12282388647))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18862ab81ad0b45 0x188e22a84570bcd 0xb9a312c29904c5 0x1692313c2eb0526) (w 0x169a2d2c60908b2 0x16962d2845508c6 0x130a1bac37504c5 0x115428f45a78812)) (q (w 0x18ae09983f08c53 0x18b617482bf0c49 0x652317c16f0351 0xbb41eb4195826a) (w 0x18ce07982308c63 0x168a31ac2f907ad 0x95c2c7463784a2 0x116c30446398b5a))) (q (q (w 0x3a4084463b88a6 0x18b631682ea8c7b 0x159c1cd81150af5 0xf5c1ea835d06ce) (w 0x19060ec80088c7f 0xfca321c0c90225 0x102426446458812 0x69401b84308c8f)) (q (w 0x95c050810a8c93 0x6040c185008c97 0x193e21e84708c9b 0x16fa328c43d0855) (w 0x22329c5e1048a 0xb8a2d4c5a900ce 0xe94131465584fe 0xdb41ba46578752)))) (q (q (q (w 0xdd60a081a286db 0x98a32cc35505d5 0x19762e8865b85f6 0x69232fc2530b1d) (w 0x136c279466180e6 0x19962a0825a8cc7 0x22333c2030351 0x5bc0d1466980d2)) (q (w 0x19b603381128cd7 0x19a42e8466f81ea 0x19c612a85a28cd3 0x19ce2e885ad00e6) (w 0x3d433ac0f30011 0x19e60b784308cef 0x10b233dc0730225 0x14842ef43e587ca))) (q (q (w 0x195c13b82e88cfb 0x1a0618f838a8cff 0x177a341c5270bbd 0x171a342c5d50a52) (w 0x6a2343c4e909da 0xc7c30546898282 0x1a3618f85dc8d17 0x9662c782590b45)) (q (w 0x17ca347c3c30ba5 0x17f22f1c5e308c2 0x5b40d2469187c6 0xa6c20d469380d6) (w 0x184234ac47508e6 0x11da34bc45b08aa 0x181234cc299053a 0x10c234dc57d0742))))) (q (q (q (q (w 0x114234ec1810316 0xa0c174469f858e 0x1a8e0e382208d43 0x1a9617582bf0569) (w 0x10dc21146a785d2 0x4ac097821a886f 0x1aae00280f88d53 0x1752356c2810041)) (q (w 0x30c00446af8776 0x79c11846b1818e 0x5840cd46b383c2 0x5e235ac51d0a32) (w 0x1ade11882350302 0x1ae6034806f0cee 0x1ae235dc5510a59 0x12e42fb46b983aa))) (q (q (w 0x12bc2f946bd8c1a 0x108235ec6bd095a 0x8ec33146bf854a 0x14bc29680008d83) (w 0x14be149828a8a5b 0x7d2361c01d05d1 0x14bc17346c58412 0x5fc0bd452f85d6)) (q (w 0x1092363c1a9034e 0x4d40fa46c987c6 0x1b3618082628d97 0x147428a81c70449) (w 0x66e09a819a8d9f 0x44a279c23b09e5 0xec21946d1813e 0xdc21946d38072)))) (q (q (q (w 0x10f421646d5806a 0x1b6600f81a68daf 0x1ab236dc16f0349 0x4c236ec14d02aa) (w 0x71c0f846df847e 0xa7c0aa80248dc3 0x13fa0aac34f0042 0x12ac1f446e3887a)) (q (w 0x12ec1f446e5895a 0x14640cd46e7896e 0x2840f946e98a3a 0x2d41ab46eb8412) (w 0x71c0f940b586da 0x14140f684fe86db 0x60c0c481a48ddb 0x6040c281a48ddf))) (q (q (w 0x1bce0a681a48de3 0x6c0a446f58292 0x1bde0d281a9029a 0x1be636380390351) (w 0x141427f81ed094d 0x1bf621a84208df7 0x113237fc30105d1 0x1034238470188da)) (q (w 0x1c1609984048e07 0xf7a383c33d0a09 0x11dc2ed47098606 0x191a0d6c1ad080e) (w 0x1244262464786c2 0x19fa385c50f0a06 0x1784204870b07b6 0x8dc11d85df0bae)))))) (q (q (q (q (q (w 0x174c11084af0972 0xf141e180e50ba2 0x19fe357851d0a2a 0x177c385c4af0ba5) (w 0x7c40fb8209014a 0x8242ef41f18a3a 0x1c3e28285e08e1b 0x1742388c3c70b1d)) (q (w 0x23c0044713878a 0x12f434747158076 0x174417f865c8e2f 0x1c6611d85788cbb) (w 0x196238dc4090989 0x196616780c30cd2 0x9942eb86450bbd 0x14641ab8403095e))) (q (q (w 0x176c32c868f0266 0x163c34783690606 0x1916167865d078e 0x191400d801f06ad) (w 0xb3c347865d06d2 0x196619b82628c8b 0xb9a322c6450d5d 0x52c388871d80e6)) (q (w 0x191432a87170e3f 0x7c17247218d1e 0x191439082e5802e 0x1bc33446458e26) (w 0xd4c17546698ba2 0xf1c2e8858f0cd2 0x19143478325078a 0x1954172871e8c8b)))) (q (q (q (w 0x1c5c34785d10cba 0xb9635783c50c8a 0x16fc25a86cf0bb9 0x1ac408980db0cee) (w 0x1a3c0d2815d007a 0x1c4417287170b5a 0x9fc0a58149029a 0x191600f87170d1e)) (q (w 0x1c4a367c6f50295 0xb8438946458c8a 0x1a3a322c2e50c8a 0x1cc38946f58972) (w 0x1bd40a583c70b1e 0xda41ab414b8e2e 0x1754174865d064a 0x1ac41e283bb0ba2))) (q (q (w 0x240a586450d1e 0x12e436746f58e22 0x1c7e09781c28d9f 0x52c38b86cf0d1d) (w 0x52e17286f5007a 0x7c41f8847d0989 0x4cc28c850f05cb 0x12e42eb84b50bba)) (q (w 0x1a3c25785df0412 0x4742b187170b5a 0x175c20483c70b1e 0x176c25784b90bbe) (w 0xba4357868f0606 0x1c4c0a580170c8a 0xd5c1ee82e88297 0x178424984f288fb))))) (q (q (q (q (w 0xf7c2df83930cae 0xd3c16d82770cee 0x4642bc847d0502 0xf1c2e8858f0226) (w 0x1abc28a850f078a 0x12bc2ef84b50bba 0x168c09a82e488fb 0x82401286dd034e)) (q (w 0x47438a85630d5a 0x10241e3858f0226 0xbfc18183050bb6 0x146428785d105d2) (w 0x12f42d686af0296 0x12bc2ef84b50bba 0x11f41a984b90bae 0x55c20d414b878a))) (q (q (w 0x1a3a172c47108ea 0xdbc131414b8296 0x1474362435386d2 0x13ce1be826288fb) (w 0x16fc35b81c503e1 0x16b42eb81350d6a 0x17642d184bd0972 0xab4087811d0ac6)) (q (w 0xf0c2e98037008e 0x52c1e3858f00e6 0x8d40ae86e883e3 0x12f42d684b90bae) (w 0xe3a287c3c30ba6 0x15e428785bf01ca 0xc6438a80910232 0xd4c1ef83570726)))) (q (q (q (w 0x1bc33485a303e2 0xf1c2e9858f00e6 0x11c15285150786 0x52c16e82e1059e) (w 0x7c61a983568297 0x1aba1c7c6c90bad 0xb8a0a5c7130296 0xbac33483250cba)) (q (w 0xf0c2e983bb0baa 0x163c1e285d10296 0xbec1714325878e 0x174c2ea832503e2) (w 0xf141e183bb0ba2 0x6ac0d641f18296 0x147428c819907e6 0x12f42eb85ad026a))) (q (q (w 0x16fa0ccc26504fe 0x66434741ab8462 0x1c7403185a30aae 0xf142e882e7008e) (w 0x52e38881f10296 0x158c0e382090cfd 0x46408e85bf0af2 0x16b42ee85df0cee)) (q (w 0x12d425781130bb6 0xb7c1818281097a 0xf1c2e885d30b1e 0x52c0f883c50786) (w 0x70409581be8297 0x52e0a586ae8333 0x120a0d6c13507e1 0x4d423e41bf838e))))))) (q (q (q (q (q (q (w 0x7c60b881a88383 0x163c05d81c10ac5 0x16b40a5809f078e 0x175c25785df097a) (w 0xbac38941c18972 0x1ac403386f7007a 0x12e425e814b06aa 0x1a3c38881c10b46)) (q (w 0x70617f865a8297 0xb8a104c07305d5 0x124426343258606 0x435d854086ab) (w 0xc34131447d84b6 0x14560eb82348a1f 0x13d228cc33909fd 0x14942f044f58742))) (q (q (w 0xed413083b68a83 0xf2c0518106876b 0x100620083e8876f 0x191625a84b907d1) (w 0xeda32dc4ed0d01 0xb2422740dd81ba 0x109410f84848cff 0x101c24884c2843f)) (q (w 0x1abe17882d48d1f 0x41a35ac40b08ed 0xe3235bc0e904a6 0xc6c23e46bb81d2) (w 0xde4131431b8642 0xddc279432186fe 0x143e184850e89e7 0x13a415480df0719)))) (q (q (q (w 0x11c40c4867e8d9f 0xaa4212467f88ee 0x7940f6822e884b 0x1ba602681088dbb) (w 0x1bd620483670991 0x1c4626f83990719 0xb9a379c6f30351 0x10aa389c03b0066)) (q (w 0xd2a221c2ad0886 0x1340854715813e 0x1c86056834a8e2f 0x41a391c39b07a5) (w 0xf5a392c257015a 0xe641e942ef85de 0x1ca617983d68e4f 0xd2a395c39307a5))) (q (q (w 0x26406c472d84da 0x15162a2825a8133 0x44a397c40907dd 0xbb41ea473180d2) (w 0x1cd626f851e8e67 0x96239bc3e107dd 0x9b41694739823a 0x1cf617883d68e77)) (q (w 0x1cfe11d80e50441 0x1d06173801905c5 0xe841c647438606 0xb8c3a0828a8e8b) (w 0x1d261b883de8e8f 0xf7a3a5c26d068d 0x13fa3a6c2c9058e 0xab43a3474f8932))))) (q (q (q (q (w 0x1d4e13181c10ea3 0x130a12dc54304b5 0x1aea293c4090a4e 0x9b41f7454389da) (w 0x10ac01e82b28d77 0xe9427f4755885a 0x195c27f47578936 0x102e20584708eb3)) (q (w 0x192a3adc5230a3d 0xf1c35b43c18782 0x7c603381f08c97 0x18d235bc3bb0e21) (w 0xeec31f46358a56 0x1bae12b86ea8c7f 0xd2a0aac35102a9 0x94c06e4351877a))) (q (q (w 0x1c4626f838881bb 0x1c9a374c3cd0dd1 0xeec1c5475d8776 0x1bd629486f48ebf) (w 0x2299c5330001 0x14c400045358a6a 0x14c62a885468003 0x229cc5510a71)) (q (w 0x152429940018a9e 0x96e2a4825a8a67 0x14d229ec53f0a79 0xb1c38045358a7e) (w 0x151e1e587248a7f 0x18fa2a1c3c70a85 0x14943ae45498a52 0x15461e587208a9f)))) (q (q (q (w 0x196a31fc0730d71 0xaa439d465b8786 0x116c28f46b988b6 0x4ac20d84768e03) (w 0xb94390c44f0312 0x1cee274851e8e4b 0x11d23aec2a90711 0xaa41c847618592)) (q (w 0x14ce299853a8ec7 0x123a29dc11d0709 0x37c2a347658632 0x1da622382e48ecf) (w 0xad239dc45d0e75 0x1dae17482e3006e 0x11c423b8189089d 0x140c0c5844c8edb))) (q (q (w 0x13d611d84f48edf 0x99e137826708f9 0x5e2137c3a10d9d 0xbd416a4771806a) (w 0x1dd606f83b68ee7 0x6f23bbc0ad0215 0x11d4282840f030a 0x12023bcc44708e2)) (q (w 0x9c416b477b87c6 0x1202024c4610092 0x3941c5477d87c2 0x1e0622d86ba8eff) (w 0xdc001828b05d1 0x1d1c3c2c2b50f07 0xd8405183488f0f 0x31406080088f13)))))) (q (q (q (q (q (w 0x1e3612285028f17 0x1d523c7c0170011 0x96c2a64791887a 0xc7c3a5425b8872) (w 0x153624985268873 0x3623a5c3e30841 0xaa416947938046 0xe84360479588ba)) (q (w 0x1e5e18f84808d83 0x13fa3ccc0a30215 0x1e6e24f876f8ede 0x1e7606f83a10715) (w 0xe223cfc1ed0a09 0xb0421547a189ca 0x1e960c281308f47 0x98a3d3c2a90e95))) (q (q (w 0x14143d4c3ad075e 0x1eb60c285048f57 0x1bec28cc3370a31 0xa5c14984708f5f) (w 0x11d414d84728f63 0x1ed621e87b08f67 0x14023dbc4910a4d 0x78c0ed47b9890e)) (q (w 0x1ef611a82330f77 0x1efe14c829d0c9d 0x1bea3e0c0f10465 0x10341f447c3888e) (w 0x1f1621e864f0eaa 0x4c23e3c2070991 0xaa416a47c98486 0x1f3617883d48f97)))) (q (q (q (w 0x10aa3e7c44709fd 0x104413147d1887e 0xdcc1b582628fa7 0xe0c1bd826286e7) (w 0xcdc162862486f7 0x189621f84708707 0x1f5622282430a09 0x1f5e250823f0a05)) (q (w 0x8bc119808d03b5 0x1f6e0f684a88fb3 0x1f7622282490a09 0x193a3efc17f0379) (w 0x92409847e18a1e 0xbb423b47e3848e 0x189628786248fcb 0xd1a3f3c4490a01))) (q (q (w 0xa543a347e9863e 0xe0c27f47eb85c6 0x1e6e3cd82628fdb 0x362380c4e30e01) (w 0x4e145801d0026 0xd241a3800f04e9 0x9d601a82e6801f 0x1f423f7c2af0866)) (q (w 0x124c33147d1855a 0x1fc612f83b28cc7 0xb8a32cc2c10cb1 0xb0c23847f3852e) (w 0x1b3617e86cc8feb 0x98a3a8c25d0ea1 0x10f43df85198a32 0x1fe6056864a8fef))))) (q (q (q (q (w 0x1db2390c2c30e41 0x1c8417247f58fea 0x1fee0ec82348e43 0x130a3fec1c50909) (w 0x3ac04944c38926 0x1f0e13087c28fff 0xba2400c2610899 0xc7c1a4480384f6)) (q (w 0x201e3208230900b 0x1d4a404c0a31009 0x1efc3b5480b895a 0x15123dfc25d052a) (w 0xe320e5c1cb0a7a 0x39432d453d8736 0x203626684fe8cb7 0x1e82407c46909fd))) (q (q (w 0xb2423847a1863e 0x135427f481184c6 0x13ca409c44708e2 0x624280481585f6) (w 0x20661f083f0902f 0xf4a40dc5110cc5 0x13a42db481d8a22 0x20860b88430903f)) (q (w 0x65a411c16d0465 0x5bc11a41978266 0xd7c1de83d6904b 0x209e0b98234877b) (w 0x20a611981e30469 0x11c2415c39b0ebd 0xfec0d1482d89a2 0x20c60db81a4905f)))) (q (q (q (w 0x69a419c16f0465 0xca21fdc3fb08de 0x5240d443318662 0x78c28148358de6) (w 0x20e620181a8906f 0x13ca41dc01f0351 0x69a41ec3770c4a 0x1cc174483f836e)) (q (w 0xf9c24784be9083 0x1a9635288409087 0x10cc21682c30565 0x211e0ec8230908b) (w 0x1412201c4030291 0x522424c1850312 0x4ec0d1484b82a2 0x8cc046822e909b))) (q (q (w 0x21460c28474909f 0x422429c2a90719 0x215606f8109878e 0x108a42bc6fd0f5d) (w 0x61c01f442382c2 0x61e0f281da807f 0x216609581b10d29 0x216e0c281e30499)) (q (w 0x1ef242ec0890011 0xf441a485f82da 0x218617482e704fe 0x1f6a431c13507e5) (w 0x1c06644fb89f6 0x9ec37f40cd8006 0x1db414b82e88dff 0xc04145476d8602)))))))) (q (q (q (q (q (q (q (w 0x1b1605286c48fb7 0xa2a350c06f0d41 0xa541454865852e 0x21a6208847090cf) (w 0x21ae21682c30865 0x82436c26d05ad 0x19c42d6486f850a 0x1cf6295873c8ce3)) (q (w 0xee2438c4410859 0x147a439c3df01fe 0xfbc1f9819308fe 0x64e13682d7068e) (w 0xfce28e85170a79 0x5c019884f0011 0x11fe11981a50346 0xcc3c7453d82ca))) (q (q (w 0x1d7a3c7c1a50346 0xaa41f94875863e 0x21e607a823290ef 0xcaa241c31f0905) (w 0xbd43e5432b8666 0x140419e84a690f7 0x8ba43fc50510fb 0x7f40d1488183f6)) (q (w 0x22160b281309107 0x220238dc5110e35 0x18e4105820f110a 0x221e32f85bf04b2) (w 0x21ee28e851b10f5 0x4c444381851105 0x82c10785bf110a 0x220e32f82590c72)))) (q (q (q (w 0x176a443c06d0011 0x1774249871b0d2a 0x6142ef85d7096e 0x81c10781310316) (w 0xb1c227471b83ce 0x932444c47308ee 0x220c38d86a9022a 0x1bc2354c1e709de)) (q (w 0x5240d1471b80da 0x4c40c081850e36 0x1aa410982170ce2 0x176a354c88303ce) (w 0x11c339855710f6 0x68c0d481af0362 0x16fc3388131110a 0x11f20d7c5ad049e))) (q (q (w 0xa9c1558269092e 0x1abc16b8049098a 0x147428d85110812 0x22242ed404985e6) (w 0x1ec08e85d50092 0x18433980090aae 0x69c0b6804700da 0x13bc44182070346)) (q (w 0x93c2df8671083e 0x56c0a9812b0b5a 0x1262eb82170bbe 0x1fa43af87650bb9) (w 0x174435685d306ba 0x1754010826510ee 0x15e41d0811d01ae 0x147428b80db01da))))) (q (q (q (q (w 0x2dc0f4841f07ce 0x6bc0f082150bbe 0x93c2df88830092 0x2405b81130b5a) (w 0x16fc44181a902da 0x35e33885ad049e 0x35c153c067110d 0x109206bc8830ce2)) (q (w 0x18cc06b42ab87c6 0x16fc02481af03c2 0x1aa444185ad049e 0xf8c28b87968093) (w 0x12dc2e985dd0926 0xa9c08940d7897a 0x84c06b85de835f 0x1752024c5d70092))) (q (q (w 0x21dc2e840d790ee 0x36c2bc85d50d4a 0x107c0898115023a 0x125e05b806d0006) (w 0x19c40a48633803e 0x7f4024814f1106 0xd742e940498092 0x7840f381aa8d53)) (q (w 0x6ae2d6821b049e 0x16fc11a81810461 0x50409885a304a2 0x53c0d5820b03f2) (w 0x7840fc821a8d5b 0x9442df41f9829e 0x5040a285a30cee 0x93c33b85be828b)))) (q (q (q (w 0x51433885ad0286 0x1abe17983d4828b 0x175408983a30ce6 0x47406a85790aae) (w 0x147428881150236 0x1c6e4418049028a 0x146c3b2c2f30f95 0x84c35647978a3a)) (q (w 0x12444181450e36 0x1c6e25d86728d5b 0x1b1c43dc6370b7d 0x1ccc35087130cee) (w 0x14442e8871b0226 0x1abc1d1841f0a3a 0x15e42ab85d50746 0x45408d811d01aa))) (q (q (w 0x124441851d0a22 0xc7c2e940498d5a 0x10b40c5822e81ab 0x17640b586e703f6) (w 0x83c10581310092 0x168c12885bf0ce2 0x17541d086ae83f7 0x144408a811d0af2)) (q (w 0x155c03985d10a3a 0x1ab60fd888300c2 0x1c6e2eb826d0ba5 0x59c37882330b7d) (w 0x85c2d68131049e 0x44a399c213042a 0x16b2356c8830d5a 0x16fc098824f0416)))))) (q (q (q (q (q (w 0x5bc0b38153110f 0x2062445c1a9034e 0x6242ed842d0812 0x82c09888198362) (w 0x4cc02485d90a36 0x1ab40a285d7029e 0x5160fd819d1106 0x93c0f3822f0b7d)) (q (w 0x6740a285ad0436 0x7e42ef814f03f6 0x5bc0b38886828b 0xa943a28578910f) (w 0x6242df843101da 0x8542d68131049e 0x147428b81450426 0x69444186ad01b6))) (q (q (w 0x1764445814f110e 0x1ab408781fb0092 0x1ccc0d541459106 0x16fc0a7867703f7) (w 0x16b4153824f1116 0x2e405b80b10ce2 0x220c02485d9028a 0x222c0a781fa8093)) (q (w 0x140424c81da828b 0x4c41218189045e 0x79c11741fb842a 0x7ec0fc821b0d5b) (w 0x93c2df814501e6 0x1242f088830b5a 0x222c0a78887034a 0x177c40c85d6828b)))) (q (q (q (w 0x82c10981410262 0x53c44381a5028a 0x51628d888b0266 0x174428e851b0ee5) (w 0xdd442c41f9854a 0x10c40fc85db0362 0x83c0988887088a 0x1242f0820b0426)) (q (w 0x1842ab8073008e 0x68a0fcc883028a 0x4c40fdc153029e 0x5bc42781e70486) (w 0x7e42d6824f0b7e 0x17844418145054e 0x21f43ea41458092 0x8bc0eb8243088a))) (q (q (w 0x16fc098816b0486 0x9441058213041e 0x17840a285a30ce2 0x12dc25341458092) (w 0x84c2828501067a 0x4c402485e10486 0x22020fcc20b041e 0x178412181f90306)) (q (w 0x82c10781310092 0xa9c37c81ae83f3 0x146c15482d8835f 0x174c2eb826d0a3a) (w 0x1cc2e884bd0976 0x6bc00386c7008e 0x220c05c81450bb2 0x7e42df82510b46))))) (q (q (q (q (w 0x147428d82d8835f 0x6be0fe81ae83f3 0x19ca0fec51710e9 0x174a109c0470f2e) (w 0x7f424b85d10502 0x8c406d867710ee 0x5142ec81e103ce 0x16b412785bf0ce2)) (q (w 0x4742ea839b035e 0x94644181150af2 0x6a40d381531109 0x125e12187d886eb) (w 0xdd40a78131110a 0x155c2ea821304a2 0x1764441811b023a 0x93c2df8671028a))) (q (q (w 0x1242f081af0b5a 0x1d942ab42138bba 0x146c02380610ce6 0x4742ea86710a3a) (w 0x126440b81a484a3 0x4c410d88850486 0xca21bac375029e 0xad438e43338666)) (q (w 0x14042e882c90a7e 0x4742ea88770a06 0x3b42bc8633034e 0x6ac0b680db0cee) (w 0x7a410a81e7045e 0xdd4096812f03c2 0x1764441821304a2 0x93c2df8671028a)))) (q (q (q (w 0x1242f081af0b5a 0x51638384a68093 0x6ae0d481670d8d 0x10b20d7c44910b1) (w 0x9460b38213888a 0x8ca1bac06d0225 0x1ab2319c1650de2 0x51425246ad83c2)) (q (w 0xe641cd8588828b 0x1be609f81a8894b 0x7f2383c6770b85 0x145c41547338736) (w 0x147428b838a8e8b 0x1dce28784768ecb 0x1ca628e85110e51 0x16fc40bc24f0b59))) (q (q (w 0x20ae21e84729033 0x68c036814f0291 0x14443914877834a 0xe643af487d8a3a) (w 0x220639185788ebf 0x1402441c4a507a5 0x147440e44998932 0x1136164844c903b)) (q (w 0x2112443c14f034d 0x12cc421484582de 0x97412f83b89087 0x1a6e252869a8773) (w 0x123c0b784b307cd 0x211e423808f109e 0x1136280844d0a05 0x5bc444488b83d2))))))) (q (q (q (q (q (q (w 0x12d4199488d8346 0x50c0d34333891e 0x6d40d88130911f 0xb1432b83b29123) (w 0x21c2449c33d0f52 0x137c2d0487182ce 0x10f43cf86e2912b 0x140444985048f3f)) (q (w 0x1f2e1e287ca9127 0x14023bfc4ed0efd 0xf7a44bc4a1047e 0x10f428048998a1e) (w 0x227618f877e9137 0x13fa44fc31f0909 0xc3c13148a18942 0x15062a085d49147))) (q (q (w 0x16b4452c4bd0ba5 0x16ec1b0855e914f 0x229c1b085de9153 0x16b2453c563049e) (w 0x93c45388ab8962 0x1cc0308314849f 0x107614d841c862b 0x229e1ae83610ad1)) (q (w 0x229c2b8835f0c05 0x17c41b385668ae3 0x22be43685d0915b 0x17da458c2090ba1) (w 0x1dfa2b8c571115a 0xd40d145f78736 0x12f435485de806b 0x20642ea88ad8962)))) (q (q (q (w 0x197c127811d043a 0x21860358860849f 0x69a324c1710c91 0x5440d34035806a) (w 0x9743b648b382ae 0x97415a86268edb 0xd461368350916b 0x44a1fac51b07e9)) (q (w 0x5b442e48b78cee 0x14d245cc2310466 0x98a45dc54500a2 0x62429f48bd8946) (w 0x13ee19e84fa8a7f 0x18e2195c08f0655 0x7c20146738ce6 0x21a618088688807))) (q (q (w 0x2012331c5210cc5 0xa9c33848bf8786 0x1b3e1e286ce9183 0x1e7235cc3c50d71) (w 0x137c39f479d878e 0x9be1e2826e8e7f 0x10e231ec3c70c79 0xa643df4439878a)) (q (w 0x1dde1e587768f7f 0x1f3239ec3bf0e79 0x13ac21147cd8a56 0x13d627084f48847) (w 0x147a430c00310c1 0xf2c3c445218a42 0x230e1e183908f13 0xf52462c3c30711))))) (q (q (q (q (w 0xf1c40448c78776 0xf2e1e58798878f 0xd1a3adc4530eb5 0x14a41eb47998792) (w 0x87e273821e9013 0x147a0c9c4650325 0xeec1e943cd879a 0x230646086389193)) (q (w 0x18f23cec4df0f39 0xf0c3f4425384a6 0x1dde12b87768c7b 0x211a1dfc3bf0f99) (w 0x117c21147cd83b2 0x1fa6003885e8847 0x1cea290c4db0a41 0x9743e2473b878a))) (q (q (w 0x1a9603986a48f8b 0x1e823adc4dd0eb5 0xf240c947a18786 0xffc24683e88327) (w 0x211e01d82b48793 0x1cba42fc1b70ee5 0x39443a472f88aa 0xc35548cb8a2e)) (q (w 0x7c1fe884a919b 0x17bc179855a87fb 0x23460c1817a919f 0x694469c427007a) (w 0x234246ac0730e3a 0x113a01ac1a3006a 0x10e42e948d184ba 0x12dc25e85dd11af)))) (q (q (q (w 0x174446cc817049e 0x5042eb865f11aa 0x205c1768475006a 0x198a01ac21d10f6) (w 0x130c2ee48d58476 0x205c1278511096e 0xbb423a843d0bc2 0x12c42ef8407006a)) (q (w 0x1ffa01ac8170fca 0x1b042bc4095812a 0x10f42f08493012a 0x4dc0ff86950262) (w 0x12ec32f80c10a22 0x87443d86e710e2 0x12c42ef84b70bba 0x1cc4574095902e))) (q (q (w 0x2540d384c3808e 0x197c01a851d0a36 0x12ec2eb821d10f6 0x25640b84bd0ba6) (w 0x25404784c30225 0x12ec25e85d70ba6 0x21ec01a851d0a36 0x205c32f80c1043a)) (q (w 0x1cc21c85d0806b 0x5ec0c18694812b 0x2540d381a5026e 0x12f42eb85dd0ba6) (w 0x93c25d84b70962 0x197c003821d10f6 0x197a01ac035102e 0x147413687150226)))))) (q (q (q (q (q (w 0x174c0a085d7049e 0x4fc00480390c86 0xa9c40b81a5034e 0x197c10e887b006a) (w 0x1c743ed8208812b 0x60c04a85d08307 0x2401c803d0c86 0x69c0d28141027e)) (q (w 0x197c43d8035054e 0xd2a01ac817043a 0x9b430740958a3a 0x12ec0a344c38bde) (w 0x234420d4147825a 0x1f6e43685d28e2b 0xa2a394c7290aad 0x1ffe35287e5916a))) (q (q (w 0x14ba436c13102ce 0x12c440b48af807a 0x232e1cd88ca91a3 0x2246dc4390bb9) (w 0x69c0d2813f0072 0x178246ec08d054e 0xd0424884a30d82 0x144432e83dd07b6)) (q (w 0x237e15288c28d83 0x145c2e886c105ce 0x177418f87450baa 0x21b4360c817096e) (w 0x12ec2e9865f0342 0x21ec40b813f026e 0x23c2bc85d1043a 0xe4004808301d6)))) (q (q (q (w 0x10e42e88073034a 0x174c06d824f027e 0x197c10e887b097a 0x12ec2eb84b70bba) (w 0x1f1c102486d902e 0x12ec2eb840910da 0x23742ef824f0a22 0x21ec46880350bb6)) (q (w 0x1f1e40b865f043a 0x30400480390f1d 0x197c40b87c7018a 0x22c201cc21d10f6) (w 0x175c04a826504da 0x69c0d28141007a 0x3042e982a70012 0x93c04f80c50192))) (q (q (w 0x87443d865f102e 0x197c01c81130f8f 0x22c625d881690db 0x146c2eb84bd0fb5) (w 0x174417a88170a3a 0x197c10e887b0cf6 0x11c03085571162 0x21ec01c87c710da)) (q (w 0xd410e865f0bb6 0xe628e872c806b 0x10b4215803d02e9 0x45c46585788e5b) (w 0x174c25b85dd0cbe 0x19ea3e3c817097a 0x1f6e389803d0cce 0x1f6a3e3c7c70aad))))) (q (q (q (q (w 0x1f1a3edc71d00e6 0x2542e942f985f2 0x99433d8643013e 0xbd42e888410e26) (w 0x93c2ea811f0aae 0x19c17c82ed102e 0xc7c46147c78c6e 0x812465c51710db)) (q (w 0x70c096815303ba 0x4fc06281ab023e 0x232a468c2a70012 0x1c7433d82a501b6) (w 0x47c2ab82f50ba2 0x17742e988d10182 0x12dc25e87c70baa 0x18dc01a8817043a))) (q (q (w 0x197c17c82ed08ce 0x1f1e035800885f3 0x1146216886b08a1 0x70c08f83d70ba9) (w 0x1474288812d025e 0xbe42338035049e 0xe4c44e48cb8cbe 0x21241258502913b)) (q (w 0x4642f08579113a 0xf5c29385d50926 0x175c2ee85df0ba6 0x93c10e851d0a22) (w 0x12ec32f82f9006a 0x205c25e84b1096e 0x169c2ef42f99196 0x12ec12785110bae)))) (q (q (q (w 0x812293c8170962 0x149a2d3c13f018a 0x14ba17cc2f90922 0x17c2293c003055e) (w 0x252424c601117e 0x190c2e9826d049e 0x1b4445885d7102e 0x176c31b81830ba2)) (q (w 0x205c32188b105f2 0x1e2c01e8666812b 0x18dc40b80950226 0x3ac1f98578812b) (w 0xec18180090baa 0x18dc1048841054a 0x25406d82f90bb6 0xb6c25e81828da3))) (q (q (w 0xbe42ed88b1102e 0x174a368c6d10c6e 0x3ac2bc84bd0d82 0x1c4c004808f0106) (w 0x4c440b85d10da2 0xbe42ed81b50362 0x25406d80350c6e 0x93e127863c812b)) (q (w 0x93c360c4b70bb9 0x175a127c5d304da 0x25604a88b111b2 0x1742368c25f0511) (w 0x25403984bd049e 0x18dc45885d7102e 0x44c10e86aa812b 0x31431b806d0006))))))))) (q (q (q (q (q (q (q (q (w 0x1782127c817012a 0x1e7c2ea81fd0732 0x93c06d80ff0232 0x12f408985dd0ba6) (w 0x4fc06286c7096e 0x4c404a800300da 0x8742ed81b1036a 0xbe431b8035102e)) (q (w 0x21c07b40358cbe 0x59e0b381a2812b 0x10aa022c2cb0089 0x8c20fec47505ba) (w 0xd7440e424f810e 0x65e0cb82048597 0x141217cc3a10cc5 0x5143f346378892))) (q (q (w 0xd8401c465f8892 0x106020818e8073 0x4c2355c00501ed 0x1b641754817839e) (w 0xec07b46d980e2 0x22fa40ec84f0466 0x22a42d8489d814a 0x147628e834c9153)) (q (w 0x106620c829b0fe5 0x11fa3f9c3dd0fd5 0x90440b48b182de 0x8b2465c2350466) (w 0x1662468c23d039e 0xd8445f48d98552 0x222e097888a91bb 0x113443f8801094d)))) (q (q (q (w 0x200607888d0894f 0x21fa468c23f0f91 0x10b2253c4a70312 0x2222470c4510312) (w 0xf6426c47158e2a 0x8fc11844fb89f6 0x2396026825291c7 0x88a473c165109d)) (q (w 0x117c3034223806a 0xf8c3c048e988c6 0x108e1f184228f03 0x150a351c4e70d45) (w 0x4d437048eb8552 0xd7c45f46e184aa 0x5f402048ed814a 0x139c27185c68083))) (q (q (w 0x2b4050856682fb 0x15de06f85768acf 0x159c2af80a30b61 0x159e02588548abf) (w 0x7d22d8c30708ed 0xd411048ef815a 0x84e0b582128443 0x23c62a084a10d09)) (q (w 0x147a0dfc31f037d 0xaa430348f3806a 0x23d616b82d504da 0x4c247bc6210bb5) (w 0x94a47cc215042e 0x74411848fb808e 0x23fe077800891fb 0x2406038813f034d))))) (q (q (q (q (w 0x240e21f82ad0861 0x19ea482c2a90841 0x103c415490781b6 0x212e00b884a9213) (w 0x17ca485c4e711e5 0x104c26c490d88b6 0xd4351490f842e 0x2446231851e8d47)) (q (w 0x140a489c49f0d99 0x10f423a49158936 0x24661d58504922f 0xcca48dc55f0b25) (w 0x11da199c48f011e 0x624218491d8606 0x112c3e9491f82fe 0x228a225c47508ee))) (q (q (w 0x79c28047d38616 0x13ac47948a383d2 0x2486187870289d7 0xc3e206830f08ed) (w 0x98a3d5c9210f55 0xdc1594921882a 0x1afe35f87ea9247 0x181a492c2dd07bd)) (q (w 0x178231dc63b0d2e 0x14cc0e646978a9e 0x8f41208130839b 0x1f060b687c08a67) (w 0x16c2493c09f117d 0x60412645b1881e 0x69a494c231046a 0x124c241492b80e2)))) (q (q (q (w 0x20604081cc8907 0x1bca0e6c071111d 0x136c309488f80d6 0x4cc31744dd89ba) (w 0xbbe1ad82ee925b 0x17aa1adc0710351 0x179a497c45d08a6 0x11da498c46508c6)) (q (w 0x24ce18384130376 0x1572386c70d0ac5 0x15761a1855f014a 0x24d62c785470b59) (w 0x24de27284e90c25 0x1ea413184470a09 0xae402988ba9273 0xe3442a8323065a))) (q (q (w 0xf541e9828f0716 0xcb627280df0736 0x232245dc7670b0d 0x99431e493b8736) (w 0x24fe27485fc927b 0x18da4a0c4e90bd1 0x13c2ab49438486 0xe642d0404f8ba2)) (q (w 0x251e06f8582928b 0x163a2a5c52d0a95 0x92431b49498ff2 0xf5415c838c8c6f) (w 0x3c447f42b9872e 0x25361ae854e9297 0x238a355c0030d55 0x16c24a7c131102e)))))) (q (q (q (q (q (w 0x13a430b41bb8376 0x71c44f45b189be 0xe5c1ca8544913f 0x254e21e859a92a3) (w 0x2556239818b1111 0x15e24abc3990c2d 0x21ec28f49598ca6 0x256e285848490f7)) (q (w 0x102a4aec39b0af1 0x139c2df495f888e 0x258e15286b692c3 0x55c4b2c17f0261) (w 0x138e271861692cf 0x15461ae826d0aa1 0x181a4b4c4e90c29 0x13b42c6496b89d2))) (q (q (w 0x139c270861c92db 0x173c26d85ca89c3 0x13b42e544db89c2 0x13b42d544e189ca) (w 0x15941b385ec92df 0x214e27488528acb 0xbcc2ac83670aa5 0xf561e983d50aca)) (q (w 0x154e2b983670c3d 0xf5c1e98399119d 0xf541cc85528acb 0x1a6c33143d58aca) (w 0x1cb621e872c8aa7 0x1872467c6d50a4d 0x155226ec4dd09c6 0x42c083804b01d2)))) (q (q (q (w 0x12a619e84a889c7 0x147a2aac1730865 0x9fc316497191d2 0x25ce0f281dc84ff) (w 0x10ca4bac40f1111 0xd7c2e04977903a 0xe8c33149798ac2 0x211e160884692f7)) (q (w 0x23da022c18d0089 0x7bc2ae418d8322 0x89601a82248abb 0x222a39fc0350e7d) (w 0xf143ca488b83ce 0x17de1dd85f68f2b 0x197a127c089049d 0x13940df465f825e))) (q (q (w 0x227e272889e837f 0x23d2263c529098d 0xeec40243c38786 0xcb61dd832c900b) (w 0xdb212bc25711dd 0xf14429436d806a 0x97416282e48777 0x1414280833d0766)) (q (w 0x11e62038478878b 0xbe2429c4bb0b49 0x51c102423b8476 0x154c302414783c6) (w 0x147a300c6030c02 0x62c22844e189c2 0x23be09b866a88a3 0x170a47ac1d50011))))) (q (q (q (q (w 0x17aa2e0c5c106ba 0x17ae311860908c2 0x182630b87010c1d 0x184e309845b0c15) (w 0x185e30b845b0c1d 0x1a52311c90d0be9 0x11842f247158e2a 0x182430e48f78bf6)) (q (w 0x149e03585268c13 0x2436302835d0bf1 0x171e2e3845b0b89 0x16062bf845b0b01) (w 0x10c44bec19f05cd 0x25c64b885a292ff 0x17ea4c0c45d0bcd 0x17322ffc5ff08aa))) (q (q (w 0x81c37a45c18b82 0x18d631a85568b9b 0x15342ee46f58bb6 0x15362eb85db0bc2) (w 0x220a4c1c2410459 0x62434f498581e2 0x1ac0d2843105ce 0x15320c4c171055e)) (q (w 0x2292218c4b7115a 0x20142e9454d86ba 0x64a34fc09f0192 0x44c03185d105e2) (w 0x1bd42eb84090d3e 0x12f42e985a304b2 0x22b412c86770bba 0x90c4a74193896e)))) (q (q (q (w 0x27c40242f18466 0xbc234fc4bd0ba6 0x1ac447852f0076 0x28c1a886f58ba2) (w 0x175c0b6866f0b1e 0x173410249878ba6 0x238c44245cd826e 0x1ccc2bc4885846a)) (q (w 0x221406d80ef1313 0x240ea85cd1317 0x12f42e9869f130e 0x1bd22e6c5d70ac6) (w 0x174c004835102da 0x175c04f80bf0166 0xbc40788880817f 0x18d21a8c16d026e))) (q (q (w 0x5b41a881a900b6 0x174c09b898a86a3 0x240ea84bd040a 0x173402480bf06a2) (w 0x64c25b85dd115a 0x176c01a85bf0862 0x64e27485d8817f 0x177427286290bad)) (q (w 0x5a44a74351896e 0x2fc1a8416985e2 0x15fc196860a817f 0x23d411842f18b2e) (w 0x5bc0ea8234865b 0x10c646f852e86a3 0x16fa2e6c4b7126d 0x14e405744ed89da))))))) (q (q (q (q (q (q (w 0x215408386650016 0x2be2bd85930572 0xae62ec87630ba1 0x16205fc0bf0bb5) (w 0x151429b82ef05ee 0x2c05385350002 0x2e47d84308003 0x190a02cc0bf0bbd)) (q (w 0xa4c14440bf80ce 0xbde060867a85df 0x10c603489270225 0x10c42e8871b0f31) (w 0x174c1ae85d3063e 0x1daa218c4b70bba 0x18f413288cf0f86 0xf4c1768393128a))) (q (q (w 0xd7421c85911012 0x10c42cb85930b3a 0x12f402c84b707d2 0x15e406f87328863) (w 0x188a29bc5dd0ba6 0x9ac4a8453990ea 0x29c31e83d30a6a 0x174c1ae88bf0156)) (q (w 0x11f2314c5d70bba 0x18f405580a704d6 0x9c314426b917e 0x1762218c431096e) (w 0x9d2314c5d708b6 0x16c4184275807a 0x10c625e843080b7 0x194a0a3c6b3028d)))) (q (q (q (w 0x22b419688810e4e 0x12540e54635843a 0x1ec2408485051a 0x241f1831f068e) (w 0x255c2fc861d0c1e 0x20242a78395072e 0x10c431a407b87a6 0xd461a880088397)) (q (w 0x1ec1ae86230a3d 0x10c601a85be80f7 0x164224ac1cb12e2 0xc6a2fcc43904d6) (w 0xd2c1a48273051a 0xfa436a811284e7 0x22fc139860a8637 0xd263ee872c84e7))) (q (q (w 0xbc22c2c61d0b0a 0x18f42fc84c30692 0x9c18d87ef0b0a 0x9cc04f835d07d2) (w 0xe541cd839705da 0x153c1e988090726 0x174c1ae85a3004e 0x72c2188495097a)) (q (w 0x1c042ce42f180b2 0x4129431b8b32 0xe5413585cb0003 0x9c18d83d3072e) (w 0x42e242538322 0x27c33682530b2e 0x20241ca839704e6 0xd740c8802707a6))))) (q (q (q (q (w 0x72c21884bd0ba6 0x149c2b2400185e2 0x16c25e85d306ba 0xbc400081710dae) (w 0x98a000c05907d2 0x12dc000405b8ed2 0x1b8c347864e8003 0xf4c404839305da)) (q (w 0x1b5c0c0865e84a7 0x118c2eb426b8e5a 0x72c2d1887b04e7 0x97416182e485e3) (w 0x147a18dc76b05c6 0x2a1a4c1cb0862 0xbdc2cc800b81d2 0xbc422d84610bd2))) (q (q (w 0xc7c00080090b8e 0x165a24ac1cb0ba6 0x11742f382f70016 0x2418f84950c0e) (w 0x41a485c70c26 0xd260e585d305e2 0x12561ae87270b9d 0xc7c1e9800b1289)) (q (w 0x2423085d105ee 0x10c428f849506ba 0x72c2e9800105e2 0x1c9c30e40018bae) (w 0x62e9835d0002 0x6d409b81fd034d 0x1e7c3e181310566 0x2005c43d0856)))) (q (q (q (w 0x174c1ae834904a6 0x153c2e7400180b2 0x98417e805a8397 0x12dc25e800083fb) (w 0x6d409b81a28003 0xbc627285dc84a7 0x600082f7896e 0xd2636b81810e59)) (q (w 0x17621e9c8230659 0x20da24ac5d70ef6 0x1c6c2e844c383ca 0x16164c086068acb) (w 0x163a2cec0ef1105 0x261400045378a6e 0x3cc07785368bcf 0x87426e807b0012))) (q (q (w 0x40f785e7097a 0x153c304407b8a9a 0x1ee2a6807b0862 0x2226ec31f0ebd) (w 0x1aa41f486d30b3a 0x1ee000807b097a 0x36c2ee84dd0bc1 0x403d85d309b6)) (q (w 0x12f429b407b897a 0x147c391858089b7 0x2407a80f109b6 0x1b4c00444dd8002) (w 0x14dc49b84dc8a6f 0x147a26ec3e90002 0x12f429c454f89b6 0x153c30985810736)))))) (q (q (q (q (q (w 0x1b5c11483c48a73 0x14e21e2c3e9087a 0x3cc07783c5126e 0x36c02c83cf09ba) (w 0xe2a26ec07b0002 0x2bc1cd810700fe 0x136c25e857b0b26 0x2407a80f100ff)) (q (w 0xd7400080db03de 0x13741b2836306ce 0x3cc077807e815f 0x406d81ef015e) (w 0xd941b1836706ba 0x3bc1e2407f89ba 0x1fa057c3e90a6e 0x1641e780af126e))) (q (q (w 0xc6a03fc07b0002 0x1382057c34704ca 0x17a21a3c07f0862 0xd8e2c2845b08c2) (w 0xd962cb845b0b31 0xd8c18f8631015d 0x15342e983470c26 0x1caa057c4bd00b2)) (q (w 0x12f42e9800b06ba 0x10f413586d310b2 0x1ec1f48001015e 0x14ba000c07f00b2) (w 0x1772005c03b0066 0x17642eb85bf0846 0x625b80008067 0x174203dc2dd0565)))) (q (q (q (w 0x1fe2ee85d90556 0x1b22057c0651061 0x7f415a42ab854a 0xf1600085de868f) (w 0x1b1a1e7c7b70a05 0x8d2211c13f00e2 0xdbc02d443182da 0x136e181837106d2)) (q (w 0xd4a26ec2ad06a5 0x137432a82e5087e 0x246a270c70906de 0x9dc32b45378aba) (w 0x33606681128a73 0x20d22a6c4ad0e8d 0x1eec11a454f82da 0x15ee03781128abb))) (q (q (w 0x238436d4585818e 0x52c28f459382de 0x167638685ac8a3f 0x1842158c2c10561) (w 0x1d722f3c92f08ae 0x6dc2ab45f98296 0x182e063885c8c13 0xec612e825f0761)) (q (w 0x1762308c14b0d5d 0x1d82309c5d108ba 0x11842eb461d858a 0x179c2f446318ba2) (w 0x52c47945e7925e 0x148e29185da8bd3 0xe2a31ac1950b59 0x1a0c2ed438b8296))))) (q (q (q (q (w 0x41e0a581068c87 0x1fc232ac43d0f65 0x14ac2ed466d84ba 0xdbe1b786568a57) (w 0x163a33ec67d0bc1 0x4ac4ba426f84de 0x1a3e3e088068d07 0x155a1eac14b07a9)) (q (w 0x52c1c4469f8c22 0x1f0447f868e8713 0x148e29185e08d1f 0x19e2354c16d0011) (w 0x15b2164c2c90582 0x104c23846af89d2 0x42e0a5810a8d67 0xe321ebc14b07ad))) (q (q (w 0x52c1a5438d8296 0xd360a5834c8697 0xb521c8c14b0721 0x52c16b42d58296) (w 0xb4e0a582d285af 0x1c4216cc14b05b1 0x52c29046c78296 0x1b260a5890a8a43)) (q (w 0x1dfa007c14b001d 0x52c3ad46f58296 0x1c060a587008e23 0x13aa391c14b1011) (w 0x52c39a44eb8296 0x1c5e0a587168e4f 0x2442340c14b0d01 0x52c271472b8296)))) (q (q (q (w 0x60a5800089c7 0x16215cc14b0571 0x52c1e240598296 0xf1600a86f88297) (w 0x1e1237cc0db0721 0xc0c23a87470586 0x1cd620587468e67 0x162a3adc511076d)) (q (w 0x15e229bc55f0a6e 0x2941a5455f8232 0x1d76132834a8b17 0xb623afc5370215) (w 0x12ac2ee476184da 0x143415282d28ec7 0x1dfe136834c8ef7 0x15fc2cb80dd0b89))) (q (q (w 0x5c0a440dd8ad6 0x9b42c54017834a 0x1e66136834a8293 0x6923dbc83d09b1) (w 0x17d23e0c1a31096 0x15da1e1c2a90786 0xe222bbc1070c96 0x5bc4bb47dd854a)) (q (w 0x1fc6184895e8fdf 0x1b1a403c0470215 0xbb446346c7854a 0xcbc03e847c9013) (w 0xcbe224885080fb 0x2223ec4590a3d 0x3d441348238162 0x115e22b851e904f)))))))) (q (q (q (q (q (q (q (w 0x147a418c1870a05 0xafc03d4837926e 0x36c076898880f7 0x4062867b107b) (w 0x16fc25e85d30a22 0x12c42ef84bb006a 0xa943a181c29097 0x8ac2d388c302a6)) (q (w 0x4fc1ad81a702ca 0x47c33d80db0cee 0x16fc25e85d30a2e 0x6a2428c073006a) (w 0x80c062878b115e 0x158a43ac0730976 0x21d4428487b86c2 0x174c18f884b0baa))) (q (q (w 0x236c2e8484b897a 0x806100882690a3 0x209e37388450cde 0xd842ea811d0ac5) (w 0x175c425885106ba 0x12c425d85dd0bbe 0x168c25e85d3096e 0x145c08282b890a3)) (q (w 0x1472082c34d059e 0x36c15c487584da 0x27c440c5170226 0x11c16c48838b1e) (w 0xb3c28d8883119f 0x9b420f82a9020a 0xbb41ef487590ea 0x47443d488385a6)))) (q (q (q (w 0x1b9432285df0ba6 0x177a43dc16f0866 0x158c1b088db8962 0x21ec338811d11bf) (w 0x21ec33884bd0ba6 0x21ee15485d9054a 0x30406282010011 0x17439486688403)) (q (w 0x12c42ef8001000a 0x144425d8113115a 0x4fc317405d8402 0x17541af887c8403) (w 0x3ee07d86ab023e 0x158c08d84b70c71 0x1e5c2ab40fb81f6 0x1e5e1ad87c68e53))) (q (q (w 0x1f1e0ea80870469 0xd3238dc4bb0e35 0xbd42ab48f3863e 0x23bc12981b30bb6) (w 0xb5c15485d902de 0xd42df851b05b2 0x4120d9c63904b2 0x1c6c0d980470c5e)) (q (w 0x17742e9831f0b1e 0x18e412c8137096e 0x1a9a082c0350b7e 0xb5e28e81b384ca) (w 0x177c16cc8dd0ac5 0x81425880b30a3b 0x1a9c038800903aa 0x177408285d102da))))) (q (q (q (q (w 0x96409b84b70ba6 0x2ce01a85bf0c72 0x240ea87c70409 0x96409b835b111e) (w 0x1c6e01a85bf0c72 0x754102809f0165 0x4dc35380710012 0x174438d816d0c72)) (q (w 0x96401a85bf020a 0x27c1a640b384ca 0x1c400481d5040a 0x18e425b85dd063e) (w 0xd42df825902da 0xf8c3fe820491df 0x12ec14585d7003a 0x2cc47788b50d4e))) (q (q (w 0x1c6c0b6816f0bb2 0x145c18f81050ba2 0x96409b84b70bba 0x174c01a85bf0c72) (w 0x4c2059c639097a 0x16fc40080f11306 0x234411740f1806a 0xbe2082c0350b7e)) (q (w 0x178411785df046e 0x3c408284b10af2 0x2292078c0350b7e 0xf8c242871b863e) (w 0x145c01d84330bb2 0x71425d83e90bae 0x16fc0b685dd01e2 0x18e40598259006a)))) (q (q (q (w 0x192413785d88ffb 0x17842bc885b0316 0x1ff40b488cb07a6 0x177407888170006) (w 0x2cc31c825902da 0x18e425b80350b7e 0x9be18f887482d3 0x12f442285d30bb2)) (q (w 0x5042eb83d387d2 0x18e412c80350b7e 0x5062ee8169059e 0x176413784bb0bad) (w 0xd42df80150c5e 0x19262ee863904b2 0x175c13783510bb1 0x192400480870976))) (q (q (w 0x17740a084bd0ba6 0x96401a85bf096e 0x502324c1690c72 0x192431c8205096e) (w 0x75c1e985dc8283 0x16fc25d85d70282 0xb3c31c8259006a 0xa941c7414182d2)) (q (w 0x740ae82eb0976 0x145c09f835b00e2 0x17740a085d10a36 0x96431c84b70bb2) (w 0x175c155852e82d3 0x146c28b819f0976 0x5740a085d10c72 0x130438a41d784b2)))))) (q (q (q (q (q (w 0x16fc0b280b311b6 0x18e412c84bb006a 0xaac21b85da8557 0x75c25d85d707c6) (w 0x18e428d851702ba 0x22142f085d90bba 0x96405980350b7e 0x2442e80870f8e)) (q (w 0xd42df84b702d2 0x22043c639097a 0x21c0b787c7078a 0x18e412c80350b7e) (w 0x5b40358666810f 0x96401a85bf010e 0x21e0a085d10c72 0x12dc2ee81ff01e1))) (q (q (w 0x1ac0d486390166 0xd42df816d0ba2 0xd6a078c14104b2 0x5a60ea800903fe) (w 0x8dc0ebc2f90af1 0x4fc00485e101de 0x8140828235045e 0x5042e880b302d2)) (q (w 0x12dc2ee84b10bbe 0x16fc12c808701e2 0xfd20b4c639006a 0x81409981a10366) (w 0x5942ec881707c6 0x12dc2ee816902de 0x21c25d85d701e2 0x16fc05981410ba2)))) (q (q (q (w 0x21e31c8259006a 0xd84059c3c70b1d 0x1242b184b10bbe 0x177404384bd0ba6) (w 0x1762024c639096e 0x16fc18f8875108a 0x1772043c5d1006a 0x5bc41a40f191ba)) (q (w 0x175c04387ff0283 0xd0c02480350b7e 0xc7c16b41698ce2 0x17541d0855e8367) (w 0xfac256816883ff 0x12ac00380050bba 0x19c402480f3104a 0x210a0b4c0350b7e))) (q (q (w 0x177c1a1851106aa 0x16741b080f104b3 0x20942b181690bbe 0x16fc02480f30ce2) (w 0xe640ff40f1806a 0x2c408880f082d3 0x12406080890116 0xc7c1c4408b813e)) (q (w 0x176415485170163 0x7fe0ae842481e3 0xaae25580390bbd 0x3c42ee84b30bae) (w 0x2dc2b1809f02d2 0x2400e86a50ba2 0x3c633880490116 0x2dc2b1809f0555))))) (q (q (q (q (w 0x2400e86a50ba2 0x175c33880490116 0x2c42ee42ab8966 0x174415485170556) (w 0x22c004801d0d4a 0xb5e2ec86710092 0x4c4442823f1061 0x175c31984051166)) (q (w 0x19c42ee83eb04de 0xd42df85d91182 0x178416b83930556 0x19c435285d101e2) (w 0x434004801b003a 0x4c2078c08b0092 0x74c155c6f30c66 0xd42df816d046a))) (q (q (w 0x230433880f10fd2 0xd42df810d0116 0x5b415540f18092 0x1eec0e981308557) (w 0x20cc41286330de6 0x230408680f102de 0x12401a85bf0ce2 0x3c625b808b8116)) (q (w 0x12404580b911bd 0x3c42ee809f117e 0x3c628d82d48117 0x176c2ea853b1131) (w 0x98407882f505e6 0x44c01b82b304ba 0x130404583430092 0x145c37c82a5059e)))) (q (q (q (w 0x237216bc2a5063e 0xbd62b185ad014a 0xd6421c85d70976 0xbcc2ea83df023a) (w 0x3c602480f105da 0x17541ef83590c79 0xb4617682d105e6 0xffc412810f0c5d)) (q (w 0x121425d81c50ce2 0x11ec28b83e107d2 0x12ec21c85d685f3 0x16fc219816f0ce2) (w 0xd42df82f9006a 0x158c1b0831f0092 0xaa42ec8049023a 0x175216bc2d701e2))) (q (q (w 0xd0c02482d70a92 0x15e2078c0f105a2 0x45c2ea88a71276 0x124288811f0236) (w 0x21c00188b68237 0xd42df85d707d2 0xb3c23d808b0092 0xb5e0a188b685a3)) (q (w 0xc7c04588810091 0x168c16882d70c5e 0x155c0788047009e 0xd42df82cf0236) (w 0x1a92078c08b0092 0x1cc16b82830c5e 0x212c25f411b8cde 0x19dc08d847b0686))))))) (q (q (q (q (q (q (w 0x16fc024808b0cf6 0x1a0216bc4c1006a 0x1ebc49242f982d2 0x81c0cb43558856) (w 0x176c0c684090992 0x5744948355087a 0xcb41b08235028e 0x1a42b181d50c7e)) (q (w 0x464023866900de 0x14440898739023e 0x22c01a85bf0a36 0x168c02485d10982) (w 0x19c425d85d70dce 0x10cc1528390832f 0x10f42ed83cf0452 0x36c01a85bf0a2e))) (q (q (w 0x1bb4114887e86ab 0xd42df8355085a 0x18ac10243558982 0x13241e78207044e) (w 0xd1c3a1438f8812 0x22d41f1838f0bb6 0x146c28883550bb2 0x175c37384c1063e)) (q (w 0x19a407a86710976 0x158c1b0808b01e6 0xb5c0cb8677023a 0x174401a85bf08f6) (w 0x17821a3c04901e2 0x65c06d834705f2 0xb5c23d80490a2e 0x15e20cbc0f10ba2)))) (q (q (q (w 0x44c06d80ed0e8a 0x22c01a85bf00de 0x12ec0a542f98092 0x19c40cb85d505f2) (w 0x130407885d105ae 0x19c2078c31f0a22 0x20f42df41978962 0xb5e2ea8049006a)) (q (w 0xfa41688067010d 0x174423d80490bae 0xb5c33d84ad010f 0x177c0458049032e) (w 0x7c35342d181e2 0x22c33781b285af 0x12403980350b7e 0x13cc38481c28367))) (q (q (w 0x21ac36d86f30dde 0x2940d9816f085a 0x4742b184b10b5a 0x12b41f4808700e6) (w 0x11ec01a85bf023e 0x3c42ef82d10092 0x140c0b485e0810f 0xc9c04e80928367)) (q (w 0x177c04381968127 0x3ec34f408781e2 0x144407685790736 0x44c02480350b7e) (w 0x16fc024808b116e 0x21c3b1409d806a 0x3ee25985d681e3 0x158c2d680a50072))))) (q (q (q (q (w 0x12dc2ef8049023a 0x230408787fa8073 0x16fc338816f013a 0x12dc04ec049006a) (w 0x1ca20cbc0390baa 0x124168c04700c2 0x22c02481130ce2 0x65c2ec80390baa)) (q (w 0x65e04385dd01e2 0x16fc076887d0af1 0x12dc0cb8049006a 0x177c01c85d506ba) (w 0x3c604385dd01e2 0x1d920cbc35d10f9 0xc6419483350366 0x158c2ce836104b2))) (q (q (w 0x177c0cb85d5023a 0xd6c114822b0956 0x36c1a186a7003e 0x177408780f501e6) (w 0x19c40768579010e 0x12433b80f10ba2 0x191a0cbc0350b7e 0x12ac2ed85df0b3a)) (q (w 0x175408e83030ac6 0x82442082a507e6 0x175c0cb862f003e 0x36c28886710236) (w 0x3c42e8810f0cee 0x15e404580870bba 0x12401a85bf01da 0x46e04385dd096e)))) (q (q (q (w 0x19ec0cbc4b70ce1 0x177407885d10236 0x21e0458049010e 0x24a408e83a50125) (w 0x75408081470baa 0x1bc334832d0296 0x16fc28882cf00d2 0x12dc0438343006a)) (q (w 0x22c08984bb0962 0x24e02488510322 0x1742ea887b0c79 0x159413781f90bb2) (w 0x175c02380930ba2 0x12dc2ee84bb0226 0xd0c02480350b7e 0x13f4126405d8116))) (q (q (w 0x40415986790d3a 0x1fa4004883303a2 0x143dd40938592 0x21c41288330126) (w 0x12433d80350b7e 0x24e02e86710116 0x24c078c5f90bb1 0xe4c28b85dd063e)) (q (w 0x19c433d85d1010e 0x24e045804900ba 0x177c01c82cb0ba9 0x19ec2e880870726) (w 0x22c024805d0ce2 0x17604984ab0126 0x210425580390ba1 0xe6024808707b6)))))) (q (q (q (q (q (w 0x4c43f38077062d 0x17440e982271082 0xecc04e81050936 0xe42ea83b50cda) (w 0x18bc37981a5003e 0xa9c0b782c9096e 0x3b433b80f3010e 0xd42df804900ba)) (q (w 0xeec2e84039832e 0x21c1c9801f0d4a 0x17433b80f501b6 0x19c401c85d90092) (w 0x22e01a85bf096e 0x21c049c3930775 0xe42ec805d01b6 0x8a444983b4813b))) (q (q (w 0xd6c0d383db0a7e 0x3d42e888b505ce 0xe442380ed0cee 0x3cc4608671010e) (w 0x12401a85bf096e 0xe604e808b00ba 0x36c01c86810bb9 0x145c043839300ba)) (q (w 0x1761ed82e88073 0x21e140810f05d1 0x164c37987d50385 0x19c415a816f0db6) (w 0xc0c25e864505d6 0xa0402e808705f6 0x16fc33b80f50ba2 0x43c01c85d3006a)))) (q (q (q (w 0xae2043c049023e 0x191418c8671108a 0x145c1ee8357097a 0x19dc06380f501b6) (w 0xe42e980350b7e 0x22e04382cf0092 0x5a42f086fd0df5 0x176415483e30776)) (q (w 0x21142ee85d706d2 0x191425a84b907be 0x3d406d851b0a2e 0xd42df8087059e) (w 0x174c04587490ce2 0xd5a045c0490072 0x22c25a83d90656 0x174c33b84bd018e))) (q (q (w 0xd42df80490072 0x69c0aa88828117 0x99408f811d0a36 0x7c31785d90552) (w 0x12f4338810f0116 0x12401c85d30cee 0x24c04380350b7e 0x22c00f862f0bb2)) (q (w 0x43c04384bd0ce2 0x19dc06d80390ba6 0x21e01a85bf0092 0x1ec2045c0391149) (w 0x1cbc1dc85db09fa 0xf641ab82650512 0x1b425785df0232 0xf8c08988c10122))))) (q (q (w 0x182c33d88450bb2 0x19c402480870fd2 0xd42df86450116 0x12e42eb84b50bba) (w 0xf7a04ec0390ba6 0x40625c835705de 0xf8c28d851710ad 0x206a082c5d70bba)) (q (w 0x40408285e102d2 0x177425c8237013a 0x24403684af0bbe 0x21142ec82a91182) (w 0x44c33986450cf6 0x19c425a87e90c16 0x16fc01c85d3010e 0x2760458049006a))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,74961887142613322904313953),(5,8486466158036507517062),(7,98531217830747915955060808),(9,569517707961641409315949715604),(11,69519950035413760916914343),(25,8929278100444548005935),(26,516155),(28,712767),(31,797222905616375946),(32,321265438430319699119964784956359499186314),(34,130302598029450),(36,1294399),(39,113259361722383),(44,74962256289190918019350625),(45,76473708761179823500034248),(46,1013431426086387854),(61,114912589373578),(62,28110329535413350150782982),(63,73148646090720161970315306),(64,34456525915544701768908806),(67,15100764223),(69,1499199),(73,121503216164890),(74,711654513434615946),(76,65289853400927223210492040),(78,123707743166527),(87,1085481321395208337),(88,549502382632525898),(89,711631968949428249),(90,7933045819780329840787),(95,7932924206644854997131),(102,64684246680382504472526987),(106,14362239059),(107,8264623273616945160218),(110,69520097528291110731694167),(120,1053909389188677711),(125,1990758),(131,34086941048854),(132,34086941048846),(133,34086941016078),(160,71032878246906568029356166),(162,9150688575525389566132),(163,467997858884264306003884032134),(164,3800425643785434095641),(165,9150620989088540393569),(179,1058442681200779430),(190,128655343706227),(193,596756620066319953411897024646),(195,1103514961828012178),(196,9298240006266692165771),(198,131951059410991),(201,1917051),(202,33249260347934903160397866),(204,131953275027600),(205,33249260347934903093248014),(213,6862977020473640075402),(214,4058752127208773836847),(215,9335169526511208620205),(221,1085494517682217105),(223,522480784532529207),(224,123709286916303),(229,1135009367189028922),(230,1040445325188653191),(235,702630269467648060),(248,1058442130840871051),(253,101716571013289),(254,76473708761179823164465352),(255,6309335972843526832207),(256,8670811988390866698375),(260,932356186829086879),(265,1139539913509134509),(271,284759458443721495151372623899),(272,549472143847866394),(273,549472143847800858),(274,549471593488007194),(285,563016481592795165),(295,103366643605651),(296,1139539913509036205),(297,1085468127255675049),(299,391843957598109727),(301,33853944816845430664527916),(307,26297235985448724523532298),(309,626472622208528154501192302766),(313,15435948079),(314,114363102224523),(319,8523373161384681005198),(341,6899893027717902352523),(344,128657693196491),(348,1053955570690310170),(360,52896371316829043127083071),(361,495439944778072134),(362,495439944778072078),(363,8634008563437687357575),(364,684613671532027926),(370,9150670557827942711496),(376,1982587),(378,819738703186255959),(379,1499259),(391,1085494517279621265),(394,72543260834744847966658703),(397,74962293200719307437891782),(400,123709622419609),(402,1085491219147604166),(405,133055739748507),(406,6936818045460759527558),(407,1139543210836074669),(408,119311374639250),(409,9003105606939358675099),(420,76473450479738993235148974),(421,48384350666774),(422,47834259308566),(424,71031291808897980798419078),(425,123709622509772),(429,932341341542989959),(433,128658297176175),(434,1053968767246000158),(438,517946396499173398),(439,1139534415615697111),(441,136903762043084),(442,788217356300238983),(445,136903761952921),(449,14832836817),(452,67076383981642),(453,67076383981594),(454,67076383916058),(456,67075712827418),(472,138553499295945),(475,391847254522282009),(476,138553297805468),(477,58830046748698),(478,576514084456497177),(479,62128917282895),(480,436879402505281550),(481,579425459515887713322801913870),(484,15235178663),(485,391847254522273806),(486,4722915982502626050079),(490,76171477148607293730848865),(491,70375254458448),(498,1094504467595583658),(505,436889850013261850),(509,8892380109248801398926),(510,128106460790951),(512,133056142303399),(513,109413622153383),(517,1121528814205984976),(524,8855486620551492485288),(526,1117024664621293736),(529,70729798237272470224715911),(530,4501501008774590750762),(536,842270998598467723),(540,517970587902730319),(545,1139539913509298381),(549,9187564032779745624237),(550,9335151511563211866284),(552,76171182140359338062487722),(555,576527830096666686),(572,1085497266528452713),(574,576527830096527407),(575,846779546095444138),(577,4612235524110098817074),(586,8634112121488360235090),(587,76473487157030168680571050),(588,1139547611231781052),(594,138548934877277),(595,626472622208523650349258932401),(596,1135041812513923252),(609,139102986346675),(611,544999333096521784),(621,76473450457220447221768399),(622,8670983143871089336523),(624,614091105937163543278098448591),(625,6862837347854309384214),(629,70376127029307),(630,1523835),(633,136904298930380),(634,576529479028400157),(637,75264561540101164989128888),(647,132506252378321),(650,1094477526070542490),(652,1139540462661107912),(654,1116976278189826070),(655,70376932360254),(656,563016481593212990),(657,16913399937),(659,8671005660219421614219),(661,16107184225),(662,213856219643910),(663,8486466158039661658246),(664,3187015),(665,103916399558813),(666,224851335921670),(667,963870386419859479),(668,9335065932723656450247),(670,846779546095444141),(671,130307833077937),(672,16913268865),(673,50582501416991),(674,224306009833544),(675,47832447049754),(676,963857739552661584),(677,200662080110598),(678,9187442433390716469448),(679,69520134529876093897367686),(680,36573806509518714615291935),(681,76170591479696929353261116),(682,1058470170803527819),(686,73146985798218124566413458),(687,15100796956),(690,126458200178759),(691,279249017500835857),(696,1117015867252736089),(699,837755296758882326),(701,932332544376094855),(704,1053968767111782428),(706,968387730009702535),(709,396364600662482969),(718,136351656902713),(722,131956831797359),(723,6789226075725204021383),(724,76168193357941247314985006),(728,16913350779),(736,9150593984536695742522),(739,1053968769125048378),(742,15704973435),(753,1035945575864721494),(755,131957100494959),(756,70376932360251),(757,131956832059503),(763,53331817357341),(767,1080990369439408224),(768,76171477310776463539830844),(772,132503030849552),(773,968372336846889098),(776,576514084792033297),(777,15705161839),(779,1135035764393869423),(782,132505983885488),(784,95667176218673),(785,1053968771004096598),(786,8892389116998885998797),(787,113813011112078),(788,15705358447),(790,977397681265098894),(791,1058448728514674830),(792,15436726383),(793,842269349196808334),(794,55010183540066693251719210),(795,1139543211641249949),(796,12215107647),(797,131957100691567),(798,63227824889926),(800,1094477525801844870),(801,16644964481),(802,1859799),(805,3959676950),(806,139104596893867),(807,1139543212648366288),(808,1139543212648317130),(809,103914385932346),(810,1139543212648112304),(811,139103322218696),(812,121510599155912),(813,517964540521439261),(814,123709286916174),(815,9335169527061702738093),(816,932341891634380959),(817,563016481593065532),(818,213310893555784),(821,1058448728581857446),(822,123160135016604),(823,842269348257251467),(824,12215238719),(825,100065155334207),(826,842260551895695494),(827,102815008776326),(828,1062978718233223343),(829,932341340804694166),(830,16913465473),(831,9298244509318241820880),(832,549502382632525850),(833,9298244509318174343337),(834,16644833409),(835,15704998011),(836,1040432130981970062),(837,1089997560506671187),(838,16241057875),(839,8965964399368870273158),(840,8634085096041432768608),(841,932347939015483531),(842,9150670557827942449320),(843,16912228440),(844,132505715417264),(845,138553498763357),(848,1040445877024710791),(849,517946946456313882),(850,8634008580482332352650),(851,1053956125546889354),(852,842269349062525062),(853,86871888846983),(854,102816753819818),(855,128653062004760),(856,118208171532426),(857,1121528814205796521),(858,1121528813870252208),(859,68725986902042),(860,481941790816600143),(861,4058752127208774099023),(862,8053899350),(863,38219706691601532352730714061180592226),(864,1499250),(865,936862532081139847),(866,4464503913093844484121),(867,111608819581010),(868,70376462598203),(869,3800308533151081553942),(870,132505379938511),(871,481935742965375005),(872,1035945026109628550),(873,129207784136843),(874,129207784038539),(875,1139543212648317098),(876,932356185352691847),(877,1058448728581857422),(878,134702725243050),(879,1139514622124327080),(880,4243215040154167599151),(881,1139544862318485724),(882,2040035),(883,1859767),(884,355818457503318033),(885,544965794837291033),(886,139104060407989),(887,130303873360014),(888,103915594293390),(889,96218677321870),(890,50583038287901),(891,8486322025257252348046),(895,1085481323139809415),(896,576523981403512894),(897,1085497268072218825),(898,1044962122311188519),(899,8264857502583775559738),(900,1085491220020134095),(901,2039894),(902,136349642858551),(903,129757137567868),(904,68727060914238),(905,114363102093451),(906,623996742093032377854448730280),(907,355818457503285265),(908,85770296074299),(909,12281864275),(910,936862535503962271),(911,1080963428250878096),(912,623996742093032377856596467912),(913,66526963761232),(914,623996742093032377856596476104),(915,70377133686846),(917,576527829425438767),(918,76473450479738993033724076),(920,932332544376094859),(921,596757829582516449792287637680),(922,616566986052578245781808038088),(923,1022377595532795974),(925,70375925473342),(926,62128917250127),(927,68723436568605),(928,114363102478471),(929,1085491219147604103),(931,8486466158589753508040),(933,36876480744838482845556810),(934,130307229155533),(935,1139547611231781084),(936,8671005660219488985293),(937,71032878418060948539039944),(938,1062978719843991756),(939,1139544312227045589),(940,1139544861982859464),(941,581012182767190041),(942,109407313256470),(943,64684246675877799292821518),(944,4058747614811778531342),(945,2039922),(947,47832447049757),(948,76473708761179823231574216),(949,1053956675907190982),(950,9298244509316563935374),(951,9335151511563212128460),(952,1053937981860438159),(953,1085495068646342832),(954,391847254522306585),(955,47832447049742),(956,626470506182420868841535291536),(957,914301648225558598),(958,1022384193407967314),(959,463918595878543382),(960,4243233079294843084879),(961,69521130771167260804972683),(962,579425459516329135913662243016),(963,70730646913614396473835720),(964,544983389170819097),(965,100615985488010),(966,1139544860908806301),(967,792729753094414482),(968,9335137998015013961932),(969,4381495706021261461097490666356870),(970,58829241442374),(971,7637740269920173834383),(972,463919145969901590),(973,76473745650166570851860680),(974,68724979916829),(975,1139543212648267957),(976,63228093325386),(977,1062978719844114637),(978,103915929870504),(979,36876480744838482845556815),(980,139103053611165),(981,76473450484245341574242449),(982,1139540462862213293),(984,132506990485703),(985,132506990485680),(986,1139543212648112327),(987,75264635367615354770301112),(988,1139544312227061948),(989,1089975025887764626),(990,8929066404872709161106),(991,1139543211440201929),(992,8597218666330316988586),(993,9335169527061703000269),(994,76473487400253687496032457),(996,1139514622124392616),(997,495454788252196878),(998,9003105586046356021395),(999,1139544862318362829),(1000,1085496717980852429),(1001,132505379938449),(1002,1139539913106481325),(1003,1139547609687875765),(1004,8929070911221921120426),(1005,7674777880403098460299),(1006,111608618254418),(1007,797232803033186448),(1008,9335137998015416770772),(1009,139100905865373),(1010,579425459516324627911827079302),(1011,1139544862318100653),(1012,8929066404873044705419),(1013,8486479672687237652682),(1014,1139544861982793937),(1015,71032730677460326759514268),(1016,9335174030110903509197),(1017,8486515703133926711498),(1018,9298244509318241714379),(1019,1139543212648243404),(1020,47832715681823),(1021,1094477525197996179),(1023,4746653364357731243776642494054534),(1025,936862535436583047),(1026,517967289367846934),(1027,78619242389526),(1028,114907555831900),(1029,75264303254152887746027720),(1030,1139547610761887961),(1031,9335151512112900833489),(1032,8892375600151817486536),(1033,76473745654662473696542925),(1034,1121520016837714127),(1035,842273747646120104),(1036,12483739711),(1038,7490224873471770607772),(1039,128655075270710),(1040,1062978718233125003),(1041,716156463526002822),(1042,1058448728716075162),(1043,8670897558983347134623),(1044,102816485294234),(1045,1139543212648366256),(1046,1121528814205870288),(1047,1049465718582927530),(1049,1058449279075868826),(1050,8486322025257252274310),(1051,1089999761274945598),(1052,1040440927074992270),(1053,896312544523829383),(1055,1085463728604979342),(1056,936862535235526815),(1057,614092012926716688527107997874),(1058,8670987641421523443850),(1059,128657693171867),(1060,8929233055646141317142),(1062,1040428282691272873),(1063,103366643761299),(1065,131953677680751),(1066,34086941073422),(1068,9150670557827942441133),(1071,8892375602350840471697),(1072,7933036814229268979851),(1073,4058752127206894788655),(1074,1049465171377447046),(1075,1035947225669755014),(1076,1121528814205788361),(1077,129207784546474),(1078,549502382296875034),(1079,4665484109443757495728421985124487),(1080,1085496717980590253),(1081,76170628643448889009602715),(1083,69520060742900351029821599),(1084,846779545692659851),(1087,9335169527061367193780),(1089,68010194893553321233694790),(1091,833262699832221838),(1092,9298244509318241452204),(1093,1139542662825058485),(1094,623994626140594960057253593254),(1095,932341341543014539),(1096,132503232192687),(1097,1139540462124204220),(1098,138549069307934),(1099,1139547610761617589),(1100,1085491220020134100),(1101,1139544862318485692),(1102,517962341498150937),(1103,517967839056322615),(1104,1139547610761887925),(1105,139104060121269),(1108,9150548930945954291766),(1109,2039862),(1110,12281716825),(1111,69521130766643865874161798),(1112,1058449279075877039),(1113,128104850071694),(1114,1053956125748215946),(1116,6936818041062713122950),(1117,9150287688078343987231),(1118,1139545409590984885),(1119,63227824889878),(1120,100065357193279),(1121,549486988798541850),(1122,549489737913221194),(1123,70375254491216),(1124,70375254491224),(1126,102265051635847),(1127,644075225155715142),(1128,139100906021032),(1129,130305752514731),(1130,4612231017210392829981),(1131,963833549088817231),(1132,1053929179525505054),(1134,544998782669103126),(1136,9298240006267967250602),(1137,1139513522210095258),(1138,43434668974097),(1139,846779546028318867),(1140,128658296397871),(1141,481935742965604383),(1142,517967289300475929),(1144,134705208270977),(1145,63227757641750),(1146,842273747645841542),(1147,1035951073422860384),(1148,136901614207129),(1150,846779546430816403),(1152,932345739992227975),(1153,1085496716705767594),(1154,4501501009324950700111),(1155,932341340804661275),(1156,9335137998015349260457),(1158,9298167937122211668057),(1159,9187577559522083152025),(1161,9335174032310597722319),(1162,1139544311153205436),(1163,1139543212648169648),(1164,1139540463197847709),(1166,1085495068646301872),(1167,129206173704365),(1168,1085495617529675945),(1169,113263389532303),(1172,9298001285247925452954),(1173,932341891634348167),(1174,1058448728514478119),(1176,126457662529583),(1177,1121528812259319953),(1178,100066162040858),(1179,16242262139),(1180,9335137985368885264541),(1182,109409125204055),(1183,128657893843040),(1184,128656685883470),(1185,1139543211641364653),(1186,1134993974026280990),(1187,1080949679992332315),(1188,86867257548855),(1189,102814874558598),(1190,68727597703255),(1193,9335119983611940306974),(1194,9298244509318241558704),(1196,103912170799132),(1197,581027580426731570),(1198,10469777501),(1200,12483256435),(1201,111608819621914),(1202,98967926169768),(1203,128105185681579),(1204,136355146326136),(1205,128658296496230),(1206,102265185591326),(1207,102266796204086),(1209,1103514962096447634),(1212,7896044216647773003834),(1213,4612231017210728382493),(1214,7674777890848593273003),(1215,71335294263840300300902575)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568015,get4 s2568015 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568015 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x274427815d00fd 0x44c33d88c1108a 0x191428d85170c16 0x12404384b50fd2) (w 0x22c33880350b7e 0xe42e984b90bae 0x174c3588048813b 0x19ec03f41018072)) (q (w 0x8d4412815d0202 0x12e43f485d7013a 0x21c28d8517096a 0x16fc02480390ba6) (w 0x1fe0458671006a 0x31c45c81e30555 0x16fc3058111021a 0x1240648671006a))) (q (q (w 0x1762043c0390ba6 0x19ec33788450552 0x19c433984b907d2 0x174c08988c103b2) (w 0x22c02480870072 0xbcc16a80350b7e 0x11c33980610aae 0x1fc2ea851b0226)) (q (w 0x124043808b0ce2 0x36c03f80d6813b 0x12404e80ed0af2 0x18ba06bc0350b7e) (w 0x35c2ec88450792 0x22c338866f059e 0x16fc04e810f010e 0xfca043c049006a)))) (q (q (q (w 0xa0406bc209054a 0x3b42bc80870ba2 0x19c404e80db0cee 0x12401c85d30116) (w 0x1fc2ea80350b7e 0xa0406b8578810f 0x16fc06d867701da 0x19c403f85d5006a)) (q (w 0x12401c85d3097a 0x4c411e81288117 0x2184116818500ee 0x4040b6888f0d26) (w 0x19cc04581130176 0x1fc01a85bf0ba2 0x174c04384bd0ce2 0x1752045c0490072))) (q (q (w 0x1764045807f05a2 0x21c25e8671104a 0x16fc02480390ba6 0x10c4080409d806a) (w 0xd42df809d0226 0x174c04384bd0ce2 0x22a043c0490072 0x15e41cd80db0776)) (q (w 0x16fc024808701da 0x1fe03f85d5006a 0x176404ec6451089 0xb3c04380f500fe) (w 0x174c25e86710116 0xd42df80490072 0xe6272851e806b 0x17da024c3930711))))) (q (q (q (q (w 0xd7c31e407f863e 0x1c5c2ab40878bba 0x2ee49087e08117 0x35e07480df12b1) (w 0x140a080c6090b45 0x1444374410583ce 0x43e1d08680821b 0x10ea088c50b0901)) (q (w 0x294455411b8a96 0xe042b18359117e 0x19f43b183710ba6 0x12a43db41558a82) (w 0x1f7a0b4c12d02a6 0x10cc03a8197833e 0xc7c1c987dd05ce 0x247433f81690a16))) (q (q (w 0x11ec38484ad07d2 0x554181867d0ec6 0x1e820b4c5410a46 0xa9405841b3854a) (w 0x5a420887470163 0xc0c3848393095a 0x19f429187630a16 0x5562e981550a82)) (q (w 0x163a0b4c2c10565 0x2940568563023a 0x7662d6834d0a82 0x7620fcc6f50af1) (w 0x12b42eb826d0962 0x174c18f81550ba2 0x8920aac67d0ec6 0x12bc0aa41d981b6)))) (q (q (q (w 0x14ac2ea41558cfa 0x177437085ac844f 0xcbc0de422b8bae 0x225c3e48500845b) (w 0x65c216425982aa 0xc6c21e80bb0caa 0xea432b827705d2 0xc0c26d8709074a)) (q (w 0x12e425786850c86 0xfa205dc1550c8a 0x6f436b832f0f72 0x16fa0cbc1550fbe) (w 0x140411f826f8a86 0x1b5c1f48131090e 0x6bc420819f0b1e 0x10543d98393032e))) (q (q (w 0xc9417482a508e2 0x195c38187b10636 0x190c34283030e12 0x150c2c7419782aa) (w 0x22d441a82a50fb6 0x190c342830305ce 0xc7c24785dc8513 0xe4c0fc42a78632)) (q (w 0x1a140aa87090756 0x1cc14441f98c86 0x8942c781610b46 0x3942ec850b0ece) (w 0x15e42ee84b70b5a 0x174c15381c5063e 0xeac1c981f907ce 0xea43b5827904f6)))))) (q (q (q (q (q (w 0xc0c0aa87090cae 0x3da0b0c6430d0a 0x8cc42786770e26 0x7e632186850606) (w 0x16fa13cc6770465 0xeac05d816103f2 0x1dac13d84fd09ee 0x195c1d48197087a)) (q (w 0x1a1418181550e12 0x67c45a41f98c86 0x24740fc827502f2 0x112421e876b052e) (w 0x1c241d48657032e 0x55434286430606 0xad44be8178832f 0x19740fcc17f04ea))) (q (q (w 0xb3c0aa83a50752 0x54c45181308513 0x11b4366849f09b2 0x1cd2155c17f08de) (w 0x7e412e84470582 0x55414482270556 0x11c426587ce8567 0xf7c0fc8227088e)) (q (w 0xaac0aa42c982aa 0x136424f865c8557 0x70c0cf88b302a6 0xb2415582270332) (w 0xb3c0aa817f0566 0x89a155c1970176 0xe943cd42c98cba 0x89c17f82fb0592)))) (q (q (q (w 0x1772165c2cf02aa 0x12642df85790cb6 0x4ac224818104b2 0xb461c98155093e) (w 0x5ec001806b115d 0x104c12c417782ee 0x163a12cc47302f7 0x69c02380730ebe)) (q (w 0x22ba177c0bb0a22 0x5e60bc87710006 0x14bc0d088f905dd 0x5e434982b50db2) (w 0x96423484b109b2 0xc043d482d102ee 0x127c05d85d305fa 0x55415586cd095a))) (q (q (w 0x1422168c1970596 0x201a0c0c4490302 0x85c297858f0a6e 0xad426c86d90306) (w 0x1a4c09884690962 0x5dc0bc87d704b2 0x127c25682d10302 0x144416582fd0d9a)) (q (w 0xaac0cb80bb02aa 0x104415a874682ef 0x11d423b8275088e 0x85c09341818d6a) (w 0x19340bc81310e3a 0xeac0cb84d91116 0x2ec0aa822707be 0x124406a849482f3))))) (q (q (q (q (w 0x219425585dd02f2 0x9d43b582b50e82 0x89c1ef83a90a16 0x65c15581770302) (w 0x65c25681550176 0xe4c28588c482ef 0x16b20bcc71d054a 0x163c2df81818ff2)) (q (w 0x5e60b785d302f2 0x144428686350bad 0x3540bc85a3031a 0x12b425884ab0bba) (w 0x5740cb80bb07be 0x194a0bcc22702ee 0x55427781191292 0x6363b3858e8307))) (q (q (w 0x12c42d681830af2 0x18840ca42ab844e 0x656288850d0b46 0x14bc09681c30db1) (w 0x6540b783150496 0x175c2d681830556 0x12c425685d30bb6 0x193428184ff084e)) (q (w 0xbec164849f074a 0xb3c113817905fe 0x5dc0ae81970176 0x2c42ee417982aa) (w 0xe4c37284ab0856 0x55421e850b0dc6 0x98c20587508163 0x174c058849f0d9a)))) (q (q (q (w 0x65c0aa843d10d2 0x2c60bb81790176 0x54c45187a51125 0x55429f846f09b2) (w 0x16b40e3895a82ef 0x12ac2ee831f07c6 0x174c2ec85d70962 0x127c12c85bf0176)) (q (w 0x127c0bb84ad02aa 0xc040aa82fd04c6 0x23b42b14179832e 0x6562ea81838b5a) (w 0x17740f38131042e 0x11a425584d90962 0x2ec2e981790892 0xc0417e8263093e))) (q (q (w 0x5e61818155032e 0x8ac2df86ad0fb1 0x8ae10384b10956 0x92e26c84691125) (w 0x7ec00bc0170345 0x92c258822b0b46 0x127c058817702f2 0xc0417e8263095a)) (q (w 0x1b5a0bbc155032e 0x65c0aa81770dca 0x54c23b41778162 0x10443c341798826) (w 0x11d435a8477088e 0x79c098424b922e 0xaae0aa832f04b3 0x92c23584d70a01))))))) (q (q (q (q (q (q (w 0x1cc0c0858e8597 0x8bc0d481818b7e 0x1dac25881e10806 0x112422381bd0262) (w 0xaac165864f08e2 0x2ec12580b10ba6 0x65c0bb817902aa 0x6d401985a283c3)) (q (w 0x128427c87d90262 0x11ac26c84b1095a 0x12ac21a8449087a 0xcbc09842cb82aa) (w 0x55428286ed05a3 0x1b5c15a82c105df 0x1d1c1f484130f06 0xb2c434840b08e2))) (q (q (w 0x5dc12581e10956 0x2c40cb80bb02aa 0xb401882e682ef 0x13ec27b818f0082) (w 0x1dac32b829709b2 0x12ac1ef83ab0752 0xb42588496805b 0x5dc11380b10332)) (q (w 0xb60aa81970956 0x125c41a81810ba5 0x195c13d84ad0962 0xea4058802d0ed6) (w 0x2ec0bb822707be 0xb60aa81970956 0xb422286e50859 0xb60aa81970162)))) (q (q (q (w 0x1f642d681bf0b7d 0x136425884fb0922 0x4c42e98657082e 0x12ac2ee80b1005a) (w 0x89c1ef8155032e 0xe22016c0bb02ee 0x12b420c82a50a16 0xb409684a109b2)) (q (w 0x2ec25585dd01aa 0x5541ef8393032e 0x168a016c177044e 0x3541a640418d96) (w 0x12ac05282650bba 0x5640ad85630546 0x174c0168197042e 0xf7c0aa86570176))) (q (q (w 0x10206ac177044e 0x2c428885d710ee 0x12b42d6802d040e 0x8540938563014a) (w 0x16b406a81310386 0x174c01683ab032e 0x89c1ef81550176 0x84409840d582ee)) (q (w 0xb40cb80d5041a 0x566258819681ab 0x16b410c811d0319 0x2ec2e9857902b2) (w 0x89c0aa83df0756 0x4ac097802d02ee 0xa94436402d81aa 0x35c351865281ab))))) (q (q (q (q (w 0x140c2d685dd046e 0x4642c784b10956 0xe940cb849f09de 0xb3c01682c902aa) (w 0x1eea06bc177044e 0x44c2df82350112 0x163c1c880db01ca 0xa9416e831f0ece)) (q (w 0x140c2d684330bba 0x12c437284ab0ede 0x65c24f80b10a16 0xbec1648155074a) (w 0x174c11382cf005a 0x35c2bc81770176 0x2c610a84d8805b 0x35e321837d044d))) (q (q (w 0x56634281790555 0xb40aa87bf01ad 0x56e1e5856281af 0x1de42c783210ba6) (w 0x2ec288806b00d2 0x55432b8047005a 0x1a6342830301ae 0xb34090803f08e9)) (q (w 0x195c1318385088e 0x177444e85ac807f 0x174c2b184b30976 0xd64034803f06f2) (w 0xb9c05d8747005a 0x1a1418180d702aa 0x1d1c3f88262807f 0xfa034c30306ee)))) (q (q (q (w 0x5de05d80d70a9a 0x2ec2e981950bb9 0x5dc17e837b0962 0xb406b803f00d2) (w 0xfc25581550176 0x1fac16782c8807f 0xb411380bb06ee 0x190c256803f0c86)) (q (w 0xf8c088403f807e 0x120424884fe80d3 0x1d3c2ee831f07c6 0x142c11384f30586) (w 0x196405d85d302aa 0x44606b802d007e 0x1354209822d0a11 0xbf4223824b08e2))) (q (q (w 0x5de01680bb02aa 0x1e0c0aa846d09fd 0x98c19c80bb056a 0xfc06b865902ee) (w 0x12ac0194179805a 0x104c0bc8473086a 0x91412382490262 0x2c01881550206)) (q (w 0xcec15a80030176 0x19640c8817704c6 0x4a4016803f01ae 0x4440bb837b09e6) (w 0xb401f86590bae 0x2e20f819101ae 0x190c0fe83030f09 0x107c00580318d0a)))))) (q (q (q (q (q (w 0xfc06b80bb02aa 0x190c1bb82268017 0x55415687f704c6 0xce01f80d7005a) (w 0x219c461801d120d 0xc7c059850b1082 0x158c161874f0bba 0x89c1c0881509e6)) (q (w 0x174c152835902aa 0xb401f86590176 0x176400585a301ae 0x204c15a40b38066) (w 0x196405d81550f06 0xcc06b802d007e 0x12c441a41118166 0xb7415a8003007a))) (q (q (w 0xfc059811105fa 0xcc2ec800b0b46 0x2ec0aa80330062 0x1a12005c03f01ae) (w 0x2ce0058031895a 0x394074855f0b1d 0x140c25d855c8223 0x444461412982aa)) (q (w 0x4a42e985bf063e 0x1772094c50b08f6 0xec09481778966 0xcc15a8007007a) (w 0x2ec1308339066e 0x2c01f82a5005a 0x1de40aa40078166 0x1bb409840338c86)))) (q (q (q (w 0x11c420780330362 0xc8432c82c308ea 0x55432183850606 0xfc06b802d0176) (w 0x12b400380b30016 0x1d6c2e940078016 0x163c2b180df0017 0x47c1ef83710af2)) (q (w 0xb600381250246 0x11d41c2807504fd 0xce12e8261088e 0x18b201fc7030a31) (w 0xc3c14a80b380ea 0x1d6c2b140bb84c6 0x8fc2e985bf01d2 0x4c405d83390a06))) (q (q (w 0xcc1a9803f0892 0xb4321858f0376 0x49408f83df02aa 0x1fdc15a402d800e) (w 0x1fcc12f82610f06 0xf7c321815509b6 0x2cc34c4033805a 0x136c0198385052a)) (q (w 0x4941ef81550c86 0x174a016c02d000e 0x15e42c785630eea 0x48c092802d06e2) (w 0x1c28883df023e 0x142c1b986be805b 0xf8c22384350a1a 0x10f42ec84ab0bba))))) (q (q (q (q (w 0x55417784ad0bae 0x1a1400382271266 0x12bc1254033805a 0x56401984d908d6) (w 0x112409888f10a06 0x1a14113893305de 0xb60aa8007005a 0x1c1838305044d)) (q (w 0xacc11584d88067 0x168c21e84fd08d6 0x4c447884ad036e 0x554019824b0372) (w 0x1a1411380071266 0xad40ba86d6807f 0x12ac3c182c107d2 0xfc43488970e8e))) (q (q (w 0x6e40db8131095a 0xcc01681550496 0x1a1400382271266 0x98a01fc685095e) (w 0xcdc0aa84470f7e 0x89c019802d007e 0x1a14113803f105a 0x1d4174403f8066)) (q (w 0x16fa059c4750f62 0xa2413b84f702c2 0xea43b58297123a 0x195c3df80b3087a) (w 0xcc016803f000e 0x1e843b140bb82aa 0x9dc1c985d30176 0x247403a82e7054a)))) (q (q (q (w 0xea421e876b052e 0xb401f86570166 0x20740aa80070066 0x2474144807505ce) (w 0x10f427e876b052e 0x1c32b811f0166 0xb401f83ab0752 0x158a03ac1550066)) (q (w 0x12bc321400b8016 0x37c00580750177 0x15e4092811f0b1e 0x554016803f0756) (w 0x1daa003c033000e 0x1c2e8400b852e 0xf8c28683ee805b 0xc8c0e484848067))) (q (q (w 0x57c08d403f8a16 0x142c01f842502c6 0xcc13884ef0a1a 0xb4113846702aa) (w 0x11c4203842107c6 0x174c1b982b7088e 0x143428583e30872 0x1a14113835902aa)) (q (w 0x1a143b1802d0552 0x193a019c5d70bb2 0x1a140aa803309a2 0x13540bd4033844e) (w 0xfe113868508e2 0xd6403ac4390ec5 0xdcc2e9802d0d0a 0xcc2df803f088e)))))))) (q (q (q (q (q (q (q (w 0x89c34281550bae 0x2412019c685095a 0xfe1f1850d0a16 0x176206bc007009d) (w 0x11b4406411b8f96 0x1a1411381550706 0x12b42eb41298066 0xb428687ca82b3)) (q (w 0xc2c3fb85d905da 0x57e019822702aa 0x13fc26a882b0235 0x4a40af8313058e) (w 0x1a1400381550a1a 0xe0c176802d044e 0x56208dc0330532 0x174c01683590872))) (q (q (w 0x1f4c25585dd06d6 0x4a634282270066 0x4c206bc11b01ae 0x5540d881b51142) (w 0xb5208dc2270d0a 0x7fc28681a5008e 0x1b8c2ec83e30552 0x175c08d847309aa)) (q (w 0x12ac16385dd0062 0x35c2d181290626 0xcc17683830532 0x142c3428227005a) (w 0xce00381550a1a 0x1b9c42140d787ba 0x2942d6411b891e 0x57e1a581298ac6)))) (q (q (q (w 0x12cc25b85d704da 0x174c016837906b2 0x4a20b0c03306d2 0xde40b1c8bf0976) (w 0x174c01684390bae 0x5842ee835906d2 0x235c2eb41618066 0x1744019835906a6)) (q (w 0xea43e14175800e 0xc840b185d282f3 0x5540bc817506a6 0x58e01985dd06b2) (w 0x204a0bac03309e6 0x35c0aa81750752 0x16a0b1c03302c6 0x1d8c0b0815507da))) (q (q (w 0xa7406b816308f6 0x175c20782d082c3 0x141437680d702c2 0x35e06b847102aa) (w 0x17441ac814901f5 0xd4c2e985ad000e 0x158c25b803302c6 0x35c22380330642)) (q (w 0x58a06bc16302aa 0x12dc0af41498966 0x13dc238415f8ba6 0x175c136815e82c3) (w 0xdbc1bf85d30292 0x58c2e880d70cae 0xcc1ac800702aa 0x35c256864281af))))) (q (q (q (q (w 0x52403a85d68293 0x190c1b885d306b2 0xce016803301ae 0x158a03ac129117d) (w 0x15e428881250eea 0x43206bc2270246 0x35c2ab810d81be 0x15e4090815a8293)) (q (w 0x13411385110292 0x190c38580d70aae 0x474094834c81af 0x1c25685650962) (w 0x163c25585dd063e 0x174c321822701ae 0x9b416940bb8176 0x143444140d78a1a))) (q (q (w 0x24c2ec82a90066 0xe7c1dd40938bb2 0x2401385350a8a 0x9a41ab80c3018e) (w 0xc7418c826504e2 0x1a1408c85790646 0x175c04985d90066 0x1a140bc87910972)) (q (w 0x2ec322847b095e 0xc7c2e98155000e 0x243f48040804f 0x144404f80c3018e) (w 0x99446740418b5a 0x175c02083570226 0x47425e84b90b3a 0x1a142e981110b7e)))) (q (q (q (w 0x36c23d80330a1a 0x143c0b088988083 0x102049c49f0996 0xc7c01383870e16) (w 0x1cdc15340278632 0x4c424e850103c6 0x105443185a3035e 0x12dc23885ad080e)) (q (w 0x1c0c2e985d704da 0x143c44c8657096a 0xcc2ee850d0eae 0x9c3b1868502aa) (w 0x130c04d40c78176 0x126c1a0811b010a 0x16740f94085874a 0x57c25b88a9068a))) (q (q (w 0xd0c08d81c50a22 0x21444c84f70632 0x46408e843d0686 0x31c01986850bba) (w 0xc64013876302aa 0x9b407d40858176 0x21601385dd010a 0x177404284b50ba5)) (q (w 0x6142394027804e 0xb0435982ee810b 0x5542158791057e 0xfba04dc685000e) (w 0x4c4136818508f2 0x12bc28286ed0ba6 0x17641f181550a1a 0x175c23d83e90136)))))) (q (q (q (q (q (w 0x2ec34287630062 0x3ee35c85d2818f 0x31c1768149895e 0xfa404d85d90bae) (w 0x1a143b1847b0062 0x5242eb40c78176 0xc41f4809b0bb2 0x2ec342876308f6)) (q (w 0x52417684708293 0x2ec34280c70826 0x26c2ec82a90092 0xc41f480270a16) (w 0x2ec342876308f6 0x10f43d385d88093 0xc42eb8049086a 0x143428586850ec6))) (q (q (w 0x1af2018c0bb02aa 0xf7c176879504ce 0x38c1c9839d073e 0xaa41c8838901c2) (w 0x130401f81190afe 0xc43b184ad086a 0xfe2858033004e 0x16dc2fa80a50efd)) (q (w 0x4742b684b1095e 0x12b421e803f0c0e 0x55405d80270062 0xcc04980ba807f) (w 0x4c2024c1550062 0x11cc042809b82a6 0x12426c88a30a02 0xfc05d803302aa)))) (q (q (q (w 0x132c20887588093 0x2ec018803f0092 0x994382403f82aa 0x1674094834d03ea) (w 0x3c2024c5110b5a 0xe4c32b83db0f8a 0x2ec01380070a16 0x21623d803102aa)) (q (w 0x47401384bb0091 0x174a063c031007e 0x38e06380e18972 0xaa4071874b0bad) (w 0x11a42ec83eb086a 0x2141ef86e309fe 0x2ec018850d0a16 0x21623d81550066))) (q (q (w 0xfa43c880690bb1 0x5e4013800707da 0x55405d803108f6 0x1a60428491007e) (w 0x90c098840f0091 0x10408885bf0976 0x55405d811d004e 0xaa423d83eb0062)) (q (w 0x224c1c8803f0bb2 0x1a42eb80270a16 0xcd418685d90552 0xc405d850f0946) (w 0x31a020c155010a 0x1a42eb804108d2 0x38405d847b07d6 0x195a020c0690bae))))) (q (q (q (q (w 0x1261ef84f70e06 0x124020877d0f21 0x1c28580690bae 0x11ec0bc8033004e) (w 0x55405d8031007e 0x5dc01fc0850922 0xbb425a80fa8083 0x1774018803307be)) (q (w 0x1042ec85d7007e 0xaa446285d28093 0x17640248393096a 0xfc2ee80270a16) (w 0xf8435d85d2804f 0xea42038791096a 0x10f43ab88990fc2 0x177402085d7004e))) (q (q (w 0x2ec003850d007e 0x9e01881550066 0xc632b83db0f89 0xc42bc86cf0bb1) (w 0x163c00383930756 0x55405d8685004e 0xf7c188808a800f 0x1a1428884b5000e)) (q (w 0x158c05080330176 0x1e013858f0b5a 0x15e4013810d0b1d 0x1a1409281210aae) (w 0xc425e80068063 0x158c0908578800f 0x42c42a80a30063 0x9c2c786850a22)))) (q (q (q (w 0x11fa003c0070ba6 0x1e42df8045005e 0xa8427e85d911d6 0x11d448b83930cae) (w 0x48c0db83df08ee 0x1342d185570622 0x163c003804700ae 0x2ec01981550d0a)) (q (w 0x1b942154007804e 0x35a017c77b087a 0x9b401785d90552 0x55417684ad0bae) (w 0x1772017c0bb000e 0x101c2ec84ab0f02 0x1ad423b89170bae 0x6dc0038155005e))) (q (q (w 0x1342d185570176 0xbe013858f00ae 0xbe017870b000d 0x11da019c8870261) (w 0x1ddc2d6403f8822 0x9c2c784b1005e 0x1c25785d3000e 0x16b43bb85d2800f)) (q (w 0xbe40784d8804f 0x147a003c0070059 0x147a016c5a311d2 0x1e842e54041800e) (w 0x19ec2c785370c96 0x219400e8013119a 0x174c1a4819f05d2 0x1b5c19f8131112e))))))) (q (q (q (q (q (q (w 0x1ea419782b504c6 0xa943c182c10726 0x11ac3a384ff0a02 0x104420984cb09a6) (w 0x92c37284b10956 0x6a40164013895e 0x11c173800705c2 0x24dc2c785370216)) (q (w 0x1dac09684030956 0x1ab42588819042a 0x193c238844703f2 0x4c26c84af0496) (w 0x33415a40458942 0x6f2024c2e7108e 0x114024807300c6 0x13640f382150a06))) (q (q (w 0x92c258812d0942 0x111c224864f095e 0xb2022c01308e2 0x126003867300e6) (w 0x4c202bc4e30b45 0x23a42d18063836a 0x112425589370a3e 0x1c31c84af0496)) (q (w 0x19c401640698962 0xb9c15a8003106a 0x7e402280690092 0x193c2388937088e) (w 0x12ac003824b0026 0x4e25684af0962 0x1752016c0071011 0xc0c1768007118e)))) (q (q (q (w 0x14da024c013008b 0x25742ea4069895e 0x9140d3805680f3 0x53c0858079008e) (w 0x15e0f3821902a6 0x1f8c09882430aed 0x15e0f38057042e 0xe4c098844909fd)) (q (w 0x1e410b806880f3 0x163c0f3803500ae 0x140c01783070606 0x12425883931226) (w 0x116c2fe40498026 0x1a621e889280af 0xca03cc9130a05 0x133c27f844908da))) (q (q (w 0x1cc489802f03ce 0x23a42558836805f 0x19c42d189130dc6 0x1141c98079005e) (w 0x4c02480070962 0xafc3aa4013895a 0x6c429e402f8856 0x4e00985d08067)) (q (w 0xf32022c3c305a9 0x103c23b404989be 0x6600c828680f3 0x1012042c09103b5) (w 0x22e0d3847705be 0x28e11f86dd0a01 0x6205dc16f0dad 0x1e40d384050526))))) (q (q (q (q (w 0x147a00cc40f0276 0x1a3415c407988be 0x1ec432b40c7926e 0x2e12e800a819b) (w 0x35e25c834f0635 0x38e3a382c10f09 0x1bda078c3530e11 0x3ee0b687e90966)) (q (w 0x101423788b30839 0x20e441a410d895a 0x1c1eb411180e6 0x53e1d083ba8293) (w 0xe320a9c43d0cf1 0x41a0aac393128e 0x37c1c6415b806a 0x4ac224869482bf))) (q (q (w 0x58e13e840482c3 0x162a0bac1b51099 0x1fdc009417b86c2 0x6361ae88c88303) (w 0x63e15781710865 0x193a0cac35d0e79 0x18ba0cbc91702ae 0x5360b781a5029a)) (q (w 0x1a648b865500d1 0x21e201bc03700f5 0x93c089407b82e6 0x666178851e82e7) (w 0x17ea0d2c5a50a3d 0x1c0cc41bb8d22 0x1c01a851e8333 0x7260b7842c837f)))) (q (q (q (w 0x7060e088030ea5 0x1a220edc26511e5 0x3243c5852702e2 0x35429740c980e6) (w 0x78625e85d301ab 0x1cca0f1c46d0385 0x4bc24b41f3882a 0x7f6490877283f3)) (q (w 0x8120ffc41308ed 0x4f605e813d041e 0x1892103c35d098d 0xa6c005420d84c2) (w 0x629480008017 0x882107c30309c1 0x118c0cd421189ce 0x52e003814a8337))) (q (q (w 0x1ffa06bc4af01ad 0xc1c059421580e6 0x660da80188167 0x2024c45d0091) (w 0x9540cd40018982 0x85e2a385d28337 0xdd210cc18b089d 0x13a42cc40b7816e)) (q (w 0x89e16185048443 0x4c2115c6d50299 0x8ac422422d8986 0x11d44b384708457) (w 0x92e435843f005e 0x1742127c2450d1d 0x176c2f08399077e 0x2060ef808084ab)))))) (q (q (q (q (q (w 0x16fa0efc24b0f21 0x163c2e8855711ca 0x98625a82f08497 0x9d2131c7970351) (w 0x24f417442678606 0x176c22a85d684d3 0x3cc00f800884e3 0x234c23942758c5e)) (q (w 0x9f603986db0cc2 0x436214819d0219 0x4340d483ff0859 0xfec104827d08da) (w 0x2042086c0731082 0x7fa0cec3370706 0x12ac17841ff836a 0x175c3cc85d084fb))) (q (q (w 0xa1e0a181a884ff 0x165c1b2845512a5 0x144c1d581548513 0x18641b0826882ab) (w 0x9a625884b70c36 0xa1615887b50509 0x116c32b87b50ad9 0x171a149c56b0ade)) (q (w 0x49c072867b1172 0x211c2d1885f071a 0x193c27e88e90b02 0x195c13d82970f62) (w 0xeac1c982850606 0xd0c1528513074a 0x5bc2e440cf819e 0x9a41c6811101ca)))) (q (q (q (w 0x166c16d82e104f6 0x169432b858302aa 0xe4c067863b0bd6 0x33e15285130756) (w 0x5560aa811d0b35 0x193c144815f0b01 0x47432b82970f62 0xa4c0aa82850606)) (q (w 0xeac1c98343019e 0x188a067c2a50a26 0x195c13b82970c9e 0x12d41f441558606) (w 0x55415885e30f22 0x33e1d48467019e 0x9c20afc15f0b2d 0x21542cd40cf819e))) (q (q (w 0x146c1d582698b06 0x33c3138073008e 0x9ee32b85eb0b4a 0x1a2c25b85470b69) (w 0x17cc2cb80df0716 0x1cc13d84550afe 0x169432b862704ee 0x144c1d583930bd6)) (q (w 0x2154144427b819e 0x23a42c085a30e3a 0x195c43287b10c9e 0x5541738343008e) (w 0x146c1d583030e86 0x332067c27b019e 0x9ec0678363087a 0x1f9c24386d6819b))))) (q (q (q (q (w 0x6f43ef81850cbe 0xc0c0cb89171082 0x144c0af857e819f 0x163c1c9826e82ab) (w 0x67c0d881310146 0x33c0aa84630b46 0xa9432b81810166 0xba448b8197087a)) (q (w 0xb3c181876b064a 0xea41d583930c62 0x115413440b3819a 0x146c1d5839302aa) (w 0xb8c15285a51082 0x195c17f82e9008e 0x2ce05985eb019a 0xe32066c0030d4d))) (q (q (w 0x64c28f40cf81ca 0x57e0da890882ab 0x6fa0aac00702a9 0x18ea134c7d5126e) (w 0x141422482690976 0x662134c2430faa 0x12ec0598199806a 0xd4a134c4b704d2)) (q (w 0x7a4082420d841a 0xddc1be880a820b 0x9be1d6891483d3 0x33213dc52509e1) (w 0x1cc0d48835003e 0x11c49685be819b 0xa2632785da850b 0xf040fa836d0509)))) (q (q (q (w 0x16742d680a1006a 0xa4403e42858ac6 0x3440fa800d00a2 0xaec1e0810701a6) (w 0xd400383d71192 0xa142d180a106ce 0x16742d685df0ac6 0x1460cf85a2801b)) (q (w 0x6f203ec7130e61 0x2092050c917032e 0xd9c26340d18c82 0x101c204828881a7) (w 0x10f43d18790820f 0x66625a8198850b 0x1c8a144c6290a3d 0x22b41eb429186ba))) (q (q (w 0xbb400383030baa 0x1c01a80788527 0xa6634385d900f3 0x2414c84230b45) (w 0x163c062857a8533 0x1c3a14dc0db01d2 0x46407f85d50d6e 0x31433d80f901fa)) (q (w 0x4fc1ad8427054a 0xa8600485bf0536 0x4f4102820b12c9 0x8942b181c5017a) (w 0x2f62c7815d076e 0xd4276829b0542 0xd6c03881a70b7e 0x4f614c8009027e))))))))) (q (q (q (q (q (q (q (q (w 0x158c2ea84b7010d 0x99407c81150232 0x2406282090cf6 0xd6c2df8035017a) (w 0x24038813f034e 0x2414d84ed027a 0x11f42ed40878b7e 0x2f62768007006a)) (q (w 0xe4415282930e81 0x177418f85bf0536 0x13b42d180bd096e 0x175a043c009010e) (w 0x12dc17884bb0e56 0x2f600380350b46 0x2405e80710401 0xa22043c5d3010e))) (q (q (w 0x64c00380350976 0x4842bf4087810e 0x1404340bd8ad6 0x1b0a09ec00301f3) (w 0x12dc0ee4201802a 0x82e366831a83bb 0x108a0eec1dd0409 0x137c2b942258006)) (q (w 0xa4e15788208513 0x1ae001806b0a9d 0x10b214cc12d0e3d 0x2384458429b88a2) (w 0x28214dc16f0536 0xa8621e89170f5a 0x286050832f0cbd 0x103c09d81b50115)))) (q (q (q (w 0x6c00a862e8117 0x6e1ff8870802b 0xa8e0b2826903f1 0xf6175803d0d4d) (w 0xa9e0d383fd05d1 0x82610484010865 0x422153c2a708ed 0x11ac20242a9806a)) (q (w 0xc0c491842e8557 0x11cc23a83f70612 0xace23587c08563 0x15e215bc25d0ed1) (w 0x12d42ee40e581ca 0x33e1d080ce8573 0x199215dc45309d5 0x17b215fc395072e))) (q (q (w 0x2122026c559009a 0x61a160c569014a 0xb9a046c08d0912 0xa5c10541878606) (w 0xc92105c41b04be 0xd439342c38586 0x137c30f42c7800e 0xb2e3fd85dc8593)) (q (w 0x176a166c0070e75 0xb462f085d90e22 0x1642169c00708ad 0x12ec3184045808a) (w 0xd444a804085ab 0x59e0d8816685b7 0x177216fc0070bd1 0x1c36442e387ca))))) (q (q (q (q (w 0x74e0e985dc85df 0x177217cc47b07d5 0x12342ee42fb8916 0xc0600388c885ff) (w 0x231a182c0070989 0x11ec25f4309800e 0xc3623d83e88617 0x13d2187c7570bb9)) (q (w 0x11ec3f44313800e 0x51623d8144862b 0x177218bc47b0655 0x1c38043198666) (w 0xc963e685dc8647 0x1772193c47b0cbd 0x11ec43f43298932 0xcbe23d84a68657))) (q (q (w 0xf52199c47b0c01 0x1c02c4335800e 0x9ae23d826a80b3 0x5e219bc0070c21) (w 0x1c01c417988f6 0xce628a85dc8073 0x177219dc47b0fb1 0x1c1de411b8236)) (q (w 0x1260038048867f 0xbc20c6c0070319 0x11ec3de42f188f6 0xd0e23d89368683) (w 0x31a0fcc47b03f1 0x93c2ee40c788f6 0x9be13785dc849f 0x6921a2c00708f9)))) (q (q (q (w 0x11ec05041a5800e 0x34606885dc8143 0x2121a3c47b12e5 0x11ec151408588f6) (w 0x82623d82088547 0xb02003c0070575 0xe6c30142bb88f6 0xc14086a48583)) (q (w 0xd361b180408697 0x12e4036862f0696 0xd3e15c82f1006a 0x78a1aac2f1037d) (w 0x72442086ef00ee 0x6621adc6db108a 0x4e41ad834b06c6 0x12e4322834f003e))) (q (q (w 0x10200fc06d0006 0x7c33b41998bd6 0x7e00f80088697 0x30c1a5867b0139) (w 0xd3204ec5d9003e 0x7c061867b0972 0xd404e841f0696 0x19c07d401f84c2)) (q (w 0xd2c00f80bf0cde 0x19c0b88834803f 0xcdc2e8409d8006 0x30e31882de817f) (w 0x22f207dc2cd0b5d 0xcde2828503088e 0xc0207dc0fb0b6d 0xe8c46a434b8726)))))) (q (q (q (q (q (w 0xd6e17785aa869f 0x39c084802b10d9 0xc0414682bf0a5a 0x22fc05380ab0e46) (w 0x29e0f3821a8057 0x58201fc1b7007d 0x135400940ab82ee 0x39e1b18473059e)) (q (w 0xcaa084c249064d 0x2aa0b0c12f0486 0x112448c41e7830a 0xa141a6421b8492) (w 0x112419482f1061a 0x12b400982cf0492 0xaea195c637006a 0xdcc1bd85d30602))) (q (q (w 0xe4c1d7832b06b2 0x1124194821b0c6e 0x426084821b8492 0x168c474803502a9) (w 0x5da10dc21b035e 0x155a10dc21b0212 0x175a05fc5d5017e 0x11c42038273035a)) (q (w 0xf8417180bf0d9a 0x6c44b285a30dae 0x4bc10d80690372 0xeac1c9826f0256) (w 0x112412481090a0a 0xa441608586817f 0x59400b41098612 0xcc2d1412b8256)))) (q (q (q (w 0x1714109824311d2 0x21c409585c68067 0xcc23185a30362 0xce18681ef06aa) (w 0x39c23a87ed0025 0x168c0d8885910e2 0x175c224846108c6 0xbbc0194013861a)) (q (w 0x12b419340138026 0x8dc07286a28067 0x16fc00980bf0066 0x112400984ad02c2) (w 0x4c3b180ab0027 0xb140bb82e48067 0xecc009866d0652 0x6142828501067a))) (q (q (w 0xce05f84490066 0xcc01a80b30081 0x874009817709da 0x2ac0f385048157) (w 0x2ae00987630892 0xc12072c9430b7d 0x12442eb8155020e 0x2cc2df82430a02)) (q (w 0x2ac07286570e06 0x1124187850f006a 0x163a073c0130066 0x49408e85570ace) (w 0x2fc2bc80e70e1a 0x195c38181af0b46 0x2ac187850f01ca 0xd401980130ec6))))) (q (q (q (q (w 0x4c3b185df0892 0x139c22c82de8027 0xbc401a82d28067 0x3e18f800e8157) (w 0x16ca01cc5e70071 0x15c445f40bf8576 0x39e07a831481cb 0x174a083c06d050d)) (q (w 0x6840b940bf817e 0x1b7c0aac0f3109e 0x4c20b0c0e70012 0x2407981739052) (w 0x4ec0a18160835b 0x2ac2ed41618976 0x213c46881b50ba2 0x41c004807302de))) (q (q (w 0x39c335816f0c5e 0x179a055c1610976 0x74400441b980c6 0xe20f3c23f0462) (w 0xbe409880398032 0x1b433a81e700e6 0x86e25d80e7006a 0xd0c11f81b9037d)) (q (w 0x9260b081a70156 0xaaa031c063065d 0x7940f38501003a 0x79e17c81130462) (w 0x79c143c0db018d 0x794143823083cf 0x92403181e7089a 0x2ac10d81a701ce)))) (q (q (q (w 0x12ec2e98161095a 0x11bc0ab841c80c7 0x55e3508283080a 0x44c04f81db0d49) (w 0x55c35481db81e6 0x86c0d481a700c6 0x12b40b080ab05f2 0x168c25d85d301ce)) (q (w 0x39c03981da80c7 0x7340a181568157 0x12b417c80ab0012 0xa6a055c4bb01ce) (w 0x41c08883ff021a 0x12ec039816f0c5e 0xe2055c5d30156 0x16a201cc2f9006a))) (q (q (w 0x4c2073c3430906 0x71407381d10072 0x12b42ef86750462 0x2ac0d1816f0ba6) (w 0xe6033806d00c6 0xe40cf806d04f1 0x15c419a80be8073 0x20a41268119022a)) (q (w 0x2ac25d84ad0cee 0xe4030806d00c6 0x167408e85d480c3 0x101c2998305094a) (w 0x198c249888d0d06 0xd411b85e105a2 0x67c25d84ad0bbe 0x18c01c806102de))))))) (q (q (q (q (q (q (w 0x19c03681ac8073 0x1782030c1a10276 0x18401c40bf83ae 0x177c11b80be8073) (w 0x6e40204061847a 0x53409d8343034e 0xd405580610262 0x1861a181be8083)) (q (w 0x1ec0aa81070011 0x18403dc16f0c5e 0x4c203dc07b0c26 0x1ea073c5e70032) (w 0x18c01c80ab0082 0x1062d184ad0073 0x17ea031c7190bc1 0x243430f405780ae))) (q (q (w 0x18e03185be80f7 0x174a055c39904f5 0x6342ca410d8572 0x4ee27b83de8223) (w 0x174a0aac23d11f9 0x18cc0b940c7818e 0x2020abc16f029a 0x1ddc0fb82570052)) (q (w 0xd7434b41618a8e 0x67e0c881a482e7 0xb320d2c2850f3d 0x6c422541ad806a) (w 0x7161b181be8373 0x55a0e6c1a503bd 0x1ddc2a3804701b6 0x76e01a885483af)))) (q (q (q (w 0x5ae120816b0675 0xc8a0efc463037d 0x18ec0df41e5806a 0x66601a819883cf) (w 0x7d2085c0350215 0xd40fb41f5806a 0x86e01a852083ef 0x1c5a120c0350d89)) (q (w 0xd42bb4249806a 0x12601a8048849b 0x3ea12bc0350689 0xd401540fb806a) (w 0x58601a81608057 0x6fa01ac035033d 0x12bc0f4419f88b6 0x9e622a81be83d3))) (q (q (w 0x55a0b5c12f02d5 0x6c0b3427584ea 0x39e07383628037 0x79a01cc01f0071) (w 0x9f40df427b82fa 0xa1e23281be850b 0x20fa155c8dd0add 0x18c41aa405f80be)) (q (w 0x1b0425d80710577 0x69c04d81dc8583 0x6fc22a85da8137 0x47c092812301ba) (w 0xc0d5809b0532 0x174c25d81a7000a 0xbc4160862f097a 0xba06ec13f0d82))))) (q (q (q (q (w 0x82017c30308da 0x92a010c29f052a 0x97c01088730226 0xc34017805f04ba) (w 0x18bc36081a70976 0x8609f82c101ba 0x4b4010802510dd 0x17c00181ab0136)) (q (w 0x1406e84bd0976 0x8609f82c10c5e 0x61c37f842705c9 0x8408e824a804b) (w 0xc34017802500be 0x1b0425d84b1034e 0x4fc0d480dd0c5e 0xbc01281a50582))) (q (q (w 0x6ac04d81a70352 0x12c425d830d0006 0x18bc00280dd0d82 0xb52010c13f0582) (w 0xd540028003010e 0x8636080210196 0x6fa012c54701c1 0x11843b0402f85ee)) (q (w 0x32e0e386ea80bf 0x37612387a9066d 0x24c20d2c0e90b7d 0x179c0df41dd8972) (w 0x2bc2d1424b85e2 0x6de0db85a2815f 0xbb41e8875d05d1 0xa7e2498206852b)))) (q (q (q (w 0x6fa132c26502f5 0x6c42d142c188a6 0x5960b285a2858b 0x168a166c6330b45) (w 0x75c2d1414d829a 0x1754006858e83af 0xb4627681be801b 0x168a169c687037d)) (q (w 0x1242f6415782ae 0x18542cf861f05ab 0xae015863c85bf 0xafa171c8050b85) (w 0x18f4146800f0a62 0x168a007c3010292 0x3bc0aa428d83fe 0x5562e081ca81df))) (q (q (w 0x72e306845b0c29 0xafe30681e50c29 0x174a095c1b10255 0x11542da407f80fe) (w 0x5542e141b18b72 0xc1613881be82ab 0x136023883f0099 0x1eac0a2812d0379)) (q (w 0x10f419380691136 0x32c11d8030825b 0x32e3fc85d28063 0x92070c35d01c1) (w 0x16fc25d85ad01d2 0x3a616085d8804b 0x5162f782490ab5 0x712054c0a90215)))))) (q (q (q (q (q (w 0xc340e641bd85e2 0x92631d8060839b 0x150a06cc32101b1 0xa9421e85050726) (w 0x69411142c18ca2 0x1b5c0ae82c1046e 0x944b085bf061a 0x175c4b0819e8447)) (q (w 0xc8e4b081be8583 0x88c01282c10bb1 0x67c2eb42238bc2 0x88c182419f8bb2) (w 0x96a111c02512c2 0xc2418082bd051e 0xe2c11c831d0156 0x12f42d681c70422))) (q (q (w 0x16fc1cc894d0ba6 0x115422d849312c2 0x177c11181a50bae 0xe42108c0250646) (w 0x11c0c382a50e36 0x17540d289610552 0x9413886310422 0xc42d641a58646)) (q (w 0x88c2ef85bf034a 0x17ea018c2110baa 0xc415c40bd817a 0x193c14b82e4834b) (w 0x8942d14211887a 0x89648085a28447 0xc0c3b68721030d 0x2cc18788988473)))) (q (q (q (w 0x1f8414e805a84b7 0x10f4187825b0a1e 0x96e31881be80b7 0x1b042d681a50195) (w 0x2a2018c5bf0062 0x6e4098405580aa 0x5fc03440a983fe 0x1a61a486d70e5a)) (q (w 0x5fe302823b0af9 0x696175883b1069 0x1961838065054d 0x14c0fb808103e9) (w 0x56c0858029026a 0x14e17881988053 0x168a040c1e50b2d 0x9b40bd41b98e3a))) (q (q (w 0xd741a5879e82f7 0x7d6476857283cb 0x168a09bc1370b45 0x5bc2d1417182e2) (w 0x4fe09f85a282df 0x168a038c0710b45 0x4e42d141438286 0x1b603685a28273)) (q (w 0x168a0d1c1a30b45 0x6d42d141a7834e 0x6a60d485a2836b 0x16920b6c16d0b45) (w 0x19c2d141f78322 0x6860d085a280cf 0x168a039c0730b45 0x1bc42d141ff8dde))))) (q (q (q (q (w 0x7c60f885a284db 0x168a147c6f30b45 0xfec2d14297905e 0xa9e41a85a2853b) (w 0x168a15ec6a50b45 0x6bc2d142c1862a 0xbae44685a2835f 0x168a183c8910b45)) (q (w 0x1e3c2d141ab8356 0x7ee0fd85a2861f 0x168a18ac8450b45 0xc942d1431d90e2) (w 0xc9e31785a2864b 0x168a194c67b0b45 0x21042d1432b8b4e 0x85610a85a2865f))) (q (q (w 0x168a19ac8e70b45 0x644135433792fe 0x94e12985a284d7 0x1a20c4c1890b45) (w 0x6440a340698322 0xd1629385a2828f 0x168a1a4c3510b45 0x209c2d1434b8f82)) (q (w 0xd463f785a2869b 0x168a1afc8330b45 0x7242d14365904a 0x94612885a28393) (w 0x168a05dc0bb0b45 0x63c2d140198032 0x5e00b85a2831f 0x168a0a9c1530b45)))) (q (q (q (w 0x1b6c2d1417582ea 0x2de05b85a286cf 0x168a064c0c90b45 0x98c2d1422b8456) (w 0x9d613a85a284c7 0x168a150c1910541 0x6c2d1408b8116 0xa4e14985a28037)) (q (w 0x168a050c1910141 0x3442d140cd819a 0x1ae03585a281a3 0x168a14dc29b0b45) (w 0x542d143699256 0xa8e15185a2802b 0x168a159c2b30b45 0x93c2d142098412))) (q (q (w 0x59e0b385a2849f 0x168a1b5c6a90b45 0x4ac2d140e781ce 0xfe01f85a28257) (w 0x168a04ec09d0b45 0x7c2d14107820e 0xe601c85a2803f 0x214a0a0c1410b45)) (q (w 0x26c2d1436d8322 0x8601085a28137 0x168a0afc15f0b45 0x644096406580ca) (w 0x13602685a2825b 0x168a0c8c1a50b45 0x5fc30140a98152 0x6960d8835a82ff)))))))) (q (q (q (q (q (q (q (w 0x165c2cd896d04f1 0xc42c741b18062 0x16fc13882ee84f3 0x71c0ec832886b7) (w 0xc2c17885bf0d62 0x7bc04e86d702ba 0x9e41ad830d04d6 0x16fc4b080c283b3)) (q (w 0xb420ecc1d90187 0x844197426b84e2 0xbb414885d48423 0x9ac15c85d30422) (w 0x245a168c1d904f2 0x52417682f30202 0xb442ea85d106ba 0x76413582b90ba6))) (q (q (w 0xa4408641018bbe 0xfc4203864f05da 0x4d4231806907c2 0x7642ef85d50bae) (w 0x34a080c26b0202 0x15e408a85630b3a 0x34e0f784930476 0x52615c818d0ba5)) (q (w 0x175413c839901a6 0x177c2df81010bc2 0x406181821081a7 0x6fc138805b039a) (w 0xa8202dc27901a6 0x7dc498811f0606 0x34c02d81bf0166 0x1ec4172405b84f2)))) (q (q (q (w 0x4642bc8313086a 0x17843188303065e 0x16c0df82710b7e 0x6fc13980d304f2) (w 0x77c2eb405b89da 0x33e067858681a7 0x16c0e6c27d0609 0x7de142805a83b3)) (q (w 0x8462cb84550b35 0x8ee16784430301 0xbf4156833708e9 0x12bc02d426b887e) (w 0xbb40d9874684e3 0x10c0f681028367 0x104401f83b10162 0xa3409881b3012e))) (q (q (w 0x56c06d830905da 0xe641ac8979049a 0x173c2e1831d05c6 0x764135830d0476) (w 0x1714231834500b6 0x9c42e980ad03ee 0x1b1c21940438b1a 0x10c065858e812f)) (q (w 0xb4197404384e2 0x208a016c8cd0516 0x4540168329016e 0x25e405282e2805b) (w 0x2de2e185d30ac2 0x21a43138427012d 0xc7c1cc80b7005a 0x27403985c30b9e))))) (q (q (q (q (w 0x764186823b0086 0x7bc02d84af0ba6 0x4542fb8588805b 0x2de302831f03ea) (w 0x1cfc2bc81150305 0xb40e380b70baa 0x10c0f784af0ba6 0x76402d830d0476)) (q (w 0x16c3b181f704e6 0x10e0db8064805b 0x12bc2e989490b7d 0x23342bd406580b6) (w 0x12bc14540b78402 0x46419783b9016e 0x1c240c0830300ca 0x16c167826b09e6))) (q (q (w 0x34a016c1d9005a 0xb6016805b04fa 0xb402d827d04b5 0x17541ae800e805b) (w 0xa5419f400f8bbe 0x257408a85630252 0x177c2ea835d0602 0x174c2c7807303de)) (q (w 0xb425c802d004a 0x19625c802c80b7 0x17542ed81950ba1 0x19402d85d30bbe) (w 0xb4012858e80b7 0x177c08e82f4816f 0x2dc065c1ef0ba6 0x7c202dc06500b6)))) (q (q (q (w 0xee01d81710412 0x91c44d8491040d 0x57c25c81310ba6 0xa7c2e940658026) (w 0x19603284b90bc2 0x7bc03281150b39 0x7942e940658bbe 0x4c0af84b90262)) (q (w 0xd3c2f04013805a 0x175403285790026 0x16fc02d802d0bbe 0x7bc17a4013816e) (w 0xb425c85d3023a 0x4e2ef80b70026 0x16fc00980330bb5 0x1a41f0889e8067))) (q (q (w 0x12e42e981730b7e 0x177c01980130baa 0x12e40654013805a 0xb4012858f0026) (w 0xc0c08f80a08027 0x4c0bb802c804b 0xce12a85d48027 0x4e01684ad0025)) (q (w 0xb4a016c0810b31 0x3a42ed405b8026 0x1762032c01302fa 0x79a034c5db08a6) (w 0x20600986870026 0x196040806502ed 0x45425c807f0af1 0x12e403a85d280ff)))))) (q (q (q (q (q (w 0xc8c31480e100fe 0x163c2ef85bf03de 0x1d62ea80130062 0x1d403fc177033d) (w 0x174a03ac0130d0e 0x12e4181832f04ca 0x158c19186290c26 0x177c0328013023a)) (q (w 0x1fc03a80310b1e 0x176403c80130d0e 0x1762032c0130d0e 0x4c314407588be) (w 0x12b4032401380b6 0x6743e740138026 0x844177405b84ba 0x26a032c0310b1a))) (q (q (w 0xd1c09f832b020a 0x3fc07585030012 0x1e6194807301fa 0x1fe2ea88cd0295) (w 0x174c03c88cd01a9 0xc340c78251097a 0xca406d82f700e6 0x19400985ad0192)) (q (w 0x20600985ac80cb 0x8940d582990135 0x45c0758009027e 0xcca04dc32900e6) (w 0x26c03188cd00b2 0x62404080c90652 0x9ec01880650b1e 0x4c36085ac8063)))) (q (q (q (w 0x202018c03100b3 0xc601880638976 0xc425880130349 0xc7c10f886c80cb) (w 0xc403287628137 0x6c2018c031095a 0x782032c0810962 0xc4039802105ee)) (q (w 0x204064832901b6 0xc604086c100ca 0x16ac2dc80070b6d 0x79a003c0130062) (w 0xc4003806585ee 0xc63f286a6800f 0x9e2003c063000d 0x1fa05bc0810962))) (q (q (w 0x404194829300f2 0x2dc04080c9087a 0x17f203cc007035e 0x170c02b81bb0136) (w 0x174c29782a50296 0x1fe25e822305ee 0x80c0d4409b80e6 0xadc15a826700fa)) (q (w 0x1e404d8303030e 0x2dc0398081000e 0x4067861e80f3 0x14bc07582a502fe) (w 0xca401d80730012 0x1e405b81550192 0xec07c808105ee 0x20405b80c90652))))) (q (q (q (q (w 0x21ca01dc081097a 0x12f4433828b04be 0x840c3832f055a 0x324194803b0606) (w 0x2dc0398081000e 0x8e403f403b80f2 0x20400380790076 0x20425880b700e6)) (q (w 0x20425d80810d82 0x4c0ef85b4800f 0x4c4b7403b800e 0x34c00340138076) (w 0x21a003c01305ee 0x4e0028003097a 0x1a01dc1df0b2d 0x1fd4173400780c6))) (q (q (w 0x1e00380c280f3 0x1a03ec93106a9 0x874003c05900c6 0x18e0e7800680b3) (w 0x1a03fc1d1000d 0x8fc003408183a6 0x26e11e8006810f 0x1a05bc16f000d)) (q (w 0x3b400340c381ea 0x32e07980068193 0x1a067c22f000d 0x8c400340d58466) (w 0x3a6122800681c3 0x1a075c235000d 0x5b400340ed82ca 0x3d60ea800681e7)))) (q (q (q (w 0x1a07cc243000d 0x1b7400340fd8452 0x40e3ea80068203 0x1a082c7d7000d) (w 0xb2c00341178cee 0x57e427800682ab 0x1c1a0b2c2c1000d 0xbac003416d80b2)) (q (w 0x5c618a800682df 0x1a0bec325000d 0xb34003417f864e 0x60e35680068303) (w 0x1a0c3c817000d 0x238c0034189903a 0x67619a8006832b 0x1a0d2c8d1000d))) (q (q (w 0x14cc00341a99296 0x51e0a380068357 0x1a0d7c349000d 0x24a400341b1865a) (w 0x6de1a680068367 0x1a0ddc555000d 0xcec00341c78672 0x7461a88006839f)) (q (w 0x1a0e9c35f000d 0x28c00341d586ca 0x7260e480068147 0x1a05dc0bb000d) (w 0x534003415382a6 0x7661098006829b 0x1a0efc367000d 0x7e400341e18682))))))) (q (q (q (q (w 0x7b6134800683cb 0x1a0f7c22b000d 0x1e3400341f184ea 0x346068800683eb) (w 0x1a035c06b000d 0x5400341f78536 0x7e61518006802b 0x1a101c829000d)) (q (w 0xdac0034207849e 0x4ae09580068413 0x1a00fc01f000d 0x10400340398072) (w 0x84e47a80068083 0x1a077c0ef000d 0x55c00341418282 0x58602c816082af))) (q (q (w 0x1a0ebc1d7000d 0x164014400782d6 0x16614781308053 0x606101816b8302) (w 0x151c3bb80db008e 0x87e49a85d2843b 0x15e0e5800100ad 0x320e5c5cd037d)) (q (w 0xb84042830b016a 0x754219820303c2 0xc3405b886b02ae 0xb5c1b4400d8492) (w 0x34029408580e2 0x14e0c981e6801b 0x4e409840b5816e 0x354004826301f2)))) (q (q (w 0x1ac05a81550406 0x6660cc8139801a 0x9844b585510ba5 0x207c11089691282) (w 0x66605b81390332 0x6642f281ad0bf9 0x7ba0ccc139016e 0x17ac0df819305fe)) (w 0x80c09880eb0272 0x340cc80d501f2 0x273 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1035928528602734689),(3,1058445979601313907),(5,128658498511049),(6,5030631862445970836599073259020334),(7,9150593930105233006670),(9,13893034119),(10,129202750808110),(11,8486322025807008301102),(12,72846304045474638944608302),(13,1085496718316118062),(15,14429708334),(16,1058469619772219438),(18,5132063720829809780794782089371695),(19,117659958239246),(20,4206321549807121063958),(21,36876702128279316907876383),(22,1053968767246032926),(23,1499246),(24,70730646913613842355404934),(25,138554573062350),(26,131956831371311),(27,14027415695),(28,9150625486642531426350),(29,1035914783901474846),(30,1053956125547126926),(31,9187564030580252352558),(32,8523359626942741372974),(33,1085481321864765486),(34,4746653364357694273700359213137934),(36,68726658031647),(38,614091104866986619638005358607),(39,113259361722383),(40,97318255845422),(41,16108044518),(42,43434400538631),(43,74962034928284576781484143),(44,810742502336348206),(45,9335151512112833700045),(46,1013431426086387854),(47,463918595677175822),(48,15704416366),(49,12282405043),(50,131957100691639),(51,87420772114478),(52,16108044399),(53,1035941725963640878),(54,87420772081710),(56,113809051148334),(57,113810124955694),(58,15704383535),(60,76171219020335036124225678),(61,9298276029016866521177),(62,126457662562351),(63,12148170899),(64,12148170866),(66,8634008568385221222446),(67,16980091061),(69,8892371099300633321518),(70,134702389682331),(73,9335174032310597853400),(74,711654513434615946),(75,8670987621626152714322),(76,65289853400927223210492040),(77,12685058205),(78,8671005642624014049326),(80,626472622171607629907098492975),(81,139104060088490),(83,1116996623853338792),(84,9187564032779745656878),(85,563017031416119393),(87,1085481321059459118),(88,9187577554574280925337),(89,1139537164663234671),(90,131956831772718),(91,15771983918),(93,1139543212648316974),(94,1035883995830911000),(95,1134992876125446204),(97,10671579275),(99,1053959974374236186),(100,10671595675),(101,10671579283),(102,70730646882074902947684398),(103,12617924778),(104,8670663344861400154158),(105,15436038191),(106,12617859226),(107,8892384605152250298575),(108,68009604453651418717520008),(110,1139543210299138205),(112,12617924762),(113,70730646945142892467445960),(114,74961665921305921570136086),(115,579424250590500499239677583406),(116,16980091037),(117,11946770586),(118,11611234350),(119,12147990675),(120,8892344074404871397580),(121,11476754478),(122,12282388627),(124,16980091053),(125,128656686366774),(126,12684976283),(128,16443154602),(129,139103993299117),(130,139104932823221),(131,1040424983082360878),(132,9150593952644885831760),(133,2080555022),(134,933974),(135,4612235520809684410394),(136,8264852980289631871006),(139,10671579270),(141,74962403881174953736159346),(148,100065759387671),(149,1085493966248714286),(150,5132063720829809807805934358913071),(155,100616656707630),(156,5132063720527393853933044110671918),(157,9335156013512968044752),(158,117661637206151),(159,100616522227758),(160,8671005642622873157678),(161,127004801294382),(162,9298086833846011289622),(163,57128497300358411217584175),(164,66528104685660),(165,1117019163707097185),(166,129203958825006),(167,563008782595235866),(169,1139543212648120366),(170,93468824330354),(171,129202952192046),(172,2039910),(173,2080587798),(175,12617859219),(176,34457595840204629247967238),(177,8560329705973458714759),(178,819739803905843246),(179,1085496714423746606),(180,121509860958346),(181,810741401750978606),(182,1008893738108371040),(183,76171219011297048127651886),(184,1058470171071561774),(185,138546586067031),(186,1085494515199189038),(187,1892466),(188,9335169526510873321587),(189,4464575984433388511257),(190,1098981673037348910),(191,129203757498414),(192,93468824289326),(193,12416622762),(195,100617327837352),(196,914334089859023004),(198,66526963794007),(199,1058470171138678830),(200,69520872489714884996612142),(201,1917051),(202,139100369076378),(203,1139543212648169641),(205,463901001343385614),(206,103365704048686),(207,15705358458),(208,94019452526638),(209,96768433111086),(210,16980091048),(211,96768164479022),(212,10537361542),(213,12684951709),(215,8670793958046955520046),(216,846777345595490438),(217,1135006074090520730),(218,132503030800430),(219,1058459174411952174),(220,936862535503831086),(221,129207784521867),(222,128658297176179),(223,999534),(224,581901340000755290431814746247),(226,128658297176186),(227,100616723710066),(228,129758144512046),(229,15704973422),(230,16712073446),(231,846776797584769139),(232,8670987631523972481070),(233,129205233991726),(234,129204562903086),(235,1058393744879239199),(236,139103993348269),(237,2080612366),(238,118211325321263),(239,129204428587054),(240,819748601005752435),(241,8744698040578771058832),(242,1139510772894089331),(243,131957100691578),(244,1121525514932789455),(246,139103321907373),(247,1058470171071815726),(248,8670866018390040985646),(249,4888640140846853638393573965955241),(250,139104597278877),(251,1135039063265132590),(252,1139534412393635886),(253,101716235460654),(254,8892344070006086434985),(255,130303738888238),(256,114363102060679),(257,12148097178),(259,1139497026381037614),(260,94018043166766),(261,74962293200720958181728424),(262,8892389116998886039767),(263,74962293205220159091564751),(264,1080990365010223134),(265,100617327558790),(266,579425459516324605921326055470),(267,117651435413530),(268,1135037413930401981),(269,68727597850734),(270,765659769100156959),(271,117659959279642),(272,128653464657950),(275,1139531665762771132),(278,1139531664017686696),(284,623996742093032377857737351310),(288,544983387358937113),(292,131957100691571),(293,131957100494963),(297,1085468126920122414),(299,8188207151),(300,103916265373864),(301,15436726394),(304,1761403),(310,103915459821614),(311,1139527816330846322),(318,2039931),(319,1035941169899167766),(322,2039918),(323,8187928623),(324,138548666654744),(326,1121528812326428718),(327,93469830922286),(331,1049465718582886446),(334,8892380109248801128494),(339,8486322022506594091054),(340,2080587790),(341,72541157532074942533394454),(344,4888645093211510583189242364878991),(345,72846525437937515333238830),(347,9335169526511208890573),(348,1761394),(349,15436726387),(350,8634008580481258438702),(351,1117021365884354675),(353,8892398120348642025670),(354,132503030833198),(355,1024110),(356,138555109105784),(362,9150512870810706599967),(364,684613671532027926),(365,138549069201438),(367,9298276034513888067704),(376,1007731),(379,1499259),(380,15705333875),(381,134705409581170),(383,15235178610),(384,6510313560),(386,16108011642),(387,132503232192558),(389,1117019165787865203),(390,15436898419),(391,792727003308638254),(395,121510196109427),(396,9003029042994028437618),(397,74962293200719307437891782),(400,123709622419609),(404,932332544376094766),(407,936862535235395630),(408,119311374639250),(417,15704481907),(421,8597218666330316947502),(425,123709622509772),(426,942190),(433,128658297176175),(438,131953677164591),(476,138553297805468),(484,15235178663),(622,8670983143871089336523),(633,136904298930380),(654,1116976278189826070),(667,963870386419859479),(668,9335065932723656450247),(671,130307833077937),(676,963857739552661584),(681,76170591479696929353261116),(701,932332544376094855),(704,1053968767111782428),(706,968387730009702535),(728,16913350779),(742,15704973435),(767,1080990369439408224),(777,15705161839),(779,1135035764393869423),(782,132505983885488),(788,15705358447),(792,15436726383),(802,1859799),(811,139103322218696),(831,9298244509318241820880),(833,9298244509318174343337),(845,138553498763357),(848,1040445877024710791),(853,86871888846983),(855,128653062004760),(864,1499250),(872,1035945026109628550),(873,129207784136843),(874,129207784038539),(882,2040035),(895,1085481323139809415),(900,1085491220020134095),(906,623996742093032377854448730280),(914,623996742093032377856596476104),(934,130307229155533),(945,2039922),(949,1053956675907190982),(955,47832447049742),(964,544983389170819097),(969,4381495706021261461097490666356870),(974,68724979916829),(984,132506990485703),(1000,1085496717980852429),(1017,8486515703133926711498),(1018,9298244509318241714379),(1019,1139543212648243404),(1039,128655075270710),(1074,1049465171377447046),(1077,129207784546474),(1081,76170628643448889009602715),(1092,9298244509318241452204),(1097,1139540462124204220),(1114,1053956125748215946),(1117,9150287688078343987231),(1132,1053929179525505054),(1140,128658296397871),(1147,1035951073422860384),(1153,1085496716705767594),(1159,9187577559522083152025),(1166,1085495068646301872),(1167,129206173704365),(1180,9335137985368885264541),(1183,128657893843040),(1184,128656685883470),(1186,1134993974026280990),(1190,68727597703255),(1194,9298244509318241558704),(1198,10469777501),(1201,111608819621914),(1204,136355146326136),(1205,128658296496230),(1213,4612231017210728382493)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568015 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x80c004807102d5 0x1ac05a815582aa 0x4e4019400d801a 0x2dc124400d801a) (w 0x4c417f81d88067 0x1aac07480cf0102 0xaa40238141029a 0x174a09cc58f01b6)) (q (w 0x177c09c82b902e6 0x3418282f1016a 0x5c2006c3050326 0x75c086416b8da6) (w 0x8841308216821b 0x174a0b9c1bf103e 0x43449f419983ae 0x16542d981bf05e2))) (q (q (w 0x76632281f6835b 0x3600685ff0359 0x5960b5816502e1 0x6a2006c1cd0019) (w 0x55a00ac095002a 0x56c08580db008e 0x16401b81968217 0x10f40a980a30262)) (q (w 0x124c0554059816e 0xc3421684350bc2 0x2dc2ef812b00b2 0x2ae006810d0147) (w 0x2ac2de83990291 0x3409580590146 0x137c2f040a38bbe 0x3409580590146)))) (q (q (q (w 0xe6404b40a38b1e 0x174c3b185bd063e 0x2ae05b86e5095e 0x25142d0831f012d) (w 0x12bc2e980ab03ae 0x2dc05187630dca 0x1754006812b00b2 0x28e1868164801b)) (q (w 0x24e2055c00d033d 0x81c13780710dfe 0x64c055410d81d2 0x4c0a5400d801a) (w 0x5c4001814a8157 0x11c0a640038156 0xc340fb81a503b6 0x25c18f85f08157))) (q (q (w 0x2ec302869b097a 0x6a4067857d0156 0x4c0c781af0426 0x165418680b7001a) (w 0x5ac36a8156812f 0xc34001809702e2 0x25e00686c1001a 0x2ae0098001057d)) (q (w 0x25c00980570395 0xd740154057801a 0x173402b81c48057 0x67202bc00d012e) (w 0x15a04bc13101f2 0xc2a006c00d0962 0x2ee0068057803e 0x274068806d02ad))))) (q (q (q (q (w 0x177c00f854881a3 0x1cc0f8832f05da 0x5262ea800d013a 0x111448f81690a0d) (w 0x33c04082fb0262 0x6341644153834a 0x23dc163415b84b6 0x54c34d815b0c0a)) (q (w 0x5ac004806d029a 0x324065830f0292 0x174c05b809d01a2 0x2ee05d800d003e) (w 0x6e407182270569 0x52603988b5003e 0x22d40a4853f1125 0x7c0398031010a))) (q (q (w 0x1ec4b181b8810b 0x7c084830105da 0x32406d85d30d36 0x7419480fd010a) (w 0xaf400f80730062 0x3405d806b019a 0x64c05d81c50baa 0xc055407b8176)) (q (w 0x392001c6c1061a 0x5b4194809f0172 0x4c36080030be2 0x1b40894003803e) (w 0x6f2055c14b018a 0x1b409f86c102fe 0x2ac06180cb0012 0x19c10940ab8006)))) (q (q (q (w 0x19e0ab81d500da 0x2ac47b81b70395 0xe03d800d0006 0x55c15e801d0061) (w 0x7c039806b0652 0x7405180d0803b 0x2ae1b1828480f7 0x34001801d00f6)) (q (w 0x10b40ff81e28173 0x77c0a680b7061a 0x77c19780770ec6 0x21203bc07303e2) (w 0x160205dc00d0186 0x174c1aa8617021e 0x3f405d8763003e 0x36c0018077019a))) (q (q (w 0x3405c80c30192 0x1d8a006c00304fa 0x71400680030146 0x12c4001827d001a) (w 0x137418540038006 0x2472006c4fd07be 0x7dc18380778696 0x7241018037001a)) (q (w 0x28c0ab81d30866 0x92405cc30d016e 0x14e43b540bb8006 0x326181817901e2) (w 0xc05c830b0176 0xd5c36881fc81cb 0xbc407281c481e3 0x1d32072c0030172)))))) (q (q (q (q (q (w 0x11d4432844f01ae 0x1c40d0805102de 0x2ec18182390636 0x39407680030172) (w 0x1c540a881a681cb 0x3940e241099112 0x39600180b905e2 0x25c18380c901e1)) (q (w 0xd4c00280910112 0x78410180eb0616 0x22600180b902f2 0x246314821b0bc1) (w 0x3942ef80bb0112 0x652044c0030172 0x1542e840978102 0x69a02ac0ad02c2))) (q (q (w 0x1ddc02a80470266 0x2e60f9891c80ab 0x1562e980550b59 0x6fa05dc1b50572) (w 0x2e41b180bb0442 0x2dc04b8131036a 0xc05a82b901da 0x236402f40978112)) (q (w 0x11c01385970b22 0xc38a81090172 0x8e40e240278ba6 0x16c4013805100bf) (w 0x3b405a82b9012e 0x25e0448003016e 0xbfc0f786d502a9 0x3ac10180f90262)))) (q (q (q (w 0x7da05ac15701aa 0x25c07580b505fe 0x1ac0aa40b58112 0x2d605a80528173) (w 0x11dc17680550089 0xd2c02381ef01ce 0x60400b82b905fe 0x2e405a812b060e)) (q (w 0x22404b820301d6 0x1c414082e8802f 0x14430e8724808b 0x35c11c82770e12) (w 0xc0c18580c90636 0x71405b80030066 0x70a019c0b70686 0xa3c0ef86ab0246))) (q (q (w 0xeac0e840558282 0x15401b800d07be 0x7dc0fc830b09ba 0x3618681c90866) (w 0x3fc170809506ad 0x83410782a7062e 0xc0c159830b008a 0xc21981c9001a)) (q (w 0xc2a006c06b061a 0x92404880030192 0xcc00b85df001a 0x3405181c4801b) (w 0xeac0fa400d85e2 0x57c06780f7011a 0x3409c80168067 0xc8404c4037816e))))) (q (q (q (q (w 0x70409880a7055a 0x5fc13685370022 0x7640a0828f0322 0xc08582a9008e) (w 0xdc00a80b701b6 0x33a008c06b002e 0x2dc006801105fe 0xb6a008c03703ee)) (q (w 0x4601b80110422 0x36438483b90045 0x1aac04a81270642 0x60c067809b03d6) (w 0x1dc18381b50102 0x4ac02c89030086 0x5c00180b70022 0x14c008c06b001a))) (q (q (w 0x5f409d87b0802b 0x1aac07b83210516 0xc0c08682b7024e 0x9a011c0030572) (w 0xc6c011823900a2 0x5402183030572 0x5c00180ed01fa 0x8e008806b001a)) (q (w 0xc6404783310e11 0xc1c04081010236 0x8c00a80770572 0x5c001801107ce) (w 0x3415c4011801a 0x16b40cc858e801b 0xd8c0b9400d801a 0x5c06d8011001a)))) (q (q (q (w 0xb7427e83de801b 0x560ab81d30023 0x5402a80110065 0x7dc15784f3088a) (w 0x10cc43581c90146 0xc34001800d016e 0x16a008c2f103ce 0x5627984d1099a)) (q (w 0x4c4188890f024d 0x5e08283df03ea 0x104405480b1024d 0x195c1d283db007e) (w 0x5404980170756 0x440958003001a 0x5e257800c802b 0x2dc03b8203060d))) (q (q (w 0x38c005867e8047 0x1fcc26887f48017 0x2e181800b0e12 0x44001800d002a) (w 0x9640c44017802e 0x1c241d3833d09b2 0x7a401188730566 0x2dc219886b0392)) (q (w 0x34181828d002e 0x44095830d0006 0x28c0de4011802a 0x3600687630022) (w 0xf24067401180ae 0x70c081826d03ee 0x77c197805d0606 0x2dc0f8817f029a))))))) (q (q (q (q (q (q (w 0x79a00ac11f00e6 0x3f40c980850472 0x1ac00e8015019a 0x5e006800300e6) (w 0x2942ef836104fd 0x54c31881bf0512 0xc3c036814d023a 0x3440b880cb0012)) (q (w 0xc05b809d0b5a 0x44006801f0ba6 0x5c0e28011802e 0x5ec08e86ae8047) (w 0x25a44b58941103e 0x7c2e980030046 0x460068011002e 0x5aa00bc07b0019))) (q (q (w 0x2743728017002a 0x560018011001a 0x54055801d0019 0x2c12440178022) (w 0x3343b180fd010a 0x340618003003e 0x2ac00b8011002a 0x1782005c011002a)) (q (w 0x17642e88579029e 0x4dc0fd8204801b 0x3a404380950262 0x1e4a008c0b7019e) (w 0xf7c04181830772 0x49404a80f70262 0x5618181210642 0x5405781ab024d)))) (q (q (q (w 0x62c00881f704a6 0x63c10981af019e 0x1b0418681c910d6 0x2dc00580030042) (w 0x84c18686d48023 0x840ab81d5038e 0x5605b800b0006 0x2c0b5830d0d81)) (q (w 0x194008c0150022 0x12f400540158016 0x21940288476802f 0x4c07980170062) (w 0xc181831b0016 0xb140c380ea802f 0x5c129820b08ee 0x7600183030016))) (q (q (w 0x5400e84b10015 0x72c00540238022 0x8e008802306c6 0x442e680170389) (w 0x4c200bc00b002a 0x9e0f680cf010e 0x9c154804700bd 0x36c01685cd04a6)) (q (w 0x5c00a86c10046 0x46001800b0022 0x18c07a8307061d 0x2c00b80150022) (w 0x4600584b10046 0x44005806700c9 0x30c0108008802b 0x4c10a40178196))))) (q (q (q (q (w 0x79a009c0c3003e 0x5436082f1002e 0x56008800b0006 0x173400a801d0389) (w 0x56008800b00ce 0x5c00980db018d 0x1b040088015003e 0x2c258800b0006)) (q (w 0x1a405b80608007 0x2e0018177016e 0x174c2c7821d0b59 0xffc0d140118972) (w 0x440014013830a 0x80c098400b8016 0xa74174401183ca 0x50c1418071080a))) (q (q (w 0x5e2a985e0802b 0x16f42ba897b0b65 0x5c45d401d8b76 0x4c4077801d0b1e) (w 0x174c11b80ed0116 0x7605b82f90972 0x11d41fc82c30431 0x1e2010c303123a)) (q (w 0x84028803d07f2 0x824070801d0606 0x22c0988195002a 0x2c05b82f90006) (w 0x54104807f01da 0x2c001808b0262 0x5605b82f901da 0x4c200ec1b50d05)))) (q (q (q (w 0x3b40ca84b90032 0x187c16a86148043 0x8dc2c7809b017e 0x8400e813101c2) (w 0x2c05b82f9002a 0x3200ec0ed0006 0x362c7857901be 0xd0c2d0802b0c09)) (q (w 0x176402485d08043 0x5142d040238b1e 0x48429b81230046 0xae2068162804f) (w 0x4442bc80df018d 0x167c0268776805b 0x195c06e80fb005a 0xe4c10481430056))) (q (q (w 0x64098822d00fe 0x2c00184b90ba6 0x5405b82f901da 0x8c0104019803a) (w 0x12e42e982df004e 0x2dc00a80190006 0x2dc00a8019001a 0x11041588016801b)) (q (w 0x4c4183800702ce 0x55c0e98203046e 0x2c0ba80110bbe 0x2552003c00d0006) (w 0x3541018307052e 0xc00681750022 0xc0bb800b000e 0x36c25c821e800f)))))) (q (q (q (q (q (w 0xc25d80070006 0x5da003c003095a 0xc076800b8072 0x9b406a400d800e) (w 0x4c0e7401180e6 0x7c02081e503ee 0x92c0018007001a 0x3400f80410022)) (q (w 0xc0bb8003000e 0x34097800a801b 0x22006c0070006 0x30c00180ed020e) (w 0x2c009c0070196 0x12b40038003001a 0x6c020400b8006 0x184c030400d803e))) (q (q (w 0x1040768011001a 0xc0208013003e 0x5dc0058007003e 0xe00184bb0006) (w 0x1742003c2f101a6 0x2e1788003050e 0x1a006c4ad000d 0x49416c40118972)) (q (w 0x1ddc0258557001e 0x2b416783ed0006 0x494050400f8bbe 0xd742b185d50606) (w 0x4e2ef800306c2 0x34005800f000d 0x16b42c780110ba6 0x17544a685de800f)))) (q (q (q (w 0x12ec003400f8bc2 0x5e25e8006802b 0xaea00cc4b1000d 0xbc003401b802a) (w 0x7e15781ba803b 0xc00e836d000d 0x2cc3fb87088043 0x1e743c480bc8047)) (q (w 0x17ec18f80230c1e 0x18342f987d10002 0x118c00c8015061a 0x4f40108003003a) (w 0x600d8007002e 0x7400084bb11d1 0xea000c0070006 0x417b8003002a))) (q (q (w 0x3a40964001800e 0xd5422c85da800f 0x66c2eb40158006 0x25740098300802f) (w 0x1c00580150baa 0x5425685d30006 0x175c2e984ad001e 0x44001835508c6)) (q (w 0xc1aa845f0bb2 0x3e1b681be800f 0x118c0ac81290a39 0xc00885d306aa) (w 0x7c25d830c8023 0x6cc012800e8027 0x2408c80c1028e 0x12c400982130362))))) (q (q (q (q (w 0xc005801105ee 0x184004c0070002 0x26004800300ea 0xc2c281dd06a9) (w 0x5a007c0090002 0x47c00185ad009e 0x7840ae8007095a 0x160008009000a)) (q (w 0xbc410083030069 0xc25680050af6 0x1600380010012 0xc0c12b82ab0c35) (w 0x15ec04f820105e2 0x1c00080030016 0x1400785d30012 0x15ec25d807c800b))) (q (q (w 0x40048005018a 0x1c000811d0006 0xc2a002c001022e 0x1a841748281027a) (w 0x34000800500de 0x2c00380150606 0x1b02002c7630003 0x415c40078002)) (q (w 0x2e00081768013 0x158c15c82410ba5 0x175c09a80050bbe 0x436085ad0016) (w 0x2b401440058006 0x16b42eb80090ba6 0x163c00580030002 0x4540024003800e)))) (q (w 0x177c4ae818c800f 0xae42e980070baa 0x47400080030ec6 0x3000a) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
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
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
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
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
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
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h32 h80 h95 h96 h109 h123 h128 h184
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u59 := (R u123 Z3018 123)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u206 := (R u184 Z3826 184)
  have u210 := (R u184 Z3828 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u185 := (R Z3839 u212 212)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3862 u212 212)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u97 := (R (R Z4066 u32 32) u96 96)
  have u45 := (R (R (R Z4069 u32 32) u96 96) u109 109)
  have u50 := (R (R Z4071 u32 32) u96 96)
  have u114 := (R (R Z4072 u32 32) u96 96)
  have u140 := (R Z3434 u209 209)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3761 u212 212)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have good : Claims4 f s2568015 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u123 Z1383 123),Z2636,Z4138⟩,⟨(R u1 Z423 1),Z1790,(R (R Z2933 u59 59) u185 185),(R u1 Z423 1)⟩,⟨(R u80 Z713 80),Z2043,(R (R Z3225 u125 125) u128 128),(R u80 Z713 80)⟩,⟨(R u82 Z1107 82),Z2268,Z3956,(R u82 Z1107 82)⟩⟩,⟨⟨Z139,(R Z1470 u157 157),(R Z2721 u181 181),Z139⟩,⟨Z518,(R u98 Z1841 98),Z3004,Z518⟩,⟨(R u80 Z816 80),(R u45 Z2077 45),(R u63 Z3265 63),(R u80 Z816 80)⟩,⟨Z1167,(R u45 Z2339 45),Z3980,Z1167⟩⟩,⟨⟨(R Z295 u66 66),Z1534,Z2783,(R Z295 u66 66)⟩,⟨Z550,(R u98 Z1936 98),Z3071,Z550⟩,⟨Z961,Z2166,Z3632,Z961⟩,⟨(R Z1233 u96 96),(R u63 Z2392 63),Z4054,(R Z1233 u96 96)⟩⟩,⟨⟨Z334,(R u98 Z1739 98),(R u63 Z2823 63),Z334⟩,⟨(R u45 Z625 45),Z1997,(R u63 Z3128 63),(R u45 Z625 45)⟩,⟨Z1038,Z2233,Z3924,Z1038⟩,⟨(R u82 Z1316 82),Z2488,(R (R Z4078 u32 32) u96 96),(R u82 Z1316 82)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1404,Z2652,Z4154⟩,⟨(R u65 Z446 65),(R Z1795 u97 97),(R u123 Z2942 123),(R u65 Z446 65)⟩,⟨(R (R Z748 u16 16) u143 143),Z2051,(R Z3229 u128 128),(R (R Z748 u16 16) u143 143)⟩,⟨(R u82 Z1115 82),(R (R u45 Z2297 45) u173 173),Z3960,(R u82 Z1115 82)⟩⟩,⟨⟨(R u1 Z205 1),Z1481,Z2745,(R u1 Z205 1)⟩,⟨Z529,(R u45 Z1866 45),(R Z3016 u114 114),Z529⟩,⟨(R (R u80 Z829 80) u96 96),(R (R Z2112 u97 97) u109 109),(R u63 Z3270 63),(R (R u80 Z829 80) u96 96)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2369,Z4033,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨Z307,Z1546,Z2794,Z307⟩,⟨Z557,(R u98 Z1948 98),(R (R Z3096 u59 59) u188 188),Z557⟩,⟨(R Z967 u81 81),(R (R Z2193 u59 59) u171 171),Z3756,(R Z967 u81 81)⟩,⟨Z1254,(R u63 Z2399 63),Z4061,Z1254⟩⟩,⟨⟨Z341,Z1752,Z2897,Z341⟩,⟨(R u45 Z634 45),(R (R Z2009 u111 111) u119 119),(R u63 (R u45 Z3138 45) 63),(R u45 Z634 45)⟩,⟨Z1057,Z2250,Z3931,Z1057⟩,⟨(R u82 Z1329 82),(R (R (R Z2538 u81 81) u97 97) u114 114),Z4109,(R u82 Z1329 82)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1429,Z2690,Z4158⟩,⟨(R u65 Z452 65),(R u34 Z1812 34),Z2965,(R u65 Z452 65)⟩,⟨(R u80 Z755 80),Z2057,(R u63 Z3236 63),(R u80 Z755 80)⟩,⟨Z1129,(R (R u45 Z2302 45) u173 173),Z3969,Z1129⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z1496 u95 95) u125 125),(R (R Z2750 u119 119) u125 125),(R u65 Z227 65)⟩,⟨Z539,(R (R Z1899 u97 97) u109 109),(R u127 (R u123 Z3051 123) 127),Z539⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z2145 98),Z3321,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1212,(R Z2376 u109 109),Z4039,Z1212⟩⟩,⟨⟨Z314,(R u63 Z1568 63),(R Z2805 u114 114),Z314⟩,⟨(R (R Z588 u16 16) u140 140),Z1959,(R u123 Z3105 123),(R (R Z588 u16 16) u140 140)⟩,⟨(R u82 Z1000 82),(R u123 Z2206 123),Z3866,(R u82 Z1000 82)⟩,⟨Z1267,Z2446,(R (R Z4067 u32 32) u96 96),Z1267⟩⟩,⟨⟨Z345,Z1765,(R (R Z2906 u119 119) u128 128),Z345⟩,⟨Z652,Z2019,(R Z3198 u190 190),Z652⟩,⟨Z1065,Z2255,Z3938,Z1065⟩,⟨(R (R Z1363 u59 59) u155 155),(R (R Z2616 u59 59) u179 179),Z4115,(R (R Z1363 u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z1441 u96 96),(R Z2696 u114 114),Z4162⟩,⟨Z501,(R u98 Z1836 98),Z2992,Z501⟩,⟨(R u80 Z807 80),Z2064,(R u63 Z3244 63),(R u80 Z807 80)⟩,⟨(R Z1154 u151 151),(R u45 Z2332 45),Z3976,(R Z1154 u151 151)⟩⟩,⟨⟨(R u65 Z237 65),Z1509,(R Z2776 u50 50),(R u65 Z237 65)⟩,⟨Z544,(R u34 Z1906 34),(R u127 (R u123 Z3061 123) 127),Z544⟩,⟨Z949,(R u98 Z2157 98),Z3422,Z949⟩,⟨Z1224,(R Z2380 u109 109),Z4046,Z1224⟩⟩,⟨⟨Z323,(R u63 Z1573 63),(R u63 Z2815 63),Z323⟩,⟨Z615,(R Z1984 u167 167),(R Z3123 u128 128),Z615⟩,⟨(R u82 Z1010 82),Z2223,Z3916,(R u82 Z1010 82)⟩,⟨Z1280,(R u80 Z2474 80),(R (R Z4074 u32 32) u96 96),Z1280⟩⟩,⟨⟨Z402,Z1778,(R Z2911 u128 128),Z402⟩,⟨(R Z669 u109 109),Z2031,Z3221,(R Z669 u109 109)⟩,⟨(R Z1072 u81 81),Z2262,(R (R Z3946 u32 32) u96 96),(R Z1072 u81 81)⟩,⟨Z1369,(R u123 Z2628 123),Z4123,Z1369⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u123 Z1387 123),(R u123 Z2640 123),Z4139⟩,⟨(R u65 Z437 65),Z1791,(R (R Z2935 u59 59) u185 185),(R u65 Z437 65)⟩,⟨Z722,Z2045,(R (R Z3226 u125 125) u128 128),Z722⟩,⟨(R u82 Z1109 82),Z2269,Z3957,(R u82 Z1109 82)⟩⟩,⟨⟨(R Z190 u66 66),(R Z1471 u157 157),(R Z2722 u181 181),(R Z190 u66 66)⟩,⟨Z519,Z1850,Z3010,Z519⟩,⟨(R u80 Z818 80),(R u45 Z2083 45),(R u63 Z3266 63),(R u80 Z818 80)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2345,(R (R Z4019 u32 32) u96 96),(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R Z296 u66 66),Z1535,Z2787,(R Z296 u66 66)⟩,⟨Z551,(R u98 Z1937 98),(R (R Z3092 u59 59) u188 188),Z551⟩,⟨Z962,Z2170,Z3639,Z962⟩,⟨(R Z1234 u96 96),(R u63 (R u45 Z2394 45) 63),Z4056,(R Z1234 u96 96)⟩⟩,⟨⟨Z335,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u63 Z2824 63),Z335⟩,⟨(R u45 Z627 45),(R (R Z2005 u111 111) u119 119),(R u63 Z3135 63),(R u45 Z627 45)⟩,⟨Z1043,Z2235,(R (R Z3925 u32 32) u96 96),Z1043⟩,⟨(R u82 Z1319 82),Z2499,Z4103,(R u82 Z1319 82)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1423,Z2678,Z4155⟩,⟨(R u65 Z447 65),(R Z1796 u97 97),Z2947,(R u65 Z447 65)⟩,⟨(R (R Z749 u16 16) u143 143),Z2053,(R u63 Z3232 63),(R (R Z749 u16 16) u143 143)⟩,⟨(R u82 Z1120 82),(R (R u45 Z2299 45) u173 173),Z3964,(R u82 Z1120 82)⟩⟩,⟨⟨(R u1 Z207 1),Z1490,(R (R Z2747 u119 119) u125 125),(R u1 Z207 1)⟩,⟨Z530,Z1868,(R u127 (R u123 Z3045 123) 127),Z530⟩,⟨(R u82 Z906 82),(R (R Z2115 u97 97) u109 109),(R u63 Z3272 63),(R u82 Z906 82)⟩,⟨Z1182,Z2371,Z4034,Z1182⟩⟩,⟨⟨Z308,(R Z1547 u96 96),Z2795,Z308⟩,⟨Z558,(R u98 Z1950 98),(R u123 Z3099 123),Z558⟩,⟨(R Z969 u81 81),(R (R Z2195 u59 59) u171 171),Z3810,(R Z969 u81 81)⟩,⟨(R Z1256 u17 17),(R u63 Z2401 63),Z4062,(R Z1256 u17 17)⟩⟩,⟨⟨Z342,Z1754,Z2898,Z342⟩,⟨Z645,(R (R Z2010 u111 111) u119 119),(R u63 Z3139 63),Z645⟩,⟨Z1058,Z2252,Z3934,Z1058⟩,⟨(R u82 Z1331 82),(R (R (R Z2539 u81 81) u97 97) u114 114),Z4110,(R u82 Z1331 82)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1430,Z2691,Z4159⟩,⟨Z455,(R u98 Z1826 98),Z2966,Z455⟩,⟨(R (R Z776 u95 95) u111 111),Z2059,(R u63 Z3238 63),(R (R Z776 u95 95) u111 111)⟩,⟨Z1146,Z2329,Z3970,Z1146⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1497 u95 95) u125 125),(R (R Z2752 u119 119) u125 125),(R u65 Z231 65)⟩,⟨Z541,(R (R Z1900 u97 97) u109 109),(R u127 (R u123 Z3055 123) 127),Z541⟩,⟨Z917,(R u98 Z2148 98),Z3325,Z917⟩,⟨Z1214,(R Z2377 u109 109),Z4041,Z1214⟩⟩,⟨⟨Z317,(R u63 Z1569 63),(R u63 Z2808 63),Z317⟩,⟨(R (R Z590 u16 16) u140 140),(R Z1979 u167 167),(R u123 Z3106 123),(R (R Z590 u16 16) u140 140)⟩,⟨(R u82 Z1007 82),(R u123 Z2210 123),Z3895,(R u82 Z1007 82)⟩,⟨Z1268,(R (R Z2458 u16 16) u176 176),(R (R Z4068 u32 32) u96 96),Z1268⟩⟩,⟨⟨Z346,Z1766,(R (R Z2907 u119 119) u128 128),Z346⟩,⟨Z656,Z2020,(R Z3200 u190 190),Z656⟩,⟨Z1069,Z2257,Z3939,Z1069⟩,⟨(R (R Z1364 u59 59) u155 155),(R (R Z2619 u59 59) u179 179),Z4118,(R (R Z1364 u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z1442 u96 96),(R Z2697 u114 114),Z4163⟩,⟨(R Z506 u66 66),(R u98 Z1837 98),Z2997,(R Z506 u66 66)⟩,⟨(R u80 Z808 80),(R u45 Z2065 45),(R u63 Z3245 63),(R u80 Z808 80)⟩,⟨(R Z1155 u151 151),(R u45 Z2333 45),Z3977,(R Z1155 u151 151)⟩⟩,⟨⟨(R u65 Z238 65),Z1510,(R Z2779 u50 50),(R u65 Z238 65)⟩,⟨Z545,(R u34 Z1916 34),(R u127 (R u123 Z3062 123) 127),Z545⟩,⟨Z950,(R u98 Z2158 98),Z3560,Z950⟩,⟨Z1227,(R u63 (R u45 Z2385 45) 63),Z4048,Z1227⟩⟩,⟨⟨Z329,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u63 Z2817 63),Z329⟩,⟨Z618,Z1985,(R u63 Z3125 63),Z618⟩,⟨(R u82 Z1011 82),Z2228,Z3917,(R u82 Z1011 82)⟩,⟨(R Z1285 u81 81),(R u80 Z2476 80),(R (R Z4075 u32 32) u96 96),(R Z1285 u81 81)⟩⟩,⟨⟨Z406,Z1779,Z2912,Z406⟩,⟨Z671,Z2039,Z3222,Z671⟩,⟨(R Z1074 u81 81),Z2265,Z3950,(R Z1074 u81 81)⟩,⟨(R u123 Z1371 123),(R u123 Z2629 123),Z4135,(R u123 Z1371 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z1388 u95 95),(R Z2643 u119 119),Z4140⟩,⟨(R u65 Z440 65),(R Z1793 u97 97),(R (R Z2938 u59 59) u185 185),(R u65 Z440 65)⟩,⟨Z736,Z2046,(R (R Z3227 u125 125) u128 128),Z736⟩,⟨(R u82 Z1113 82),Z2273,Z3958,(R u82 Z1113 82)⟩⟩,⟨⟨(R Z193 u66 66),(R Z1473 u157 157),(R Z2726 u181 181),(R Z193 u66 66)⟩,⟨Z522,Z1852,(R Z3013 u114 114),Z522⟩,⟨(R u80 Z821 80),Z2094,(R u63 Z3267 63),(R u80 Z821 80)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2367,Z4028,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R Z298 u66 66),Z1536,Z2788,(R Z298 u66 66)⟩,⟨Z555,(R u98 Z1942 98),(R (R Z3093 u59 59) u188 188),Z555⟩,⟨Z963,Z2174,Z3641,Z963⟩,⟨Z1235,(R u63 (R u45 Z2396 45) 63),Z4059,Z1235⟩⟩,⟨⟨Z336,Z1746,(R u63 Z2826 63),Z336⟩,⟨(R u45 Z628 45),(R Z2006 u111 111),(R u63 (R u45 Z3136 45) 63),(R u45 Z628 45)⟩,⟨Z1051,Z2240,Z3928,Z1051⟩,⟨(R u82 Z1323 82),Z2525,Z4105,(R u82 Z1323 82)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1424,Z2679,Z4156⟩,⟨(R u65 Z449 65),(R u34 Z1800 34),(R u123 Z2953 123),(R u65 Z449 65)⟩,⟨(R u80 Z751 80),Z2054,(R u63 Z3234 63),(R u80 Z751 80)⟩,⟨(R u82 Z1121 82),(R (R u45 Z2300 45) u173 173),Z3965,(R u82 Z1121 82)⟩⟩,⟨⟨(R u65 Z221 65),(R Z1494 u95 95),(R (R Z2748 u119 119) u125 125),(R u65 Z221 65)⟩,⟨Z531,Z1881,(R u127 (R u123 Z3049 123) 127),Z531⟩,⟨(R u82 Z907 82),(R u34 Z2119 34),Z3317,(R u82 Z907 82)⟩,⟨Z1192,Z2374,(R (R Z4035 u32 32) u96 96),Z1192⟩⟩,⟨⟨Z309,(R Z1552 u96 96),(R Z2802 u114 114),Z309⟩,⟨Z562,Z1955,(R u123 Z3100 123),Z562⟩,⟨(R u82 Z997 82),(R (R Z2196 u59 59) u171 171),Z3816,(R u82 Z997 82)⟩,⟨(R Z1260 u17 17),(R u63 Z2402 63),Z4063,(R Z1260 u17 17)⟩⟩,⟨⟨Z343,Z1763,Z2901,Z343⟩,⟨Z647,Z2011,(R u63 (R u45 Z3140 45) 63),Z647⟩,⟨Z1063,Z2253,Z3935,Z1063⟩,⟨(R u82 Z1332 82),Z2594,Z4112,(R u82 Z1332 82)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1436,Z2692,Z4160⟩,⟨Z491,(R u98 Z1827 98),Z2969,Z491⟩,⟨(R u80 Z804 80),Z2060,(R u63 Z3239 63),(R u80 Z804 80)⟩,⟨(R Z1151 u151 151),(R u45 Z2330 45),Z3972,(R Z1151 u151 151)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1499 u95 95) u125 125),Z2753,(R u65 Z232 65)⟩,⟨Z542,(R (R Z1903 u97 97) u109 109),(R u127 (R u123 Z3056 123) 127),Z542⟩,⟨Z935,(R u98 Z2151 98),Z3327,Z935⟩,⟨Z1215,(R Z2378 u109 109),Z4044,Z1215⟩⟩,⟨⟨Z318,(R u63 Z1571 63),(R u63 Z2811 63),Z318⟩,⟨(R u80 Z597 80),(R Z1982 u167 167),Z3111,(R u80 Z597 80)⟩,⟨(R u82 Z1008 82),(R u123 Z2216 123),Z3902,(R u82 Z1008 82)⟩,⟨Z1273,(R (R Z2459 u16 16) u176 176),(R (R Z4070 u32 32) u96 96),Z1273⟩⟩,⟨⟨(R u80 Z387 80),(R Z1769 u33 33),(R (R Z2909 u119 119) u128 128),(R u80 Z387 80)⟩,⟨Z658,Z2021,(R Z3201 u190 190),Z658⟩,⟨(R Z1070 u81 81),Z2258,Z3944,(R Z1070 u81 81)⟩,⟨(R (R Z1366 u59 59) u155 155),(R (R Z2620 u59 59) u179 179),Z4119,(R (R Z1366 u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1447,(R Z2699 u114 114),Z4166⟩,⟨(R Z511 u66 66),(R u98 Z1839 98),Z2998,(R Z511 u66 66)⟩,⟨(R u80 Z810 80),(R u45 Z2070 45),(R u63 Z3246 63),(R u80 Z810 80)⟩,⟨Z1156,(R u45 Z2336 45),Z3978,Z1156⟩⟩,⟨⟨(R u65 Z239 65),Z1532,Z2781,(R u65 Z239 65)⟩,⟨Z546,(R u34 Z1917 34),(R u127 (R u123 Z3063 123) 127),Z546⟩,⟨Z951,(R u98 Z2160 98),Z3561,Z951⟩,⟨(R Z1229 u96 96),(R u63 Z2388 63),Z4049,(R Z1229 u96 96)⟩⟩,⟨⟨Z331,(R u98 Z1735 98),(R u63 Z2820 63),Z331⟩,⟨Z621,Z1988,(R u63 Z3126 63),Z621⟩,⟨Z1023,Z2229,Z3919,Z1023⟩,⟨(R Z1286 u81 81),(R u80 Z2479 80),(R (R Z4076 u32 32) u96 96),(R Z1286 u81 81)⟩⟩,⟨⟨(R u1 Z411 1),Z1782,Z2921,(R u1 Z411 1)⟩,⟨(R u80 Z700 80),Z2040,Z3223,(R u80 Z700 80)⟩,⟨(R Z1075 u81 81),Z2266,Z3952,(R Z1075 u81 81)⟩,⟨(R u123 Z1376 123),Z2630,Z4136,(R u123 Z1376 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1394,Z2647,Z4153⟩,⟨(R u65 Z443 65),(R Z1794 u97 97),(R u123 Z2940 123),(R u65 Z443 65)⟩,⟨(R (R Z747 u16 16) u143 143),Z2047,(R Z3228 u125 125),(R (R Z747 u16 16) u143 143)⟩,⟨(R u82 Z1114 82),(R u45 Z2294 45),Z3959,(R u82 Z1114 82)⟩⟩,⟨⟨Z194,Z1479,Z2736,Z194⟩,⟨Z525,Z1855,(R Z3015 u114 114),Z525⟩,⟨(R (R u80 Z824 80) u96 96),(R (R Z2111 u97 97) u109 109),(R u63 Z3269 63),(R (R u80 Z824 80) u96 96)⟩,⟨(R (R Z1180 u95 95) u119 119),Z2368,Z4030,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨Z300,Z1545,Z2793,Z300⟩,⟨Z556,(R u98 Z1943 98),(R (R Z3094 u59 59) u188 188),Z556⟩,⟨(R Z966 u81 81),(R (R Z2191 u59 59) u171 171),Z3642,(R Z966 u81 81)⟩,⟨Z1248,(R u63 (R u45 Z2398 45) 63),Z4060,Z1248⟩⟩,⟨⟨Z340,Z1751,Z2859,Z340⟩,⟨(R u45 Z633 45),(R (R Z2008 u111 111) u119 119),(R u63 Z3137 63),(R u45 Z633 45)⟩,⟨Z1053,Z2242,Z3929,Z1053⟩,⟨(R u82 Z1325 82),(R (R (R Z2537 u81 81) u97 97) u114 114),Z4108,(R u82 Z1325 82)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1428,Z2680,Z4157⟩,⟨(R u65 Z450 65),(R u34 Z1810 34),(R Z2963 u125 125),(R u65 Z450 65)⟩,⟨(R u80 Z752 80),Z2056,(R u63 Z3235 63),(R u80 Z752 80)⟩,⟨Z1126,(R (R u45 Z2301 45) u173 173),(R (R Z3966 u32 32) u96 96),Z1126⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z1495 u95 95) u125 125),(R Z2749 u119 119),(R u65 Z226 65)⟩,⟨Z536,Z1894,(R u127 (R u123 Z3050 123) 127),Z536⟩,⟨(R u82 Z910 82),(R u34 Z2135 34),Z3318,(R u82 Z910 82)⟩,⟨Z1211,Z2375,Z4038,Z1211⟩⟩,⟨⟨Z310,(R u63 Z1566 63),(R Z2804 u114 114),Z310⟩,⟨Z565,Z1958,(R u123 Z3101 123),Z565⟩,⟨(R u82 Z998 82),(R u123 Z2204 123),Z3854,(R u82 Z998 82)⟩,⟨Z1262,Z2435,Z4064,Z1262⟩⟩,⟨⟨Z344,Z1764,Z2904,Z344⟩,⟨Z650,Z2016,Z3177,Z650⟩,⟨Z1064,Z2254,Z3936,Z1064⟩,⟨Z1341,(R (R Z2615 u59 59) u179 179),Z4113,Z1341⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1440,Z2693,Z4161⟩,⟨Z497,(R u98 Z1828 98),Z2977,Z497⟩,⟨(R u80 Z805 80),Z2063,(R u63 Z3240 63),(R u80 Z805 80)⟩,⟨(R Z1152 u151 151),(R u45 Z2331 45),Z3975,(R Z1152 u151 151)⟩⟩,⟨⟨(R u65 Z233 65),Z1500,Z2755,(R u65 Z233 65)⟩,⟨Z543,Z1905,(R u127 (R u123 Z3057 123) 127),Z543⟩,⟨Z948,(R u98 Z2154 98),Z3385,Z948⟩,⟨Z1218,(R Z2379 u109 109),Z4045,Z1218⟩⟩,⟨⟨Z320,(R u63 Z1572 63),(R u63 Z2814 63),Z320⟩,⟨(R u80 Z608 80),(R Z1983 u167 167),Z3112,(R u80 Z608 80)⟩,⟨(R u82 Z1009 82),(R Z2218 u111 111),(R (R Z3903 u32 32) u96 96),(R u82 Z1009 82)⟩,⟨Z1274,(R (R Z2460 u16 16) u176 176),(R (R Z4073 u32 32) u96 96),Z1274⟩⟩,⟨⟨(R u80 Z399 80),Z1777,(R (R Z2910 u119 119) u128 128),(R u80 Z399 80)⟩,⟨(R Z666 u109 109),Z2029,Z3220,(R Z666 u109 109)⟩,⟨(R Z1071 u81 81),Z2261,Z3945,(R Z1071 u81 81)⟩,⟨(R (R Z1367 u59 59) u155 155),Z2624,Z4122,(R (R Z1367 u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z1464,Z2700,Z4167⟩,⟨Z512,(R u98 Z1840 98),Z3003,Z512⟩,⟨(R u80 Z812 80),(R u45 Z2076 45),(R (R u63 (R Z3247 u59 59) 63) u191 191),(R u80 Z812 80)⟩,⟨Z1158,(R u45 Z2338 45),Z3979,Z1158⟩⟩,⟨⟨(R Z294 u66 66),Z1533,Z2782,(R Z294 u66 66)⟩,⟨Z548,(R u98 Z1932 98),(R u123 Z3068 123),Z548⟩,⟨Z960,(R u98 Z2161 98),Z3613,Z960⟩,⟨(R Z1232 u96 96),(R u63 Z2390 63),(R (R Z4050 u32 32) u96 96),(R Z1232 u96 96)⟩⟩,⟨⟨Z332,(R u98 Z1736 98),(R u63 Z2821 63),Z332⟩,⟨(R u45 Z622 45),Z1991,(R u63 (R u45 Z3127 45) 63),(R u45 Z622 45)⟩,⟨Z1032,Z2230,Z3923,Z1032⟩,⟨(R u18 Z1290 18),(R (R Z2482 u111 111) u128 128),(R (R Z4077 u32 32) u96 96),(R u18 Z1290 18)⟩⟩,⟨⟨(R u1 Z421 1),Z1789,Z2929,(R u1 Z421 1)⟩,⟨(R u80 Z701 80),Z2042,(R (R Z3224 u125 125) u128 128),(R u80 Z701 80)⟩,⟨(R u82 Z1103 82),Z2267,Z3955,(R u82 Z1103 82)⟩,⟨(R u123 Z1382 123),(R u123 Z2635 123),Z4137,(R u123 Z1382 123)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
