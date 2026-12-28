import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2568132 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 3252619) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1482915) (lf 35738222010401) (lf 136904835915945)) (node (node (lf 1171471) (lf 15369207836) (lf 1171471) (lf 1171471)) (lf 11879686315) (lf 13758980235) (lf 66528306159669)) (node (node (lf 47832447000599) (lf 126456051843126) (lf 47832447000599) (lf 47832447000599)) (lf 63225610002451) (lf 981902380739747986) (lf 3391773)) (node (node (lf 981886983751221386) (lf 136355548954736) (lf 981886983751221386) (lf 981886983751221386)) (lf 101717107974297) (lf 120410617757850) (lf 3342663))) (node (node (node (lf 10134560903) (lf 83572547584016) (lf 10134560903) (lf 10134560903)) (lf 88859811120682653817520134) (lf 680003) (lf 15839346858)) (node (node (lf 96216999387271) (lf 1875998) (lf 96216999387271) (lf 96216999387271)) (lf 1360113478899384334) (lf 44535523139655) (lf 66527500640313)) (node (node (lf 118209782145159) (lf 12885540928) (lf 118209782145159) (lf 118209782145159)) (lf 3825639475) (lf 1745045) (lf 3162407)) (node (lf 6936696433977169445004) (lf 1531963) (lf 6376054863) (lf 3490135))) (node (node (node (lf 110512261243017) (lf 131951059927056) (lf 110512261243017) (lf 110512261243017)) (lf 7046897705) (lf 56630151012359) (lf 62129454063665)) (node (node (lf 1812127763) (lf 14362632278) (lf 1812127763) (lf 1812127763)) (lf 62126769446957) (lf 7583965261) (lf 1941693)) (node (node (lf 119309428007049) (lf 14362001486) (lf 119309428007049) (lf 119309428007049)) (lf 9002857885867424759956) (lf 118211594469526) (lf 3277107)) (node (lf 2214846489) (lf 1548349) (lf 893029) (lf 3228003))) (node (node (node (lf 11476787339) (lf 126454038577176) (lf 11476787339) (lf 11476787339)) (lf 10994520700901422022666) (lf 14564270279) (lf 64329148424243)) (node (node (lf 7748434236364146507923) (lf 117659421818926) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 132503030833297) (lf 50033618214931) (lf 3350935)) (node (node (lf 50029859659795) (lf 15369715802) (lf 50029859659795) (lf 50029859659795)) (lf 12282290327) (lf 136903762043081) (lf 3309885)) (node (lf 105563922071704) (lf 12953559221) (lf 127558852591782) (lf 3285391)))) (node (node (node (node (lf 1204363) (lf 3506553) (lf 1204363) (lf 1204363)) (lf 1482925) (lf 11806492703664571351072) (lf 132506789159081)) (node (node (lf 43432789811215) (lf 136349911810076) (lf 43432789811215) (lf 43432789811215)) (lf 12685025453) (lf 5436448843) (lf 136905641320661)) (node (node (lf 30238650327047) (lf 105565599039546) (lf 30238650327047) (lf 30238650327047)) (lf 102816485367955) (lf 5973385299) (lf 3408159)) (node (lf 10478020867438799962132) (lf 101717107875993) (lf 14698520733) (lf 3359055))) (node (node (node (lf 11208351879) (lf 10939924496) (lf 11208351879) (lf 11208351879)) (lf 127004935774343) (lf 1679561) (lf 1639370194458083372)) (node (node (lf 1187857) (lf 16643981342) (lf 1187857) (lf 1187857)) (lf 11879702671) (lf 12322848423588720623686) (lf 13872528070709319761976)) (node (node (lf 1253401) (lf 15369502784) (lf 1253401) (lf 1253401)) (lf 7852204085) (lf 48934106587159) (lf 3162411)) (node (lf 17044242358287) (lf 32439015923739) (lf 1585337443887546448) (lf 3391835))) (node (node (node (lf 1006739467) (lf 10200793112) (lf 1006739467) (lf 1006739467)) (lf 15637749927) (lf 127008023060679) (lf 13577380161131920359472)) (node (node (lf 5570256915) (lf 15435874339) (lf 5570256915) (lf 5570256915)) (lf 91882494582086001678942224) (lf 7583965201) (lf 1056889)) (node (node (lf 7969822186296669536392) (lf 15435874382) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 31339772698647) (lf 8120901719) (lf 3424567)) (node (lf 2214830105) (lf 33539064504349) (lf 1941733) (lf 3359079))) (node (node (node (lf 13624500363) (lf 10469228572) (lf 13624500363) (lf 13624500363)) (lf 11611234443) (lf 15638077641) (lf 1666395641519685682)) (node (node (lf 86321931657363) (lf 126455514972206) (lf 86321931657363) (lf 86321931657363)) (lf 132504104607889) (lf 102158438002440724053245970) (lf 3547567)) (node (node (lf 50031738707987) (lf 136354072559706) (lf 50031738707987) (lf 50031738707987)) (lf 66524279136309) (lf 136903761928345) (lf 3440961)) (node (lf 352291) (lf 12685058205) (lf 62129454243913) (lf 3482023)))) (node (node (node (node (lf 1105927) (lf 3416479) (lf 1105927) (lf 1105927)) (lf 1368103) (lf 12953559217) (lf 9150634525732254580904)) (node (node (lf 43433863536651) (lf 12214255646) (lf 43433863536651) (lf 43433863536651)) (lf 8707709976289488486540) (lf 1679563) (lf 16712114389)) (node (node (lf 84023517438318590189256710) (lf 119859250413626) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 133602945163411) (lf 14564368595) (lf 3522847)) (node (lf 10537361557) (lf 136902151184565) (lf 119860996178076) (lf 3539279))) (node (node (node (lf 13356032135) (lf 105562780467216) (lf 13356032135) (lf 13356032135)) (lf 8486285992611741450374) (lf 1876173) (lf 1941709)) (node (node (lf 6493974569610265067656) (lf 12215148598) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 35737416622125) (lf 1712209) (lf 136905574121688)) (node (node (lf 84122774184073) (lf 136352327729216) (lf 84122774184073) (lf 84122774184073)) (lf 12685058227) (lf 12617996333166656798742) (lf 3359023)) (node (lf 10551960966121102950414) (lf 1414162721943142426) (lf 12987084340326780502048) (lf 3318163))) (node (node (node (lf 2885902347) (lf 100065759117336) (lf 2885902347) (lf 2885902347)) (lf 12416524425) (lf 117661167575174) (lf 132506990739664)) (node (node (lf 12013707411) (lf 16241680498) (lf 12013707411) (lf 12013707411)) (lf 132503030849709) (lf 114912656949392) (lf 1056833)) (node (node (lf 32437673631771) (lf 119861129461846) (lf 32437673631771) (lf 32437673631771)) (lf 1396146674501828630) (lf 5973385241) (lf 3277113)) (node (lf 2214797329) (lf 11658630518499183001628) (lf 1612345848116297766) (lf 3539303))) (node (node (node (lf 95118293049483) (lf 100066027552796) (lf 95118293049483) (lf 95118293049483)) (lf 1417261) (lf 15638012041) (lf 134706483585203)) (node (node (lf 954862087519248530) (lf 102266795671606) (lf 954862087519248530) (lf 954862087519248530)) (lf 8855301943827497320592) (lf 118211795902611) (lf 3326223)) (node (node (lf 102814874558611) (lf 16241279077) (lf 102814874558611) (lf 102814874558611)) (lf 66524279136297) (lf 50033349713947) (lf 3547567)) (node (lf 1400995) (lf 1581239) (lf 66528037642281) (lf 3391859)))) (node (node (node (node (lf 4764852231) (lf 3441023) (lf 4764852231) (lf 4764852231)) (lf 56628540203047) (lf 106115557171377) (lf 15906463915)) (node (node (lf 43433863667727) (lf 639006) (lf 43433863667727) (lf 43433863667727)) (lf 26941189316623) (lf 15906513101) (lf 9150688575524852891828)) (node (node (lf 100615582834823) (lf 131953878499386) (lf 100615582834823) (lf 100615582834823)) (lf 8929043885775664726162) (lf 1777877) (lf 3227941)) (node (lf 103914386137229) (lf 136902151184537) (lf 778271) (lf 3359063))) (node (node (node (lf 110511187370119) (lf 119856431841296) (lf 110511187370119) (lf 110511187370119)) (lf 3825541159) (lf 47834058006599) (lf 16175177901)) (node (node (lf 7674638256168252850312) (lf 12886237248) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 62125695688745) (lf 62127843434569) (lf 1121530463204868280)) (node (node (lf 119307280507017) (lf 15435874371) (lf 119307280507017) (lf 119307280507017)) (lf 12416622741) (lf 118761685926086) (lf 3522863)) (node (lf 18144022470673) (lf 12550824107) (lf 16309346531) (lf 3490145))) (node (node (node (lf 10403029131) (lf 10201186328) (lf 10403029131) (lf 10403029131)) (lf 1400875) (lf 5973352521) (lf 132506722107568)) (node (node (lf 14161207443) (lf 102266258800686) (lf 14161207443) (lf 14161207443)) (lf 106114751783057) (lf 50033618231379) (lf 3227907)) (node (node (lf 32437539397643) (lf 131955757547606) (lf 32437539397643) (lf 32437539397643)) (lf 101717107957927) (lf 8120901657) (lf 3506491)) (node (lf 88521223381137) (lf 103916399599773) (lf 128108608643239) (lf 3342697))) (node (node (node (lf 112711552868493) (lf 10469621788) (lf 112711552868493) (lf 112711552868493)) (lf 4094042157) (lf 50033081278475) (lf 134156727763122)) (node (node (lf 47830433718291) (lf 117659958689846) (lf 47830433718291) (lf 47830433718291)) (lf 63225610018867) (lf 133605361377491) (lf 3293463)) (node (node (lf 120409073885339) (lf 131956831289446) (lf 120409073885339) (lf 120409073885339)) (lf 35737953443865) (lf 12765570287405265141786) (lf 3293509)) (node (lf 434217) (lf 1499311) (lf 136905372803303) (lf 3539315))))) (node (node (node (node (node (lf 1138823) (lf 3375481) (lf 1138823) (lf 1138823)) (lf 1417385) (lf 35738221944865) (lf 128108608430249)) (node (node (lf 17043571204103) (lf 126454307012636) (lf 17043571204103) (lf 17043571204103)) (lf 12684992683) (lf 14698504331) (lf 13724904574675183108148)) (node (node (lf 30238650327059) (lf 131953610063926) (lf 30238650327059) (lf 30238650327059)) (lf 63225878437907) (lf 1089988771796639890) (lf 3490077)) (node (node (lf 1286173) (lf 136355683172466) (lf 1286173) (lf 1286173)) (lf 136901614297269) (lf 1794261) (lf 3162443))) (node (node (node (lf 11208302727) (lf 85771570872336) (lf 11208302727) (lf 11208302727)) (lf 127005338443943) (lf 811075) (lf 129757540335786)) (node (node (lf 95667176464522) (lf 15435874334) (lf 95667176464522) (lf 95667176464522)) (lf 1360112928808026126) (lf 44535523139599) (lf 13872528070710125199448)) (node (node (lf 819738705199775878) (lf 117660629778496) (lf 819738705199775878) (lf 819738705199775878)) (lf 4094074931) (lf 16443416725) (lf 3211559)) (node (lf 18144022454295) (lf 33539064487979) (lf 6376054815) (lf 3539287))) (node (node (node (lf 900812294115631238) (lf 133050571571216) (lf 900812294115631238) (lf 900812294115631238)) (lf 11879653543) (lf 98530627489893313900199942) (lf 13577380161132188991568)) (node (node (lf 3422740499) (lf 14630469667) (lf 3422740499) (lf 3422740499)) (lf 35737416572945) (lf 5436448785) (lf 16376496316)) (node (node (lf 6789122479188201341064) (lf 14630469710) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1499191) (lf 1777753) (lf 3309875)) (node (lf 35736342749201) (lf 35738222026805) (lf 958565) (lf 3260771))) (node (node (node (lf 13624270987) (lf 131951596797976) (lf 13624270987) (lf 13624270987)) (lf 11745468587) (lf 15638012103) (lf 63228563054643)) (node (node (lf 15944596496403) (lf 119858445107246) (lf 15944596496403) (lf 15944596496403)) (lf 106114751733905) (lf 63227757748243) (lf 3449251)) (node (node (lf 32437673615371) (lf 126458467762266) (lf 32437673615371) (lf 32437673615371)) (lf 828762948696850582) (lf 119311441666201) (lf 3350935)) (node (lf 105563922071696) (lf 106115557073053) (lf 127008761233574) (lf 3375473)))) (node (node (node (node (lf 1335435) (lf 3539321) (lf 1335435) (lf 1335435)) (lf 1876141) (lf 11806492703664571285536) (lf 136904835670185)) (node (node (lf 43433863553039) (lf 286750) (lf 43433863553039) (lf 43433863553039)) (lf 11879686285) (lf 7315529805) (lf 136905641320629)) (node (node (lf 47830836371463) (lf 12482797626) (lf 47830836371463) (lf 47830836371463)) (lf 133603213615283) (lf 7852433491) (lf 3440927)) (node (lf 10478020867438799962124) (lf 136901614297257) (lf 1794205) (lf 3440975))) (node (node (node (lf 13355835527) (lf 95667175669776) (lf 13355835527) (lf 13355835527)) (lf 127005338427527) (lf 1745097) (lf 1974509)) (node (node (lf 97316511015053) (lf 11677319203) (lf 97316511015053) (lf 97316511015053)) (lf 11745452175) (lf 12322848423588720623630) (lf 136905641238745)) (node (node (lf 31338296188951) (lf 126456722931776) (lf 31338296188951) (lf 31338296188951)) (lf 4094074901) (lf 48934106488855) (lf 3244331)) (node (lf 86441664234464075638292494) (lf 1414163272303001642) (lf 1585318751787155488) (lf 3440987))) (node (node (node (lf 1812062219) (lf 10200834072) (lf 1812062219) (lf 1812062219)) (lf 12416589993) (lf 118210990497927) (lf 132507057856721)) (node (node (lf 82814444134824463330082835) (lf 16107044899) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 91882494649641645356941328) (lf 132505178579089) (lf 8658034753)) (node (node (lf 7969822190145161576584) (lf 16107044942) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 30239992635415) (lf 5973401625) (lf 3473719)) (node (lf 35736342732817) (lf 33539064438813) (lf 2007269) (lf 3424615))) (node (node (node (lf 7453250302387237781643) (lf 10469269532) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 11745452171) (lf 14027399305) (lf 1666395090623021106)) (node (node (lf 117108257235091) (lf 131953073193006) (lf 117108257235091) (lf 117108257235091)) (lf 7084346957107568115856) (lf 102158438020455122562727954) (lf 3383707)) (node (node (lf 50031738707979) (lf 15435874405) (lf 50031738707979) (lf 50031738707979)) (lf 35737953558569) (lf 1117012018962530504) (lf 3473729)) (node (lf 417827) (lf 12684992669) (lf 62129454243881) (lf 3506545)))) (node (node (node (node (lf 1006706695) (lf 3359103) (lf 1006706695) (lf 1006706695)) (lf 30239724216359) (lf 12953559201) (lf 9150666052578913616040)) (node (node (lf 25840603750407) (lf 12482723870) (lf 25840603750407) (lf 25840603750407)) (lf 1433647) (lf 15906480331) (lf 16712114357)) (node (node (lf 84023517546404981246148614) (lf 12483076154) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 133603213598867) (lf 1745107) (lf 3293473)) (node (lf 10537361549) (lf 136901614280857) (lf 778331) (lf 3162451))) (node (node (node (lf 84122371432583) (lf 9664225296) (lf 84122371432583) (lf 84122371432583)) (lf 8486322024707295297670) (lf 1876181) (lf 1941677)) (node (node (lf 7674566190327676371080) (lf 12482723875) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 26941189365777) (lf 5436465229) (lf 136905574121656)) (node (node (lf 101715094462613) (lf 639043) (lf 101715094462613) (lf 101715094462613)) (lf 12148170901) (lf 12617996332616565440534) (lf 3440943)) (node (lf 10551960965571011592206) (lf 12685107379) (lf 1859683) (lf 3375457))) (node (node (node (lf 5033385995) (lf 102264782405656) (lf 5033385995) (lf 5033385995)) (lf 15637881001) (lf 126457260597382) (lf 132506990739632)) (node (node (lf 14161191059) (lf 16643981347) (lf 14161191059) (lf 14161191059)) (lf 106114751783081) (lf 131955422757008) (lf 3162371)) (node (node (lf 50029859676187) (lf 14362124374) (lf 50029859676187) (lf 50029859676187)) (lf 1396146674501730326) (lf 66526426865689) (lf 3309881)) (node (lf 4362346521) (lf 12953559227) (lf 1612345848116068390) (lf 3178857))) (node (node (node (lf 112710479093899) (lf 102265050841116) (lf 112710479093899) (lf 112710479093899)) (lf 3288703019) (lf 8560262142083443769480) (lf 133605898215603)) (node (node (lf 1237015) (lf 105565330604086) (lf 1237015) (lf 1237015)) (lf 8855301943827497287824) (lf 133605361361107) (lf 3490067)) (node (node (lf 120407060603027) (lf 16242221170) (lf 120407060603027) (lf 120407060603027)) (lf 66524279136281) (lf 1558297154224275530) (lf 3178821)) (node (lf 1466531) (lf 1581231) (lf 108807456308923179341512744) (lf 3424627)))) (node (node (node (node (lf 2617434119) (lf 3473791) (lf 2617434119) (lf 2617434119)) (lf 56628540137479) (lf 869298094524989600) (lf 15235375275)) (node (node (lf 81605370651179753903570950) (lf 14362001438) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 25841409253391) (lf 14027432077) (lf 2039929)) (node (node (lf 118207768879239) (lf 133053390143546) (lf 118207768879239) (lf 118207768879239)) (lf 8929061900174174208146) (lf 16443449557) (lf 3260709)) (node (lf 10537312397) (lf 136901614182553) (lf 6376087639) (lf 3408215))) (node (node (node (lf 92919001391241) (lf 9664503824) (lf 92919001391241) (lf 92919001391241)) (lf 3825606697) (lf 56630687899719) (lf 132507057627309)) (node (node (lf 7674638256168252833928) (lf 639011) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 35737416622097) (lf 7583965263) (lf 2007277)) (node (node (lf 119309428007063) (lf 16107044931) (lf 119309428007063) (lf 119309428007063)) (lf 16443187381) (lf 972895731106496662) (lf 3211569)) (node (lf 35736342749213) (lf 12550824091) (lf 1089997568963535010) (lf 3514795))) (node (node (node (lf 11476770955) (lf 117657945423896) (lf 11476770955) (lf 11476770955)) (lf 32438747504683) (lf 7047094345) (lf 1085497268139327664)) (node (node (lf 12013756563) (lf 105564793733166) (lf 12013756563) (lf 12013756563)) (lf 132503030849681) (lf 63227757764691) (lf 3285391)) (node (node (lf 50029725442059) (lf 133055269191766) (lf 50029725442059) (lf 50029725442059)) (lf 101717107957911) (lf 103972048106303450790821912) (lf 3522875)) (node (lf 106113677893785) (lf 12685107373) (lf 128108608413863) (lf 3178861))) (node (node (node (lf 112711552966797) (lf 117658213859356) (lf 112711552966797) (lf 112711552966797)) (lf 3288702989) (lf 12175202411205714526218) (lf 133605831098546)) (node (node (lf 17044108140551) (lf 119858981978166) (lf 17044108140551) (lf 17044108140551)) (lf 63225878454323) (lf 120410953375891) (lf 3522841)) (node (node (lf 120409073868947) (lf 133056342933606) (lf 120409073868947) (lf 120409073868947)) (lf 66524816023593) (lf 14698569931) (lf 3342661)) (node (lf 10773348927599370633250) (lf 105565600006318) (lf 132506789404873) (lf 3277173))))) (node (node (node (node (node (lf 1204359) (lf 3424633) (lf 1204359) (lf 1204359)) (lf 1482921) (lf 35737953509409) (lf 136905372803273)) (node (node (lf 25839664226311) (lf 131951865233436) (lf 25839664226311) (lf 25839664226311)) (lf 11611234445) (lf 119860459298954) (lf 13724918087123332661300)) (node (node (lf 47830836371475) (lf 133053121708086) (lf 47830836371475) (lf 47830836371475)) (lf 92487031319405306755432466) (lf 1089990970819895442) (lf 3522845)) (node (lf 33537319477275) (lf 106115288719513) (lf 14698586269) (lf 3293515))) (node (node (node (lf 13355786375) (lf 9663922192) (lf 13355786375) (lf 13355786375)) (lf 100616656707719) (lf 696397) (lf 15168258218)) (node (node (lf 95667176464518) (lf 16107044894) (lf 95667176464518) (lf 95667176464518)) (lf 11879702699) (lf 44535523106831) (lf 13872528070710125199416)) (node (node (lf 963853893275631750) (lf 119859653066816) (lf 963853893275631750) (lf 963853893275631750)) (lf 4094107701) (lf 1761367) (lf 3309863)) (node (lf 18144022454287) (lf 33539064487963) (lf 6375989279) (lf 3293529))) (node (node (node (lf 900812294652502150) (lf 136349106503696) (lf 900812294652502150) (lf 900812294652502150)) (lf 12416524455) (lf 98531217785703672605851654) (lf 13577380161132188991536)) (node (node (lf 5570224147) (lf 14631067738) (lf 5570224147) (lf 5570224147)) (lf 62126769446953) (lf 7583965257) (lf 25636634718)) (node (node (lf 7969714099905612644488) (lf 827470) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 31339772796967) (lf 5973401685) (lf 3359031)) (node (lf 2214846481) (lf 35738222026797) (lf 1876195) (lf 3309923))) (node (node (node (lf 11476885643) (lf 133051108442136) (lf 11476885643) (lf 11476885643)) (lf 102815948431499) (lf 13490512009) (lf 1666395641519816786)) (node (node (lf 29139004497941) (lf 11677769774) (lf 29139004497941) (lf 29139004497941)) (lf 132504104607913) (lf 63228026183699) (lf 3482023)) (node (node (lf 50029859659787) (lf 131956025983066) (lf 50029859659787) (lf 50029859659787)) (lf 1515577) (lf 136903762043033) (lf 3375425)) (node (lf 1335331) (lf 12953559213) (lf 1908841) (lf 3441009)))) (node (node (node (node (lf 1335443) (lf 3187075) (lf 1335443) (lf 1335443)) (lf 1876149) (lf 11806492703664302850080) (lf 9150666052579048063176)) (node (node (lf 25840603750411) (lf 1335326) (lf 25840603750411) (lf 25840603750411)) (lf 15906250925) (lf 5436448781) (lf 16443662549)) (node (node (lf 47832447049751) (lf 12482887738) (lf 47832447049751) (lf 47832447049751)) (lf 133602810945683) (lf 7852466261) (lf 3473695)) (node (lf 10805813403) (lf 136901614297241) (lf 1745053) (lf 3457359))) (node (node (node (lf 11208417415) (lf 100065222246416) (lf 11208417415) (lf 11208417415)) (lf 127005875298439) (lf 1876169) (lf 16175177933)) (node (node (lf 97316510998665) (lf 11678277678) (lf 97316510998665) (lf 97316510998665)) (lf 792729753094504590) (lf 12322848423588720590862) (lf 136905641238713)) (node (node (lf 84628054252200188107210772) (lf 131954281152576) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 7852236853) (lf 12617996333166656897094) (lf 3309867)) (node (lf 10551960966121102983190) (lf 1414163272303001626) (lf 1585337443887546400) (lf 3490139))) (node (node (node (lf 2885804043) (lf 10939990040) (lf 2885804043) (lf 2885804043)) (lf 11879653513) (lf 127007083520135) (lf 132507057856689)) (node (node (lf 10134659219) (lf 16107462768) (lf 10134659219) (lf 10134659219)) (lf 106114751783085) (lf 132505178546321) (lf 1056881)) (node (node (lf 7969822190145161560200) (lf 16241279054) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 11437233557518980268054) (lf 66526426882073) (lf 3506487)) (node (lf 2214830097) (lf 35738221977629) (lf 1892455) (lf 3457383))) (node (node (node (lf 86321394720907) (lf 10940022812) (lf 86321394720907) (lf 86321394720907)) (lf 12550758539) (lf 15638143177) (lf 134706483716307)) (node (node (lf 99516339658901) (lf 133052584837166) (lf 99516339658901) (lf 99516339658901)) (lf 8855301943827497320616) (lf 120410953392339) (lf 3211535)) (node (node (lf 85232590831888008332066826) (lf 16107044965) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 35737953558553) (lf 977398781112287384) (lf 3506497)) (node (lf 811043) (lf 7084401006900703232156) (lf 66527500755017) (lf 3539313)))) (node (node (node (node (lf 1543626759) (lf 3383707) (lf 1543626759) (lf 1543626759)) (lf 56628540153895) (lf 12953526449) (lf 15906660555)) (node (node (lf 43432789794823) (lf 12885426206) (lf 43432789794823) (lf 43432789794823)) (lf 26941189349415) (lf 13758980237) (lf 136905641074869)) (node (node (lf 100615582834835) (lf 15369453626) (lf 100615582834835) (lf 100615582834835)) (lf 6863008549520194945170) (lf 16443416787) (lf 3178789)) (node (lf 10805813389) (lf 106115288604825) (lf 778327) (lf 3293523))) (node (node (node (lf 110510650499207) (lf 9664315408) (lf 110510650499207) (lf 110510650499207)) (lf 1384489) (lf 125358554317000) (lf 15906480301)) (node (node (lf 7674638247921714299016) (lf 12483584058) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 62125695688749) (lf 62127843434573) (lf 136905573990584)) (node (node (lf 119307280507029) (lf 14362001475) (lf 119307280507029) (lf 119307280507029)) (lf 16443154611) (lf 119311441748167) (lf 3457327)) (node (lf 1318945) (lf 12685107371) (lf 13060754226330580041762) (lf 3440993))) (node (node (node (lf 5033517067) (lf 105563317338136) (lf 5033517067) (lf 5033517067)) (lf 15637749897) (lf 1646665) (lf 1085497268139327664)) (node (node (lf 10403111059) (lf 16644333688) (lf 10403111059) (lf 10403111059)) (lf 97318524493969) (lf 131955422724240) (lf 3187075)) (node (node (lf 32437539397651) (lf 15369683030) (lf 32437539397651) (lf 32437539397651)) (lf 1396146124410372118) (lf 8120901705) (lf 3359035)) (node (lf 4362346513) (lf 103916399665309) (lf 1612345298024710182) (lf 3211625))) (node (node (node (lf 95118293082253) (lf 105563585773596) (lf 95118293082253) (lf 95118293082253)) (lf 4094009387) (lf 1663051) (lf 134156727894226)) (node (node (lf 17044108140563) (lf 12214362166) (lf 17044108140563) (lf 17044108140563)) (lf 1466419) (lf 120410819158163) (lf 3162391)) (node (node (lf 102814874558603) (lf 16643981413) (lf 102814874558603) (lf 102814874558603)) (lf 35737953542169) (lf 1558297154224275482) (lf 3195205)) (node (lf 1859747) (lf 1532087) (lf 108807751456828358694338600) (lf 3473779)))) (node (node (node (node (lf 4764917767) (lf 3506559) (lf 4764917767) (lf 4764917767)) (lf 88858040197222780681601030) (lf 581699) (lf 15839543498)) (node (node (lf 81605370723237347941498886) (lf 14630469662) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 1360113478899417126) (lf 1941709) (lf 66528306077785)) (node (node (lf 118209782161559) (lf 136351925076026) (lf 118209782161559) (lf 118209782161559)) (lf 8929061901273685835922) (lf 14564368533) (lf 3309861)) (node (lf 12684861589) (lf 7084382990303170461848) (lf 6376087631) (lf 3424599))) (node (node (node (lf 110511187435657) (lf 15369109520) (lf 110511187435657) (lf 110511187435657)) (lf 3288670217) (lf 56630687948871) (lf 15906480301)) (node (node (lf 1204243) (lf 1335374) (lf 1204243) (lf 1204243)) (lf 62126769446959) (lf 5436465169) (lf 16443613373)) (node (node (lf 101715094446217) (lf 16241279043) (lf 101715094446217) (lf 101715094446217)) (lf 12685058197) (lf 118761685926038) (lf 3244337)) (node (lf 2214846493) (lf 12550758555) (lf 827491) (lf 3539297))) (node (node (node (lf 13624254603) (lf 119856968712216) (lf 13624254603) (lf 13624254603)) (lf 32438747488267) (lf 7047159881) (lf 1990771)) (node (node (lf 14161240211) (lf 11677491246) (lf 14161240211) (lf 14161240211)) (lf 106114751766673) (lf 63228026200147) (lf 3293443)) (node (node (lf 50031738724379) (lf 136353804124246) (lf 50031738724379) (lf 50031738724379)) (lf 12416639143) (lf 136903762043093) (lf 3178813)) (node (lf 106113677893777) (lf 12685107357) (lf 127558852821190) (lf 3244397))) (node (node (node (lf 918828891648401546) (lf 119857237147676) (lf 918828891648401546) (lf 918828891648401546)) (lf 7315267629) (lf 12175256454401242972170) (lf 2007157)) (node (node (lf 30238650343447) (lf 12214640694) (lf 30238650343447) (lf 30238650343447)) (lf 32439284424723) (lf 133605092909203) (lf 3244315)) (node (node (lf 120409073868939) (lf 136354877866086) (lf 120409073868939) (lf 120409073868939)) (lf 66524816023577) (lf 14698569883) (lf 3162439)) (node (lf 1384611) (lf 1581121) (lf 132506789404841) (lf 3309941))))) (node (node (node (node (node (lf 1335431) (lf 3449251) (lf 1335431) (lf 1335431)) (lf 1876137) (lf 11806492703664571351088) (lf 136905372803241)) (node (node (lf 25840603766799) (lf 133051376877596) (lf 25840603766799) (lf 25840603766799)) (lf 15906218155) (lf 1679437) (lf 16712114419)) (node (node (lf 47832446984211) (lf 136351656640566) (lf 47832446984211) (lf 47832446984211)) (lf 133602945179827) (lf 1744981) (lf 3359007)) (node (lf 33537319477269) (lf 136902151184567) (lf 1794253) (lf 3342667))) (node (node (node (lf 10134610055) (lf 9663963152) (lf 10134610055) (lf 10134610055)) (lf 127005875314855) (lf 11953940565911115726914) (lf 1941613)) (node (node (lf 95667109314694) (lf 16241279006) (lf 95667109314694) (lf 95667109314694)) (lf 11879702695) (lf 43435743043599) (lf 13872528070710125068344)) (node (node (lf 963870385950048390) (lf 12885729344) (lf 963870385950048390) (lf 963870385950048390)) (lf 3825639445) (lf 48934106587207) (lf 3326247)) (node (lf 18144022421519) (lf 33539064422427) (lf 5973352481) (lf 3359067))) (node (node (node (lf 1138699) (lf 85772107743256) (lf 1138699) (lf 1138699)) (lf 11342766217) (lf 98531217821732469624815622) (lf 13577380161132188794928)) (node (node (lf 3422773267) (lf 1335397) (lf 3422773267) (lf 3422773267)) (lf 62126769446929) (lf 5436416017) (lf 8658034801)) (node (node (lf 7969822190145161576596) (lf 1876046) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 31339772796951) (lf 5973401673) (lf 3408183)) (node (lf 4362346527) (lf 35738222026781) (lf 1908965) (lf 3342691))) (node (node (node (lf 13624369291) (lf 136349643374616) (lf 13624369291) (lf 13624369291)) (lf 12550774955) (lf 14564335817) (lf 1666395641519816754)) (node (node (lf 46731190542357) (lf 15369355310) (lf 46731190542357) (lf 46731190542357)) (lf 132503030800529) (lf 102157552558725185994768402) (lf 3514795)) (node (node (lf 50031738740763) (lf 133055537627226) (lf 50031738740763) (lf 50031738740763)) (lf 35737953558581) (lf 136903762026649) (lf 3408193)) (node (lf 319523) (lf 12953559197) (lf 66528037642343) (lf 3457393)))) (node (node (node (node (lf 89070240874630) (lf 3219847) (lf 89070240874630) (lf 89070240874630)) (lf 1026919682631073954) (lf 12953559225) (lf 8855486620552901755048)) (node (node (lf 43432789794827) (lf 11677319198) (lf 43432789794827) (lf 43432789794827)) (lf 15906349229) (lf 14027432139) (lf 16443662517)) (node (node (lf 47832446984199) (lf 117660227125306) (lf 47832446984199) (lf 47832446984199)) (lf 133603213631667) (lf 5973385237) (lf 3490079)) (node (lf 103914386186389) (lf 106115288703129) (lf 1679517) (lf 3490127))) (node (node (node (lf 13355901063) (lf 102264245534736) (lf 13355901063) (lf 13355901063)) (lf 6715398561535624495238) (lf 1745101) (lf 16175177901)) (node (node (lf 114910844559497) (lf 12214255651) (lf 114910844559497) (lf 114910844559497)) (lf 1450033) (lf 12322848423038629232654) (lf 136905641107641)) (node (node (lf 84628054252200188107210760) (lf 133053792796736) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 12416622771) (lf 12617996333166656897046) (lf 3326251)) (node (lf 10551960966121102983182) (lf 1414163272302936090) (lf 1585337443887480864) (lf 3539291))) (node (node (node (lf 5033287691) (lf 95667712540696) (lf 5033287691) (lf 5033287691)) (lf 15637815465) (lf 127008023044231) (lf 132507057660081)) (node (node (lf 10403094675) (lf 16241279011) (lf 10403094675) (lf 10403094675)) (lf 97318524526737) (lf 131955422757064) (lf 8657969217)) (node (node (lf 1269787) (lf 16643981390) (lf 1269787) (lf 1269787)) (lf 1396146674501828646) (lf 8120901717) (lf 3522871)) (node (lf 4362346525) (lf 11658617006051033448476) (lf 1612345848116297798) (lf 3506535))) (node (node (node (lf 95117487743115) (lf 95667980976156) (lf 95117487743115) (lf 95117487743115)) (lf 6862972516324592599178) (lf 14564270217) (lf 134706483716275)) (node (node (lf 117108525703317) (lf 136351119769646) (lf 117108525703317) (lf 117108525703317)) (lf 8855234388183685070992) (lf 133605092925651) (lf 3244303)) (node (node (lf 85232590957988797898440714) (lf 16108003440) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 66524816023607) (lf 1794139) (lf 3522881)) (node (lf 1368227) (lf 1581243) (lf 66527500754985) (lf 3359091)))) (node (node (node (node (lf 2617368583) (lf 3408255) (lf 2617368583) (lf 2617368583)) (lf 30239724199943) (lf 12953460897) (lf 15906660523)) (node (node (lf 43433863536647) (lf 548894) (lf 43433863536647) (lf 43433863536647)) (lf 26941189349391) (lf 1712333) (lf 16443416757)) (node (node (lf 118207768879251) (lf 126456320278586) (lf 118207768879251) (lf 118207768879251)) (lf 8929061901273753084066) (lf 14295916693) (lf 3195173)) (node (lf 12684894365) (lf 136902151184553) (lf 778319) (lf 3342675))) (node (node (node (lf 92919001325703) (lf 117657408552976) (lf 92919001325703) (lf 92919001325703)) (lf 3288670247) (lf 1630279) (lf 16175177933)) (node (node (lf 7674638256168252850316) (lf 12885426211) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 35737416622121) (lf 5436465225) (lf 136904768684216)) (node (node (lf 101715094462601) (lf 14630469699) (lf 101715094462601) (lf 101715094462601)) (lf 12685090997) (lf 118211661586583) (lf 3506479)) (node (lf 18144022470681) (lf 103916399648939) (lf 13060808269526108487714) (lf 3473761))) (node (node (node (lf 9597722763) (lf 10201096216) (lf 9597722763) (lf 9597722763)) (lf 8560118009301034123400) (lf 7047028807) (lf 132506990543024)) (node (node (lf 12013723795) (lf 100067235512366) (lf 12013723795) (lf 12013723795)) (lf 132503030849705) (lf 1728595) (lf 3195139)) (node (node (lf 50029725442067) (lf 126458199326806) (lf 50029725442067) (lf 50029725442067)) (lf 12416639155) (lf 5973286937) (lf 3391803)) (node (lf 87045020344130017658339344) (lf 12685107381) (lf 128108608643271) (lf 3309929))) (node (node (node (lf 112710479126669) (lf 10469531676) (lf 112710479126669) (lf 112710479126669)) (lf 7315234859) (lf 50033081294923) (lf 134156727894194)) (node (node (lf 30238247673875) (lf 12214452278) (lf 30238247673875) (lf 30238247673875)) (lf 32439284441139) (lf 133604958691475) (lf 3211543)) (node (node (lf 120407060603019) (lf 16644874360) (lf 120407060603019) (lf 120407060603019)) (lf 66524816023605) (lf 1558297154224209946) (lf 3227973)) (node (lf 368681) (lf 1532079) (lf 108807751488355205353373736) (lf 3506547)))) (node (node (node (node (lf 9597689991) (lf 3539327) (lf 9597689991) (lf 9597689991)) (lf 88859811084653856798556166) (lf 614467) (lf 15839543466)) (node (node (lf 96216999387275) (lf 827422) (lf 96216999387275) (lf 96216999387275)) (lf 1360113478899417102) (lf 1679501) (lf 66528305946681)) (node (node (lf 118209782145171) (lf 12885450816) (lf 118209782145171) (lf 118209782145171)) (lf 1482805) (lf 2007253) (lf 3326245)) (node (lf 12684861581) (lf 9150449853405433594024) (lf 6376087583) (lf 3473751))) (node (node (node (lf 110512261177481) (lf 126453501706256) (lf 110512261177481) (lf 110512261177481)) (lf 7046832169) (lf 47834057990151) (lf 1974385)) (node (node (lf 1812111379) (lf 14362001443) (lf 1812111379) (lf 1812111379)) (lf 62125695688721) (lf 62127843434513) (lf 2007229)) (node (node (lf 119309428007061) (lf 16643981379) (lf 119309428007061) (lf 119309428007061)) (lf 16443154581) (lf 118761685827734) (lf 3162419)) (node (lf 35736342749209) (lf 846779546229620890) (lf 860261) (lf 3162467))) (node (node (node (lf 10403045515) (lf 10201374744) (lf 10403045515) (lf 10403045515)) (lf 10994466657705893576714) (lf 14027399367) (lf 64329148555315)) (node (node (lf 14161436819) (lf 11677581358) (lf 14161436819) (lf 14161436819)) (lf 132504104607917) (lf 63228026216531) (lf 3326211)) (node (node (lf 32437673615379) (lf 14630559834) (lf 32437673615379) (lf 32437673615379)) (lf 12416639127) (lf 119311441764505) (lf 3277117)) (node (lf 106113677861009) (lf 106115557138589) (lf 127558852821158) (lf 3309933))) (node (node (node (lf 918828892453707914) (lf 10469810204) (lf 918828892453707914) (lf 918828892453707914)) (lf 7315365933) (lf 14698520779) (lf 66528306159701)) (node (node (lf 47830836387863) (lf 15369420854) (lf 47830836387863) (lf 47830836387863)) (lf 63225878470707) (lf 133605361344659) (lf 3375389)) (node (node (lf 837755303000948874) (lf 133057014022256) (lf 837755303000948874) (lf 837755303000948874)) (lf 94300641436780481642561560) (lf 14698504347) (lf 3211591)) (node (lf 1417379) (lf 35738222010417) (lf 136904835915977) (lf 3342709))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x236a4c2c5c10c51 0x20c24c3c2bf058e 0x261e4c3882b057a 0x12ec4c4c5970951) (w 0x107421185ce9317 0x79c0f685d0931b 0x26462338434931f 0x1c1a4c9c8150f91)) (q (w 0x26563b28707902a 0x201c3994997835a 0x266e40a87649333 0x26764c0855910c5) (w 0x1dba4cfc1670359 0x2686206876f8dd2 0x268e3e588070e15 0x1c3c20686e70ed9))) (q (q (w 0x269e4038804934b 0x103435289a98ed2 0x201440387e49357 0x26be2dc85dc935b) (w 0x1cc24d8c5630869 0x201c3da49b3902a 0x26d62d88805900a 0x245a4dbc5e70d45)) (q (w 0x1eca4dcc96302ce 0x26f60d889bb8e0e 0x1bae37588130d89 0x204a4dfc8151005) (w 0x1b143d989c1902a 0x200a4e2c5b11387 0x20543aa49c79326 0x272637287cc8eab)))) (q (q (q (w 0x1cc24e0c9c11005 0x26fc3a247319336 0x272e1248612937f 0x1f8a4e6c48f1321) (w 0x1ba438849cf902a 0x274e40087dc93a3 0x1dda4eac6290e32 0x18a6213862913a6)) (q (w 0x1f8a4e9c2190539 0xaf420649d79366 0x276e40e86c493b3 0x1c4436286e9103d) (w 0x1cd43f4870c8e23 0x277e1e3888493bb 0x25424f0c11b0a7d 0x6ba4f1c5930b2a))) (q (q (w 0x1a8432449e582ce 0x1f8c20685b10d43 0x3a4f3c7650f66 0x1cfa4f4c1f30626) (w 0xdbc1a7473f901a 0xae42f8864493d7 0x117c233853e93db 0x1f264e787c893df)) (q (w 0x6c24f8c45f08a5 0xc524f9c1c101fa 0xa1c36149f5865e 0x1d543b249f78506) (w 0x27ee315865093f3 0x19e24fec5650d6d 0x18ac30e49ff8d0e 0xf9c1ee89089403))))) (q (q (q (q (w 0x281630286b09407 0x3a503c3f3111d 0xe240a14a099182 0x28363dd87b89417) (w 0x28462d78a0f8eda 0x1fa43c64a138816 0x285e3688894942b 0x1e3a50cc6d110a9)) (q (w 0x286e39b878f8f76 0x16ba371c6e30e91 0x16640d58a1d9376 0x1e9e40a87a68357) (w 0x1b9c3ac4a1f8f66 0x1d5e40887569443 0x2422510ca210f59 0x1b444924a238da2))) (q (q (w 0x2316462800e944b 0x3a45cc8b9001d 0x1b843bd48b5916a 0x1b12513c71f084e) (w 0x157c4d84a299032 0x28ae27c85389363 0x1cd2516ca0f0815 0xfb43614a2f8dca)) (q (w 0x82c10685c90b96 0x22642d189409463 0x20543a24a338b2e 0x26fe4df83528e8b) (w 0x1d9251ac9a90d4d 0x1b9c3a64a378e8a 0x1e7251cc70f06a6 0x28f63858a3b900e)))) (q (q (q (w 0x20543cc4a3f8a62 0x1c2a521c8031483 0x1ba43f64a458dc6 0x22c400747ed8c92) (w 0x291e3f4881a9163 0xa8439ac6c50e6a 0x292e37487389493 0x248c47c836f12b9)) (q (w 0x293e2c38434949b 0x294647c8549120d 0x532529ca410f65 0x1b9c3874a558732) (w 0x29662b286b494af 0x1b9e37387b90b5d 0x1c6c18286db0e81 0x2554460820e8db7))) (q (q (w 0x23063b984268e83 0x296e2e485cb0d85 0x1b860fd86e10e3d 0xc9e21383270ef6) (w 0x1eca38fc6870d69 0x14f252ec2a11366 0x27540fd4a5f89f6 0x2986343867693ab)) (q (w 0x1e22531c5b90c3d 0x299e3d98a65902a 0x1e6c534c8110f51 0x29ae34386b08f37) (w 0x29b636386cf1261 0x22a2537ca150e19 0x18dc32b4a718d92 0x1b44364893094e7)))))) (q (q (q (q (q (w 0x29de364890694eb 0x1d2253cc9c90f3d 0x67407847499332 0x6c219ec33d0a42) (w 0x201c3c54999947e 0x237c2d2888e947f 0x102c4cd881294f7 0x179c2e9499b8d8a)) (q (w 0x26964d281b094fb 0x3a53fc8ad001d 0x1b244be48bd917a 0x17142e586749503) (w 0xa844ee81b09507 0x27c64f88658950b 0x1962118c1ef0461 0x1842543c2430492))) (q (q (w 0x2a2632b865308d2 0x245c45181511105 0x20763dd881c9517 0x1c440d8470f8e1e) (w 0x1b343648980951b 0x171c2e586b2951f 0x119c23686589523 0x2a5637287e69527)) (q (w 0x23ba54bc0670c41 0x188254cc8e10a92 0x1aa254dc283051e 0x10324d6c643135a) (w 0x201c3f94a9d8576 0x16c03080b08fe7 0x1fbe40a87ee953f 0xbaa550c2531511)))) (q (q (q (w 0x8644b14aa38496 0x20443a34aa591f6 0x94c2394aa78fe2 0x2aae40186a89553) (w 0xa8a556c9f90759 0x203436947498e92 0x7ec0008715155f 0x2ace2f286a49563)) (q (w 0x1fc255ac5590d4d 0x2a9c1a847f19022 0x11bc0214aa78cce 0xa7c398840a956f) (w 0x1b5436980008e63 0xdb41b788668da7 0x235c1b788da8dab 0x1ba6374875a9573))) (q (q (w 0x1d6e2cc85971131 0x175255ac3731569 0x17142dd4abb8432 0x1b943a545bb83ea) (w 0x1940338624957b 0x195c23484d0957f 0x18c3124ac18ca6 0xdbc2064ac380c2)) (q (w 0x2b1e2f386a8958b 0x1e22564c62b0c3d 0x1b943b549cf939e 0xdbc44a46e58fce) (w 0x2b2e17f866a8ed7 0x14ea527c583149d 0x11ca566c9b1022e 0x203438a4acf8bca))))) (q (q (q (q (w 0x1f32568c1fb0f26 0xbfc1d64abd957a 0x2b562fd865095a7 0x196256bc9d7053d) (w 0x20343c94ad9855e 0x17942e747938ee6 0x1e0e406878295b7 0xaf447582bb1081)) (q (w 0xdcc4984add8526 0x2b8627c858095bf 0x10d2571c8070f95 0x93c3084ae58a32) (w 0x10d2308c6510cae 0x80c1784ae78a26 0x179435b42f185e6 0x1ad4129860e85e7))) (q (q (w 0x120c2c04ae98d62 0x2b5e56b864695d7 0x3a39cc7ed0e71 0x2abc3b947ed909a) (w 0x2ac23b9c4270002 0x682426c2f705fa 0x3a557c07107c6 0x16cc33b41fd83fa)) (q (w 0x289e51381fa95db 0x21ea577c2af0cb5 0x238a578c95102ba 0x10d2579c8e10b36) (w 0x114201fc207007e 0x28b42d64af588c2 0x1fae3dd87ea945b 0x278257bc4f90a79)))) (q (q (q (w 0x147c33a49e19362 0x1ac257dc4f315f3 0x1ad257ec60b0ac2 0x14f257fc6b104a6) (w 0x20b2580c54108c2 0x7ea581c8d7010e 0x127c05a46db8db6 0x26ec2d64b05892e)) (q (w 0x2c262488580960f 0x1a9a585c8110e11 0x16b24e0c6c51382 0x29a440b4b0d9386) (w 0x11dc23c8772961f 0x11a422f85e09623 0x2c562dc86749627 0x2c5e1a88a450361))) (q (q (w 0x28d63658a350811 0x196258cc2e50ca5 0x294c2d84b1b8bf2 0x2c2c3d44b1d8a62) (w 0x59c2bb899f0f53 0x138426c87729617 0x2c862f28658963f 0x1aa2591c1510359)) (q (w 0x26d62f38559136a 0x2c9621a84ed0909 0x2ec05b801f0089 0x15d450f85ac803f) (w 0x1b1438781ae808b 0x1eec3fb470f8132 0x187250fc7ad0cca 0x1fac3dc4b278c62))))))) (q (q (q (q (q (q (w 0x2ca652283508fd7 0x213a595c62f041d 0x18ac4754b2d8202 0x12ec3214b2f8d9a) (w 0x2cce0e0888e9663 0x23aa59ac4b70b61 0x1ecc31585b10976 0x2cde3628813102a)) (q (w 0x173a59cc2430461 0x1e8259dc7c50b6e 0x14c440ec6c5103a 0x2cfe388899e967b) (w 0x236240bc8170d89 0x21ba5a0c88f167e 0x1dec2134b4387ba 0x12a43b184b30ef7))) (q (q (w 0x17b410e8b110e4e 0x173c2ea84e10bde 0x1e743e5878d0a5a 0x206c2d988070fd2) (w 0x1a3436286751032 0x141c47288ab11ba 0x51c427421d887a 0x1e3601981428e4f)) (q (w 0x2d025a2c5b915f1 0x2d06447859f0382 0x173c3628a470f99 0x213a3e6c8eb0bce) (w 0x2cac5744a47823a 0x12ec4d64b2b95fe 0xc3c5a049ad8bce 0x19e442780d70246)))) (q (q (q (w 0x14e4079851b0abe 0x150c5744b478a82 0x159c59685309693 0x173c2f286b10a86) (w 0x2064403879d0f96 0x10f42ce88d70d8a 0x213a3cec68911d2 0x2cdc57481c10ace)) (q (w 0x2d242ce88e7111e 0x181c3594b2d91ce 0x2cb4317820f06ae 0x239c456879d060e) (w 0x19d433c85b30d12 0x1f242e7479d8d12 0x1f262f384bb0c86 0x2cf23d0c7bb0f41))) (q (q (w 0x235c4478b2d821a 0x6ca59bc43d0b3a 0x874388810b012a 0x23642ce888f02ce) (w 0x19e459b8343061e 0x238454c821d8d1a 0x1ba440f4b3d91de 0x2d2e36283b11693)) (q (w 0x2d1c470879d1679 0x23a447188df08a6 0x2cf622985388f3b 0x237a3cec5830f39) (w 0x2be210ec8ef043a 0x6f44474b478c2a 0x1dc43a74b4d90de 0x1b141a8881f0e9f))))) (q (q (q (q (w 0x2d460808373169f 0x2d4e29c802f0a79 0x15025aac1d31619 0xdcc21b88d70242) (w 0x213c47789ad0f92 0x150c2af855d11be 0x2cdc46f47c996a6 0x3fc5a049ad91d2)) (q (w 0x2cac2b3884f111e 0xc3c10e88e7115a 0x238433c89ad060e 0x1a3433a85b30f92) (w 0x23a43ce862b11d6 0x2ba454c421d8c4e 0x1f24473821d0a86 0x23ac34686750b66))) (q (q (w 0x23a4313879d0c56 0xeec0bf421d91c6 0x147c33c80050006 0x8743ce85810b0a) (w 0x1d3c1aa417f968e 0x2cbc5a2817e843b 0xc3e5a98b3c82ff 0x191a1ddc38b0d6d)) (q (w 0x18c421a479d8976 0x5fe473817f0f93 0x1b124d6c5430b51 0x1f9c3f4881b9036) (w 0x1fa608681ac8fcf 0x1ada595c5e70b9d 0x2cbe30085df048a 0x177a59bc3570ced)))) (q (q (q (w 0x19da59ec601044e 0x2b9a5a0c68b060e 0x1ddc2134b458c62 0x239c5a2817e8eef) (w 0x12ec4e185a882ff 0x177c0188450968b 0x272c2f14b478bba 0x17e435849cb8bba)) (q (w 0x96423a862096af 0x21bc0e48b0c96b3 0x150c2b2884f0b1e 0x239c21a8593061e) (w 0x2d6c52788e296b7 0x1ec459d4b5b91ce 0x458f86dd0bd2 0x14c423c84e1002a))) (q (q (w 0x1e644c584ad0a5a 0x1eec40a87cf0f12 0x16542d487b90f66 0x183a2f4c4bb087a) (w 0xc1c33c47898492 0x17a446f47998d16 0x2ba4527854311c6 0x239445588dd0d0e)) (q (w 0x10d424388e90cba 0x1b345ad88e111ce 0x16cc2e745e991d6 0x2cee0b385768f73) (w 0x294e2988a530b51 0x19d23bcc779084d 0x26dc2e7867d0b66 0x205440388030f96)))))) (q (q (q (q (q (w 0x179c36388131032 0x164c47486c70d8a 0x1ecc2d4480791d6 0x12ec2a186eb0d8e) (w 0x1b1c2c988df061e 0x204e47585e911de 0x2a6446f843d100d 0x238447188ef11d2)) (q (w 0x238c40988e7149e 0x17a62f488e7149e 0x1a8a403c27d0c51 0x181c1074813900a) (w 0x125c1988a9b0ca2 0x1a1c33c86c30922 0x205424b8610902b 0x239c21a817f115a))) (q (q (w 0x299c2d745e98bd2 0x236240ac0890956 0x20660b381531686 0xc3a3c9c793084d) (w 0xba44154b438aba 0x2d6e0e381c511b6 0x1eb25aec5670d69 0x28842bb47ad8f76)) (q (w 0x2a6c0ae8475075a 0x2bfc437820f11b2 0x16341e083310766 0x239c45686c30a32) (w 0x2bcc0bf82f50d12 0x1a2433c8b430ade 0x5f42c048ad8bd2 0x2d0e5a486c495e7)))) (q (q (q (w 0x22b45a4c58311c5 0x4341a848ad8bd2 0x2d8634685e896bf 0x223a3e6c7cd11d1) (w 0x2d0c1d64b6382a6 0x21bc46c8b631687 0x1b0c2c683c10766 0x19e417a85e902fe)) (q (w 0x29ec2f48b4916c2 0x187403484848bd3 0xdf452348d98c3e 0x1f2a523c8db1572) (w 0x1b242f447cb947e 0x15d22f4c8ad11de 0x262a456c6c5161e 0x2bec2424a3f887a))) (q (q (w 0x1874531842f00d2 0x2ae62f4817f0b72 0x2ae4587c4910869 0x17a42dc861d11ce) (w 0x17e432845e982fe 0x2d2604481ae9573 0x10325b0c4370959 0xe1c35a4b6386da)) (q (w 0xc6e0f9831a870f 0x8ca117c1ef045d 0x172c34c423383de 0xc660f983188d33) (w 0xc72137c1f104dd 0x7cc18b431d83e6 0xc560f98314862f 0x183a306c5c70c19))))) (q (q (q (q (w 0x171c309460f8b8e 0x27d60f989f48c27 0x26da12fc1e904bd 0x16fc2f949b78d8e) (w 0x1a0e2e186828be7 0x11f2223c41d088d 0x107c23d447d883e 0x9860f4826088f7)) (q (w 0x17da2fac5bf0be9 0x170c34245f78b7e 0xc160f583048d0b 0x139a275c42109d5) (w 0x108427444e78842 0x8860f3822089d3 0x111210fc1e7043d 0x10742214445883a))) (q (q (w 0x16d60f685b48887 0x27ca2dbc1ed0b6d 0x1b2455a49f38b32 0x267e2cf899e956b) (w 0x2c724f6c6c713d9 0x107c5884b1d8b2a 0x28b63688a2c9623 0x294a58fc421163d)) (q (w 0x164c0224a538b2a 0x26d636489b4808b 0x24f3c6cb13cd 0x1b7c00046dd8dba) (w 0x1b5e36b80008dbf 0x32a000c6d90001 0x1c540fd40cb8de6 0x1bce38b81fa8db3)))) (q (q (q (w 0x7ea38ac71903f5 0x1c740fd47178e36 0x109e3ba842683f7 0x1c02362c81f0d89) (w 0x1eec38147019022 0x32e3dd80ca8e07 0x1c1237dc7710df5 0x20343df47058ee2)) (q (w 0x1c6e406877c8e33 0x1c8237ac80d0de9 0x2034394471d901a 0x1b5e40786d68e43) (w 0x109a379c80f0de5 0x20043e04427901e 0x640080008e53 0x1dda38ac8010e29))) (q (q (w 0x1f843e147719002 0x1c5e3f087168eeb 0x1c4a37cc7b10df1 0x1ec43c247138f62) (w 0x1df63d887948eef 0x1b723c2c7b10f49 0x1ec43bc46dd8f62 0x1bc63b186f08ef3)) (q (w 0x1b7a397c7630e5d 0x7bc00746df8ec6 0x806100800e83df 0x3a0fac1f5001d) (w 0x7c400741e583ca 0x7ce0f9800e83e3 0x3a0ffc1ff001d 0x22340074763918e)))))))) (q (q (q (q (q (q (q (w 0x1e96468800e8f2b 0x3a3d8c8cd001d 0x235400747bb90da 0x3e414800e8f7f) (w 0x83a003c007041d 0x34107400b8016 0x83e21185b4801b 0x83a2dac4230b6d)) (q (w 0x16f42da420f8b7a 0x16de2d187e88b6b 0x2a5a3e0c59f1615 0x168c59647c380ca) (w 0x1fa611683148fc3 0x27d2400c7570759 0x8c118435b86b6 0x2c00381f2901b))) (q (q (w 0x20461e38408901f 0x207e2f685ef144d 0x1d0a414c6eb0ec9 0x290c29747438dba) (w 0x2004384486d8d4e 0x22360a985b69003 0x2be2463c6370c21 0x145433d48cd8a26)) (q (w 0x29bc0d748d18cee 0x41436f48d5895e 0x205a521c1b10216 0x37c2804a9794d2) (w 0x2c2e414840c95f3 0x2cb620689a90d51 0x195c32882af0bca 0x2d9e36f879696cb)))) (q (q (q (w 0x2c006800714fd 0x2dae26b867896d3 0xbd45764b6d85ea 0x276c52b81ac95db) (w 0x2dc62728b1096df 0x2dce2ce85750aee 0x21b25bac76f0811 0xe5c5b4486d8202)) (q (w 0x10225bbc8e70722 0x26542044b799052 0x291c1be872696f7 0x14fa393c8db06ca) (w 0x4042974a4781e6 0x21b61b9886c96fb 0x2dfe21f84391621 0x2e062d9867d0cc9))) (q (q (w 0x17ca5c1c62b11b1 0x29fa3eac6f30faa 0x111253fcacd0236 0x14f2222c6df0f02) (w 0x287c2b94acd89ae 0x2e160158540943f 0x111a5c3cb4511d5 0x20644474b898efe)) (q (w 0x2364248861c9033 0x2da64738b689717 0x13a25c6c1cf1459 0x12842d444e98f26) (w 0x29a4506852d0ae6 0x28a440b89db1476 0x262c00c84468943 0x17ca3c9c4bb0956))))) (q (q (q (q (w 0x2d6c4474b8f8482 0x12c4315865716b7 0x276c5868a0d0b52 0x1b0a5c8cb4511d6) (w 0x2e4446f48199032 0x2e5626f84a09727 0x12c00c86df0f01 0x262c255879309ca)) (q (w 0x1e4e25d85730aee 0x254256801d0365 0x13942b88b11111e 0x1de43e2820f0cca) (w 0x1a742f3879308ee 0x22ac46e88e50c86 0x27442a785490aaa 0x29a451487f30d8a))) (q (q (w 0x1f8c4ed878f102e 0x10d22b8c4bb0dd6 0x21bc3c9c58d0b1e 0x2e5e44788e7037a) (w 0x283425d8b998b5e 0xcfc3614b9b93b6 0x102c20683c10e4e 0xba41708b6911b6)) (q (w 0x195c41582af05ce 0x1c9e2d784b1097a 0x2e6c475862b172e 0x2834362876f11be) (w 0x2e5e4778a9913b6 0x2e664ed8a0d1731 0x135c30e84750ae5 0x2e4a5cdc5e90b72)))) (q (q (q (w 0x150c5a24b93972e 0x2e7646f88eb172f 0x19f443783e90d85 0x2da446d86a3039e) (w 0xb9c17082e90bca 0x12f441586570ca2 0x28344d385a90962 0x18ac4ed8a29161a)) (q (w 0x2e862a188ef173f 0x2e6e4738b9b0c21 0x237a5d1c2e116d1 0x2e4e5c98b9d1742) (w 0x10225cec1d3109d 0x6d42d74ba183a6 0x2e9e26b8538974b 0x23a410784490cca))) (q (q (w 0x9f432485e70d3a 0x1de43ee87c5130a 0x115446e88e50ee2 0x10dc5d3469d8a86) (w 0x1a7423b898b0ae6 0x2a642a785430976 0x1fcc3d6878f11de 0x28345d28b931452)) (q (w 0x2d142b884bb13b6 0x15c6477881b152a 0x14fc29c80d90a09 0x16ec3b8c4490d3b) (w 0x18ac214842b11b2 0x197454c85431726 0x545b94ba791d6 0x223c0a98b6f035e)))))) (q (q (q (q (q (w 0x12f441581d910de 0x22ac47281b50b5e 0x2ea62fd85dc96e7 0x2dcc5d34bab8892) (w 0x15542a78559109e 0x1eb452b85710ade 0x2e7c47789db141a 0x15c62b888eb11de)) (q (w 0x15d23b8c42b0ee1 0x4741174b7389ae 0x2e9e22485dc973f 0x17942f388e90b72) (w 0x12ec40d8a950c86 0x15d25d6c62702fe 0x14e426b866d1032 0x16e43e684371033))) (q (q (w 0x236440b8a690b66 0x28345d28b930852 0x12ec2a1856f13b6 0x23b454c88eb175a) (w 0x23623e6c8ef0ae2 0x16e45d54ba58852 0x118c22f86509757 0x10a446c8819175b)) (q (w 0x20662b781b51726 0x10a421581d90b21 0x12c425e8b9b1056 0x283440c85af0e4e) (w 0x205c4ed876f14d2 0x213c476856f0d8a 0x1f3431585430ab2 0x1c9e47785711532)))) (q (q (q (w 0x1f3632b84690ca5 0x103446d481996b6 0x2d125adc2af05d2 0xba432c4b938e4e) (w 0x16a42588b9a975f 0x205c4ed8a69141a 0x15c447687270c56 0x2c322b8cb9311d6)) (q (w 0x23ac31585711032 0x12ba2b8c7271726 0x2c4436985770096 0x16d429885d50036) (w 0x12cc3bc88c10f8a 0x29a43c78a0d0b52 0x205c4ed8a3b15c6 0x128426c84e11452))) (q (q (w 0x187226cc8e9087a 0xabc4cd47278b72 0x1aa419486829033 0x1a3427786749727) (w 0x2e4e5c986a29737 0x2bba5d8c3e70835 0x11242f04aef8962 0x2ed634786769767)) (q (w 0x5436f4bb7860e 0x2ee625684a9009e 0x14c406284eb0f2e 0x2e3c3534bbb8a5a) (w 0x11fc30e4b8f8d46 0xf7c0054bbd8c5a 0x12a4027847c977f 0x125405944a9895a))))) (q (q (q (q (w 0x2f0621b853e892b 0x1f625a6c58b1699 0x18ac5d64bc38dc2 0x2f1e2248538978b) (w 0x1ef25e4ca0f0b59 0x90c5cf4bcb96ea 0x1f344f0853f0bc2 0x293c2c384490bf6)) (q (w 0x9ba5cfc62b11ce 0x29fc29d4bcd8506 0x15ec4738a4f175a 0x16ec30e847f0906) (w 0x2a642a1862b173e 0x23bc5c88559109e 0x293a29dc57111c6 0x14ec27c8539178a))) (q (q (w 0x238c54c854311ce 0x238a29dcb910ae2 0x28342d78571169a 0x14ec47584bb13b6) (w 0x15c601d82568a77 0x177a53fc4750955 0x2e3254cc5e308c6 0x124446c4b4d878e)) (q (w 0x14fa5c6c5b90e4e 0x112c29f4b91889e 0x2f165d68538973f 0x27ea5e7ca1d0359) (w 0x2f145e8c46708da 0x120c5704bc58c56 0x1a3c185867697a7 0x2f5e33686c297ab)))) (q (q (q (w 0x3825ecc7650819 0x2f5c46c4bdb81d2 0x1214004850097af 0x2f7e21e852c97bb) (w 0x19a25f0c0f31599 0x17ec2dd4be389ae 0x2f9631589fb11b2 0x52c0a680cd01e1)) (q (w 0x16242c28434819b 0x1c54395825e97cf 0xc0e181866897d3 0x27ea373c6e713b5) (w 0x12ec4758beb8c0a 0xba432b4bed8962 0x1774018822e97df 0xe644274bf18bbe))) (q (q (w 0x73c0e486b711b6 0x28345a285af0a86 0x2fce25d853b13b6 0x2fd622485610a7d) (w 0x1aec1b28b5b0cb5 0x20ac30286b10d6e 0x12ec25e854311d6 0x14ec2d78b0d0962)) (q (w 0x1b143b789db141a 0x1adc1ae8bf096b7 0x1342597c5df165e 0x194c328824b1746) (w 0x138c08285329747 0x2fe6302843497ef 0x2fee2b0855d0869 0x2d1a5d3c5ff174d))))))) (q (q (q (q (q (q (w 0x10d25fec5dd08c2 0x26425ffc5690ace 0x2da24c8c519092e 0xe6435b4c01866e) (w 0x2da416f88da9807 0x1f34157824b081a 0x6f45ad4c0586ca 0x239c527858b10de)) (q (w 0x2cba5adc88f11c6 0xe0c3594b2f8bf2 0x11fc5934c078d26 0x302604080b4964f) (w 0x10fc25d8bb90a65 0x31c5ab8b1111d6 0x83c332866b0cfa 0x1dec26f88ab0b9a))) (q (q (w 0x239423b87790f8a 0xe0c35a4c0b91ba 0x151c2a28c0a981b 0x1fcc5ca85750ae6) (w 0x28a43c787a10f5a 0x2d6c29d84df13b6 0x283c6024b9591da 0x20ac46d81d50b5e)) (q (w 0x2e8c5b484cd05be 0x1a4c12584b1092e 0x2d5c32986510d6e 0x2e8e29d862b0bf2) (w 0x23842b787711731 0x23ac25d8b5b172a 0x18041dd4b959746 0x194c12586b69747)))) (q (q (q (w 0x52a602c62b0c0e 0x303e1cd8c0b8076 0x2e2a608c69316d1 0xe6c5ce4b8b8c56) (w 0x2ddc5b48c1391b6 0x179435886b70d26 0x305631386330c86 0x12ec29d860b1731)) (q (w 0x2e765ce88da9733 0x2e6435b8b771825 0x1ecc25d85af16d2 0x2e6629d86930dd6) (w 0x304e2dd8ba50c1d 0x2fcc437858f11b1 0x30545cc82031826 0x23ac25d87b30b5e))) (q (q (w 0x1f8c2b785bb1716 0x14ec5ca8b5b0dd6 0x1ac457f8c129733 0x12ec2d78c151732) (w 0x1ecc3f18b8b11d6 0x14ec5ca85bb0dd6 0xbaa5cacb5b0ade 0x11d43114b998502)) (q (w 0xfa41f58b6897e7 0x2dc626e8b709827 0x2e542a185f9170d 0x2e5c5ca4b878a76) (w 0x305e4c889fa982b 0x2e544738c1511d6 0x2ccc2d64b87970e 0x1ecc2a18565109e))))) (q (q (q (q (w 0x14ec5ca8b338dd6 0x2f7e26f8bde982b 0x1e845ef8c1511c1 0x150c5c388e913b6) (w 0x2d6e5ca88ed16b6 0x11845fe85350bd1 0x303229ac9af0b72 0xb844154b878d16)) (q (w 0x20ae25884bd0cae 0x2e325cac4ff0cf5 0x293a0bfc5ff02fe 0xb8432d4bdf91ce) (w 0x2ff63f585ae8cb7 0x236a606c6270d85 0x2da443783e5039e 0x6b2437c3371826))) (q (q (w 0x115426c4c1381fa 0x237447285e90a6a 0x135c5ad865d1156 0x19e2250c5430942) (w 0x14ea26cc68b0616 0x27242e748e59666 0x14b433b879f0b66 0x1444280843d01be)) (q (w 0x5fc2f488e909ae 0x1a1c2a185e508da 0x2d6c29d84a111c2 0x5fe2b788e511c2) (w 0x2eec3c384250951 0x3e45328a411772 0x10f42d48a530f66 0x2fb4427853511d2)))) (q (q (q (w 0x238c5ef856908da 0x237447288e102fe 0x14ec2a1865d1156 0x161c5fd40f996b6) (w 0x2ddc1c98b9c82ff 0x1d4058442596d2 0x190c4378c0c8943 0x14d63d987e30b5e)) (q (w 0x1a1c36183dd0b21 0x12ec37585348bd3 0x1ac42f286b515fe 0x14ec5ad80f90d0e) (w 0x213e31c86c28a6b 0x3002212c42510de 0x16bc31586c31056 0x14d447584251386))) (q (q (w 0x3e434386b515fe 0x19da07cc53b16b6 0x1b62212c67515f2 0x93c30745358e32) (w 0x20ae31684348a77 0x289a437c28704dd 0x1a5435a48ab846e 0xb24379873a91c7)) (q (w 0x1cee31986c28593 0x15aa472c54b16f9 0x382474cbd10a32 0x20142d64a5381d6) (w 0x109e213877e900b 0x1dfe1f283e116d1 0x1b8257cc42b0b21 0x1742599c2c1058a)))))) (q (q (q (q (q (w 0x6c22f7c5ef042a 0x12c44fd4b5b821a 0x2e76014822e96fb 0x2b925dcc49115c9) (w 0x26843de4bbb97a2 0x10a4217856a9343 0x2fb6086899e97bf 0xc52600c46d0ad5)) (q (w 0x17f458c4c0d8662 0x306633e8678982b 0x19aa573c49115cd 0x1de43fe4c1b85ea) (w 0x307e3f585b0983b 0x14442824c218c86 0x177423689ca9847 0x204e40985b09397))) (q (q (w 0x1ada612c7a10fed 0x1032613c6010736 0x1d942d886a90c82 0x28a43758a0d134e) (w 0x1fac324464193b6 0x30ae26f852e9853 0x682616c4df0a59 0x28841d74c2f87be)) (q (w 0x3e607c88de9863 0x1b0a619c6930d69 0x18ac30386ab0efe 0x23bc36888db13f6) (w 0x30d636688eb0d92 0x2ddc5b486930d71 0x194432c863905ca 0x1b0c16f8c10986f)))) (q (q (q (w 0x1ad2608c77f0cae 0x304435d863916ee 0x236c61a8c370c0e 0x23ac36488ef0da2) (w 0x239c4c84c118d9a 0x147c21a4c359822 0x1dfc61bc4970d86 0x239c234864b0c0e)) (q (w 0x30e634986c291cf 0x2c6416f877f16d2 0x2ddc35b477f8ca6 0x30d4473877f0c72) (w 0x23bc36888db1822 0x1dfe36688eb0d92 0x1b0a46dc9910d61 0x1ba41d748e78d1e))) (q (q (w 0x3e63bf80f891d7 0x1dfe21a849d0ca1 0x15d25bbc3970d6d 0x3640f74c1182ba) (w 0x1c841304c35805a 0x143c1934c3b8db2 0x62411d827b091a 0x71c44843278316)) (q (w 0x30fe1be8906987b 0x2d865328b610a7d 0x1b7a620c5b90c49 0x1b62621c15f02c6) (w 0x1b72622c2b1056e 0x1022623c16102ca 0x29ca1bac3c306ea 0x2c4584c498996))))) (q (q (q (q (w 0x1b82625c8ff001a 0x1c6254c4d86f6 0x313e15385e09897 0x314628d85110ce9) (w 0x1342629c9bb13c9 0x16e46284c5585b6 0x3166288850098af 0x2e4a4ccc0ff1331)) (q (w 0x23fc6254b93983a 0x312e0e08890983b 0x2cb262dc6d113b5 0x174a596c2bd0bce) (w 0x7a4e3c6a9138e 0x7e05d825508e2 0x10d262ec4bb11ed 0x27a45ca4c5f88da))) (q (q (w 0xa2432b4c619162 0xe3c1ca8c1c98c7 0x54c2cf81ae98cb 0x31a60e6886898cf) (w 0x191a635c3350631 0x2af42ea4c6d8c4e 0x80c1688a88957b 0x1ce639c82a098df)) (q (w 0xc52638c0d703e5 0x31ce33d8675066a 0x150429e846108a5 0x19ea63bc4fb18eb) (w 0xcd433d4c7989f2 0x2ac263dc4f90cea 0xc5433d4c7d84ea 0x2b9263dc4f918f6)))) (q (q (q (w 0x9241174c7f9612 0x2ac2640c5dd0bc6 0x21bc30e4c83842e 0x11b42f0486f8c4a) (w 0x14f45808c7e990b 0x32262248434990f 0x1642645c2111625 0x19a2646c6c3093a)) (q (w 0x2a444bb4c8f85fe 0x1c8639086d89523 0x109e20e84270885 0xa72648c7f10cd1) (w 0xbfc1a74c939496 0x2d8e15e8b62992b 0x325e21185bd1561 0x326623684630a7d))) (q (q (w 0x2f0264dc219041d 0xac2f14bc18a86 0x112463f4c9d8052 0x191264fc5410a7a) (w 0x112429f4ca18bca 0x140e28985029947 0x2c82652c5f90bbd 0x2a4c4154b218962)) (q (w 0x55c07181889057 0x55e302865081c7 0xee430f8633101d 0x1ac44fa832f0b8e) (w 0x1092653c6b515fe 0x18942e4857b17f6 0x19d433b83b90c3e 0x317c359457b8d0e))))))))) (q (q (q (q (q (q (q (q (w 0x15ec18a89f5041a 0x19dc33a80df194e 0xedc18a457b8d0e 0x1b0c24883310c46) (w 0xf6c36143b78c62 0xcbc2e3880f0c66 0x1ad457f86b113ea 0x188c628857a8c47)) (q (w 0x19dc33a80df076e 0x124c31243b78d0e 0x26441244938c3e 0x21c41a457b8116) (w 0x3e2311c57b1132 0x12fc3244a7b94f6 0x1b3425d8c2098a3 0x317e04c8a8c9843))) (q (q (w 0x2ea653c10d0a5d 0x7144184ca980ee 0x26444d4cab912a 0x22640a88878995b) (w 0x5444424caf921a 0x187a658c919114a 0x71c6554cb38c5e 0x2c5a65ac1b50176)) (q (w 0x1d6c58b4cb7821a 0x32e625d84aa962f 0x12ec65dc2bd1241 0x2cc265ec6430c8a) (w 0x26444a4b318d9a 0x1c3d24cbf9242 0x22d2660c9730016 0x330e48a800b000e)))) (q (q (q (w 0x1a662c8a10015 0x33143ca4cc79142 0x2d843d94cc5998e 0x330e0068cc296c3) (w 0x331e2be85130a09 0x3316450800d1989 0x1b0c34cc51f0d31 0x2c00688b89993)) (q (w 0x512665c929000e 0x20143534ccd8a86 0xcbc1ac839e999f 0x2a642284359848a) (w 0x334e2dc85e299a3 0x3356495843d1245 0x332266bc5b90bbd 0x140266cc3db0c66))) (q (q (w 0xe40a24cdb8a26 0x31be31c8c6e99bb 0x98c66fc6330c3d 0x12f4264894a99c3) (w 0x1e603c80ba99c7 0x33964b4855910b9 0x194a673ca650955 0x13f463a4ce98c56)) (q (w 0x33b634386c299d7 0x2c405c849b00fd 0x11e423b8b1e99df 0x14f45a9812288f3) (w 0x28404f879499e3 0xa7c12c862099e7 0x133a67ac88f0116 0x133e24c84690c96))))) (q (q (q (q (w 0x1352325c62f0c41 0x1342269c4d30852 0x12ec2d744d5885e 0x33e62f3864499ef) (w 0x117c5434cfb857a 0x33f630485df0bba 0x33fe17082e71989 0x106a680c03d0289)) (q (w 0x194a681c2450486 0x18e46314d058bf2 0x299453f8cf498c7 0x16bc3de87b31496) (w 0x225431181d50da2 0xabc16882df111e 0x209444c875b0962 0x29fe31c87cd099a))) (q (q (w 0x29fc67ac49709a1 0x15dc23a8a9a9a0f 0x5742d787b30f4e 0x2272684c6d1039e) (w 0x1d6c21a8d090b06 0x21a444a8d070996 0xf6c1f583e51126 0x22842588a7f186e)) (q (w 0xf5c3614a7f8c72 0x34263158d078d26 0x181c4508c171809 0x305e4508c169a17) (w 0x34266848d0b1989 0xcdc685c62b0d85 0x13a2686c6930d72 0x123407384590a96)))) (q (q (q (w 0x6242d785ad05fe 0xeb460880e30316 0x1d543d38701141a 0x10243b287670eda) (w 0x227443483c702ba 0x1b440e98a4f0f26 0x225442488910eb6 0xd941c883930706)) (q (w 0x181444f88971142 0x33143498d0d0d6a 0x34366848893180a 0x22545a682af0cad) (w 0x10d431b86c307c2 0x1e4c4c8851910d2 0x18143558cc50eb6 0x342444988a10c0e))) (q (q (w 0x3432684cd0d0a86 0x10d260bcd09182e 0x142294d09899a 0xeda686c5050d3a) (w 0x209259bc5b9166e 0x11844d74d0f83aa 0x28544c54d1188da 0x227423a859d1036)) (q (w 0x1b1c3188b270e4e 0x177a689c5b91152 0x344c2424d158c02 0x344e44c84370ade) (w 0x22946898c9f1139 0x177c54c85fd08a2 0x2284662826f0446 0x2e32689c0690b72)))))) (q (q (q (q (q (w 0x2fc42318451193e 0x35c689820304c6 0x37c186831101b6 0x18642dc88a1000a) (w 0x345e30c8b8c9a27 0x11fc68ccafb0869 0x344c3ca844d1a2e 0xee403485b91142)) (q (w 0x114400285008773 0x113c27e87949a27 0x10d423f8d129a2f 0x236427f87949a27) (w 0x345c6898429089a 0x1a41dc867b11a2 0xee62dc88a10c32 0x186627f84830f29))) (q (q (w 0x286c1504bdd97ba 0x345e35d86749a27 0x10ac224844d17ba 0x16e41dc84930c3e) (w 0xee42498d1917bb 0x114268cc5b91142 0x346424280031736 0xee42498bdd086a)) (q (w 0x2e6a1dcc5b91142 0x1c9c45087c90b72 0x12d45c94bdd8772 0x2a5440186430972) (w 0x1534296879f1482 0x135c28b81491092 0x184c33a86c704a6 0x315c315868d114a)))) (q (q (q (w 0x9401787c90a0e 0x226c5a384510bca 0x228444e859d17ba 0x16e432e889f112e) (w 0x189c4548899086e 0x1f22283c3b90e4e 0xee439388a115f6 0x2d2283c5070b72)) (q (w 0xa8c14e8623055e 0x15ec25e84ac8a2f 0x2fc22bdc0b5104a 0x15ec1218cc5176e) (w 0x223c28b87370f1e 0x10dc561826b00b6 0x96439382871132 0x118c22f83b90c4a))) (q (q (w 0x8442248a3308ca 0x16e2dc85071532 0x21b228bc4ff1a2d 0x34c0a488490a9a) (w 0xc4c33d84d7186a 0x89c111889110de 0x229466286c7048a 0x1c9c143862b0d1e)) (q (w 0x109433e85b90c4a 0x28cc02d87950a2e 0x11342328a991136 0x141c21584610892) (w 0x16e445483b90e4e 0x19dc18383b680b7 0x18cc4fb8a628773 0x19dc1838b3d198a))))) (q (q (q (q (w 0x11362dc8687076e 0x2edc662405b80b6 0xc13582691902 0x26bc2dc85e30492) (w 0x8ac137426980b6 0x19dc06f830b0f2a 0x3314283c68f0cea 0x16e42f18249050e)) (q (w 0x145e134805b135e 0x141a2a6c73f0db1 0x16c2dc85e30412 0x1fa43ca450784d2) (w 0x141888c808af7 0x184a2bdc5e30af6 0x19dc3438517174a 0x98c2bd867b09fe))) (q (q (w 0x141c662826704d2 0x26bc2dc85e30492 0x29fc32b473780b6 0x1f8c62888988e7f) (w 0x209415f829d1366 0x11c43ca8c9d016a 0x184c39b86c708d2 0x1a1c454873f114a)) (q (w 0x99c447857b0cee 0x3314140828504c6 0x96413485170a0e 0x178c12482110bca) (w 0x9a602d89af0b72 0x1b842a987ff0d05 0x27b435486a5056a 0x1d1454a88030c8a)))) (q (q (q (w 0x21241b9834f0e96 0xa4c640802d0292 0x178c108889f1116 0x2092283c8910d8e) (w 0x190c15784bf016a 0x167437587e30c8a 0x2b0c02e889d1132 0x223c11587950c32)) (q (w 0xc1c19783330a0e 0x1a3c33a867705ea 0x1b1c2348471063e 0x229430989cb198a) (w 0x113431586331152 0x9242f2865d1142 0x189402d89af0bc6 0x16e4134861f0c4e))) (q (q (w 0x8ae2ff843480bb 0xc34226c6331989 0x16c4d785e30492 0x1742dc82690c3e) (w 0x19dc347844c80bb 0x924134861f00ba 0x16e402d89af0bc6 0x176033818080b7)) (q (w 0x22a2134c3610a7d 0xdb4585444d8d6e 0x184a25fc1d30da2 0x152c433450788d2) (w 0x156442d45178a92 0x15ee2ac88488aa7 0xcd433880df0635 0x145c2a9895c8c33))))))) (q (q (q (q (q (q (w 0x21642a589408a2f 0x190e23880b48aa7 0x19c629c8463061d 0x2d3a39bc11d1135) (w 0x331239fc36905ee 0x33123cfc2e505be 0x229a3e4c3970722 0x21b645187e980b6)) (q (w 0x137c6158c250cd5 0x272e0db8c12911f 0x27b629c84630d6d 0x23da4fbc1c71a1d) (w 0x1d6c53b8a33968a 0x240c0a6854317fe 0x1dc47f82e9015a 0x240c3668a32974b))) (q (q (w 0x314c47d4a3385d2 0x71447f8be70b56 0x2f7425e88f697bb 0x2f763ad85690a86) (w 0x304e17282df1839 0x28cc5818bdd1059 0xfbc478889107e6 0x23da519c75b0a86)) (q (w 0x309646b8bdd8132 0x5442a18b07035d 0x314e5ee8c51837a 0x240c31b8c391825) (w 0x28cc4388c530d9a 0x104447f8bff0eb6 0x23c444883f311ae 0x12443104a3387de)))) (q (q (q (w 0xa7c12c862d18a7 0x2c0c0d7870d145e 0xfcc46b82af05d2 0x6dc1f788f102a2) (w 0x6de51988511122 0x2c0e44883f31849 0x6dc48186cd18a1 0x2c0c1f788f11122)) (q (w 0x309647f8792836f 0x21c2628cc5d1205 0x6de21481b7184a 0x240a612c58d0869) (w 0x1ecc2d686cd17a2 0x10d458181b10e0e 0x150c44888ff0a32 0x2fec47c80ff0382))) (q (q (w 0x21440db889111fe 0x19220dbc75b1466 0x1bac3f18a3398ba 0x192262ec9030d9a) (w 0x20b40e284c917fa 0xabc62e4bfd85ba 0x1d6c20a86b70bca 0x1a5421a4c5d836e)) (q (w 0x23fc62e8c130c0a 0x10540db86b70d6a 0x31763498c128d2b 0x54447d8be710e1) (w 0x2c0c47f81af13ca 0x23c43ad86950852 0x28ca581c89107de 0x28ce366870d152a))))) (q (q (q (q (w 0x23dc0a780990365 0x1dc0a381a101e6 0x6f40e0887110a2 0xcfc1778a331606) (w 0x179420882af0412 0x3174481824f0d2a 0x1ad435b84170eb6 0x235c4488415036e)) (q (w 0x2ff460e433f87e6 0x317448186cd067e 0x1adc2f2824f0eb6 0x105415781b70d6a) (w 0x132437341b79122 0x307219fc6c7105a 0x240a34ac2dd05c6 0x241c34a8c13067e))) (q (q (w 0x20b444881c5036e 0x3b40a6433f8d2a 0x240c174882c9467 0x23dc2d78cf7097a) (w 0x2ff633e83409607 0x6dc53b875b1605 0x6dc53b875b1386 0x3cc38881b29387)) (q (w 0x2640a78b97028e 0x240c5d288f70342 0x214443882e901da 0x7140e081bd105a) (w 0x104420a8a771386 0xcfc0db83f311ae 0x6de20b88910eb6 0xcfe3bd808d0dbd)))) (q (q (q (w 0x284a208c1c51121 0x28ca20bc3c7039e 0x15b2388cbff0726 0x331a4e1c429085e) (w 0xfc40db4a1381ba 0x1e262e38788836f 0x32aa1c2c38518c9 0x167c59d49f793ee)) (q (w 0x203e006880e9607 0x30aa59dc5a3194d 0x82c6374b978b36 0x304e131864a974b) (w 0x27925a4c5a51691 0x168c5fb459f8b3e 0x2d6e2d18b5a93cb 0x30825fbc59918b5))) (q (q (w 0x7b464b4c218b2e 0x316e3668cf69857 0x33ea62ec20919b1 0x1b445d04c658d8e) (w 0x27b62b089ec9743 0x1e4a274c42109d1 0x8343884c6f8416 0x2d163668b448e23)) (q (w 0x207a64bc6cd1979 0x168c4cc481f8b7e 0x204e36488129333 0x2d52521c5a31485) (w 0x1b2c5b24b558da2 0x28c00180a496cb 0x2962ca88e48147 0x32e2472c59b1859)))))) (q (q (q (q (q (w 0x165c62d4c2d8b2e 0x2d8e3678b6298b7 0x2f925a2c5971689 0x1b3c5964be58852) (w 0x32761e3899a965b 0x10f425e808b0959 0x1bbc04e45958b2a 0x2454661409d8002)) (q (w 0x2e160138b848ddf 0x174a653c27f144d 0x1f1c2da4cab887a 0x32f624784849973) (w 0x10c4661c5c911b1 0x17243294cc78b8a 0x114c29f4cd98b8e 0x33ee21e889899ef))) (q (q (w 0x12b23e5c7cb0959 0x1a41374d0f8976 0x346630f8d178c3a 0x1c9c034828104dd) (w 0x10643614d1b94c6 0x2f0e5e185f49a3b 0x22a221dc43b163d 0x347e2f285e70d66)) (q (w 0x34864bd85e71305 0x1c005800d0f7d 0x33442f147bf92ee 0x201640286a892ef) (w 0x2122668c0d50245 0x137c33247378e6e 0x349634c884e9a47 0x1c005800d03e9)))) (q (q (q (w 0x340f74d278b8a 0x34a604488f683df 0x15da695c7170ebd 0x179c3524d2d88ea) (w 0x34c627c86749a5f 0x2bca699c4f916a5 0x2ccc3bd4af38906 0x15042308ae49667)) (q (w 0x146435a4d358a7a 0x119c35b4d378d22 0xe5c359446988d2 0x34ee17f83509a73) (w 0x1acc69c83911a4d 0x3400381f09a73 0x2c00388bc9a7b 0x23da69fc947001a))) (q (q (w 0x33a26a0c9490432 0x19626a1c2e50c0e 0x1a6c54886b71322 0x351e61b86569a8b) (w 0x342c34884350c6e 0x1a6c5488d450c0a 0x352e0a8887c9a93 0x2fc26a6c1af0b3e)) (q (w 0x7c45644d4f8bf2 0x34005800703e3 0x172c3498d519a4e 0x352416f8d431a16) (w 0x354e69381f09a93 0xf9434d8a911aa1 0x1c2a548cd4907c2 0x2a426a4c6670fe6))))) (q (q (q (q (w 0x1a1c3594a919a86 0x354626584349a87 0x33a26a5c1671a95 0xe5c6a94d5585ca) (w 0x2b226a9ca910722 0xe5c69383a104de 0x355e1498a910722 0x24546acc3d30d85)) (q (w 0x354c00385cb1aae 0x18ac54883970722 0x171c68e8ce89aa7 0x18ac6a9800b0b96) (w 0x34765488391072e 0x342e3841919d1 0x2a441c883971a3a 0x347400685cb0d86))) (q (q (w 0x2a441cb83910c56 0x10641f98b688833 0x106654883970722 0x216a5b4c6ad19d1) (w 0x1b0a68ec10d01fa 0xf9416f8a9116d2 0x1b9a20cc62b0832 0x7244104a918d92)) (q (w 0x1b244e241cd839a 0x5740b3886896d3 0x224c07f890e9aa7 0x3fc47c4d5790a6) (w 0x167a68ecd1d10a2 0x3a6adc29f13ba 0x346604d5d8016 0x357e10c8a849983)))) (q (q (q (w 0x286e14f8a1b0955 0x1b126adc0871ab5 0x8644be4c939926 0x13e46434d61920e) (w 0x118c2368a2a9ac7 0x117c2338a2a9acb 0x28ac2eb86709acf 0x359421a8bb9119a)) (q (w 0x35a627c8b0915c2 0x35ae62d80991379 0x12ba46ac5a511a9 0xd4a6b6c43d0132) (w 0x13463e4d6f821a 0x106a6b8c2a1053a 0x1b8c0da834f06ca 0xf041d38a29035e))) (q (q (w 0x35d60a889ca9ae7 0x27ac2e8867d15d9 0x269c3718ae30d4a 0x337e1338cde95db) (w 0x18826bbc2bd0815 0x6fc2044d7988fe 0xbf41aa4d7b86da 0x7ea6bfc0c11afb)) (q (w 0x36062e182390652 0x29d25bbc60116ed 0x2645424d838d26 0xaec04389a4950b) (w 0x323e26f8c8e9b0b 0x361e4a8858b10f5 0x36262e585c70d61 0x261e56e89871259)))))))) (q (q (q (q (q (q (q (w 0x260256ec24b05d9 0xbb26c5c6cf0d96 0x363605b80b3049a 0x12b26c7c36f1615) (w 0x18ac5f74d91887a 0x105c3c9887a97df 0x226a20bc6d112aa 0x12ec4a04d93810e)) (q (w 0x226a6cbc6471b2b 0x1dbc5d04d99838e 0x36763ad86ea9b37 0x18926cfc04d04c1) (w 0x367c1504da18906 0x155459a4d9f853a 0x368e00d821e966b 0x191426082771309))) (q (q (w 0xf0c6264da58c92 0xaf420589d9078a 0xdc41b486e0989b 0x32b665689409b4f) (w 0x30b44a04da9853e 0x36b62418a089b57 0x365a6d5c4751b55 0x1c7410f4d978c4e)) (q (w 0x2b442734daf8db2 0x36c60b186d295a3 0x34526d9c5f90d65 0x23ac3624d158446) (w 0x16640e38b7891d7 0x35e26dbca4d1b6b 0xd1c5b74d798c5a 0x59c5a14db99686)))) (q (q (q (w 0x36ee44d895113c6 0x1cbe3bd872f04bd 0x36f634583910d69 0x1d026dfc1090da5) (w 0x33a26e0c3e907d6 0x1f343c94dc38bfa 0x363c4ae4dc58c72 0x3704127824b1a86)) (q (w 0x342a6e3c2af0da2 0xb5c6e4c7410d1e 0x12745ff4dcb85a2 0x293434386b519da) (w 0x1324508840d06ca 0xabc6e38dcb12b2 0x248c36888f912aa 0x2ace33e8ab29b8f))) (q (q (w 0x371a6e5c28b0341 0x373641b858b13c6 0x1c443a04dcf85b6 0x257416782d5007a) (w 0x278c6e38d8f106e 0x1b3c2c587930b1e 0x25541578dcf12b2 0x49a6e3c92311f2)) (q (w 0x13045994dcf81d2 0x2a442a783c31667 0x19f44e08d8f1b6a 0x33b4361895d149a) (w 0x23e445f8953126a 0x1dea6e8c9230d9e 0x1f345274dd38a9e 0x375e1d28b4e9bab))))) (q (q (q (q (w 0x1d6c6ba89951741 0x37324cac3c706da 0x25626e3cdc703b2 0xf405c4dcd99d2) (w 0x1d6c3688b789bb3 0x36466680449bb7 0x59c26b85010da2 0x6744a880410cf2)) (q (w 0x16343c986bf032e 0x248c4aa8dc10b16 0x1a1c6db40419136 0x2a5c2ba84d70cf2) (w 0x226c4a8816713c6 0x22b20cbc9230da2 0x2562666c67909ae 0x333435d87cd1ba2))) (q (q (w 0x278c22a81670da2 0x1042c5879312a2 0x248c48789551b8e 0x27fc28b40419136) (w 0x1ecc2ba85ad09ae 0x1b44384870714d2 0x25444f18167133e 0x243c0208d1d0b16)) (q (w 0x1dca020c89b1246 0x424024850f091a 0x6242d785ad0206 0x283459181af0316) (w 0x1d9c3b687070e02 0x1ad2246c1510eca 0x10241b28a4d0ad2 0x65c5278455091a)))) (q (q (q (w 0x254c49a875b0da2 0x226c47c88bf12aa 0x12320cbc923078e 0x22fc4a989350eb6) (w 0x1da44d386a508ba 0x29343658a350812 0x65c33e868712ba 0x21ec1e3889b11f2)) (q (w 0x65e491890f0082 0x21ec0cb899510b5 0x248c47c890f0082 0x1b444cd40419136) (w 0x1a12246c75b032f 0x1c7436c450f8a16 0x1d9e0a883ac8e3b 0xbd417f804112b5))) (q (q (w 0x2f8a020c8f9121e 0x12243b949958cfa 0x42402789e38a12 0x15d42d685af0206) (w 0x28344cf859f1606 0xeb43ac8a570f5a 0x254422a81670da2 0x24d43ad858b0f26)) (q (w 0x226c45f895512a6 0x2ab60a88aac946b 0x40c08480490da5 0x1b640a88b23035e) (w 0x1c0c52b818b04f6 0xdac1b383ad0eb2 0x254c49a840b0812 0x54449188f9117e)))))) (q (q (q (q (q (w 0x28d443d8aad0da2 0x1d6c44d892311f2 0x42402689e28093 0x15d42d685af0206) (w 0x6b40d783b11606 0x1c1c3aa87a7141a 0x62e0b387650eda 0x13c1d88a211605)) (q (w 0x40c08486d3009a 0x9ee0b381ad035e 0x15d42d684dd0ab5 0x1c243838a690f66) (w 0x1e1438f895b04f6 0xdac2b486d903f6 0x24d41b28a4d06de 0x4a447c88bf12a6))) (q (q (w 0x248c368816708aa 0x7642668dd88ab7 0xb0c162883712b2 0x6bc13d80810db2) (w 0x59c45f8953126a 0x1224397427b855e 0x16b42d780550a12 0x1ecc1d88b030aea)) (q (w 0x1c24383875714d2 0x62c2ad840d04f6 0x254422a81670da2 0xf0c43d858b0f26) (w 0x24d402483c5078e 0x23e445f895512a6 0x1d6c44d89230526 0xf1428488aa8093)))) (q (q (q (w 0x12242ba834d0b5a 0x1ecc6bd8375081a 0x62c5e78a690dc6 0x1b44384870b0e0e) (w 0x11540b3899f0f82 0x24d42c5879312a2 0xdb445f895512a6 0x5444008d7480ab)) (q (w 0x347402a887b078e 0x1043ad804910b6 0x226c49188f9121e 0x106491889b038e) (w 0x102024c16b1695 0x1ba4569404187e6 0x1f346a340558f7a 0x9ee1f287408317))) (q (q (w 0x6c2161c63319d9 0x58c36980930212 0x36e46228a5702be 0x71c6da899b17ee) (w 0xd341b38db4869b 0x742da85d4869b 0x311438c86f50222 0xd4c64a82f705fa)) (q (w 0x17da2adc219069e 0x115e2e885d508ae 0x1d3c17e8d7f1685 0x20ac32b45f78d8a) (w 0x1c0e17488368deb 0x1cbe1b88213069d 0x57c6d847858db2 0x36fa400c6d90f83))))) (q (q (q (q (w 0x16d42e848ab8206 0x85c109884c93c7 0x16a2510c25b04ba 0x32e42f74a358aaa) (w 0x17be17e884d0dbe 0x24d444d86d10699 0x248c3ad88bf12a6 0x16cc1db434d91f2)) (q (w 0x1a1c35985e50ba2 0x23e45148ae30432 0x23841a6890e955b 0x16e41db434d8082) (w 0x19aa5fbc95717c7 0x83c287c6670a1e 0x1b8438c8cb98ffe 0xdac1b38ccd8db2))) (q (q (w 0x35fe5f1895a9a8f 0x2342ad855916a9 0xa7400a82b7109a 0x27ac1a983a30546) (w 0x28a4525874f15c6 0xf1436882190d8a 0x213404889408ab7 0xa7400a82b71b63)) (q (w 0x27ac1a983a30546 0xf1445f8953126a 0x19dc55985de9b6f 0x2a643c94ab38b72) (w 0xf1c43d89550b72 0x844491890f069a 0x1b14525874f1b6e 0x29342ad89570da2)))) (q (q (q (w 0x1d6c491834d12ba 0x243c47c804111c2 0x36de49a8953117e 0x139c36e825d0091) (w 0x199c335867f018a 0x1263be88170fe2 0x7ec36c8719041e 0x1d3c64a872f042e)) (q (w 0x256c17f86c5169e 0x254c49a855b1b6e 0x10447088f9117e 0xf0c1e286d10eb6) (w 0x2574491890f069a 0x12fc42d455b949a 0x256435882bd17fe 0x16cc2e8862b0bca))) (q (q (w 0x16342c7858b084a 0x1d6c4aa868719da 0x14340224db78432 0x31433486851b0e) (w 0x9741d380150dba 0x1b8414e82a10ffe 0xdac20083ff03f6 0x256c17f8c9506aa)) (q (w 0x292c3a78ae31b6e 0x205c3628a290fe2 0x22fc4a989350432 0xf141e086d10eb6) (w 0x1a6c1e3887b0786 0x162c2dc8424808b 0x1a164ab86870b1a 0xbfc1e28d47069d))))))) (q (q (q (q (q (q (w 0x361e1098ccc9a8f 0x1b143f8874f1a8e 0x1a144ad82ff102e 0x1d6c45f8953008a) (w 0x21ec1e183c50da2 0xd342ad869b078e 0x238447c890f1246 0x6a444d40458082)) (q (w 0x21ec0a8889a869b 0x156a342c3e70ab7 0x1a142adc41b03b6 0xd4c1b2837310b6) (w 0xa7415182af069a 0x37326a3c219075e 0x174c15785e50bce 0x36de00a801d0542))) (q (q (w 0x256415082af19d1 0x17542f285e70032 0x369c3e385b50ba2 0x96c2f78db706a6) (w 0x254c49a8d4704ba 0x2ac22f7c219117e 0x97412d83691b6e 0xeac397834f06aa)) (q (w 0x86445f8953126a 0x351c17f85ee9a8f 0x1d5c525874f15c6 0x205c3628a290bee) (w 0xf8413d45ef8432 0x1a141b2855a84f7 0xa741a682af06a6 0x36b22adc3af0546)))) (q (q (q (w 0x2a644a8822909fe 0x11d421a87410af2 0x298c62084930c66 0x216c2ad82590752) (w 0x234426b867d156a 0xbd45da867b0cee 0x269c4ed87ad12aa 0x1d5c52585b91452)) (q (w 0x255c362874f102e 0x226a2adc6c90bde 0xda436c86859156 0xd5412e825b11a3) (w 0x156c1d5872f069e 0x1d5c45f8953126a 0x1b24362874f102e 0x2ed65898ad48ab7))) (q (q (w 0x255c17a83451565 0x19144ac4ab38422 0x177c56486270bca 0x96414a85b914c6) (w 0x84455983ab1883 0x1d5c2f789570ab6 0x1f8c51489a7102e 0xd522adc6c90dd6)) (q (w 0x254c49a8c9511a2 0x234617f872f117e 0x7ec10786810ccd 0x57c44d4d478f8a) (w 0x234410b8d470dba 0xeac397825d04b6 0x156c4ad82ff15a6 0x1b143ab87f10e9e))))) (q (q (q (q (w 0x254c49a85ef102e 0x238447c890f117e 0x1b24022875b0082 0x160c6a8455b92ba) (w 0x20dc31586570f9a 0x255415a82b312b2 0x35544ac42b3855e 0x37222f7c5e50bce)) (q (w 0x179c2f7895904f6 0x1dd43fd86828bdf 0x1a9435485b50a9e 0x33a23bac6c90ba2) (w 0x179c2f7895905be 0x2b8c3ba45ef8bca 0x24c44d4775934e 0x23460d9889a8ff7))) (q (q (w 0x23826aacc431135 0xa741598db10ff6 0x22fc4a989350546 0x10447088f9121e) (w 0x9ec16187408567 0xb0e5568391072e 0xd3412c8dab0c49 0xbfc56983ab06aa)) (q (w 0x1d3c161895b0b76 0x205c362878f0eae 0x23e42e6821913b6 0xb0e20c89590d9a) (w 0xf9413d86011a71 0x1141618bf684f7 0x243c02088e10eb6 0x142c56847fb8ab6)))) (q (q (q (w 0x16cc333866b0652 0x36ec2b78dab0c4a 0xd541a682a10572 0x22fc4a98c950bee) (w 0x1fc44ed878f1686 0x964362874f1496 0x205c3ab83ab04b6 0x34e22fbc2ff0d9a)) (q (w 0x1f7c3198da50bca 0x32413d86dd0d86 0x16cc333866b0cfa 0x256436688bf126a) (w 0x189c650427b8832 0xa5413d861f0bbe 0x9742fb8211042e 0x1fc43f183ab04b2))) (q (q (w 0x205c3758b430eae 0x255c3fd895b05fe 0x1d6c47c890f0586 0x2564366804111c2) (w 0x9ee022855b0832 0xb0e049808d0db9 0x1dd414e82791b4d 0x16d43e382f70746)) (q (w 0x156e57182190ba2 0x9e42fbc25b0539 0x254c2f7855a8eeb 0x226a2adc65d117e) (w 0x24d41b881fb0586 0x25723efc8bf12a6 0x17bc4f1455b8ab6 0xd3415145ef8cba)))))) (q (q (q (q (q (w 0x1f1c2f747fb9696 0x1dd42ad834f1b4e 0x28a4525874f15c6 0x254c4ae86c90d8a) (w 0x156e10c875b117e 0x350c1c883970e81 0x18cc2d985d10bca 0x1b345148ae3076e)) (q (w 0x156c20c8ced12b2 0xf04022875b121e 0x238447c821904f6 0x292c3fd455b8082) (w 0x97434245ef8d8a 0x1cbc1b486d90bde 0x1dd464a868586aa 0x1b243628a4b0e9e))) (q (q (w 0x22fc4a9893512ba 0x1c6c22147fb85fe 0x369425d84c50fb6 0x110e36685d30c92) (w 0x35c43a880f706fd 0x5422185eb0e2e 0x3de19282190542 0xabc14b8d731135)) (q (w 0x32541aa85ef01ee 0x1d3c57187e30eea 0x28a43758a571496 0x256436689db0d8a) (w 0xbfc3fd869b0832 0x24d410c855b12b6 0x23e448788bf12a6 0xff43ad804111c2)))) (q (q (q (w 0x15e207bc27b008a 0xacc4268951009e 0x19f426b86a5047e 0x24d42dc86770cf6) (w 0x276c3d688bf12a6 0xa7417a8a29134e 0x23e43a78353002a 0x292c02088e10546)) (q (w 0xa8c3ef890f0d8a 0xbdc17e83a50746 0x1b243628a4b0eea 0x255c3fd895b12ba) (w 0x23843ad827b01ee 0xace48788f90082 0x1dd41598685069d 0x23e445f8953126a))) (q (q (w 0x292c13d804111c2 0x257436486c50e9e 0x2542159c90f0eb6 0x2a6444d8167149e) (w 0x255c5a589550b72 0x269c4ab8ab31882 0x84437587e31452 0x1b841968ab485fb)) (q (w 0x83c0b187c70222 0x351c37c80490dba 0xd34060829f04f2 0x1fc445f8953126a) (w 0x269c3628a4b102e 0x1b2417f8b4b1452 0xe8e13c8da88223 0x5740aa867f09cd))))) (q (q (q (w 0x83c1e886670cd6 0x1c5c3be87c70ebe 0x1cfc1d18d471b4e 0x22fc4a981111bae) (w 0x292c40b87f107fa 0x1b2417f8b4b0d8a 0x1a04370411192b6 0x31410786690f8e)) (q (w 0x205c3f88d470092 0xa6c6a386dd11a2 0x44412e825b074e 0x84c17e895b05fe) (w 0x295c3f882b3042e 0x257436489db102e 0x243c45f8953126a 0x1d6c02088e111f2))) (w 0x12607b827b008a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14647012050793696149510),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(15,70427603630808318149271692),(31,954875282531164297),(32,963872587053916246),(34,963875885857292374),(36,1117010367815794774),(42,13023919262985399754778),(45,16309346334),(46,981896331680506002),(60,62871706577759590912499848),(78,1582191371073917348503010435743750),(81,11678122127),(82,1540278906819895321),(101,129660319644891343849947155),(102,534854176828936409132123234440),(113,85837090770293658317168659),(123,963872587053326422),(124,11677712430),(171,1121528814205796553),(191,1121521666239439063),(197,1085497267870728368),(203,423374103127654432),(213,38688577850852159369953294),(219,12953460790),(230,83572547657757),(242,80273610948643),(247,68915413320611904489603206),(248,1085491764809252998),(249,98416089710726),(250,124804368777350),(253,14905419600110310195234),(254,92918531571846),(255,95117554827398),(256,99515601338502),(263,23757373539),(270,1950088878576943126),(271,10847144907794660253702),(272,10847144912192706764806),(277,9187528014429429596364),(279,819750800968704134),(280,1035923583082487942),(281,1035927981531652230),(303,1342097980676988938),(304,1342104577746755594),(308,972895730301067431),(311,837765199746654346),(317,963872587053187132),(353,122406174417886809864421391),(356,2271877479334687806636249575604240),(376,1080969475564880016),(377,136903694680169),(385,13651113095329265180691),(386,11289920815357093109778),(391,1035946675981140168),(394,837769598330101906),(395,1089973376620331187),(396,1089971177462849682),(397,1089973376486105234),(398,1089973376620322962),(403,25942769221037435847080815516898551768567796441114),(414,12684796050),(415,136126905203972540194209550650157849239558),(422,963817601069408271),(428,1116998273120755879),(429,837771247530205330),(442,96718788228419618550841369),(450,869296444452053046),(451,1121530462130938039),(475,136905506963638),(476,1121530463943147701),(477,1121523865061089449),(520,100059182276625),(523,529898786573498728525737713712),(524,16712081601),(530,9003105606939157643476),(531,247614002861602096447494873094),(541,17115838912022541379696567684838801414),(546,2068998919981883390543564107759622),(547,12027736550504451858438),(550,1044953873154768926),(555,891425031574052344718489354278),(564,136903225057464),(572,2028466291749516073564784185065478),(573,1486230763086635018),(574,1486237360156401674),(582,35738154827808),(585,15168282794),(586,62871706699349633019265160),(592,53199119357155448965939336),(596,827043686091145484349154623558),(607,423374102792110105),(615,15906709713),(617,16107839632),(618,117112015749264),(620,1121529911972421813),(627,12470404365078758055954),(628,282280555275775397087943393298),(629,12470512453668838203410),(641,133055269986450),(643,1117024664621293736),(647,112443752355270242096021554),(651,136353804386393),(666,13097638680886774136866),(669,1080992019110232241),(678,11326751249810657181730),(681,117657945448526),(696,70124486732194071539032209),(701,83571004612638),(714,12322888959833657434129),(719,10551947470165694996494),(730,23757471843),(731,10551929453568162258970),(733,16242229475),(756,75264598451599862023159995),(759,35559445268434488481705316839393116183),(761,13282160193960348811304),(762,13282196222757367775272),(763,11142099159290017587238),(774,1117024664621465800),(775,1080992019110232232),(776,74962293209726508034818248),(777,1117024664621220008),(780,134704335896755),(785,9664061455),(788,32946918311657541894422572),(800,316949224232488240312916312096),(801,70427603743407104456769676),(805,132504708554922),(813,8892393620597372199057),(824,1049465171511795922),(833,1675403390463148084),(842,7121262966551994310710),(844,136355885498548),(846,8929206035155875692742),(848,911162559004888571988586995760),(866,28992077918),(873,14351864145614343323654),(874,1116976274834137143),(875,14499438098204019736582),(876,14315123789751604543522),(877,2312442300355490579888528234397714),(878,14942159955973048975366),(879,15089733908562725388294),(880,15089887040847405711394),(881,3449143),(882,3023169),(883,70375053066272),(884,3547451),(885,27717009502),(887,837768498281513018),(888,3350799),(889,14499591230488700059682),(890,8892357583554284748976),(893,3547417),(896,3416349),(897,8892294519963012218896),(898,3547421),(899,3383583),(903,38689094571364202219560986),(904,75263159357832243644145800),(905,3318049),(906,14647165183078376472610),(908,3187043),(910,10884029392041627942946),(911,136905506881720),(912,11031603344631304355874),(915,133606502359242),(916,3252579),(919,11437526291494759424041),(920,316932297315451575566866841614),(922,20335034462),(923,824241750708305944),(924,316946806048744545341571121166),(925,16376103085),(928,963869287847886934),(929,11326598117525976858630),(930,3383607),(932,1400645325454360590),(935,3547447),(938,3383611),(939,3416379),(941,95),(945,80273610948709),(947,11584825526706189361181),(949,864757652734271518),(951,3547457),(952,8929264583050610270409),(953,2028448957264014187361744988487686),(954,11142108172536586280998),(955,3318091),(956,14942313105852063088706),(957,15052993570294320398402),(959,8892375604000108183752),(961,3187019),(962,64473845642157266535594521106070208546),(964,1080992019110232231),(966,55616491349509745386070151),(967,3514703),(969,15302459549),(970,80273610948638),(972,1121529911972389045),(973,2842967),(974,13577380161132188786736),(975,1085473625149415454),(976,3514711),(978,1089951383434608754),(979,3383643),(980,2842911),(982,3514715),(984,1080944184179867760),(988,1612413468148555846),(989,702641815480746012),(991,1116991675178483832),(992,117570471193471488694116358),(993,15838961803),(996,1121502422503882782),(997,13245185627274198171662),(998,132506990485680),(1002,2271889873848535090615370251567138),(1008,4722762847470307696671),(1011,24764219486),(1012,15503081502),(1013,3023201),(1014,684627416971264024),(1015,3383667),(1016,3416435),(1017,3449203),(1024,16616688732437931716369072554770653190),(1026,38690090808160015501164576),(1027,32946918311657541894422577),(1030,1035923583082487945),(1031,1026919683100868776),(1032,96718788228419618752167965),(1033,36574286156393677350109216),(1034,316941062765653171007949889553),(1035,27918336094),(1036,6530723914526893768736),(1037,28455207006),(1038,23019389022),(1039,2454431560583041301546289728946210),(1044,21542994014),(1045,8892398121998580613296),(1062,16616688732438838669006218255830958086),(1063,134156593365165),(1078,7651246110),(1079,1017924578943811722),(1094,86441553801710807428620317),(1095,284755831186615783449415794710),(1109,117570471175457090184601610),(1110,576512435457507354),(1112,819735405792378934),(1114,837749804301860922),(1116,864771402066083904),(1118,80273610948686),(1120,14315123807345938333762),(1122,981864992377716826),(1123,74962293182703809416765640),(1126,16309305557),(1130,23879015370781403396653070),(1132,129757540466892),(1133,1121530463204966609),(1137,1121515068766748853),(1138,12618090910408166268998),(1139,133606502006965),(1140,136355616858326),(1141,4722789854223926640666),(1211,1040455773099180166),(1218,200118431744044),(1219,8855301942176215605295),(1220,1504246261309063238),(1221,1504264403250921542),(1222,196819561537603),(1223,196819561537571),(1224,15302598865),(1225,3383655),(1226,1666466566462398514),(1227,11843233051280771596310),(1228,26599578080260235488075790),(1229,4722789856972772868128),(1230,1117024659184681049),(1231,10551947470165694996502),(1232,13023977812529133256736),(1233,2941215),(1234,2596381181641910286021285139103758),(1235,3449209),(1236,3088705),(1237,316949224343213728106459562016),(1238,1585386374436733008),(1239,133606233923782),(1240,1026940026482163865),(1241,3383599),(1242,299615645461918801333137440793),(1243,13872496542763753201752),(1244,8486484160886587252763),(1245,2892063),(1246,13023824671998182866958),(1247,1697887849535553558),(1248,4722911482202540408888),(1249,119311374590104),(1250,576512435256164384),(1251,316949223900487379383126261798),(1252,3481959),(1253,86441664338046867269173273),(1254,1026940026280878283),(1255,3023183),(1256,3547423),(1257,11142297321521979711530),(1258,32946918275615548856664098),(1259,3023151),(1260,96718788444595699400957984),(1261,28723642462),(1262,2482463),(1263,8855139778499468304443),(1264,8412683683694915035271),(1265,13209463093723271061542),(1266,12618090908207934595091),(1267,1020099166546584232057572294688),(1268,1094477525801844870),(1269,11437526296992653131814),(1270,1121514518809747640),(1271,118211527385238),(1272,8892375605098747134086),(1273,1288059732078305294),(1274,837771247731761298),(1275,12886081569),(1276,2629947),(1277,16175136976),(1278,1121523864993988761),(1279,136905506832562),(1280,16175087818),(1281,103914385440826),(1282,1121530463808848073),(1283,12952387614),(1284,963850593868234838),(1285,55314591967526261657600136),(1286,3514721),(1287,2892097),(1288,1445725855438995488),(1289,16242073755),(1290,3481935),(1291,12885958686),(1292,105563317870616),(1293,232756908816962640674497576974),(1294,1292603468108398624),(1295,35063091961365645899743306),(1296,2028404386284037923464322595741730),(1297,105565599572026),(1298,119859653386330),(1299,2028448957264014187371642338213922),(1300,28186771550),(1301,1094495120471548102),(1302,3468384238362759135264),(1303,3481903),(1304,125906967806108),(1305,65288783476248604570755208),(1306,12987084355170590130249),(1307,2629943),(1308,1292563883072208918),(1309,3449175),(1310,2810143),(1311,12322934004626561294410),(1312,3383639),(1313,8296213655892576140887563882840074),(1314,2547999),(1315,118761685827607),(1316,4722789847626051534862),(1317,3547439),(1318,9150548936445525671993),(1319,15302615240),(1320,1117010367546597430),(1321,64383048328715367900954771),(1322,75263602133733207933354120),(1323,3514655),(1324,1121530462063755417),(1325,1876156),(1326,1589797059895279630),(1327,986407080079573139),(1328,136905506963634),(1329,133606502359210),(1330,3383631),(1331,2892111),(1332,3416411),(1333,136905507012824),(1334,136352327802993),(1335,2744607),(1336,16644055070),(1337,132505111470256),(1338,16644571265),(1339,136351656714294),(1340,2941271),(1341,1425454),(1342,13208413754460270542886),(1343,132505178316830),(1344,136354877939814),(1345,16309330130),(1346,232756605441688001758707834902),(1347,132505111175335),(1348,74962293209726508034556072),(1349,1035930179346415643),(1350,4722789838828884639758),(1351,16644964481),(1352,66526762369056),(1353,132505715417264),(1354,3481969),(1355,23287824478),(1356,127008761258150),(1357,13557538989),(1358,96718788228417968880746513),(1359,6494024117452704669832),(1360,614091105974093065720966881456),(1361,7084382987553988771984),(1362,8486484158686758821927),(1363,35063091961344752762634262),(1364,65289669010057027776749704),(1365,15200693644016407478328),(1367,58337054090517623562469515),(1368,2028404384168011861222355525255174),(1371,977373487780929670),(1372,1121528814205984976),(1373,13208332681418425950255),(1374,1400676115538296870),(1375,15167873163),(1376,1085497266260017296),(1377,15167774859),(1378,96718788480624496352821280),(1379,113643749955255696299327544),(1380,16175087786),(1381,13651108582383788974135),(1382,118761685434451),(1383,7969930299079226622057),(1385,11585073225236054728730),(1386,1085497268072218825),(1387,316946806196318497931247566862),(1388,132506722107441),(1389,1612416766616289350),(1390,8855301948225745174700),(1391,9150449786876590481433),(1392,1094495120404332698),(1393,3449191),(1394,125358889861320),(1395,125358487199944),(1396,75264635363109006095352008),(1397,120410617364619),(1398,69955552220664109067963232467118645286),(1399,1085497268138287153),(1400,8043744272225300602907),(1401,120410617634955),(1402,119311374540934),(1403,1094495120471548054),(1404,119860459282588),(1405,133605831172309),(1406,1121530462063894697),(1407,136905573990569),(1408,118211594494102),(1409,1558295503815794719),(1410,923334690366144648),(1411,1292603468108464160),(1412,120410617782426),(1413,4722789856972504432672),(1414,70375053131808),(1415,125358554308808),(1416,2028466290842674116885172300431366),(1417,127007620407462),(1418,134156727935186),(1419,16926990841650492131688462),(1420,1085497268139204777),(1421,1121528813870252208),(1422,38688873246482259215908886),(1423,2028466291749516060052333485178886),(1424,132502963167313),(1425,86441664356061815668711446),(1426,68916704768357243251392650),(1427,15168397517),(1428,1292563883072307222),(1429,13208413754460270772294),(1430,299615645461891771489036132384),(1431,9187564043226314375342),(1432,1657386792527921231),(1433,18777373889420711876228171802628988962),(1434,106390195037557474279890976),(1435,1121530463943188665),(1436,1035925232752582790),(1437,12617969311018801094687),(1438,1121523315976364201),(1439,38689094625413994817773590),(1440,1121529913046130869),(1441,4722789854223926706202),(1442,7584022607),(1443,1044962122311319752),(1444,10551893412126692425745),(1445,4722789853673566847002),(1446,3468384238362692026397),(1447,4722789852024635015190),(1448,38690090763120168722120729),(1449,118761685926023),(1450,51682952618009),(1451,1121530463808970968),(1452,15838306347),(1453,10551929453568162258958),(1454,1121530461929537689),(1455,11437373169657520209951),(1456,874050957662513207375844466702),(1457,96718234826095207838384153),(1458,596758433233301074223644999712),(1459,12507189738243388162054),(1460,544987237864570912),(1461,134156727500883),(1462,134156726722611),(1463,4722789838828884672534),(1464,2332724719933924086383570313297926),(1465,1558361475855900698),(1466,15975456864322930016288),(1467,1121523315305357481),(1468,4722789856972772933664),(1469,10589007594799740944416),(1470,16175136849),(1471,2028466291749552967052931537059858),(1472,1666466567536140370),(1473,132506319536332),(1474,118211594018951),(1475,1121529912375042229),(1476,14462706768234112671750),(1477,16175087834),(1478,133606502359258),(1479,7627077366491404415415201427030088),(1480,1040450275608019079),(1481,511805949951477851509452113648690531991618),(1482,1094498968963268755),(1483,12618090910408166268950),(1484,7084346957107501006992),(1485,133605831139541),(1486,819750800968704143),(1487,972895730502123655),(1488,1441187618913452057),(1489,1121523315305275561),(1490,1117025214175502509),(1491,1121523315976626377),(1492,1085494518957547718),(1493,1094507216106086601),(1494,132506990485703),(1495,1085495067505336465),(1496,869295894964732061),(1497,1044962121573015718),(1498,1085497268072161446),(1499,133605830877365),(1500,125358889853128),(1501,132506453745868),(1502,132506319544525),(1503,68915893012521213693763723),(1504,118207567044679),(1505,2434149150677748454006948261855266),(1506,132505581273289),(1507,1040450275608510665),(1508,1445725855439061024),(1509,13023977812529401757728),(1510,851282595832750218),(1511,38689094575859555442573334),(1512,16175014089),(1513,1094495120403939467),(1514,133605830910133),(1515,8966180589195830591676),(1516,15200693613226860347424),(1517,63475173277808086433841299),(1518,819684822149750799),(1519,136354006221005),(1520,118761684885527),(1521,136905507004598),(1522,1090003615606243529),(1523,125359024046237),(1524,247603725590029681966163705866),(1525,136905372598473),(1526,86441553801713007995387935),(1527,132505111371921),(1528,8560329705972183711912),(1529,129757540073547),(1530,1121523315238314134),(1532,9187564044325960188108),(1533,1121521666105204940),(1534,6936804533563976482933),(1535,1121521666105114777),(1536,1117020815256895700),(1537,1121523865061171353),(1538,136905372663977),(1539,136904768413877),(1540,7674638247921580048399),(1541,65288783422205408773849233),(1542,851282596369686674),(1543,75263602025646816876478609),(1544,12765570287405265018909),(1545,132504708571309),(1546,1085497268072095913),(1547,136905372303390),(1548,133604757094517),(1549,1666430276136091730),(1550,819754099772031030),(1551,13614273638832905256992),(1552,4169450606598625550368),(1553,1089990971155439762),(1554,125358017413277),(1555,1121523315305160857),(1556,13023977838920633810992),(1557,29922832695026112912244742),(1558,1504264403250921486),(1559,58337349238422802915295372),(1560,1562782060006162458),(1561,136903694680245),(1562,116009685147786),(1563,1062974870412394684),(1564,136905036890293),(1565,247605539200120032794440384522),(1566,100059920646177),(1567,9150404751430072582169),(1569,123615100291544634567647238),(1570,117269494144196338226946082),(1571,122407096840658888262115334),(1572,132504909906065),(1573,100059182276633),(1574,556755123998934767773761932026988382666784),(1575,1044962120431968431),(1576,131953609809974),(1577,15839371434),(1578,8892272008013733568687),(1579,133606166700245),(1580,981904030141407378),(1581,193521630437408),(1582,136355683721389),(1583,38689094571364202219560982),(1584,601707171482019217629267410998),(1585,132505111339181),(1586,111225640025577860217970735),(1587,10551947455322220896270),(1588,85764121804817),(1589,1103514961828012178),(1590,13577871061738244931632),(1591,13423190173),(1592,98416425255046),(1593,8966135548799832473746),(1594,1035946125889290374),(1595,8486488680432355401862),(1596,1094498968963571890),(1597,73450582456316567458594962),(1598,16616688737389691836617105506075492358),(1599,8412701705241055789210),(1600,8523413684433464967302),(1601,136123914015001899112730726362450023825418),(1602,1040450824424702118),(1603,8412701704141543784598),(1604,8523422700980582056135),(1605,127007620407335),(1606,1098998170074448028),(1607,111829918476942290041921591),(1608,1878064824006098994),(1609,4722789847626051567654),(1610,11437499272096421175334),(1611,13577668391508340703279),(1612,128107534688406),(1613,1594328697606103079),(1614,38689094508320405579890717),(1615,69823878784448976383066262),(1617,1040450275608436886),(1618,1121528813870399654),(1619,18112759891526742782501747786997104674),(1620,62871706577752443885592712),(1621,13208337187767973437478),(1622,117653515919375),(1623,102265051004955),(1624,1080966175620202523),(1625,132506319167658),(1626,62871226962395530910769183),(1627,232759023588511171590498803726),(1628,1010270910756019956886756818994),(1629,864753256096997423),(1630,119860794843274),(1631,105557411618831),(1632,8929251051358054056050),(1633,125909249769676),(1634,98967590600734),(1635,1876186),(1636,1117025764334076084),(1637,864790096045736000),(1638,61479228978961837655872615892151238690),(1639,38690090862203211029610528),(1640,819740354534367366),(1641,133606166544550),(1642,8486466149785069477952),(1643,133606233923750),(1644,16175112368),(1645,119861130453138),(1646,65289410570967669760229511),(1647,15168135341),(1648,15168037037),(1649,16106790929),(1650,1117012564556595289),(1651,15237433987234829778958),(1652,16175136944),(1653,8966153565944704819334),(1654,136905507045564),(1655,435806883542358030672054009992),(1656,7969961829223346929810),(1657,788210208870621214),(1658,14027391120),(1659,8486475169636828758150),(1660,111225898316026438285582384),(1661,56630687883294),(1662,1085494518957547689),(1663,1085466478122246174),(1664,65289410570967669760229521),(1665,869298093518282912),(1666,1121528814205984944),(1667,136905036882101),(1668,8892357580805304320145),(1669,16376537276),(1670,599232500292505206097327055048),(1671,12322933999678222024718),(1672,133606166700233),(1673,1508732266602610702),(1674,1121523315976298665),(1675,8707881118572953829547),(1676,1062973769357050028),(1677,8966180596340978229422),(1678,963870386016215063),(1679,9002839832431151603742),(1680,9150675058121249792105),(1681,13651113095330339184727),(1682,9150675064173530349741),(1683,124806650757288),(1684,819684821075894287),(1685,11695686131284848214050),(1686,1558357077809389594),(1687,113643749955257346237980728),(1688,1099011914909573335),(1689,1094495120471548039),(1690,1026938926634991766),(1691,16711852216),(1693,11437499272096421175318),(1694,8412526040113959207050),(1695,98967590600782),(1696,1035927975088218151),(1697,136905507012792),(1698,1121528813937164464),(1699,67133518578307852587661242631723483170),(1700,1292596872448065586),(1701,981870484633411611),(1702,708167594684214036332414230542),(1703,75264524642109965081100456),(1704,8892357580805304287377),(1705,85768014356507),(1706,1012699632839927698219654668294),(1707,963872585039691799),(1708,134156257861819),(1709,225322920576877649162462814225),(1710,564555065922452710034360025104),(1711,2089320938528008823977251939991566),(1712,9150620988537844391975),(1713,8966144560948835467414),(1714,1094502817254269129),(1715,1094495120404390089),(1716,8966167083895043580058),(1717,34155622747809342814412822),(1718,826975079550868842794516340767),(1719,11437373169657520111647),(1720,3367548648892260790728930442054176270729756678),(1722,86441664356074460052430873),(1723,96718788444595699669393440),(1724,132505849667754),(1725,96718788228420168440864793),(1726,11437247068317056942099),(1727,9187518997881238208598),(1728,14905496164052754554914),(1729,134703060787329),(1730,2596381181641910281517685511733265),(1731,4125801216374008824438940949409328858124312610),(1732,16711983320),(1733,136355549028417),(1734,4868293345967603203088656224075916),(1735,38690090763108074094198816),(1736,100949106390486919353589774),(1737,963817602411536399),(1738,117655328178257),(1739,111229920125077518985904176),(1740,117653516066849),(1741,1950094376806318105),(1742,3383424),(1743,91284893901607603404111910),(1744,124259512172683),(1745,10847144907794660253719),(1746,111234605210754426316652587),(1747,123617129618052973334986786),(1751,2069053383298060412922936460328966),(1753,1121530463808970936),(1754,576496490458316831),(1758,1121529912375124149),(1760,963874235381686358),(1761,132506654736553),(1762,1085492866334433437),(1765,56826044448500371395133588),(1767,64684246671374755394920582),(1769,123314898163166909636870210),(1770,1085497267870982320),(1771,316941062064586814320378339350),(1773,35738154893344)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568132,get4 s2568132 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568132 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x44647c82ff1afd 0x3dc4ab8be30091 0xbf63e38cb88567 0x1f6c00a88ab0135) (w 0x19246d284bb0992 0x1b8411d82410542 0x17bc12e82fd0de2 0x1dd41a78355064a)) (q (w 0x1fc445f8953126a 0x1b143a78a4b102e 0xe8e36686eb0fc6 0x34741cc81df0835) (w 0xabc15f88371136 0x35521a6c34d053e 0x17d2221c8bf126a 0x9fc323864508b6))) (q (q (w 0x110c17e455b84f2 0x2d2c1a68dd7064a 0x256434d83c111f2 0x1b1452587f10832) (w 0xd364ab88170222 0x1b7c19280c51a75 0x199c334820f0f8e 0x97412d8ccd065a)) (q (w 0xe8c10b8213069a 0x1d3c08882b312b6 0x24d440b86c50fe2 0x23e448788bf12a6) (w 0x1a6c4ab827b0eb6 0x1b3402088e101ee 0x114024841912b2 0x11631586568083)))) (q (q (q (w 0x1bd2024cd1d1135 0x277414f40f78a32 0x9ee3688db48223 0x1d02159c5b912ed) (w 0x18821a6c3830716 0x2fe21c1c281051a 0xe2e32b86590c76 0xe2c1d1c4cb1a11)) (q (w 0xb9c17087408717 0x1cc404588370887 0xfe447045eb855e 0xcdc36145ef8082) (w 0x45450445f58676 0x350c236853a8c77 0x11b43c9453b8e3e 0x2c2a342c71f1a86))) (q (q (w 0x1bc61b286d1055e 0x25543788aa119d1 0xa2469246f18c56 0x92c68d86f58e82) (w 0x102237cc62b0bea 0x12c461b83c11422 0x1bc437c80450f9a 0xa4c36889550c56)) (q (w 0x20a44ec46f186ca 0x1d6c1b286f112b2 0xf40a446f18da2 0x1c5e1e0899a8df3) (w 0x1c6e368868f0d86 0x1c6c2dd8d171591 0x8141048a89055e 0x248c149875b12aa))))) (q (q (q (q (w 0x1c5a38dc5ef0c56 0x2a4238bc6d10eb6 0x93c4fd873f8962 0xd8a3a8c75b0e82) (w 0x292c07982a10422 0x226c04386c5151a 0x2b2442788370cde 0x1d44140828905c2)) (q (w 0x248c368875b055e 0xfb2337c0410bde 0x1f341018c370f26 0x255433780451512) (w 0x18ac49186f112ba 0x3492337c71b0bde 0x1874034826f0506 0x1c6c33785bb1592))) (q (q (w 0x19be31585ef0526 0x15da378c5b9176d 0x1d543d383af16b2 0x21ec1e3840b0eca) (w 0x293c3c9895115e2 0x133456a471b92aa 0xabc175871b0ea3 0x1123afc62b1246)) (q (w 0x814104875f0e7e 0x248c368875b121e 0x30da39fc5ef0526 0x370c3e687410506) (w 0x255468d8a63008a 0x2c4c20b475f8c56 0x17f412189fb0962 0x1bd4157875b121e)))) (q (q (q (w 0x250220bc2930ebe 0x21ec44d81510e1e 0x370c3e68c371b82 0x19bc39f8417008a) (w 0x1d6c48789550c56 0x248c2f7895d0da2 0x19be6ca8a10882f 0x313426084c51ba5)) (q (w 0x1d943d989e70b5a 0x105c4ac82bd0dd6 0x243c45f8953126a 0x17bc49186d10eb6) (w 0x1434341441792ba 0x1962341c6a50d52 0x318a37ac5fb099a 0x1c7c2d7834d0962))) (q (q (w 0x28b43b68543141a 0x10467683c10816 0x3712387c62b0da2 0xf1c137887b0502) (w 0x2b2430e899b00d2 0x243c4aa870f0b76 0x2f2a387c62b0da2 0x1a4435a85af06ca)) (q (w 0x30dc5dd84350782 0x1f3441b84b10996 0x1c3c15782bb008a 0xa4c36889550c56) (w 0x1adc4e686208e1f 0xa242f5834d04b2 0x17ae4aa89410782 0x11a42d783651341)))))) (q (q (q (q (q (w 0xabc34885eb186e 0x27ec67484b111b6 0x301c36889550c56 0x1d6c020870f0bf2) (w 0x102c6ce87648bd7 0x256415e87168e1f 0x105c49185ef0bd6 0x1f8c6cb8d188e2f)) (q (w 0x21ec34285bb0dd6 0x25541a68197078e 0x104368875b121e 0x20432186b6832f) (w 0x103414f883706ca 0x28bc25884c90a86 0x1d9412c8281050a 0x187c40d86e7161a))) (q (q (w 0x33b42dd871b0dd6 0x1d6c48781970c66 0x256415e82930da2 0x1d6c33741978bd6) (w 0x1cfe23085e08c87 0x1d042ff82271746 0x10436186930e36 0x1cfc2b6475f921e)) (q (w 0x1d043488bff044e 0x255460386b30d6e 0x17fc612434d869a 0x21ec3af8631069a) (w 0x2554321840b078e 0x1b443ad8041121e 0x1b44337840a869b 0x19bc2064643857a)))) (q (q (q (w 0x19be15e86d106ca 0x9641d38d2d0c41 0x84452587a7053a 0x16b42f087bd0f66) (w 0x19bc35b854308c2 0xf1c43d858b12a2 0x18cc38d85ff0c86 0x243c38b8197069a)) (q (w 0x256415e86d10eb6 0x17bc49184170bd6 0xd363a88792832f 0xe342ff85690d6d) (w 0x248c6cc8196882f 0x17ae04c859e832f 0xc122f7c36f10e1 0x2245ad46438e86))) (q (q (w 0x1c5e15d8ac48cdf 0x5ba38dc9bd0b61 0x253a0b7c0010dfa 0x277415147438132) (w 0x1084299475f8362 0x31c3214775883a 0x2ca42db464383d6 0x150c516477d821a)) (q (w 0xf3e69583ce8fbf 0x2aea31ac6350c41 0xd9c36c47fb887a 0xa3c1448d0491a3) (w 0x3e465f8a8c851f 0x1cb413049a1912a 0x27762388042937b 0x338c41a84bb1081))))) (q (q (q (q (w 0x284630085e09413 0x15b2550c093188d 0x1ad4359851908da 0x2ace5ee8890955b) (w 0x2ad636a8c3f10a1 0x2b4636a8adf10a9 0x149468e81011091 0x2bc61338cb295bf)) (q (w 0x3fc585c0990361 0x266e15e899a9653 0x1ad25d1c00b1a79 0x2f2e3498bb78726) (w 0x15d2446cb071119 0x1922583c7ad0a52 0x86452447e78fce 0x2f761218bf09493))) (q (q (w 0x14242448093067d 0x15d42bb8c6709ca 0x2c34534845913a2 0x54c40b86e70d8a) (w 0x239621b88e4867f 0x2c344ed8b0716dd 0x2fde4b98cc0960f 0x20b25fcc4b10089)) (q (w 0x1e72603c84506de 0xb9c6e1479d857a 0x1e743f58c5a984b 0x316c3f58b30987f) (w 0x310615e8cbe8fd7 0x30a625d8c2918b5 0x313662d8a0f13b1 0x32865068bf90b5d)))) (q (q (q (w 0x10243bd83cd0dc1 0x32e636889229967 0x2c1a660c9d118cd 0x344c6c84b0782ce) (w 0x57443c4ce38432 0x16fc3514d099286 0xdbc5bc4d138b86 0x1ada5bcc8a91122)) (q (w 0x43447d4d178bf2 0x295c6334d1b92a2 0x103451b8d6e9a57 0x15da51bc1c70da2) (w 0x1b9c53484898912 0xec0584d2d902e 0x20661e088189a73 0x15ae0778a930ad5))) (q (q (w 0x34f6003800d1ab9 0x50a6aac16711e1 0x1c644f14d5d81da 0x278e1c48c0a8e33) (w 0x33640c5c62b0315 0x44e37b81129817 0x33b237bc7350545 0x51a39ac63307d6)) (q (w 0x107c46a4d7381da 0xaf46c748d5883a 0xb40a54d7f8d96 0x1d263a483549b2b) (w 0x2d0a4cdc6cf1335 0xec0a14d9785fe 0x36a662d89029b4b 0x28d26d5c49d0d85))))))) (q (q (q (q (q (q (w 0x2dc42ba4a35896e 0x1a2c35a4dad8aee 0x8646554db18726 0xdbc2a486a89957) (w 0x14840a24db58da2 0x10f42ea4db78a32 0x36ee02686dc9b73 0x253a2f7c5ef1111)) (q (w 0x1eea6dfc8f706de 0x37060058007001a 0x37161f583e90ddd 0x159e2b380ef028d) (w 0x2c003800d0f61 0x37260e788789b8f 0x373617f84df0cd5 0x327636881cf1939))) (q (q (w 0x232c4b6893b144d 0x374603a8290944f 0x1b72406c2471019 0x21d20b5c16902d6) (w 0x136c3b94dd39406 0x1b7c696877a89b7 0x23404981a70352 0x14bc21d85309bb3)) (q (w 0x10ec0d38b0c8877 0x28ec2a48093011a 0x6942444ddd9452 0x29a46ee8b0d0b52) (w 0x152437588170f66 0x37760de88748913 0x15d2472c54311c9 0x377e26f8b970346)))) (q (q (q (w 0x2e8a6f0c1751171 0x37961278de38502 0x34926f3c1bd10e5 0x6f46a64de987ca) (w 0x250c44e887d0132 0x34bc48e4deb9222 0x349a697c9171232 0x319a6f6c3e507c2)) (q (w 0x7144114def943a 0x7144174df1837a 0x37c463488249be7 0x243404c889298d3) (w 0x37d625d8dee9be3 0x34626fbc1bd1645 0x189c56b4df98b92 0x120c0fe4ad784b2))) (q (q (w 0x22360de888c9bf7 0x37f643181d31259 0x37fe0e381c110a9 0x38060e381d31091) (w 0x2312701c3e91995 0x3816006800b000e 0x381e0e081bd108d 0x381c42481c910d1)) (q (w 0x30563158c149c0f 0x25e26e3c96f1b8d 0x15644a74e09887a 0x2646fa4e0b90b2) (w 0x24642f589649beb 0x25a40b3891c9c1b 0x38164b08e049c1f 0x1782708c5591239))))) (q (q (q (q (w 0x20f469e4e13886e 0x211c0e88822907b 0x384442941cd839a 0xb741748dc6908f) (w 0x382c25d899c9a7b 0x2122708c5ad0b5e 0x208270ac1c503a2 0x385670a88250382)) (q (w 0x385e4a1808b1071 0x20e470b82bf0541 0x7244424e1792ca 0xb7420d4e1990c6) (w 0xf7c5fb4e1b83ba 0x387e5a288989c3b 0x2dba530c80f14c1 0x2662710cc5f195e))) (q (q (w 0x8246f44e23887a 0x38963158d189bd3 0x2712711c0991c45 0x12440354e278976) (w 0x386e1f18e1a9c53 0x21c41c8167105d 0x2efa715c1b1035a 0x12ec38d4bbf87c6)) (q (w 0x1ecc25e8ce68e37 0x2c00381ee99cf 0x2aae3758aaa83df 0x2646f881671285) (w 0x1cea716c1b1035a 0x37d4444473b87ca 0x37d64a7898112d2 0x1cea717c5e71555)))) (q (q (q (w 0x2efc20d4e318d32 0x54c4884e3383b6 0xafc3244e3590e6 0x8c2264c5e70992) (w 0x179c3f340318062 0x2c8c4cf887c8fcf 0x37064408dc09c6f 0x38e6431854b12b1)) (q (w 0x38ee422808b129d 0x35a24c3c293130d 0x79c6c04d698b8e 0x2b7e1a18ade9b03) (w 0x371269ec2e31a79 0x16846c84dc587ba 0x38f62c98c109b23 0x37a26fbc5991bed))) (q (q (w 0x8247184de98832 0x35b62d08d6c9c63 0x2762542c5a51509 0x165c59a49d98d9e) (w 0x33e63638cf8966b 0x132251ac6c91469 0x336454444c98d8e 0x2f0e2df8bc29513)) (q (w 0x32da692c2091a49 0x7ac51045a38b46 0x16862d08b289443 0x3612446c5931119) (w 0x16645e74b298386 0x2f3e2cb8d6a8b33 0x21320fbc1f70ab5 0x82c1c5455b83d6)))))) (q (q (q (q (q (w 0x21363688c4c8717 0x37ba2d2c5a518bd 0x166c6ef4c4d8b26 0x10ee2cd843a98bf) (w 0xcfa5c9cd131725 0x1b2459a433f8b26 0x165e2cb8a348b27 0x1e7251ac6cd1851)) (q (w 0x1b2c38b479d8d9e 0x166e2cd888e8e2f 0x3da447c6cb1b1d 0xb841c540f799b2) (w 0x2cd63678c3e8717 0x36b2614c1bd1899 0x6f419f459d8b3a 0x30fe25e8d90867f))) (q (q (w 0x2e8a26ac42b09a9 0x13244b24287850e 0x13264b1883912d2 0x3642626ccfb1145) (w 0xf7c20d4cb7942a 0x243e2a4890e9ad7 0x291a402c8051239 0x2db46084d85886e)) (q (w 0x363e3aa87a7075a 0x2b326d6cbc70869 0x203c33b4acd8a86 0x1cec3618d270b92) (w 0x26042a489589bbf 0x38fe487891c9bdf 0x39066a98d4b1139 0x2f4a721c2e30835)))) (q (q (q (w 0x47c52f4bd382ee 0x391625d8d9094bf 0x2252723c37d1659 0x782724cdff1c02) (w 0x2d605c80b500da 0x20c2123c2470461 0x310415141d183a2 0x74c4294c41853a)) (q (w 0x33544904e4b9212 0x393e0e388a49c9b 0x3cc08e8531032d 0x1f9e3f388a29ca3) (w 0x2482729c4bb1241 0x5c46f04e559c4e 0x378644a81bd10ea 0x2644f387070361))) (q (q (w 0x216472bc2bd0976 0x3cc596837d1092 0x228c72b8948965b 0x12ec4a44b2d965a) (w 0x212472b8e0a9cb3 0x18ea72bc0f30ab2 0x32fc38d463b823a 0x215444a85591242)) (q (w 0x395c596471b81e6 0x3cc07c83f10e36 0x65c2a48b0c8e37 0xfd41f8871b023a) (w 0x30c14d8b4a8e37 0x15542138dd914fa 0x24c2d685490a9e 0x295c571859f0bd6))))) (q (q (q (q (w 0x276c5148d2d0f66 0x24940b38b3f0dd6 0x22dc4958909112a 0x109e07c891f124e) (w 0x329a596cc1f0c91 0x263c1bd83770b82 0x276463284c1131a 0x1d943f189e715c6)) (q (w 0xaf43758a291336 0x26362a785550bce 0x1bac4f34c1f961a 0x307c632ce59057a) (w 0xfd407c83f1084e 0x24843c78d0e884f 0x14fc21b89db197e 0x39542a18549032e))) (q (q (w 0x162c5a68878983f 0xaf459684bb121a 0x319407c898d0bce 0xfc438d8427183e) (w 0x65a213c3f501f2 0x3cc08e81b30912 0x3cc4d6853e8e37 0x12ec256843719aa)) (q (w 0x59c65f89210366 0x1ecc52b878f112a 0x242449286eb13b6 0x12ec3f3498d81f2) (w 0x263415e81c71132 0x74442a47e781f2 0x26362c5887483a3 0x26b63f38895037a)))) (q (q (q (w 0x73c0e3858b10d1 0xfc421387e7135a 0xf43c9442787ea 0x3a40ec81428fcf) (w 0x152429e8196935b 0x377444a4b2d8a86 0x307e04c8948969b 0x295c07c8e0d1295)) (q (w 0xa5c4754c6593b6 0x22140d783c7193a 0x2294632858b1962 0x24b407c89db14ae) (w 0x109c1fa891907e2 0x329e04c894a98cb 0x109c4968e4f18c9 0x267c672442787e2))) (q (q (w 0x3cc08e8849108e 0x319601d800a908f 0x1cda135c26b1b41 0x19e239bc0f316de) (w 0x7640d04cd589de 0x73c0e388689a1f 0x71c3ca4b4d969a 0x37660e388989b43)) (q (w 0x71c4514ddd9242 0x368445c4e559256 0x51c55b81429caf 0x37840b88da0956f) (w 0xfe42134da1969a 0x7ec00a8dba884f 0xdec13981af1b77 0x9ec4758a5706ee)))))))) (q (q (q (q (q (q (q (w 0xf1c4ed8b6f193a 0x22a43a1859e9bc3 0x295c4b4891d11de 0x3274444858b13b6) (w 0x24c44c088ef057a 0x109c1fa891d07e2 0x2dcc63a474387f2 0x2dce2c5888891df)) (q (w 0x15d25cac3111729 0x276c3d68b0d159a 0x22a2566cb6f01e6 0x24c43a18c9d838e) (w 0x2a72213c3f1084e 0x144467b47439052 0x19aa414c5050856 0x225267bc1eb03da))) (q (q (w 0x31d272cc909167e 0x231c21a48299052 0x14fc5d684529cb7 0x15242ac8197108e) (w 0x276c5868a570a86 0xfd41f884270c56 0x2b241418d24908f 0xfd42dd8e5d9c4a)) (q (w 0x7d40f84e5f884e 0x3986248848483e3 0x39742134e638c3a 0x39961fa83f90b76) (w 0x396e72d8c9913f5 0xa0e56482831c49 0x1fb26eac6c11ba9 0x2cb42c0811d0906)))) (q (q (q (w 0x15240cb8a5f0ab2 0x2a1c11847ed8a86 0x65c27c87ec8463 0x39941fa8b0d0a92) (w 0x11ca3f6c3f1108e 0x398a423c609007e 0x16ec3f6862b157e 0x8c41b14a5f884e)) (q (w 0x18ac2bf861c8463 0x1fb421385bb14be 0x36c06e867a94bf 0x399631586209cc7) (w 0x1fb40f8806700ca 0xd941184e67884e 0x109c4e289c10962 0x3541fa83f1165a))) (q (q (w 0x36c06e86790cfa 0xfe452f87ed1cce 0x1fb628c830e8463 0x20860ea81d31041) (w 0x368252fc1c71995 0x1c6a6d0cb4d02ea 0x2424492889502ce 0x344c36289d1116e)) (q (w 0x10f46ec86eb1006 0x39245148a3b1ca2 0x17b423c471b8a92 0x24842e7852d1ada) (w 0x1b743e285b51c9a 0x59c0d981050216 0x242449288950912 0x28ec32e891f116e))))) (q (q (q (q (w 0x1b144e88a2915c6 0x344c023881b142a 0x65c2a486eb1006 0xc1c3478b6a88f3) (w 0x2a2421e8cff0a5a 0x18ac47489e31132 0x152438d8479038e 0x39244fb81b5032e)) (q (w 0xfc472a8a291476 0x22540b388ee860f 0x205c5348909124a 0x396c4f78d5088f3) (w 0x11e40e388a10b1a 0x109c72b8307023a 0x8c45a689f71c92 0x3764726430787e2))) (q (q (w 0x65c2a4852d087a 0x3a407084d709fa 0x28ec1838311022a 0x2d3472a83f51452) (w 0x8c41f880f91c92 0x399421343079cbe 0x368472b805d00ca 0x1a9a02ec3f10462)) (q (w 0x50a23cc3651832 0x2cb423c8363048e 0x36c06a80cf01ba 0x3684375880300ba) (w 0xfc472f83071c92 0x14b202ec231036a 0x65c5148a3b1c9a 0x33ec40e852c819f)))) (q (q (q (w 0x65c2a480cf038e 0x395457584d709f2 0xc4408a8bda819f 0xfd40678e5709fe) (w 0x1745a68e491cbe 0x395a067c3f10462 0x2d34067817702e6 0xfe411883f100ba)) (q (w 0x22840e3892880bb 0x36e27184da819f 0x8c62e2820b1bf1 0x1602123c68d19a9) (w 0x172432843078a6e 0x47c63b44798b8e 0x136e23184528913 0x8ba024cadf0091))) (q (q (w 0x11cc54382a70046 0x8e2fd86590bc2 0x1b4a38dc21913d5 0x25e240ec15502b2) (w 0x28aa38dc9030e36 0x117c29c48e99912 0x2a1e56888f291df 0x32fc4958d5f11e5)) (q (w 0x14fa56fc75b112a 0x208a596c02b004e 0x15d2411c1c30376 0x1ea45b5c75b02ce) (w 0x3cc26b87a9933e 0x2b360b38acc97b7 0x20d260cc1c71249 0x22720eac92103aa)))))) (q (q (q (q (q (w 0x3f44cb4c199832 0x330a4cbc75b1af6 0x339c2d74c778b8a 0x32263ad84bd0116) (w 0x1bde3ad82190ded 0x195c303862f1989 0x28745a44cc38cb2 0x29ca66ac75b097a)) (q (w 0x30c45b54a73892e 0x2a5c5b54c3182ce 0x231e24b88c6952f 0x29ca673c3f301f1) (w 0xeea67dc4910706 0x2a0c6d643bb8c0e 0x354627e83149507 0xd6a6afc4411621))) (q (q (w 0x3624574435b81ae 0x70407e8bce95d3 0x19dc1c88d509adb 0xe1e1c386b50cea) (w 0x19d63ad8a971131 0x259254bc75b0dcd 0x35ee4a18d518976 0x216444c81c11619)) (q (w 0x7044524da18eb6 0x2c345a288631b5b 0x8a6d0cda10eb6 0x17ec22485e104d2) (w 0x29b46c5892c8047 0x32645ed867094db 0x362e22589e097b7 0x21e25aacb5510b1)))) (q (q (q (w 0x1e4a6ecc9431c7a 0x19ea011c02308f2 0x37e629e8c7301ae 0xf141e1881f0d05) (w 0x47447d46838812 0x1a0c1b2836f0296 0x1ff44b181d9007a 0x12f43bc80231072)) (q (w 0x33942a784b10966 0x2c34373876f1006 0x24dc32e86c50dd6 0x11544b488c312be) (w 0x8e3ad89610f26 0x1a0e3ad8a390359 0x1de607481170289 0x37845b780c31685))) (q (q (w 0x1ea23fec75b078e 0x112426b853f01e6 0x1cda02dc05b1506 0xf1c5bc840906fa) (w 0x396459f88691152 0x15d426b853d01e6 0x205c3628a690ede 0x1d6c6a983a10a4a)) (q (w 0x2e6c02d84348e6f 0x2e342dc85c9093a 0x207e31587cc80b7 0x16e424e8b9b0b21) (w 0x10a457c4a83971a 0x22746a587fc95f3 0x230c4b4892510fa 0x29d439b893712be))))) (q (q (q (q (w 0x207c40c8bd68e6f 0x1ff63ad862b178a 0x1ef4079821d11f5 0xbd429f821104d2) (w 0x19dc2248a9918b6 0x1aec4a1879312ca 0x16e402d85c90c56 0x2b34450405b971a)) (q (w 0x2252134c75b12c2 0x1ff63fe89fb17b6 0x229240cc75b1599 0x20644b0c8990976) (w 0x1d6c37384b10ffa 0x1b9c0118d508ffb 0xddc36c40238eb6 0x250c01189248dcf))) (q (q (w 0x29d413487930ffa 0x8e39b805b0b1e 0x164202dc121173d 0x9a618788c70a26) (w 0x153c59888070c91 0x165c25d8b450bce 0x21fc43b88851106 0x1eb46088dd91112)) (q (w 0x1bac4ed87b30fc6 0x2d3401147378eb6 0x53441081d0900f 0x349c125824d05ce) (w 0x2f5c1f4819d07d6 0x31dc21a8bc5103e 0x163c0da862b11b2 0x33c3c941d18b1a)))) (q (q (q (w 0x203c01e8a329033 0x39244d7824906b2 0x18cc35d867713ee 0x2e342dc84490bc6) (w 0x101a1acc42d036a 0x27c72b45e3857a 0x1b0c0cf80b1165a 0xaf435280f90cfa)) (q (w 0x192431382af080a 0x179c3f188031662 0x22a445289610dd6 0x39544fb8ddd038e) (w 0x1d6c0da8e490ef2 0x9f423b8628813f 0x153c59886491606 0x2d142f387e30f5a))) (q (q (w 0x24b437589db0976 0x249c48f88951262 0x395401e809f0eb6 0x29d46ee89f71c92) (w 0x74440c835908aa 0x8c60c8023100e 0x27e3438b368047 0x2b9c19b8a9b07d9)) (q (w 0x1a1c1d08af9191a 0x67e289871f1b12 0x11de36686d11259 0x375c47d46298ffa) (w 0x1ef43b783f90812 0x12ec62d80f90b32 0x24944b2889d109a 0xd9423b86291286))))))) (q (q (q (q (q (q (w 0x349a314c75b01e6 0xe4c1c683b70e6a 0x181464c86291c92 0x19c40cf858f0f26) (w 0x2bfc6c4871f013e 0x8e01186870d62 0x27e4ec86e5192d 0x1efa0cfc6c9129d)) (q (w 0xb9416f86298d92 0x1bae36489688dcb 0x2e3457c8cc704d1 0xb464042698c56) (w 0x16e42248a990a7e 0x1cde54787368f7f 0x132626489d71c2d 0x22746f581bd1439))) (q (q (w 0x250c43e89650976 0x144c2c884870e6e 0x2a0c547830f09ae 0xfcc07c826915f2) (w 0x9a63ad83a10046 0x31dc5eb8bc50869 0x172c6ef47378c56 0x228a2e5c20d040e)) (q (w 0x1ff645488a51656 0x253c4a58b2b1291 0x1ff40b381b30132 0x276c5148a5715c6) (w 0x1f2c59547fd8eb6 0x22744b180990976 0x1ff44a1896912ca 0x37e407984370b66)))) (q (q (q (w 0xe8407c853d0a72 0x10d43df8737151e 0x163c2c683e70b96 0x1d6c01183f304d2) (w 0x153c6af85d28f97 0x5a45a285e70432 0x222c45288a31122 0x15cc2ba88a9113e)) (q (w 0x28a43d68ae316d6 0x1d6c547867513b6 0x189c3f18b3082d3 0x19b42e886c31326) (w 0x27d4519466d8b66 0x1aec5eb4315862a 0xf433683150cee 0x179c42e84c903b6))) (q (q (w 0x23ec4b18d6d0432 0x250c4b48965113a 0x1f2c26b84fd02d2 0x172c21a84550f7e) (w 0x163c2c683e70e6e 0x8c1f980f904d2 0x8c1f8875b0742 0x9a66a983ac82d3)) (q (w 0xe1c1c8873b1a4d 0x5a4343871f15fe 0x2482011c3a10046 0x2a0c46341699b92) (w 0x28c42c8831595f2 0xe1e01185190742 0x163c264cc771775 0x22121c3c023070e))))) (q (q (q (q (w 0x2d144968675839e 0x1f2e3ad8b0d02d2 0x1f2a3fec9df1259 0xe1c53687cb8a86) (w 0xfe447d48078046 0x2d145aa8920901f 0x29b42a18b0d1bfa 0x2d144b748198eb6)) (q (w 0x150c40c89b1128e 0x201c2c783870046 0x2eec2c78314870f 0x20665a28884900f) (w 0x16a44b081bd10f2 0x2a3c4ed8b0d141a 0x164421883150eb6 0x208601185190a86))) (q (q (w 0x172c4d88a8f1b41 0x20842c783e70992 0xe1e1c380230a86 0x16a40b484bb1bf9) (w 0x13263ad84770b5a 0x354c1348b6d0ae9 0x1ecc3d387bd0dd2 0x5746c745cb8eb6)) (q (w 0x164424b80f69043 0x21f40e48a2d055e 0x146464683c10a86 0xe1c2b2885d0d0e) (w 0x231e3ad89250046 0x19e426b8c31182d 0x2a6c69382590662 0x27ec303861d0c42)))) (q (q (q (w 0x21e24ebc3c10d0e 0x277e3ad8d091b1e 0x1322410c75b1041 0x1a1c2a189d70b96) (w 0x20624ebc3c10aca 0x2daa40cc9df1042 0x1c240738a6909d2 0x383425b818901c6)) (q (w 0x252c4b6888510c6 0x16b42d586cd12c2 0x1bfc3d98e071aa6 0x1d6c1d0865d1032) (w 0x14944eb841919ce 0xf042b286870a86 0xdb440740e78eb6 0xaf43b780f91742))) (q (q (w 0x132451689650f7a 0xf042a18925118e 0x159442e887d0392 0x125c24e849101ce) (w 0x14646468591090e 0x1d6c01183870d0e 0x110440e818889d3 0x1e0c38a84a901ca)) (q (w 0x9f44c287db0fba 0x2a542f28b31146a 0x1edc6a1870514ca 0x8d41cb87bd0f66) (w 0x259470284bb18b6 0x13a420c873b07c2 0x217443e89630392 0x24dc4af88c31286)))))) (q (q (q (q (q (w 0x127424883c101ce 0x16446468487092e 0x159434385191506 0x39e3ad8023070e) (w 0x39c2c78c770f25 0x8e01183870ac2 0x32fc49586f711e5 0x1d6c25e881481cf)) (q (w 0xb8417386ee870f 0x24240e388928883 0x13a60b881f48953 0x2d8a111c2231421) (w 0x23dc42c81d31792 0x1bfe3ad89211296 0x28d2274c17509d1 0x7141c3480f857a))) (q (q (w 0x1fb628987ec870f 0x240a40ac36f15d9 0x366a40cc9790432 0x214c3de83c106da) (w 0x14642b285ad191a 0x1d6c43981cf0a86 0x15543b78cb2903b 0x1ef416082c50a9e)) (q (w 0x179c62d8a35100a 0x245424383151232 0x242c489890d1166 0x21cc0e7891d0d92) (w 0x1d6c0118a83122e 0x20843f685909043 0x24241b78af91506 0x2086011891d11e2)))) (q (q (q (w 0x26bc48c85e50fd5 0x11245d5862706b2 0x1e4c4868b8d1a22 0x1f921acc023122a) (w 0x179c15e8649102a 0xfec16b8dc48fcb 0xf3a463c737103e 0x269c2048d2f065a)) (q (w 0x1ed416082c50ede 0x179c62d8a350f7a 0x224c0e388c71232 0x1b24489890d1166) (w 0x2474478890906de 0x1e4c2c689170306 0x20841ac858f122a 0x37c461443cf8046))) (q (q (w 0xc5448c84bb1126 0x1fb41f9859101f2 0x1b244868911122a 0x2a0c4398af9123a) (w 0x20861e7875b0046 0x2d82463cd110f7d 0x12ec5e78c5b01e6 0x4cc0d049df8eb6)) (q (w 0x2c44f7805f1423 0x1ce4157841b0176 0xf43bc88b500da 0x362c4ef81c5105e) (w 0x35b442981db0ac6 0x8642f388931be2 0x246425d88c7122e 0x24341f9873701f2))))) (q (q (q (q (w 0x163c48e86c911e2 0x8c48a87930b1a 0x1d6c1e7882107ce 0xa24650876c879f) (w 0x17d41e083ed0812 0x2ba41b2862b19da 0x21cc40e81cf0e3e 0x288c484868715f2)) (q (w 0x1fac48c481d8eb6 0x179430286271c96 0x1c7c35885f50726 0x1cd45fd8afd1a4e) (w 0x245440e858f0f26 0x2f8c1db868711e2 0x56c07281888fd7 0x1f6c3ee86d30e2a))) (q (q (w 0x174413e89850436 0x350c2f28a351842 0x264c0718235072e 0xf046f681c90e0a) (w 0x214c24387bd0f66 0x15945fd85a9191a 0x21cc57485430a32 0x2444459891515f2)) (q (w 0x16cc343890b1226 0x246425d86cd122e 0x377a071c75b0832 0x2bf434280e58722) (w 0x1fac071879307ce 0xf3c34383b717c6 0x8c48a890d11e2 0x1d6c51c8b0a81c7)))) (q (q (q (w 0x30c2a7877282b7 0x17b42d680970122 0x283415089eb06a6 0x1db44d98745102a) (w 0x86420687650ed2 0x1da20c4c75b06de 0x23dc6a089d9102a 0x20920e4c9490bce)) (q (w 0x252a0e5c8690396 0x7264a78dbf0392 0x165c1e6854f144d 0x1da43da84090b5a) (w 0x2cb458242358eb6 0x1f2c29f8453004a 0x8d4371835301e6 0xabc4c382b70562))) (q (q (w 0x25e41b782190312 0x25b4465893b110a 0x29d40e484871302 0x62610c8814804b) (w 0x22a211ac36f1099 0x2be401282351bea 0x963ad8a750392 0x240c13ec5e7101d)) (q (w 0x9448383cd9202 0x3e421883150392 0x38c3f683f70b22 0x1d6c57c8a751506) (w 0x1ca43ee4025969a 0x174459885b5130a 0x1edc15a8993152a 0x179c62d8a350f66))))))))) (q (q (q (q (q (q (q (q (w 0x121c18a8219125a 0x1fb41fb859101f2 0x24844948af90cba 0x2d343ad89311256) (w 0x2a0c071802511e6 0x16d455e871a804b 0x1b741df87c505ea 0x10dc023826d02ea)) (q (w 0x158c6c5853f0f62 0x40c69a886309fa 0x56c07980fd0212 0x24ec4bc88a50432) (w 0x19741b782351196 0x316c04c8a5c808f 0x26046b088a9057a 0x8d402383cc846b))) (q (q (w 0xfdc07c88c70392 0x29d42c6858f0e6e 0x38c1ee8a5b0f26 0x1f92023c75b004a) (w 0x39544b088a50432 0xfdc07c88c7038e 0x11c64e8c3d0e6e 0x16342c78a5b0f26)) (q (w 0x9453a80e307ba 0x158c42a40478eb6 0x225465f8d6d13be 0x16342c78737125a) (w 0x24a43c9892107ba 0x23cc07183f701f2 0x7263ad8025008e 0x2b0c22f866d0a71)))) (q (q (q (w 0x1ce415780b1196a 0x74449684bb0bce 0x1b43df892b0432 0x1de407c88b9197e) (w 0x158c6c5803d07ee 0x6d44fb88951c92 0x24c447987930392 0x163c02389291242)) (q (w 0x9453a80e307ba 0x1d6c45640258eb6 0x38c1f78024808f 0x18ac61b8610804b) (w 0x92c29d41c994b6 0x8d623b86fe83a3 0x24b21e6cd2714c1 0x261c0e68a2d146a))) (q (q (w 0x7363ad8543046a 0x7321e7c6070ca1 0x22520e6c5e5003e 0x1ef449288751982) (w 0x261c31184c9145a 0x7346a182510176 0x2d340f083cf03a2 0x349c57f85430aca)) (q (w 0xf5c1ed8497093e 0x32342c883c10d82 0xfdc07c8af90fda 0xedc541868701c6) (w 0x3920e6c75b004a 0x12745fd871f15fe 0x7341e98d5914b6 0x736012868701c6))))) (q (q (q (q (w 0x282404f81ab1149 0x261c3118adf0da2 0x326400f80f313ee 0xefc0a7818d0326) (w 0xc2c1c98add01f2 0x18cc30b8d2707ee 0xd9457e8627076e 0x17fc26785e50d0a)) (q (w 0x163c5fd86b10c0a 0xf7452d87930d0e 0x1a1457e80e50eb6 0xf742f48a5b0f26) (w 0x1a1c0e6858f0b1a 0x246200fc0e3004a 0x1fb42c8831504fa 0x2be454181cf122e))) (q (q (w 0x245400f83f901f2 0x21cc484891d121a 0x2012012c75b0046 0x392c48c837d0bce) (w 0x362c2a1880710a6 0xd6402e891700b6 0x7c012858f0f26 0x247448486cb122a)) (q (w 0x7c1fa875b0046 0x1cc2012c01f07e2 0x18841578df104b2 0x1f7a04fc49114e6) (w 0x27c48c8ae9057a 0x32342c883c10d82 0x2be454181cf0fda 0x242434388731446)))) (q (q (q (w 0x7c1fc80f90046 0x1bba04fc75b004a 0x1e4c5fd8afd170e 0x2454343858f0e6a) (w 0x9400f8023013e 0x7e00f83f507e2 0x3432011c8230395 0x9600f830f0fda)) (q (w 0x6b204fc75b199d 0x1d6c0d840e38eb6 0x3e63ad852c81cb 0x16b20c6c75b0b61) (w 0x1d6c0d741ab8eb6 0x6be3ad81b2835b 0x15d20d8c75b0aed 0x1d6c2b941b38eb6))) (q (q (w 0x7363ad85ae8397 0x16a213ec75b0b55 0x1d6c29843158eb6 0x114e3ad853286b3) (w 0x15e2264c75b0a5d 0x1d6c4f344cf8eb6 0x12ae3ad84aa8a5b 0x12ba256c75b0959)) (q (w 0x1d6c54644af8eb6 0x14c63ad89a48a5f 0x28b2299c75b1619 0x1d6c591453b8eb6) (w 0x15d63ad89b48ae7 0x2d422bbc75b169d 0x1d6c4e045798eb6 0x16a63ad86c48b2f)))))) (q (q (q (q (q (w 0x205a2d5c75b1451 0x1d6c4ed45ad8eb6 0x16c63ad881a8b5f 0x2d2a2f4c75b143d) (w 0x1d6c5b745ed8eb6 0x1b163ad89c48cdb 0x12fa37fc75b1025 0x1d6c4e544bf8eb6)) (q (w 0x1c6e3ad8a1a8e0b 0x2d0a394c75b1a99 0x1d6c6ba47318eb6 0x1ede3ad888e8e6f) (w 0x2a423dfc75b16d1 0x1d6c64947cb8eb6 0x1f7e3ad8b068fb7 0x338a3f2c75b1491))) (q (q (w 0x1d6c4d047eb8eb6 0x201e3ad8d2c900b 0x1dd2407c75b11d5 0x1d6c59447758eb6) (w 0x20563ad8e109027 0x266a40bc75b1afd 0x1d6c6cb481b8eb6 0x20863ad8e2e903b)) (q (w 0x38da3afc75b0ebd 0x1d6c71548238eb6 0x223e3ad8aaa909b 0x38b2456c75b1c41) (w 0x1d6c02e48c78eb6 0x1d0e3ad874280bb 0x389a213c75b084d 0x1d6c32048eb8eb6)))) (q (q (q (w 0x24a63ad8b3e8c83 0x16ba3adc75b1615 0x10644bf499b9a56 0xe4447149a18d9a) (w 0x269610e87d091c7 0x22424d9c7a106b1 0x27d2024cd1d0092 0x8643a4435786ae)) (q (w 0x233457187b8936b 0x1e2e23a89890f16 0x22623dcca3d08a5 0x23364a088f70b46) (w 0x255c45185a31201 0x270623a81ca8b47 0x3924e2cd93106d 0x361425649cb8112))) (q (q (w 0x277e5f084ce93b7 0x15462a885570ef5 0x12b22abc33b0739 0x84470949e7886e) (w 0xfe453d49f5895a 0x253250ecd771437 0x1ecc0e64a1f8132 0x28a604c84ac944f)) (q (w 0x1ad41b183f50c31 0x28b625981cc8c33 0x183a518ca6f0959 0x5440d6460f9932) (w 0x28e60e388a6946b 0x21c088c11101c9 0x1c1c3d9818c947b 0x29763ad84bb1493))))) (q (q (q (q (w 0x14400d823918f9 0x6b4150829f0182 0xc944e88a4b01ca 0x29963158ab894c3) (w 0x89c2fe83890ae1 0x29b63488b568ae3 0x2c6a541ca670399 0x2f0a146cab9051a)) (q (w 0x29842054a8d8482 0x38a530c76f081a 0x2fe07a812d017e 0x1adc23187890c31) (w 0x15941c6853f0a7a 0xd9c1e1840688c7 0x96c12e86dd03f6 0xa8414f8213042e))) (q (q (w 0x1eca3c4c76f1496 0x2aae18a8a919b3a 0x15245554abd8962 0x287c0d74aab8d92) (w 0x229c07985af14ae 0x24ba566c6cd029e 0xb8c5fb4add87e6 0x4cc07680b11c36)) (q (w 0x2b344bf4adf8262 0x38ca566c92f05d2 0x2b34058803b026e 0x1b402f8add11da) (w 0x210c432892f12e6 0x2b761c78bf6959b 0x264416e82e3029a 0x25cc56f80b30162)))) (q (q (q (w 0x64e0c9888695cf 0x2b9a56ec39515b9 0x1e9401380210326 0x219449780d5159a) (w 0x2ec2010c8871086 0x2b3603a819395ba 0x2b9e2a18b451299 0x2b44bf8bf71466)) (q (w 0x2b7456682e905c6 0x34e2566c88700ea 0xf8c1ef8bf705c6 0x221c5668adf0342) (w 0x2b7e4c8814c959b 0x6bc574ca570b5d 0x2fdc0768c2e95db 0x2ae0c980ab05c6))) (q (q (w 0x1d41f18a111c35 0x221c0108acd0156 0x7140de88651086 0x24bc0da88a70382) (w 0x2aac4ad40219472 0x12c424b843513de 0x148409e89830176 0xf8c70d81a10732)) (q (w 0x2ae4b982dd00ea 0x3b45fb82e31761 0x38720c9c0ab15ba 0x64c0a181a10076) (w 0x2fda0c9c0ab15ba 0x2b7407681991c86 0x2b46b58bf68333 0x64c0cc81430076))))))) (q (q (q (q (q (q (w 0x210c44380ab15ba 0x6d445381c5037a 0x2ae0108a39125e 0x348421e8219138d) (w 0x25342f0854912f6 0xac01488ed12b6 0x141c3d280a1165a 0x4fc05880bb00be)) (q (w 0x25fc1b2813d01d2 0x264405d40a19306 0x17c05340ad828a 0x256c2a48abd016e) (w 0x2b401981410a7a 0x4fe36489731426 0x3bc05083a30175 0x260c364813f027a))) (q (q (w 0xb7403a8e1b0732 0x24141f989730406 0x36945fb40a187e2 0x4f656e83df031e) (w 0x2fdc0768ae7028d 0x106c17482e312fe 0x221c0508add027a 0x6d40e281bd1086)) (q (w 0x2ac0108a39125e 0x7044534021914e 0x1882010c02110ca 0x299c25640a18932) (w 0x35ba055c4bb031a 0x260a09ec70b0dc6 0x249209fc6c91342 0x174498418f972e)))) (q (q (q (w 0x66626f80468327 0x141e00f85bb0c39 0x293a3c5c78b0b75 0x5443be497b899a) (w 0x54c6e949a185fe 0x137c2674a1182ce 0x299e60b88a89473 0x28c60448a311395)) (q (w 0x82c55ec6d11995 0x2af2566c20d040e 0x2b7668386c307b6 0x2e8a573c6d11255) (w 0xcde57f86b5066e 0x246257ec6d111e5 0xe4c35c4b0585fe 0x1b444974b079b06))) (q (q (w 0x2c361df83fa9617 0x21d258dc6d11241 0x275c62c4b238da2 0x9bc2dd86790012) (w 0x18745128331054a 0x33ec36183ed0c42 0x1aac2c78491149e 0x2eec31589fb008a)) (q (w 0x11dc53a83a117a2 0x1aac56e426f959a 0x29d431589fb079e 0x29941378a2308ee) (w 0x2af2137c47714ea 0x264413743cf85c2 0x404479426f959a 0x2ad4543410190aa))))) (q (q (q (q (w 0x16860df85a087db 0x29ea4ebc2ff06a9 0x3fc5184a2387ee 0x299633886b09463) (w 0x17d435c4a8796ae 0x30da55ac26f1b06 0x2e0a56ec651175a 0x20c2594c61d0922)) (q (w 0xcdc3614b378da2 0x2cfe31586211826 0x2cfc5c185e50f15 0x10f4536869119d2) (w 0x125c1d18a6d15ce 0x2b3453a826f0962 0xb6c022847705b6 0x11423b478b88ee))) (q (q (w 0x29ec3c58b36967f 0x1e2e50b80990112 0x13341d18a6d0fd9 0x29ec59b82db167e) (w 0x285c65c80990112 0x29d423b826f159a 0xb6c022478b8f16 0x26453d8089166e)) (q (w 0x2b344bd8477142e 0x1e2c50b8089166e 0x181432c478b88ee 0x160c5f58434967f) (w 0x29d423b8acd0b0e 0xb4455a8abc9687 0x29d423b864f05ae 0x4344f78cb88c9f)))) (q (q (q (w 0x285c10c815b01e6 0x27be53a846906ca 0x11da518c43d1461 0x31ac5864ab5903e) (w 0x14e406c835f1426 0x284e35f826f0a7e 0x4345738c8b1509 0x2b9a4f7ca1713de)) (q (w 0xd7450c85e11462 0x32e44f78afd071a 0x92c53d8b991426 0x1ac455a82af0c9e) (w 0x133422f8b3708d2 0x18145358b430962 0x2b3450b8b4d086a 0x9bc2c3858b0b06))) (q (q (w 0x373a327ca7508ee 0x95c0a6814b005a 0xb9c1cd803b13fa 0x29d21ddc6070776) (w 0x27be1378477180a 0x1962509c24b19d1 0x18142668b07079e 0x29d423b826f0f26)) (q (w 0x2d344fb8acd13de 0x54c59143cf9c92 0x1a7465c4a19944a 0x9bc3584a3189be) (w 0x2a6c19b4ab594ea 0x6c436184750c42 0x6b43848a690c56 0x2ad430287931432)))))) (q (q (q (q (q (w 0x1e2c53a847704de 0x289450b8acd079e 0x33ec21a43378c9e 0x2af43488acd08ee) (w 0x27bc53a83370d26 0x11d451885e8879f 0x2ca45d683830b66 0x193c512826f19d2)) (q (w 0x2af435d86910cfa 0x1a1c58589ef0d26 0x29d41e78605066e 0x732137cb1b08ee) (w 0xf3e3b68337941a 0x75416888df153a 0xe2c68284b1106a 0x248469f8639051a))) (q (q (w 0x1a4c6028a6d04de 0x75668b836516ae 0x6b21c5cd9d17b1 0x1ab43614477810e) (w 0x193e26f84528bd3 0x2362356c62b186d 0xe2a3c5c61d091e 0x2a5c1b284b115b2)) (q (w 0x293c30281690d72 0x237e490894704de 0x55c0b484b1152d 0x162c46f49ef8b16) (w 0x18ac30e80691cc2 0x27bc21a48df9592 0x251c13784911cc2 0x187403488df0d22)))) (q (q (q (w 0x5a2034c62b1592 0xf042048d2718de 0x33b41b285f50c0a 0x16ec602871f14d6) (w 0x36743b2862b00d2 0x1a613781d51242 0x17720b4c1bf132d 0x16c20dfcb4708be)) (q (w 0x1b0431041d5952a 0x17d66df89208bbb 0x16c41c58a950d41 0x237e3d084528d43) (w 0x6ba4cbcc910b59 0x129c22949ef8132 0x2dea253c4cf035e 0x6ec6a18c67149a))) (q (q (w 0x285e1e0826f1246 0x10250ccb750b51 0x248c1f78a2587e2 0x28940cb4a319b32) (w 0xdc08c8a0a832f 0x282e13785ae806f 0x2ea512c0270289 0x288a265c0770996)) (q (w 0xfdc0204a6d8eb6 0x2a6e2eb86b094eb 0x2a76102820905d9 0x155e35885570d6d) (w 0x2382014c0290465 0x2ffc38f4ab5995a 0x2b361f78040957b 0x216c024836d0a61))))) (q (q (q (q (w 0x216e44d88f91462 0x254c55a8a610b51 0x226c5188935117e 0x2b3449182bd04de) (w 0x37c18c48bf91c2 0xc8c06186da956b 0x1d3c204834f06a6 0x16a416282c10ede)) (q (w 0x12ec0c64ad98716 0x1041fb88be95cf 0x8fe11f87d4917f 0x16ba35ccbff0d71) (w 0x135421a47d58f1e 0x90c4fd84431626 0xf6c3a085fd1b86 0x2554361849107ae))) (q (q (w 0xbc0a444d58c56 0x2eec42d852308a2 0x178424789c5086a 0x27ec15784431626) (w 0x370c121824d0496 0x13544aa82050bfa 0x148e02088bf12b2 0x1a43a88387106d)) (q (w 0x25541ed8c5d186e 0x2bf6137862b0b76 0x30dc1d182eb103d 0x1d041eb8697160f) (w 0x25542478bbb15fa 0x26aa34bc4750c56 0x29344d5c2af0bca 0x2ae432b865112ba)))) (q (q (q (w 0x135433e85230d2e 0xfbc44d826f1246 0x29d44708a310c42 0x256431580410b76) (w 0x26ac32844d5917e 0x293458385238cae 0x28c43a0869312ba 0x19f4491826f12aa)) (q (w 0x256431586c30a3e 0x2b742f04697917e 0x1a5c2fe8dc30486 0x18ac4aa83ef076a) (w 0x10413388bf12b2 0x33244c88c049357 0x17f44fd82050c56 0xf5c34b4add8b76))) (q (q (w 0x135234bc0410e82 0x13562dd8a751356 0x26ae2588a31152d 0xa7c34b808b0e05) (w 0x96413382af049e 0x104564804513f6 0x238426a88bf12b2 0x25042d48a4b14ea)) (q (w 0x1b244ae408b9356 0x9bc45f89590832 0x12c419b408b8116 0x1af420485230eda) (w 0xcde33e8a310782 0xe8c41b83cf0e2d 0x255451885230962 0x350a26ac62b079f)))))))) (q (q (q (q (q (q (q (w 0x25641b28a4d0c0e 0x1a5e566808b117e 0x1a344ae8a4d079d 0x18e44278ced0cfa) (w 0x22fc4ac88f907b6 0x2b34491826f0116 0xf3e02083f711c2 0x1a344ae8a4d09a9)) (q (w 0x256447c867d0d0e 0x248c137808b117e 0x1041fb88e1159a 0x15f406e850089ab) (w 0x135468545018a26 0x194a26ac8bf12b2 0x19e412585111056 0x1a1c3038d4314d6))) (q (q (w 0x3c40f181428a23 0x3cc4a884ff09e6 0x27144098a1710b6 0xabc221824d106e) (w 0x256433c8a1319d2 0x238444d808b117e 0xf7443d83b307ee 0x1041eb87410d2e)) (q (w 0x248c26a826f079e 0x6244ab40f1959a 0xcdc07885e50bfa 0x10243b4851112ba) (w 0xf5c1d987410d2e 0x23841e784d50782 0x2b34137892307ee 0x25644aa88f91462)))) (q (q (q (w 0x106020808b117e 0x2cec69d869f191d 0x28ec3d7874f021a 0x22e26f87ab0fe6) (w 0x314284804f0ee5 0x1eb44038e3d1606 0x16bc52b81ad002a 0x14cc22c81510cda)) (q (w 0x151c3bd40f1952e 0x2b1c48041898a8a 0x1dea19bc9070d8e 0x16ba1d9c4b9096a) (w 0x110e21e83cf9366 0x4c13c832b1561 0x103405f812d047a 0x3e2009c0e5025e))) (q (q (w 0x131c46040bf963e 0x6ec408412d8986 0xf5c1ed8dc6825f 0xe041c48dc68377) (w 0x4e0098408847b 0xcae08f81210f61 0x242225ac26f0b59 0xbb225cc91d06de)) (q (w 0x24620fec1ff03fa 0x16a2176c96502ce 0x18e4544421d843a 0xbfc2f644c38406) (w 0xa7615e829c898f 0x277a26acbbb00d1 0x13aa279c99f02ce 0x14461ac84530a12))))) (q (q (q (q (w 0x36743d98c5b1299 0x15f61fe826f0042 0xdac1e288010359 0x1c3c4e8810906ce) (w 0x9bc2d4852f0716 0x2ffc68b45fd87fa 0xdb41b788651306 0x1b6234bc97306ca)) (q (w 0x6a445583ad0786 0x15dc3e088d08d3f 0x1ba42ad869f0cda 0x1a7e1fe826f0b52) (w 0x18c21a85830909 0x207c0228621091e 0x25cc15482ab0c56 0xaa64b98a4e80c7))) (q (q (w 0x259c5f684f312b5 0x229c01085190552 0x188423a83f9120a 0x1d943d387070c56) (w 0x18ac3108973161e 0x207c2fd8c4e8553 0x1032155c62b175a 0x27ec157848f0d2e)) (q (w 0xff4137802119d2 0x260c1578ac489e7 0x13cc2ec85f9055a 0x18842dd82ab0552) (w 0xff413780211592 0xaa631583f9120a 0x34142dd8a4f0f15 0x11440f862b12e6)))) (q (q (q (w 0x59c52789668557 0x10243b28755075e 0xf04155898306de 0xa9440f80450d5a) (w 0x844b982a904b2 0x24141fe826f114e 0x18e4bf806307f2 0x544443881f17cd)) (q (w 0x17ac0d682af12ce 0x2642d489d114c2 0x25c449e806314f6 0x229c0108973119e) (w 0x25344bf83fd04de 0x23c04a869e80c7 0x10342fe83c506d6 0x9bc6ce87650816))) (q (q (w 0x15f403142a987fa 0x162c44340639236 0x17ac0d6896702a2 0x8409f85a913a2) (w 0xfcc53d88a70132 0x246c031892f129a 0x4fe02b807e80c7 0x38a155c0b90176)) (q (w 0x1252156c9d101e6 0x279c29f4495891e 0x15f60ec8d0089e7 0x1766022824f13f5) (w 0x1c6a2fec4291b15 0x46431d469784b2 0x1af601e814c8c77 0x50c0a3846f15c9)))))) (q (q (q (q (q (w 0x1c0e1d180a28287 0x15d238bc1710341 0x26425745758976 0x1a4c31886b88e37) (w 0x14fa35cc3931a0e 0x77c05d47418aca 0x4343dc8b5a8ee7 0x3de4c880f68f4f)) (q (w 0x21823d5c6cd1149 0x193a3d7c8a30382 0x63c491464f887a 0x28624780a0831f) (w 0x492247c2bd1129 0x1412092cbfb17fe 0x32ec4a545158a2a 0x308c28a86b48f73))) (q (q (w 0x204e24086208a2b 0x20ae3ad8a6f0e35 0x27da41bc0991145 0xe2a427c1b50162) (w 0x1b2404f485b857a 0x22fe62d890c813f 0x67a468cae90b3d 0x16e4731419f8832)) (q (w 0x116e22d8a8c91c3 0x345c28d8a930ad9 0x1b24422451b9b66 0x246e0f080ba91f3) (w 0x293a491c549136d 0x15240d549418856 0x255616d865892a3 0x16e21a8bfb00b5)))) (q (q (q (w 0x2d32143c5c9050d 0xe5420d49578b16 0x6e4418495b85c6 0x8e0118875112a) (w 0x1a24aec3ef00c5 0x4a472440698832 0x67e0cf826e8253 0x12224adc1df12b5)) (q (w 0x1b3c6bb4489800a 0x15c617385709307 0x2b9a219c4331281 0x1b2402e49418d9a) (w 0x3de66c80f680bb 0x30da23cc4790c21 0x71466a461194b6 0x1fb621587ec933f))) (q (q (w 0x2fa20c9c26f0325 0x16fc11f49ab83d2 0x135620c84d4847f 0x211a35cc20d0d71) (w 0x7641dd48478856 0x26ce3668a5c8777 0x36a367c6cf1439 0x171456e40db8842)) (q (w 0x19063688640938b 0x102a291c6cb0a45 0x1d94365c3fd04de 0x172368c0e50e0e) (w 0x10b42fe405d8d36 0x1b1e36388208bfb 0x23aa055c6cd0155 0x133442348218d9a))))) (q (q (q (q (w 0x20161378804908f 0x118a073c26f01cd 0x1b2419f4463823a 0xe541c78006867f) (w 0x277e2a4809e91d7 0x279e1ed83d71a4d 0x2242509c49d19d9 0x1cf4165476b8ed6)) (q (w 0x313453e42cb8e2a 0x226c45488a51146 0x226e2bf8e608e7b 0x194250bc35b0cf1) (w 0x18b43c586571bca 0x3f447d478b8926 0x77c0214a1d90ba 0x24320a4c149028e))) (q (q (w 0x293644c894302ce 0x1ca63948e350359 0x13f627e83130cf5 0x29760e284bd152d) (w 0x24c2537c3210c85 0x1dac4544a75993a 0x12e625c88f09513 0x240c496836f1301)) (q (w 0x21542ba892c9527 0x15d6490892b1262 0x2052558ca570359 0x29240d648159522) (w 0x2b1608b89ac9493 0x1de2563c4bb10f1 0x382c7234acd9362 0x25244a58859129e)))) (q (q (q (w 0x2b9e65388a495bb 0x382548c26f1521 0xc4c33c4ae9822e 0x10f407c4afd89fe) (w 0x140e2818580960f 0x2c2e30e82870c49 0x228a586ce091295 0x1882587c901021a)) (q (w 0x2ee41c14b1b979a 0x14644c8877e963f 0x2c8e729892c8eff 0x2462594c5650a79) (w 0x1a2c1dc4b378976 0x1a2e0e08e228773 0x26aa4d2c9a50ba1 0xeb41d5805104e6))) (q (q (w 0x21241be88a89357 0x21a41e382689687 0xc9e22c8326968f 0x150c2a48d33032d) (w 0xb3c16a8cc488b3 0x1c5e07487169697 0x14fc29e85db0c31 0x19222edc11d071a)) (q (w 0x273e2f38d91139e 0xce60a583390289 0x2e25a7cd4b1c69 0xfc155413f827e) (w 0x1a1c57f403f85c6 0x21e41e389208557 0x23dc5a4882c96a3 0x19b42d7810d14ae))))))) (q (q (q (q (q (w 0x2d8621b8a2896ab 0xf325b4cd5511f5 0xb5c6e143cd8556 0x21040e18a6096db) (w 0x25b449d826f130e 0xbc25b7c92d1196 0x6aa178c28b0166 0x102c20481cd064e)) (q (w 0x1c1c38087650f66 0x38f2193c3c70e12 0x102e26f8b970f36 0x33aa380cae1003d) (w 0x17dc36c479b800a 0x17de1b3836b188a 0x2dd612e80910ded 0x17425bcc1071af9))) (q (q (w 0x14f2120c2410472 0x1e2a5bdc4ef0abe 0x1524362478b977a 0x22465b870c970f) (w 0x2eea5cfc9cb097a 0x9bc0d54ba18b0e 0x215454881290ab2 0x46c45c41299262)) (q (w 0x90c6a74559822e 0xd4a548cca51a0a 0x1f1c6d3888f0a56 0x16c44e485d10b6a) (w 0x2ab25d1c5a90e9e 0x18925d5c687157a 0x277256bc61d15ae 0x22c5b549dd84aa)))) (q (q (q (w 0x344421a408b89be 0x1ab44fd4bc398ae 0x2f366b38cf49793 0x29820eac1d50c91) (w 0x254a5ebc2bb010e 0x16f44af89711a46 0x21c45249538b86 0x2f5c2d44bd99082)) (q (w 0xe061c08d5c97af 0x1ee03d849d0521 0x1952018c0310a7d 0x21e224bc497093a) (w 0x1a843df4bdb98b6 0x95430946a1857a 0x283c4a04be988e2 0x1afc33c4beb93b2))) (q (q (w 0x349c6524bed981a 0x285c35a4c1183de 0x285e27786890a7a 0x10ac2ae84ef061d) (w 0xc3e477830e89df 0x322aeca9b0a71 0x1f02477c3df07c6 0x20e07280e30106)) (q (w 0x18a400c3751001 0x3f42d24a9b87ee 0x85c04282a29827 0x308e28584ea810b) (w 0x229c4828c131299 0x9bc476806307ea 0x21944ae892f03a6 0x74e3498d0a80c7))))) (q (q (q (q (w 0xde615b83790715 0x133e33680c5099d 0xaf42d48a1f14c1 0x23b44b8893d119e) (w 0x2574497802104de 0x1eb40b084ce90cb 0x211c5fb44cf8b5e 0x2ec21a802b00ea)) (q (w 0x25cc01984cb0172 0x28340d5484783b2 0x257413785af0042 0x2fdc0ce807a920b) (w 0x18401e803b086a 0x1e9403680b70176 0x3bc07683a3108e 0x1860ec897301d2))) (q (q (w 0x150c030857d0f25 0x25fc0318973120a 0xabc2d280f310ca 0x233c2d4893d14c2) (w 0x23b44a6809912e2 0x2574137892f0042 0x259c40f8a4e80c3 0xabc030888702a6)) (q (w 0x253404c8a61035a 0x233c2d785a914ae 0x23b44b98971127a 0x2574497802104de) (w 0x12aa030c86512fe 0x18e2c084751506 0x53c0d68707144d 0x233c5eb406380c6)))) (w 0x24bc01080611086 0x25c4476895d04de 0x8654d88a7127a 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14647012050793696149510),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(9,1961808328493801414585879240304365356576652273703064879114),(15,16309240023),(16,1982578),(17,105563586428961),(18,1035947775559917768),(20,1035927981531652239),(24,69521204589650608743833750),(27,6752269527285920596103),(31,4300385880692834866341770484220049),(32,14362787926),(34,16174940336),(35,70374851756058),(36,117659959230487),(42,13023919262985399754778),(45,75264044954698759489904775),(46,126456119214201),(49,542281210535253142710180372494),(52,136905372663886),(60,62871706577759590912499848),(65,7890565457472423925014783756255249),(66,11142081144341416517639),(69,36574249204354884538130463),(78,1582191371073917348503010435743750),(79,544999332492279840),(80,14027432106),(81,11678122127),(82,1540278906819895321),(85,4169360520860974448654),(86,4624825192889087474409777593942152),(90,515041091275998237371667669128),(95,465522895143708307142464802077541291606022),(101,129660319644891343849947155),(102,534854176828936409132123234440),(103,15369502753),(109,2332724718724998253256490438705158),(113,1288047087694594070),(114,1288047087694561294),(115,8486367065094702358570),(120,2596396044780768522501843235102749),(123,16175014064),(124,1540279456911474758),(128,7084369463005371957271),(136,14508844018487257410486286),(137,118477903405421912725274630),(146,75264044963701557141061766),(148,136352327991360),(150,14315123807346273828881),(151,96718788228419618752159773),(158,10588822942266880737311),(159,4219246330294658346999938901188744),(161,68916298818366239090589844),(164,4381495708741934918596408827347078),(171,1121528814205796553),(173,195611453197918226425913270294),(180,38688024574643932124889113),(181,122407096840672632358789126),(183,1825580289944514897476308764278790),(191,1121521666239439063),(196,15052993573043837698114),(197,132506453508272),(198,1585337443484827680),(199,846816881224440323224990384150),(201,9150620994039631102016),(203,14362820694),(204,576523980329639962),(207,16174293070),(213,193522637144096),(214,1288047087694594062),(215,1288046537603203086),(216,190221619118106),(217,190221619183642),(219,12953460790),(221,1080967826968477808),(223,1044962122311319761),(228,1117025214175707324),(229,190221619183690),(230,193522637078560),(232,9187573055373639557289),(233,136905372434613),(234,576522881690370096),(242,80273610948643),(247,1026919682631073959),(248,132500950171782),(249,98416089710726),(250,124804368777350),(251,911232676960712175905661231149),(253,14905419600110310195234),(254,72542633523834856305410182),(255,95117554827398),(256,99515601338502),(263,23757373539),(270,576490992228941846),(271,10847144907794660253702),(272,10847144912192706764806),(273,1121523314097250473),(277,9187528014429429596364),(279,819750800968704134),(280,15369453742),(281,1035927981531652230),(282,72542633546340755921551407),(286,8855270421928506237040),(287,277330306866150144393750085666),(288,1612345298024603689),(291,133605092925618),(303,1342097980676988938),(304,1342104577746755594),(308,11585257889863274291250),(309,124259512213643),(311,1572993),(317,35738154893343),(318,193519952724000),(321,1085491767695327406),(323,130304208887976),(326,1121528813870252205),(327,1121528813870096557),(334,11142342363015744405542),(340,16616952421097869300463539164922773535),(341,136905506881705),(342,1950141653927059482),(345,1094501717406695558),(353,122406174417886809864421391),(356,2271877479334687806636249575604240),(357,2271877482961575959455378239143952),(374,8855419042361449373723),(376,4868293345967713892567445568340104),(377,136903694680169),(382,123324084731801904936812594),(385,13651113095329265180691),(386,11289920815357093109778),(387,8080642289268698595479),(391,1035946675981140177),(394,193522637144144),(395,1089973376620331187),(396,1089971177462849682),(397,1089973376486105234),(398,1089973376620322962),(403,47688650744821081885680500551031431194),(405,8855405529915917942896),(411,931005871429744064899861381174),(412,7969808679346279465096),(414,12684796050),(415,2454456318477390853811404921888797),(422,8892393620048958431377),(427,102266997989522),(428,1540279456911376406),(429,102266997989527),(442,96718788228419618550841369),(444,4722659242686699274265),(448,55315034689386229911437448),(449,13557440685),(450,869296444452053046),(451,576504187979030545),(453,576496490189815840),(465,1085492868750647441),(473,123314603015258981840576578),(475,136905506963638),(476,136905506963637),(477,75264524574524632911257745),(486,9187573048775630291116),(487,576509136654090262),(502,1116998272919207993),(517,34759975017706603835269142),(520,100059182276625),(523,1121523314298642585),(524,16712081601),(530,9003105606939157643476),(531,1117024664419754112),(537,1794261),(541,465523393786755840861655188370248951742470),(544,8892168412026620747834),(545,4722830402015615115286),(546,2068998919981883390543564107759622),(547,12027736550504451858438),(550,1044953873154768926),(553,1540278906820018198),(555,891425031574052344718489354278),(556,8966104010404878295129),(557,297137347494756763937762803746),(561,9187559539076192723097),(564,136903225057464),(571,10551749296938616569873),(572,9150670557827942711496),(573,1486230763086635018),(574,1486237360156401674),(580,1035948325248360595),(582,35738154827808),(583,864753254150823966),(585,15168282794),(586,7564079388915934544008),(587,132506722082992),(592,53199119357155448965939336),(595,57496048109911269118111202800784588822),(596,105565598990369),(597,1504246261309063182),(598,1504246261309030414),(599,1504245711217672206),(602,3408064),(604,9150449853955188408377),(607,35737819283481),(609,1117025214175510701),(611,4722884429266077171738),(612,1540279456911474710),(613,72845344589573134576918664),(615,4722776351119813894163),(617,16107839632),(618,1121528813668892750),(620,1121529911972421813),(621,128108541304966),(627,12470404365078758055954),(628,1022419930287661190),(629,12470512453668838203410),(631,1121529913314828501),(633,100953275899617767240359950),(638,1094498968694907027),(640,14363025563),(641,8929210537655118545042),(643,1062975970528125130),(647,112443752355270242096021554),(648,846853145309220564801958363154),(650,9187568539678109270162),(651,136353804386393),(653,75264524642103368145567896),(657,596758433233301089616807788576),(662,124523824041323385426673696),(663,576478346570022926),(664,316932297167877614730114940942),(665,8590655520),(666,13097638680886774136866),(669,396352505363431456),(678,11326751249810657181730),(680,15052993573043099418649),(681,117657945448526),(683,75264192533143952200892568),(684,7932964726946336424000),(685,2028404386284037923462673126735878),(686,75264635322574959376261330),(691,75263491412736369298186390),(693,614091105273031192835504939157),(696,8892371075658583056529),(697,10551803340134145040406),(698,614090803521092542702476001312),(699,576491542320398358),(700,4722911466257004249113),(701,83571004612638),(702,65289410557456870878118033),(713,1585333594590093344),(714,12322888959833657434129),(715,576527280542253112),(716,4722726788434101485590),(717,34760233285634986286137366),(718,7017998479299016757760075512365062),(719,10551947470165694996494),(720,86441406191734919298015257),(721,569517102317698549896393785358),(722,4722722293080878473238),(724,3539072),(725,3440768),(726,3408000),(727,3506304),(728,3473536),(730,23757471843),(731,10551929453568162258970),(733,16242229475),(741,106696706686559472394403899),(748,16174940329),(749,75264229494199290384801945),(750,13557538986),(753,96718788444595699669467183),(756,1121526065225236665),(757,86441553765684210439553055),(758,576493191252230170),(759,9150404801458388541468),(761,13282160193960348811304),(762,1116998272918601785),(763,64473683330876377718920003313610309666),(766,118210990121095),(774,1117024664621465800),(775,8855486620552029077654),(776,129756399468732),(777,1117024664621220008),(780,75263602214811197378969750),(785,9664061455),(788,1116991675178483841),(794,112713499254954),(797,824242854582894678),(800,4464621020978478514208),(801,282270278373146871828672757766),(805,132504708554922),(807,103367400792108542871592982),(813,8892393620597372199057),(822,576478346570055702),(823,86441406191729420733243409),(824,1049465171511795922),(826,1080949679992610849),(833,16926990787607296603275286),(834,1121529913180356765),(837,31133086873890275574669337),(842,7121262966551994310710),(843,51684530623402246461054990),(844,136355885498548),(846,8929206035155875692742),(847,9135121246392914320891094153031535434934031302662),(848,38690090848684714022527008),(854,1085492868549247164),(860,1121523863114915993),(862,65289410679057909309145233),(866,70374650413088),(867,544997684231733304),(869,1441187618913386528),(871,11806740428032691372064),(872,19647258394216945615552526),(873,14351864145614343323654),(874,1116976274834137143),(875,14499438098204019736582),(876,14315123789751604543522),(877,2312442300355490579888528234397714),(878,14942159955973048975366),(879,15089733908562725388294),(880,15089887040847405711394),(881,3449143),(882,9150670534185087017089),(883,960678044181140015910979174434),(884,3547451),(885,136354072633434),(887,837768498281513018),(888,133606166421685),(889,14499591230488700059682),(890,1085494517279621265),(891,4722830383870988599310),(892,65289410679054060817121425),(893,3547417),(895,4464634540574997348384),(896,133605092835482),(897,8892357580805304074383),(898,10551785325185745502233),(899,3383583),(903,576496490458251296),(904,75263159357832243644145800),(905,3318049),(906,14647165183078376472610),(907,56826413324833400894414988),(908,14353179240691772743718),(909,12322780866295170981919),(910,10884029392041627942946),(911,136905506881720),(912,11031603344631304355874),(915,133606502359242),(916,86446239720617418101612558),(919,11437526291494759424041),(920,576493741612089370),(922,136905506529437),(923,10551803352778528759833),(924,316946806048744545341571121166),(925,16376144045),(926,108208011521560239841525790),(927,1044962121707233446),(928,1121514518004048022),(929,4722659247634904252433),(930,3383607),(932,16624574905800796888285198),(935,3547447),(936,1085497268072161425),(938,3383611),(939,3416379),(941,10551893420373096783894),(943,14206428078128464511811598),(945,80273610948709),(947,11584825526706189361181),(949,864791192133902366),(951,3547457),(952,8929264583050610270409),(953,62871263855890825760309384),(954,188022327369750),(955,3318091),(956,65289927079803932852248712),(957,15052993570294320398402),(958,26296202859679909463449626),(959,1085495068847710408),(961,3187019),(962,64473845642157266535594521106070208546),(964,4828285576670432177931104467669742351640838158),(965,1085492869690138804),(966,55616491349509745386070151),(967,3514703),(969,15302459549),(970,80273610948638),(972,1121529911972389045),(973,1094501167717859475),(974,13577312604387052888111),(975,1085473625149415454),(976,3514711),(979,26297162157928485549760526),(980,3357676749022323531798),(981,16107184158),(982,3514715),(983,126454038577185),(984,1080944184179867760),(987,544971292731113504),(988,1080969468920078383),(989,702641815480746012),(991,66526359715872),(992,117570471193471488694116358),(993,15838961803),(996,1121502422503882782),(997,8120827936),(998,132506990485680),(1002,2744448),(1005,576487143736950822),(1007,4722776358268451422239),(1008,4722762847470307696671),(1010,4722830383871055749134),(1011,1026907036972097673),(1012,15503081502),(1013,255041945181199821217651351566),(1014,15436800213),(1015,3383667),(1016,3416435),(1017,3449203),(1021,108202661326189092844003375),(1022,8855301932278463569979),(1024,239464121388520886614409874171908670464150277449785350),(1026,864786790261981206),(1027,576510785250131994),(1030,126455515504777),(1031,576493741612023834),(1032,96718788228419618752167965),(1033,129756130787467),(1034,1117024659184812064),(1035,4464621008333423632416),(1036,8855473083357954695207),(1037,508942496047685664),(1038,4722884429816101527578),(1039,16174882992),(1040,62128313196576),(1041,86446239585456102966550550),(1044,73148498570861897797746822),(1045,23879015370789649801011222),(1051,1035883994690215951),(1054,810742502202146832),(1062,708167595791243854139286085654),(1063,7084342435913606955041),(1069,4722875425365424463904),(1078,7651246110),(1079,1017924578943811722),(1094,38688983931454148384645149),(1095,576527279736946744),(1101,13624369290),(1109,117570471175457090184601610),(1110,56220806572717846978355222),(1112,819735405792378934),(1114,837749804301860922),(1116,864771402066083904),(1118,80273610948686),(1119,1585369330999574560),(1120,14315123807345938333762),(1122,981864992377716826),(1123,86446239720557494717898774),(1126,64684246315537051739750414),(1128,4722776342873476685838),(1130,2914887322415409610766),(1132,129757540466892),(1133,1121530463204966609),(1135,1932092074401251350),(1136,133606166192275),(1137,1121515068766822581),(1138,12618550336945597931607),(1139,133606502006965),(1140,601708682971479263127449272524),(1141,8412584594056007590023),(1143,8412584596254762442899),(1148,136349106577424),(1159,963872582959571002),(1165,515041091276016255618669183112),(1169,13872496542763753201751),(1172,4722776342873476685846),(1184,1585329197147611168),(1192,1585337445699477536),(1193,1666464917665529957),(1194,1085495067505189009),(1195,14698414113),(1197,869298093518168209),(1200,16106790942),(1211,1040455773099180166),(1213,1085492869220409489),(1217,11806425149670160719904),(1218,200118431744044),(1219,1080969473349263407),(1220,1504246261309063238),(1221,1504264403250921542),(1222,120409408667676),(1223,196819561537571),(1224,15302598865),(1225,3383655),(1226,1666466566462398514),(1227,576524531696025650),(1228,26599578080260235488075790),(1229,4722776328030002585614),(1230,1117024659184681049),(1231,576504185093308433),(1232,284752505349182113926925770781),(1233,2941215),(1234,31435871780642546117820438),(1235,3449209),(1236,3088705),(1237,6368924221690545833409223779008552),(1238,55616380669045303061651592),(1239,133606233923782),(1240,1026940026482163865),(1241,34155401386880458299793430),(1242,31131869222130632009891854),(1243,13872496542763753201752),(1244,8486484160886587252763),(1245,2892063),(1246,1819486138248028170),(1247,1697887849535553558),(1248,190229135450194),(1249,119311374590104),(1250,1090003616210059433),(1251,316949223900487379383126261798),(1252,3481959),(1253,10551893412126692392977),(1254,1026940026280878283),(1255,2596448044912875701541385454092302),(1256,3547423),(1257,11142297321521979711530),(1258,32946918275615548856664098),(1259,11437499272096353927190),(1260,11806425149669892284448),(1261,100953275899579284265820174),(1262,128102769434758),(1263,544999332425170976),(1264,8412683683694915035271),(1265,65288746528717261354746001),(1266,12618090908207934595091),(1267,124807254859944),(1268,1094477525801844870),(1269,11437526296992653131814),(1270,1121514518809747640),(1271,10551893420373029634070),(1272,8892375605098747134086),(1273,1288059732078305294),(1274,100953866267447237009530894),(1275,12886081569),(1276,2629947),(1277,16175136976),(1278,1121523864993988761),(1279,136905506832562),(1280,16175087818),(1281,103914385440826),(1282,1121530463808848073),(1283,12952387614),(1284,16107307089),(1285,3506368),(1286,3514721),(1287,2892097),(1288,7084400954666115129371),(1289,136905506791612),(1290,3481935),(1291,9187573042178493685946),(1292,576496490458316832),(1293,1499182),(1294,8043600154838469697559),(1296,247607957310063223079140941863),(1297,1531950),(1298,65287897906425678936473735),(1300,12322785372643577421855),(1301,1094495120471548102),(1302,1585337442880823328),(1303,3481903),(1304,14362001441),(1305,65288783476248604570755208),(1306,10551803340134145040398),(1307,26296534905579585715617823),(1308,12765664862997775466522),(1309,3449175),(1310,14508844018487257410486289),(1311,12322934004626561294410),(1312,3383639),(1313,8296213655892576140887563882840074),(1314,2547999),(1315,118761685827607),(1316,38688873214930670927953934),(1317,3547439),(1318,119859250315291),(1319,15302615240),(1320,1117010367546597430),(1321,64383048328715367900954771),(1322,75263602133733207933354120),(1323,3514655),(1324,1121530462063755417),(1325,1876156),(1326,70374046031889),(1327,7084360466806669058079),(1328,589390329183402365469699661432475378507790),(1329,133606502359210),(1330,9187577553474769576146),(1331,132502694854686),(1332,3416411),(1333,136905507012824),(1334,10552379826725038841878),(1335,282270278373169389826809610246),(1336,16644055070),(1337,16174915760),(1338,136352327729185),(1339,136351656714294),(1340,2941271),(1341,1425454),(1342,13208413754460270542886),(1343,132505178316830),(1344,136354877939814),(1346,23878056036510077672480790),(1347,9187577559522083528914),(1348,1116998272918429726),(1349,1035930179346415643),(1350,297137347494716231541116469282),(1351,16644964481),(1352,75264524664630714949877934),(1353,9150666030035837517881),(1354,3481969),(1355,8590589984),(1356,127008761258150),(1358,1080969475833340078),(1359,6494024117452704669832),(1360,1002758937318736161087940681743),(1361,7084382987553988771984),(1362,8486484158686758821927),(1363,35063091961344752762634262),(1364,65289669010057027776749704),(1365,8120885328),(1366,1121530461996646552),(1367,58337054090517623562469515),(1368,1932061834408574990),(1369,100059182391311),(1370,1089987120515678387),(1371,455612715245090992391564951686),(1372,1121528814205984976),(1373,13208332681418425950255),(1374,9187573048774825017497),(1375,15167873163),(1376,1085497266260017296),(1377,15167774859),(1378,64986551913254707258335368),(1379,85769490931740),(1380,16175087786),(1381,13651108582383788974135),(1382,564565645203929936007949082760),(1383,7969930299079226622057),(1384,1116998270905163831),(1385,11585073225236054728730),(1386,1085497268072218825),(1387,559609953233757856638951612430),(1388,174243515654620321212117155498786189230112),(1389,1612416766616289350),(1390,614090803520912358035517988896),(1391,68916483285806976186089608),(1392,1094495120404332698),(1393,3449191),(1394,125358889861320),(1395,131948911910927),(1396,64987511238522682488291475),(1397,120410617364619),(1398,576477796478664718),(1399,1085497268138287153),(1400,132506319282349),(1401,120410617634955),(1402,119311374540934),(1403,1094495120471548054),(1404,14631379100),(1405,133605831172309),(1406,1099011914439549075),(1407,136905573990569),(1408,118211594494102),(1409,1558295503815794719),(1410,8855274888140710928435),(1411,12618036865563303231567),(1412,120410617782426),(1413,124258371403944),(1414,1080990361923018823),(1415,1035927976699158551),(1416,2028466290842674116885172300431366),(1417,127007620407462),(1418,134156727935186),(1419,16926990841650492131688462),(1420,1085497268139204777),(1421,8707773033831969702026),(1422,38688873246482259215908886),(1423,1026940025475309741),(1424,132502963167313),(1425,131954280898624),(1426,68916704768357243251392650),(1427,15168397517),(1428,1121514518809354390),(1429,13208413754460270772294),(1430,118761685377159),(1431,9187564043226314375342),(1432,1657386792527921231),(1433,18777373889420711876228171802628988962),(1434,4169450592853186437152),(1435,1080966170586767418),(1436,1035925232752582790),(1437,12617969311018801094687),(1438,1121523315976364201),(1439,1121528812326690992),(1440,1121529913046130869),(1441,1116976274834137118),(1442,7584022607),(1443,94906432633762691772989470),(1444,10551893412126692425745),(1445,810745251450986526),(1446,12886179873),(1447,981886983817388059),(1448,864776895597092923),(1449,118761685926023),(1450,55011438031267439006965786),(1451,1121530463808970968),(1452,15838306347),(1453,10551929453568162258958),(1454,1121530461929537689),(1455,11437373169657520209951),(1456,12323321301549594304543),(1457,96718234826095207838384153),(1458,596758433233301074223644999712),(1459,12507189738243388162054),(1460,8043618185727237677083),(1461,1558295504352665631),(1462,132506654728361),(1463,1072128616654514500039738646542),(1464,2332724719933924086383570313297926),(1465,136354139668508),(1466,38689426612764127604891659),(1467,1121523315305357481),(1468,11437373171306787553299),(1469,1094492921246458006),(1470,16175136849),(1471,2028466291749552967052931537059858),(1472,1666466567536140370),(1473,132506319536332),(1474,118211594018951),(1475,576527278596030496),(1476,14462706768234112671750),(1477,16175087834),(1478,133606502359258),(1479,7627077366491404415415201427030088),(1480,1040450275608019079),(1481,62476312249936261170533370821792563266),(1482,1094498968963309715),(1483,12618090910408166268950),(1484,7084346957107501006992),(1485,133605831139541),(1486,819750800968704143),(1487,31133049944347491539533841),(1488,132506453762265),(1489,1427412408315158180854307653694790232441143330),(1490,1117025214175502509),(1491,1121523315976626377),(1492,1085494518957547718),(1493,9187573048775496270008),(1494,132506990485703),(1495,1085495067505336465),(1496,869295894964732061),(1497,1044962121573015718),(1498,1085497268072161446),(1499,1121530462130839705),(1500,125358889853128),(1501,132506453745868),(1502,132506319544525),(1503,8412584596254762442891),(1504,118207567044679),(1505,1094501718346637516),(1506,132505581273289),(1507,1040450275608510665),(1508,1085495068847571132),(1509,136903694655641),(1510,1094495120404390032),(1511,4169319970869591924758),(1512,16175014089),(1513,1094495120403964043),(1514,133605830910133),(1515,2596396037224945202379067945639953),(1516,1080943082922696719),(1517,1585352838324944924),(1518,70126220951324129169359015),(1519,136354006221005),(1520,118761684885527),(1521,136905507004598),(1522,1090003615606243529),(1523,125359024046237),(1524,136355549880457),(1525,34155401386890355515187232),(1526,8966063479660922454162),(1527,132505111371921),(1528,8560329705972183711912),(1529,129757540073547),(1530,1121523315238314134),(1532,16174678097),(1533,1121521666105204940),(1534,6936804533563976482933),(1535,1121521666105114777),(1536,1117020815256895700),(1537,1121523865061171353),(1538,136905372663977),(1539,9150404794861318774800),(1540,7674638247921580048399),(1541,16174776496),(1542,851282596369686674),(1543,75263602025646816876478609),(1544,75264524642111064458494120),(1546,132506654875817),(1547,136905372303390),(1548,119859653066785),(1549,1666430276136091730),(1550,819754099772031030),(1551,1035883992542601231),(1552,4169450606598625550368),(1553,12470525977662262501394),(1554,132506654679185),(1555,1121523315305160857),(1557,29922832695026112912244742),(1558,1504264403250921486),(1561,136903694680245),(1562,116009685147786),(1564,136905036890293),(1565,247605539200120032794440384522),(1566,100059920646177),(1567,12322888959833657188366),(1568,11142698173774585741350),(1569,123615100291544634567647238),(1570,117269494144196338226946082),(1571,122407096840658888262115334),(1572,132504909906065),(1573,100059182276633),(1576,131953609809974),(1577,15839371434),(1578,8892272008013733568687),(1579,133606166700245),(1581,193521630437408),(1582,136355683721389),(1583,856757874586221213928269291551),(1584,601707171482019217629267410998),(1585,132505111339181),(1586,68915413320603656676008073),(1587,10551947455322220896270),(1588,10470162465),(1590,13577871061738244931632),(1592,98416425255046),(1593,8966135548799832473746),(1594,1035946125889290374),(1596,1094498968963571890),(1597,73450582456316567458594962),(1599,8412701705241055789210),(1600,8523413684433464967302),(1601,136123914015001899112730726362450023825418),(1602,1040450824424702118),(1603,8412701704141543784598),(1604,4722722307925292089361),(1606,1098998170074448028),(1610,11437499272096421175334),(1612,128107534688406),(1613,1594328697606103079),(1615,69823878784448976383066262),(1617,1040450275608436886),(1620,62871706577752443885592712),(1621,108202698242195238399959087),(1623,102265051004955),(1624,1080966175620202523),(1630,119860794843274),(1631,105557411618831),(1633,9187564030578843320350),(1634,98967590600734),(1636,1117025764334076084),(1637,864790096045736000),(1638,61479228978961837655872615892151238690),(1640,819740354534367366),(1641,133606166544550),(1643,133606233923750),(1644,16175112368),(1645,119861130453138),(1646,65289410570967669760229511),(1647,15168135341),(1648,15168037037),(1650,1117012564556595289),(1652,16175136944),(1654,136905507045564),(1655,435806883542358030672054009992),(1656,7969961829223346929810),(1657,788210208870621214),(1659,203417369329699),(1660,13577348635934797389872),(1661,16174915757),(1662,1085494518957547689),(1663,1085466478122246174),(1665,869298093518282912),(1666,1121528814205984944),(1667,136905036882101),(1669,16376537276),(1671,56825306493165181198278796),(1673,1693423836756484184),(1674,1121523315976298665),(1675,1121528813870317752),(1676,1062973769357050028),(1677,8043744286519219970071),(1679,9002839832431151603742),(1682,1117025764669620397),(1683,124806650757288),(1684,819684821075894287),(1688,1099011914909573335),(1689,1094495120471548039),(1690,1026938926634991766),(1691,16711852216),(1693,11437499272096421175318),(1694,869293696008462448),(1695,98967590600782),(1696,1035927975088218151),(1697,136905507012792),(1698,1121528813937164464),(1699,67133518578307852587661242631723483170),(1700,1292596872448065586),(1703,75264524642109965081100456),(1707,963872585039691799),(1708,134156257861819),(1709,225322920576877649162462814225),(1712,9150620988537844391975),(1713,8966144560948835467414),(1714,1094502817254269129),(1715,1094495120404390089),(1716,1094502817254269082),(1719,11437373169657520111647),(1720,3367548648892260790728930442054176270729756678),(1721,65288783476248604570755222),(1724,132505849667754),(1725,131956025802833),(1728,1819518574713471015),(1731,4125801216374008824438940949409328858124312610),(1734,4868293345967603203088656224075916),(1736,12322888959833724805134),(1738,65288783413198209518993543),(1742,3383424),(1743,91284893901607603404111910),(1745,10847144907794660253719),(1747,123617129618052973334986786),(1748,12987588791862953426976),(1749,16376242364),(1750,131948911796249),(1751,2069053383298060412922936460328966),(1752,1121529912375025817),(1754,13872496536164938293303),(1755,959354691829022856),(1756,13208332681419566997542),(1757,16616688715104353277841031299877453839),(1758,1121529912375124149),(1760,810742502202245148),(1761,132506654736553),(1763,1080962878159519856),(1765,56826044448500371395133588),(1766,111829881506892948957519927),(1768,71333560125763489681875089),(1770,1085492869220245680),(1773,35738154893344),(1774,12885540897),(1777,1026919682966642856),(1779,837755296490463263),(1780,133057081778349),(1782,124807523311784),(1783,1117024663345430617),(1784,102258474082319),(1785,837748699420696607),(1787,1288061931101593622),(1788,73450582442805770187129014),(1789,986399930166952070),(1791,105563317084191),(1792,10201079841),(1793,7084400999203316408384),(1794,981883686357368922),(1795,10470228001),(1799,9150566947541339070491),(1802,10201727009),(1804,1080949682677350433),(1805,869295894763380881),(1807,7584022558),(1810,1085491767493902508),(1812,7563930766829495091339),(1816,136355683770541),(1817,564558995374124356240726499467),(1820,1080981568514555993),(1821,1116971880478531599),(1823,1117010367815032890),(1824,119857236893723),(1826,12322934004626561294350),(1828,12886147105),(1830,1035945574924869696),(1831,131948912058401),(1834,126456722931745),(1835,864771402066083873),(1838,9150675064176080535726),(1840,14631395466),(1841,133605830647955)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568132 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ab2030c48b13a9 0x414253407b903e 0x14ac25640b789c2 0x17820a9c8210976) (w 0x15da0cec24f0486 0x9bc3368a19074a 0x1e5c28844a787fa 0x1e960b381ae8a23)) (q (w 0x272a421c15d10e9 0x82423c08913b6 0x14a40d9486599a6 0x25c21f84ac8367) (w 0x169c2a281cb1622 0x3040d945298a8e 0x10f4583852908a6 0x2fec50b84348183))) (q (q (w 0x14a61db80208367 0x218a2d3cc790041 0x1b2436688670832 0x221e2c58e0690cf) (w 0x22a2453cd291059 0x20643a447bf8f7e 0x29ec3668bd91206 0x23b63668902919f)) (q (w 0x632482c6cd12c9 0x8ec150418d8d92 0x1c2c37182131ade 0x10ea497c70d145e) (w 0x25f221dc7331476 0x241c4a78e3b0fd6 0x219e433826e8fd7 0x18dc49ec6110cad)))) (q (q (q (w 0x1b2448e494d8852 0x259e0018c8092bb 0x18a233dc67b0041 0x25c613783e507c2) (w 0x18424b9c3ef04dd 0x29c2308c6570f9a 0x1b3448c497f8132 0x275636688849397)) (q (w 0x135c2d986630cf5 0x276e3668dc68cc7 0x25e250bc6cd17b1 0x2f742ef46cd8d9a) (w 0x287e5c680209433 0x1a5a513c3ef1a31 0x1a5e30e861f08ea 0x187c248822b0b75))) (q (q (w 0x106c1278de30c42 0x1a4c38f86bb0d7e 0xa4c13783ef0462 0x9ba115c6b50a3e) (w 0x8ac6014a838832 0x9f254dc26f0732 0x172c3b98a0918d2 0xf9c4c8849f120a)) (q (w 0x1b0c2c385bb0782 0x1aac127860104aa 0x2ffc31889cb0a86 0xa4c13783ef0462) (w 0xbfc2cd890484fb 0x9f46a180210b0e 0xe644ed8a270b66 0x1eac08689cb0a86))))) (q (q (q (q (w 0xfc42b2804111da 0xfbc1188bff0c62 0x106a13ec29304de 0x30e224fc3e5163e) (w 0x18c424f827d07c2 0xa4c1f7823117fe 0x2a6c2b4826f0732 0x241213ec26f0832)) (q (w 0x284c52780210816 0x1eac4ea8bff021a 0x10454188ed1396 0xfc42a185690aca) (w 0x104c14983ef0462 0x104e137827d03b6 0x18cc21a860b13b5 0x9642d9861f0926))) (q (q (w 0x1d5c3f883b10cce 0x28d4010870905fe 0x30cc38f869102a2 0x272c3d58a1713aa) (w 0xfbc11883f111da 0x76c0ef81b50526 0x1ad433e8c0304fa 0x106413783990826)) (q (w 0x16cc553427d84de 0x1adc5f8867d06ca 0x9bc5bb83f10d62 0x9bc20785e88763) (w 0x208c2d98d488827 0x293c24881b50c3a 0x1ad433e822b0f26 0x8c421486310826)))) (q (q (q (w 0xfbc4e582ff0762 0x1eac07e8be30042 0x2a0c476827d10ce 0x8ae149826f07e2) (w 0x1a44471873b13b5 0xec411585ff086a 0x2f8c5bb802105fe 0xfbc4e582930462)) (q (w 0x2a0c47687ab01fa 0x9f4433826f07e2 0x2bfc1c889da8457 0xec6137873b0d6a) (w 0x10426f858b1209 0x8433484d70a72 0x16cc21b89d5076e 0x1fc42e885d30e6e))) (q (q (w 0x1d343a389c914ae 0xfbc4e583550e96 0x9f443387ab01fa 0x23b411586cd0432) (w 0xec433e826f07e2 0x24121dbc5e51506 0x275423a858b1606 0x1eb41cb87371616)) (q (w 0xedc3a686b714ae 0x842dd82ff06aa 0x8641d886930d0e 0x1eac07e822b0d9a) (w 0xfc454188ed1396 0x9f4433826f07de 0x26d460488ce8457 0x9646f1828508de)))))) (q (q (q (q (q (w 0x16ec585861f1772 0x1eac07e82930b9a 0x18cc43383f111da 0x2132142c26f13b6) (w 0x275470d858b0382 0x199c3fc89d10e6e 0xa143668bf10b66 0x1aac343802105fe)) (q (w 0x1cec4c8867d0d5e 0x8ac149823113b6 0x1eac07e83ef1396 0x219c13783f111da) (w 0x18c4572428584fa 0x1a4c35986c308da 0xec6137839107c2 0x2ee452786310a0d))) (q (q (w 0x2ab4236860117f6 0x1e4a1dbc2310d66 0xd544ea82110e7e 0x1fe44e8874f0e6e) (w 0xbfc2d985bb0cce 0x1a1c35d8021144e 0x272c1db867d0d56 0xfc447687ab01fa)) (q (w 0xe5c101827d10ce 0x8c411583b1050a 0x8ae137829307de 0x8aa118c9ff0041) (w 0x1e92115c26f0832 0x356c4ae427d8132 0xfbc5388c6904b2 0x1e4c5dc86eb0c42)))) (q (q (q (w 0x23e41578bd11742 0x18ac52d818b05d2 0x9bc5478c1512e2 0x14fc02042858456) (w 0x31a451e80f3021a 0xabc1f88a7714e2 0xa140c582e911f2 0x2f2450085d70f26)) (q (w 0x10d4248862104b2 0x25c452d8d0b0a3e 0x2a3c315826f182a 0x2d6425542858456) (w 0x1fd45258a15053e 0x2b5425882af0ff2 0x62c142819f12fe 0x30544b8862b14b6))) (q (q (w 0xec61158a8f04de 0x199c17f83ef12b9 0x342c33e83f114ee 0xb7c31488e70042) (w 0x30544b88a5b0316 0x8ac547862b04de 0x16cc34b43b18762 0x12c40cf897f0762)) (q (w 0x62c157828515aa 0x9bc60a897114b6 0x67e1158a8f0c56 0x296c0c582df144d) (w 0x2a3c315826f0526 0xf4c14142858456 0x2a3c149826f050a 0x1b2444442858456))))) (q (q (q (q (w 0x2d640d843b18456 0x3754375815d075e 0xf044b9895d0b8a 0x1eb43e886e905ca) (w 0x2c642f285d10f9e 0x864547862b1bda 0xa142d983f114ee 0xf9c1d8819f1502)) (q (w 0x1b921d7c26f0456 0x16ec1d7818b11ce 0x18ac0cf82850b8a 0x67e137822b151e) (w 0x29ea115cbfb1865 0x9bc0cf828587e6 0x9be55885ae833f 0x1c3a1d7c79b0041))) (q (q (w 0x246449687fd0cea 0x94c0a643b1833e 0x9ba129cbe90c26 0x2d2a137c19f0132) (w 0xb3e16782d514be 0x75216ac19f0bc5 0x79c3a443b7833e 0x2da1e9c1e903d6)) (q (w 0x2dfc25540b782c2 0x127e04c8a290827 0x8ec17f83671355 0xbfc14d821c8a0f) (w 0x8210ec19f098e 0xb74311459b94c6 0xee62dc83b88b97 0x19f433385b31a31)))) (q (q (q (w 0x191c2f286270d66 0xa4c452896103aa 0x7560cf85ab0fe6 0x21640768565028d) (w 0x3cc08680fd0082 0x1b640fb83aa8ba7 0x8e410c829b0fb2 0x34ec1aa8c430f82)) (q (w 0x22ec4a585d3043a 0x2640498933128a 0xe4434d831f03aa 0x36743f18ab305fe) (w 0x1ba42d586e31be2 0x67c1f883ef0b52 0x1a4c52c80408ba7 0x1cdc10e8859021a))) (q (q (w 0x37c443c8899195e 0xbfc0ea45e39566 0x37c46ce87e31566 0x16bc52b85e30132) (w 0x174c1f8839107de 0x258463641d5833e 0x22941f086930d86 0x67c6ce87e3033e)) (q (w 0x3f41f788ac8723 0x77c1c8809910b2 0x2acc0ea81b503ba 0x172c15783f105d2) (w 0x756311819f0042 0x22a21c8c67d1a15 0x13e4010457b8af6 0xc6e32e831a89f3))))))) (q (q (q (q (q (q (w 0x82185c30b0041 0x1a3c010430d861a 0x174e33b80208b97 0x822f1c6790041) (w 0x27a401045b98b72 0x182e33980208bd3 0x101a206c19f0819 0x197418c4407833e)) (q (w 0x141632e85048633 0x820d5c19f0355 0x1a3401046138d0e 0x18a60cf86a68c3f) (w 0x1a8a334c19f0d51 0x67c3524673833e 0x13de27b80208cef 0x191a27fc4ff0041))) (q (q (w 0x67c3224647833e 0x7360cf81cc8c8b 0xc7218ac19f0629 0x197418b431d8cba) (w 0x19e63448020862f 0x82189c3130041 0x67c20443118622 0x19260cf86488813)) (q (w 0x14c2297c19f0a5d 0x2b840104531833e 0x16ee32e85ba8d0f 0x14ca344c19f1639) (w 0x2bec0104533833e 0x15de0cf85768d1b 0x822bcc19f0af1 0x67c3f0468f8f32)))) (q (q (q (w 0x1a7632e869c8d2f 0x82351cb9b0041 0x67c6ce46a5935e 0x165e0cf85968d4f) (w 0x16a2354c19f171d 0x67c2d545a9833e 0x16b60cf85ac8b57 0x16c22d7c19f0b5d)) (q (w 0x67c2f645b1833e 0x19b60cf866c8bdb 0x1dc2355c7270041 0x28ac01046af8cba) (w 0x109621280208d77 0x82364c65d17c9 0x67c1ba46cd98ae 0x1b9663d802086eb))) (q (q (w 0x2e4a362c19f0d89 0x318401046eb833e 0x1a6632e86988e13 0x82387c65d18b9) (w 0x34c401047279a66 0x1d1e0cf8a968e7f 0x34922ccc19f0b31 0x33b401047498cba)) (q (w 0x1d3632e8cc88e97 0x8226cc4d90041 0x67c398477198e6 0x1e666b480208e63) (w 0x823cdcd670041 0x2f5401047a59ac6 0x1f866b280208f57 0x8238fc71f0041))))) (q (q (q (q (w 0x1bc401046858d0a 0x1fd65a080208de3 0x7da411cbe30041 0x67c3ed41f7833e) (w 0x1f7e0cf87de8fb7 0x344a433c19f1119 0x67c3f2488d833e 0x16960cf85a48fcb)) (q (w 0x203a403c19f100d 0x67c4e3480f833e 0x20760cf881c919f 0x82471c65d1c61) (w 0x19746f448ed962a 0x223e0cf888e91f3 0x1d0a456c19f1159 0x67c2134743833e))) (q (q (w 0x24165ca8020884f 0x3972123c2470041 0x67c494495d8cba 0x20a632e88289253) (w 0x5a24b8ce630041 0x67c4cf4169833e 0x25fe0cf8c8892e7 0x1bda00fc01f0041)) (q (w 0x37e401046f7833e 0x1cd639a8020933f 0xe1a474c8e90041 0x67c0234387833e) (w 0x7460e88020808f 0x28b239cc19f0e71 0x67c53049ab833e 0x6660cf8198935f)))) (q (q (q (w 0x1e221c5c19f0715 0x29ac0104789833e 0x271e6de8020936b 0x82097c19f025d) (w 0x67c26349cb957a 0x27560cf8ad8898f 0x4a408c19f1021 0x335c0104013833e)) (q (w 0x110e0cf844293b7 0x3c24cdc19f1335 0x19744e240f1833e 0x25460cf8950938b) (w 0xf3a4f4c19f15d9 0x197428a43cf833e 0x265e0cf89968a2b 0x2922281c65d0a05))) (q (q (w 0x67c5aa49ff833e 0x20560cf88149427 0x821e6c3cd0041 0x67c4e747018e02) (w 0x23460cf88d0939f 0x82155c2ab0041 0x2f4c010445988b2 0x13f627e8020942f)) (q (w 0xc9a515cafd0041 0x67c5ba4327833e 0xde60cf8378945b 0x8251ec19f17ad) (w 0x23840104a499756 0x297e5e1802091c3 0x216a530cbed0041 0x67c52e485b833e)))))) (q (q (q (q (q (w 0x1a860cf86a094bb 0x824a9c65d12a5 0x2dec0104a6395ee 0x29c60cf8ad694d7) (w 0x200253bcbcd0041 0x197455a4801833e 0x13be27780209503 0x133a031c19f00c5)) (q (w 0x67c5d144cf833e 0x2a3e0cf8b869507 0x1f52159c2b30041 0x6cc010419f833e) (w 0x1f5647380208367 0x82473cdb10041 0x19740ea40218772 0xee6603883083ab))) (q (q (w 0x1be232ec7fd1231 0x176c4fe46f98ad2 0x176e1c684630aca 0x2a5e49084bd0e8d) (w 0x2a6e3b287451a75 0x1912553c54912d1 0x2cca22dc64708b6 0x20844864ab1898a)) (q (w 0xbfc2bb4ab59232 0x22440de8532957b 0x66256bc54310e2 0x6f44484ad982ba) (w 0x23dc410890295c3 0x2bb647f8bbb15cb 0x16aa0dbc1b70835 0x28e257bcb971476)))) (q (q (q (w 0xe640db404f809e 0x7040e3885111e6 0x2bee34e801e9473 0x162c2c6879308be) (w 0x23fc4c881bd10e2 0x312c4284afd9122 0x2944363890095ff 0x2e7457e89031626)) (q (w 0x1d425087730e06 0xd941c783850d2a 0xfcc4ad81b7120e 0x30f447983e71472) (w 0x1044416803d1122 0x2b84438858d0f26 0x6de0da88ff15fe 0x4a1c2c9d10b51))) (q (q (w 0x2cfa208c8f307da 0x1e6c328469585b6 0x12f41dc47038fc2 0x15244ef86ff0bea) (w 0x1faa37fc6510bca 0x1bfc422894f097a 0x1bfe3e682af15aa 0x3323cdc5b90fd5)) (q (w 0x8c4ef8ad103c6 0x12c44c8846b0f36 0x19f438180410dfe 0xe7c0118a7b0d86) (w 0xb8416f82d10512 0x8241a187cd055e 0x162c31c85830406 0x2b220f1c20b149e))))) (q (q (q (q (w 0x82c10182091bc6 0x78c1058a4f103e 0xe7e14484c283c7 0x293c30288db0ca9) (w 0x78c309874b0512 0x55a0f1c6390416 0x82c52787470962 0x133432d41578c72)) (q (w 0x11ac011815688d7 0x18e41058a4f0c0a 0x8e0f188f90b16 0x37520abc67d0ced) (w 0x8c3a482890416 0x73c444402383c6 0xf6c3a641e39262 0xb7c308446b8412))) (q (q (w 0x18464fb86390987 0x1844170820b0315 0xfac1f28b4c8c23 0x16ec5c546118c22) (w 0x18e43a5828d0cab 0x1d2a32dc02307d6 0x1bfe1f586390caa 0xe0c11780031979)) (q (w 0x34143c982d1176a 0x80c1a1865b0dfe 0x196e31c80230416 0x1f9237fcbad1751) (w 0x2a5c4184703810e 0x253a3f0c7b70f37 0x29ec3f0884512fe 0xabc17082d108ea)))) (q (q (q (w 0x1844105818b0706 0xfac26183eb0cb6 0x2be449e43838c72 0x130e1f282df0c72) (w 0x244448788671125 0x196e1a1804110e6 0x130e1c180230985 0x1f866b78c951125)) (q (w 0x16ec0118cfb1705 0x210e42189248fd7 0x17e41478af91791 0x28340e6428f8416) (w 0x242420488f98eda 0x57402a490f8972 0x10244928875039a 0x5744b4405591f2))) (q (q (w 0x2b4c42185ef06de 0x1540e687bd0dd2 0x318c258890f0686 0xa3c23587490782) (w 0x130c3f580230706 0x1561a186390c22 0xdbc33b89a90811 0x195c258874682bb)) (q (w 0x23b41cf428f8c72 0x164430f85131a16 0x1541c1802319f6 0x1d2c144828e8707) (w 0x15430886390706 0xd446d1834e80ab 0xfa436487d48513 0x16341d1858b0c56)))))))) (q (q (q (q (q (q (q (w 0xa3e4fb80cf0f26 0xe0e17080750175 0x3417386090cb1 0xe8c01e828f0706) (w 0x27dc0678e490f26 0x302a147c58d036a 0x11ae1f3839f85d2 0x50c1c783950019)) (q (w 0x68406a8a5b0987 0x11ac70a807d01d2 0x163c14783e70c22 0x2202147c009036a) (w 0x1dca235c8a1037a 0xba41d18435007a 0x21cc04585e28b23 0x45c06c887b07de))) (q (q (w 0x2224004800518e2 0x3ac261408b8832 0x147c2c1887d0116 0x22e004807f0b22) (w 0x22a2f7c2e91891 0x17bc2358e07037a 0x6dc30881b518d2 0x22e1478b4d07e2)) (q (w 0x196c2a4840b0bc5 0x31c408b8a3107de 0x160c261889d01e6 0x164407585130a3e) (w 0x22c53388691c0e 0x184423585ef00fe 0x2d3463483f1036e 0x6d40028009051e)))) (q (q (q (w 0x23ac019814c8117 0xe3c1ca800a851f 0x5341f08c648817 0xa3c3ca840b0836) (w 0x4fa147c5190a42 0xe8c21a8591007a 0x11ac0458e07051e 0x6d463485ef05d2)) (q (w 0x53209fcb4d0c22 0x3dc329800b04aa 0x106c360833d07c2 0x6f43dd40f78816) (w 0x36dc0138cee84ab 0x1fc12a80330b22 0x184409f8e0701ee 0x31a423582e90bde))) (q (q (w 0x4fe04581b5169a 0x3a0c5c2e90315 0xb9420d400f838a 0x3b400788eb000e) (w 0x6040c5807d0342 0x163c2c5808b036a 0x184409f83ef07ce 0x7c232869c80fb)) (q (w 0x50c09389b1029a 0x10d4172800b01da 0x1f4001840b01ee 0x162c2c6808b036a) (w 0xfc4308813f0b1e 0xf9c0c58e1480fb 0x1f603e8181827e 0x5340c5c33b1a15))))) (q (q (q (q (w 0x332c1f480ed17a2 0xe0c0e3881f05ce 0x4fc4fb8e49007a 0x10d44fb83a3036a) (w 0x1f409f858d0b1e 0x163c5e8843480fb 0x29a12ac13f0b1a 0x66c0368cf3144a)) (q (w 0x28ca147c0bb0172 0xa3c67f83e90316 0x39241d1803d04aa 0x10d404581b513ee) (w 0x4fc2c6858f00fa 0x119457d81268317 0xe3c51981430072 0xfc421a879f01da))) (q (q (w 0x106c47587948073 0x2f4401c40f781ee 0xf9c0c0861101ee 0x6d403e84350316) (w 0x163c2c5858d0116 0xf9c52d4039827e 0x4fc01c80cf00fb 0x1f603e846a8073)) (q (w 0x22a2045c5490d8d 0xd4c04580490732 0x2a0a07bc3f106ca 0x1f6c2f38a7d04b6) (w 0x106c34282af1152 0xf9c0da8a3101ee 0x1d3c10c888b113e 0x6dc2d58ae30b52)))) (q (q (q (w 0x281c449801f07e2 0x162c3f488a307de 0x34c0a140f7914a 0x4ac58088490a0a) (w 0x32541aa836501e6 0x6d42d4874f0432 0x8ba09fc2ff086a 0x150c70f41819a06)) (q (w 0x228c224869d0317 0x4fe4528435027e 0x5ac12c808503ad 0x83c3e286250e26) (w 0x2162d9888b112e 0x11d404280c11131 0x137c6e680a50396 0x224c09f8a310332))) (q (q (w 0x222c44f818307fa 0x1e3c2d48a4b113a 0x1fcc2d787ad0f42 0x3dc50383ef0b56) (w 0x1f41f881b70072 0x2162c7858b0b1a 0x602060ce6110dd 0x10d454c80f787e2)) (q (w 0x3060da80c10006 0x48a09fcb7110b1 0x5ae69a86af0ac6 0x2a0c0c4611909) (w 0x2fa430188e30672 0x102c0a541cb8bfe 0x1784601846511c6 0x214a0e5c1810396)))))) (q (q (q (q (q (w 0x72c0ebc85d1b9a 0x14140b58a31024e 0x6d4001800901ee 0x16cc2d587f30382) (w 0xa4c1f780c1086a 0x6dc2c583e7010a 0x16342c7803907e2 0xd9435e416b80fa)) (q (w 0x72e6e68d3b1072 0x317c01e8a551c7d 0x3a40e58911105e 0x6d4518810d03ae) (w 0x7d407b81810d5e 0x16cc0e281c1036a 0x2c0c008813e81ef 0x1e843d687f301ee))) (q (q (w 0x16ac0b580470e9e 0x59c53d85a90b5e 0x1e4c42e83f308aa 0x3924703888707ce) (w 0x1714425885f10a6 0x4fe10e89e881ef 0x163c2c680f70181 0x162c0db83ef00fa)) (q (w 0x39241f383f107e6 0x189203ec1c11c0e 0x11d412c807d0b76 0x214c0b38b03098e) (w 0x21742d787ad07de 0xfc40db858b0382 0x39240428e071c92 0x6f443e407d9c0e)))) (q (q (q (w 0x84c15c82a08183 0x3de0d388ab0db2 0xc941e88279053d 0x3604333416b874e) (w 0xeac12d81cb841e 0x1b743e2876102d6 0x6940af8219042e 0x4fc2bb835502c6)) (q (w 0x1ba43a78a4b05fe 0x5ae2d587f30b52 0xcb464a8c9b0ccd 0x1b7407b87c5064a) (w 0x2074263825b04ba 0x5ac08481030346 0x16ac525874f0fe6 0xa1407bc2ff0b52))) (q (q (w 0x21fc43b8873110a 0x6dc1fe81bd10d6 0xfa0b5c3ef07e2 0x161c31080cd139a) (w 0x9641ca803b0b06 0x9a41d58cc5113a 0xf041f286c107c2 0x320a01fc3ef1126)) (q (w 0x22a42bb835506e2 0x227c0a58bcb01e6 0x16a43a7888b112e 0x2d1465741a3863e) (w 0x293c01e81a30a86 0x22740ac815504b6 0x21a413487310756 0x5562d486e91126))))) (q (q (q (q (w 0x3cc0acc21706a9 0x1394518853d0dba 0xbfc0238ad909ae 0x131c12e85a90e9e) (w 0x228c5e38a3083af 0x32c10c84d709c6 0x68c0a580f306aa 0x75c44e8a4f007a)) (q (w 0x2f2c454872f03f6 0x61c263825d0316 0xe3c0aa83cb030a 0x222c44b889f063e) (w 0x16a43a785af10d2 0xbfc1f98a7b114a 0xe40b583ef1126 0x2d3423583f1036e))) (q (q (w 0x32e0da807d18d2 0xb7420d839911c5 0xfc4ad80cb198a 0x224c17f85a90dd2) (w 0xfc40db83ef02d6 0x6d401c8b4d08d6 0x220a01fcc6900fa 0x1cfa065c92b039e)) (q (w 0x2cac4db85b30cfa 0x1aec47484371202 0x35c530415591fe 0x189c2f18d590d86) (w 0x179c4db8c210cfa 0x240419b88f707da 0x240c0aa8a5f1362 0x161c27c8d35178a)))) (q (q (q (w 0x264c47f8a4f0b06 0x6ac3da89a70f66 0x1e920aac907036e 0x1b942d3897101ae) (w 0x61e57988b0830b 0x13e45848bfb0e4e 0x23fc0c285a70626 0x1ef41568d348317)) (q (w 0x1c9c2a181ab0b0e 0x6dc0be87091122 0x5f647f818509f2 0x62c393854302a9) (w 0x169c18984f9030e 0x5f20aac8ff030a 0x235a0aac155029e 0x293a0becab307ee))) (q (q (w 0x6dc40a418791fe 0x61e0c385630ac2 0x38c07985871a69 0x274427c814f1122) (w 0x6dc47f81ab0f7a 0x162c438418b8a86 0x6dc0ebc5730347 0x62c3d280f31122)) (q (w 0x6ac3de89d111e2 0x62e2a181b711fe 0x12c4168baf0821 0x2144071838701ca) (w 0x1e945fd89b101e6 0x11d42bf84910f32 0x264447a88af11fa 0x1ef437d89d10ede))))))) (q (q (q (q (q (q (w 0x150c0db88ff0356 0x61e0c3889111ee 0x1c040a7817d0359 0x27440c58891030e) (w 0x150c0db81ab0f7a 0x1ecc4fd8da882fb 0x224443885730e0e 0x22c45798a1711e2)) (q (w 0x3cc39381b701aa 0xc3c33888f714c6 0x13e40be81550b72 0x23c36f8550830f) (w 0x12bc0d584b3012a 0x1c1c50a87b31312 0x75c478418b8e1a 0x62c3ad88d707ee))) (q (q (w 0x6dc47a88af11fa 0x1aec47b80f3086e 0x45c42880bd08ea 0x120c0aa81f51122) (w 0x1c9c53181870d0e 0x6dc3a3415582fa 0x1bfc21a417d8976 0x16e45de862b0b06)) (q (w 0x6dc4a88906830f 0x16bc50681550082 0x184c5e88a048317 0x240c0c581d7949e) (w 0x2bb20bec8ff02fa 0x2b5a0c5c543036e 0x14ca0c5c18b0b1e 0x6dc572421d8a86)))) (q (q (q (w 0x9a63f985aa84ab 0x345c5ab833b1821 0x1022147c2d705a2 0x1dbc20342ad86de) (w 0x283c4a842d18b52 0x9dc130430f855a 0x194462a8cd88627 0x82c2e28e24866f)) (q (w 0x10c421683370742 0x1d1a19bc5c90b8e 0x17242e3848d15de 0xf7444081cf0782) (w 0x332c19b891514b6 0x73e105820d040e 0x81e1b785490c81 0x251a106cab10e8d))) (q (q (w 0x1a9c3d980cf18b6 0x289a067c1cf12de 0x17242e281cf87e6 0x1c0a067c0cf0416) (w 0x237c2d7420b857e 0x3e0078794857f 0xcde44981c110a5 0x20fc0e280870a5d)) (q (w 0x2254544885a810f 0xbfc6f9433b914a 0x21340db821906aa 0x1b8c2d78a57010e) (w 0x8644eb40878b56 0x21c45188911126 0x204a043c5ab0dc6 0x26c4032833d893a))))) (q (q (q (q (w 0x283418a4407819e 0x2824216c5af0823 0x1dca230c5430863 0xf8c005846105c6) (w 0x101c0d08adf07be 0x4ec09c89b100e6 0x48c0ed8127026a 0x4d606783f10006)) (q (w 0x4dc0ed824d1761 0x4e61f880030246 0x7a203c0cf177d 0xfcc17744618a0a) (w 0x101c0d0807100da 0x76c09b81391c66 0x33c1f880030246 0x534557840a8273))) (q (q (w 0xc09181db0272 0x4e6067813507e2 0xfbc043c6af010d 0x10d424183f1003e) (w 0x29ec051806b0922 0xb3403882811c36 0xb3606781db0836 0x11ca177c0031bf5)) (q (w 0xbbc5f384d3060e 0x2c127895b0262 0x76c099841b01da 0x1cc7144131819e) (w 0xbbc043843485df 0x292c14f825907de 0x33c07983f10b52 0x28c3118131003e)))) (q (q (q (w 0x2c4ad82d314f6 0x3cc20d82af059a 0x4cc09a81db024e 0x48c09c80ef01da) (w 0xf9c06783f10006 0x22440db852e810f 0x27a43f288a28147 0x1e3c25688988263)) (q (w 0x178421b85af13d2 0x28241f880a30262 0x106c1578a7b0c46 0x93c16982430263) (w 0x76c1ca895b0836 0xbfc4494139829e 0xd9400f89e90aee 0x5dc0a7824381e6))) (q (q (w 0x53c0ed813102ea 0x3cc09c8003045e 0x21c1f383f307e2 0xfc400181270246) (w 0x4c61f880f30146 0x4c44ee81910299 0x29ec31180a30486 0x49c1f981db029e)) (q (w 0x21c0bb817501e6 0xfc40018123026a 0x2bc519800a8147 0x33c0ed841b1c36) (w 0x4dc20a80b0815f 0x10d424e86208263 0x7c18e83410a3e 0x2c05980ed007a)))))) (q (q (q (q (q (w 0x28c0988e1b015e 0x4e402c805f03b6 0x5dc0ba806507ce 0x48c09a808700ce) (w 0x3cc1f88003024e 0x181c4fe4059819e 0xe541728bb080bf 0x1f0c0d0408783b6)) (q (w 0x193451989b100e6 0x33c076800313ba 0x10c3bf8a3280e7 0x1182051c0cf0006) (w 0x53423285390b16 0x1cc051842b0ac6 0xba416f800b01da 0x33c20381db1c66))) (q (q (w 0x19c032864a80e7 0x4cc20580710342 0x164043840700e6 0xc093812303b6) (w 0x7a02cc0cf07e2 0xd5c45a8abd0b4e 0x22c40fa836507de 0x164079811b07e2)) (q (w 0x29cc3178ac080cb 0x49c01388eb0942 0x4dc0ed83f100ca 0x33c2013c415019e) (w 0x1182032c0cf17f6 0x1e2a033c42f0b12 0x33c21a4071819e 0x21e06789b080e7)))) (q (q (q (w 0x2782051c0cf149d 0x33c59240af819e 0x36067800c8263 0x1a005c0cf0015) (w 0x33c5fd4007819e 0x4d60678bba8267 0x264209cc0cf02fd 0x33c5f3417f819e)) (q (w 0x90e06788da8323 0x321a127c0cf17fd 0x33c3c942cd819e 0xbbe0678c7e85a7) (w 0x2ee2183c0cf193d 0x33c69a4357819e 0x102e06787a4880f 0xd3220ac0cf0d09))) (q (q (w 0x33c474434d819e 0x10be067897a8857 0x2b21d1c0cf0745 0x33c35640ad819e) (w 0x11ae06789ca886b 0x50a239c0cf1bc5 0x33c26a4143819e 0x7be06781ee893b)) (q (w 0x16a092c0cf0249 0x33c1e6405b819e 0x130e0678a48879b 0x1ea269c0cf14bd) (w 0x33c5e4407b819e 0x13960678c1089ab 0x3752282c0cf11dd 0x33c5d04519819e))))) (q (q (q (q (w 0x6ce06781b28a3f 0x1f9a115c0cf0455 0x33c5664521819e 0x61606781848aa3) (w 0x75a0c3c0cf030d 0x33c14741d7819e 0x3245b384ea819f 0x10f422182bf0a12)) (q (w 0x14bc336804b012a 0xa3e20984ac8193 0x178a1a4c3490715 0xfdc48544138d7e) (w 0x1dd43d189d10ae6 0x54446a44eb821a 0x2240dc83f71216 0x14f407985988373))) (q (q (w 0x12c41d1855f09da 0xf1c0b48857008a 0xb6c0de83f3123e 0x21dc1fb890b02a2) (w 0x158402389368ac3 0x10841fb890b02a2 0x24d443b81b91066 0x6e643b81bd09d6)) (q (w 0x1342275c3f3123d 0xa9c06780a10302 0x341455c82db054a 0xf0460541818c56) (w 0x103415684d1855e 0x207c169456186de 0xa94565859a8aff 0x15843b287ef0afe)))) (q (q (q (w 0xfcc48f8181127e 0x108c1fb890b0c56 0x13aa0c0c1b90842 0x6064998181038e) (w 0x1074499819f0e35 0x6040cfc8dd083e 0x25544194181912e 0x12bc4c480890962)) (q (w 0x10742d88a151266 0x2262f28897083e 0x173c0dcc9c90b61 0x24e4211841d0112) (w 0x17940ab40898302 0x24cc38d889682af 0x1f3c3c7841f083a 0x86420e84230baa))) (q (q (w 0x60449c808911ba 0x6062c5803e8113 0x612210c2751875 0x1e3c4c544238b72) (w 0x22449d841f083a 0x612044c5af1266 0x1d9a20ec5b907ee 0xfe40cf441f878e)) (q (w 0x22604488f5112e 0x6b20cfc6df0a21 0x195a275c08f02ca 0x70c1c545118746) (w 0x1a0411f41c3858e 0x1782163c6690c52 0x2e4461a81310bf6 0x1ca098cb53089e))))))))) (q (q (q (q (q (q (q (q (w 0x20dc6a0459189da 0x13c62788a528b33 0x29ba203c591080d 0x2d6c1aa8d6f0096) (w 0x2244e8874f0b6e 0x224201820c8b23 0x276c0ab85d2841b 0xd4c17a82110b72)) (q (w 0x55e37189a706a2 0x171603984d31945 0x1b342a084f908c1 0x15060028b91089e) (w 0x171431884910d55 0x376a248c5b90d46 0x1a9c3b289831526 0x252c2fa885a8b8b))) (q (q (w 0xd2447e89ae8b8f 0x169404c82a103ce 0x2242d88a2f0b52 0x216c15e8a890b93) (w 0x17561fe85cf8b8e 0x22404b80910da5 0x9bc02888aa8123 0x24415188a50112)) (q (w 0x1edc0618323188a 0x26045498353069e 0x25b446589031032 0x16ac37185c70baa) (w 0xff42e285b1145e 0x24c14c85908b8b 0x43429785a90716 0x39455080e28bab)))) (q (q (q (w 0x6422245ef8112 0xafc2a3804b02c2 0x137c57b852f0cda 0x9b456440198112) (w 0x180e1f58dd0888b 0x2322243c48700e5 0x181e0f381ed1b72 0x1742304c6790bc5)) (q (w 0x15240c641b98372 0x1b5c25b8b88831b 0x1e3c08484ab095e 0x12ae04485af0a5e) (w 0x12be1a88a4501c5 0x219230fcc991765 0xb62a0802d089e 0x113e42081c51149))) (q (q (w 0x282a2a0ce4f1259 0x24b2317ca290f1e 0x6f4452464b85b2 0x19746ed464d910a) (w 0x19740b44651925a 0x5a645283f3125a 0x4bc4ac8b291525 0x1d5452b87650b6e)) (q (w 0x24b433a841f0eb2 0x53c0b4886307e6 0x221445280dd01aa 0x5ec48c82ff02e6) (w 0xa5c51a41699206 0x16bc1d8880f14ae 0x19744428919114a 0x5ec0a7892d0cea))))) (q (q (q (q (w 0xfe453d817307e2 0x8ec6dd8a348cb7 0xec452b82fb04e6 0x19b4398880f0ca2) (w 0x22944b688cb0b5e 0x19d432e88851232 0x260217dc089125a 0x85464a83711652)) (q (w 0x1344ac86d30db2 0x19b451a85b70212 0xf2438288630c9a 0x131c52b86e30796) (w 0xbfc2d785ab0e62 0x53c4b688cb017a 0x246445280dd01aa 0x25e40b9888502f6))) (q (q (w 0x5ee044865b1206 0x67a1d8c0d5075d 0x252c586808f012a 0x4342db870b1476) (w 0x232c05e83b112b2 0x240c452814f0ade 0x5ee044817b0cb6 0x53c0bd83850359)) (q (w 0x5ee0b9864d114a 0x5ea0b4c3f902d1 0x9bc4a5417b91c2 0x5ec0b4819f94f6) (w 0x5cc32688a5029e 0x26044ce809e82d3 0x8c4431898106e6 0x218c2f1867d1b5a)))) (q (q (q (w 0x5a4205811701ae 0x38e4299409f89fe 0x4b20b9c903013e 0x371a041c0890106) (w 0x1c440a6824b0516 0x76401e80b90166 0x64407480831082 0x12c42a280811962)) (q (w 0x14cc297866d14ae 0x25b446585af0e8e 0x434452824f1232 0x2c2404f8959114a) (w 0x240c0b984ff02d2 0x24b401e8a548107 0x3a40e281c71082 0x36b40c88863049e))) (q (q (w 0x20c0da88a50c9a 0x20e27f81691612 0x19342b989bb12a1 0x260448c858b110a) (w 0x27c4ac88a5021a 0xc3c2c5865c813f 0x4b64c08903125a 0x20e4818083013d)) (q (w 0x241411885b9084d 0x20e27f80830622 0x28ac30d86bf077d 0x20c00285e90cf6) (w 0x240b484ff0b02 0xf3c25286c48107 0x3fc2978e39013f 0x5ce0e3895910c6)))))) (q (q (q (q (q (w 0x107c0bdc58b1109 0xbd445285ad0eae 0xa2e1f8892d1232 0x252c4528cb112e5) (w 0x4b2187c58b1082 0x1be4326814303be 0xc3c051858b1612 0x2463880d102d2)) (q (w 0xc5c19780df000a 0x3464ac828b0106 0x1acc35a846d05dd 0xbd40b485791302) (w 0x344481886301be 0x20c18b832f12b2 0x2292145c3f9025b 0x29ec5058a570b42))) (q (q (w 0x4b41f8892d0516 0x252c4ac80d110c6 0x31c41838488825b 0x5a406f80050012) (w 0x5a4166812c8517 0x37c002800918e2 0x4b6086852e81bf 0xbea177c8a515ce)) (q (w 0xcd418b42fb9962 0xbba06fc08301be 0x29ec1fa89031c9e 0x25641f7892d07ee) (w 0x393c07985a485df 0x24b417784fb059a 0xfdc1f788a514f6 0x5ca177c94b02d2)))) (q (q (q (w 0xfc4145892d01a2 0x2294177894b01be 0xe1404f89f281a3 0x70449683f11206) (w 0x218c0b98e3901fe 0x37e4ac88a51296 0x6240b9c4b30e8d 0x58c04a809f0dbe)) (q (w 0xa2e044866d0a5e 0x5ea183c3c10755 0x24642d78a571bee 0x22944ac810d05de) (w 0xe541c78dc682f7 0xabc250823c861f 0x26bc0ec803d135a 0x29ec0538ae716de))) (q (q (w 0x25b44658009000a 0xfc44968115114a 0x1624039423d8112 0x3841fc84f5047a) (w 0x71c2d482fb01d2 0x240c1f88115125a 0x5a405e80df02f6 0x344452808305de)) (q (w 0x2419582cc81bf 0x38606f84fb02d2 0xdcc4c089ed0321 0x1cdc2bb888506ca) (w 0x295c452886301fa 0x5ee48182ff0b5e 0xbec11ec26f0509 0x2ba4074864d1962))))) (q (q (q (q (w 0x5a405e80e102f6 0x20c17789191296 0x37c27d80d1114a 0x34654d88108107) (w 0x37e2d7878f051d 0x38671c8e190355 0x5a64528ae713d1 0x24b40e383f9033d)) (q (w 0x1b6a0bdc8a507e2 0xc8c11b84d70f52 0xbd4204840d0462 0x35bc3be892d04e2) (w 0x2f2c1b283991b8e 0x25b446582ab0e3e 0x1d9438586e3021a 0x150c71c85b70e0e))) (q (q (w 0x16dc38387b30356 0x29ea0cfc95912ca 0x71c49683f302d2 0x43404180bd033e) (w 0x22940bd890312b2 0x9c61f3895a833f 0xa3e38387b30355 0x21040e282cd8b6e)) (q (w 0xc342e5834085df 0xbbc13885051b8e 0x37bc433888501d2 0x240c0418965033e) (w 0xbbe452895902f6 0x2adc20d80d51b95 0xbbc1018e1b07c6 0x22140ed80e9000a)))) (q (q (q (w 0x25940cf8def10ce 0x25640bd89030106 0x148405642ef914a 0xb7403a81a101aa) (w 0x141416681c51082 0x76c1778395061e 0x37bc433888501d2 0x240c0418965033e)) (q (w 0x356452895902f6 0x240c49681c70599 0x218c0e082cc83b7 0x67c6f781db01aa) (w 0x5ec48188a512b2 0x5ee14780e281ab 0x35606a8083003d 0x1b72000c0890001))) (q (q (w 0x22436f419f8112 0xb360448a4283b7 0x1dea177c0891181 0x22436942fb8112) (w 0xc3e04486d6861b 0x310a188c089188d 0x22437543178112 0xcae0448d708647)) (q (w 0x22aa161c0890585 0x2242ad432f8112 0xdce04487c08683 0x5ba1d8c0891441) (w 0x22419f416f8112 0xf260448642867f 0x1e221e5c089135d 0x22434f43cf8112))))))) (q (q (q (q (q (q (w 0x4e044801287c7 0x622154c0890551 0x2241d941898112 0x3c604480f08767) (w 0xc9a04ec0890139 0x22451e43278112 0x1026044880087ef 0x32207bc08901ed)) (q (w 0x12c07140898112 0x274437d801313e6 0x6ac36a87bd0ede 0x46c032890310c6) (w 0x102c58480f30242 0x20c27c88cb12da 0x4e0e387270a86 0x1960e3828f0e09))) (q (q (w 0x19443185fd0145 0x4c0a78179110a 0x1c9c2a183ef125a 0x4e45283f51206) (w 0x13e40098af30f61 0x162009c01f0106 0x118466d40598012 0x3262a5868a80cb)) (q (w 0x28d2078c1bd01e1 0xe9c14f428f870a 0x6b41d3c6cb070b 0x16a452b876f1496) (w 0xa3c43a44279416 0x544407428f9212 0x12262c58c6888c3 0x12dc1968279047d)))) (q (q (q (w 0x165c447827b0716 0xbba11fc1c7151e 0x2f0453e427b861a 0x19841a8432d8d8e) (w 0x22921a8c36f0c52 0x24641e186d9065e 0xeb2250c8cb12da 0x19b2252c3ab00a2)) (q (w 0x1b6227ac731068e 0xb6c3254505861a 0x15ce2dc87708ab7 0x26622bcc4bb00c5) (w 0x240a2d0c43d0a96 0x179422645e3960a 0xedc29683650a86 0x1136353838b1042))) (q (q (w 0x2504192845d1519 0x1d943d986cb081a 0x2b4c4fc82ac88bb 0x6b404a859c8a5b) (w 0x7363de81cc8b3b 0x26415e86298796 0x59c48446438976 0xc3c089464b924a)) (q (w 0xbbc2a785328227 0x295c275832f0cb7 0x18b4039465d8b5e 0x295c25b859c8cc3) (w 0xb2225bc5af0f5a 0x27ac1e183c5046e 0x29ea164c2ad0f6e 0xf2c2d4459d84de))))) (q (q (q (q (w 0x19de07e85a48ceb 0xce608d80330671 0x224a342c0ef00e5 0x214703468b9bce) (w 0x1b8c2d5469f8382 0x325409583548d57 0xff407b412b85fe 0x106a356c3f1036e)) (q (w 0x11a1cbc2e3072e 0x221c00f46bd89ae 0x1b061f783368d7f 0x212c42f86ad0509) (w 0x212435f8e070306 0xe7c43146bf8d3e 0x381c1f38e150d7e 0x1b621cfc6c10d3e))) (q (q (w 0x974333830d0b86 0x1a7e0f482ff04b6 0x9741a046bf9856 0x1ba41d6880f04b6) (w 0xb0c0fd43ad8b52 0x124429b88648d83 0x1b262dc8bf08a6f 0x4fc366cdf113d1)) (q (w 0x1b5619789e88da7 0x14f2138c271073d 0x343c05680dd0282 0x45c074800d00ea) (w 0x14f4289806481bb 0x5040bf8ca880cb 0xe3c06e8065010e 0x1af44cf40658836)))) (q (q (q (w 0xfcc0b38a7b0d5a 0x7d43b181e51b8e 0x23140ff88b50f2a 0x46c02c80270276) (w 0x106c1c780dd00ca 0x6d41f8839f0306 0xfbc1f3858b04e2 0x19608d878c804f)) (q (w 0x51c06ec58f010d 0x1b5e07681170277 0x1b5c10080590275 0x1961c780ed00ca) (w 0x6dc1fe80f70309 0x349c377818307e2 0x3400581e50ec6 0x1af43b8413b800e))) (q (q (w 0x4ec70281670d5a 0x1c006876303ca 0x34f46628d270016 0x60c1f780650dde) (w 0x9c40da83f1073e 0x9c16c8a7b05ba 0x37040de8cc4804f 0x5040bf807880cb)) (q (w 0x18f40394079810e 0x2a7c05d829108be 0x14e40ff813700de 0x11a037cb530a7a) (w 0x135c27c80c1169e 0xd6c123806e8183 0x5ac060853d022e 0xb7420d861100f2)))))) (q (q (q (q (q (w 0x256c03281b507de 0xd4a037c027073e 0x21b410c832d01e6 0x16a42d5874f15c6) (w 0xfc40db8365007e 0xb7420d83991152 0x1940da83f314f6 0x1bc013839f12b6)) (q (w 0x1e430888a480f3 0xe7c4ad806500de 0x1e6207806f804e 0xaaa060c3e500dd) (w 0x3ac60641378aca 0x3ae066814d048e 0x21c62489610859 0xec1f880eb0a86))) (q (q (w 0x6d466282e307de 0x1e4060806f004e 0x150c066413b873e 0x1ecc72083150866) (w 0xf044b086a7103a 0x33141f7868b0076 0x3040378027036a 0x6dc09d839f00f2)) (q (w 0x30542dd407987e2 0x4ec03c80cd9c4a 0x30466283ef07e6 0x33203cc02702d6) (w 0x19403c83f307de 0x1e603783e5004e 0xa4119800319dd 0x73a014c60d04ae)))) (q (q (q (w 0x21c01486310b72 0xfcc07581370ac6 0x194171803b072a 0xe7c1f881b507ca) (w 0xfbc03c806f004e 0x312404380ea8053 0x304032803b072a 0x1e401482e907de)) (q (w 0xe7c1f881b500de 0xf8420d4029804e 0xe3c0da82e900cb 0x192037c39f0052) (w 0xe7c014838f036a 0x1e61f0802880cb 0x1a9c3f18ac70c8d 0x1e40b587d50c4e))) (q (q (w 0x19341578029037a 0x1e6032802700de 0x228a060c5651795 0x1f5431387e919f2) (w 0x1a9c3f1803f07c2 0xabc03c80c11152 0x19341cf802900ca 0x1b52013c02700de)) (q (w 0x84c10b86d906e6 0xa7c150825d04b6 0x209c41785a91496 0x2ff2014c1c51076) (w 0x83c05e8667063a 0x1b8436c87c7061a 0x1fa410982170762 0xa7c150825d04b6))))) (q (q (q (q (w 0x16a42d58a4b0fe6 0x227c44588931146 0xc7c0db87e50052 0xa43118a7a8053) (w 0x3b41f88a7b07de 0x31a41ef841b055e 0x6d41cf838f004e 0x164007402987e6)) (q (w 0x9c634839f022e 0x158c08d8cdc807f 0x158c232853e80b3 0x150c24b843080cb) (w 0xe5412681470286 0x6d44ee80650086 0x10e01f8027073e 0x10c63480dd0289))) (q (q (w 0xe7c01381b5007e 0xfc02c82d2807f 0x9c634839f036a 0x1e7c0e2883c807f) (w 0x3a021c2e505be 0x1ca005c0070016 0xe54005400f8892 0x6d41f386110836)) (q (w 0x3a4014804318d2 0x9c634839f007e 0xa635387e28017 0xfe013808518d1) (w 0x20bc07b8489003d 0xfc0e2883b104e 0xfbc22783f314f6 0x9c63481830016)))) (q (q (q (w 0x2e1f881b707fa 0x9e05c849b0161 0x2aa201fc587010d 0x1d403980070896) (w 0x2cb4059404380ee 0x2c4fb81b50066 0x392202cc00b1c92 0x3bc02140658016)) (q (w 0xcc19c814b028a 0x164032811b13ee 0x2c5a6800b036a 0x140338b848087) (w 0x1dc0da80330166 0x2c4fb8b4d010e 0x10e0058e490086 0x392202cc00b13ed))) (q (q (w 0x16600580590066 0x11cc24c84950c41 0x9c19c814b0496 0x3bc59685fd00e6) (w 0x392402c811b028a 0x2c4fb8043169a 0x5fc0214027836a 0x10dc5674027804e)) (q (w 0x20415784ad0c92 0x255a021c0b30176 0x2c0403940598016 0x1be3b785a880cf) (w 0x7a03cc5210ef1 0x1b8417d40b180b2 0x120403c8e56819b 0x9c0da861d11b2)))))))) (q (q (q (q (q (q (w 0x1e600589f7169a 0x179c03c86271661 0x1a9c3f18a750b76 0x1940058ddd1caa) (w 0x374005854100b2 0x1940058b4d0072 0x1e608b83ae80cb 0x6da032c0650161)) (q (w 0x3cc08e8365157a 0x154426d88290d6e 0x1fb4214803d0d3a 0x2d34013801f004a) (w 0x6d4724856513ee 0x2c25480590016 0xfe40db402580ca 0x1abc169406594f6))) (q (q (w 0x1645a6801f01d7 0x29ea012c0250016 0xb6c53d4059859e 0x9406e8b4c81df) (w 0x960058e490016 0x37607683d50341 0xfd4076c319077d 0x395c0ba826501ef)) (q (w 0x82403a83d90e2e 0x39240128027036a 0x2c400589f7169a 0x9406e80f680eb) (w 0x2405883dd036a 0x2c7248b4d02ea 0x2c6012826d004a 0xec562824b0159)))) (q (q (q (w 0x45c07480dd001a 0x6d40588e5702e2 0x2d347248025004e 0x2b603a800b13ee) (w 0x1cc006830909e1 0x45c074857d0076 0x395c043855102e2 0x1d4056806d00ee)) (q (w 0x6d47248b4d13ee 0x2e01280270016 0x150c42c882110c5 0xd9400586b713fa) (w 0x9619881a0801b 0xeaa013c2bd0ce9 0x1b642fb825b068a 0xd9c20083cf0122))) (q (q (w 0x1d6525840506d6 0x11a048c3991a2d 0x265a023c66d17c2 0x26ac32e40ad89ae) (w 0x2c635387b31252 0xc5a06ec1db0311 0x2c8444740f7812a 0x58433641178d8a)) (q (w 0x4de309873a823b 0x26d409dc5ff0145 0x50e2d98ada8283 0x24920a2c22314f5) (w 0x258a0b5c64b0332 0x198a0b8c8c30112 0x8643fd835505ea 0x6865cb896882eb))))) (q (q (q (q (w 0x2d9204fc09f0a5d 0xf1436541e58962 0x8060ab87b483ff 0x5ea111c5b91715) (w 0x26cc53d417b82ce 0x28ec1a884c88467 0x1ca123c9a70dc6 0x67c392424b88da)) (q (w 0xffc283424d843e 0x27a2138cd3b04cb 0x1c8c187808f02c6 0x34ec1aa8371043e) (w 0xa462d4874f05fe 0x682167c3931ae5 0x28ec0c78a3b048e 0x68608689d6831f))) (q (q (w 0x1ec2123cc5b1bdd 0x91c29942d98106 0x2404337883e848f 0x20b44538c3e85c7) (w 0x2e7c41d828a8613 0x181c1718309021a 0x57c52b878f15c6 0xb8e50985af0b56)) (q (w 0x624082810b03b5 0x4162998019100e 0x2252184c4c50d89 0x131c1d58403034a) (w 0x1434588431985fe 0x7a40f382a2863b 0xcc62f28672865b 0x2da4082804f11a1)))) (q (q (q (w 0x33dc2d787ad11e2 0x13e26f85ad0fe2 0x33dc027810d0031 0x137c2d687f112a6) (w 0x294412a40198082 0x23c40788870809f 0x43468d88fd115e 0xce65a781970cda)) (q (w 0x342a1a2c5490a65 0x23da1a8c5cb07d2 0x28a0bec10d02fa 0x2244a7435b8ad2) (w 0x14cc2a488d312fa 0xa2638e8288871f 0x1f1a09ec13d16b5 0x25d21cac5b503b6))) (q (q (w 0x3c447d439f911a 0x23f445788f110e2 0x1d1c25181b08763 0x21f41e3852c8363) (w 0x6c4488892512d2 0x295c0d683f90762 0x12d42d78a7b14d2 0xec65a78b4d04de)) (q (w 0x19b419c80f30921 0xce61d88b4d169e 0xce41d8c3f90b39 0xbaa19ccb4d169e) (w 0x342c1a68699040a 0xd3631587491816 0x14bc2a7809504f5 0x164c157865d022e)))))) (q (q (q (q (q (w 0x22cc25c891d0716 0x5845b489ab1226 0x13ac506864b02ce 0x65a13dc5af14ae) (w 0xb4c0cc81350d5e 0x164c32e43d58b1e 0x26ac489891d11e2 0xf521ecc5af141a)) (q (w 0x9ee19c83f904f6 0x12f41efc543108d 0x2af416482c71a36 0x164c17f82ad04f2) (w 0x25a447d82a906de 0x230c4af8911124a 0x18fc2e683f904f6 0x16bc506878f14ae))) (q (q (w 0x200c2d4874f0ede 0xf5213dc2930d4e 0x9ec60c84a902ce 0x153c17d427b8672) (w 0x1f2c1578bf8858f 0x192c489891d0796 0x16bc52b826f0b3e 0x9ec53d8099065a)) (q (w 0x2daa19cc5a91496 0x2c51884a909be 0xce625a8a690672 0x19fc1e1815d0441) (w 0xbec62287230be6 0x76c186830f0fb2 0x1c6a00dc2b70036 0x1ddc0cf847d003a)))) (q (q (q (w 0x6c15183a91a8e 0x57c15b82b10037 0x9bc46383a702c6 0x24944b4859302e6) (w 0xce44af8c191222 0x9ec53d8099065a 0x1e3c506876f1496 0x16bc2d487f114ae)) (q (w 0x88c31f85cd096a 0x5762488196803b 0x49a110c0f3021a 0x5340a3803301b2) (w 0x49e169887881b3 0x253c45d8945067e 0x243446886230ea2 0x741fc8a7b0c56))) (q (q (w 0x253c2b088f684f7 0x1dbc00e82a39242 0xb4a13dc27b0b52 0x15fc1a682a7176a) (w 0x9ec11142a78c56 0x746ee801d1286 0x9ee3508a1a803b 0x247448c82d38976)) (q (w 0x59c1d84339921a 0xf5623d84ce867f 0x41436c81130f06 0xdf41bb837b078a) (w 0x24a4403808d0126 0x29ec013885b1036 0x251445d894f07f2 0xd0c2e6833f1296))))) (q (q (q (q (w 0xb4c4b2410582ce 0xce4082894312d2 0xbe41064105803a 0x1edc1ec8ddb0aee) (w 0x23c425c89190a9e 0x22cc55a890d123a 0xcbc36c43399226 0xf141e1804d058a)) (q (w 0x17b415488d11252 0x241c4c082ff0e62 0xf860b3897511a6 0x2c605885550a65) (w 0xf8448188cb12da 0x12ec3a343e1803a 0x3aa1f0c3e107cb 0x19045a881970a86))) (q (q (w 0x23dc2fa852d040e 0x59c1f0894b129e 0x3ae00e81050672 0x4164a183e512c9) (w 0x3ae0e3801d01d6 0x24841d880b111e5 0x192c4928927116e 0x5ac51840b19212)) (q (w 0x3ac49880b10016 0x37bc108853681d7 0x8842b9817b0d06 0x252c1d889031526) (w 0xbb406a89651232 0x192206ac0eb003a 0x24720bdc4bb08ba 0xb0a19cc94f067e)))) (q (q (q (w 0xf140fd877707aa 0x206c046837706f6 0xfe44038a7b10b6 0x22ec4868a4d11a2) (w 0xce619c83e5128a 0xce46bd827b12d1 0x55c3da8c5a84f7 0x247447884b90442)) (q (w 0x884483433981d6 0xf54547815c87ab 0xce449480f30976 0x7407580d504f6) (w 0x2434110892882bb 0x35413d815d11ee 0x74082801d01d6 0x16fc2e0864481ab))) (q (q (w 0x2c6058893081d7 0x5760e380d581aa 0x276c54c868504a5 0x166a129c4d30b72) (w 0xa740f782590c66 0x89e3788211044e 0x1ecc25d85490629 0x2c518827b8d4e)) (w 0x24c400e892d1242 0xec0d502ba 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1787947744971800582),(3,98967590600839),(5,1761313),(6,9187559540175703318552),(7,1040449725651321031),(9,1080982120619196528),(12,36225803781362843976263949142540419103),(13,25292873608496981637913082182073276780850751952394940067652029668119080445601024987757521132180324362),(14,9150625511933514039327),(15,14631493746),(16,136904701288562),(17,132505849405495),(18,54710497992602620552970380),(19,279804674422274725315143262222),(20,369),(22,127008022519922),(24,69521204589650608743833750),(27,6752269527285920596103),(28,1974305),(31,120411087626393),(32,14362787926),(33,4103791769665216156920305522187614789680365647),(34,16174940336),(35,7969961763792337756186),(36,117659959230487),(39,1117024663346004022),(42,16174653495),(44,7084360469553904730145),(45,9187446939189165613191),(46,126456119214201),(47,9187564034427402395801),(48,32946918298133546993516578),(49,66196436616743308373516302),(50,3624255521),(51,968390482211733654),(52,136905372663886),(55,321),(56,132506319429812),(57,14228750536),(58,4828538746751685027472768763911684393686802450),(60,1035946122064060530),(61,132505178439856),(62,10201489441),(65,131956093378672),(66,106113408442398),(67,119311441690777),(68,2312449737668424247267662166745110),(69,544997684231725112),(72,9187564043225643098265),(78,193132550029904561722414415878),(79,3247018813573319352342),(80,14027432106),(81,1794248),(82,1540278906819895321),(85,4169360520860974448654),(86,116006262300722),(87,968386083359498375),(88,74961444461316533528035359),(90,515041091275998237371667669128),(91,856757880895007686586643243027),(95,465522895143708307142464802077541291606022),(96,136903627546777),(100,3800421135785612533785),(101,1035933477881298977),(102,247613398103517349159771635746),(103,9187564043225642967215),(104,284745856257174233466464870422),(108,4381530376503201160564180564213905),(109,2332724718724998253256490438705158),(110,247614909666638241569009909766),(111,2028466291749552971558727704526862),(112,12987588809460307656816),(113,1288047087694594070),(114,1288047087694561294),(115,8486367065094702358570),(117,202317723639856),(118,465521978768795551508016021619),(119,132503030603822),(120,3689758674745876013085),(123,123615579906890551015989263),(124,1540279456911474758),(128,7084369463005371957271),(130,131956025802784),(136,14508844018487257410486286),(137,212942008510136900825406062598),(139,8892123343588780605472),(142,409845160357314579),(146,9187455941986816770182),(147,13422411804),(148,136352327991360),(149,93695994037013331371630617),(150,391843406298734606),(151,11806208973589243486237),(152,596756922371597863262438375559),(153,136903762043084),(154,16175014092),(155,136902151086194),(156,136903896277207),(157,136904835915995),(158,26296202859673312393682958),(159,34758794277445106609111062),(160,1121523315506872434),(161,1612416774937829446),(162,1121523314097201198),(164,4381495708741934918596408827347078),(169,100949475293838794884833294),(170,986406528108871734),(171,127247965455200005283831830),(172,11437229051170372370439),(173,195611453197918226425913270294),(180,1080925486374404118),(181,65893541556454352937811999),(183,222846737750257574251306500102),(184,4665493985154719288114523450630166),(185,5302231072),(186,7261870192064704909931283600498710),(189,560846487607681651635397153485181340106784),(190,8080493622094966546455),(191,1777873),(192,14697783329),(194,8338914727845095194738),(195,132506655088754),(196,1837523629521952844),(197,14564114486),(198,1585333595127021600),(199,69955653855569445169670854628402978838),(200,14698479773),(201,9150620994039631102016),(203,14362820694),(204,63228026216474),(206,127006882013353),(207,1823976541990764550),(208,93695994163116321102151711),(209,120408737497116),(213,23623041056),(214,1288047087694594062),(215,1288046537603203086),(216,12765556770005957427215),(217,9187446934790850691186),(219,12214255649),(220,57181517660198),(221,1080967826968477808),(223,1044962122311319761),(225,508942495779119121),(228,1117025214175707324),(229,8195009662498524279108251458830375),(230,28991684640),(231,129757540262060),(232,9187559539073642471538),(233,136905372434613),(234,75262753529471965063405583),(235,136905372688498),(237,1841990940500246534),(241,1116998271174115361),(242,596758430023418982762189094944),(247,98967590600871),(248,132500950171782),(249,98416089710726),(250,124804368777350),(251,111234457600773039487164461),(253,14905419600110310195234),(254,72542633523834856305410182),(255,11806208973588706730016),(256,106696226521751309313826838),(259,4464621020428722692128),(261,4169428061659701960721),(262,279804675123332079754148192290),(263,23757373539),(270,1777696),(271,10847144907794660253702),(272,8523233494260357783575),(273,132506655080562),(275,747785605946712925669123694639),(277,1121514518406955189),(279,819750800968704134),(280,136903291977842),(281,52592442513757227524022294),(282,72542633546340755921551407),(286,869238160939540506),(287,20106845318688829157095950734059651103),(288,1612345298024603689),(289,136905574121681),(291,12987624852554869497888),(293,128107668996300),(294,252553672137058329290067755014),(295,136903761952921),(297,5030631862747464349683287845970034),(298,131953609867318),(303,1342097980676988938),(304,1342104577746755594),(306,6368961371981203983421693099384878),(308,371),(309,124259512213643),(311,355810211233259546),(312,52178486666291514608776151920183459862),(317,66528037494863),(318,86441553765684210439544854),(321,1085491767695327406),(322,1581102),(323,130304208887976),(324,421967084667289578646179748031015021772834),(325,2028456385810464504892163100950546),(326,1121528813870252205),(327,58035302232894348728721422),(328,1349351631349145734466019032249844137680060422),(334,11142342363015744405542),(337,96723216239703969441103904),(339,74962293187187616492265587),(340,2028436574538595664740951072702495),(341,136903694557298),(342,11806461178467179749408),(345,1040449172807925874),(351,47834259308566),(353,14942074387581001416719),(355,15053088154683460649032),(356,29233489526839107420737750233111232384594627264528),(357,2271877482961575959455378239143952),(358,1012721393541430119660534218762),(359,75263602079690012673384598),(360,35738154893360),(361,6752053328660316823584),(362,11806425149670160793647),(364,1080984316354281584),(369,569507429509121541911647354911),(374,8855419042361449373723),(375,1747451636638908488),(376,4868293345967713892567445568340104),(377,136903694680169),(381,1837523629186318408),(382,123324084731801904936812594),(385,13651113095329265180691),(386,11289920815357093109778),(387,1414234190802993194),(388,62128313147424),(389,102816485367922),(390,1751918947952836614),(391,1769933346462318598),(392,14942272545964605792262),(393,1342132616232787978),(395,15089702383366206349318),(396,6369152019280504376591205026504719),(397,837768498751094899),(398,19441987904646748472609581715368853510),(401,930967483754975380807849967688),(403,710607808093641104175566921754),(405,411077715827796721407849408258558233034758),(406,166029410197518),(407,14351814606019314769930),(408,1693481561117065304),(411,102264782405665),(413,74962256118053576584200222),(414,13758709899),(415,6751918201978455588895),(416,247605841542286926641138581510),(418,8120885280),(420,2398324453952643661847),(422,614091105789440954305780883571),(424,132503299137650),(427,14564286664),(428,1540279456911376406),(429,136903896277145),(441,14351832620417824284678),(442,11806208973589042167833),(444,292759817054060569),(448,55315034689386229911437448),(449,72845455256526777952116872),(450,91276150149420264703877134),(451,43435675607057),(453,35737886392352),(455,614087776926439478130655879190),(456,16174776437),(458,4206303523861793161222),(459,9187347846800874930321),(463,206724829847640),(465,132505379938449),(467,6491118808599484406086204083363854),(470,247606143921333798935885725702),(471,1035946121862733938),(472,824202164665835546),(473,15053052125886106181711),(475,62129386946608),(476,9150449851753615007760),(477,75264524574524632911257745),(484,34456525915544701768908806),(485,8782530966035846037480816169443342),(486,1121515066552057970),(487,71946493673768975580257750110984880142),(489,247723820377620494),(492,41209840848156351547838317052777717783),(495,6775032974305175844178465715904529),(497,1115125743146102711470055765401584230054576134),(498,7583948832),(502,1116998272919207993),(507,30225543778783187941187601),(515,986406529585971350),(516,3568255355512842314900971159197495528282857478),(517,986406526230118514),(518,1441187618644951072),(520,28790423632),(521,115461405950066),(522,136901546975346),(523,1121523314298642585),(524,16712081601),(526,8523382168581922218098),(527,11584848044704326213661),(528,247606446115881701447854997514),(529,8523382168582190710898),(530,9003029041347177382002),(531,475388622307086762605864542222),(533,69823546729544850863652978),(535,132505849700497),(537,1794261),(538,132505178538172),(541,412439344547089440561368749610893110755334),(544,8892168412026620747834),(545,463919145969901590),(546,132506319282315),(547,12027736550504451858438),(550,34155106238985175625367582),(553,1540278906820018198),(555,891425031574052344718489354278),(556,8080511648040630501465),(557,61146921975065661993044060364001869858),(560,270248416054075421),(561,9187559539076192723097),(564,136903225057464),(565,1121508469750571122),(569,98967926169768),(571,10551749296938616569873),(572,9150670557827942711496),(574,1486237360156401674),(579,14228717645),(582,35738154827808),(583,864753254150823966),(584,127008022642802),(585,15168282794),(590,136905372565582),(591,454633859402235799525011484633345714020370),(592,39880612679051971493057484462653366282),(594,1414163272303001611),(595,19647221536770239666315286),(596,105565598990369),(597,138849496507191171376971297960972481839114),(599,16926990841650492131721238),(602,3408064),(603,2332724719933850299384732802342938),(604,9150449853955188408377),(607,35737819283481),(609,1121513968651141234),(611,517946396431958042),(612,1540279456911474710),(613,72845344589573134576918664),(616,16173735985),(617,127008157302898),(618,132506722042044),(620,1121511768487010418),(626,9187564043223227007144),(627,12470404365078758055954),(628,1022419930287661190),(629,10551947481160811274251),(631,1121522765482598514),(633,100953275899617767240359950),(634,18136064266755552825303066),(635,117112149532786),(636,120410953375858),(638,1017931725836279922),(639,120410684416114),(640,14363025563),(641,8080637785666051260531),(642,247603725516224686323537100806),(647,112443752355270242096021554),(648,1085497266796888209),(650,9187460449436949430387),(651,136353804386393),(652,132505849536688),(653,75264524642103368145567896),(655,16175030489),(657,596758433233301089616807788576),(660,136904365752434),(662,299616248522722925113529073690),(663,17594266599438),(664,19647110820264355939139598),(665,720928),(666,13097638680886774136866),(669,396352505363431456),(672,131954281152545),(678,11326751249810657181730),(681,117657945448526),(683,75264192533143952200892568),(684,7932964726946336424000),(685,797233351043711040),(686,75264635322574959376261330),(688,11807001641209125330976),(691,75263491412736369298186390),(693,614091105273031192835504939157),(696,8892371075658583056529),(698,614090803521092542702476001312),(699,30790016974870),(700,66196436765362096076742670),(701,136349643120670),(712,71946777681972486200700469567958466566),(713,1585333594590093344),(714,12322888959833657434129),(715,66528238829624),(716,8486321985116822626319),(717,129757875617906),(720,31133049944347491539558414),(721,569517102317698549896393785358),(722,355810211233259542),(723,1017933926738837618),(724,432),(725,420),(727,428),(728,424),(730,23757471843),(731,10551929453568162258970),(732,15504007282),(733,15436898419),(738,74962256289190363632361504),(739,614090802119094916422413180960),(740,55009039670789640770813983),(743,614090802119094935663866667040),(745,134155586650226),(746,2312410116030310727779912348074015),(748,16174940329),(749,1121528263040491673),(750,13557538986),(753,8855274924974552252467),(756,842271545871089778),(757,86441553765684210439553055),(759,1002817873374779577945752330262),(762,1116998272918601785),(763,64473683330876377718920003313610309666),(766,118210990121095),(769,8707655931444491165841),(771,1612415116274950179),(772,1121513419297931378),(773,124808731189362),(775,8855486620552029077654),(777,16712114290),(780,75263602214811197378969750),(783,1040449724912812182),(785,9664061455),(788,2028439050418268371095385526231054),(791,7083910055710064762911),(794,112713499254954),(797,824242854582894678),(800,4464621020978478514208),(801,279804674938864631319263182879),(802,1657386792527921200),(803,1657386792527724592),(804,1657386792259289136),(805,8043645209524696244251),(807,103367400792108542871592982),(808,72542633564357355064721440),(810,132506587971699),(813,14315218391734206136352),(814,164713282785576419195440857789105092943895),(816,132507057684680),(820,1693419987324829752),(822,17594266632214),(824,1049465171511795922),(827,2914833287466285522969),(828,136905641074802),(829,124258908258418),(835,986406529451376754),(836,3247018814125625311254),(837,102265050841121),(838,124259512524914),(839,1121511768218574962),(842,9187564030580252598417),(843,396364600662482975),(847,503637012683250568798615480422418822086662),(848,4464621016580431929376),(849,124259244089458),(850,127558852591730),(851,413),(852,931039717331005828323848421448),(853,311),(855,8523377665534265466995),(860,1121523863114915993),(861,986407080079966322),(863,4125794401421121043079227024865435404541706246),(864,2028369720335754596056372753874959),(866,5906235424),(867,544997684231733304),(868,8560329681782390980722),(870,6862450030038944530454),(871,11806740428032691372064),(872,19647258394216945615552526),(873,56219293610941029929926678),(876,14315123789751604543522),(877,2312442300355490579888528234397714),(880,15089887040847405711394),(881,3449143),(883,960678044181140015910979174434),(884,3547451),(887,837768498281513018),(889,14499591230488700059682),(890,1085494517279621265),(891,463901001343385614),(892,75263048690874751508447377),(899,3383583),(903,136351992619123),(906,14647165183078376472610),(908,14353179240691772743718),(909,12322780866295170981919),(911,136903694680178),(912,11031603344631304355874),(915,986407080079450226),(916,86446239720617418101612558),(919,11437526291494759424041),(920,32989308665882),(922,136900808777842),(924,34155991687194967395319822),(926,108208011521560239841525790),(928,1121514518004048022),(929,292764765259038737),(930,3383607),(931,655392),(933,136905036890226),(934,1117022462577901683),(935,3547447),(936,1085497268072161425),(938,3383611),(939,3416379),(941,10551893420373096783894),(943,14206428078128464511811598),(949,864791192133902366),(958,26296202859679909463449626),(962,64473845642157266535594521106070208546),(967,3514703),(970,80273610948638),(972,1049459124130234482),(973,105562780467232),(974,13577312604387052888111),(976,3514711),(979,26297162157928485549760526),(981,124257364779122),(982,3514715),(983,126454038577185),(984,1080944184179867760),(987,544971292731113504),(988,1080969468920078383),(991,1116941091468476446),(996,1121502422503882782),(997,8120827936),(998,132506990485680),(1002,129754990026866),(1005,26391433527334),(1007,409875398806208543),(1008,93698613726890970654892070),(1010,463901001410535438),(1012,15503081502),(1014,15436800213),(1016,3416435),(1017,3449203),(1018,1121520564311597170),(1021,108202661326189092844003375),(1022,8855301932278463569979),(1026,864786790261981206),(1027,50032946708506),(1030,126455515504777),(1031,32989308600346),(1032,11806208973589243494429),(1035,4464621008333423632416),(1036,8855473083357954695207),(1037,508942496047685664),(1038,517946946456313882),(1039,16174882992),(1040,62128313196576),(1041,136904701296754),(1045,23879015370789649801011222),(1063,7084342435913606955041),(1069,508942495779250208),(1074,127006881923186),(1079,1017924578943811722),(1095,66527433523256),(1101,13624369290),(1110,6862891382802493988886),(1116,864771402066083904),(1118,80273610948686),(1119,1585369330999574560),(1123,86446239720557494717898774),(1126,64684246315537051739750414),(1127,36573843430029008950460454),(1128,409860003831472142),(1138,12618550336945597931607),(1139,1121515066619011186),(1165,515041091276016255618669183112),(1169,13872496542763753201751),(1172,409860003831472150),(1175,86743637538542289527496718),(1190,132504910004400),(1192,193522167373856),(1195,14698414113),(1197,869298093518168209),(1198,9150670552327431503987),(1200,16106790942),(1203,8523413684433464967307),(1211,1040455773099180166),(1217,11806425149670160719904),(1218,200118431744044),(1219,1080969473349263407),(1220,1504246261309063238),(1222,120409408667676),(1223,196819561537571),(1226,1666466566462398514),(1227,63779392602162),(1229,409845160357371918),(1232,284752505349182113926925770781),(1233,2941215),(1234,31435871780642546117820438),(1235,3449209),(1237,193519348719648),(1238,55616380669045303061651592),(1241,34155401386880458299793430),(1244,8486484160886587252763),(1246,1819486138248028170),(1247,1697887849535553558),(1248,190229135450194),(1249,119311374590104),(1250,1085492317383893107),(1251,1121515067424546930),(1255,299615645461887276137289482254),(1256,3547423),(1257,11142297321521979711530),(1258,18943791099827918869356493720864964640),(1260,11806425149669892284448),(1261,127558852329586),(1265,65288746528717261354746001),(1266,12618090908207934595091),(1267,124807254859944),(1268,17044175241230),(1269,11437526296992653131814),(1271,10551893420373029634070),(1272,8892375605098747134086),(1274,100953866267447237009530894),(1275,12886081569),(1277,16175136976),(1279,3246987262537337356302),(1280,16175087818),(1281,103914385440826),(1283,12952387614),(1284,16107307089),(1285,3506368),(1286,3514721),(1287,2892097),(1288,7084400954666115129371),(1290,3481935),(1292,8560329705972183736494),(1293,1499182),(1294,8043600154838469697559),(1295,129757876011122),(1297,1531950),(1300,12322785372643577421855),(1301,1098998718152204402),(1302,3800385095994014294027),(1303,3481903),(1304,14362001441),(1306,10551803340134145040398),(1307,26296534905579585715617823),(1309,3449175),(1311,12322934004626561294410),(1312,3383639),(1315,118761685827607),(1317,3547439),(1318,119859250315291),(1320,1117010367546597430),(1323,3514655),(1324,1121530462063755417),(1326,5301854225),(1329,986407080079573106),(1330,9187577553474769576146),(1331,132502694854686),(1333,968391028141899890),(1334,10552379826725038841878),(1336,68311761801783068609339406),(1338,136352327729185),(1339,986406529921056882),(1340,2941271),(1341,1425454),(1343,132505178316830),(1344,950359589014364275),(1346,23878056036510077672480790),(1347,9187577559522083528914),(1348,1116998272918429726),(1349,1035930179346415643),(1351,66526292607008),(1352,75264524664630714949877934),(1353,9150666030035837517881),(1354,3481969),(1356,127008761258150),(1358,1080969475833340078),(1361,7084382987553988771984),(1362,8486484158686758821927),(1363,1117012560395837527),(1365,8120885328),(1366,1121530461996646552),(1369,100059182391311),(1372,1121528814205984976),(1373,13208332681418425950255),(1375,15167873163),(1376,1085497266260017296),(1377,15167774859),(1380,16175087786),(1385,11585073225236054728730),(1390,614090803520912358035517988896),(1393,3449191),(1395,131948911910927),(1397,120410617364619),(1400,132506319282349),(1401,120410617634955),(1402,119311374540934),(1403,517963990832963606),(1408,118211594494102),(1412,120410617782426),(1413,124258371403944),(1414,1080990361923018823),(1415,1035927976699158551),(1419,16926990841650492131688462),(1421,8707773033831969702026),(1425,131954280898624),(1427,15168397517),(1431,9187564043226314375342),(1434,4169450592853186437152),(1435,1080966170586767418),(1436,1035925232752582790),(1437,12617969311018801094687),(1438,1121523315976364201),(1441,1116976274834137118),(1442,7584022607),(1443,94906432633762691772989470),(1444,10551893412126692425745),(1446,12886179873),(1447,981886983817388059),(1448,864776895597092923),(1451,1121530463808970968),(1453,10551929453568162258958),(1454,1121530461929537689),(1455,11437373169657520209951),(1456,12323321301549594304543),(1457,96718234826095207838384153),(1460,8043618185727237677083),(1462,132506654728361),(1465,136354139668508),(1467,1121523315305357481),(1468,11437373171306787553299),(1470,16175136849),(1472,1666466567536140370),(1477,16175087834),(1480,1040450275608019079),(1483,12618090910408166268950),(1484,7084346957107501006992),(1490,1117025214175502509),(1491,1121523315976626377),(1495,1085495067505336465),(1496,869295894964732061),(1499,1121530462130839705),(1502,132506319544525),(1504,118207567044679),(1506,132505581273289),(1509,136903694655641),(1511,4169319970869591924758),(1517,1585352838324944924),(1519,136354006221005),(1525,34155401386890355515187232),(1527,132505111371921),(1528,8560329705972183711912),(1529,129757540073547),(1530,1121523315238314134),(1536,1117020815256895700),(1537,1121523865061171353),(1538,136905372663977),(1541,16174776496),(1543,75263602025646816876478609),(1546,132506654875817),(1547,136905372303390),(1548,119859653066785),(1549,1666430276136091730),(1550,819754099772031030),(1551,1035883992542601231),(1553,12470525977662262501394),(1554,132506654679185),(1555,1121523315305160857),(1557,29922832695026112912244742),(1558,1504264403250921486),(1561,136903694680245),(1568,11142698173774585741350),(1570,117269494144196338226946082),(1572,132504909906065),(1576,131953609809974),(1577,15839371434),(1581,193521630437408),(1587,10551947455322220896270),(1592,98416425255046),(1594,1035946125889290374),(1600,8523413684433464967302),(1606,1098998170074448028),(1610,11437499272096421175334),(1612,128107534688406),(1621,108202698242195238399959087),(1623,102265051004955),(1624,1080966175620202523),(1631,105557411618831),(1633,9187564030578843320350),(1634,98967590600734),(1637,864790096045736000),(1638,61479228978961837655872615892151238690),(1640,819740354534367366),(1645,119861130453138),(1647,15168135341),(1648,15168037037),(1650,1117012564556595289),(1652,16175136944),(1655,435806883542358030672054009992),(1660,13577348635934797389872),(1662,1085494518957547689),(1663,1085466478122246174),(1666,1121528814205984944),(1667,136905036882101),(1669,16376537276),(1674,1121523315976298665),(1675,1121528813870317752),(1677,8043744286519219970071),(1679,9002839832431151603742),(1683,124806650757288),(1691,16711852216),(1693,11437499272096421175318),(1695,98967590600782),(1696,1035927975088218151),(1698,1121528813937164464),(1699,67133518578307852587661242631723483170),(1703,75264524642109965081100456),(1707,963872585039691799),(1712,9150620988537844391975),(1719,11437373169657520111647),(1724,132505849667754),(1725,131956025802833),(1731,4125801216374008824438940949409328858124312610),(1734,4868293345967603203088656224075916),(1736,12322888959833724805134),(1738,65288783413198209518993543),(1743,91284893901607603404111910),(1747,123617129618052973334986786),(1748,12987588791862953426976),(1749,16376242364),(1751,2069053383298060412922936460328966),(1754,13872496536164938293303),(1761,132506654736553),(1763,1080962878159519856),(1766,111829881506892948957519927),(1773,35738154893344),(1774,12885540897),(1782,124807523311784),(1784,102258474082319),(1791,105563317084191),(1792,10201079841),(1793,7084400999203316408384),(1799,9150566947541339070491),(1805,869295894763380881),(1810,1085491767493902508),(1823,1117010367815032890),(1824,119857236893723),(1826,12322934004626561294350),(1828,12886147105),(1830,1035945574924869696),(1834,126456722931745),(1835,864771402066083873)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568132 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3564868a5d105d 0x1e3c0b1815f0035 0x292c196852f0b5e 0x9bc15882b70b52) (w 0x211441d859302e6 0x188c21382bb106a 0x1fc406a83f914f6 0x173435384b50f66)) (q (w 0x6e31f801d0ade 0x28a06ac5191815 0x6c0aec62b0ea2 0x29741dc401b803a) (w 0x6c18ac38b0bea 0x161c3158ac1055e 0x67c396401b803a 0xf7a1dcc25f0673))) (q (q (w 0x16bc36289d10f1e 0x57400e43d58b52 0x1f2c48e401b8036 0x57648c890d0976) (w 0x26450d43df8036 0x5ee3f1817a87c3 0x234c2e683c50d4e 0x283462d44039302)) (q (w 0x100c367840f8eda 0xaf450d44039302 0x32c2201c9810806 0x741d884298b16) (w 0x6c20182d30036 0xf0c6ed42d387be 0x1ba43f88265199a 0x12d415e82c1058a)))) (q (q (q (w 0x260417f82a90b52 0xec64ba88d3120e 0x10a4296858b0ff9 0x17341d8801d1206) (w 0xf7c00d82d307ca 0x31433f830285a7 0xdcc18682fb0cda 0xf143f886d90dc2)) (q (w 0x13042628093011a 0x206c25a837706f6 0x31642d86a1004e 0x107c181c58b10f1) (w 0x2d421d8c2ff0eaa 0x1d9415684038b16 0x29ec1fc88f70762 0x251445d894f018a))) (q (q (w 0x6c00e82d31296 0x9c50d401b87be 0x61c00e42d387c2 0x30b21efc01b0763) (w 0x29c41e584750f22 0x244c6f883e1857a 0x63220fc4bb1166 0x12e40cb82210402)) (q (w 0x29ec1fc841d11e2 0xf7c48c84bb083e 0x6c2dc801d123a 0x8fc1b986e68403) (w 0x200c525839f065a 0x16a408582b70562 0x27c13784270d4e 0x27a11fc5490132))))) (q (q (q (q (w 0x12ec1f0439f8a92 0x2644ba88d31302 0x1076351842a87c3 0x65c2a48821047d) (w 0x173459384d3083a 0xfe453d801d0b72 0x16e41fc8a7b07c2 0x8fe1ef82010036)) (q (w 0xb14047809507c5 0xf86154852f0582 0x5ee3b281ff02f5 0x234c48383e11301) (w 0x65c0be839f12ea 0x741ef823f030a 0x7fe100801b0b72 0x21640ec822704a5))) (q (q (w 0xdf45a88a4b164e 0x28241c5848d0b52 0xaf44a785b90d42 0x744a583f914f6) (w 0x6c0ff83b1121a 0x61410381968403 0xec44a5820111ee 0x6c2dc81ff129e)) (q (w 0x162c147401b803a 0xa943e641ff997e 0x7431580a30c42 0x81e1a281968403) (w 0x740ff820114f5 0x13ec45c41ff8036 0x21c2ac81310a7a 0x11fc2418129040e)))) (q (q (q (w 0x6c498801d03fe 0x2c8c3e589308253 0x1a3200dc01b0252 0x55c3b441298b72) (w 0x2d342c5801c8263 0x12f41ea401b8036 0xf1c27a812e803b 0x4be353876502a2)) (q (w 0x221465883271469 0x12ec465896d03ff 0x392100c09900c6 0x102c0cb42278212) (w 0x79c14e88ca847f 0x14bc07b866c84a7 0xa3e1d4835481ef 0x234c4a786431301))) (q (q (w 0x37c401342a592ea 0xc9e48988b31232 0xe9c19683731889 0x31c04e437d835a) (w 0x6c32a409d8096 0xe9e1fc88f0873f 0x6c2dd83f912b9 0x68c1e384608763)) (q (w 0x2b2412c83a70762 0xe7c00d85bb12ba 0x1be03785608347 0x35415782db0629) (w 0x2e2c4ae81a30686 0x2dca0d1c01b0b76 0x68c0ae431582a2 0xe7e6d488f682bb)))))) (q (q (q (q (q (w 0x59c1b9895f0db1 0xdcc04781ac874f 0x376c1e186d9065e 0x99416082c50212) (w 0xfe448382a907c2 0x25d44a782a514f6 0x295c4c0891d11a6 0x9962d486e90b5e)) (q (w 0x58c0af83750225 0x1694573826f06fa 0x17400883f914f6 0x295c35387650686) (w 0x252c2d48a4b0b5e 0x44e292896d1196 0x8545a481630941 0x129c64a82c9078a))) (q (q (w 0x240c54985e3055a 0x25e412381130b8a 0x1d944a588cb12da 0x16bc52b86a70f66) (w 0x44e00d85ab0dc6 0x12ec4a288bb0189 0xf0c6d740c58d42 0x27ac16082c50212)) (q (w 0xbfc3db83e1055a 0x25244b588c91202 0x16ac37186a70eca 0xf0c2a7820c848f) (w 0x17d43db82ad0c82 0x263c62d894511ee 0x29ec1fc82470bce 0x68c1328113018a)))) (q (q (q (w 0x2b8c35387b30eca 0x31600d815d0b56 0x33e4324827f00c1 0x179c1bb837b07fe) (w 0x302c2ad879a80c3 0xb5c70141138c7e 0x192c0a880d510ea 0x96408983c1101e)) (q (w 0x16ec4ae8ac9174a 0x44e00d80c51212 0x1ecc4968c5b1241 0x314089815d8d4e) (w 0x302c2428b1a818b 0xfdc41784411892 0xfe402e8a7b0006 0x18ac2b0835111e2))) (q (q (w 0x1a9c3b288b31226 0x44c45f82ec8227 0x1a9c3d9891d169e 0x27aa089c01b018a) (w 0xe9408483a7042a 0xab425382790786 0x59c46187b706de 0x16ac37186a70eca)) (q (w 0x29ac2fe84868347 0x33940cb863b05de 0x14cc2a4854f0aaa 0x174001801106e6) (w 0x68c5b4895f1186 0x44c0b3896912c6 0x6aa008c0c50036 0x1a9c3d9805d08b2))))) (q (q (q (q (w 0x44c2b088f08227 0x1a9c3b2891d018a 0x22fc48c41a38036 0x68e35387b30346) (w 0x65a0d5c56102a9 0x44c0d5821592a2 0x44e35387b30eca 0x44a123c10d094d)) (q (w 0x68c18a80c50036 0x2f6c44241138022 0x54435387b30b16 0x4608980110346) (w 0x12ec05581a90d11 0x43411f41138a92 0x37c40d641a381e6 0x9962d78a57047f))) (q (q (w 0x17f464c89f10a7d 0x29ac4a68073010e 0xabc0cb83c110a6 0x1edc2db82ad01fa) (w 0x99453d83f911e2 0x16bc52b86a70eca 0x22fa043c66d01e6 0x99648c86a70f66)) (q (w 0x44062891d010e 0x9bc4a740878036 0x65a13cc3f914f6 0xab608682a5803e) (w 0x9e613c866d120e 0x23c16282c107c5 0x31413c42c18552 0x1f7c4a142798022)))) (q (q (q (w 0x29ec00f819704de 0x164c05f42c987f2 0x10f40478a51100e 0x2c3c47e88af11ee) (w 0x7c0cb8d1b0b6e 0x543d086a70f66 0x19b42d78a57035a 0x9e400d80c50592)) (q (w 0x27ea043c011010e 0x11e205fcb8b0286 0x28a0a1c62b178a 0x85413cc4f91602) (w 0x9bc3d980f3129e 0xfe453d86a70cda 0x8560438011018a 0x298c48c85430d8d))) (q (q (w 0x12e408681970356 0x6c48e891711e2 0x2dca0d5c0f3018a 0x81a164c907025e) (w 0x21c0d582c904f2 0x3cc3538765018a 0x4600882150cda 0x21e27c8a770285)) (q (w 0x3cc13c817d032d 0x81e2bc89808357 0x85653d83f911e5 0x2632058c0110161) (w 0x6aa0a8c90902a2 0x19b41378a7b07f2 0x2c4062801102a2 0x2fa008c0111242))))))) (q (q (q (q (q (q (w 0x71c00840b195c6 0x14746008256817f 0xb9c1c4822513c6 0xe0c1c08ccb006e) (w 0x64c2588b230066 0x3cc0d381b71b22 0x16bc22186970f1e 0x27dc724892b036a)) (q (w 0x248451889310a92 0x6c5a6800b1c9a 0x1352008c011017e 0x12341b283c108d2) (w 0x27ec67482af0716 0xe8a05fc0110bf2 0x3164fd82430d22 0xf2a0a8c69100e5))) (q (q (w 0x12da0c9ca4b065a 0xbb44a588cb12da 0x293402341a79af6 0x2fc6bd81a70976) (w 0x6ae3ef8326808f 0xfe400c84bb034d 0x17346bd81ab14f6 0x87405f8047032e)) (q (w 0xb1420640198e8e 0x69e59b890c808f 0x6ae00f87df032d 0x732112cd7b034e) (w 0x24646f882bd0326 0x6ac4b241939226 0x250c353817a839b 0x7c0cb87df1186)))) (q (q (q (w 0x8940c981cd057a 0x173434d83f914f6 0x4405f80191046 0x11e1b5804682f7) (w 0x2c20c9c095044d 0x10f43a385ab0962 0x65c3ef8917121a 0x2c60bd8655003e)) (q (w 0x11aa0e6c17b0ca9 0x1ca41c682258b1e 0x16bc04c885d14ae 0x65c0b88a7b01fe) (w 0x3fe4a1801f07f2 0x196431686050365 0x47c1d741b38cae 0x5ec0e680fe823f))) (q (q (w 0x286a058c0b10022 0x73619f80ff864e 0x3d41bc83c50d81 0x29ec42c898306ea) (w 0x23443b283f90bb6 0x252c45d86a71252 0x4407f81cd128a 0x1f7c07f40f58162)) (q (w 0x3d605880f5032e 0x2594461895f05a5 0x2c605880f51286 0x6c207ac3a30365) (w 0x23440b385af0f5a 0xf1402685048363 0x2b4c26381030786 0x252c45d88f7008e))))) (q (q (q (q (w 0x59c00a81b1128a 0x1a9c3b2892911a2 0x41432a85a90dd2 0x2c40bd865504ca) (w 0x20bc16d80f4820b 0x3d648684ef003a 0x65c05b80dd0a65 0x26ac275819301ea)) (q (w 0x1ecc52b87a10f5a 0x243447886a70b5e 0x2de48988b31222 0x65c3ef8d1b02e1) (w 0xab449440dd803e 0x2dc06e894311ee 0x44058817b07f6 0x6ac13240b7820a))) (q (q (w 0x346c16084f281bb 0x4242a1878f01e6 0x259436285af07c2 0x257c6bd894311f6) (w 0x2dc13280dd1186 0x18a2058c0b1020a 0x33a44fd82af0962 0x29ec2fc88b31226)) (q (w 0x29ec6f8801107f2 0x28a05bc0ff07f2 0x1adc1ae835f0c3e 0x4ec00880b10272) (w 0x7fa06ec0110162 0x3d64b688cb0b16 0x29ec04c85a502a6 0x65c2d7878f07f2)))) (q (q (q (w 0x37405f80b70162 0x1d9420186ce81bb 0x374082c94b0d4e 0x2de05b80b1017e) (w 0x2c2c23f84d30281 0x3762dc8b3d0fea 0x5c63f683a30089 0x2b2471282811815)) (q (w 0x16ec1fc817b8506 0x6260c485328357 0x10220d8c0b70355 0xac44b6886301f6) (w 0xcb421382bd056e 0x118c04c826f0b4a 0x1d9452583f914f6 0x3fc00886a70b52))) (q (q (w 0x14ba07dc0b70362 0x54e2d7878f02a6 0x42c18b896d0311 0x5cc29781ad02a6) (w 0x622085c5af14ae 0x76c1f2896d02e6 0x27940858095011e 0x2562d787a1087a)) (q (w 0x2544b582d312f1 0x65c2d58ae30c0e 0x2dc0d880ff01f6 0x3fe2dd817a81f7) (w 0x412085c58b195d 0x2c407d890d0356 0x54c07a40fb816e 0x20bc22081b281eb)))))) (q (q (q (q (q (w 0x18c48c84b1097a 0x18e27c868f0af2 0x355c1c6858708d5 0x245c03181970112) (w 0x18e04c856f1166 0x13e43098139150d 0x20ac21b86ba820b 0x11d40798121024a)) (q (w 0x13e42c0840b1612 0xb642c4805a8243 0x484082820102ee 0x13e408f84ef0af2) (w 0x3d202dc0630132 0x18c02d819703ae 0x441fc8a7b0132 0x16e05880fb016e))) (q (q (w 0x13e4309813914c9 0x3ec0eb801080c7 0x10545a840b78162 0x29ec42d881b06ca) (w 0x252c486801107f2 0x16e07d805b016e 0x307205bc5f90189 0x155c1c98d050c72)) (q (w 0x62c6028d17019e 0x10bc02240c58bf2 0x30402f86ee819f 0x12fc1c5885306ca) (w 0xe8c34a807281eb 0x3ee16d8c490866 0x20bc07a82af02e1 0x2434478801d0046)))) (q (q (q (w 0x18ac5938ac08047 0x20ec41382a9055e 0x3d62dd801d105a 0x3ec07a813900d1) (w 0x8e2dd802302f6 0xafc04789ab01b5 0x4345ad81930a8e 0x24344788533087a)) (q (w 0x1ecc48988b3122e 0x23e2d78a570d4e 0x1ffc14585bd0a1d 0x2d7c07b815f06ce) (w 0x295c17f810d0b6e 0x16ac3f986e30b5e 0xb8c16d80ce81b7 0x1a610e8068819f))) (q (q (w 0x23c03480cf02f5 0x2fc2dd8023032e 0x8e00880b100b6 0x2e9c051406984ca) (w 0x1a9c3d9839e817f 0x135c09c855c819f 0x16cc333866b0cfa 0x33c17f80bf01eb)) (q (w 0x16c03485ab0fe6 0x3de00880b10046 0x5c1b381db05f9 0x684253815f03ce) (w 0x16dc025826505fe 0x1fcc067810d16b6 0x16bc2d58a570dc6 0x1a6c2e680f7032e))))) (q (q (q (q (w 0x3de011805b0022 0x1ec4138844b148d 0x1b8c4b680830552 0x316c2d486e90b56) (w 0x32041c6a70f66 0x32542e8836d0bca 0x1b8c0f381ed1192 0x28a07dc5ab15c6)) (q (w 0x9ac59381330106 0x3252041c0110526 0xdcc4b688190bee 0x1b8c2e4826f057a) (w 0x64c2d48a4b0b56 0x29ea08fc5af14ae 0x20e2dd811f0106 0x3ec041812f0605))) (q (q (w 0x2c401180cf00d2 0x1a600880f700b6 0x240447b88af0129 0x79c06d810a8107) (w 0x23c04185b70342 0x295c3718069032e 0x1a6c07b85af0b56 0x8c02d80b10022)) (q (w 0x14cc2a1814080d3 0x20e00880690162 0x5540cb817d0111 0x15bc48088f7115e) (w 0x8e40f3824c8113 0x2561f88822811f 0x16bc52b88c70509 0x3de2d2828481b7)))) (q (q (q (w 0x88c1f9823312c9 0x47e4948aa71286 0x47c71f809f1219 0x25400f8197021a) (w 0x23dc5b4823c812b 0x2561f88095013f 0x16bc52b85eb0509 0x14fc5b08a7a823f)) (q (w 0x28746bd856507e6 0x16bc3c783f1023e 0x49a08fc41901e6 0x250c4a288bb01e2) (w 0x4340cb8bf5023e 0x145206dc0db01e6 0x14f45c8814901a6 0x150c5fa839916ee))) (q (q (w 0x3f4299819710a6 0x243407b80f3021a 0xa42069c09501b6 0x29340af88c3002e) (w 0x24a446383551c1e 0x16bc52b852f0cda 0x36e17f85ab0dc6 0x16bc52b85eb04bd)) (q (w 0x4395881d04ea 0x40c08488d1009a 0x47e0b384c703d2 0x3c41e881f91a8d) (w 0x1d7408f894f128a 0x9d4026832f033e 0x2344263881d03d2 0x1fcc2e683fd02ce)))))))) (q (q (q (q (q (q (q (w 0x42408182ff0b56 0x19fc05586a8823f 0x1f6417d84470a9e 0x9bc0b983170f02) (w 0x164c1f98a7b0132 0x25a4461895f1286 0x36c0868109023e 0x1a9c40187b30b9a)) (q (w 0x196a04ac0d3012a 0x13ac1ec811d061a 0x24342c989ab0326 0x244c459891d1222) (w 0x1ecc52b80d3012a 0x2561f886a70b5e 0x20b204fc3f1013d 0x314425e85f9175e))) (q (q (w 0x2ae1f888f70962 0xee204ac095013d 0x27e0f48275009a 0x58c3c3847d0955) (w 0xcb41378173062e 0x16a452582850132 0x40c086856f0b9a 0x112405140d38212)) (q (w 0x36c01f853e81b7 0x34c42980f301b7 0x3f404a810d032e 0x14fc276800e81a7) (w 0x34c07b400f8a7a 0x96c1618d4681a7 0x16bc52b84c7035a 0x16ac371872f0fe6)))) (q (q (q (w 0xfcc53d810b05fe 0x253c04a85cd0206 0x34c45d890d128a 0x474085866c823b) (w 0x884085c09501a6 0x108a08fc0f7023b 0x1614215412187e2 0x13e42998b090a86)) (q (w 0x53c6578345032e 0x47408f894f0cda 0x14f2085c0950216 0xe642b28a59132a) (w 0x57c0478354823b 0x2162047c2ff1a76 0x43407e8197023a 0x47648682ff01e6))) (q (q (w 0x106c1cb81d51a7d 0x386c0ee83ab0782 0x5c04786230536 0xd540258caf06ca) (w 0x474297866d1a76 0x1ba4069890d05fe 0x16ac2d486e30fe6 0x298a00bc10b0b9a)) (q (w 0x3f40cb88590aca 0x34fa047c0f3021a 0x271c61383991c36 0x22b42a185530c46) (w 0x23c09085330a5e 0x5c1f98a7b01a6 0x21c200bc0950216 0x29ec5598a350b12))))) (q (q (q (q (w 0x295c0c5800f07e6 0x23e07983f10b5e 0x12c425e8bef1059 0x23c0cb804f151e) (w 0x241c47b88f1012a 0x23dc07b801707e2 0x1d1a027c3f1002e 0x5e00b804f0156)) (q (w 0x1b22027c67916b9 0x134a047c5fb19fa 0x1594601409597be 0xa7c107869e8157) (w 0x16a452585ab0fe6 0xa54183841a81a7 0xca433340f7855e 0x1f1c07b80d3041e))) (q (q (w 0x68410b8213062e 0x1fcc374836507a6 0x15dc0d2815f0dc6 0xbfc36985ab0b52) (w 0x6dc08681b50b9a 0x5c0058a3107e2 0xc0433e899681a7 0x10fc1cc816f0d6a)) (q (w 0x28a42a18e3f0a4e 0x1e3c6168053168a 0x6f419b86d30b5e 0x243448c8df10976) (w 0x6dc08680d31166 0x5c0058a3107e2 0x5842a280de8217 0x24346f881a715ee)))) (q (q (q (w 0x42c36989131166 0xfc40db810d01a6 0xa1400b800b1462 0x67c3e381ca81a7) (w 0xeac0af831704b6 0x1fcc17f881d094a 0x79c2d486e90b56 0x6941c2410b842e)) (q (w 0x3de07b810b027e 0xd940d083f314f6 0x15dc3718a4b0dd2 0x4340da85ab0b52) (w 0x6dc17f800b1462 0x42e2e6801707e2 0x20bc17486f50321 0x42c34580d3038a))) (q (q (w 0x24471f411f802e 0x2bdc48840918a86 0xfc40db810d023e 0x42c19b80911462) (w 0x24600b800b01a6 0x1ba452581b501ed 0x4342bb83650b52 0x16ac37181a105fe)) (q (w 0xfc40db800b1462 0x32042388d9481a7 0x2cec21b85170d4a 0xd9433d84d7057e) (w 0x8441aa835305ea 0x2c9c04a80731532 0x16ac3d086e31046 0x6dc08681b50b5e)))))) (q (q (q (q (q (w 0x4a42dc800b1462 0x2561f88091002e 0x11d421b896710dd 0x29346bd8c2d1452) (w 0x29ec0d2816705da 0x1b2433e833081ef 0x253c4ad84250a92 0x216441183e70b1a)) (q (w 0x188c0de81c110f2 0x1e3c07b89e913de 0x1a9c2d7880314ae 0x28c41f881b7021a) (w 0x16e453d80170016 0x2561f980950122 0x5ea047c5b9011d 0xfcc04a80910b72))) (q (q (w 0x38fc2ff8c02812b 0x2c5a281910a86 0x5c04a83370d16 0x3de04a8919121a) (w 0x58424f85451689 0x4342d789e90f1e 0x24346f881a70217 0x6dc48c80f71222)) (q (w 0x244c0058a3107e2 0x29ec00b80951166 0xfcc04885b902f6 0x34c10c81a0802f) (w 0xfc40058a31036e 0xae415a83408123 0x199c28584e6812b 0x13043a340d38cd6)))) (q (q (q (w 0x131c081809e81ef 0x218a04fc015103a 0x1c6c61684370e82 0x5cc18b878708fa) (w 0x42407e811d065a 0x16bc3c780f30352 0x16a452585ab0fe6 0x35041aa411f82c6)) (q (w 0x2b410341218b4a 0x30ac1b48329129e 0x1f9464a825b0476 0x34c10782190dee) (w 0xc5c08f87c70f2e 0x58c0af81a9065a 0x15bc2d48a4b0fe6 0x48408681970212))) (q (q (w 0x29ec2d586e305fe 0x2b61f8801707e6 0x1cbc69f81d5129d 0xc9420d86d905ba) (w 0x32540ef895b06ca 0x2341e0825b065e 0x25146a08859106a 0x6b440e84c71176)) (q (w 0x3f4056826f08ee 0x295c53d83f10242 0xfcc2d586e30b5e 0x2ec2056c2ff002e) (w 0xd940ef87e5055e 0x325441c81a9143a 0x2d3c552820b06aa 0xfc40b389b905da))))) (q (q (q (q (w 0x5c2d586e314f6 0x1e144a7411f85fe 0x3c41e84125928a 0x1afa078c97512d2) (w 0xc9408e80f10e5e 0xa6c1868c950eba 0x42404681e904b6 0x6b440e84c70206)) (q (w 0x2b408f826f0cda 0x295c53d83fd05fe 0x16ac3f986e30b5e 0x2544e940ad87e6) (w 0x25144a580958752 0x169404981211292 0x53c0b181a30a5e 0x16a452585ab0dc6))) (q (q (w 0x65c10e8a6281e3 0x3c433685b701e6 0x2aa078c5af14ae 0xda42e88e0f0bca) (w 0x1f1c1a783a70b6a 0xc5c1d4825b0572 0x346c50e86f70fca 0x2b8c37181a90212)) (q (w 0x5c55289b90b56 0x2ae0b388c307e2 0x14bc1aa80930129 0xbb4552895f0156) (w 0xfc40b381631372 0x16a452585ab0dc6 0x7b41ca4095802e 0x2542db82a48157)))) (q (q (q (w 0x29ec1f880ad01e2 0x5c1f985af14ae 0x2b62aa8308812b 0x33a078c26f11ed) (w 0x3c453d40cf87e2 0x254067411f87e2 0x29ec3558090812b 0x9ec4a4409187e6)) (q (w 0x10a067c97912fa 0x36401e84690336 0x2d142c081910a86 0xe6425d8c2d08ea) (w 0x1ebc5458949107e 0x1f8c0e281b512f2 0x2c2d7878f0d4e 0x6940a7801707e2))) (q (q (w 0x86414786f6807b 0x28c401e80ce8087 0x69402180170016 0x29ec0db8a31021a) (w 0x2c1f985ab0dc6 0xdfa01ec3f1012a 0x1d4c2e882410bce 0x2de417b82c30156)) (q (w 0x22ec6a0835506a6 0xfc41fe81691292 0x27bc2d58ae30dc6 0x23404985af14ae) (w 0xf4067c10d13d2 0x70404883f314f6 0x6dc0058a31002e 0x10a01ec3f1012a))))))) (q (q (q (q (q (q (w 0x2c518810d034a 0x49e048809481b3 0x6944dc80430509 0xf40db8a31021a) (w 0x25400585ab0dc6 0x29ea01ec01707e2 0x49c01e83f3019e 0x6dc0058a31002e)) (q (w 0xf604a81c107e2 0x6a40d186f712c5 0x14242994043829e 0x7ec194899709ce) (w 0x1f9464a825b0476 0x16f410782190dee 0x67c3e3879701a6 0x4240d4832d062e))) (q (q (w 0x57c0b1816705fe 0x292c2d587f30dc6 0x48453d40958b52 0x33c0868094819f) (w 0xbfc53d85ab0dc6 0x16ac3f9811c812b 0x29ec1f8809504de 0x492067c01707e6)) (q (w 0xcbc14d8c95064a 0x7a412e825b035a 0x131c40e8a570dc6 0x9bc17f85af0b56) (w 0xfcc04a80cf14f6 0x25433683f1002e 0x25600b83f307e2 0x9040fd836908ad)))) (q (q (q (w 0x16ac3718ae3069e 0x2ac1d4825b0fa6 0x257c021832f033e 0x68c55288c312c6) (w 0x40c0a7816702c6 0x29ac28840438212 0x18ac311885905d2 0x3cc2d78a57035a)) (q (w 0x9bc086819701fa 0xfc402180cf94f6 0x10e53d863f002e 0x185431182e90ca5) (w 0xfc40c286870f32 0x53c2d2852f149a 0x5c20c838e81a7 0x59c069811d832e))) (q (q (w 0xfcc04a804314f6 0x254021866d007a 0x472021c3f3007a 0x2da40aa819702fa) (w 0xfcc02180ff02ce 0x2561f88017007a 0x2541f98043023d 0x1982048c0910087)) (q (w 0x13c6a285110c0a 0x1aa204ac2e90732 0xc5c3e987971846 0x59c21f843906e6) (w 0x1a5c264894902be 0x20fc04a897d0a92 0x1e8437180d90f5e 0x16bc2d583d31006))))) (q (q (q (q (w 0x28c4086863f0d4e 0x7141f881b70016 0x24400b83f314f6 0x25602181a5007a) (w 0x90420d83c10759 0x2de41a980ab06ca 0x25244a28d4105d2 0x2b8c37183f10c46)) (q (w 0x264049808d0b56 0x28c408681b513d2 0x2541f881b70016 0x5c04883f314f6) (w 0x349a01ec043007a 0xb9416f8ded0faa 0x10e315817b01aa 0x2461a983210791))) (q (q (w 0xd5204ac03d04c9 0x12c10c80930122 0x9cc18889bc8123 0x1bdc3f2891100a2) (w 0x33c0a781a90346 0x22cc08483f314f6 0xfc44788017122e 0xa1204ac095007a)) (q (w 0x19b429786e30122 0x23c400b89170b56 0x25604a83f1007a 0xc1413982b90a99) (w 0x69406386f70fca 0xd541a983210d9a 0x245c45989130432 0x23c40058a31021a)))) (q (q (q (w 0x16ac3718919012a 0xa1400b83f1007a 0xd94501841a818f 0x8642d586e306a6) (w 0x31c1f982e914f6 0x714345810d105e 0x2540da800b1462 0x23c400b891707fa)) (q (w 0x26f204ac03d07e2 0x1f940288273033e 0x40c08481a90dee 0x245c459823f00a3) (w 0x23c400b85af14ae 0x31e142803d07e2 0x14bc067cdf10509 0x3912063c03d018e))) (q (q (w 0x2c518890d019e 0x24642d7878f018e 0xf601e8017122e 0x16ec01e83f302f5) (w 0x39200bc017012a 0x27443a780e30122 0x26c18786ec807b 0x15431581ce8123)) (q (w 0x26e62d8898812b 0x2292063c5af141a 0x5c2dd80c7012a 0x283462d88a4818f) (w 0x5c067c8990b5e 0x37b41c8866681a7 0x34c60a80950b66 0x224c17f85ab0fe6)))))) (q (q (q (q (q (w 0xbba04ac017018e 0x2b4299854f01ee 0x43c0ba82be815b 0x1fec5168b790156) (w 0x16a43a78219087a 0x10a055c5ab15c6 0x1fec152404387e6 0x228c44c817b0b66)) (q (w 0x5c2d58ae30fd2 0x281c1f980d30086 0xfc44488095002e 0x2c3455d4043802e) (w 0x31e3138bf2812b 0x29ea069c293045d 0xb5c53d40d984c6 0x3fe14982ea81ef))) (q (q (w 0x29a08ec29307f5 0xa4c55140a78526 0x4861498bf0823f 0x3202092c293165d) (w 0xa4c6c641278526 0x4be1498d4e8253 0x5ea09cc2931009 0xa4c59c413f8526)) (q (w 0x526149880c8283 0x2e620a9cd1514f5 0x338453d415f8526 0x5a61498a9c82cf) (w 0xbc20b8c29303f9 0xa4c54841778526 0xc6149803082f7 0x29ea0bec2931431)))) (q (q (q (w 0xa4c1a6418596da 0x23e149808e8337 0x28c2062c0c514f5 0x86439e41a18016) (w 0x2c2d58ae3050a 0xe402180171146 0x93c17941a38086 0x22641b288491956)) (q (w 0x6842c38c950256 0x5c45182191126 0x1f2468f81b88257 0x184c29481370b66) (w 0xa1410c812b026f 0x16a43a788a307e2 0x68c02185ab15c6 0x3902095c017114a))) (q (q (w 0x22740d08199010a 0xa1410c8137010b 0x224c452812b07e2 0x68c02180171146) (w 0x1ad2095c1a30832 0x21209bc5ff02a2 0x4ac44987e90302 0x16e2021c0170086)) (q (w 0x2242042c5b31b9a 0x5e00b83f10086 0x10e04581a10f95 0x179c33484111011) (w 0x22944b080428117 0x4454488a31152 0x27da021c343002e 0x158206ac0d501de))))) (q (q (q (q (w 0x10c35387650072 0x5c00888951152 0x2b457187188087 0x632056c5e70b56) (w 0x50a077c54903ca 0x160c04384f90746 0x1fec0208087803e 0x4ae1a185ab15c6)) (q (w 0x17944fd84b11555 0x1d20a1c549111e 0x5c0ae407596f2 0x1ad44ca867082a3) (w 0x239c1e6415d8d6e 0x6040b541a38e6a 0x377422185430346 0x6846ff8b4d021a))) (q (q (w 0x5c44a892b02a2 0x86c04e416b8086 0x70c2db8b5b16be 0x274444989171232) (w 0x27540f385a90e9e 0x27645989131232 0x229429985450419 0xf0c123888b113e)) (q (w 0x2766ed838b013a 0x22920d2c01700d1 0x1a9c3d981a50136 0x18c00f409b82d6) (w 0x1d1c25d865080c7 0x1c7c1b2858b013a 0x5c05885330a86 0x26c0318041019e)))) (q (q (q (w 0x26e0b580430686 0x2761678c0f1989 0x96431383190c8d 0x391423a86250c3a) (w 0x71c44c8961147e 0x12a40d0816b0b76 0x1a9c3f184b50eae 0x39542a085af0f1e)) (q (w 0x93a0b5c0170136 0x68e0d181a78b1e 0x26c7248b4d02d6 0xcaa04dc043002e) (w 0xd545bc81e9021e 0x10820b5c21913a6 0x245c3f289d3009a 0x232466641b19166))) (q (q (w 0x6c417f83c502d6 0x206c023885b064a 0x292c3538765057a 0x16ac3f985a90e9e) (w 0x216c1b284c282d7 0x170c2de86668367 0x1f7407d8714837b 0x9fc24589850362)) (q (w 0x17941db86450b82 0x292c35387e3001a 0x3ee19282bd0b52 0x16fc4b58cab1289) (w 0x216c07d804102d6 0xd0c5b1881b008e 0x2b8c35387650d36 0x57207dc1510b56))))))))) (q (q (q (q (q (q (q (q (w 0x43c186415d8aca 0x5740208b7902d7 0x28b41b2836d10c6 0x178c64a83550bee) (w 0x25e448c88191296 0x54407d88cb12da 0x16a43a78a4b0686 0x248207dc5ab0fe6)) (q (w 0x5c484892b0156 0xf04318874a8157 0x25e20aec81b0366 0x104055815d012a) (w 0x3ec29485b300c6 0x26c2d58ae30686 0x30c19c40958086 0x540f4827504c2))) (q (q (w 0x32541a78353009a 0x5610c87e513a6 0xf1464a83c31b0d 0x5448b88c905fe) (w 0x5c2061c2bd05aa 0x333207dc14d01d2 0x39120a6c3ab04b6 0x24ac4968921197e)) (q (w 0x5762d7878f002e 0x5615e801505a9 0x24343ce80c7147d 0xd540b586d8818f) (w 0xbfc5bc825b037a 0x541b58367018e 0x274c02681e904b2 0xaf42dd82190fca)))) (q (q (q (w 0xdac1b3814c818f 0x25ac17f80c30802 0x1a6c06389171192 0x3252061c1a10086) (w 0x246440c894b00ea 0x57406188cb12da 0x1a9c3f187650686 0x16a4374874f1496)) (q (w 0x16ac3f985af0f1e 0x1d604a81a10136 0x2b8c00b87fb1bb9 0x3802061c1a10b56) (w 0x5c06180cb0346 0x14a42d981a10156 0x25403a80430686 0x8c44940758136))) (q (q (w 0x74a011c0171212 0xeac07b84730782 0x2b240518259103e 0xbfc2dd85a90dd2) (w 0x35403a80430046 0x1d45c58075002e 0x75c03a40238b76 0x16da04ac0230086)) (q (w 0x305c02080b10c96 0xd0c00b801f00aa 0x8c2d489d1012a 0x1d401c804300ea) (w 0xd0c00b811c8047 0x12a2011c0230087 0x25843e54075802e 0x5c011801b1152))))) (q (q (q (q (w 0x8dc0f38288812b 0xe2c64a83c50786 0x6f42d4874f1bb6 0x26e17f85ab0fe6) (w 0xc3c37983c50949 0x1a043f0821f0e46 0x1d3c08781070be2 0x15dc44785970eae)) (q (w 0xbfc00b84b50b52 0x2540d085cd0a92 0x22941a188a90ed6 0x227c44588951126) (w 0x25600b80230036 0x3312055ca0f01dd 0x61415380c387d2 0x2ac2b040c780aa))) (q (q (w 0x101a065c62b0157 0x84412c861f1af2 0x1d143aa89eb0756 0x14b43b280f31c82) (w 0x21a41e3881101a2 0x1dac0658041018e 0xbfc44a83431152 0x31c0a181a0818f)) (q (w 0x224c1a188a90ed6 0x25400b80230036 0x67c02584c6812b 0x1cbc1e781fb0536) (w 0x41c1e283c3192a 0x684168874f021e 0xaf417f85a90aee 0x2254445889f10b6)))) (q (q (q (w 0x22a43b588a51126 0x8c00d8343002e 0x2252025c095002e 0x31e00b80230036) (w 0x8c00d806f1151 0x31e063804b002e 0x351a065c10f02b1 0x5b40c181e30e5e)) (q (w 0x32c000819f0dfa 0xeac25281e904b6 0x19f468583c10e62 0x19ac042866709c6) (w 0x1d3c37487f3037a 0x6842e685a90b56 0x25409f85b305fe 0x6c02580c700ea))) (q (q (w 0x6c3f48023002e 0x2632000c023002e 0x2fc00dc0411342 0x5c48480230686) (w 0x30442a404b8002 0x1df4257804101fa 0x41a1804b0c96 0x12e00b890905fe)) (q (w 0x1d62a188211241 0x332c02583651866 0x400b815302ce 0x3d400d404b8046) (w 0x8c000834304d2 0x6e00b890905fe 0x192c257809f11a1 0x242417f801b124a)))))) (q (q (q (q (q (w 0x1d435a401b802e 0x413486670cfa 0x16cc00b890905fe 0x24b4025801b06ca) (w 0xd0c00b811d112a 0x12e1278bca8037 0x17340d2809b1125 0x5c011811d0036)) (q (w 0x12c42440758686 0x54c59381a5198a 0x4011811d02ce 0x6204ac343002e) (w 0x226200cc023002e 0x331461985431042 0xdb404a8019114a 0x54c0b3807506ca))) (q (q (w 0x5c0008023023a 0x6a00cc01b0686 0x173404d4075834a 0x93c09d86b6812b) (w 0x2541b2836d1092 0x4742c380751126 0xd0c00b80010046 0x144c2ae40958036)) (q (w 0x4cc35780730d22 0x93c09b86b6813f 0x21241b6809a817f 0x32063c5cd0182) (w 0x1734300809b06da 0x364629809e801b 0x31c0068d270c66 0xfa46d5804a801b)))) (q (q (q (w 0x2394613404b8d26 0x2704310409b828a 0x26c693863301b2 0x2d1c05288490096) (w 0x1fdc37487a10f5a 0x10404284df0ff2 0x224c44e82ff001a 0x6c00c809500ea)) (q (w 0x5c0008023023a 0x1a4c121400d8686 0x1540c289fb09ca 0x5c08e800d0bf2) (w 0x3601180010686 0x331200cc2bd0c89 0x2d340258ccb038e 0x10c0a981671c92))) (q (q (w 0x340118001002e 0x18cc06c86028037 0x1fdc3d0809b1a4e 0x1640c08c19010a) (w 0x27dc7248b4d0096 0x8c00080170952 0x6c08e800d0342 0x2eda006c343002e)) (q (w 0x189c22d401b849e 0x12e00b80828087 0x8c00688230001 0x7a412940018686) (w 0x8e2078982801b 0xf043a586271669 0x229444c80238046 0x4cc28d4059912a))))) (q (q (q (q (w 0x18dc6028245017e 0x177c0bd812f02fa 0x41400f40758bf2 0x25627b8608810b) (w 0x216c35387e300c1 0x227c44a88a31036 0x4445288a91116 0x7cc2e94061802e)) (q (w 0x186429e409b83ea 0x29650d8890813f 0x31e00080170022 0x5c47980691121) (w 0x34650d80cb8002 0x224405880830111 0x20e000801711e6 0xa82068c0d11436))) (q (q (w 0xaf422640d593ea 0x16c45288990976 0x32c00b80d102a2 0x1fa402c80608197) (w 0x32c041815100b6 0x192030c01701a2 0x2aaa032c0610002 0x22a403081a112c2)) (q (w 0x213a041c0170022 0x2baa065c1490282 0x193c15f8c1909ae 0x6842d787a1087a) (w 0xc6c199802481a3 0x32c06880f306c6 0x37740da8abf1586 0x39241c68e55169a)))) (q (q (q (w 0x395c2dd8001036e 0x2d3472b806d002e 0x69c0a54025802e 0x6d401281190066) (w 0x5c724838d169a 0x20c0008061036e 0x1be42c78072804b 0x9408a80e90ace)) (q (w 0x39241c68b4d036a 0x403081b7002e 0x3922012c0650106 0xe340128b4d044a) (w 0x1840db80171c92 0x27da012c0830002 0x140a065c061002e 0x30b460c814f08ea))) (q (q (w 0x225465f827d13de 0x5c2548ddd0016 0xd8c2d98c1a81a3 0x96419e40d992ee) (w 0x137c06c82111882 0x159c03981911832 0x1941c6800b036a 0x16ac3f985b1145e)) (q (w 0x40db84170342 0x39240418541004a 0x32c00b8061169a 0x179425d83b681df) (w 0xd8406885e1057a 0x19472b80ef01e6 0x16bc52b85b1142a 0x6dc20b84511bba))))))) (q (q (q (q (q (q (w 0x20c2a080250002 0x2c00b8e490196 0x64460c40d180c2 0x2d3400580d909be) (w 0x6dc08a81a1071a 0x36600b8e490002 0x28409483570c69 0x3641088c4104b2)) (q (w 0x159c0a3807300ee 0x2408a80e9014e 0xe345a681b501a2 0x1fcc2d88a2f00ca) (w 0x40db84170b56 0x32c0418541004a 0x19603080171c92 0xcc1b183810635))) (q (q (w 0x6d4002822d0232 0x940328001036e 0x39241c68b4d0196 0x403081b7002e) (w 0xa1c50f40658106 0x16e40108493167a 0x1cc00081b701ba 0xe340328417009e)) (q (w 0x9400081b71c92 0x32c00b80610106 0x962dd813e8043 0x8400081ab1121) (w 0x65a027c0170022 0x12c41d18a8f14d6 0x2bc2b540618042 0x331401589e3006e)))) (q (q (q (w 0x13c03083830172 0x4641c08cff0996 0x22a4010805d0066 0x400b80111122) (w 0x840cd80c68057 0xfac0614037802e 0x22440158571006e 0x8400080170022)) (q (w 0x5c008802b0fd2 0xabc2bd81168057 0x22545a188a90716 0x5c00880378042) (w 0x4052402b8056 0xac0ec8036809f 0x332015c0170022 0xdec1e285550a9e))) (q (q (w 0x5cc24687bf06ee 0x227c44588a90e86 0x209444c84bd0576 0x5c00888951126) (w 0xb1a015c02b018e 0x164c3e585330966 0xddc1bd82b10dc2 0x282c6ed848d141a)) (q (w 0xf1c44f888b1152 0x4444c8893112a 0x31c0158869002e 0x82008c0170022) (w 0x46008802b8072 0xde00080170429 0x16c05880690111 0xdc02dc001002e))))) (q (q (q (q (w 0x17c018809e806f 0x622018c38d0aca 0x58c0188197059a 0x9bc0b980f313a2) (w 0x32fc01085a50b52 0x22dc493892111e6 0x400b805b1212 0x102a018c011006e)) (q (w 0x3cc0a7864b004a 0x2484010813904de 0x9601b805b002e 0x24ac01285a1032d) (w 0x16c4908cbf10aa 0x9601b8031002e 0x4fc0104031809e 0x4401880850b76))) (q (q (w 0xb8466140318042 0x8460b820914fe 0x13c2ca88250022 0x28540cb88a31132) (w 0x9601280310b62 0x400b8a1b0189 0x14ac0cb40018042 0x4e400e86c50c5e)) (q (w 0x20c400b8921097a 0x400b8021016e 0x940258011004a 0x305c53f828c8003) (w 0x400880250042 0x461d080018056 0x200bc3ef0001 0xc2c000401d9446)))) (q (q (q (w 0x961eb80008043 0x2015c2670001 0x17a4000403184da 0x12e0bc8000806f) (w 0x2027c3bf0001 0x44130405b87ba 0x17e1fa800080bb 0x2030c3bd0001)) (q (w 0xf6c0004065876a 0x20e387800080d3 0x2042cd070001 0x446cf408995e6) (w 0x29626c8000813f 0x5ba057c7ab0001 0x13a400040b18022 0x3164f380008187))) (q (q (w 0x1b6a063ccdf0001 0x2bc400040cb8022 0x34635c8000819b 0x206cc4fd0001) (w 0x4418940dd9456 0x3be008859081d3 0x207ac0110ba9 0x6ec00040f7888a)) (q (w 0x4e0098000820b 0x208aca6d0001 0x44028400181da 0x46008803c80a3) (w 0x258454485490115 0xf645288a31152 0x35bc07781930be9 0x104a045c10d0e9e)))))) (q (q (q (q (q (w 0x39c00e40ed89fe 0x23ca077c5c501cf 0x32fc72688950f4e 0x4340c741178082) (w 0x10449888f30a92 0xa7c4e985988233 0x6b208ec2bd053a 0x24ac479805180a2)) (q (w 0x14ba097c139197e 0x4de65f805180a2 0x282c52b812f0675 0x248a097c5c503d2) (w 0x179c1aa81b90cbe 0x24ac498810d0432 0x1b8c3538803112a 0x5209cc01d0b56))) (q (q (w 0x71c45188a90ed6 0x1d9451786e30272 0x7435385b10b56 0x4da09cc1b70342) (w 0x22dc44a8a0b14ae 0x7400b88f31256 0x47608e801c826f 0xa6c00080bd0655)) (q (w 0x1d94023811d04b2 0x206c42d83250782 0x342d483cb0126 0xaf407585b1145e) (w 0x7409b86a70fc6 0x4dc15e85c911ee 0x1c8404f411d803a 0x274c023809f84ea)))) (q (q (q (w 0x47445188910432 0x16c4517800d0eca 0x3ac40d885b064a 0x1a9c3f18137057a) (w 0x31c662400d803a 0x295c573805081d7 0x240c45288cb1416 0x5c006801d12f2)) (q (w 0x23cc5598026801b 0xbe41b3834e823b 0x4343278ddc826f 0x395450587a10342) (w 0x4ee5a6858b1832 0x401d80d71359 0x9641b280eb009e 0x4ec44a829d002a))) (q (q (w 0x1a9c3b285410b76 0x16ac37185b1145e 0x2d3402d8e4913ee 0x740db8e550432) (w 0x1d32000c017001a 0x16ec564862b00ca 0xabc40f400d8002 0x127405180e70b92)) (q (w 0x1c45c58c1704b2 0x3400e80cd1592 0x3600085bb002e 0x16bc52b832d00a1) (w 0xd4a00ac5b1145e 0x4dc3db8c45065e 0x32fc2fa89451176 0x23404c85ab0dc6))))) (q (q (q (q (w 0x9cc49382ca80a3 0x1f9437b84050476 0x35c04c8ddc81af 0x18fc00b89f70152) (w 0xd5417c81eb06a6 0x68408685ab0dc6 0x340db801d0432 0x5c72a40d78002)) (q (w 0x35e00680d701cf 0x22a400b876b0285 0x93c1dd40eb8342 0x5c4fb8b4d1c92) (w 0x33466280eb00e2 0x400680d70b76 0x7414b80ee8003 0x3409787da801b))) (q (q (w 0x7400a8219002e 0x24ac40b897c801b 0x5c00e800d12f2 0xd4c079860e801b) (w 0x8ac09983650d62 0x1ad2038c693040a 0xd9469b86b30496 0x86403880411ade)) (q (w 0x1a4c00e85ab0dc6 0x21842f280d080e3 0x25e44958b630032 0x214313863100e2) (w 0x1f8c3b28001001a 0x3600b801d0d4e 0x27641b5809f0539 0x86400cc2bd1036)))) (q (q (q (w 0x227c45188a5112a 0xc7c00b800d1116 0x28bc35387650002 0x472006c01d0b62) (w 0x23f44488903002e 0x3600e800d115e 0xa7a038c2190fb5 0x21204fc5b1145e)) (q (w 0x34600680010c56 0x57c33e84cd0a45 0x18ac6058d0b0392 0x25f41b780251592) (w 0x16ec00e892b01a2 0x5c0068001040a 0x964157807081a3 0x3440128ac91816))) (q (q (w 0x3400085bb003a 0xabc559829e81a3 0x945648c0b04b2 0x7406885b1145e) (w 0x3600680010b76 0x6c09c40d18072 0xcd42a0849300fa 0x9406885bb009e)) (q (w 0x600680170002 0x1c42a0813b091d 0x6dc00e800104b2 0x34073801701a2) (w 0x360ba84528003 0x16ec07b889b1401 0x260c13a805c8037 0x1cb400b8cbf1882)))))))) (q (q (q (q (q (w 0x350457388bb0586 0x28bc08181ad011a 0x16c43368a570eca 0x9bc00d85af0d4e) (w 0x6e000814f003a 0x2294066856114cd 0x28bc37181370032 0x1a9c2d885ab0eca)) (q (w 0x5c44a889f1116 0x7400d88a30432 0x53c07840198b76 0x64000801d1122) (w 0x7a412988b68033 0xd241b3832a8037 0x1ee44ec881b008e 0x40c4a289211296))) (q (q (w 0x1d9404c80930cda 0x16a4525801b0d4e 0x1f5c0fb81fa8037 0x14414c87b6808f) (w 0x14604c8921129e 0x2a046658069009d 0x1762b2853d184e 0x299a038c3490541)) (q (w 0x5c44a805500de 0x1d94151406f819e 0x1f607285a50e0e 0x3e2c3851f001d) (w 0x3362e484d11bb5 0x319c43c805b054d 0xa8c4a187650e0e 0x25d466640cf802e)))) (q (q (q (w 0xd9c1a387f311a6 0x16ac15882b706de 0x173406785c9019a 0x3cc0868041001e) (w 0x33600e801700fa 0x9bc43a8a110335 0x33449289211336 0x3cc0868041001e)) (q (w 0x6400b801d00fa 0x19f4291407d80de 0x3363158d0b086a 0x3340128c251a7d) (w 0x188c4a785f50ea2 0x7403e8099197e 0x1540378019002e 0x194050407d8c56))) (q (q (w 0x1a444e2846900e6 0x2dc12180ff023e 0x1d46828ab90bf2 0x7402a862b00fa) (w 0x259202ac019002e 0x5cc2c9865d01b6 0xaf44b6898110c6 0x434038832d0082)) (q (w 0x1ecc52580f301fa 0x1a9c2d4852f0b8e 0x1bc00c801d002e 0xbe436c406580aa) (w 0x1d615c82b51a8e 0x191c33584dd0765 0x27c15080e90696 0x1f14396820f00ea))))) (q (q (w 0x13ac188832f03b6 0x1fcc42a80db124a 0x274407981030212 0x9bc33b87e31496) (w 0x1a9c2d4852f0b56 0x249c45b85cd003a 0x24b4490806f002e 0x5c032893100aa)) (q (w 0x2c8c0c640758032 0x1045ad87070f66 0x5c032893100ea 0x5c028805500de) (w 0x28c01d00de 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,126456052269171),(3,98967590600839),(5,1761313),(6,59489890163013391590610494728813535254),(7,1085494518487900310),(8,1072090532207275337998464704534),(9,131955824672880),(10,3800277003004344000526),(11,193),(12,126456051949600),(13,594269249325677569036769247247),(14,46),(15,14631493746),(16,12148170866),(17,75259838637609664867852320),(18,1548469),(19,279804674422274725315143262222),(20,369),(21,1417387),(22,127008022519922),(24,1400971),(27,98415552807026),(28,1974305),(30,74962256289195869042565150),(31,120411087626393),(32,14362787926),(33,61149295034321960945753504327458455586),(34,16174940336),(35,67133478011012160742839832920686133282),(36,117659959230487),(37,14698127515),(39,103366039781530),(40,1116992770863980576),(42,1085467573472387104),(44,75264487572919850482532382),(45,1548445),(46,2776757233850994588289534522440902481315520576),(47,183),(48,1400987),(49,136904634458226),(51,968390482211733654),(52,1548461),(55,3691249694),(56,747735430802296470493995393038),(57,14228750536),(60,1035946122064060530),(61,132505178439856),(65,16644415603),(66,16712040629),(67,1117025214175830130),(68,14698561675),(69,589416584438427735152052024296547075489823),(71,8892371085555059802159),(72,193128923104871765245213884422),(74,1121513417150193778),(77,1098958582689349746),(78,5050854833395951128523527764975646),(81,1794248),(82,136903292002418),(83,78624343506991),(85,596758430023414470365864714272),(86,36574212409954727765524512),(87,15168086130),(88,27202085446041802861789190),(90,515041091275998237371667669128),(91,136905372786833),(95,1121523314499977369),(96,136903627546777),(97,124805107114118),(98,15235260584),(99,1851565),(100,3800421135785612533785),(101,282280554021248159845097685010),(105,819747502366441519),(106,6775072593529606585026371066912782),(108,124259243548786),(110,134155116634226),(111,2028466291749552971558727704526862),(112,12987588809460307656816),(113,1288047087694594070),(114,1288047087694561294),(118,986392234189545586),(122,282276625491972282262648782879),(124,1540279456911474758),(125,2676383459693898768300908138203968413912580143),(128,7084369463005371957271),(130,131954080284784),(133,153824247044126196614425510474494964391950),(136,14508844018487257410486286),(137,299615644871555431480852471835),(138,1288072926284996630),(139,569517102686993733635365265440),(140,8539508527291192037350172197912607),(144,8560329705972183662639),(146,9187564043226314375215),(147,8523413684433464639535),(148,4868293345967529362060919318872111),(149,5030634338321990767846046011154479),(150,391843406298734606),(152,97024819964834275916177430),(154,16175014092),(158,26296202859673312393682958),(170,986406528108871734),(171,127247965455200005283831830),(173,195611453197918226425913270294),(180,1080969475833339951),(187,4868293345967713888056697907380271),(190,8560329705972183736367),(191,1777873),(195,132506655088754),(197,14564114486),(204,63228026216474),(206,127006882013353),(207,1823976541990764550),(208,704545),(209,136899735003250),(214,1288047087694594062),(215,1288046537603203086),(219,12214255649),(223,1044962122311319761),(232,9187559539073642471538),(237,1841990940500246534),(247,98967590600871),(248,132500950171782),(250,124804368777350),(253,14905419600110310195234),(263,23757373539),(273,132506655080562),(280,136903291977842),(282,72542633546340755921551407),(289,136905574121681),(295,136903761952921),(298,131953609867318),(311,355810211233259546),(341,136903694557298),(345,1040449172807925874),(351,47834259308566),(353,14942074387581001416719),(398,19441987904646748472609581715368853510),(401,930967483754975380807849967688),(428,1540279456911376406),(429,136903896277145),(451,43435675607057),(473,15053052125886106181711),(475,62129386946608),(485,8782530966035846037480816169443342),(486,1121515066552057970),(502,1116998272919207993),(517,986406526230118514),(541,412439344547089440561368749610893110755334),(569,98967926169768),(584,127008022642802),(636,120410953375858),(640,14363025563),(641,8080637785666051260531),(648,1085497266796888209),(651,136353804386393),(660,136904365752434),(663,17594266599438),(664,19647110820264355939139598),(665,720928),(666,13097638680886774136866),(669,396352505363431456),(672,131954281152545),(698,614090803521092542702476001312),(700,66196436765362096076742670),(717,129757875617906),(721,569517102317698549896393785358),(722,355810211233259542),(723,1017933926738837618),(724,432),(725,420),(727,428),(730,23757471843),(732,15504007282),(738,74962256289190363632361504),(740,55009039670789640770813983),(743,614090802119094935663866667040),(748,16174940329),(750,13557538986),(759,1002817873374779577945752330262),(762,1116998272918601785),(773,124808731189362),(777,16712114290),(785,9664061455),(791,7083910055710064762911),(804,1657386792259289136),(820,1693419987324829752),(822,17594266632214),(827,2914833287466285522969),(835,986406529451376754),(836,3247018814125625311254),(838,124259512524914),(850,127558852591730),(851,413),(872,19647258394216945615552526),(881,3449143),(899,3383583),(911,136903694680178),(915,986407080079450226),(924,34155991687194967395319822),(933,136905036890226),(941,10551893420373096783894),(943,14206428078128464511811598),(967,3514703),(970,80273610948638),(976,3514711),(1012,15503081502),(1017,3449203),(1036,8855473083357954695207),(1037,508942496047685664),(1040,62128313196576),(1041,136904701296754),(1069,508942495779250208),(1074,127006881923186),(1118,80273610948686),(1126,64684246315537051739750414),(1127,36573843430029008950460454),(1139,1121515066619011186),(1165,515041091276016255618669183112),(1169,13872496542763753201751),(1175,86743637538542289527496718),(1192,193522167373856),(1195,14698414113),(1200,16106790942),(1219,1080969473349263407),(1220,1504246261309063238),(1233,2941215),(1234,31435871780642546117820438),(1235,3449209),(1241,34155401386880458299793430),(1247,1697887849535553558),(1249,119311374590104),(1255,299615645461887276137289482254),(1256,3547423),(1257,11142297321521979711530),(1260,11806425149669892284448),(1261,127558852329586),(1268,17044175241230),(1275,12886081569),(1279,3246987262537337356302),(1307,26296534905579585715617823),(1309,3449175),(1312,3383639),(1317,3547439),(1320,1117010367546597430),(1329,986407080079573106),(1338,136352327729185),(1340,2941271),(1344,950359589014364275),(1346,23878056036510077672480790),(1348,1116998272918429726),(1353,9150666030035837517881),(1354,3481969),(1356,127008761258150),(1365,8120885328),(1366,1121530461996646552),(1369,100059182391311),(1373,13208332681418425950255),(1390,614090803520912358035517988896),(1395,131948911910927),(1402,119311374540934),(1403,517963990832963606),(1414,1080990361923018823),(1419,16926990841650492131688462),(1425,131954280898624),(1437,12617969311018801094687),(1446,12886179873),(1451,1121530463808970968),(1453,10551929453568162258958),(1470,16175136849),(1472,1666466567536140370),(1477,16175087834),(1483,12618090910408166268950),(1502,132506319544525),(1504,118207567044679),(1511,4169319970869591924758),(1525,34155401386890355515187232),(1538,136905372663977),(1548,119859653066785),(1550,819754099772031030),(1551,1035883992542601231),(1555,1121523315305160857),(1558,1504264403250921486),(1576,131953609809974),(1592,98416425255046),(1594,1035946125889290374),(1606,1098998170074448028),(1631,105557411618831),(1637,864790096045736000),(1640,819740354534367366),(1645,119861130453138),(1655,435806883542358030672054009992),(1660,13577348635934797389872),(1666,1121528814205984944),(1683,124806650757288),(1696,1035927975088218151),(1712,9150620988537844391975),(1724,132505849667754),(1747,123617129618052973334986786),(1754,13872496536164938293303),(1761,132506654736553),(1763,1080962878159519856),(1774,12885540897),(1828,12886147105),(1830,1035945574924869696),(1834,126456722931745)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568132 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x4146e3802b009d 0x304613853d1502 0xaf40a788630aca 0x3cc07e8071035a) (w 0x16a42978a4b13a2 0x6400e805500de 0x4b4020406580a2 0x332a032c06f00ca)) (q (w 0x304613805d0056 0x3cc0a788550aca 0x5c297826f0cee 0x4345e7402b803a) (w 0x2484496802b0082 0x1bc00c801700ca 0xae028801d00aa 0x17bc05f85871285))) (q (q (w 0xdb41b3804710b2 0x27440d4836506d6 0x6c42d881b0fc6 0x5c2e686a70b52) (w 0x26445d89450d36 0xac65f8ae7003a 0x5c00e805500a2 0x9a00dc06f0032)) (q (w 0x5c47988fd115e 0x11d41c3402b803a 0x214239882d0c42 0x18ac68280b7180a) (w 0x23dc559802b1206 0x6c448818b003a 0x9c00e402b8032 0x23cc47e88af1206)))) (q (q (q (w 0x169400e4027802e 0x18bc2eb8b7c808f 0x14fc00784371716 0x5c00e804701e6) (w 0x1ec0128c1c801f 0x102022cdc3008a 0xf2c3de890712a2 0x20c0078045055e)) (q (w 0x7447b8ab3004e 0x23f445788910316 0xac00c801711e6 0x185c027400f8036) (w 0x4945c08b568033 0x6e26f8b970a86 0x208431780f31781 0x3a013c4bb0b4a))) (q (q (w 0x2f4058400f80be 0x11d4029843f0a06 0x60c25d8c2d0c5e 0x22dc0d0800b169a) (w 0x16bc3c7814f0ade 0x684086801d13d2 0xecc06f402b801e 0x1f1410786650a1a)) (q (w 0xafc21f819f03b6 0x2bdc0b081650fe6 0x24944f485ab09be 0x32fc45b89270056) (w 0x684086801d1242 0x5c2a081c7001e 0xae2e6800f036e 0x3a022c00b0231))))) (q (q (q (q (w 0x14600b804792ae 0x1fcc2d787a10035 0x16ac02281a10b56 0x684086801d1832) (w 0x3c0db802b00a2 0x6e00781c7002e 0x71c0868cbf13d1 0x7400781a1036e)) (q (w 0x5c00d8001029e 0x186c027401b80be 0x5dc0ce8d268057 0xc72022c0b902fa) (w 0x3e44c484550602 0x10dc22886650cd6 0x34c09085e10b66 0x16bc3d0878f09be))) (q (q (w 0x3ea028c5ab0fe6 0x4a405c8af500da 0x2c0da801d008a 0x199433e824280a7) (w 0x137c00581bf0b66 0x16ac3f9801b113a 0x14a02ac00f0342 0x814101839b0076)) (q (w 0x227c445800b00a2 0x22747248b4d13ee 0x35404b80550102 0x16bc3c785a91496) (w 0xaf40d083b70bca 0x6dc44c8961008e 0x2254007801d114a 0xbc04e400b8036)))) (q (q (q (w 0x5dc03b8045049e 0xcc05c80b302d2 0x27dc0da80550016 0x3540408e49169a) (w 0x16bc3c785a91496 0x3c02383b70bca 0x225445282bd12c2 0x2e00e801b1132)) (q (w 0x6840058aab1151 0x17c00d8961001e 0x12c0cc889c8017 0x2017c1a1029e) (w 0x3c5a6802f00be 0x3a000c00b0036 0x600b80010072 0x404591854b0d11))) (q (q (w 0x2e2928e4d10aa 0x120c30585dd009d 0x3740fa80310112 0x15b42378cee801f) (w 0x1a406283cd03a2 0x6e3098c8d004a 0x6c02d80190d85 0x26c01b80a7012a)) (q (w 0x3c4118063003a 0x6600086130a52 0x5fc05a80570175 0xe740e882ab04a2) (w 0x2466d80a5155a 0x3c41180630032 0x2600086130a52 0x2c5c46680231205)))))) (q (q (q (q (q (w 0xbd401b806b0102 0xd9430a8617009e 0x16c55686c3032a 0x7402c861303c2) (w 0x10400580490a52 0x441180631c92 0xd9455640098012 0x188c4c38531001f)) (q (w 0x7472480590c26 0x3c4ec40198002 0x1c1c3b287b301c2 0x240a780c301c6) (w 0x14a400e80590c26 0x3924020800b0032 0x441180630092 0x1604305804e8013))) (q (q (w 0x184c36186150c2e 0x744233891a801f 0x16c06283cd00fe 0xd4007802500d2) (w 0xc00085870146 0x168c06488508007 0x150c11a8099162e 0x2ab41b2839d0556)) (q (w 0x12400e80590c26 0xbd40528e490082 0x208c03180010462 0x53c336400f8002) (w 0x140078cdb0006 0x12400580190012 0x208c29480630082 0x400e8e4900b2)))) (q (q (q (w 0x185c280804e8007 0xe743618021014a 0x184c38f82ab018a 0x270c09a40058a52) (w 0x208c03180050006 0xaa001c00100be 0x48c63880d901da 0x13e4343840b0112)) (q (w 0x17142ba40058002 0x124406c81228013 0x400f400b8b72 0x22002c005001f) (w 0x740028009805a 0x4724800307da 0x31d427c800e800b 0x14000800b19a2))) (q (q (w 0xc1f680010012 0x392002c01d1c92 0x1e8c4e8808b1566 0x49c108843706b2) (w 0x742dc87e90566 0x4f2004c0410002 0x229457389031032 0xfb42ba8add17d6)) (q (w 0x19a44a7400f9c92 0x29044e888030eb6 0x179421b83590f46 0x1c11489db10ca) (w 0x1fa400480af018e 0x12428b800f0b72 0x400e80050082 0x16724800307da))))) (q (q (q (q (w 0x2a003c001010d 0x2e0008007005a 0x3e00081870445 0x1400585170a65) (w 0xe02f80031c92 0xc9454a80430b35 0x1c340f3825904ea 0x1d6c54281110da2)) (q (w 0xaf42e680010132 0x55c3854005803a 0x23cc4908931022a 0x240a005c0010fd2) (w 0x1c2c15e898102ae 0x7404c875b0a62 0x4c44ec40198002 0x644a588f7129e))) (q (q (w 0x43f4801d0016 0x19c0308d788017 0x22a200cc4f90816 0x6e31588910156) (w 0x742978011183d 0xa00fc5a90002 0x17c4114003802e 0x22401b40218002)) (q (w 0x16e427c85a7005a 0x1449840238002 0x2454985f50a92 0x10400087e90016) (w 0x314408989fe800b 0x29444818ab311ee 0x10dc002810d120e 0x7bc12482290d4a)))) (q (q (q (w 0x31c05780a31532 0x42dc87e9003a 0x1ca002c0230082 0x1a3400e8bbd011e) (w 0x8400280010b72 0x18cc3a5400580be 0x239c15583cd018a 0xd6c004c0030002)) (q (w 0x8600180010a52 0x3cc3ca8bcf1179 0x14c404c8d408047 0x268c55d4025946e) (w 0x2b9c586897916b6 0x135c2bc402b914a 0x7465f8921022e 0x9cc1b38534805b))) (q (q (w 0x1d7c542815b0b6a 0xac0868b5b125e 0x232c4a5881912da 0x4452892d15ce) (w 0x1b8c006402b803a 0x4438587a30fa2 0x24844958e4d16b6 0x434000801d197e)) (q (w 0x4602f8020801b 0x7453187270045 0xfc00084f90112 0xc000801300f2) (w 0x35845424021800a 0xaf401285f506de 0x10400e810d005a 0x84020802b007a))))))) (q (q (q (q (q (w 0x102010c011000a 0x2acc15e8c51139e 0x241c48188f71202 0x7401088f302aa) (w 0x8600880050002 0x1c9c08d855f0031 0x13e403c808903e2 0x7a00cc0030002)) (q (w 0x8400c8041021a 0x2a2400d401f800a 0x64020801f112a 0x1600280110042) (w 0xabc15d85111059 0x18ac2c185c9003a 0x224447988f7003a 0x1602f8021000a))) (q (q (w 0x14ea008c0011045 0x74015800d057a 0x1d2c1e082550082 0x1594127863100b2) (w 0x7429480090a86 0x3600880030002 0x26ca008c0270039 0x44020810d0a92)) (q (w 0x43f4801d1242 0x34496893111e6 0x2a4c086800a8023 0x173c009400b9206) (w 0x7200cc001003a 0x34008801f8b9e 0x4400c80410016 0x2e00087e9001a)))) (q (q (q (w 0x24c449582190159 0x74000892711e6 0x7a005c00d0016 0x102005c00b001a) (w 0x4c4818a9301ea 0x7400088a5125a 0x2e02f800d0016 0x24062817f0bb1)) (q (w 0x18ac00085290e96 0x3600082228013 0x24ac4798cbf0029 0x74002800b001a) (w 0x25f4095894e8023 0x16cc000801d120e 0x4e00680091716 0x56315836f0155))) (q (q (w 0x4c00a8a510a65 0x2400680070082 0x4600580050022 0x2a2400d80070081) (w 0x240068011112a 0x1602f800b000a 0xe00180010345 0x3062003c9570009)) (q (w 0x32fc2a080070216 0x740078ddd1646 0x249c45b80050342 0x2e4df86688013) (w 0x32c4e88161035d 0x16d42e889a50fa2 0xda41b88da70f8e 0xc8c2858b3a801b))))) (q (q (q (w 0x1ccc4d38a3b1246 0x1ce415084c50982 0x2c000800d056a 0x152400e82190bce) (w 0x29e459d400d821a 0xb0c2da84e10ba2 0x46d381fb0f8e 0x864005836906e2)) (q (w 0x274a007c10d003a 0x192413b848b0876 0x3c15a802919f2 0x179c0068093011a) (w 0x306400e8549021a 0x249c0048e55000e 0xc53a81a1116e 0x145a680390a82))) (q (q (w 0x1e00281b7038e 0xa844e9804d0121 0x43c083843d1496 0x36d400588cf1016) (w 0xaf42a482190bce 0x22543f488a31512 0xe42a080071116 0x2d3400e800314ea)) (q (w 0x6dc4fb80a90002 0x5c02f80050342 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H4 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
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
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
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
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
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
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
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
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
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
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h48 h55 h59 h61 h79 h95 h97 h103 h110 h112 h117 h125 h126
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u46 := (R u110 Z2329 110)
  have u53 := (R u117 Z2700 117)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568132 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3854,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z903 82),Z1618,Z2682⟩,⟨⟨Z300,Z3954,Z300,Z300⟩,(R u82 Z1103 82),(R u117 Z1888 117),Z2969⟩,⟨⟨Z522,Z4044,Z522,Z522⟩,Z1251,(R Z2112 u97 97),Z3452⟩,⟨⟨(R Z670 u79 79),Z4163,(R Z670 u79 79),(R Z670 u79 79)⟩,Z1423,(R (R Z2328 u111 111) u125 125),Z3651⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3895,(R u65 Z116 65),(R u65 Z116 65)⟩,Z941,(R u34 (R u1 Z1668 1) 34),(R (R (R u117 Z2750 117) u119 119) u125 125)⟩,⟨⟨Z332,(R Z3974 u79 79),Z332,Z332⟩,(R (R Z1154 u31 31) u55 55),Z1959,Z3091⟩,⟨⟨Z558,(R Z4067 u103 103),Z558,Z558⟩,(R u18 Z1290 18),(R u110 (R u98 Z2161 98) 110),Z3498⟩,⟨Z718,Z1447,(R u63 Z2399 63),Z3722⟩⟩,⟨⟨⟨Z187,Z3914,Z187,Z187⟩,(R u18 Z985 18),Z1765,Z2878⟩,⟨⟨(R u1 Z417 1),Z3996,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1197,(R u48 Z2025 48),(R u126 (R u110 Z3223 110) 126)⟩,⟨⟨Z611,(R Z4103 u103 103),Z611,Z611⟩,Z1337,(R (R Z2222 u111 111) u123 123),Z3559⟩,⟨(R u48 Z784 48),Z1500,(R u34 (R u18 Z2560 18) 34),Z3769⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3934,(R u65 Z232 65),(R u65 Z232 65)⟩,(R Z1048 u53 53),(R u98 Z1827 98),Z2922⟩,⟨⟨Z455,Z4023,Z455,Z455⟩,Z1224,Z2077,Z3328⟩,⟨⟨Z631,Z4126,Z631,Z631⟩,(R u95 Z1384 95),Z2257,Z3603⟩,⟨(R (R Z826 u79 79) u112 112),(R u126 Z1539 126),(R (R Z2645 u119 119) u123 123),Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3863,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z910 82),(R Z1629 u31 31),Z2692⟩,⟨⟨Z309,Z3959,Z309,Z309⟩,(R u82 Z1113 82),(R u34 Z1906 34),Z2994⟩,⟨⟨Z529,Z4050,Z529,Z529⟩,Z1267,(R u34 Z2119 34),Z3462⟩,⟨(R Z694 u46 46),Z1428,(R u110 Z2364 110),Z3680⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3899,(R u65 Z126 65),(R u65 Z126 65)⟩,Z953,(R u98 Z1735 98),(R (R Z2778 u53 53) u62 62)⟩,⟨⟨Z353,(R Z3979 u79 79),Z353,Z353⟩,(R u95 Z1163 95),(R Z1979 u55 55),(R Z3096 u59 59)⟩,⟨⟨Z565,Z4072,Z565,Z565⟩,(R u18 Z1303 18),Z2174,Z3517⟩,⟨Z735,Z1464,(R u48 (R Z2456 u46 46) 48),Z3735⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z3919 u79 79),(R u1 Z195 1),(R u1 Z195 1)⟩,(R u82 Z1000 82),Z1780,(R Z2884 u55 55)⟩,⟨⟨(R u1 Z424 1),Z4005,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1205,(R u48 Z2031 48),(R u63 (R u48 Z3270 48) 63)⟩,⟨⟨Z615,(R Z4108 u103 103),Z615,Z615⟩,Z1349,(R u48 Z2229 48),Z3575⟩,⟨(R u48 Z790 48),Z1506,(R u98 (R u82 Z2586 82) 98),Z3784⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z3940 u79 79),(R u65 Z239 65),(R u65 Z239 65)⟩,(R u117 Z1059 117),(R u98 Z1837 98),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z486,Z4028,Z486,Z486⟩,Z1228,Z2088,Z3339⟩,⟨⟨Z637,Z4131,Z637,Z637⟩,Z1398,Z2269,Z3616⟩,⟨(R u18 (R u1 Z836 1) 18),(R u126 Z1545 126),Z2653,Z3830⟩⟩⟩,⟨⟨⟨⟨Z88,Z3875,Z88,Z88⟩,Z917,(R u95 Z1634 95),Z2697⟩,⟨⟨Z316,(R Z3964 u79 79),Z316,Z316⟩,Z1126,(R u110 (R u98 Z1936 98) 110),(R u126 Z3003 126)⟩,⟨⟨Z534,Z4055,Z534,Z534⟩,Z1277,(R u98 Z2145 98),Z3467⟩,⟨(R u110 Z704 110),Z1433,(R (R u110 Z2377 110) u112 112),Z3688⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3903,(R u65 Z130 65),(R u65 Z130 65)⟩,Z966,(R u98 Z1740 98),(R u126 (R u117 Z2787 117) 126)⟩,⟨⟨Z400,Z3984,Z400,Z400⟩,Z1184,Z2011,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z593,Z4077,Z593,Z593⟩,(R u82 Z1319 82),(R Z2195 u59 59),Z3536⟩,⟨(R Z749 u31 31),(R (R Z1473 u31 31) u61 61),(R u48 Z2460 48),Z3756⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3923,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1010 82),(R (R Z1794 u97 97) u103 103),(R (R Z2906 u119 119) u128 128)⟩,⟨⟨(R u65 Z440 65),Z4012,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1212,(R (R Z2059 u103 103) u112 112),(R u63 (R u48 Z3274 48) 63)⟩,⟨⟨Z621,Z4114,Z621,Z621⟩,(R (R Z1364 u31 31) u59 59),(R u48 Z2236 48),Z3585⟩,⟨(R u48 Z795 48),(R Z1526 u62 62),(R (R Z2616 u55 55) u59 59),Z3792⟩⟩,⟨⟨⟨Z281,Z3944,Z281,Z281⟩,Z1076,(R u98 Z1841 98),Z2948⟩,⟨⟨(R Z510 u66 66),Z4034,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1232,Z2094,Z3390⟩,⟨⟨Z650,Z4147,Z650,Z650⟩,Z1403,Z2294,Z3620⟩,⟨(R u82 (R u65 Z862 65) 82),(R u127 (R u95 Z1586 95) 127),Z2665,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3883,(R u1 Z101 1),(R u1 Z101 1)⟩,Z935,Z1643,(R u117 Z2736 117)⟩,⟨⟨Z320,(R (R Z3969 u79 79) u103 103),Z320,Z320⟩,Z1135,(R u98 Z1943 98),Z3015⟩,⟨⟨Z546,Z4061,Z546,Z546⟩,Z1285,(R u110 (R u98 Z2154 98) 110),Z3491⟩,⟨Z714,Z1439,(R u63 (R u48 Z2392 48) 63),Z3716⟩⟩,⟨⟨⟨Z176,Z3908,Z176,Z176⟩,(R u18 Z972 18),Z1751,(R u126 Z2794 126)⟩,⟨⟨Z404,Z3988,Z404,Z404⟩,Z1189,Z2017,(R Z3123 u128 128)⟩,⟨⟨Z600,Z4091,Z600,Z600⟩,(R u82 Z1328 82),(R (R Z2217 u111 111) u123 123),Z3543⟩,⟨Z779,(R u95 Z1484 95),(R u117 Z2525 117),Z3762⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z3928 u103 103),(R u65 Z225 65),(R u65 Z225 65)⟩,Z1023,(R u34 Z1810 34),(R (R Z2910 u119 119) u128 128)⟩,⟨⟨(R u65 Z447 65),Z4018,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1216,Z2065,Z3321⟩,⟨⟨Z626,Z4120,Z626,Z626⟩,Z1369,(R u48 Z2242 48),Z3595⟩,⟨Z814,Z1534,Z2624,Z3800⟩⟩,⟨⟨⟨Z289,(R Z3949 u103 103),Z289,Z289⟩,(R u18 Z1087 18),Z1867,(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z516,Z4039,Z516,Z516⟩,Z1239,Z2102,Z3428⟩,⟨⟨Z654,Z4154,Z654,Z654⟩,Z1411,(R Z2302 u61 61),Z3639⟩,⟨(R u18 Z891 18),(R u127 (R u95 Z1597 95) 127),Z2678,Z3841⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3858,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z906 82),Z1620,Z2683⟩,⟨⟨Z305,Z3955,Z305,Z305⟩,(R u82 Z1107 82),(R u117 Z1898 117),(R Z2990 u62 62)⟩,⟨⟨Z524,Z4046,Z524,Z524⟩,Z1254,(R Z2114 u97 97),Z3456⟩,⟨⟨Z671,Z4165,Z671,Z671⟩,Z1424,(R u126 (R u110 Z2361 110) 126),Z3661⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3896,(R u65 Z117 65),(R u65 Z117 65)⟩,Z950,(R u34 (R u1 Z1669 1) 34),(R (R u117 Z2751 117) u125 125)⟩,⟨⟨(R (R Z350 u79 79) u103 103),(R Z3975 u79 79),(R (R Z350 u79 79) u103 103),(R (R Z350 u79 79) u103 103)⟩,(R (R Z1155 u31 31) u55 55),Z1962,(R Z3092 u59 59)⟩,⟨⟨(R Z559 u79 79),Z4068,(R Z559 u79 79),(R Z559 u79 79)⟩,(R u18 Z1293 18),(R u98 Z2163 98),Z3500⟩,⟨Z725,Z1452,(R u63 Z2401 63),Z3724⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3915,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z997 82),Z1768,(R Z2880 u55 55)⟩,⟨⟨(R u1 Z420 1),Z3997,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1199,(R u48 Z2026 48),(R (R u126 (R Z3225 u125 125) 126) u128 128)⟩,⟨⟨Z612,(R Z4104 u103 103),Z612,Z612⟩,Z1341,Z2223,Z3560⟩,⟨Z785,Z1501,(R u34 (R u18 Z2561 18) 34),Z3771⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3936,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u117 Z1053 117),(R u98 Z1828 98),Z2932⟩,⟨⟨Z460,Z4024,Z460,Z460⟩,Z1225,Z2080,Z3333⟩,⟨⟨Z632,Z4127,Z632,Z632⟩,(R Z1391 u123 123),Z2258,Z3613⟩,⟨(R (R Z827 u79 79) u112 112),Z1540,(R (R Z2646 u119 119) u123 123),Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3864,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z912 82),(R Z1630 u31 31),Z2693⟩,⟨⟨Z310,(R Z3961 u79 79),Z310,Z310⟩,(R u82 Z1114 82),(R u34 Z1917 34),Z2995⟩,⟨⟨Z530,Z4051,Z530,Z530⟩,Z1268,(R u34 Z2125 34),Z3463⟩,⟨(R Z695 u46 46),Z1429,(R u126 (R u110 Z2365 110) 126),Z3683⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3900,(R u65 Z127 65),(R u65 Z127 65)⟩,Z962,(R u98 Z1736 98),(R u126 (R u117 Z2781 117) 126)⟩,⟨⟨Z382,Z3981,Z382,Z382⟩,(R u95 Z1169 95),(R Z1982 u55 55),Z3111⟩,⟨⟨Z571,Z4073,Z571,Z571⟩,(R u18 Z1305 18),Z2179,Z3521⟩,⟨Z746,(R (R Z1469 u31 31) u61 61),(R u48 (R Z2457 u46 46) 48),Z3737⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3920,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1007 82),Z1781,Z2897⟩,⟨⟨Z429,Z4009,Z429,Z429⟩,Z1208,Z2053,(R u63 Z3271 63)⟩,⟨⟨Z616,(R Z4110 u103 103),Z616,Z616⟩,Z1355,(R u48 Z2230 48),Z3577⟩,⟨Z791,Z1508,(R u98 (R u82 Z2587 82) 98),Z3787⟩⟩,⟨⟨⟨Z244,Z3941,Z244,Z244⟩,(R u117 Z1065 117),(R u98 Z1838 98),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z489,Z4030,Z489,Z489⟩,Z1229,Z2089,Z3341⟩,⟨⟨Z638,Z4141,Z638,Z638⟩,Z1399,(R Z2270 u112 112),Z3617⟩,⟨(R u18 (R u1 Z838 1) 18),(R u126 Z1546 126),Z2654,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3880,(R u1 Z89 1),(R u1 Z89 1)⟩,Z922,(R u95 Z1635 95),Z2699⟩,⟨⟨Z317,(R Z3965 u79 79),Z317,Z317⟩,Z1129,(R u98 Z1937 98),(R u126 Z3004 126)⟩,⟨⟨Z536,Z4057,Z536,Z536⟩,Z1280,(R u110 (R u98 Z2148 98) 110),Z3473⟩,⟨(R u110 Z706 110),Z1436,(R u63 (R u48 Z2385 48) 63),Z3697⟩⟩,⟨⟨⟨Z172,Z3904,Z172,Z172⟩,Z969,(R u98 Z1742 98),(R u126 (R u117 Z2788 117) 126)⟩,⟨⟨Z401,Z3985,Z401,Z401⟩,Z1185,(R u48 Z2013 48),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z594,(R Z4079 u103 103),Z594,Z594⟩,(R u82 Z1322 82),(R Z2196 u59 59),Z3539⟩,⟨(R Z750 u31 31),(R u95 Z1474 95),Z2488,Z3758⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3924,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1011 82),(R (R Z1795 u97 97) u103 103),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨(R u65 Z441 65),Z4013,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1213,(R (R Z2061 u103 103) u112 112),Z3317⟩,⟨⟨Z622,Z4116,Z622,Z622⟩,(R (R Z1366 u31 31) u59 59),Z2239,Z3586⟩,⟨(R u48 Z796 48),(R u126 Z1530 126),(R (R Z2619 u55 55) u59 59),Z3793⟩⟩,⟨⟨⟨Z282,Z3945,Z282,Z282⟩,(R u18 Z1077 18),Z1850,Z2958⟩,⟨⟨Z512,Z4035,Z512,Z512⟩,Z1233,Z2096,Z3408⟩,⟨⟨Z651,Z4148,Z651,Z651⟩,Z1404,(R (R Z2297 u46 46) u61 61),Z3632⟩,⟨(R u82 (R u65 Z864 65) 82),(R u127 (R u95 Z1588 95) 127),Z2670,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3884,(R u1 Z102 1),(R u1 Z102 1)⟩,Z937,(R Z1658 u128 128),(R u117 Z2745 117)⟩,⟨⟨Z322,(R Z3970 u79 79),Z322,Z322⟩,Z1141,(R u98 Z1944 98),Z3071⟩,⟨⟨Z547,Z4062,Z547,Z547⟩,Z1286,(R u98 Z2157 98),Z3493⟩,⟨(R u110 Z715 110),Z1440,(R u63 Z2394 63),Z3718⟩⟩,⟨⟨⟨Z184,Z3910,Z184,Z184⟩,(R u18 Z981 18),Z1754,Z2795⟩,⟨⟨Z405,(R Z3993 u103 103),Z405,Z405⟩,Z1190,(R u48 Z2019 48),(R u126 (R u110 Z3220 110) 126)⟩,⟨⟨Z601,Z4095,Z601,Z601⟩,(R u82 Z1329 82),(R Z2218 u111 111),Z3546⟩,⟨Z780,(R u95 Z1485 95),(R Z2538 u97 97),Z3763⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3929,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1025,(R u34 Z1811 34),(R Z2911 u128 128)⟩,⟨⟨(R u65 Z449 65),Z4019,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1218,Z2067,Z3324⟩,⟨⟨Z627,Z4121,Z627,Z627⟩,Z1370,Z2247,Z3596⟩,⟨Z815,(R u126 Z1535 126),Z2630,Z3810⟩⟩,⟨⟨⟨Z293,Z3950,Z293,Z293⟩,(R u18 Z1088 18),(R Z1875 u53 53),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z517,Z4040,Z517,Z517⟩,Z1242,Z2103,Z3439⟩,⟨⟨Z663,Z4155,Z663,Z663⟩,Z1412,(R u110 Z2307 110),Z3641⟩,⟨(R u18 (R Z900 u2 2) 18),(R u95 (R Z1600 u79 79) 95),Z2679,Z3847⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3860,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z907 82),Z1623,Z2690⟩,⟨⟨Z306,Z3957,Z306,Z306⟩,(R u82 Z1108 82),(R (R Z1900 u97 97) u103 103),(R Z2991 u62 62)⟩,⟨⟨Z525,Z4047,Z525,Z525⟩,Z1260,(R Z2115 u97 97),Z3458⟩,⟨Z674,Z1426,(R u110 Z2362 110),Z3668⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3897 u79 79),(R u65 Z118 65),(R u65 Z118 65)⟩,Z951,(R u34 Z1723 34),(R (R (R u117 Z2752 117) u119 119) u125 125)⟩,⟨⟨(R (R Z351 u79 79) u103 103),(R Z3977 u79 79),(R (R Z351 u79 79) u103 103),(R (R Z351 u79 79) u103 103)⟩,(R u95 Z1157 95),Z1965,(R Z3093 u59 59)⟩,⟨⟨(R Z560 u79 79),Z4069,(R Z560 u79 79),(R Z560 u79 79)⟩,(R u18 Z1299 18),Z2170,Z3505⟩,⟨Z726,Z1453,(R u63 Z2402 63),Z3730⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3916,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z998 82),Z1769,(R Z2881 u55 55)⟩,⟨⟨(R u1 Z421 1),Z3998,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1200,(R u48 Z2028 48),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨⟨Z613,(R Z4106 u103 103),Z613,Z613⟩,Z1343,(R u48 Z2224 48),Z3572⟩,⟨(R u48 Z786 48),Z1502,(R u98 (R u82 Z2577 82) 98),Z3773⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3937,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1057,(R u98 Z1829 98),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z471,Z4026,Z471,Z471⟩,Z1226,Z2083,Z3335⟩,⟨⟨Z633,Z4129,Z633,Z633⟩,Z1394,Z2259,Z3614⟩,⟨Z830,(R u126 Z1541 126),Z2647,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3866,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z914 82),(R Z1631 u31 31),Z2694⟩,⟨⟨Z314,(R Z3962 u79 79),Z314,Z314⟩,(R u82 Z1115 82),(R u34 Z1918 34),(R u126 Z2997 126)⟩,⟨⟨Z531,(R Z4053 u103 103),Z531,Z531⟩,Z1271,(R u34 Z2131 34),Z3464⟩,⟨(R u110 Z701 110),Z1430,(R u126 (R u110 Z2374 110) 126),Z3684⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3901,(R u65 Z128 65),(R u65 Z128 65)⟩,Z963,(R u98 Z1737 98),(R u117 Z2782 117)⟩,⟨⟨Z391,Z3982,Z391,Z391⟩,(R Z1178 u119 119),(R Z1983 u55 55),Z3112⟩,⟨⟨Z588,Z4075,Z588,Z588⟩,(R u18 Z1306 18),(R Z2191 u59 59),Z3524⟩,⟨(R Z747 u31 31),(R (R Z1470 u31 31) u61 61),(R u48 (R Z2458 u46 46) 48),Z3739⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3921,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1008 82),Z1782,Z2898⟩,⟨⟨(R u65 Z434 65),Z4010,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1210,Z2056,(R u63 (R u48 Z3272 48) 63)⟩,⟨⟨Z617,(R Z4111 u103 103),Z617,Z617⟩,(R Z1362 u31 31),Z2233,Z3578⟩,⟨(R u48 Z792 48),Z1512,Z2594,Z3789⟩⟩,⟨⟨⟨Z275,Z3942,Z275,Z275⟩,(R u117 Z1069 117),(R u98 Z1839 98),Z2946⟩,⟨⟨Z497,Z4031,Z497,Z497⟩,Z1230,Z2091,Z3384⟩,⟨⟨Z640,Z4145,Z640,Z640⟩,Z1400,(R Z2271 u112 112),Z3618⟩,⟨(R u18 (R u1 Z840 1) 18),Z1547,Z2655,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3881,(R u1 Z99 1),(R u1 Z99 1)⟩,Z926,(R u95 Z1637 95),(R u117 Z2732 117)⟩,⟨⟨Z318,(R Z3966 u79 79),Z318,Z318⟩,Z1130,(R u98 Z1938 98),Z3007⟩,⟨⟨Z541,Z4058,Z541,Z541⟩,Z1282,(R u98 Z2151 98),Z3488⟩,⟨(R u110 Z712 110),Z1437,(R u63 (R u48 Z2388 48) 63),Z3704⟩⟩,⟨⟨⟨Z174,(R Z3906 u103 103),Z174,Z174⟩,Z970,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u117 Z2789 117)⟩,⟨⟨Z402,Z3986,Z402,Z402⟩,Z1186,Z2014,(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z595,Z4081,Z595,Z595⟩,(R u82 Z1323 82),Z2198,Z3540⟩,⟨Z777,(R u95 Z1475 95),(R Z2511 u53 53),Z3760⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3925,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 Z1012 82),Z1799,(R Z2908 u119 119)⟩,⟨⟨(R u65 Z443 65),Z4014,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1214,(R (R Z2062 u103 103) u112 112),Z3318⟩,⟨⟨Z624,Z4117,Z624,Z624⟩,(R (R Z1367 u31 31) u59 59),(R u48 Z2240 48),Z3589⟩,⟨(R u48 Z797 48),Z1532,(R (R Z2620 u55 55) u59 59),Z3794⟩⟩,⟨⟨⟨Z287,Z3946,Z287,Z287⟩,(R u18 Z1081 18),Z1852,(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z513,Z4036,Z513,Z513⟩,Z1235,Z2097,Z3422⟩,⟨⟨Z652,Z4149,Z652,Z652⟩,Z1406,(R (R Z2299 u46 46) u61 61),Z3633⟩,⟨(R u82 (R u65 Z866 65) 82),(R u127 (R u95 Z1592 95) 127),Z2671,Z3839⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3885,(R u1 Z103 1),(R u1 Z103 1)⟩,Z938,(R u34 (R u1 Z1663 1) 34),(R (R (R u117 Z2747 117) u119 119) u125 125)⟩,⟨⟨Z323,(R Z3971 u79 79),Z323,Z323⟩,(R (R Z1151 u31 31) u55 55),(R u110 (R u98 Z1948 98) 110),Z3085⟩,⟨⟨Z548,Z4063,Z548,Z548⟩,Z1287,(R u98 Z2158 98),Z3495⟩,⟨(R u110 Z716 110),Z1441,(R u63 Z2396 63),Z3719⟩⟩,⟨⟨⟨Z185,Z3911,Z185,Z185⟩,(R u18 Z982 18),Z1763,(R u126 Z2799 126)⟩,⟨⟨Z406,(R Z3994 u103 103),Z406,Z406⟩,Z1191,(R u48 Z2020 48),(R u126 Z3221 126)⟩,⟨⟨Z605,Z4097,Z605,Z605⟩,(R u82 Z1331 82),(R (R Z2219 u111 111) u123 123),Z3547⟩,⟨(R u48 Z781 48),(R u95 Z1487 95),(R u34 (R u18 Z2551 18) 34),Z3764⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3930,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1037,(R u34 Z1813 34),Z2912⟩,⟨⟨(R u65 Z450 65),Z4020,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1222,Z2070,Z3325⟩,⟨⟨Z628,Z4122,Z628,Z628⟩,(R u95 Z1372 95),Z2252,Z3598⟩,⟨Z817,(R u126 Z1536 126),(R (R Z2641 u119 119) u123 123),Z3813⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3951,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u18 Z1089 18),(R Z1877 u53 53),Z2965⟩,⟨⟨Z518,Z4042,Z518,Z518⟩,Z1247,Z2106,Z3445⟩,⟨⟨Z664,Z4156,Z664,Z664⟩,Z1413,(R u110 Z2309 110),Z3642⟩,⟨(R u82 Z901 82),Z1606,Z2680,Z3848⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3861,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z909 82),(R Z1628 u31 31),Z2691⟩,⟨⟨Z308,Z3958,Z308,Z308⟩,(R u82 Z1109 82),Z1905,(R u126 Z2992 126)⟩,⟨⟨Z528,Z4048,Z528,Z528⟩,Z1265,Z2117,Z3460⟩,⟨Z683,Z1427,(R u126 (R u110 Z2363 110) 126),Z3670⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3898,(R u65 Z125 65),(R u65 Z125 65)⟩,Z952,(R u34 (R Z1729 u2 2) 34),Z2753⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R Z3978 u79 79),(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,(R u95 Z1160 95),Z1971,(R Z3094 u59 59)⟩,⟨⟨(R Z564 u79 79),Z4071,(R Z564 u79 79),(R Z564 u79 79)⟩,(R u18 Z1302 18),Z2172,Z3506⟩,⟨Z729,Z1455,(R u48 Z2453 48),Z3733⟩⟩,⟨⟨⟨Z194,Z3918,Z194,Z194⟩,(R u82 Z999 82),Z1770,(R Z2883 u55 55)⟩,⟨⟨(R u1 Z423 1),Z4003,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1202,(R u48 Z2029 48),(R u63 Z3269 63)⟩,⟨⟨Z614,(R Z4107 u103 103),Z614,Z614⟩,Z1344,(R u48 Z2228 48),Z3574⟩,⟨(R u48 Z787 48),Z1503,(R u98 (R u82 Z2583 82) 98),Z3774⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3938,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u117 Z1058 117),(R u98 Z1836 98),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z472,Z4027,Z472,Z472⟩,Z1227,Z2086,Z3337⟩,⟨⟨Z634,Z4130,Z634,Z634⟩,Z1395,Z2265,Z3615⟩,⟨(R u18 (R u1 Z833 1) 18),(R u126 Z1542 126),Z2652,Z3829⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3868,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 (R Z916 u66 66) 82),(R u95 Z1633 95),Z2696⟩,⟨⟨Z315,(R Z3963 u79 79),Z315,Z315⟩,(R u82 Z1120 82),(R u98 Z1932 98),(R u126 Z2998 126)⟩,⟨⟨Z532,Z4054,Z532,Z532⟩,Z1274,(R u34 Z2132 34),Z3465⟩,⟨Z703,Z1432,(R u126 (R u110 Z2375 110) 126),Z3686⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3902,(R u65 Z129 65),(R u65 Z129 65)⟩,Z964,(R u98 Z1739 98),(R u117 Z2783 117)⟩,⟨⟨Z398,Z3983,Z398,Z398⟩,Z1182,(R Z1984 u55 55),Z3113⟩,⟨⟨Z590,Z4076,Z590,Z590⟩,(R u82 Z1316 82),(R Z2193 u59 59),Z3525⟩,⟨(R Z748 u31 31),(R (R Z1471 u31 31) u61 61),(R u48 (R Z2459 u46 46) 48),Z3741⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3922,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1009 82),Z1792,Z2901⟩,⟨⟨(R u65 Z437 65),Z4011,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1211,(R (R Z2058 u103 103) u112 112),(R u63 Z3273 63)⟩,⟨⟨Z618,(R Z4112 u103 103),Z618,Z618⟩,(R (R Z1363 u31 31) u59 59),(R u48 Z2235 48),Z3579⟩,⟨(R u48 Z793 48),(R Z1525 u62 62),(R (R Z2615 u55 55) u59 59),Z3791⟩⟩,⟨⟨⟨Z276,Z3943,Z276,Z276⟩,Z1070,(R u98 Z1840 98),Z2947⟩,⟨⟨Z498,Z4032,Z498,Z498⟩,Z1231,Z2093,Z3385⟩,⟨⟨Z643,Z4146,Z643,Z643⟩,Z1401,Z2276,Z3619⟩,⟨(R u82 (R u65 Z859 65) 82),(R u127 (R u95 Z1583 95) 127),Z2656,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3882,(R u1 Z100 1),(R u1 Z100 1)⟩,Z934,(R u95 Z1640 95),(R u117 Z2733 117)⟩,⟨⟨Z319,(R Z3967 u79 79),Z319,Z319⟩,Z1132,(R u110 (R u98 Z1942 98) 110),(R u126 Z3010 126)⟩,⟨⟨Z542,Z4059,Z542,Z542⟩,Z1283,(R u98 Z2152 98),Z3489⟩,⟨(R u110 Z713 110),Z1438,(R u63 (R u48 Z2390 48) 63),Z3706⟩⟩,⟨⟨⟨Z175,Z3907,Z175,Z175⟩,(R u18 Z971 18),Z1746,(R u126 Z2793 126)⟩,⟨⟨Z403,Z3987,Z403,Z403⟩,Z1187,(R u48 Z2016 48),(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z599,Z4083,Z599,Z599⟩,(R u82 Z1325 82),Z2211,Z3542⟩,⟨Z778,Z1478,(R Z2513 u53 53),Z3761⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3926,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1021,(R u34 Z1802 34),(R (R Z2909 u119 119) u128 128)⟩,⟨⟨(R u65 Z446 65),Z4017,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1215,Z2064,Z3319⟩,⟨⟨Z625,Z4118,Z625,Z625⟩,(R u95 Z1368 95),(R u48 Z2241 48),Z3591⟩,⟨Z798,(R u126 Z1533 126),Z2623,Z3799⟩⟩,⟨⟨⟨Z288,Z3947,Z288,Z288⟩,(R u18 Z1083 18),Z1854,(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z515,(R Z4038 u103 103),Z515,Z515⟩,Z1236,Z2100,Z3424⟩,⟨⟨Z653,Z4150,Z653,Z653⟩,Z1407,(R (R Z2300 u46 46) u61 61),Z3635⟩,⟨(R u18 Z890 18),(R u127 (R u95 Z1594 95) 127),Z2673,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3886,(R u65 Z115 65),(R u65 Z115 65)⟩,Z940,(R u34 (R u1 Z1666 1) 34),(R (R (R u117 Z2748 117) u119 119) u125 125)⟩,⟨⟨Z329,(R Z3973 u79 79),Z329,Z329⟩,(R (R Z1153 u31 31) u55 55),(R u110 (R u98 Z1949 98) 110),Z3087⟩,⟨⟨Z554,Z4065,Z554,Z554⟩,Z1288,(R u110 (R u98 Z2160 98) 110),Z3496⟩,⟨(R u110 Z717 110),Z1442,(R u63 Z2398 63),Z3721⟩⟩,⟨⟨⟨Z186,Z3912,Z186,Z186⟩,(R u18 Z983 18),Z1764,Z2859⟩,⟨⟨(R u1 Z411 1),Z3995,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1192,Z2021,(R u126 (R u110 Z3222 110) 126)⟩,⟨⟨Z607,Z4099,Z607,Z607⟩,(R u82 Z1334 82),(R (R Z2221 u111 111) u123 123),Z3553⟩,⟨Z783,(R Z1498 u125 125),(R u34 (R u18 Z2557 18) 34),Z3765⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3932,(R u65 Z231 65),(R u65 Z231 65)⟩,(R Z1046 u53 53),(R u98 Z1826 98),Z2921⟩,⟨⟨(R u65 Z452 65),(R Z4022 u103 103),(R u65 Z452 65),(R u65 Z452 65)⟩,Z1223,Z2076,Z3327⟩,⟨⟨Z630,Z4125,Z630,Z630⟩,(R u95 Z1373 95),Z2253,Z3602⟩,⟨Z820,Z1538,(R (R Z2642 u119 119) u123 123),Z3816⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3953,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u18 Z1094 18),(R u117 Z1886 117),Z2968⟩,⟨⟨Z519,Z4043,Z519,Z519⟩,Z1248,Z2109,Z3451⟩,⟨⟨(R Z665 u79 79),Z4162,(R Z665 u79 79),(R Z665 u79 79)⟩,Z1420,(R u110 Z2311 110),Z3644⟩,⟨(R u82 Z902 82),Z1617,Z2681,Z3849⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
