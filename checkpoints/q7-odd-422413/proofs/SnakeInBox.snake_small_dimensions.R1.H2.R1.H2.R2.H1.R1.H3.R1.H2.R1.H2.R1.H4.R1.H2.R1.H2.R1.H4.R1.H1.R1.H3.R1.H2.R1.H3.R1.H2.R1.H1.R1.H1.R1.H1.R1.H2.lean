import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s1315411 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 3408255) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 97318524526737) (lf 52232238784583) (lf 9298240007368016167116)) (node (node (lf 7674638256168252850316) (lf 16644333688) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 101167352135830) (lf 1761367) (lf 2039929)) (node (node (lf 8117414155484147122316) (lf 15436636262) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 139100906021037) (lf 68725718605853) (lf 17249050873)) (node (lf 12416589993) (lf 127008023060679) (lf 57731273482311) (lf 3440975))) (node (node (node (lf 10134610055) (lf 136349106503696) (lf 10134610055) (lf 10134610055)) (lf 8855301943827497287824) (lf 62127843434569) (lf 141303419314353)) (node (node (lf 46731190542357) (lf 136351119769646) (lf 46731190542357) (lf 46731190542357)) (lf 101717107974297) (lf 999917878962176198) (lf 136904835801273)) (node (node (lf 352291) (lf 138552290541646) (lf 352291) (lf 352291)) (lf 516143) (lf 6376087631) (lf 3449251)) (node (lf 129204227498123) (lf 7047159881) (lf 66528037642343) (lf 3539291))) (node (node (node (lf 9597722763) (lf 95667980976156) (lf 9597722763) (lf 9597722763)) (lf 133603213631667) (lf 50033618231379) (lf 133605898215603)) (node (node (lf 118209782161559) (lf 138550679928886) (lf 118209782161559) (lf 118209782161559)) (lf 1531963) (lf 14564384969) (lf 8255135803)) (node (node (lf 1876149) (lf 136354072559706) (lf 1876149) (lf 1876149)) (lf 1153027620096901280) (lf 17248788697) (lf 3457327)) (node (lf 11879686285) (lf 58829979607051) (lf 9150634525732254580904) (lf 3457387))) (node (node (node (lf 96216999387271) (lf 12886237248) (lf 96216999387271) (lf 96216999387271)) (lf 16443187381) (lf 8929206032956583854226) (lf 139104933028053)) (node (node (lf 102814874558611) (lf 117660629778496) (lf 102814874558611) (lf 102814874558611)) (lf 35738222026797) (lf 104576584825608357357961290) (lf 139104664527037)) (node (node (lf 127005875364007) (lf 133057014022256) (lf 127005875364007) (lf 127005875364007)) (lf 1679561) (lf 63229100089443) (lf 3375425)) (node (lf 96768768688294) (lf 5436448843) (lf 1062978719843958954) (lf 3375481)))) (node (node (node (node (lf 1597575) (lf 3539327) (lf 1597575) (lf 1597575)) (lf 132503030849705) (lf 1504253957890457670) (lf 9298240007367613317292)) (node (node (lf 5570453523) (lf 105564793733166) (lf 5570453523) (lf 5570453523)) (lf 1515577) (lf 103367511432038939215151126) (lf 66528306077785)) (node (node (lf 6308741142) (lf 16643981379) (lf 6308741142) (lf 6308741142)) (lf 139101174472877) (lf 14832853197) (lf 17249018097)) (node (lf 8560118009301034123400) (lf 127007486173319) (lf 13208400238713586106406) (lf 3277139))) (node (node (node (lf 13355901063) (lf 100065759117336) (lf 13355901063) (lf 13355901063)) (lf 63225610018867) (lf 14027448525) (lf 1153054011597390000)) (node (node (lf 1237015) (lf 12214362166) (lf 1237015) (lf 1237015)) (lf 136902151184567) (lf 999917878962077846) (lf 1121530463204868280)) (node (node (lf 1400995) (lf 126458199326806) (lf 1400995) (lf 1400995)) (lf 35738356228145) (lf 778319) (lf 3522841)) (node (lf 129205167022219) (lf 14564335817) (lf 66528037642281) (lf 3195235))) (node (node (node (lf 11476787339) (lf 10469531676) (lf 11476787339) (lf 11476787339)) (lf 8929043885775664726162) (lf 102157552558725185994768402) (lf 1099011914909499570)) (node (node (lf 963853893275631750) (lf 117660227125306) (lf 963853893275631750) (lf 963853893275631750)) (lf 11585104751532957909034) (lf 119311441666201) (lf 68727732019261)) (node (node (lf 56628003282983) (lf 16108003440) (lf 56628003282983) (lf 56628003282983)) (lf 581699) (lf 17248788641) (lf 3277107)) (node (lf 8707709976289488486540) (lf 113813212455051) (lf 59930565173291) (lf 3375473))) (node (node (node (lf 113811198697607) (lf 13825761358) (lf 113811198697607) (lf 113811198697607)) (lf 1499191) (lf 6241853525) (lf 9298276040562678857908)) (node (node (lf 120409073885339) (lf 128655746220096) (lf 120409073885339) (lf 120409073885339)) (lf 68723570860061) (lf 121510733439179) (lf 1153060609204125884)) (node (node (lf 8486285992611741450374) (lf 138554706460786) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1876173) (lf 133606435250403) (lf 3522881)) (node (lf 1450033) (lf 14027432139) (lf 68726792478765) (lf 3473785)))) (node (node (node (node (lf 1335443) (lf 102264245534736) (lf 1335443) (lf 1335443)) (lf 106114751766673) (lf 999913480378728646) (lf 62129722499121)) (node (node (lf 12013723795) (lf 117659421818926) (lf 12013723795) (lf 12013723795)) (lf 66524279136297) (lf 122610110882003) (lf 13872496543863466164280)) (node (node (lf 10805813393) (lf 119860592590926) (lf 10805813393) (lf 10805813393)) (lf 4362592311) (lf 16980353237) (lf 17248952513)) (node (lf 58827831877675) (lf 8486466154191170060422) (lf 127008828350631) (lf 3473751))) (node (node (node (lf 22541666230281) (lf 113259898847256) (lf 22541666230281) (lf 22541666230281)) (lf 92487031301390908245950482) (lf 16174948559) (lf 65428660183091)) (node (node (lf 47832447000599) (lf 119858981978166) (lf 47832447000599) (lf 47832447000599)) (lf 106115288703129) (lf 66526426882121) (lf 8389615723)) (node (node (lf 1384611) (lf 136353804124246) (lf 1384611) (lf 1384611)) (lf 1441187619047702576) (lf 14967070935) (lf 3326245)) (node (lf 1417261) (lf 14564270217) (lf 136904835915977) (lf 3408231))) (node (node (node (lf 13624500363) (lf 15369207836) (lf 13624500363) (lf 13624500363)) (lf 4094107701) (lf 133605361361107) (lf 68727329415221)) (node (node (lf 88520954929301) (lf 128655343566906) (lf 88520954929301) (lf 88520954929301)) (lf 102816351084699) (lf 14564270233) (lf 68726792364093)) (node (node (lf 88859811084653856798556166) (lf 131956831289446) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1630403) (lf 17248690337) (lf 3473719)) (node (lf 1360121175547961386) (lf 129207314800843) (lf 13355992207901063725098) (lf 3482023))) (node (node (node (lf 927837190414786694) (lf 14631067738) (lf 927837190414786694) (lf 927837190414786694)) (lf 93696104730989123407855638) (lf 14832804051) (lf 8121147447)) (node (node (lf 981870491076804746) (lf 138551351017536) (lf 981870491076804746) (lf 981870491076804746)) (lf 68723570745373) (lf 999920078253867210) (lf 1007711)) (node (lf 3288670247) (lf 56630151028807) (lf 827491) (lf 3260741)) (node (lf 35737416622097) (lf 15906513101) (lf 132507057873101) (lf 3375485)))) (node (node (node (node (lf 2617434119) (lf 117657408552976) (lf 2617434119) (lf 2617434119)) (lf 7084346957107568115856) (lf 999913480378695822) (lf 1657386792259289136)) (node (node (lf 14161436819) (lf 126455514972206) (lf 14161436819) (lf 14161436819)) (lf 66524816023593) (lf 119311441649815) (lf 136905641238745)) (node (node (lf 12953329809) (lf 128656685744206) (lf 12953329809) (lf 12953329809)) (lf 4228341807) (lf 16980353181) (lf 3293443)) (node (lf 102816082665643) (lf 5973286983) (lf 1044962122311188646) (lf 3391835))) (node (node (node (lf 900812294115631238) (lf 133051108442136) (lf 900812294115631238) (lf 900812294115631238)) (lf 133602945179827) (lf 16174948553) (lf 111830139851395168316571698)) (node (node (lf 100615582834835) (lf 128655075131446) (lf 100615582834835) (lf 100615582834835)) (lf 136902151184537) (lf 12691760790363645214744) (lf 8255332443)) (node (node (lf 1482921) (lf 126458467762266) (lf 1482921) (lf 1482921)) (lf 106115557105825) (lf 14967087265) (lf 3162411)) (node (lf 12684992683) (lf 58829174317131) (lf 132506789159081) (lf 3539303))) (node (node (node (lf 918828891648401546) (lf 12214255651) (lf 918828891648401546) (lf 918828891648401546)) (lf 12685058227) (lf 133605092909203) (lf 136905641320661)) (node (node (lf 7969822190145161576596) (lf 138550948364346) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 103366643761306) (lf 52233044189267) (lf 14020088513050138345532)) (node (node (lf 100616656707719) (lf 131957099724906) (lf 100616656707719) (lf 100616656707719)) (lf 11953940565911115726914) (lf 1153043565163184288) (lf 3440955)) (node (lf 97318524510351) (lf 8043708269824413548682) (lf 129207851638955) (lf 3424627))) (node (node (node (lf 114909770817679) (lf 15704809578) (lf 114909770817679) (lf 114909770817679)) (lf 101717107957911) (lf 16443449557) (lf 7986798679)) (node (node (lf 121508719730837) (lf 14630469699) (lf 121508719730837) (lf 121508719730837)) (lf 139101174472891) (lf 999919527894007962) (lf 778303)) (node (lf 11879653543) (lf 98530627489893313900199942) (lf 1908965) (lf 3162443)) (node (lf 62125695672337) (lf 8707854109071898132620) (lf 130307900154029) (lf 3473789))))) (node (node (node (node (node (lf 1138823) (lf 3441023) (lf 1138823) (lf 1138823)) (lf 132503030849709) (lf 12322848423588720623686) (lf 9298240007368016167084)) (node (node (lf 1204243) (lf 16912769148) (lf 1204243) (lf 1204243)) (lf 828762948696850582) (lf 52232775720983) (lf 66528440393833)) (node (node (lf 8117414157133615890572) (lf 15705071722) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 106115557138589) (lf 68725718556701) (lf 17249050865)) (node (lf 11879653513) (lf 118210990497927) (lf 65427989127207) (lf 3457359))) (node (node (node (lf 11208351879) (lf 138548129792016) (lf 11208351879) (lf 11208351879)) (lf 8855301943827363070096) (lf 62127843434513) (lf 141303419117745)) (node (node (lf 117108525703317) (lf 138550143057966) (lf 117108525703317) (lf 117108525703317)) (lf 136901614297269) (lf 8191327264458147414166) (lf 1153058410180968664)) (node (node (lf 417827) (lf 119861129461846) (lf 417827) (lf 417827)) (lf 1581121) (lf 778331) (lf 3482023)) (node (lf 102816082649227) (lf 14027399367) (lf 62129454243881) (lf 3318163))) (node (node (node (lf 10403029131) (lf 100066027552796) (lf 10403029131) (lf 10403029131)) (lf 133602945163411) (lf 63227757764691) (lf 134156727894226)) (node (node (lf 118209782145171) (lf 105565599039546) (lf 118209782145171) (lf 118209782145171)) (lf 94905178124558541550665770) (lf 16711885015) (lf 2072701)) (node (node (lf 1026919682631073954) (lf 138553095848026) (lf 1026919682631073954) (lf 1026919682631073954)) (lf 1153027620096835744) (lf 14832836769) (lf 3506479)) (node (lf 15906250925) (lf 99739700883462732043010058) (lf 9150666052578913616040) (lf 3506539))) (node (node (node (lf 113809185431687) (lf 1597475) (lf 113809185431687) (lf 113809185431687)) (lf 12685058197) (lf 1744981) (lf 136905641074869)) (node (node (lf 120407060603027) (lf 119859653066816) (lf 120407060603027) (lf 120407060603027)) (lf 35738222026781) (lf 12765696389844770185298) (lf 139104664395965)) (node (node (lf 127005338427527) (lf 136355548954736) (lf 127005338427527) (lf 127005338427527)) (lf 1745097) (lf 106993846205060452603936802) (lf 3408193)) (node (lf 96768768688270) (lf 6241755211) (lf 129207784521898) (lf 3408249)))) (node (node (node (node (lf 1204363) (lf 10939924496) (lf 1204363) (lf 1204363)) (lf 106114751783057) (lf 114912858300615) (lf 1974385)) (node (node (lf 10134659219) (lf 11677491246) (lf 10134659219) (lf 10134659219)) (lf 35737953558581) (lf 103367511405016791359471638) (lf 66528306077753)) (node (node (lf 770110) (lf 16644595832) (lf 770110) (lf 770110)) (lf 9298010295745849426076) (lf 16980353243) (lf 2105593)) (node (lf 1400875) (lf 127008023044231) (lf 13208400238163494748198) (lf 3359063))) (node (node (node (lf 13356032135) (lf 102264782405656) (lf 13356032135) (lf 13356032135)) (lf 63225878454323) (lf 114912858316945) (lf 1153054011328954544)) (node (node (lf 1677910035) (lf 13087719478) (lf 1677910035) (lf 1677910035)) (lf 101717107875993) (lf 999917328870719638) (lf 1153058409375531192)) (node (node (lf 1466531) (lf 128657222615126) (lf 1466531) (lf 1466531)) (lf 35738222010417) (lf 1827035) (lf 3178789)) (node (lf 6862972516324592599178) (lf 15638077641) (lf 136905372803303) (lf 3309923))) (node (node (node (lf 13624270987) (lf 13087506460) (lf 13624270987) (lf 13624270987)) (lf 8929061900174174208146) (lf 120410953392339) (lf 133605831098546)) (node (node (lf 1253401) (lf 119859250413626) (lf 1253401) (lf 1253401)) (lf 103916399648939) (lf 16711885013) (lf 68727329366109)) (node (node (lf 56628540153895) (lf 16242221170) (lf 56628540153895) (lf 56628540153895)) (lf 614467) (lf 17248755921) (lf 3359031)) (node (lf 1433647) (lf 129207314784459) (lf 58830516477995) (lf 3408241))) (node (node (node (lf 783705509597364358) (lf 14362001443) (lf 783705509597364358) (lf 783705509597364358)) (lf 31339772796967) (lf 7852466261) (lf 8121147507)) (node (node (lf 120409073868947) (lf 131954281152576) (lf 120409073868947) (lf 120409073868947)) (lf 68723839311925) (lf 121510733439131) (lf 1153060608667254972)) (node (node (lf 8486322021408760414342) (lf 138555109113976) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 1876181) (lf 8634112179769926238370) (lf 3547567)) (node (lf 35737416622125) (lf 14832738507) (lf 68727060930637) (lf 3539321)))) (node (node (node (node (lf 1597587) (lf 105562780467216) (lf 1597587) (lf 1597587)) (lf 132504104607917) (lf 8191291231262545068174) (lf 1657386792527921232)) (node (node (lf 14161207443) (lf 119858445107246) (lf 14161207443) (lf 14161207443)) (lf 66524279136281) (lf 119311441748167) (lf 13872496543863466033208)) (node (node (lf 12953329821) (lf 13825253454) (lf 12953329821) (lf 12953329821)) (lf 4362592303) (lf 14832803997) (lf 2105537)) (node (lf 58827831894059) (lf 8486466157489704943750) (lf 127558852821190) (lf 3490135))) (node (node (node (lf 40133852274697) (lf 117657945423896) (lf 40133852274697) (lf 40133852274697)) (lf 92487031319405306755432466) (lf 14027448465) (lf 111830139851395719213367378)) (node (node (lf 5838659603) (lf 12214640694) (lf 5838659603) (lf 5838659603)) (lf 136902151184565) (lf 66526426882073) (lf 8389615707)) (node (node (lf 1417379) (lf 138552827412566) (lf 1417379) (lf 1417379)) (lf 1441187619047669808) (lf 14967070927) (lf 3162407)) (node (lf 4094009387) (lf 8560262142083443769480) (lf 136904835915945) (lf 3424615))) (node (node (node (lf 7453250302387237781643) (lf 138548935098396) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 7852204085) (lf 133604958691475) (lf 68727597867093)) (node (node (lf 101715631349911) (lf 131953878499386) (lf 101715631349911) (lf 101715631349911)) (lf 846779546229620890) (lf 16711884953) (lf 14020088513050675347548)) (node (node (lf 100617059377319) (lf 133056342933606) (lf 100617059377319) (lf 100617059377319)) (lf 1663171) (lf 1153043565163249872) (lf 3522871)) (node (lf 1360121175547961382) (lf 120410416439435) (lf 13355992207350703931434) (lf 3539313))) (node (node (node (lf 927837190347636870) (lf 1335397) (lf 927837190347636870) (lf 927837190347636870)) (lf 93696104730989123407757334) (lf 16443416787) (lf 7986896999)) (node (node (lf 981886983751221386) (lf 13826023502) (lf 981886983751221386) (lf 981886983751221386)) (lf 106115557187765) (lf 8191345281055680184474) (lf 1007679)) (node (lf 3825541159) (lf 56630687948871) (lf 860261) (lf 3293509)) (node (lf 62126769446959) (lf 15906611405) (lf 132507057873069) (lf 3391869)))) (node (node (node (node (lf 4765048839) (lf 119856431841296) (lf 4765048839) (lf 4765048839)) (lf 8855301943827497320616) (lf 999912930287337614) (lf 132507057856721)) (node (node (lf 7748434236364146507923) (lf 128654538260526) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 66524816023577) (lf 122609976631495) (lf 136905641238713)) (node (node (lf 864779649611399312) (lf 131955220676686) (lf 864779649611399312) (lf 864779649611399312)) (lf 516155) (lf 9298154428528259072156) (lf 3326211)) (node (lf 129204361732267) (lf 4899528713) (lf 127558852591782) (lf 3440987))) (node (node (node (lf 900812294652502150) (lf 136349643374616) (lf 900812294652502150) (lf 900812294652502150)) (lf 102816485367955) (lf 14027399313) (lf 134706483716307)) (node (node (lf 118207768879251) (lf 131953610063926) (lf 118207768879251) (lf 118207768879251)) (lf 7084382990303170461848) (lf 14564384981) (lf 8255332411)) (node (node (lf 1876137) (lf 128657491050586) (lf 1876137) (lf 1876137)) (lf 106115288670369) (lf 14967054497) (lf 3359023)) (node (lf 11611234445) (lf 58829979623499) (lf 9150666052579048063176) (lf 3359083))) (node (node (node (lf 918828892453732493) (lf 12215148598) (lf 918828892453732493) (lf 918828892453732493)) (lf 16443154611) (lf 133605361344659) (lf 136905641320629)) (node (node (lf 7969822186296669536392) (lf 12885450816) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 102816283967642) (lf 52233044189259) (lf 141304224719085)) (node (node (lf 127005875314855) (lf 133056611369066) (lf 127005875314855) (lf 127005875314855)) (lf 1646787) (lf 1153043564894748832) (lf 3473723)) (node (lf 97318524477583) (lf 8634004080183119200394) (lf 129758144512202) (lf 3473779))) (node (node (node (lf 114910844559501) (lf 16107462768) (lf 114910844559501) (lf 114910844559501)) (lf 100617327796375) (lf 16443482325) (lf 7986798647)) (node (node (lf 6936696433977169445004) (lf 14631329882) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 103916399665309) (lf 1810525) (lf 1720442135784439870)) (node (lf 12416524455) (lf 118211393167559) (lf 1941733) (lf 3342667)) (node (lf 62126769446953) (lf 1695823) (lf 139104396091565) (lf 3539325))))) (node (node (node (node (node (lf 1204359) (lf 3473791) (lf 1204359) (lf 1204359)) (lf 106114751783081) (lf 1504253957957607498) (lf 8855504637150434525356)) (node (node (lf 3422740499) (lf 100067235512366) (lf 3422740499) (lf 3422740499)) (lf 101167352037526) (lf 48934106488855) (lf 66528440393785)) (node (node (lf 507926) (lf 16107724912) (lf 507926) (lf 507926)) (lf 139101174472885) (lf 68725718491165) (lf 2105597)) (node (lf 15637815465) (lf 127008023109831) (lf 13208400238713586335814) (lf 3490127))) (node (node (node (lf 13355835527) (lf 10939990040) (lf 13355835527) (lf 13355835527)) (lf 1466419) (lf 62127843418129) (lf 1153054011597586640)) (node (node (lf 954862087250813074) (lf 102266795671606) (lf 954862087250813074) (lf 954862087250813074)) (lf 106115288719529) (lf 999917878962176150) (lf 1153058410180968632)) (node (node (lf 811043) (lf 14362124374) (lf 811043) (lf 811043)) (lf 35738356260921) (lf 6376054863) (lf 3547567)) (node (lf 129205167055019) (lf 14564270279) (lf 66527500754985) (lf 3514795))) (node (node (node (lf 13624254603) (lf 102265050841116) (lf 13624254603) (lf 13624254603)) (lf 133603213598867) (lf 63228026216531) (lf 134156727894194)) (node (node (lf 118209782145159) (lf 13087752250) (lf 118209782145159) (lf 118209782145159)) (lf 11585104751533025091634) (lf 14564384921) (lf 68727732084845)) (node (node (lf 1368103) (lf 15436914790) (lf 1368103) (lf 1368103)) (lf 1153027619828400288) (lf 17248788689) (lf 3522863)) (node (lf 15906349229) (lf 120410416455883) (lf 1925227) (lf 3539307))) (node (node (node (lf 113811198713999) (lf 1335363) (lf 113811198713999) (lf 113811198713999)) (lf 16443220149) (lf 5973385299) (lf 9150688575524852891828)) (node (node (lf 102814874558603) (lf 15369502784) (lf 102814874558603) (lf 102814874558603)) (lf 68723839311931) (lf 12765696389844770185290) (lf 1153060609204256988)) (node (node (lf 127005875298439) (lf 138554572243056) (lf 127005875298439) (lf 127005875298439)) (lf 1876169) (lf 106994141352965631956762658) (lf 3440961)) (node (lf 96768768655502) (lf 6241787981) (lf 1941613) (lf 3424633)))) (node (node (node (node (lf 1335435) (lf 95667175669776) (lf 1335435) (lf 1335435)) (lf 132504104607919) (lf 114912858300559) (lf 62129722695761)) (node (node (lf 14161191059) (lf 13087653934) (lf 14161191059) (lf 14161191059)) (lf 35737953558553) (lf 103367511432038939215052822) (lf 66528305946681)) (node (node (lf 6308741142) (lf 16913031292) (lf 6308741142) (lf 6308741142)) (lf 9298023808193998979228) (lf 14832853149) (lf 17249018049)) (node (lf 32438747504683) (lf 7896134315035445444742) (lf 128108608643239) (lf 3408215))) (node (node (node (lf 7305658333200028598407) (lf 105563317338136) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 63225878470707) (lf 14027448521) (lf 1990771)) (node (node (lf 3691192343) (lf 113261912113206) (lf 3691192343) (lf 3691192343)) (lf 136901614297257) (lf 1777753) (lf 9445854496202495295672)) (node (node (lf 1859747) (lf 131955757547606) (lf 1859747) (lf 1859747)) (lf 11806208975238779568176) (lf 1827031) (lf 3260709)) (node (lf 8633859947400709554314) (lf 14027399305) (lf 132506789404873) (lf 3342691))) (node (node (node (lf 11476885643) (lf 113260167282716) (lf 11476885643) (lf 11476885643)) (lf 1482805) (lf 133605092925651) (lf 2007157)) (node (node (lf 10330573028832560988180) (lf 15369453626) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 103916399648923) (lf 14564368537) (lf 68727329366077)) (node (node (lf 56628540203047) (lf 16644874360) (lf 56628540203047) (lf 56628540203047)) (lf 680003) (lf 14564335777) (lf 3408183)) (node (lf 26941189349415) (lf 120410282221707) (lf 13355992207901063921738) (lf 3441009))) (node (node (node (lf 927820697673220230) (lf 14362632278) (lf 927820697673220230) (lf 927820697673220230)) (lf 34638441930775) (lf 7852499029) (lf 8121147495)) (node (node (lf 120409073868939) (lf 133053792796736) (lf 120409073868939) (lf 120409073868939)) (lf 68723839311917) (lf 121510733373595) (lf 1139544861982818492)) (node (lf 8486322024707295297670) (lf 1026937276964864194) (lf 8929260084949279064226) (lf 3178821)) (node (lf 35737416622121) (lf 15906480331) (lf 68727060930605) (lf 3187075)))) (node (node (node (node (lf 873787397950750854) (lf 13087408144) (lf 873787397950750854) (lf 873787397950750854)) (lf 106114751733905) (lf 936862535504150670) (lf 1657386792527921200)) (node (node (lf 12013756563) (lf 11677769774) (lf 12013756563) (lf 12013756563)) (lf 66524816023605) (lf 119311441748119) (lf 13872496543862660726840)) (node (node (lf 10805780625) (lf 15369617486) (lf 10805780625) (lf 10805780625)) (lf 532543) (lf 16980353229) (lf 3162371)) (node (lf 58827026554891) (lf 1646665) (lf 127558852821158) (lf 3342681))) (node (node (node (lf 756688309946753158) (lf 119856968712216) (lf 756688309946753158) (lf 756688309946753158)) (lf 102816619602099) (lf 16174948557) (lf 111830139851395719213367346)) (node (node (lf 5838659591) (lf 15369420854) (lf 5838659591) (lf 5838659591)) (lf 106115288604825) (lf 66526426865689) (lf 8389615675)) (node (node (lf 1482915) (lf 14630559834) (lf 1482915) (lf 1482915)) (lf 106115557171377) (lf 14967038159) (lf 3309863)) (node (lf 4094042157) (lf 1663051) (lf 136905372803273) (lf 3457383))) (node (node (node (lf 95118293049483) (lf 11677319203) (lf 95118293049483) (lf 95118293049483)) (lf 7852236853) (lf 133605361377491) (lf 68727597867061)) (node (node (lf 119307817394327) (lf 133053390143546) (lf 119307817394327) (lf 119307817394327)) (lf 103366643826858) (lf 9150562459341049888920) (lf 14020088513050675347516)) (node (node (lf 96218610196615) (lf 136354877866086) (lf 96218610196615) (lf 96218610196615)) (lf 1728707) (lf 999920078052524192) (lf 3359035)) (node (lf 1360121175480811558) (lf 129206509461643) (lf 130307900334283) (lf 3359091))) (node (node (node (lf 1187857) (lf 1876131) (lf 1187857) (lf 1187857)) (lf 93696104730988573316399126) (lf 14295916693) (lf 7986896983)) (node (node (lf 51131384569877) (lf 14362001475) (lf 51131384569877) (lf 51131384569877)) (lf 106115557187757) (lf 999920078253867162) (lf 974943)) (node (lf 7046766631) (lf 56630151012359) (lf 893029) (lf 3342661)) (node (lf 62125695688721) (lf 14832738445) (lf 139104127639757) (lf 3416479)))) (node (node (node (node (lf 9597689991) (lf 131951059927056) (lf 9597689991) (lf 9597689991)) (lf 8855234388183685070992) (lf 1712209) (lf 141303419347121)) (node (node (lf 15944596496403) (lf 131953073193006) (lf 15944596496403) (lf 15944596496403)) (lf 66524279021593) (lf 122609976631447) (lf 141303956185273)) (node (node (lf 1335331) (lf 133054732320846) (lf 1335331) (lf 1335331)) (lf 4228309039) (lf 1826911) (lf 3350935)) (node (lf 102815948431499) (lf 5973352521) (lf 127008761233574) (lf 3473755))) (node (node (node (lf 1138699) (lf 10469269532) (lf 1138699) (lf 1138699)) (lf 133603213615283) (lf 8855378520966094717072) (lf 134706483716275)) (node (node (lf 100615582834823) (lf 133053121708086) (lf 100615582834823) (lf 100615582834823)) (lf 9150418326558640242840) (lf 136903762043093) (lf 8255266907)) (node (node (lf 1482925) (lf 131956025983066) (lf 1482925) (lf 1482925)) (lf 141300197695665) (lf 14966988961) (lf 3408175)) (node (lf 15906218155) (lf 58829979639883) (lf 9150666052579048063144) (lf 3391851))) (node (node (node (lf 96216999387275) (lf 12483584058) (lf 96216999387275) (lf 96216999387275)) (lf 12685090997) (lf 8043744303020015894674) (lf 139104664576213)) (node (node (lf 7969822190145161576584) (lf 13087801408) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1548349) (lf 51133398278219) (lf 141304224719037)) (node (node (lf 127004935774343) (lf 136355146301546) (lf 127004935774343) (lf 127004935774343)) (lf 1679555) (lf 1153042465383121056) (lf 3522875)) (node (lf 96218744414351) (lf 8634058123378647646346) (lf 129758144512170) (lf 3539315))) (node (node (node (lf 114910844559497) (lf 16241680498) (lf 114910844559497) (lf 114910844559497)) (lf 828762948696850582) (lf 14832803989) (lf 7986667575)) (node (node (lf 8117414157133615939732) (lf 1597541) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 139100906021045) (lf 68725718605909) (lf 2105567)) (node (lf 11342766217) (lf 127007486189767) (lf 2007269) (lf 3359055)) (node (lf 62126769446929) (lf 44535523139655) (lf 132507057627309) (lf 3359103))))) (node (node (node (node (node (lf 1335431) (lf 3506559) (lf 1335431) (lf 1335431)) (lf 97318524493969) (lf 1504253957957607494) (lf 9298226494919463764140)) (node (node (lf 5570224147) (lf 102266258800686) (lf 5570224147) (lf 5570224147)) (lf 100617260679318) (lf 103367511432038939215151174) (lf 66528440295481)) (node (node (lf 770070) (lf 16241942642) (lf 770070) (lf 770070)) (lf 106115557073053) (lf 14832853205) (lf 17249050817)) (node (lf 15637881001) (lf 118211393151111) (lf 13208400238713586335782) (lf 3162451))) (node (node (node (lf 11208417415) (lf 95667712540696) (lf 11208417415) (lf 11208417415)) (lf 32439284441139) (lf 62127843385361) (lf 1153054011597586608)) (node (node (lf 954862087519248530) (lf 105565330604086) (lf 954862087519248530) (lf 954862087519248530)) (lf 106115288719513) (lf 972895731106496662) (lf 1153058410180837560)) (node (node (lf 1368227) (lf 15369683030) (lf 1368227) (lf 1368227)) (lf 35738356260913) (lf 778327) (lf 3383707)) (node (lf 129204361715851) (lf 15638012103) (lf 66528037642313) (lf 3162467))) (node (node (node (lf 10403045515) (lf 105563585773596) (lf 10403045515) (lf 10403045515)) (lf 6863008549520194945170) (lf 50033618214931) (lf 134156727763122)) (node (node (lf 819738705199775878) (lf 113262180548666) (lf 819738705199775878) (lf 819738705199775878)) (lf 11585104751533025091626) (lf 136903762043081) (lf 68727732084797)) (node (node (lf 30239724216359) (lf 15705350250) (lf 30239724216359) (lf 30239724216359)) (lf 1597507) (lf 14832771233) (lf 3162419)) (node (lf 15906218125) (lf 129206509478091) (lf 59930565173323) (lf 3285391))) (node (node (node (lf 113811198697611) (lf 1597603) (lf 113811198697611) (lf 113811198697611)) (lf 9002857885867424759956) (lf 6241820755) (lf 9298262528114529304756)) (node (node (lf 120407060603019) (lf 126456722931776) (lf 120407060603019) (lf 120407060603019)) (lf 68723570860085) (lf 12765696389844703002698) (lf 1153060609204256956)) (node (node (lf 6715398561535624495238) (lf 136355683172466) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 1745101) (lf 106994141370980030466244642) (lf 3473729)) (node (lf 96218677297294) (lf 7315628109) (lf 68727060930667) (lf 3449251)))) (node (node (node (node (lf 1597579) (lf 100065222246416) (lf 1597579) (lf 1597579)) (lf 132503030849681) (lf 113813078204559) (lf 62129722695729)) (node (node (lf 10403111059) (lf 113261375242286) (lf 10403111059) (lf 10403111059)) (lf 66524816023607) (lf 103367511432038389123694614) (lf 13872496543863466164312)) (node (node (lf 10805813401) (lf 117661569302606) (lf 10805813401) (lf 10805813401)) (lf 4362592315) (lf 139103053766869) (lf 2105585)) (node (lf 58827026571307) (lf 8486430125394151096454) (lf 128108608413863) (lf 3424599))) (node (node (node (lf 13745036271623) (lf 13087473688) (lf 13745036271623) (lf 13745036271623)) (lf 92484965266054652776169490) (lf 132505178595529) (lf 65428794531939)) (node (node (lf 5838675991) (lf 117659958689846) (lf 5838675991) (lf 5838675991)) (lf 136901614297241) (lf 66526426882133) (lf 8389615731)) (node (node (lf 10773348927599370633250) (lf 133055269191766) (lf 10773348927599370633250) (lf 10773348927599370633250)) (lf 1441187619047702584) (lf 1827023) (lf 3309861)) (node (lf 8633913990596238000266) (lf 15638143177) (lf 132506789404841) (lf 3359079))) (node (node (node (lf 13624369291) (lf 117658213859356) (lf 13624369291) (lf 13624369291)) (lf 4094074931) (lf 118211795902611) (lf 68727597867123)) (node (node (lf 10330573028832560988168) (lf 126456320278586) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 103916399583387) (lf 16711885001) (lf 68727329235005)) (node (node (lf 88858040197222780681601030) (lf 16913309820) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 811075) (lf 17248755873) (lf 3424567)) (node (lf 11142112670088899674150) (lf 129206375243915) (lf 13355992207901063921706) (lf 3457393))) (node (node (node (lf 927837190414786698) (lf 14630469667) (lf 927837190414786698) (lf 927837190414786698)) (lf 93696104730989123407855654) (lf 14564368595) (lf 8121147479)) (node (node (lf 837755303000948874) (lf 136352327729216) (lf 837755303000948874) (lf 837755303000948874)) (lf 68723839311901) (lf 120410684874907) (lf 1007735)) (node (lf 1384489) (lf 1630279) (lf 8929278099347788546210) (lf 3195205)) (node (lf 62125695688745) (lf 14832771277) (lf 139104396091627) (lf 3219847)))) (node (node (node (node (lf 1105927) (lf 113259361976336) (lf 1105927) (lf 1105927)) (lf 132504104607913) (lf 999913480378728590) (lf 1657386792527724592)) (node (node (lf 14161240211) (lf 15369355310) (lf 14161240211) (lf 14161240211)) (lf 66524279119897) (lf 122610110881943) (lf 141303956283577)) (node (node (lf 12953329817) (lf 126457662455886) (lf 12953329817) (lf 12953329817)) (lf 4228341815) (lf 14832738461) (lf 3260675)) (node (lf 90067113590792198824411146) (lf 5436416071) (lf 1044962122311188646) (lf 3359067))) (node (node (node (lf 900803498022609030) (lf 15369175064) (lf 900803498022609030) (lf 900803498022609030)) (lf 100617462112403) (lf 14027432081) (lf 111830139851395719213236274)) (node (node (lf 5838921751) (lf 126456051843126) (lf 5838921751) (lf 5838921751)) (lf 136902151184553) (lf 66526426767385) (lf 8255332459)) (node (node (lf 1417385) (lf 15369715802) (lf 1417385) (lf 1417385)) (lf 106115557171361) (lf 14967087313) (lf 3326247)) (node (lf 11879686315) (lf 50033081294923) (lf 136905372803241) (lf 3506535))) (node (node (node (lf 774704907479523466) (lf 11678277678) (lf 774704907479523466) (lf 774704907479523466)) (lf 12416622771) (lf 120410953375891) (lf 139104933028083)) (node (node (lf 7969714099905612644488) (lf 136351925076026) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 103366643826842) (lf 1794139) (lf 14020088513050675216444)) (node (node (lf 127005338443943) (lf 138553901154406) (lf 127005338443943) (lf 127005338443943)) (lf 1859779) (lf 1153043565163249824) (lf 3391803)) (node (lf 97318524510375) (lf 129207314768011) (lf 130307900334251) (lf 3391859))) (node (node (node (lf 97317584773263) (lf 15436374118) (lf 97317584773263) (lf 97317584773263)) (lf 101717107957927) (lf 14832836821) (lf 7986896951)) (node (node (lf 103914654638235) (lf 14362894422) (lf 103914654638235) (lf 103914654638235)) (lf 106115557187741) (lf 999920078253801626) (lf 974911)) (node (lf 3825606697) (lf 56630687883271) (lf 1876195) (lf 3211591)) (node (lf 62126769446957) (lf 15906480269) (lf 139104127639725) (lf 3441021)))) (node (node (node (node (lf 11208302727) (lf 133050571571216) (lf 11208302727) (lf 11208302727)) (lf 8855301943827497320592) (lf 62127843434573) (lf 132507057660081)) (node (node (lf 29139004497941) (lf 133052584837166) (lf 29139004497941) (lf 29139004497941)) (lf 106115288719541) (lf 118211661586583) (lf 141303956054201)) (node (node (lf 319523) (lf 136353267253326) (lf 319523) (lf 319523)) (lf 516151) (lf 6376087639) (lf 3416479)) (node (lf 129205167038635) (lf 7047094345) (lf 1908841) (lf 3490139))) (node (node (node (lf 5033517067) (lf 10940022812) (lf 5033517067) (lf 5033517067)) (lf 102816619585683) (lf 1728595) (lf 134706483585203)) (node (node (lf 118207768879239) (lf 136351656640566) (lf 118207768879239) (lf 118207768879239)) (lf 9150449853405299277976) (lf 119311441764505) (lf 8255266875)) (node (node (lf 1876141) (lf 133055537627226) (lf 1876141) (lf 1876141)) (lf 1153027620096901296) (lf 14832836817) (lf 3440943)) (node (lf 12685025453) (lf 50033081278475) (lf 8855486620552901755048) (lf 3441003))) (node (node (node (lf 113809185431691) (lf 12885426211) (lf 113809185431691) (lf 113809185431691)) (lf 12416622741) (lf 8929188018558074372242) (lf 134706483601589)) (node (node (lf 7969822190145161560200) (lf 113262583201856) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 35738222026805) (lf 52232909905995) (lf 141304224653533)) (node (node (lf 100617059360903) (lf 138554169589866) (lf 100617059360903) (lf 100617059360903)) (lf 1745091) (lf 1859683) (lf 3350935)) (node (lf 792729753094504590) (lf 1679437) (lf 129758144315562) (lf 3211639))) (node (node (node (lf 7674638247921714299016) (lf 16643981347) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 101167352135846) (lf 16443416725) (lf 113038991888536552793096246)) (node (node (lf 8117414157133615939724) (lf 1876163) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 103916399599773) (lf 68725718605901) (lf 2097374)) (node (lf 15637749927) (lf 113812943986823) (lf 1892455) (lf 3408207)) (node (lf 106114751783085) (lf 52232238784587) (lf 139104127393965) (lf 3383707))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22224b6c4550941 0x204a4b7c1f503fa 0x25be4b7880d03e6 0x25c61a4834f0b09) (w 0x25ce140863f0949 0x25d608f81250b0d 0xdb24b9c6fd12e5 0x19e449849778752)) (q (w 0x25ee336858492f3 0x1eba4bec96f0c31 0x1ffc3b0497f8ffe 0x260e04782d69303) (w 0x10ae032842b082d 0x1ed434887230fd1 0x1da63928768930b 0x1d944c3c7e70fc9))) (q (q (w 0x1f324c5c6911313 0x263e3f2898d8fce 0x164a4c8c1fd0665 0x13241b649938ad2) (w 0x26563ff873a8993 0xc4444249978fc2 0x19b434749998626 0x1ff437d499b8b42)) (q (w 0x1ffc3f0499d8e4e 0x1c843f28692933f 0x268e3ff87fc9343 0x16144d2c97f0fc1) (w 0x269e33685a11336 0x1cba4d4c7ff0ea9 0xd6409787730f46 0x26b64ce87e09357)))) (q (q (q (w 0x524d7c7230f69 0x268c3f049b18486 0x26b64d6899a9347 0x1f8434849b38cda) (w 0x1cee4c0873a936b 0xb224cfc99f0e95 0x1bec400871f0eae 0x26de1e884f08e3f)) (q (w 0x10624dcc17f0b85 0x12c00a49bb8042 0xfa44bb49bd8042 0x524e0c419137f) (w 0xdec1c3836d0792 0x27163ff87c89387 0x164414349c78ffa 0x79a4e4c2430c96))) (q (q (w 0xc5408549cb834a 0x273e1208280939b 0x274605e815f0509 0xb524e9c9950f91) (w 0x7cc19949d58482 0x276640386fa93af 0xa1a4edc0b70211 0xc7c45349dd828a)) (q (w 0x278605f84a893bf 0x278e336866f1251 0x25e64f1897912a9 0x278e450866f1121) (w 0x2796337867d117d 0x27944988671115d 0x27064e0841a93cb 0x56c2cd818704fd))))) (q (q (q (q (w 0x25f62d0897c93cf 0x221a4f4c19303a1 0x524f5c313061e 0x10624f6c12b048a) (w 0x1d1a4f7c6fd0866 0xa3c13747478fda 0xe9c2c785c093e3 0x27d61e4841093e7)) (q (w 0x19a24fbc2e50659 0xb9c36a49f984c2 0x16a430a49fb8caa 0x7c01d41ef83de) (w 0xe8c1d484a88077 0x27fe4e287ae93fb 0x1a54500c98f0c29 0x19b42f385a11407))) (q (q (w 0x78c02585de940b 0x282612b8246940f 0xb0c505c9a90ec1 0x26fa506c2e5065e) (w 0x155c2ac8a0f88de 0x284629584f709ea 0x50a509c1610b29 0x10c42ad4a158562)) (q (w 0x23dc4368014942f 0x286e39387f09433 0x1e0a50ec30f0661 0x101c4028a1f8fa2) (w 0xae426986ac9443 0xae62bc857d129a 0x1d0c356c7a50f09 0x1d3e390874e8e87)))) (q (q (q (w 0x288e3f987f50ec5 0x39c00a4a258662 0x39400a40e381c6 0x1ffc3cb4a2781c2) (w 0x28ae3fa87569453 0x231442e80e31195 0x23ec4388014945b 0x3a407080e510e3)) (q (w 0x28a43f848fb945a 0x220c4868014945b 0x23744308014945f 0x231442e80149463) (w 0x28d638e87749467 0x144451bc42d06d9 0x1c142ab855b0a2a 0x28ee1c284109473))) (q (q (w 0x1bea51bc509146d 0x14441b64a3d9006 0x70c1a14a3f8a2a 0x290e18486eb1483) (w 0x132250ac2b51429 0x5840f044c9897e 0xf5c22d8014948b 0x14ac28584f709ea)) (q (w 0x1d063918740948f 0xdb2524c76703a6 0x239446f8a4b8852 0x293e2938932949b) (w 0x3ba528c527121d 0x2382529c00f0026 0x14a45284a558a4e 0x21d643a801494a3)))))) (q (q (q (q (q (w 0x295e1a9835509e1 0x1a4a52cc7ff0e95 0x29643b04a5b9312 0x15ec2be86e494bb) (w 0x156427889bf14bf 0x1e3a4dfc52b0a16 0x1ffc3c54a618fce 0x52532c7e114c7)) (q (w 0x2012533c8ab10b6 0x1c943a24a698fa2 0x1e0653087808e8b 0xc24535c1ff0685) (w 0x22bc147893094db 0x1fd43f94a6f91c2 0x29ce0bf814294e3 0x50a53ac9810f15))) (q (q (w 0x216c44282f3040a 0x216e0df88a5116a 0x220c45181ff0285 0x1abc36b4883929e) (w 0x220c10288a294ef 0x249c43681429107 0x15ec2be86e690db 0x29ee18f888494f3)) (q (w 0x1c743984a7d8642 0x19c0f3471d825e 0x29fe38286fe8e63 0x54540c04703cd) (w 0xb6416a809504ee 0x14b437f4a838332 0xcfc0db82d4950b 0x196c5394a8785ea)))) (q (q (q (w 0x49c35386ab0afa 0xb5c02682d494e7 0x2a2e22b84a49513 0x2a36093812b050d) (w 0x12aa547c1a503c1 0x177a548c35106aa 0x25400a4a93834a 0x2a5e106833e952b)) (q (w 0x1df254cc7070dfd 0x15a42ee4a9b9436 0x2a7e29786fe953b 0x1e62550c7ff0ef9) (w 0x2a963c68aa38fea 0x12342c489af0f21 0x9940c28142954f 0x2aa60df86a70d56))) (q (q (w 0x2aa4093812b04fd 0xd1434084d30572 0xa9c38981170682 0x11f407c80a68573) (w 0x149c44840f984c6 0x1044025806a84c7 0xd441c8406b8832 0x2aae29389269553)) (q (w 0x10441a983eb06d9 0x2abe2148aad8ab2 0x221a07cc08b01f1 0x223a558c3210636) (w 0x148c4914ab38a52 0x10a420b4ab58a4e 0x541b680670792 0x2ae61e984f0956f))))) (q (q (q (q (w 0x23da55dc1610b35 0x5840f34abd8a4e 0xb941718852957f 0x23bc2d088ea85c7) (w 0x228a429c70b0e1e 0x2222560c84105de 0x1672561c3150642 0x2ada562c35106ae)) (q (w 0x250255bc44b08ae 0x16842c44ac78a46 0x247e294891e9593 0xb62565c5271261) (w 0x52540c1a31502 0x52566c857111a 0x52546ca91151a 0x190a434c8f310d2))) (q (q (w 0x78a479c5770afa 0x2b460338acf8346 0x18aa569c12702d1 0xeac2e04ad582fe) (w 0x79256bc6290c4e 0x24ba56cc153040a 0x201a56dc6790ce6 0x8d416a4add8f4a)) (q (w 0x15f43524adf85e6 0x8fc1404ae18af2 0x18aa572c0b915c7 0x1f3a573c3a9075e) (w 0x2bae30c8ae98e46 0x3c02785df0add 0x6e40e285de95db 0x15ec1f8860895df)))) (q (q (q (w 0x2bce3ff87ba95e3 0xe2420c4af58fc2 0x4dc09e82bc95ef 0x2926524833295f3) (w 0x1f6257dc9d30c29 0x27143dd47d98fce 0x2bfe57a869095fb 0x1d84580c7ff0fa9)) (q (w 0x2c1639287dc9607 0xb210cc1810431 0x288c197402d870e 0x2c2657987f0960f) (w 0x2c043e44b0b8b9a 0x1f5c3fa874c961b 0x286e50d87d4961f 0x1742588c7e10d29))) (q (q (w 0x1fda589c61715fa 0x1c863f286d70e42 0xb5a58ac57b0c0d 0x1f8a58bc25704ba) (w 0x1a443698b1994e2 0x2c760db81429637 0x1c52505ca0b0589 0x439587158fda)) (q (w 0x63e0c78195025e 0x1f5a58fc2dd05ad 0x2c043f04b218fea 0x18d458782709647) (w 0x1ec2592c6f90de2 0xcc23ebc7d70fea 0xe8c5544b278ec2 0x26864d087f69653))))))) (q (q (q (q (q (q (w 0x1eee39387bb0b9d 0x894393874b04e1 0x29c43e5474b8fc2 0x2cb632786369657) (w 0x2ca620d8b29082d 0x2222597c1b7035d 0x412598c885051e 0x2b40824b338152)) (q (w 0x840478014966b 0x1c96392875c966f 0x15b609685770ad9 0x1d4259cc9a90fe1) (w 0x13c2f14b3b8e46 0x17942ee4b3d809a 0x178a59fc6d50316 0x1a525a0c0490096))) (q (q (w 0x27143be4b438b42 0x1c8e3918766938b 0x1f3a5a2c02b03c9 0x2d1e19987238e46) (w 0x2bec0e84b498c2e 0x2d2e23c866495f7 0x29761978a5d04e1 0x1f025a6c0eb09e9)) (q (w 0x2d463ad8b4f8fa2 0x2d4e0dc81bf03c5 0x1ed25aac17903c5 0x1fd43de4b3b9676) (w 0x173a3a6c74d0f7b 0x7425a8c2c716a2 0xd5427c49d393a6 0x1fb43c34b5786a6)))) (q (q (q (w 0x1e1e1ac84490eda 0xf0c3b687ed0ef1 0x193c490477986b2 0x28de2838a3696b3) (w 0x154a5adc5570ab6 0xb6c42e4b5d8862 0x264242ec0150252 0xbe437449918df2)) (q (w 0x22740f8881c96bf 0x20760e581f303e3 0x2d0a0f8c96f03e1 0x179c36c4b438dea) (w 0xdec25d836c96c3 0x115c5b1c4ab094a 0x238c1e983c5002a 0x239446e851d0a46))) (q (q (w 0xf4c4714b6590c2 0x30c5188b678a46 0x2dae29188e296d3 0x2d9652a8b6916c9) (w 0x2d945b4c52911bd 0x13041bd84a896cb 0xdb41e28b6a96db 0x12a4255846f0982)) (q (w 0x295428e802b16df 0x239446e8b65004e 0x29325b2c52911be 0x23741fd841313fa) (w 0x12ac237802316ca 0x295428e802b0952 0x13e25b8cb69004e 0x179c30b4b7388aa))))) (q (q (q (q (w 0x2dde3f387b296eb 0x29325bcc3850835 0x2dee46f88dd085a 0xdb45bec50909ed) (w 0x2dfe208844b06f6 0x2dfc5c0c047082d 0x115c2258a3116f6 0x2dfe46f88e511ba)) (q (w 0x1424209837b06d9 0x2e0e27c8ab9008e 0x13c25c2c50906d9 0x14242784b878a0e) (w 0x540618b631713 0x2dea5c1cb871706 0x238c5bf8b83170e 0x2dc429488df0a46))) (q (q (w 0x239446e851d16ca 0x2e1a5b2ca5510c2 0xfec5bd8b6b0a3a 0x9c01584aa96e3) (w 0x2e2e23b836c9707 0x2e361f789fd094a 0x238c5c38b8906d9 0x2374208837b0a46)) (q (w 0x147452a8b7111ca 0x8c015841296e3 0x2dc65b88b68971f 0x2c163a98b050c71) (w 0x10425c8cb6d11bd 0x237c5bd8b9386f6 0x29542258b6a972b 0x2dfc5b54b9796e2)))) (q (q (q (w 0x147446f8b7b171e 0x14a45cb8b7114aa 0x13d404784a496e3 0x541b684bb0a0e) (w 0x238c55b83d3078a 0xe141bd816d0a46 0x218447288dd0a3a 0xac5b88b6514aa)) (q (w 0xf141b6416d96d2 0x128429488df0976 0x239446e851d08ae 0x2dac0b68b7114aa) (w 0x21845b8804b002a 0x13042504ab791ba 0x2adc29188e308ae 0x540b68a550a3a))) (q (q (w 0x23744308b710096 0x2d9604784f4956f 0x2dec25d85070946 0x238c46f84570832) (w 0x295428e85230a52 0x218400a8ab702da 0x237c5b88b6711ba 0x283c2544ab78a52)) (q (w 0x239446e851d1706 0x9c0b68b7114aa 0x5b428e8419156e 0x5b65b48ab70046) (w 0x189431481850b81 0x12ec260836c941f 0x2d9e1c384aa956f 0x28c425483b10059)))))) (q (q (q (q (q (w 0x112c22b89c306da 0xf4c43088e511ba 0x237428e8b63078a 0x237c1e2816d11ca) (w 0x133c1b6402d8a52 0x2dac0168a548763 0x270e5918692805b 0x237428e8b6f14a9)) (q (w 0xb6016840f11ca 0x2da25b7c137057d 0x14a45bd402d805a 0x1a4c591863696e3) (w 0x104c5b44b7f8c9e 0x1f543194b8396e2 0x104446f47d58e4e 0x2dc4016851d0a52))) (q (q (w 0xb428e84f10896 0xdb25b8cb6b14aa 0x14245b54b9788e2 0x237428e84a9156e) (w 0x2dc652a8b7111ca 0x1a8c35582610ccd 0x29542948b909733 0x141c284836d0a3a)) (q (w 0x2e4647188e511ba 0x20b41438b35114d 0x25c04a84a5098a 0x940238a3114aa) (w 0x5b437c851d082e 0x5b65b48b71005a 0x238c0b68b9109ed 0xb6291802d0a3a)))) (q (q (q (w 0x87a0b6c4b30d25 0x2d4210fc221026e 0x2d8a110c6f90de2 0x237c5bd84290896) (w 0x2954291852911c6 0xb447288dd0a3a 0x12842748b94805b 0xdb428e83fb06f6)) (q (w 0x23942848ab70a0e 0x158447448a791ba 0x229e4538b68966b 0x2adc52683c50825) (w 0xa425084c10976 0x237459b808f1462 0x218646f886111ca 0x13d2526c40b0941))) (q (q (w 0xb428e852910c2 0xf4c5b44861914e 0x229c28e84f3166f 0x13c2784b5190c2) (w 0x229c28e886116a2 0x13c0238b8290c3 0x2cdc27b4b518a3a 0x127c453851d16a2)) (q (w 0x229e430844b005a 0x14a446f8b7b0831 0x112c4538a310042 0x1474430849f0126) (w 0x29643e4402d805a 0x162459d827290c3 0x167c32686a2914f 0x1a9c0c385be966f))))) (q (q (q (q (w 0xb45b54b3b8d46 0x1bc458586d8805b 0xb60168a549617 0x292a52ac1670b29) (w 0x7145204a4b885a 0x10c42084a4195e2 0xa040bd8ad296a3 0x525b5c28716d3)) (q (w 0x24da412c82f104a 0x1b625b8c9150a42 0x1db2393c7270fe2 0x1c561ac80010e2a) (w 0x28404e8033005e 0x19a2017c0cd019e 0x52019c6e304ca 0x10e41b6409d8262))) (q (q (w 0x4c612082868143 0x1b8e2ad83ef0aad 0xb625bdc24105b5 0xea42ab4b8385ea) (w 0x11e43724b918ab2 0x223c2928890972b 0x2e6e39282c48a4b 0x2e76448851f1125)) (q (w 0xe322b5c5770ad5 0x5ec0a14b9f874a 0xa04143825d033e 0x2e8612082d705b6) (w 0x190a264c4c913c1 0x114427a89e188f6 0x282e5058a1c9747 0x226c4498a471145)))) (q (q (q (w 0x223435f86c10d6a 0xf442084a4790ae 0xdcc4478a4b174b 0x225c44685691132) (w 0x4225d3c52b06de 0x1ba25d4c6f10de6 0x61c3534bab8a16 0x31400a4bad8d46)) (q (w 0xfac27a4baf8186 0x2bc0844bb189f2 0x192a5dac5271767 0xc6c0854bb78482) (w 0x46421b85589773 0xc414e80ce9777 0xedc1df87148063 0xeac1d1859a977b))) (q (q (w 0x13c402783da977f 0x7140a14bc189ea 0x1a9c5d686e504ba 0x2f16177832e9787) (w 0x181a52dca5b065d 0x266437d460787e6 0x13843938796978f 0x1c4410b86268e4f)) (q (w 0x1ac42f385cc9793 0x2d462978b509797 0x2f3637e85ab0c55 0x1c525e7c31b0211) (w 0x121c05984418882 0x111c2204715891a 0x16142d1814e8883 0x1e742714bd18b16)))))))) (q (q (q (q (q (q (q (w 0x1cd45e887b50fa2 0x2ef438c84690f46 0x2d422087150002 0xefc1b986790a52) (w 0x1e0c20343bf876e 0xdcc2948a208e2b 0x1344266836c9443 0x7a42cf862a89a3)) (q (w 0x2f4614d83330d2a 0x2821d8c4cb0761 0xef427240a1886a 0x70c3034bd38d7a) (w 0x1bea5eac62b0c4a 0x1f244038615064e 0x1e5c3cf87ff0f4a 0x1e72193c4e10e4e))) (q (q (w 0xb523e0c7c10fa2 0x12aa5ebc25b04ca 0x79a5ecc535070a 0x1c141864b5596aa) (w 0x8c0354bdb8e26 0x13c5c0406b8832 0x209c14d86949703 0x2f7e56186fa97bb)) (q (w 0x1a543f287e71006 0x18525f0c8890536 0x1cbc09785a303f6 0xbb41ac87730f46) (w 0x1b4c36c846b04aa 0x191212ac7c90fe2 0x26644f5846b8482 0x94c328832f113e)))) (q (q (q (w 0xbac36a82eb0c9a 0x7dc14a812e84a7 0x168e198832f03f6 0x1acc44f84551125) (w 0x1b8430446518d5e 0x4dc0bc82d90c56 0x96c37e8167048e 0x2f8e2fb86688dc3)) (q (w 0x56c13b81430d56 0x190c325825b0dc2 0xe9c1d1845d0b2a 0x1bf41c68b9f06c6) (w 0x170a370c5690bba 0x19640a18be58be6 0x1a9c5f24be78cbe 0x11bc11c82770286))) (q (q (w 0xdb45f386430c8a 0x11725f2c17f0dfa 0x50a5f4c88d0a5a 0x190c325825b17c6) (w 0x2f941b185b117d2 0x164c2ce817f02ce 0x15a4446889710ae 0x2f8c29686e097c7)) (q (w 0xf541eb83cf009e 0x225c42b85e30bba 0xf3e0058569111a 0x192c0d4865f048d) (w 0x215c2b483cf0c86 0x12fc41346e18016 0x2f8e05480ad094e 0x4325f2c2250c8d))))) (q (q (q (q (w 0x2fae18f8be98a3a 0x22444edc31f13b5 0x2f963268be497db 0x14745f1cbe30219) (w 0x2fa25f7c885063e 0xc7c5f78891016e 0x2234370838f110a 0x2f8e18f8be28dc3)) (q (w 0x1074211862b1139 0x17bc4514be98dfa 0x2fae05b8bea97df 0x95c5f8c5f30285) (w 0x2fce3538bad1676 0x2fbc44e4bf58dfa 0x2fde18f810897df 0x1b8429a8beb1121))) (q (q (w 0x2ed441346e1910a 0x1acc2d08bee97d7 0x201c3db86fb12f6 0x2fe60d48b7a97df) (w 0x56c5fdc5af0b29 0x197c32e81430c12 0x15a41e786430342 0x6861b3889710ae)) (q (w 0x196432383b117e9 0x22341b3889710ae 0x2ff637081a117eb 0x16142c585a5029d) (w 0x1e8c3d587350ace 0x2d405980010e32 0x200c3f387b30212 0x222c5238ab10df6)))) (q (q (q (w 0x1714316889510aa 0x221c33c803d0a3a 0x2284448888f06e6 0x9a45fc852f17fa) (w 0x1b840d088990a5a 0x2ece5d98826948f 0xd1414081170191 0x18240a18217054a)) (q (w 0x197c32e8aef061a 0x289c120864705aa 0x1cd2513c6fd06ce 0x5d40a787190f46) (w 0x2cc2c585850002 0x1f9c5e787b3016a 0x2ac436086fb1006 0x14ac4498a27110e))) (q (q (w 0x225c42b88551116 0xf4005851d111a 0x178c2af867904d2 0x22444478373009a) (w 0x291c29781a11132 0x1bea0bac6e10a5a 0x1fd440081a1863e 0xb6416e86d50fe6)) (q (w 0x147442b8885048e 0x2102370c8a10cda 0x140416e87198202 0x1fc439ac6d30daa) (w 0x2ac437d87fd0ffe 0x19b435986e117f2 0x11fc23d88a11146 0x193432f86590cba)))))) (q (q (q (q (q (w 0xf3c321864b1132 0x11402785d51126 0x2c0ba83d700a2 0x1e4a0bac51d0bca) (w 0x1b8624686fb15ba 0x27b432585d705b5 0x14d41c78be2944f 0x1bea523c88d0a3a)) (q (w 0x291c5f64add9002 0x6f40d54a478a3a 0x2f8e32585e313da 0x14d45d7838f094d) (w 0x12cc3c9848c894f 0x2e45f788270f4a 0x289c04d8ab10152 0x223400a82430a3a))) (q (q (w 0x2daa04dc66d10ae 0x224c1b9809b011e 0x2244297852b111e 0x196423f88a1094e) (w 0x2214121864708f2 0x157c2b48899148e 0x22340ba801517c6 0x14ac1ec409b90ae)) (q (w 0xd9c04d888d0a5e 0x2f3c443409b82ea 0x564155828482eb 0x1fcc3fa8800894f) (w 0x1b4c523c6fb144f 0x197c5778142979f 0x175c323815905aa 0x2f8e5db82410262)))) (q (q (q (w 0x209a3bac77506b1 0x5640a140d981b2 0x227405482850be6 0x1a4c4cd848d0512) (w 0x1ffc3f387e10f1e 0x1ad437d87fd1006 0x193432f865d1146 0x2ff6336889710ae)) (q (w 0x1acc3ff87f10da9 0x123416e88a30f16 0x2a416a864d0cba 0x9045f185d70c8e) (w 0x179444b8857176e 0x22742538bf097ff 0x2a405785a1104e 0x1e3c3d9848d0b0a))) (q (q (w 0x200c2af82390fce 0x2ff437d86430c8e 0x2ffc4438ab10d82 0x2ff6336889710ae) (w 0x71c36a82e90e31 0x11ec0a188a315de 0x193432f865d08fe 0x1c662f2889710ae)) (q (w 0x50c2d085f31139 0x191c2af82390b0a 0x1fc43d987190c86 0x1ff440187ff0fce) (w 0x3cc55886c10df6 0x2f42538be3110e 0x215c5fe84b3104e 0x19b40028003112e))))) (q (q (q (q (w 0x197445147199126 0x1bec2af86b30c86 0x19b428e880717de 0x2ff65de840897c7) (w 0x123424784b1088e 0x2f8c3d287850f26 0x1c6444280b7063e 0x22441b9852b1126)) (q (w 0x19b4297888f0a5a 0x21544458bf51142 0x5c28e8463112a 0xf62223c8990136) (w 0x14ac1b3888d0a5e 0x111e04d8003088e 0x50c304815d17f5 0x1c66015859482bb))) (q (q (w 0x57409b8be70b26 0x15a4321865f0cba 0x26c2238be386ce 0x16fa04dc89710ae) (w 0x1c243808609026e 0x129413c86ff0d52 0xd9c32c84bd0c8e 0x5d62918174888f)) (q (w 0x2d7225ec55f0bc5 0x2bbc3044b5d8e1e 0x1bfc120870f1512 0x2fd4558810897eb) (w 0x12940548baf0a46 0x225c42b84790cba 0x1ed2084c367111a 0x16844bd86fb14d2)))) (q (q (q (w 0x148c3878a69913a 0x12841b78ab10dfe 0x19b44468897156e 0x2fd644386c11132) (w 0x2fd25fdc0c1104d 0x190c323855f0482 0x225c22388a10212 0x2cea084c09b06ce)) (q (w 0x16fa223cbad17e2 0x4e435386a90e12 0x1bfa354c2471412 0x6f425e4a098e22) (w 0x225c44e8609134e 0x288e51186d8897b 0x2a4442852317ed 0x223444b810916c6))) (q (q (w 0x426449809b06ce 0x2cea5f6cbed1109 0x2fc638584cb16a2 0x2fc25fac7090dfd) (w 0x22341c888970cb2 0x2fde38986fe97e3 0x1bec1928bff9112 0x1a4445186b30daa)) (q (w 0x1bea192c64d0cba 0x90444386c11562 0x1794192864717da 0x1f443f488050ff2) (w 0x22742d086130f9e 0x10745f888a116a2 0x2e741c886790822 0x179444681091122))))))) (q (q (q (q (q (q (w 0x42644988990136 0x244063824102e9 0x2a423c84bf0c8e 0x2fca0bac4ab0942) (w 0x191c25fc70b0996 0x2fb644b88570cb2 0x2fc630989ff0b09 0x2fbc600c7a50f25)) (q (w 0x19e405b831f091a 0x2dc18f86e09807 0x30160d489ec8dc3 0x301e45186b30dc1) (w 0x301a604c5011081 0xdcc33c85210cba 0x157c6014c07911e 0x14844428c070c86))) (q (q (w 0x300e44c888f06e6 0x12f4605c70f0dfd 0x26c1b3864d0cba 0x201418d86fa897b) (w 0x16842c287b50fa2 0x1b046058899113a 0x191c2af8241110e 0x148460184bd0c86)) (q (w 0x2fb445083730cf2 0x22341c781751122 0x22644498109111e 0x201419244bd8136) (w 0x1ffc3e887e10fe2 0x157c2c287af0f6a 0x18242d081bd0bc6 0xd9c2f28897113a)))) (q (q (q (w 0x303660583258cba 0x952607c88f0a42 0x1c4c45188890d66 0x15542ad84fb0a22) (w 0x108c20f880d022a 0x1ffc3e48613083a 0x222c2d085850f5e 0x3046256889510aa)) (q (w 0x304e6088c0b1139 0x209c60786430abe 0x179425e84b10966 0x2fb445083730cf2) (w 0x22341c781751122 0x22644498109111e 0x2c0d541098136 0x1c7c4434175848e))) (q (q (w 0x2ce436c44bd9562 0x2ac435a82e9058a 0x25400a80ed110e 0x22340718841044a) (w 0x11ec451864710ae 0x13e427884fb0a1e 0x38e04d85e50212 0xe3c04883d50029)) (q (w 0x2212084c4a1094a 0x1e0c204450f8dc2 0x1fc4369471f8fa2 0x21043fe85010ffe) (w 0x221418b81010df6 0x25444381c5038e 0x544f686090486 0x225c42b83d516ba))))) (q (q (q (q (w 0x228c35985e5111a 0x1cd6359873497db 0x1bfc60ac7131585 0x200460cc6fb182f) (w 0x13c39a87f30fea 0x2e745f683d9008a 0x179444688930d66 0x11e4326864b06ce)) (q (w 0x1974451847b08fe 0x190c32c88a10cda 0x13d2022c8990baa 0x42402283d7152a) (w 0x190c325847908f6 0x175404d888d10ae 0x263c309404581c6 0x22742d080e39336))) (q (q (w 0x1dac3a947f39132 0x1bec1388809152b 0x2c6058829317db 0x306e25080290949) (w 0xd9c4468897156e 0xdbc20e8410983b 0x17945ae83250fe6 0x11ec23c864d1132)) (q (w 0x30323f9c6591142 0x22843f9888f06e6 0x226433c809b0cb2 0x307e5dc8886981b) (w 0x2e7460686470482 0x1144498c1d1122 0x942084c0d8136 0x1fcc6034c21882e)))) (q (q (q (w 0x2f1a3f9c8990cf2 0x2284444897d138e 0x1bfc603c70b0e26 0x10c4611c433113a) (w 0x2282612cc21083a 0x191c6128c03097e 0x215c60688850fe6 0x19e45ce86b3112e)) (q (w 0x1144498c1d1122 0x308a25fc8990136 0x19e46108b5d083a 0x303a3f9c47b095a) (w 0x1fcc601c88f06e6 0x1fce33c86591142 0x1c2c354823d088d 0x12c460988268d53))) (q (q (w 0xdcc35488a10966 0x191c2af8c25111e 0x225c42b87f30c86 0x19e435980050bca) (w 0x26c0228c1d1122 0x1a42354c4ad1132 0x1f4406d87e90512 0x184c20d87cf003a)) (q (w 0x227419285a106de 0x17946108b5d083a 0x228423d847f0c9a 0x209c05e8c030cb2) (w 0x19e432c88a10966 0x4542aa40db895a 0x1b6420e81f109f6 0x1f243f886130c2a)))))) (q (q (q (q (q (w 0x209c37d87fd0ffe 0x12cc2d089eb05ca 0x1c4c450889d1112 0x221c37f870b0e1e) (w 0x1aa406d86470482 0x2e7433c84bf095a 0x26c2f28c1d1122 0x224c35980451132)) (q (w 0x1bec5cd880881b7 0x228c04d8a7e864b 0x268c34840db81b6 0x1c4c4448b31178e) (w 0x289c36a44bf8dfe 0x27ac354c2e50df6 0x221c37f87131112 0x22742d084bf0482))) (q (q (w 0x228c5ce86b316ba 0x11ec60d88a112f2 0x193423c86590cba 0x17541ec86430c96) (w 0x1794446889301b6 0xc44c809b06ce 0x1c245f940db808a 0x289e05b82708fe7)) (q (w 0x2e1e06d809b170d 0x221425f80b71751 0x27ac35a86a8897f 0x168425f8241110e) (w 0x1c3c389889d1112 0x228c44885250dfe 0x197460d88a112f2 0x192c32684790cb2)))) (q (q (q (w 0x2e1c2ea83d10c86 0x226404d85e501b6 0x1f443c84045808a 0x10c461040db891a) (w 0x1aa608b8340897f 0x221a5c3c2d10355 0xb741748b9b85aa 0x165413d81669753)) (q (w 0x18225f9c56917ce 0x12945f981371816 0x225c5f1809b06ce 0x1974325847910ae) (w 0x2fce02285690c86 0xe340b383d51361 0x2f9c2f185930b2a 0x26c62b48137037a))) (q (q (w 0x16bc2c98b5d0719 0x2fcc4d886090286 0x2f8c04d8367111a 0x11e432f8857112e) (w 0x190c32e864b08f6 0x682022c0450ad2 0x128204dc8850cf6 0x12824d8cc1b071e)) (q (w 0x30841c84be3895a 0x30140d543918822 0x130c59d4be78092 0x148c37d4bf38e16) (w 0x1f444028c171807 0x19b42d0897b0f6a 0x157c31e8bf31142 0x225c42b8be70bc6))))) (q (q (q (q (w 0x2f9e44c889d111a 0x303638584c30aa5 0x1f8413f8b310d21 0x1ebc2a987ff0e26) (w 0x4e44bd84ad02d2 0x19a433685a1134e 0x157c60688a113f2 0x2f9c323864b0c9a)) (q (w 0x105c610839106de 0x223444b88570822 0x228c3598899113a 0x1e3c057848c97cf) (w 0x2ac437d88030fce 0x143e413850f0482 0x12b4269867906e6 0x1c2c60685531122))) (q (q (w 0x1acc44b825b0cd2 0x1bfa607c5211146 0x12944484c138e16 0x1a544bd84ad06e6) (w 0x1ffc3f387e10f66 0x2fb43fe88030152 0x22245988999178e 0x19b444286ff0e26)) (q (w 0xb941924bc78b42 0x1bfc3898889061e 0x19b45e38241110e 0x190c2af8c131142) (w 0x226444e8225181e 0x223c29088a30d66 0xfcc1f885f917ce 0xdb41f685f50be2)))) (q (q (q (w 0xc960228897111a 0x1c4c3ff8b311369 0x193404d86ff0ffa 0x2b4a04dc5a10cda) (w 0x9fc1408bc7804e 0x19a409c809b181f 0x191c60988a113f2 0x2f9c4478521064a)) (q (w 0x17e41f883f307da 0x1acc2f88899113a 0x1141b685f51146 0x12f204dc897111a) (w 0x62c4ed88850482 0xc9611286b30bc6 0x2cec25684d30a1d 0x12f644c8679112e))) (q (q (w 0x2ac418f82411109 0x1f4440286fb0a1f 0x22842d0897b0f6a 0xc942af863d097a) (w 0x226433c86b3113a 0x12b406d87b4864b 0x51453980a90b16 0x50c156827f0502)) (q (w 0x2f1a06dc6790cb6 0x12f613f82810272 0x221406d89f90cd2 0x191c325855f13b6) (w 0x223c4488373064a 0x147437e852f0a5a 0x17e41f688570136 0x17c444c85f51146))))))))) (q (q (q (q (q (q (q (q (w 0x225c446804506da 0xc960268b868137 0x2e1e4018b770b09 0x26c449852b09e1) (w 0x1141b683f307da 0x5d204dc897111a 0x1654015815b180a 0x50c33485b30b26)) (q (w 0x190c32585e304b6 0x17d42fc809b0ad2 0x215c022836d07da 0x2e6a022c88d112e) (w 0x27aa04dc2dd05ca 0xfc42a941758482 0x11cc59d4b9b87e6 0x2f9e385836d0762))) (q (q (w 0x1f943f388030341 0x68644282930d2a 0x148c3f2c9c70df5 0x1c4c4b78ac30c2a) (w 0x124c00a855300be 0x215c20884171842 0x1c4c5f049c7911a 0x12b426288270dfe)) (q (w 0x301608a882697c3 0x185434a896f0536 0x307644487c90fc2 0x25bc12a81111811) (w 0x30743098615073a 0x2f7c3fe87ff0f92 0x154c2aa87131112 0x271c447852117c2)))) (q (q (q (w 0x116422a86511126 0x19b444a88551116 0xf7c44c889d0b42 0x1e9c3f6876c8ca3) (w 0x194c2b389c786b2 0x184c4cd897b0842 0x1e943e487e10f6e 0x121c3c587930ffe)) (q (w 0x2f861b985a10cda 0x108c3d5856717e1 0x4543b9880d0f46 0x12cc2aa8359104e) (w 0x2f8425684b1095e 0xe44447852506e6 0xfc445186511122 0xf7c1f685f507e6))) (q (q (w 0x223444a88551116 0x10fc2f285c50c5a 0x22742d0866d008a 0x194644c8c131142) (w 0x3cc25982410341 0x21040878101104e 0x175419386450a02 0x19b41c883d5076a)) (q (w 0x11d4229889d0b42 0x11345ce889108e6 0x10fc44c8c131142 0x1c4c44485550bca) (w 0x114444988a30d66 0x1c1430481c7038a 0xdb423784710aa6 0x225c3288045111a))))) (q (q (q (q (w 0x121c5318c1c81e7 0x14041da87268343 0x157c4208ac10bc6 0x12cc4138c11021e) (w 0x223c1b981a10962 0x222435981bd01e6 0x1c1438988a30c12 0x168433685530aaa)) (q (w 0x11345ce8891113a 0x11bc23884511126 0x194444b888d06da 0x10fc44c8c131142) (w 0x2222079c5e5008a 0x2214389828102ea 0x2a4144826d0dfe 0x68653f88a282eb))) (q (q (w 0x12240ba86fb0d66 0x27544f541758d2a 0x1bfc3898c071112 0x182437d81bd038a) (w 0x227444b86c30d66 0x25bc561833084db 0x1ba408b82dd1112 0x9b44518a390e0a)) (q (w 0x10cc0ba84b3104e 0x1d9c336888d112e 0x1f443c888050fd2 0x168420e86130f9e) (w 0x271a0bac5e5113a 0x121c1db85670962 0x223c1b9840317e2 0x1ffc3c8877d02ea)))) (q (q (q (w 0x184c3e787c90fa2 0x2e7444880f3083a 0x11bc23984711126 0xdb42318451089a) (w 0x222c44e85a10ca2 0x223444b889510aa 0x10fc2f285c50c5a 0x304c450866d008a)) (q (w 0x50a079cc0b1132 0x18fc32d8281055a 0x12441b68b3b0bf2 0x2284442844d093a) (w 0x19e4336867b1122 0x114446889710ae 0x5d607986fd1132 0x2ac418f8ba11109))) (q (q (w 0x2ac2136c89710ae 0x25ea193cac305f2 0x22842af83b78b42 0x19342568b3b0c8a) (w 0x1e3c3d98735090e 0x200c3ff87e70fe2 0x1acc13686fb0ffa 0x24c04b8099011a)) (q (w 0xfcc1fb845d1146 0x223444b83670bea 0x1474022843f0bca 0x224c0ba889d0dfa) (w 0x14bc44783730a56 0x2264079852d1122 0x1e3c4c68612811b 0xdcc5f08487083e)))))) (q (q (q (q (q (w 0x45440643f78b42 0x10745f4855d093b 0x1756297888f0dfa 0x178c3be83b50805) (w 0x2fc43e4855f0ffe 0x12cc41385d50c26 0x18240e181bd07ee 0x225442a888b0d86)) (q (w 0x14742f285c5112e 0x2244297888f06e6 0xfde44e85a10a5a 0x159c20f8421138d) (w 0x1e943e48bef0c26 0x222c3c587930ffe 0x17942e2889510aa 0x7a42ea463f8b42))) (q (q (w 0xa12328c6130c2a 0x157419c821b0302 0x162420e85d5028a 0x1ffc3be87af0806) (w 0x2ef444286510f92 0x2d405980b7104e 0x123c25884b30152 0x1ba4193863f090e)) (q (w 0x16841fb88a30bee 0x11cc23888a10b76 0xdb45f3846308de 0x225442a888b011a) (w 0x1794316888d112e 0x1bf428e8045087e 0x14ac4498175113a 0x2244297888f06e6)))) (q (q (q (w 0x23644c80f30a5a 0x2b0c2af8b870df5 0x1fcc2cf82b30c8a 0x5d635186a7088e) (w 0x5140a182a504fd 0x157c2eb858b15be 0x2b0c55882410c8a 0x1e9440387b70df6)) (q (w 0x1b8424388850f26 0x86e33c889710ae 0x123c05a80b317f9 0x1f9c3e8878f0f06) (w 0xd121fbc803100a 0x285408b855d0c3e 0x209c1fb86fb1586 0x228410d84b10966))) (q (q (w 0x14bc447837302ea 0x225442b88551116 0x3cc37e851d087e 0x11cc23784630be6) (w 0x114444986b308e2 0x224433c85ef1146 0x2342f8836d089a 0x22640228897111a)) (q (w 0x3ce1da85e2811b 0x196c1b685f90285 0x6ac2f1417588e6 0xfb42fc800b0437) (w 0x1652223c36d08ba 0x2f0c37445d582b6 0x195c1b6846f08e2 0xc9427b45d78bea))))) (q (q (q (q (w 0xfb41f985f90bc6 0xc962b4845106da 0x138a2ebc7010bad 0x17be3f887ff0f2e) (w 0x16cc0ba463f8da6 0x2641c686450b26 0xf3a0bac569000a 0x6f42f183d90006)) (q (w 0x5d422e83670c12 0x15a426b852f0a5a 0x223402285d7011a 0x5d66098857112e) (w 0x5d41e7c52b1125 0xf541c641759826 0x164c2ca802b002a 0x4dc0de85c30bc6))) (q (q (w 0x1654015838c8baf 0x1c9e2cf86e18b26 0x1cd62c989b90b39 0xcbc36a86850df5) (w 0x1fd43b087f11002 0xb1c3aa87570ffe 0x2ac4443888905ca 0x62c0d486b30e26)) (q (w 0x14842f188a30aa6 0xfb42fa83f307e2 0xe2c1b6888f002a 0x113422c83850926) (w 0x223444b88570936 0x126e2b480450bca 0x19a43abc26505ad 0x17d404b80990c8a)))) (q (q (q (w 0x215c1b6845d088e 0x126c26b8045111a 0x228444b85690e6a 0x1822223c175011a) (w 0xd9c22985d714fe 0x1144468857088e 0x225c2b487350936 0x111e0ba808d1142)) (q (w 0x178c37482cb048d 0x11c41ec815d0c8a 0xa1422e836708e6 0x140148139026e) (w 0x170c0bf81870006 0x1bf429786e1071a 0x215c26b849b088e 0x1cd44508045111a))) (q (q (w 0x225c046856902ea 0x542e1871882bb 0x13dc334804d0272 0x17d41f986450bc6) (w 0x14ac1b6832507da 0x574449845108b6 0x225c42b81750e6a 0x2342b48045111a)) (q (w 0x16ac38486a282bb 0x1674011841882eb 0xf6410d43258712 0xe340b3859c8437) (w 0x8e411e821b0006 0x15a437085af0286 0x111e2978b5c8437 0x11cc23886450436))))))) (q (q (q (q (q (q (w 0xdb4228844d08de 0x215c0ae85f30be2 0x15a4022888d112e 0x195c3724045811a) (w 0x14b4609408d8e02 0x292c1e3839082bb 0xf2c5c4421b86da 0x36a2ebc8930937)) (q (w 0xaa42af8647150e 0x2b0c5db82410e1a 0x5fc2df40db9562 0x1e2e35a88868e33) (w 0x2323c9c1111019 0x209a3e7c8a30a2a 0x12b4269848d015e 0x176c1da84e48fe7))) (q (q (w 0x183451048078a3a 0x1b4c403855f0b0a 0x1fc41b986b30cf2 0x1fd43cc87fd0ffe) (w 0x200c3f387b31002 0x108c3c9855c900f 0x21045108793883a 0x193440384fb0a02)) (q (w 0x1f9c3c787f31676 0x221406d86fb1006 0x14bc447837313b6 0x19e444b88570d66) (w 0x11444e815d1122 0x304c37e851d1132 0x1143e78c13079e 0x1f3e44b888d06da)))) (q (q (q (w 0x191c5d789f90501 0x1fce55882410352 0x300a403c77306b1 0x2e24449498d8d66) (w 0x1f444028c17131a 0x157c1b7897b0f6a 0xf1c21485db0822 0x226444e85a10cda)) (q (w 0x26344d186949373 0x190a4d1c31f0526 0x25ec32689db8abe 0x1f9c3f087b31336) (w 0x16843fe88030ffe 0x9043348646942b 0x1fcc5588ac315be 0x225c42b89a3110a))) (q (q (w 0x1fce36188a1111a 0x190c325825b0cd1 0x28543f986fa9443 0x227445085a10cda) (w 0x1cda5c3c6b31132 0xa740a78359146a 0x266c34a85870ca6 0x1ffc3f387e10f66)) (q (w 0x268c4c687fd1006 0x225442a888b0fe6 0x157c45085a10cda 0xdd444b86c31442) (w 0x22742908b8706e2 0x131441385d71132 0x26e444789b1095a 0x22341b683df008a))))) (q (q (q (q (w 0xdd63e788a1112e 0x1ed43e888051831 0x86c447837312f6 0x19b4446851f0d66) (w 0x226444e88a10b42 0x1f3c3618a210abe 0x175c1ba8891112e 0x68444b888d06da)) (q (w 0x175e598832e86eb 0xa0409c802702d1 0x191c4fc866904fe 0x2ac418f88850482) (w 0x1ed43e88805131a 0x1b0c510855f12f6 0x2284336889710ae 0xb2c44341699132))) (q (q (w 0x157c360864b0bba 0x19b450a89a70df6 0xbe42d188888e6f 0x201437d86c1110e) (w 0x1ed43ff87d10ec2 0x1eac2b3897b0f5e 0xd643b987a30e5e 0xc9c39b84b1095e)) (q (w 0x1b94375864d05ba 0xdcc0b488a3147e 0x2154445852f111e 0xf7c2e2862d112a) (w 0x227445085a10cda 0x224437e851d1132 0xdb43e783750a5a 0xf3c0228897111a)))) (q (q (q (w 0xdd65fa816986ea 0x1c3c2d1c435141d 0x22341b6804506ea 0x50a1bac169112e) (w 0x96457786250b6e 0x191c37383eb07de 0x1cde3818657011a 0x20243b5875d058d)) (q (w 0x1c0c37f47738df6 0x96429d83408f5f 0x196c15986470d4e 0x1f3e37e82130286) (w 0x190c2ee865b1639 0x1f9c3d985850abe 0x1f3c56186fb1006 0x19e41b9859f0b6e))) (q (q (w 0x224444786250c52 0x1acc296852f086a 0x11442b87371146 0x225c446836d1132) (w 0xdd437e851d02d2 0x1cdc0508a0e8e6f 0x223402283750dfa 0x22120b4c169112e)) (q (w 0xdd206dc31f01b6 0x5a60b488930a56 0x13e21bac7a50f3d 0x36c37d473781da) (w 0x16143da87d1100a 0x1a8c447859f06e6 0x215c35983b10a5e 0x157c1b3888d112e)))))) (q (q (q (q (q (w 0x14740b486590c86 0x224433c8c130dfa 0x1e5a06dc89902ba 0x27ac272832f1302) (w 0x221c1da88890d82 0xa241808aef0612 0x9645d686a70286 0x1b9c27d847705ba)) (q (w 0x215c06d88a3011a 0x19643238045112e 0x304c37e851d02d2 0x9045138884811b) (w 0x89437d86b5110e 0x304c04683ce81b7 0x306c08485da811b 0x5764d6889c8213))) (q (q (w 0xc2644c866d14d1 0x57644c866d02b9 0x1ffc08b87c912f9 0x1bec25987fd104e) (w 0x227444c866d02ba 0x1e5e5e28840879f 0x2b0a3cfc5231125 0x107420347cf822e)) (q (w 0x149425d89b08fe7 0x9044cc4981911a 0xc24444899993d6 0x1a524d1c70f0e26) (w 0x22145988271090a 0x221c17282c4890b 0x1d4c3ae84850482 0x20243ff876b0fc2)))) (q (q (q (w 0x16844cc86fb0ffa 0x1c4c4d1889d1112 0x89444c866d0e1e 0x190c2af84858d66) (w 0x228437f88910c8e 0x1c144514753811a 0xf623a9c6ff0ea6 0x1d762ee85db00a2)) (q (w 0x26b62af8ac30611 0xd642f584ff0da5 0x1ffc3f687f10eda 0x159c25887fd0f4e) (w 0x2664242815d0df6 0x18b444a88551116 0x1acc44c866d0b8a 0x1c4c444870f113a))) (q (q (w 0x2cc40a2827e82bb 0x1ecc34885870512 0x200c3ff87e70fc2 0x157c5ef866d0ffa) (w 0x22742d0815d0c96 0x19b4231870f0e26 0x1bfc44c808d1142 0x197445186b30c9a)) (q (w 0x576448875302d2 0x190c323855f1345 0x42631e8108890b 0x121408489ad0c95) (w 0x12ec38984a106de 0x11444688570e1e 0x1bfc04688a102d2 0x22641db889c8213))))) (q (q (q (q (w 0x2cc414d8bfa8c7b 0x1acc08447539112 0x36a084c1a102ba 0x90440287511662) (w 0x1ad43da88870fa2 0x223c1b984850c7a 0x228c44489b71332 0x1c3c38287130a0e)) (q (w 0x157c32388990cda 0x22840b480db8c86 0x42444986ff011a 0x12742aa415d9122) (w 0x1e2a0d0c41d0846 0x2cc42af86fb176e 0x1864348863d0652 0x1f243f088050f6e))) (q (q (w 0x1e143ff87d10f4a 0x19b4201877d0f06 0x226444e85a11112 0x2b045618a5a8653) (w 0x209c08884b30536 0x108c0d08555101a 0x22744448329083a 0x228c336870f0e26)) (q (w 0xed4447889906e6 0x197423d84f1136e 0x22840b4815d0c9a 0x42444986ff011a) (w 0x11e406d415d9122 0x22840b4889102ba 0x42444986ff011a 0x141c4db89b081b7)))) (q (q (q (w 0x224c06d815d8976 0x36e44681690212 0x2e74084c507136d 0x22340ae879e8343) (w 0x16120aec9810342 0x686326855f130a 0x36e0b4815d01b5 0x1c520aec5110dc9)) (q (w 0x201450787d1083a 0x228c359898d0612 0x14ac449850f02ba 0x1474450866d112e) (w 0x223c1b988990dfa 0x157c32388911132 0x23406d852f0c86 0x10f2194c04502d2))) (q (q (w 0x15741a280df00fa 0x22144138117054e 0x269c561831f0966 0x223c1b9889d0612) (w 0x84c0a1407d9132 0x2b0c2cf8bc90c4e 0x20143db898d0b0a 0x1e0c3c287d10f4a)) (q (w 0x1f4507841d080e 0x1d7435983730abe 0x14ac2978893111e 0x19b4446889710ae) (w 0x1bf428e88991142 0x197423f847b1146 0xca4326865f08f2 0x23406d83671122)))))))) (q (q (q (q (q (q (w 0x36c296804502d2 0x2361f4855880fb 0x100a06dca3f0dc9 0x170c370416986e6) (w 0x540d58c1b026e 0x14ac27a809505a2 0x2952194c05107b2 0x6ac12181370b86)) (q (w 0xca41c489ed002a 0x11e423d86590e6a 0x144325864306ce 0xb2c0dc81aa8653) (w 0x221c5598bb888ff 0xf6429584f505a2 0xca42238051111a 0x215c1b3847908f6))) (q (q (w 0x190c325888d112e 0x121638286ea8653 0x30342a986990dc1 0x30140f8449d8e16) (w 0x1d841988bb50b56 0xb9416487550ffe 0x67c19f88871112 0x1a6c0a1855d036e)) (q (w 0x1b8428785b30d32 0x1c2c24e852d1122 0x12144518a210d66 0xfac1e383e91126) (w 0x225c194836d0796 0x96c112818b111a 0x176c028847f0c86 0x1f454e85690c96)))) (q (q (q (w 0x128203ec857008a 0xaa456141f1870a 0x121a164c31f110a 0x464406432994ca) (w 0xa361468332893b 0x16ce140802704fd 0x139a32fc0a913b9 0x123c25880b3077e)) (q (w 0x1f443c8879d090e 0x2f9c450863d0f6a 0x225442a888b113a 0x19e421f888d112e) (w 0xc7c44c83730de6 0x123c32f858a877f 0x1f443d287910f6e 0x197e33c87830f0a))) (q (q (w 0x283c34cc2a90d4d 0x22141df865f0fe6 0x223c5618373063e 0x157c60b86fd0a5e) (w 0x10fc022850f0c8a 0x11cc23788931132 0x1f444b888d06da 0x1fd43cc84e6877f)) (q (w 0x1acc32fc6fb1002 0xed423f86ed1146 0x19042ee85db00a2 0x19e421f804510ae) (w 0x11c423988931132 0x1f444b888d06da 0x1c1406d447f877e 0x16141d083f681b7))))) (q (q (q (q (w 0x1f9c3c787b3090e 0xdcc37d83a19006 0x19e444a88551116 0x138a1fbc6b31132) (w 0x10cc30983cf0d96 0x16842a98557083a 0x1ff43ff87c9113a 0x1bec40087f50f32)) (q (w 0x1acc44c867916ba 0x1074219897c879f 0x26c14385d68d97 0xe4420c85d9137a) (w 0xf3c38988890d96 0x1f243d98587028a 0x1ffc3f3836f0ec2 0x1ff440185a10612))) (q (q (w 0x22745f386fb1142 0x215c1fb888f16ba 0x22644488679087e 0x11c42378463173a) (w 0x157c44b888d06da 0x26321e7c8930d66 0x14bc44783730742 0x157c06d88a3079e)) (q (w 0x11cc1df847f0c8a 0x222c1b6846308a6 0x223444b889510aa 0x19e403e843f008a) (w 0x2e7444988991122 0xefe1ab856c8743 0x15aa01dc17d0075 0x4ac12543cf825a)))) (q (q (q (w 0x59e09381668497 0x19921fbc35508b9 0x15f4333445d8afa 0x15ae096856e88ff) (w 0xe321c9c3510725 0x4ac124438d86a2 0x11861aa84608493 0x6ba0d5c1290355)) (q (w 0x4a40d641af8252 0xf661a983d8835b 0x5aa22fc35508bd 0x15e44f9416b824e) (w 0xe3e1a8838e8adb 0x27e2123c12b048d 0x15f4334456f8afa 0xf761a983dc8baf))) (q (q (w 0xf6a302c57b0c09 0x15e42de43db86a6 0x16ee2bc85ba8b7b 0x170a2dfc5790b7d) (w 0x15ec30445c38af2 0x18062bd86008c13 0x1702301c57b0c05 0x1c4c42945c18af2)) (q (w 0x199e2988b728ccb 0x2d2a334c5351475 0x4a459746cb8afa 0x1c561a88b9e8ddb) (w 0x2b0a019c47b0065 0x14b460647518646 0x1db635a89fa8eab 0x8ca1a5c34b0785)))))) (q (q (q (q (q (w 0x48c11842338246 0x48e091822e8463 0x11220a7c11f029d 0x4840cb422f869a) (w 0x47e08f8150832f 0x15920a8c34906f1 0x4942b14379824a 0x49609285668787)) (q (w 0x2d9a224c5331571 0x14b45b645638a6a 0x159e3898bba8acb 0x129a25fc52f097d) (w 0x14cc4db44a7817a 0xc3e18789f68efb 0x28e23c1c31113e1 0x1c1c52147858a5e))) (q (q (w 0x1e3e38289be8f17 0x2c923ccca911719 0xc5450647a58cee 0x1ed60968aec8f67) (w 0x63a3e8ca9116c5 0x14a4085418f8242 0xd361a684408fcf 0x2ab2220c1331505)) (q (w 0xd8455747f38a5e 0x2c633e80b08feb 0x238dc71b0001 0x1cac09740018e2e) (w 0x1cae396812e8e2f 0xd62097c72f025d 0x1dc41ac472d8ede 0x19fe3ef867e86b3)))) (q (q (q (w 0x1bea397c8090df5 0x1dac39446fb900a 0x1dae3f687a68e53 0x1ce2399c7ed0e65) (w 0x1fbc3d447398fda 0x1cb63f7872c8edf 0x1caa000c7c70001 0x1f1c1ac472b8f8e)) (q (w 0x1dc63d1880686b3 0x5238dc75f0e35 0x4d400a4127824e 0x4b60968014826b) (w 0x5208ec11d0029 0x4ac00a41298252 0x4ce09980148257 0x523afc8650029))) (q (q (w 0x21dc00a47a390e6 0x1ea643e80148f4f 0x523e3c87b0029 0x220400a47df907e) (w 0x1fbe43c80148fdb 0x50a00ac80b0029 0x340a14007800e 0x460088142801b)) (q (w 0xde20a1c8670285 0xd3c1e14379869e 0x4961a781248787 0xf0a1bcc57106f1) (w 0x15c409243c38ae2 0x1ff647f8874824b 0x15aa3ffc357079d 0x5fc2b6456b8aee))))) (q (q (q (q (w 0xce2be80328adb 0x472096c3570259 0xd1c3af411d90c6 0x1d7e47e87a2868f) (w 0x2eaa0a1c8ff0285 0x24043d347a38e0a 0x1ea648387a88f4f 0x1f7a3e3c9050f8d)) (q (w 0x242c3f647df9096 0x1fbe48187ee8fdb 0x1e0a00ac8150029 0x1ad43d947838ce2) (w 0x1ed602687b48f67 0x1fd23e8c52d0fa1 0x11441d047f586d2 0x223403e836d089a))) (q (q (w 0x25c13643a1912e 0x305c29683f70126 0x20062958c1684db 0x18f2136c36704da) (w 0x167c35188a10b46 0x2ddc2438585095a 0x157c3598a3d14c2 0x223406d86451146)) (q (w 0x9b421f8045112e 0x226433c807d0742 0x12c425787708b47 0x1eac258c487095f) (w 0xc2451e812514c2 0x1c2c45188a10d66 0x225437f87050e1e 0x10fc2e2862d1116)))) (q (q (q (w 0x1f41d0826d07be 0x223c1b988990cf2 0x22345ce88910436 0xe841b38899112e) (w 0x10dc4be48039126 0xed42734805883a 0x148c21f86410bb6 0x1b3c12a48078d66)) (q (w 0x1a54348832f0d9a 0xdbc1b884a90ea6 0x201c322855f0612 0xf7c42a888b112a) (w 0x2a8c4ce85a11112 0x261c397876915ba 0x9b4359866d147a 0x95644c889d0a46))) (q (w 0xdc625684c517b9 0xc24367c36f0821 0x1914447855f078e 0x261c1b8880704aa) (w 0x201444485a1147a 0x2a8c44e86fb15d2 0x1acc44c866d15ba 0x12ac52304da))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(22,12885680192),(23,3122240455364105195389349438561857214248787978),(24,84629271881429188815798289),(25,136355885326525),(29,109962371203209),(34,8966185102140568354862),(53,67103057766500568564818064),(62,8966176081197418266670),(70,9445732885816604713120),(77,53803619205469309690683438),(78,873791246241448070),(80,1085492868750647490),(88,302093943060055862721449967641),(108,534845713979174147763065962520),(109,9335151509363786055874),(113,299616552525281457371286798416),(121,129207784259659),(124,121508719681685),(132,8670969634171584659663),(142,80273610948643),(143,10847144907794660253702),(145,11289668611578937106450),(146,194621209395299),(147,873790146729820294),(148,873792345753075846),(149,873796743799586950),(150,124804368777350),(151,14905419600110310195234),(152,1094477526070509718),(153,873793445264703622),(154,873797843311214726),(161,107214464712872),(167,10846928735012546469894),(168,12027664488512367419398),(174,1153060609204256981),(179,819750800968704134),(180,100949106390486919353589834),(181,1035927981128999046),(182,113643491687329513676931097),(186,1121530463808970968),(199,2170465435547780508135207559380998),(203,10994520702001000833034),(208,606659230254743012681494085688),(213,837765199746654346),(214,1053937981860438154),(215,1053944578930204810),(247,13577348635934796931113),(248,8523395679932775022799),(268,7084382987553988771984),(269,4766935778193176860843530031530178),(271,1080969475564880016),(272,32644945174231755872755754),(279,12470404365078758055954),(280,11289920813158069854226),(281,11289920815357093109778),(291,837769598330101906),(292,1089971177462849682),(293,1089973376486105234),(297,63144820730458163139847136067149275182),(298,12254392352751403460000424169677657625912592787840879091736622),(305,117659421892654),(310,73450914461675598847139886),(326,11806208975238443958297),(348,136902151168153),(356,1121498023718281262),(369,1134992872366907451),(388,39881505258596326444675771813868322862),(391,11806479192865622130736),(402,8523413697629349601415),(403,139100905914431),(404,113945612353666944493830214),(419,80273610948675),(421,12175256455500821782538),(422,2028466291749516060052333485178886),(428,14794739153262386675778),(440,7626723341936260750667874845597742),(442,3514715),(444,194621209362531),(454,963883583378350214),(455,1035941177416278150),(456,569519521350406864455985594562),(457,1035945575865442438),(464,73450914547243443757105198),(472,1121521666105114818),(475,13208413754460270772294),(479,16242229475),(481,194620672491619),(487,128658297348290),(492,981897982156300426),(493,1053955576194228362),(494,1053962173263995018),(507,981902380739747986),(533,8191286726563405881489),(544,480377561656164984347566645382),(547,132505916866767),(548,990912328639307915),(558,1117027414004367540),(559,1089988771796639890),(560,1089990970819895442),(565,1099011914909311159),(575,1135041812513849524),(578,139104060407996),(589,1058467972921311437),(590,869290396399026192),(595,100616656593031),(599,122408203798455938494070850),(600,551314261363203862081970842943624508391490),(606,8486331036855292018862),(607,132505044336775),(612,564567761230140812156959137927),(616,1026940025743884441),(647,1094473127419174958),(658,963883581632667694),(689,968389382498336903),(690,118211393167510),(691,999920077314203793),(693,133056612294850),(694,136355079839911),(695,1135043461982617785),(721,23386747219002178812260031730473671965548321751086),(729,101167352135815),(733,1117024664621465800),(734,1117024664621465768),(735,1080992019110232232),(736,1117020816129196200),(737,1117024664621220008),(746,1044962122311065769),(747,1135043461982617780),(759,14056968475004438798418),(768,1135039063399416012),(769,1135039063399415980),(770,1080994218401956012),(771,9298226494919463903404),(772,1135039063399170220),(798,886437612163795121346842247214),(799,309521886338974380458202849362),(808,500934196243021281298424119646002590056494),(815,36876591353235983538143294),(818,141294291443776),(819,1094495120404332698),(820,1040449725382910154),(831,118479158076802384079274038),(844,9445854496201421365431),(852,1153027620096901273),(854,3514703),(869,1117027414004408500),(871,999913480378728519),(880,70126220951341723301773506),(881,1153043564894724256),(886,1053944579265749130),(893,1909593320134000702),(906,977398780709625990),(907,14315123789751604543522),(908,8855486620552901755047),(909,15089733908562725388294),(910,15089887040847405711394),(911,1914081523981172806),(912,13909408048608417906748),(913,3023169),(914,3547451),(915,69823804974949734934921321),(916,3547417),(917,14794739135668052885538),(918,14499591248083033849922),(919,1945622117152964670),(920,932341341542989963),(921,3186983),(922,74962256293719262832951494),(923,8191340772507713495179),(924,3186987),(925,2629935),(928,3481903),(929,2744623),(930,3547439),(931,3186995),(933,113947862964516032384262166),(934,2974007),(935,3449143),(936,11677474879),(937,64986847137719979019280430),(938,136903963369680),(939,1103484725191131290),(942,71335294344911141176180930),(943,80273610948709),(948,3547457),(949,3187043),(950,14020088512500382261301),(951,3219811),(952,14942313105852063088706),(953,36876591353220039143022634),(954,15052993570294320398402),(956,2028463814962558657141726528421898),(958,1058466873409683663),(960,2810191),(961,11437526296992653131814),(962,9335079440773222514848),(963,2028463815567242959403672777801746),(965,1139531664957218976),(967,76472638741927261550166176),(969,5192841617440527629106347642576942),(971,792334219171743748993629749294),(972,68916963067816319242608790),(975,119858445148206),(977,139104597270716),(978,287236849347511855567058911254),(979,1035908187906162790),(980,1089951383434608754),(983,16980517086),(985,4611978784842518511658),(986,8929287106547042967691),(989,15237560103419438186538),(990,3416427),(992,2974043),(995,1080944184179867760),(999,95668317397055),(1000,8412683686994054316182),(1002,124826092412252982841458770),(1003,3039591),(1004,3449203),(1007,702641815480746012),(1010,1661895340628623422),(1011,647230),(1014,1116972981198831736),(1015,1053922586415644778),(1017,633894216708189084399529672864),(1018,77379443764581928437072032),(1022,125903880405126),(1023,15705358563),(1024,14698266687),(1025,4929207435027246005860669171548206),(1026,911187042852144603715137839207),(1038,1080943079768596527),(1042,684627416971264024),(1069,58337644485418162743328814),(1070,58639469985834371799629882),(1072,3023159),(1076,927821796849270862),(1078,963869287847886934),(1080,981864992377716826),(1089,9298028306845622304814),(1107,2393581855891491147623942169346070),(1145,16309330130),(1149,707150362641645626),(1167,136353267253343),(1206,8966117539351138853062),(1207,864786795631353905),(1208,1612353544764842051),(1209,636375235865227372887304233110),(1210,1612353544764842019),(1211,8412692695292954902722),(1212,136354878636151),(1213,13208413749512468447302),(1214,911181903773496907051444265040),(1215,3383655),(1217,846779546229465235),(1218,13245307245357341409336),(1219,3449209),(1220,3088705),(1221,11843354695755415486520),(1223,3088753),(1224,11806425166163170754577),(1225,1094503917638443206),(1226,3383599),(1227,3088687),(1228,1094473127419191359),(1229,13872496542763753201752),(1230,1860053724232925246),(1231,3088695),(1232,14056963984600561549368),(1234,3088743),(1235,36574286196931022469922886),(1236,3383611),(1237,2028448957264014187371642338213922),(1239,3481959),(1240,569519521424225367597751271618),(1241,302093943871829718097587798078),(1242,15200662117170553880632),(1245,8191291231262276247687),(1248,564567761303963822196887404686),(1249,13688029103126370517048),(1250,3023183),(1251,13097638698481107927106),(1252,73450766883216111613165715),(1253,1058448728514674830),(1254,770113),(1255,1094477526137757846),(1256,828762948495417479),(1257,1661862350581784618),(1258,1094478076094898346),(1259,11806425149670295011375),(1260,1927607718643482686),(1261,134156727763043),(1263,105565330604095),(1264,1094498969097773266),(1265,1117010367009972270),(1266,136353804632183),(1267,1040440377856114857),(1268,11142315339769518096431),(1270,8965991420966902775942),(1271,1157538916976435342),(1274,8191291231262746394763),(1278,999917328803635350),(1279,3023207),(1280,1697919189174255664),(1281,299617156988191264684867256368),(1282,309521583996834513706558095408),(1283,8707921645472109117579),(1284,16175055041),(1285,36874635854231938275885104),(1287,633900262407324427256386420936),(1288,77379665161546206301913242),(1289,1044962122311065775),(1291,9445818455309774610592),(1292,963850593868234838),(1293,3121523),(1294,1441187618913476656),(1295,3481935),(1296,76171477315282266889027794),(1297,11843372712352411254844),(1298,1715907196317302832),(1300,3383643),(1301,3416379),(1302,3121499),(1303,1134987379708313724),(1304,864771402066083904),(1305,837749804301860922),(1307,8412710713539755106498),(1310,1891578921624518718),(1311,1139536064882999490),(1312,77380550695343633519354016),(1314,1040432131049119914),(1315,1715938536157069374),(1316,2398355983548685869094),(1317,1026937277300465858),(1318,67103352950441144355512523),(1319,138552827412575),(1320,14362984543),(1321,107214867234971),(1323,122060556427459),(1324,3383607),(1325,299617157098781635692355616824),(1326,292173496603584994507925897238),(1327,140754468774108),(1328,3449175),(1329,3383639),(1330,3088727),(1331,819735405792378934),(1333,9445602263833211412640),(1334,9445872482559632711840),(1335,9150548936445525671993),(1336,3416445),(1337,77380440028378443594170535),(1338,2810177),(1339,14020088509752073224252),(1340,140754468774076),(1341,100067235586094),(1342,12215238719),(1343,2072798),(1344,846779546028261515),(1346,2097367),(1347,9445602263284059619501),(1348,103366643826827),(1349,8191340775807120490643),(1350,67103315912804819283296390),(1351,1058448728581857446),(1352,122060220686486),(1353,1062978718233223343),(1354,3547447),(1355,9445818439364976771247),(1356,16980361409),(1357,3121487),(1358,1094504467595583658),(1359,2097359),(1360,3383631),(1361,3416411),(1362,2842967),(1363,2393581855892376708450113976320022),(1364,1035945575462789254),(1365,15369683039),(1368,12483674175),(1369,113261375381550),(1370,14631485535),(1371,1026940026482163906),(1373,1044962120432017583),(1374,14362894431),(1375,1040432130981970062),(1376,9297942725251046023214),(1377,12886327359),(1378,15503745190),(1379,136354072559711),(1380,108203325499062034197168166),(1381,136353804124255),(1382,783706608773414958),(1383,842269899086741643),(1384,932347939015483531),(1385,1035923583082487942),(1386,9445818447610508550311),(1387,633900262407324427256386158760),(1388,869295345141883022),(1389,133055269232743),(1390,1873564523115036734),(1391,869297544702107818),(1392,140754200338616),(1393,842274297670189203),(1394,842274297670213779),(1395,1153054010322264240),(1396,3481969),(1397,1914091971019407408),(1399,129206173802669),(1400,1135039063399211180),(1401,3383659),(1402,3088747),(1403,8523395675534191083655),(1404,1116994424628682904),(1405,34156139369241644777201706),(1406,3023211),(1407,13392881197947017822264),(1408,3383667),(1409,3039553),(1410,93998484012079387989655602),(1411,1715907196317302840),(1412,3121515),(1413,309517654766519300482801418300),(1414,3039601),(1415,3039543),(1416,15200662117169748443192),(1417,302091525725015549416395112490),(1418,1135037413930401964),(1419,102816753819802),(1420,3121529),(1421,2535603294400404433201347169058872),(1423,102816283836477),(1424,3416435),(1425,3088755),(1427,1855518784765788208),(1428,69521425946094037854437510),(1429,3121521),(1430,916113412504594915006008148018),(1432,7084369475102281506862),(1433,1237054),(1434,8633940980853356912704),(1435,1153058408300978281),(1436,3121467),(1437,633900564749477809754446954696),(1438,129207784136843),(1439,940905462587282706735481454635),(1440,129207784038539),(1441,113643491664804369251631160),(1442,896313094615187591),(1443,1661864000788824112),(1444,34156139261156903927349296),(1446,8191345281055680061587),(1447,3481963),(1448,132505044336838),(1449,103915594293390),(1450,96218677321870),(1451,122060489121946),(1452,9298086821201158496334),(1453,633894217077173510417893834912),(1455,9445872510600199282875),(1456,114852565098909483112562748),(1458,8191345281055679766675),(1460,69519986937908557633470598),(1461,8486326530506415587462),(1463,9150449853405299318936),(1464,125908712800351),(1466,13577366650333239574576),(1467,3449191),(1468,8523395679382482272398),(1469,1094477526070542490),(1470,999919527558463642),(1471,2535603294400404428686750948720690),(1472,999913480378343563),(1473,869297544030929050),(1474,8412710713539956375746),(1477,8412710712439907877058),(1479,8191291231262544814215),(1480,1153043565163126944),(1481,8191322757010028052681),(1482,9445872506202152968405),(1483,8412710709141372993730),(1484,633901471628318969762189869268),(1485,1153051811634675917),(1486,981902378188660782),(1489,8966135555399117086874),(1490,8670969634171249090758),(1491,4929207434120440933641659452284974),(1492,53803619205469309422125085),(1494,1153058410180837545),(1496,999919527894032538),(1497,6420151536477169762350),(1499,1094498968359362743),(1500,770107),(1503,127007620407462),(1504,579423041886100376785130193090),(1506,11806479192865823457309),(1507,1035923583082487959),(1508,1085497268139204777),(1509,13356005721448725102666),(1510,9187564043226112983216),(1511,309521886412797393246775640126),(1512,511837854161816454186202007182482011045913),(1513,12765628835850359627855),(1514,633901471333135035785818120400),(1515,134702725243050),(1516,1040449725517127830),(1517,1157529020164047004),(1521,999917328870719577),(1522,133604756594739),(1523,616566683599825465283849027778),(1525,783709903885156398),(1526,302093036365578558460349792278),(1528,292188005410719009064314601542),(1529,75264635363109006095343816),(1530,16712081630),(1531,1818817),(1532,8966176068551893532811),(1535,122057468149806),(1536,3514711),(1538,783714855579664408),(1540,6420169567918512365614),(1541,1974494),(1543,8486331036855090659496),(1545,2040030),(1546,17248403519),(1547,14899593279),(1549,999917878962176135),(1550,560817245687143350070991574542406472368174),(1551,102266259095598),(1552,999913480378728583)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1315411,get4 s1315411 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1315411 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a443a989731661 0xdc412a864d0ade 0x16843368a3d130e 0x228c44e88a10d66) (w 0x1c14387870b1112 0xd9c44c86ff0e26 0x1f4291804504da 0x95644988030742)) (q (w 0xcc420186110ca1 0x1da435687cd104e 0x1ee43db8b770966 0xdcc28e863d134e) (w 0x14b4448852f111e 0xdc644c889d0b42 0xca633c83291335 0x12bc1b887ab0249))) (q (q (w 0x22742dd8329095a 0xdcc28e888b112a 0x14b4448852f111e 0x222450788a11132) (w 0xb5c32b82dd05f2 0x1b0435988871146 0xed41f483eb0cbe 0x168c326863b0bb6)) (q (w 0x1142e2862d112e 0x224c13683df087e 0x25c33c86fd0a3a 0xe841b383f70132) (w 0x14bc447837300fa 0x226412a852d1122 0x209c08a805684ab 0x12b425983f90aaa)))) (q (q (q (w 0x3a40cf8487100a 0x2ddc4438c010f9a 0xc2431e86b50f6e 0x1c3c385889d1142) (w 0x226433c86ff0e26 0x142429584f7009a 0xf2c2ed855f0bbe 0x149431d80db1146)) (q (w 0x224410d85db174e 0x95422a852b0796 0x11444b888d04da 0xe841b3807d087e) (w 0xe24609873480af 0x11bc1ec8129088e 0xdb4228847108a6 0xe2c1fb421b80a2))) (q (q (w 0x49a12ac0990256 0xb5c2ca80970056 0x4f413285c30356 0x95432285d70272) (w 0x1c14387870b0e6a 0x86c1b383cb0dfe 0x14403e8897111a 0x1142b485db153a)) (q (w 0x6e4008421b80ae 0x1a6c2b78261090a 0x16740bf81670502 0x24c04c838d0c8a) (w 0xd9c1f583f7000a 0x14bc29586e107b2 0x176c028821b0a5a 0x1f402b8569153a))))) (q (q (q (q (w 0x11644b888d008a 0x228a02bc3bd02d1 0x184c2f285e701b6 0x226c44b888d0b42) (w 0x22745f388a1008a 0x5a6551877e81b7 0x10742188057111d 0x4dc2e0862a8437)) (q (w 0x283c12acb150386 0x1b54195869084db 0x2ba453887e10c2a 0xc2637d8add133a) (w 0x16842f3866d0a46 0x2274450864d1332 0x192c32188891146 0x1c4c382870f0e16))) (q (q (w 0x223444c83cf0dfe 0x11444d88930d7a 0x2ba410d80da8653 0x226c35e86fb143e) (w 0x224433c8473008a 0x223444b836d089a 0x25ba06dc41d1132 0x307430a84b3180a)) (q (w 0x1bec4ce855515d2 0x26642f385a101b6 0x2224451889d1142 0x1c14387870b0c8a) (w 0x2e7433c86ff0e26 0x113423784731122 0x224c35e832908e2 0x11444d8899079e)))) (q (q (q (w 0x36e446889706da 0x86e1628b390da9 0x22244cc82630611 0x306c2d086ff0e26) (w 0x227435885e70cda 0x111c45188a10256 0x11e432e865907a6 0x2542788bc10c9a)) (q (w 0x2e8c283864b0c86 0x225c1b680db08a2 0x226c44c888d079e 0x1c09540db808a) (w 0xa6c5e24329801a 0xe861ce89aa86e3 0x4f4229c04d0359 0xcc2eb82d705aa))) (q (q (w 0x24c5b54033947e 0x13407845a3800a 0x6e40d6463b85ae 0x2c04b82db05ae) (w 0x18f64ce8760835b 0x3004328c0af0911 0x45c5f5469b93b2 0x1d4c0a282848d83)) (q (w 0x1a542c482891662 0xfdc3ba839d072e 0x7dc0fd80990e3a 0x194c30986150c8a) (w 0x1f844d7864d0caa 0x267437d83090f92 0x222442a888b112a 0x305c291866d0b42)))))) (q (q (q (q (q (w 0x22744508a210bce 0x1c14387870b1146 0x224c35e86ff0e26 0x226444683cf112e) (w 0xf7c1b380451136 0xf141c847b781b6 0x1f9e3f3888e9007 0x14943e487511339)) (q (w 0x19b44448429100a 0x7dc0fd812e900b 0x307432a8615095e 0x22544ce83090f92) (w 0x12be44488551116 0x30042aa84ad090d 0x14941b989d9095e 0x20143a88803111e))) (q (q (w 0x11542d0866d1122 0x228435885e7087e 0x22244518a21113a 0x1c4c382870f0e16) (w 0xf7c3db85090dfe 0xf3c44b80db06ce 0x11444d8899111a 0x1ede5af88a281b7)) (q (w 0x1bea402ca9504e1 0x11c44f048078e3e 0x1914239864a9013 0x202c28788069017) (w 0x1af41b983bd0cf2 0x147427d8bd2902b 0x14ac449852f111e 0x192c0d683f6907f)))) (q (q (q (w 0x201c425c50f1562 0x147444683cf102a 0x223c1b983bd0cf2 0x226429688910a5e) (w 0x36c29588930d7a 0x1e7206dc0451136 0x2a9427343cf8e3e 0x1c7e50f84048cf3)) (q (w 0x201e1de86bd0df6 0x104440ac04b07b9 0x7c444748538832 0x2c5242bc521173a) (w 0x218e312862b0386 0x22745e58b4f0df5 0x13c444948659136 0x1ba40e2860490cf))) (q (q (w 0x2f04449487382ba 0x223c2928521089a 0x7c41314525911a 0x11442268b9c90eb) (w 0x21e625d826290ef 0x2c245e5487590ea 0x2b042af83bd0db2 0x141c28988091126)) (q (w 0x228c2f386b109f6 0x21f6561886490f7 0x220644d88a30d62 0x2664326859f0611) (w 0x157c40586430dc2 0x222444689e31102 0x228c2f386b11142 0x1e5a47ec89d1136))))) (q (q (q (q (w 0x108c2aa880d0222 0x1da43568403083a 0x22745e587c50f86 0x226c38288a30e1e) (w 0x1c4c3a988890ea2 0x16523cbc70b1142 0xc24442859f04f6 0x23fe11280a917da)) (q (w 0x2edc44382e50435 0x193447f8671110a 0x157c4058643044a 0xdbc3a887530f2e) (w 0xef447e84a1094a 0x1c2c4508bc11126 0x21ec45185e70d62 0x2224387889d111e))) (q (q (w 0xdb437f87050e26 0x226c06d888d112e 0x157c43e421b808a 0x197a3cbc89b0d62) (w 0xef43cb880b1332 0x1144226889313c6 0x228c358870b087e 0x1c4c444870f111e)) (q (w 0x197e022889b0e0a 0x224c25d83bd11f9 0x21ec32f8bc10436 0x36c022889b111e) (w 0x1c14446889706da 0x227438988890e16 0x291a10dc6ff0e1e 0x191c4f186d91332)))) (q (q (q (w 0x144c23d81f11582 0x197e45184fb08ee 0x1074219896f0c2d 0x2d4059871a90fb) (w 0x12bc2d38775021a 0x222c44a83bb0782 0x1c2c450846310aa 0x1c1445185e70d62)) (q (w 0x2ce389870f113a 0x16a4086c2ed0e39 0x1eb432683090daa 0x157c1bc864304a6) (w 0x1d843168855112a 0x219a129c99d0fe2 0x94c44083b50166 0x26743e4887d0aaa))) (q (q (w 0x7c444889e31586 0x179c32f88a10afe 0x226c45186b1113a 0x1c2c38988890e1e) (w 0x2d41a640b38e0a 0xfc1dd8487091a 0x173c449836f0b4e 0x2d3c27884110d2a)) (q (w 0x1bec1da87e114c2 0x2664440899d147a 0x190c323829b0abe 0x11e444889e3104e) (w 0x12b425d854b099a 0x215444a865f0166 0x1c2c45087131112 0x1c1445185e70d62))))))) (q (q (q (q (q (q (w 0x2ce387889d1136 0x26c36a868b065d 0x173c1dd818b095e 0x22242af86410f2e) (w 0x1fc43b0889d0bce 0x1ac437d8b4f133a 0x2b0419840b59136 0x209c08a810f12de)) (q (w 0x1cd41b784870966 0x298443e8555016a 0x267451e87610f92 0x224c44889e3182a) (w 0x1144238844d08de 0x36c10d80b3087e 0x2224446889706da 0x1ac438588a10e26))) (q (q (w 0x226c38288a30bce 0x1bfc387889d008a 0x223c43d85248167 0x2cc43b88751136) (w 0x1c143878889113a 0x36c02286ff0e26 0x2ce446889706da 0x1b6405aca2d09c9)) (q (w 0x1cd210dc2e90a02 0x157c201825386de 0x225c4ec88650d5a 0x5d632c8174869b) (w 0x28721ddc41d0809 0x26aa243c2e50e46 0x2f2a257c5a90b4e 0x20242af8bd30f82)))) (q (q (q (w 0x1572292c3bd09f6 0x101420e8423093a 0x157c5e587c30d5a 0xef42878ac31016) (w 0x278c1a6449d8a4a 0x202c13b859c8cbf 0x19f41b7855f110a 0x2bcc4ce84031796)) (q (w 0x167c30987c91542 0x197c32c86a70d46 0x226c44e85e71122 0x203408a8bea8cbf) (w 0x197c20e84230aba 0x36c44e8525093a 0x1474446889706da 0xef429688910dfa))) (q (q (w 0x224c35e852f111e 0x11444d80b30a56 0x143c5518adc893b 0x11c423d864717a6) (w 0x1392292c6bd09f6 0x62c16a82f71812 0x1af455187bd0ba6 0x1e5e05481068cbf)) (q (w 0xeec431858d050e 0x22142af865f0efe 0x143c561831f1016 0x1b0c44d83bd1562) (w 0x21962808bd28f83 0x222441384b317a1 0x21944208113021e 0x1d843f083bb0aba))))) (q (q (q (q (w 0x27644ce8aa30d5a 0x278c29287c115ba 0x36c24e81751142 0x1474446889706da) (w 0xef429688910dfa 0x224c35e852f111e 0x11444d80b30a56 0x173421f89da8777)) (q (w 0x2b7455187bd09ce 0xc9c0ba85e513c6 0x1974374887302ba 0x36c1dd88a3147e) (w 0x1474446889706da 0x223c1de852d0dfa 0x14ac44986bd0a5e 0x5d6022889b0166))) (q (q (w 0xb1445186d109c9 0x9042f2888702ba 0x2a8c3de88850b9a 0x143c56e80b11456) (w 0x22844f1855f044a 0x11e43218647104e 0x5d423784cd0762 0x223c44983bd0d7a)) (q (w 0x14b4297852b1122 0xdb4059851d0dfa 0x11444d8897111a 0xa6c2118b488163) (w 0x444413880d12de 0x42a059c889021e 0x10fc5ec415d982e 0x2f1427189e30ea6)))) (q (q (q (w 0x1fc43b48a29133a 0x2b0428086d90ff6 0x228444486c31082 0x167c035859a82eb) (w 0x2ba44f18615070a 0xccc3b08767133a 0x444413896f0536 0x22844448175021e)) (q (w 0x21943c9884082eb 0x1f0c1ba883f080a 0x157c32f8bcb0efe 0x143c4258ab11586) (w 0x14b437e84d706ce 0x226c297888f077a 0x22141208ba88777 0x174433e86d90316))) (q (q (w 0x2d3c56e87f1110e 0x1e745518a290436 0x145c41f88410437 0x14b444886bd09f6) (w 0x1276297888f077a 0x1af4280821b17a5 0x157c393421b877a 0x1ef43e48bcb0c26)) (q (w 0x10142f3877f1542 0x127410d88410f26 0x36c44685e70776 0x14b444886fd0162) (w 0x574297888f077a 0xfda1ddc0451136 0xa1c323849d8126 0x2f542d5858d0066)))))) (q (q (q (q (q (w 0x149605781068067 0x1b463e7858d904e 0xc7c44280330aba 0x2234287884b1562) (w 0x1b0c26b80db112e 0x2b72019c0451122 0x2f5455185ab13c6 0x14b437e8897107e)) (q (w 0x278a393c4351136 0x179456e86250b56 0x14045e9821b1546 0x2eca10dc8910d7a) (w 0x157410d8841021e 0x227421a80330e4e 0x14bc448888f0776 0x36c0ae86fd0a5a))) (q (q (w 0x226c35e80b106ce 0x191a019c6c3008a 0x844229415d8bae 0x203416a82d70686) (w 0x1014420842305ee 0x1f0c3bf837510ca 0x157c1de8bcb0cbe 0x223c2878ab11586)) (q (w 0x14b4297853b1096 0x2c41b38c170dfa 0x2274019889b09ae 0x2cac36a421b808a) (w 0x86e10d810a8777 0x209a32fc63d0665 0xfdc0ae437186e2 0xa9c1a08ae505e6)))) (q (q (q (w 0x1c064472789aa 0x84c140865b0022 0x134c15486a5042e 0x221439385ab179a) (w 0x143c5588ac3063e 0x225c37f852d0a76 0x1a5206dc70f01b6 0x42a269c3331312)) (q (w 0xcc10d843501b6 0x2c41b384d70d86 0x36e0038acc8067 0x84c10dc00d0022) (w 0xd041a182b50562 0x10fc3234727912e 0xb542ff84528f27 0xc9c28a848505ae))) (q (q (w 0x42c0228ab10a1e 0xce05880331146 0x1160df81850435 0x2ffa3e0c7bd0b99) (w 0x224c085852b0ea2 0x31456640338066 0x11b44d547518186 0x212e1f484f0907f)) (q (w 0x12aa433c4590955 0xf1455948758716 0x1424131845509e2 0x2c4019851d0f3e) (w 0x1c0068acc8067 0x18cc50d86d28163 0x193c33585610bce 0x21ee2a286fe90ef))))) (q (q (q (q (w 0x5a427048818a6e 0x13861b7840282d3 0x2672443ca710f61 0x2b0436b87f11586) (w 0x13ec47ec7131112 0x179436948ff9146 0x226c514875d0fe2 0x2244222887709c6)) (q (w 0x23fc37f852d0a5e 0x224c35c851309f6 0x227c327866b0a0e 0x225c1b685111146) (w 0x227401983bf111a 0x141c44985231132 0x21de446889706da 0x22442f284450c7d))) (q (q (w 0x1ae444b852d141e 0xcc44f88a10c9e 0x2a94244463f8e1e 0x12cc05788ff89c6) (w 0x240633586b9088a 0x1444451863f0dfd 0x1c3c27d85071126 0x225c1b688a110ee)) (q (w 0x224c2918881111a 0x223444b836d0a0e 0x1b4c54d84028c7f 0x1bfa43bc5e7077a) (w 0x23f437f48818a6e 0x193c33586b909f6 0x228c019889f1142 0x179c3ae889a91fb)))) (q (q (q (w 0x18cc369855f0bca 0x1e6c51487d90fe2 0x14bc448844509c6 0x144c27d88fd0a5a) (w 0x19ac28388930d72 0xcc44f88a10c9e 0x225c1b685111146 0x215a289c89d111a)) (q (w 0x1d7242bc8930a3a 0x18cc369855f0bca 0x1e6c51487d90fe2 0x220247ec6b909c6) (w 0xa241a048818e1e 0x2b7434882dd1586 0x261c3f8859f14ee 0x1e6c5518a2910c6))) (q (q (w 0x224422284e311fa 0x302c296852f0a72 0x215c289870f1102 0x2284335864f0c7e) (w 0x228c238847709f6 0x141c44986b90a22 0x227c446889706da 0x1f043bf45138066)) (q (w 0x15842f38057077a 0x2234447875d1136 0x2b7202bc8930d72 0x19d42718aa30592) (w 0x304c2968891088a 0x11ec23b84fb0d4e 0xdb428388930d72 0xcc44f888d112e)))))))) (q (q (q (q (q (q (q (w 0x2242164c5130e16 0x18f41974513950a 0x224c29182c88c7b 0x223444b836d0a0e) (w 0x15ac12988768593 0x1ae444b888d1136 0x227444f88a10c9e 0x18fe149869084a7)) (q (w 0x12c0018aa90831 0x184c4e284028f83 0x3fc03d834290af 0x14bc47e407b85ee) (w 0x135c335888d0dfe 0xcc44f864f088a 0x122453a833281ff 0x209c259829b015e))) (q (q (w 0x43c4b788891586 0x215a43bc1110226 0x179430481bd01e6 0xefc2d083730eba) (w 0x223c44e888d1132 0x60410880da81e7 0xd0c07280e1053e 0xbdc03d88850682)) (q (w 0x1ee44b8ac3063e 0x1cd43d5836f0961 0x3004319855f0786 0x19ac56e89d91642) (w 0x1ec55840db8afe 0x107421e80f301b6 0x21dc2ab855d0a5e 0x3fc28084ff1082)))) (q (q (q (w 0x225444b88a30c9e 0x228433582c91116 0x171444e86b909ae 0x36e019889f088a) (w 0x1ba413081810435 0xc9c3c583410686 0x42c079c8971586 0xc9e368810a81ff)) (q (w 0x36e16480db01fe 0x36c38989cd1111 0xbbc51286d681b7 0x3fe35c864f0a02) (w 0x1282258c0db0a25 0x138621f84dd09c2 0x18240de809b0da9 0x8942af875d0bca))) (q (q (w 0x135c44686370c66 0x1a4204dc8a30d72 0xbac17685eb095e 0x129453b86d30ea6) (w 0x1ab404d843f09c2 0x27643f087f11642 0x223c60a899d15ba 0x118c42a888b112a)) (q (w 0x19ac446889706da 0x1c4c444889d0d72 0x227c38288a30c9e 0x14b42aa841d0066) (w 0x6f4304409b8592 0x176c27fc5e309c3 0x7c420583bf0d5b 0xa6c06c46d18942))))) (q (q (q (q (w 0x197c44482890ea6 0x25bc56186d108ea 0xdb42aa809b0866 0x19ac164888d112e) (w 0x2244296889d0d72 0x1c14389888901b6 0x2284019889f0962 0x4543b483708137)) (q (w 0x3fc36b896f0ff6 0x222435c850105de 0xa6c32f40d98c9e 0x444087896f104e) (w 0x26c56180d91082 0x1c4c38288891146 0x1ae4450866b0962 0x26e44e8033113e))) (q (q (w 0x210444c850104a5 0x228c520807b00ae 0x227c56180f31562 0x22342b5889d09ae) (w 0x201c21e888f083a 0x14bc20e8891111e 0xb242ab855d0a5a 0x226c44f88a10cd6)) (q (w 0x122202bc09b0066 0x12cc1de80af0cf2 0x14bc448888f088a 0x1f3c41386ff0a5a) (w 0xcc44f86b90cd6 0x226c45080570216 0x1b8444c40578136 0x223c1de834c80f7)))) (q (q (q (w 0x1f242d0887d1132 0x1074561899d0612 0x1ae433582c90aaa 0x193c38988890dfa) (w 0x179c4508033113e 0x227402b87051146 0x223a06dc09b1136 0x210444c80b302ea)) (q (w 0x2b0c18480d90b42 0x193c2f380db0aa2 0x1c4c38288891146 0x26c44d80570dfa) (w 0x227c35c88a10cd6 0x1ea02bc89d0066 0x1a3c4cd855f0b3e 0x298c59087e10c66))) (q (q (w 0x228c244864f0f1a 0x223429780f3015e 0x2244019889f0cd6 0x26e011812680f7) (w 0x1ae4164807b0dfd 0x133441384ad113a 0xdb425d8891088a 0xcc44f888d112e)) (q (w 0x2ce531865080f7 0x1ec34d40db8ec2 0x209c25686b90cd6 0x12ec4488445099a) (w 0x227c446889706da 0x2cc3f0407b8066 0x228c14d864f0d26 0x1ec38987051112)))))) (q (q (q (q (q (w 0x209c25688a10cd6 0x12ec4488445099a 0x223444b836d00ae 0x1eda03dc033113e) (w 0x1a4a059c9010a02 0x2cc56140ff8e42 0x111443b88411562 0xcba059c66b113a)) (q (w 0xa6c37482dd01b6 0x1b0406c88891146 0x111443b88410166 0x1ec2a7866b113a) (w 0x133423c8891104e 0xdb402b84ad0976 0x2284164888d112e 0x2c202bc033113e))) (q (q (w 0xbcc5728345042e 0x225c39382a705ea 0x2ac418f88850b1a 0x14b4448870f1586) (w 0x1c3c16485570216 0x85c5e3407b80ae 0xd14140827f0dc2 0x8942af82890b3e)) (q (w 0x18dc31986930d1e 0x1e345318b210fc2 0x228c24488850c9e 0x14bc07980af063e) (w 0x1ae4335888d1816 0x224422284ad0e1e 0x209c1648033113e 0x225c1b684bb099a)))) (q (q (q (w 0x1a6a058cac3111a 0x111425686b90cd6 0x2c4019889f1122 0x1ec25d84cd104e) (w 0x2284446889706da 0x1c3c542407b80ae 0x15c03d83271122 0x1ee29586fe80af)) (q (w 0x2f2a058c3d109ed 0x193c2b0899b15ea 0x15c40088928167 0x36622589b080af) (w 0x2b3202bc0570215 0x13c427a808f009e 0x36e22584a51836 0x98a079c41d0ab1))) (q (q (w 0x14743cf80db81b6 0x225c1b6805710f2 0x26aa02bc2c9111a 0x8720bac5ed0bd6) (w 0x94e1a28341037e 0xc9e14d82e514b5 0xd141a086630089 0x221415486ab0d4e)) (q (w 0x11644b8ac3063e 0xd3610982f50685 0x1c2c26580450215 0x223444b836d00ae) (w 0xdc63f28612808b 0x14b4258c5251121 0x15c3e788271826 0x1ab2022c10b008a))))) (q (q (q (q (w 0x1c8c30c44cd87a2 0x147406d455d8666 0x223444b836d0996 0xb2402b80450f3e) (w 0x15e28084e2808b 0x117206dc0990b45 0x89416b42c984ca 0x16363ec879a8997)) (q (w 0x12aa2d1c2f71561 0x13f43b84651804a 0x1b9416486ea8cbf 0x86e44b821a8593) (w 0x2e52331c3bd09cd 0x1b4a33cc2c908ee 0x5dc348469b94e2 0x1b4a356c5a90c32))) (q (q (w 0x24c23046c18bce 0x2882368c4a90942 0x15a42ed46e18ad2 0x1c8606288748dcb) (w 0xf9e1f383e30b99 0x225c370836300f9 0x1b8632786c080fb 0x1c8e07683d709ed)) (q (w 0x1c9e2ce83a70b29 0x12a23a9c2f905b1 0xe0c1b6475d8716 0x1f964c5832e8f6f) (w 0xcca400c23d0c89 0x39416c48078ec2 0x117a43bc1a910af 0x156243cc4f7012e)))) (q (q (q (w 0x218a43ec70f0142 0xa641874881875e 0x183c348488583f6 0x6b604c81ac9113) (w 0x5d414c81fb0659 0x1b6436b86550ca6 0x176c0cf860891fb 0x3e406f49038bc6)) (q (w 0xb6207cc34101ba 0x241e17a8905833e 0x14b443e84bb0aad 0xe04368490b8e1e) (w 0x16b4431497386c6 0x1c7c3ce45ad86c2 0x2606120827e8e3f 0x37406f808b014d))) (q (q (w 0x262e0c582c28117 0x176c2f183f309c1 0xaa4386833e89c3 0x164c0158166931b) (w 0x95c12549998b2a 0x6aa4d1c287050a 0x176c2f185f9009a 0x26de062875c935b)) (q (w 0x25da4dcc47b1731 0x2e624bbc47707de 0x16d638483630b6a 0xcba43cc87909e1) (w 0xb9450e49bd85ca 0x17dc18086ea937f 0xd8c1d58b98938b 0x1c6e38d877a93b3))))))) (q (q (q (q (q (q (w 0x65e38b8739032d 0x1ce651e87d90c65 0x11fa3bdc23f050d 0xab435549db84ca) (w 0xd8c1b3804493bb 0x121e243861893c3 0x16fe2df813908fd 0x86a4f1c23f1599)) (q (w 0xa14140815b046a 0x27ae0d4819f0ea2 0x16b24f8c45b0c95 0xfb427849f38752) (w 0x271c1bc49f787e6 0xfbe1f7836c93f3 0x4924fdc2eb065d 0xbd419f49c7938e))) (q (q (w 0x28561208c0e941b 0x1c5a03fc1c300fd 0x1b3a50ec1250ed6 0xd9c43c46cf876a) (w 0x21e2513c4cd09c2 0x164a51ac77d08de 0xe941c84a39870a 0xf1443c43918822)) (q (w 0xe1c4dd84a89477 0xd8c3308b3a9377 0x18c02f8acc8cc3 0x16dc2d58ad280bf) (w 0x289e1e88a269483 0xb261b685f50591 0x290e1b1837b0da1 0x178c52ac049082d)))) (q (q (q (w 0x193c53b4a6987aa 0x1cb6396877694eb 0x1dde0fb81fb0e39 0x52e2d2814b0b0d) (w 0xd02135c26b0d21 0xfac5c545a58552 0x2a6e0768bf89507 0x2a9622c80c30949)) (q (w 0x2aa622686590c85 0x2ab622d80eb09f1 0x1042557c3ed0c49 0x10bc5c94ab9878e) (w 0x19a440a8418885f 0xdec4294815870a 0x952576c3611583 0x2abc431425587da))) (q (q (w 0x95612a8a0e955f 0xb6a57ac5af1791 0xfac5cb4b09848a 0x2c863a48122963b) (w 0x297633b822d14b9 0x14d4254809303e1 0x23c5ec4b25870a 0xebc39a4b2f812e)) (q (w 0x5e40b34b318b26 0x2d261b386049673 0x296a5a5c4450911 0x128252dc64f0cd6) (w 0x12825aec37b08b2 0xb225b1c45506f6 0x9fa164c705147e 0xbcc10d4b67844a))))) (q (q (q (q (w 0x143e287889e96db 0x2dce352847908fd 0x26aa5bbc47f0d49 0x268453b42f185e2) (w 0x5d24d0c6f70c9e 0x1a525c3c6550ca6 0x2e2637b85a9053a 0x49a53dc2a714f5)) (q (w 0xb625c6c0270126 0x13142544b938346 0x2e7632388bc972b 0x178a5cfc1a505b5) (w 0x1c144604ba18ad2 0xba436c4ba78a02 0x12a423789c09753 0x2eae37e8563070e))) (q (q (w 0x2ebe2d385a902e9 0x2e76326864f1739 0x105a5b0c6b116c1 0x7425d9c6fd00ce) (w 0xa544fd473b8e76 0x7ac0f6871693f7 0x7b61e3842a83d7 0x22d4008800d14cd)) (q (w 0x8c0ed8b388857 0x2ce604a864683b7 0x78a215c0070855 0x19c20d4bb58406) (w 0x2ef623783f69777 0x2f0e5aa816b03cd 0x2e125e2c3d11469 0x1bb40f34b8588ee)))) (q (q (q (w 0x193c45e46ed83ca 0x13dc04b84f0978f 0x1276237849c9793 0x2302588ca631621) (w 0x2f3627d85010dd2 0x178c2ee83ed07b1 0x10ae45a842a97a3 0xb5a5eac2b10681)) (q (w 0xc0c1a04bdd848a 0x7cc2d084d297bf 0x1a544d2858889a7 0x2f9e0bf816a97c3) (w 0x13fe372856909fd 0x8f611e865b0c89 0x1fc430986890da5 0x1bcc07f46898f92))) (q (q (w 0xbcc21540ff8dee 0x25416a4be985ea 0x10144564beb85b2 0x2d2a5f6c6f900d2) (w 0x1be40824b4b8cea 0xe1c031841297df 0x2fe60a281d28827 0x13ca5fdc88104a9)) (q (w 0x104420d8977008e 0x26e4351497787a6 0x2ff611686349373 0x16fe5cc85bf1675) (w 0x18ca586cb0d0c25 0x2c3c13947d78fae 0x2e342544b0f8c66 0x80c56b4b3b8942)))))) (q (q (q (q (q (w 0x2a45f74bff826e 0x161c0e685ce97df 0x2ba44d78b4f0c2a 0x7420e6c6f10dea) (w 0x64c4e94c018e8a 0x147437f49d396ea 0x6fc12c830c9807 0x301e048812a980b)) (q (w 0x13e427b847107dd 0x302609b81ae87df 0xe3a2f4c5e90da9 0x303625584a5074a) (w 0x1154321825b0c95 0x7e60fc812e9823 0x232260ac1610509 0x305e16e82e505ae))) (q (q (w 0x3066094812703cd 0x105c1c280511785 0x5fc0b34c1d8832 0x1f6a0b3c5930b3a) (w 0x11bc2544aeb95d6 0x74a611c3870ac6 0xebc2cd4c25829a 0x30a61c2859c984f)) (q (w 0xa025dfc145177d 0x2b4c09c817b0496 0x15843194c2b9346 0x30be1dd8614985b) (w 0x542618cae11299 0x2d0a0a8c3490e5a 0x1d140e74349934a 0x2696116826e8e5b)))) (q (q (q (w 0x15dc2bc8a391289 0xa360f9828c9867 0x30d623784931381 0x12a21a5c71b0695) (w 0xaea38dc3af074e 0x1a9c5d6825d066e 0x6f40e380528577 0x2eb60e28608838f)) (q (w 0x30de61580231345 0x30e601180250b39 0x2f642ce84590ad5 0x11c427b4c3b870a) (w 0x2d9a61ec73708be 0x1c940e782c3028a 0x2c6436a4b678e8a 0x30fe04986469633))) (q (q (w 0xc5c11382e70585 0xc5e1be8c2685cf 0x30b2613c5610b9d 0x18d2616c6f10dea) (w 0x1bc437a8c418ac2 0x17741f685e29887 0x2bee0f98afa988b 0x2df2623c4230c31)) (q (w 0x42a5bec52b0796 0x17cc2ee4c498642 0x17745d682d89897 0xc842874bad988a) (w 0x3400387a88a1f 0x7fc0034c4d9296 0x1c5194c4f840a 0x10aa519c8cd001a))))) (q (q (q (q (w 0x18a445d4c51863e 0x1392629c41d0846 0x1c7e37c86f30e3e 0x1c094812703c1) (w 0x26a62ac143001a 0x26e0f181e1008e 0x2fac18f88ab0332 0xbd40cc82d90332)) (q (w 0xad415882a718a2 0x315c1908a7a98af 0xc7c18d88a494f7 0x28ce0088a32914b) (w 0x29ee1538a7b1149 0x314238fc3bd0e3d 0xad415882a703fe 0x1bac46042b194f6))) (q (q (w 0x29f253dc4fb0a02 0x26a158c2a70562 0x4462a4c5797d6 0x315e62b82d898ab) (w 0xc544ef4c598332 0x316e238846093bf 0x3176373847b08b9 0xc042204c5f8dd6)) (q (w 0x2c6658c869098c3 0x28c2631c6f70de6 0x68c0038c658022 0x2cd2633c8e50332) (w 0xefc0e186350bba 0x1a443f08b010136 0x1bdc379857f0b42 0x2fac194822505b2)))) (q (q (q (w 0x90447688dd11ca 0x2baa59acc6705aa 0x166c21186350b3e 0x9440988df0abe) (w 0x7a410080691872 0x26c0f38c610403 0x1bdc3798b3511ce 0xb6415788ef0512)) (q (w 0x2fac1948277044a 0x90447688dd11ca 0xa841558c6705aa 0x277c18d88c31586) (w 0x1b9a575c2b1062a 0x19340f081c30e0a 0x2fac13b832915d6 0x319c46e88e505aa))) (q (q (w 0x2b0c4ef82a10556 0xac418d83151186 0x1c0068c6495d7 0x80c04d4c6191ca) (w 0x2fac16c88eb0407 0x319c46e830115d6 0x3184561831b1186 0x277c15082ab062a)) (q (w 0x8042204aeb8562 0x2cd4473809b03ce 0x23b4327820311d6 0xb64112824104ee) (w 0xa2437b86f305aa 0x319c15788ef11ba 0x3184561831b1186 0x23c44ef82a10556))))))))) (q (q (q (q (q (q (q (q (w 0x2fac18a82b115d6 0x2b0c18d88c318ce 0xac44ef82a10556 0x16846314201862a) (w 0x1c3c5ff44418bce 0x2394327844111d6 0x110618a88e711de 0x2cd6322880b0add)) (q (w 0x17143ff844111da 0x110618a88f10512 0x140432680b50dad 0x3ac04b88e30c8e) (w 0x177404d83b5077e 0xb6c22088e91526 0x1be4379816104ee 0x78418a88f111ba))) (q (q (w 0x6fc17f81c5108e 0x3184575820105ba 0xaac18a88c318ce 0x2b0c4ef82a1055e) (w 0x2c5205ac2b10636 0x806313862b07e2 0xabe16d81b905ad 0xac6473837311c1)) (q (w 0x782220c25d05a9 0x2712575c18102f6 0x317618085f718ba 0x318e38185fb17fd) (w 0x31960cc8b5305b1 0x77a220c2570881 0x2b5a634c18102f6 0x31ae09f870f0be6)))) (q (q (q (w 0x18aa636c71b0b81 0x1dc40fc4c6f8142 0x7e65c485a716ea 0x1c745c4c7ad06f1) (w 0x13e45d883da98e3 0x31d60af828698e7 0x31de15982b7000d 0x18da227c44f06d9)) (q (w 0x92416b4c799602 0x1bcc0b4840898f7 0x2c5c63d41698df2 0x2d665ac891c98f7) (w 0x208e411864f103d 0x228444f85011341 0x146a63ec8411146 0x23fa63fc5570dc6))) (q (q (w 0x111437c86f70de6 0x195c37348ff8a02 0x1bcc1e784e48caf 0xbcc1a043cf8df2) (w 0x320e1f986049903 0x110437486e7034a 0xd0442d8344990b 0x20a405a885b8e26)) (q (w 0x277c53e81cb0582 0x167c2ca4c87863e 0x322e18f8a669913 0x3ec07e83f500b1) (w 0x3ee326879280b3 0x1bcc1de84231625 0x1e4e18f88ba87eb 0xd0a45dc55f1911))))) (q (q (q (q (w 0x32264ef8b138e26 0x10fc22d80571161 0x323618f86f90de6 0x323e38682b70689) (w 0x1a4a648c525115d 0x2a8c3f08c8d178e 0x10fc244878d14c6 0x2f1e18f86f90dee)) (q (w 0x1404458852b1699 0x91445e4c8d89f6 0x323407f89a1173a 0xc7c05784b3178e) (w 0x2f1e54288ae973b 0x1c4c1a28289173a 0xc7c4608843117e 0xbe417b82dd190e))) (q (q (w 0xbd41798c51191e 0x191a5cec9df1912 0x1625eecbdd012e 0x1ba202cc00b01c2) (w 0x984373c6e71906 0x1c1c5f58341034a 0x309c45b4c8385e6 0x22b43f88b2f15e6)) (q (w 0x24041fa86d3115e 0x180c45885e714f6 0x62c0d280eb1172 0x1be43798beb05ae) (w 0x210c18f88c10c9e 0x22fc5ee8059117a 0xcf4159826104be 0xbcc3c981e9190e)))) (q (q (q (w 0x320c18f880f0476 0x7fc106820518a2 0x29f44ef8b9d0416 0x72c160831f10b6) (w 0x216a02cc9df14fa 0x277c53e81cb0582 0x14bc57b425f863e 0xfd620e8423115a)) (q (w 0x261c2e788bb0d29 0x185c3e487cd15e6 0x1bcc50288b707ea 0x2f1a1fac5e70dee) (w 0x75c45c83f50966 0x6940d181d90252 0x16464384410316 0xacc45f82891156))) (q (q (w 0x82c407833d03d2 0x29f44ef820d0f26 0xfd464288c087eb 0xc7c53e820d067a) (w 0xbcc12f8261027a 0x277c1798b1313be 0xcf638989de84bf 0xfd60f081a50401)) (q (w 0x2fb430983b903f1 0x1fdc5508ae9130e 0x216445487f10ff2 0x22b421185e71166) (w 0x194c030880f00d2 0x284445841f98caa 0x22d445584fb0a02 0x2d840fc80fe8773)))))) (q (q (q (q (q (w 0x16043ae88b683f3 0x101c2e786130a5a 0x2a845798ae9115e 0x1a243fc84ad0966) (w 0x108c1dc8b6103f2 0x22e4456880f0bce 0x4a4034802100c2 0x62c0d281a3059e)) (q (w 0x1be43798aeb03ca 0xa244558059190e 0x22fc17b884305ba 0x61c1fa8793191e) (w 0xd0c17a8be902f6 0xcf453e86c313be 0x72c160885b063e 0x16618f89df14fa))) (q (q (w 0x230438382f90685 0x16618f89df00b2 0x1640ff820518a1 0x1664ef8a7d04be) (w 0x7e6295852d07ed 0x97e2528c1b018d 0xcf621b843b06d9 0x301c010802703c9)) (q (w 0x10de142827f0773 0x1a9435383af0e31 0x9441f283a08877 0x1b4c30981b502ee) (w 0x176a0bbc6150daa 0x5d20dac5dd00a2 0xe8614e8297096e 0x9945eb804d05ad)))) (q (q (q (w 0x78212dc25b0b03 0x1852344c1bd0386 0x1e4e0f987198b42 0x294242cc2f9067d) (w 0x16b242dc51d0956 0xd8c1ad870f0142 0x22a62968b948b5b 0x3ba455c52b1781)) (q (w 0xadc42c48b3809e 0x22d61f289aa856f 0x22de56e87bd0b9d 0x8d412b8a9714f9) (w 0x22ee07484f484af 0x1f5e33987d70b09 0x170a1b8c5e706e1 0x1a863508187075e))) (q (q (w 0xcb253dc99503a1 0x29ea39dc1930e76 0x64c2e74b138326 0x2e5635a86fa965f) (w 0x1c5a34ec69d0509 0x19420b4b9d8e8e 0x301a5e3c52f0866 0x794142827f00c2)) (q (w 0x31461548a0c984f 0x320e46b84b31055 0x321645f84b31051 0x1aaa643c3ab0b85) (w 0xa941a24c898552 0xed41e74c8d840a 0x2a365468a18991f 0x18cc649ca1b0da9))))) (q (q (q (q (w 0x12841d389b0992b 0x221e44385869363 0x92a024c04903c1 0x325e142827f0122) (w 0x307264cc3ad0071 0x69c5034c1d80ce 0x12602481e4940f 0x326e0c2817f03c9)) (q (w 0x2e04026862303c5 0x32762db82008c47 0x327e25083a70d55 0x301a650c1dd05b5) (w 0x328e16b82d90346 0x15aa652c1a517ad 0xd545c6456b86ae 0x127624a849c971b))) (q (q (w 0x181a653c0591149 0x19402f46078af6 0x25b6298896c80bf 0x32225bcc53516f1) (w 0x1c1c42c4c898e1a 0x2a0e1a98a8290b3 0x195a58ec3551639 0x14d40f846578e02)) (q (w 0xd36388834c83e3 0x2a7a217c535085d 0x14d42094ca98e0a 0xca600883288827) (w 0x1bfa173c6b505cd 0x14d46114cab8a66 0x2d2e28f8b4a9847 0x2a5a631c13f18c5)))) (q (q (q (w 0x31463a4a978e22 0x1ed62bb87b498eb 0x15a5e9c52117a5 0x148443240578a46) (w 0x219629a89ba8a43 0x290a2dac3650b69 0x19c40a549bb8a6a 0x290e29a8b628297)) (q (w 0x31725b1c0091755 0x1afc5974bab827a 0x131e2638c9e965f 0x13223fac3670fe9) (w 0x295c5e044c98012 0x28864798a209783 0x1b8228fc51f1201 0xdac33046e18d6e))) (q (q (w 0x198629a881486d7 0xfba40ac0031839 0xc4414643ef96ae 0xc461898afa851b) (w 0x10ea480c3551869 0x2e9c5e6443b95c2 0x2e9e09b8c6a95f7 0x31ba12bc71104ad)) (q (w 0x4dc64e4bcd8e1e 0x200e1b08802983b 0x2eba0bac57502e9 0x15d45c34baf8ae6) (w 0x2e1e0098c3a8aeb 0x188a4bbc00f12ed 0xc4c26946238dfa 0xc6618c8b6689a7))))))) (q (q (q (q (q (q (w 0x1be037800300e1 0x176c2ee805107b1 0x126e295849a80e3 0xca25b3c5331749) (w 0x1c3434c43298286 0x42629781088d33 0x2d7202bc6b300ad 0x9145ee4b5d8a6a)) (q (w 0x1fd629787f4974b 0x20521b5c70106d5 0x4fc5ff48158a6a 0x1246248890097bb) (w 0x307212bc25904ad 0x14cc40149018e12 0x289e2998a269007 0xdc24bbc53312ed))) (q (q (w 0x1c1443943718d62 0x27ae0d289ea90e7 0x149637c85251051 0x75c2158261067d) (w 0x55c5f48beb0332 0x2be657c8a0c8857 0x23345194bff8386 0x202c2eb86449467)) (q (w 0x19460108650983b 0x3ba61ac15f1345 0x2f3261dc003000a 0xf445e3420f841e) (w 0x31762d08584979b 0x163e015858f17cd 0x15e40e28c550435 0x53a635c62b0c52)))) (q (q (q (w 0xa7c19f414f8036 0xa9414f8c5498df 0x327e1d88698993b 0xa02656c3611629) (w 0x327462a833f04b2 0xda42bd8070995f 0x2b5c154833e9963 0x1c4409f81bd16a6)) (q (w 0x7940b08ad903c6 0xa9414f821a9967 0x15e42bd8626996b 0xe3e1c784a88c4f) (w 0x32de2968ab70872 0x7140dc8a4517b9 0x291601082848373 0x170265cc53d0dfd))) (q (q (w 0x58421d4cad995a 0x1be437b8aa68877 0x165439385c2954f 0x1684588848c9977) (w 0x2c4637c86f706e6 0x301a079c4fb01e5 0x151c3744cbd8052 0x17746228608997f)) (q (w 0x340088c189983 0x7fc1028143189e 0x3400887ec9833 0xaa4627c94d000e) (w 0x330e0c081ff053e 0x3316497864f1265 0x19222e9c3bd0ba5 0x14bc5044cc78c9a))))) (q (q (q (q (w 0x3326002811900da 0x140cc820305b1 0x14e454c42038012 0x61c62a82610dd2) (w 0xcdc388820d0c4e 0x333604780f09997 0x326a667c3ed1629 0x2c54b8be91992)) (q (w 0x2a437c81069993 0x327415481b899a3 0x189c1a28343194e 0x45c0dcc711041a) (w 0x334e29584f6994f 0x1fc45148bd31162 0x186c30386d904aa 0x230445c86f30bca))) (q (q (w 0x1c7c4584607863e 0x10d429e83db07de 0x189c303862918a6 0xfbe18f88ad1172) (w 0x13dc1ed83e904a9 0x13ec28088b10a56 0x210c2dc85af07de 0xb3c0c488c11202)) (q (w 0xb7419b82f905ee 0x4dc0dc87110c4e 0x83445281e1034a 0x18aa167c31f101e) (w 0x2a5c0c383db9972 0x1a400e8061059e 0x1c44106815503ca 0xfd200ec0030372)))) (q (q (q (w 0x556130862b197e 0x2b5c3d18b9b1629 0x14b458b875d01e2 0x189c2568c85115e) (w 0xaf413080050006 0xef403d88b0859f 0x179462943ef9172 0x2bcc1f785d117da)) (q (w 0xb3c34a87e11542 0x203c0aa859f0226 0x62c0d280611172 0x1bdc37981e103ca) (w 0x22fc1448cd10372 0x189c1018c77057a 0x2a5c6538711041a 0xc7c452801d17d2))) (q (q (w 0xd846658b1482ab 0x8343138ad70b82 0x32fc10042cf8e22 0x83438882cf0c56) (w 0x78c1f7c1a5152e 0x6e40aa81630046 0x80c63b82bd04c2 0x329c388820d0c4e)) (q (w 0x229400e8be9152e 0x58c1f74155863e 0x22b403481e503c6 0x31dc15e826102aa) (w 0x745f48a970406 0xc7c388820d0c4e 0x7665388a50372 0x5560f2856d0831)))))) (q (q (q (q (q (w 0x5540ee8b871921 0x10c431582cf0a5e 0x20a466881b90df2 0x189c00882b3194e) (w 0x68c6458711041a 0x2fa454b8199003a 0x33220aac31f114a 0x554218862b030e)) (q (w 0xc7c0dc820d0e22 0x7445281a31916 0x22bc57d851e82ab 0x1bfc075852d1162) (w 0x22fc5d288bd162e 0x442d58a9704c2 0x79464d816b17d2 0x834313811900da))) (q (q (w 0x20a445281b90e22 0xc7c00e8c8b194e 0x5aa101c31f1086 0x1ba40f2817b0856) (w 0xbe408c854700da 0x80c315820110b2 0x6640dc820d0e22 0x7445281a31916)) (q (w 0x6e4089831f02aa 0x229402382d882ab 0x5ac5f58c8a82d7 0x78c00e88a505ee) (w 0x2ffc667417b841a 0x2f9c2d58b511532 0x18ac314852f0b1e 0xace10687110862)))) (q (q (q (w 0x2fa417a817f0401 0x1c44023816b0ea6 0x78c0f088a5063e 0x2be215ec20d02aa) (w 0x18ac1018be70b56 0xacc15e806d00f2 0x5540f081e302f6 0x22940dc820d0e22)) (q (w 0x2fa20aac01d194e 0x322c3158beb02fe 0xc7c388805d00f2 0x78c0f0801d0372) (w 0x8344528155034a 0x2fa40bf83da82f7 0x78418f871102d6 0x5540d2820d03c6))) (q (q (w 0x2fa20b5c1b9114a 0x1b45f5843115aa 0x78c0bd816b1916 0x740aa81a503c2) (w 0xc7c1068711114a 0x55613b82d4803b 0x83400e81e1152e 0xbd41798c5482d7)) (q (w 0x7840a9816b02f7 0x74388820d0c4e 0x5ec0a9827c82d7 0x66464e8a970596) (w 0x1c44106862702d6 0x32ba0b5c01d19a2 0x3344388820d0c4e 0x31aa101c01d02a6))))) (q (q (q (q (w 0x2a5c101813d1972 0x6e410681cb0e22 0x2a9a101c01d02a6 0x20ac1b98c83015e) (w 0x14c4636427d8636 0x233c2cf827d1192 0x1e04245427d8636 0xdcc64180af080e)) (q (w 0x32dc27988c9087e 0x151c00780470096 0x107403c806d0a7a 0x1be437b827d0c56) (w 0x231c41588cf0c4e 0x2cd446a40798636 0x1e745a785cd0ac2 0x1e446583bd0a42))) (q (q (w 0x1bcc4228a9f118e 0x236405a88cf028a 0x44c3ff831b11a2 0x2f742f285f30bfa) (w 0xaa413b8cb318c6 0x57c0b08203193a 0x1c44106862702a6 0x5ac00e8cd10372)) (q (w 0x334400e828500f3 0x6f465c862882d7 0x1c44313816b193a 0x1e40f0801d0372) (w 0x84c628401d841a 0x11e44ed40798e22 0x16dc4c68c890d4a 0x9041948217056e)))) (q (q (q (w 0xaa43888ae104ae 0x745588a7d00f2 0x1c441ed834482d7 0xc8410d41b98552) (w 0x6e410b80790407 0xa0413f80271482 0x2ac453e82a902d6 0x125c37f4079803a)) (q (w 0xd0406a89830192 0x2904644807905e6 0x5ac140827f004e 0x29f455887110552) (w 0xc844f54079803a 0x29f414f8ab115be 0x2b7c22982d681ab 0x2b320b5c2f3027a))) (q (q (w 0x3540b541b98642 0x9c09c8ad30192 0xa7c140898304fe 0x2ac412b82f314fa) (w 0x96c13340d5803a 0x9c0dc80d501a2 0x95c140827f1306 0x1c4455882f30682)) (q (w 0x34600e8a7d053e 0x80a06ac0c10501 0x34400e8213042e 0x3400881b8841b) (w 0x1d441424213800e 0x2a743da80f0842f 0x17cc4838c4b17d6 0xa94109819f174e)))))))) (q (q (q (q (q (q (w 0x34403c8a7d066e 0x834313801d1562 0x1c212bc1130e22 0x2bd42188435077e) (w 0x112038c7110c52 0x99e21c825b8642 0x18aa12dc5b904b5 0x1c42f8825b04ce)) (q (w 0x189c12b8a0d0426 0x7455880d1041a 0x14f456a40718e22 0x84c03886ff1302) (w 0x29f45588257141a 0x83431380d1003a 0xa9410940718e22 0x189c0388345069a))) (q (q (w 0x7453e8ab10e22 0x32d2038c20d01a2 0xd141a682138642 0x7453e8ab10e22) (w 0x84c53e4257841a 0x147c2874213803a 0x154c29682d51122 0x146c022850115ce)) (q (w 0x6f42fd85fd1146 0x278442080a10c52 0x223409f87110226 0xb5212dc3211126) (w 0x96a133c64f0a1e 0xc8441388a1066e 0x1e400e8ab1016a 0x84e1098257041a)))) (q (q (q (w 0x80a12bc2411669 0x2ac43888213141a 0x80e10680d1003a 0x111444885351411) (w 0x28a42908057111e 0xc843278a770fe2 0x56c3ff42138a02 0x227c2878981183a)) (q (w 0x224c45188410426 0xa9419088a11136 0xcfc42c82dd0b46 0x1c440388203054a) (w 0x1e400e8a7d1562 0x226200ec20d01a2 0x14c437f40718642 0x34619088a280f3))) (q (q (w 0x72101c1bd05a9 0x144a00ec71100f6 0x224a106c5010a3e 0x344389820d00f6) (w 0x1bfa109c1131082 0x191c16b809703f2 0x84c0fcc89f0a1e 0x1a044f0856f0e26)) (q (w 0x2ac453e8cb505ea 0x129428b8ab68427 0x210444881030a5a 0x1ec449820d088a) (w 0x143c0528637087e 0xb545f5822504f2 0x223444b86f70de6 0x6dc14f80cb13c2))))) (q (q (q (q (w 0x2ac417a83430382 0x2c0453e8cb50e26 0x9e416a41038fc2 0x156c371804513fa) (w 0x12b425988910a5a 0xd0c0db81030d26 0x1bdc65a82f50426 0x29f40688ab10e26)) (q (w 0x70627484a08207 0xb2c03783a300a6 0x16c0228217059a 0x31fc448827f1496) (w 0x12cc2ad86e30aae 0x223444b8ab1095a 0x85a029ca7d13c2 0x155c50884d501da))) (q (q (w 0x31f427d88931722 0x260444f80531342 0xbdc10d8179042a 0xd0416e81bf05e6) (w 0x29f45588713068a 0x2784446889701a2 0xa0202dc0cb0d02 0x85c3a8815913c6)) (q (w 0x224c44d87230962 0x86c27d85010bce 0xb7417980ff0daa 0x1f8c53886f90de6) (w 0x1b52037c6f70d26 0x27c0ba86d301ea 0x33c06684430736 0x1bcc057848d0912)))) (q (q (q (w 0x185a04fc6f90dee 0x2a401784250bd6 0x224410b8285007a 0x5e44c0889f013e) (w 0xcfc0f4821d02de 0x225442a889d00de 0x1fac394880d1116 0x1f8c53887e114c6)) (q (w 0x1bdc34987e915d2 0x2bc018809e805f 0x2a1c2878a851122 0x1ca45318a71005e) (w 0x1a4c3f587e10fc6 0x29f455887130dee 0x222c42a801d113a 0x12cc289402f901a))) (q (q (w 0x44c08c8841005e 0x40c068871300b6 0x1f40b5815c805f 0x122444f850f087e) (w 0x22643f08a631696 0x12cc0578b110d26 0x14bc4488893111e 0x1bdc017852d0a56)) (q (w 0x227453e8ab10df2 0xbe34089e1003a 0x224c295808d10f1 0x13444d08c7d09f6) (w 0x22c44f84ad098a 0x86c0bc81831302 0xb740df82f305ee 0x2d43e783450682)))))) (q (q (q (q (q (w 0x278444688970e26 0xbc41340318d02 0x34453e8ab10062 0x1a6426184b0805f) (w 0x1be4543824108fe 0x4f415c882713c2 0x2dda018c2a90e26 0x4e40bc81851302)) (q (w 0xbcc08c8340807b 0xc401e821b043a 0x16e15489e10e26 0x117c5d888ff1125) (w 0x224411f82cd0152 0x130c29d827f050a 0x327c34c817f095a 0x1c4c23f889f0d4a))) (q (q (w 0xaa44f0888d112e 0x1be2d1884105e6 0x260401984cf14e5 0xd14179821b00de) (w 0xaa402d898d18a2 0x1e5c140405b8e26 0x29f455886f90482 0x158444386d480fb)) (q (w 0x23637b86f30bce 0x2eb204fccd10501 0xefc04f82cd0596 0x1684046889b02b6) (w 0x227416e889f028a 0x344558815b00e2 0xa12046c8a114fa 0x29f404fc6f90f2e)))) (q (q (q (w 0x33e280851e819b 0x14b429588911126 0x1f404680cc81eb 0xcfc50682f30436) (w 0x228401782890e26 0x2ac453e80d100b6 0xa4064408d803a 0x8fc37f859b0a5a)) (q (w 0x5e40c2827f050a 0x6fc179821b01ff 0x40e53e8ab10e26 0x3fe53e80ff1561) (w 0x6e4076820d1125 0x2fac28780cd02ca 0x22845588a871706 0xd04089884114fa))) (q (q (w 0x3fc10e81b70e26 0x32c08183410232 0x1c52065c01d0e26 0x131437f859b0a5e) (w 0x60c0c284a701be 0xbdc10d80a702f2 0x2b941a081bf05e6 0x1c4c06588270f9e)) (q (w 0x29e4f08a7d1562 0x223c20e852f0ab1 0x1b5c623861909f6 0x1f8c3f48a7115d2) (w 0xbdc04584ad1336 0x1bcc3e7834105ba 0x22e2d089e10e26 0x2ba436b80f30c31))))) (q (w 0x266c3f187e914e2 0xbdc42080f500a6 0x1c4c37982dd0672 0x29c03885a103d2) (w 0x22840178289011a 0x2ac453e80d100b6 0x29c01d113a 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(14,16174817343),(22,12885680192),(23,623980116890640001388576702510),(24,5111783772597355769155433070583854),(25,133604085973038),(29,109962371203209),(30,5192920855578081992961262133584041),(34,112163609231406),(36,96768768655499),(41,2810156624408662445918516364426435182981398553),(43,1558314196654506013),(44,102816552321087),(45,41875732781485715690090961038742118446),(47,932325396946477102),(53,67103057766500568564818064),(55,23021427560164340662994361019821744472503857176622),(56,126455514972223),(60,17181663447),(61,2097371),(62,133603012231231),(63,71636529436903901433528456),(69,9692991523803192867691293369102834366460930929619038684692497),(70,76169447871663289607381038),(77,7158129430352400441490),(78,873791246241448070),(79,101167352037439),(80,1085492868750647490),(83,5030609568341224106283704454209582),(88,8670969634721743102106),(89,309521584070648513799190675530),(90,12416393279),(103,37783396492986990186438681),(104,138550143057983),(106,968375087236792473),(108,4665503920413985492081744547479746),(109,1035943925054292115),(113,299616552525281457371286798416),(124,633892101235511144746671349896),(125,133602609111123),(132,1058466323251216591),(134,1012672734756945604285477224482),(142,80273610948643),(143,10847144907794660253702),(145,11289668611578937106450),(146,194621209395299),(147,873790146729820294),(148,873792345753075846),(149,873796743799586950),(150,124804368777350),(151,14905419600110310195234),(152,1094477526070509718),(153,873793445264703622),(154,873797843311214726),(161,107214464712872),(165,13208413748962376736809),(167,10847005300604660940839),(168,247614002861602096447494873094),(170,6936818046562217574567),(179,8523413684433464967302),(180,27808651527896491276943423),(182,113643491687329513676931097),(186,2535581007851665260734022372622370),(187,284383374490721734512147088713562060227569061898690594),(189,68915893012529460567990440),(199,2170465435547780508135207559380998),(203,2028384577127457100133599765872650),(208,606659230254743012681494085688),(213,837765199746654346),(214,1053958323832209555),(215,1053944578930204810),(218,129758144512139),(224,67103537435899578898014406),(227,8744666513181148037259),(230,8620303888645783627377463232553007),(237,100067437764751),(245,117269494144196338226946082),(246,8670969627573977735313),(247,13577348635934796931113),(248,1040450275608510671),(252,5192901037354004151720503633502254),(256,77380550699845585422647468),(257,1067456478330634413),(263,72846340947968885301567633),(268,7084382987553988771984),(269,810743601982406702),(271,1080969475564880016),(272,32644945174231755872755754),(279,12470404365078758055954),(280,11289920813158069854226),(281,11289920815357093109778),(286,1121529913046163637),(291,837769598330101906),(292,1089971177462849682),(293,1089973376486105234),(297,633897842784563548950944284816),(298,42540407646428534054161238162688008392),(299,76171477315281164759933111),(303,67103352950441142543122578),(305,117659421892654),(307,465521978473602585591163035711),(309,930967483902603385387201486887),(310,42540407646428534054161238162688016584),(326,11806425149669825175577),(343,102816283992218),(344,8486466149785069477952),(349,633900564749369700820314235032),(356,626472622208501129054197973186),(369,1134992872366907451),(371,11585118260682304167978),(376,170157800514327138535910292746713447022621),(388,170161456641868702652890777246892074475582),(391,11806479192865622130736),(392,4169450606597081784362),(395,1040450824827379878),(396,8782738975628487836682009014820906),(402,8523413697629349601415),(403,2535600817613557584629098766360601),(404,1026919683100868776),(414,1026937277300359313),(419,80273610948675),(420,108505556931442195259129912),(421,1825610005947136739023415943446534),(428,14794739153262386675778),(437,9335174029561080512725),(440,309520677302469803284835729470),(442,3514715),(444,194621209362531),(454,963883583378350214),(455,569519521424225365398324953222),(456,569519521461114351046098501826),(457,1035945575865442438),(464,170161290326087664951897333753144326504473),(472,1121521666105114818),(475,13208413754460270772294),(476,7158142941701373878410),(477,13614260143429065211964),(479,16242229475),(481,194620672491619),(487,3394610780564324139071),(492,981897982156300426),(494,1053962173263995018),(499,13355992207350704087117),(507,981902380739747986),(521,7933036814230610911367),(535,1085485721589465289),(539,58639691477384140665700490),(541,633900564749477784462659281063),(544,102816753819818),(547,132505916866767),(548,990912328639307915),(551,68916704768357243050016915),(558,1117027414004367540),(559,1089988771796639890),(560,1089990970819895442),(565,1099011914909311159),(578,139104060407996),(579,37783101295536166142435376),(584,8412692696942356586638),(589,129207314825421),(590,119861331779735),(595,100616656593031),(599,20106865608529699711243525526577840162),(606,8486331036855292018862),(607,132505044336775),(611,77380439933802303408644280),(612,68916963040788673358667911),(613,103366643630131),(614,76171182131347190535807180),(616,1026940025743884441),(617,299617156988168737889093877807),(624,9298240006267967611082),(639,76171292834334579537576138),(647,98417968562239),(656,12765709907790410670109),(658,819738700904128566),(686,34155991687204314250936368),(689,968389382498336903),(690,118211393167510),(691,999920077314203793),(693,16242262243),(695,1135043461982617785),(698,2535600817311215543840439949131810),(704,1103484725191131275),(710,3039579),(722,9445854468161995727008),(726,9298244509318174769353),(729,101167352135815),(730,9298280542513911234761),(733,1117024664621465800),(734,1117024664621465768),(735,42540407648904716585547831254831497416),(737,1117024664621220008),(745,109412288162616967747461162),(746,1044962122311065769),(747,1135043461982617780),(756,114852565098911132379742253),(759,14056968475004438798418),(768,1135039063399416012),(769,1135039063399415980),(770,1080994218401956012),(772,1135039063399170220),(785,77682376173224793014911115),(787,140753663467696),(797,65893393987040003142942866),(798,36876591353221688544690232),(799,113643491687329514817773593),(808,999917328870269063),(811,1139547611231781052),(815,1002769214442788679370135896130),(816,70730683825120790760251596),(817,104576584884156252025405519),(818,141294291443776),(819,1094495120404332698),(820,1040449725382910154),(828,77380587624863328548651225),(831,118479158076802384079274038),(836,130303873360038),(845,15385147574505182167132),(846,9482747978299311702166),(848,131957033476281),(852,1153027620096901273),(854,931042135182654066981213962281),(864,114852565098911132782780508),(869,1117027414004408500),(871,999913480377688135),(872,73148203422957272563351750),(880,114852565094406983399596124),(882,1094504467595583690),(883,77380587606847830393061548),(886,8633913992245169733770),(893,1909593320134000702),(907,14315123789751604543522),(908,13577348635934797389872),(909,1049460773398061206),(910,15089887040847405711394),(912,8523395679382683443335),(913,8670969634721742938251),(914,3547451),(915,127008761258150),(917,14794739135668052885538),(918,15975159617400802197542),(919,1945622117152964670),(920,932341341542989963),(921,3186983),(922,74962256293719262832951494),(923,8191340772507713495179),(924,302093037177474011576182390846),(925,264938815739306630109479698479),(928,3481903),(929,2744623),(930,3547439),(931,3186995),(933,113947862964516032384262166),(934,2974007),(935,3449143),(938,136903963369680),(939,1103484725191131290),(942,8523395679932774531207),(943,80273610948709),(948,3547457),(949,3187043),(950,14020088512500382261301),(951,3219811),(952,14942313105852063088706),(953,36876591353220039143022634),(954,15052993570294320398402),(955,123616834470152191827386402),(956,2028463814962558657141726528421898),(957,842273746773524627),(958,1058466873409683663),(961,11437526296992653131814),(962,9335079440773222514848),(963,2028463815567242959403672777801746),(965,1139531664957218976),(967,76472638741927261550166176),(969,111225640025577860217970735),(972,68916963067816319242608790),(975,119858445148206),(977,139104597270716),(978,287236849347511855567058911254),(979,1035908187906162790),(980,1089951383434608754),(983,16980517086),(985,4611978784842518511658),(987,68916704772860842610278535),(989,15237560103419438186538),(990,3416427),(992,569519521350406864456052703371),(995,1080944184179867760),(1000,8412683686994054316182),(1002,124826092412252982841458770),(1003,302092432677621179267322363974),(1004,3449203),(1007,702641815480746012),(1010,299617157098853693286393544760),(1011,113261375111214),(1014,1116972981198831736),(1015,1053922586415644778),(1017,633894216708189084399529672864),(1018,1153035317819261088),(1022,125903880405126),(1023,15705358563),(1024,1099011914909311157),(1025,69521315265630145689002178),(1026,130870573684138970530070550),(1027,1855518784765755440),(1028,133605831188693),(1029,133605831123122),(1034,7933036814229268979851),(1038,1080943079768596527),(1041,9298248963432396005392),(1042,684627416971264024),(1055,19441987909594579362542394847122489378),(1061,8191345281055680241869),(1065,70730351783723615630491846),(1067,846779545692643467),(1068,1139516821147680944),(1069,945869184734249055),(1070,58639469985834371799629882),(1072,3023159),(1073,77380550699845585422909644),(1074,972895730972352647),(1075,8966117537150907105427),(1076,927821796849270862),(1078,963869287847886934),(1080,981864992377716826),(1081,76473561182725833756418252),(1082,8523395679382683172999),(1083,1058449279075721355),(1084,73148203431966121018425546),(1085,14899978449),(1086,72846193346999097115558048),(1088,633901471333135027538138595529),(1089,9298028306845622304814),(1090,96718677800186443045756969),(1092,930967483902603390338627731505),(1106,12483739711),(1107,2393581855891491147623942169346070),(1108,118210788794518),(1109,70730278001252019864174786),(1113,914332989407846546),(1114,16617236419402998021066510551551901730),(1115,302093036882290077599810437162),(1117,8191345281055680061597),(1145,16309330130),(1149,707150362641645626),(1150,284378989985809742634159955213967892797199856072884258),(1153,76171182131347189529133243),(1154,1058449279075852442),(1157,8892357585203753402528),(1167,136353267253343),(1206,1094495120471548102),(1207,864786795631353905),(1208,1612353544764842051),(1209,73148535482366097423524041),(1210,1612353544764842019),(1211,68916852369334729495330955),(1212,136354878636151),(1213,13208413749512468447302),(1214,911181903773496907051444265040),(1215,3383655),(1216,1094477526137757862),(1217,846779546229465235),(1218,13245307245357341409336),(1219,3449209),(1220,3088705),(1221,94906986175694842307764274),(1222,1121502422705299632),(1223,3088753),(1224,11806425166163170754577),(1225,1094503917638443206),(1226,3383599),(1227,3088687),(1228,8560329705972183711912),(1229,13872496542763753201752),(1230,1860053724232925246),(1231,3088695),(1233,8929061901822569136274),(1234,767558491911644794567556259878),(1235,36574286196931022469922886),(1236,3383611),(1237,2028448957264014187371642338213922),(1238,71032730754029767500349595),(1239,3481959),(1240,576949579732942313738684973250),(1241,302093943871829718097587798078),(1242,15200662117170553880632),(1243,8523395679932774801543),(1244,633901471628318969762189910232),(1245,8929206035155875651785),(1246,11806479192865823481912),(1247,1441220604597854256),(1248,564567761303963822196887404686),(1249,13688029103126370517048),(1250,9445872505652396908717),(1251,282282369181081207639739269186),(1252,73450766883216111613165715),(1253,1058448728514674830),(1254,770113),(1255,1094477526137757846),(1256,828762948495417479),(1257,309519165923712735831820468271),(1258,1094478076094898346),(1259,11806425149670295011375),(1260,633901471628318967562361249993),(1262,9445854489604351516841),(1263,12886392895),(1264,14295613486),(1266,136353804632183),(1267,1040440377856114857),(1268,11142315339769518096431),(1270,8965991420966902775942),(1271,1157538916976435342),(1272,1094498968963268755),(1273,77380550699845585355874505),(1274,8191291231262746394763),(1275,1067475172176052429),(1276,282281160255261593010564563010),(1277,11806479223652350410805),(1278,999917328803635350),(1279,3023207),(1280,1697919189174255664),(1281,299617156988191264684867256368),(1282,309521583996834513706558095408),(1283,1062978716488294539),(1284,16175055041),(1285,36874635854231938275885104),(1286,9445602263284059603117),(1287,633900262407324427256386420936),(1289,1044962122311065775),(1290,73450729886136926427529384),(1291,9445818455309774610592),(1292,963850593868234838),(1293,3121523),(1294,282282369181081190045405478946),(1295,3481935),(1296,9298276039463033012434),(1297,11843372712352411254844),(1298,1715907196317302832),(1299,623994928667413969166757707983),(1301,3416379),(1302,3121499),(1303,1134987379708313724),(1304,864771402066083904),(1305,837768498281513018),(1306,4908925023005668913736418567250122),(1307,8412710713539755106498),(1308,1044962122311327951),(1309,599230082514666463382942113997),(1310,1891578921624518718),(1311,1139536064882999490),(1313,8966104026902922125513),(1314,828762947891355783),(1315,1715938536157069374),(1316,2398355983548685869094),(1317,1026937277300465858),(1318,67103352950441144355512523),(1319,138552827412575),(1320,14362984543),(1321,107214867234971),(1322,8191291231262544846987),(1323,122060556427459),(1324,3383607),(1325,309521584070535900716010537016),(1326,284745856367872714507865743382),(1327,140754468774108),(1328,3449175),(1330,3088727),(1331,819735405792378934),(1332,8670987650219026014347),(1333,9445602263833211412640),(1334,9445872482559632711840),(1335,9150548936445525671993),(1336,3416445),(1338,14020088512500852293692),(1339,14020088509752073224252),(1340,140754468774076),(1341,1860020734186086442),(1342,12215238719),(1343,2072798),(1344,846779546028261515),(1345,1026942225639629000),(1346,2097367),(1347,9445602263284059619501),(1348,103366643826827),(1349,8191340775807120490643),(1350,67102135172563114608607318),(1351,1058448728581857446),(1352,122060220686486),(1353,1062978718233223343),(1354,3547447),(1356,16980361409),(1357,8966176086144348250251),(1358,1094504467595583658),(1359,2097359),(1361,3416411),(1362,8966117537701804040339),(1364,1121529913046393045),(1365,15369683039),(1366,8966117539350199099539),(1367,77380550699845585422909643),(1368,12483674175),(1369,113261375381550),(1370,14631485535),(1371,1026940026482163906),(1372,8670969628123868012742),(1373,1044962120432017583),(1374,14362894431),(1375,1040432130981970062),(1376,579423041812295384992337985737),(1377,12886327359),(1378,15503745190),(1379,136354072559711),(1380,108203325499062034197168166),(1381,136353804124255),(1383,842269899086741643),(1384,932347939015483531),(1387,633900262407324427256386158760),(1388,869295345141883022),(1389,133055269232743),(1390,1873564523115036734),(1391,869297544702107818),(1392,140754200338616),(1393,842274297670189203),(1394,842274297670213779),(1396,3481969),(1397,101716571013289),(1398,70730351783727463988322505),(1399,129206173802669),(1400,1135039063399211180),(1401,3383659),(1403,8523395675534191083655),(1406,3023211),(1407,13392881197947017822264),(1408,3383667),(1409,3039553),(1410,93998484012079387989655602),(1411,1715907196317302840),(1412,1094477525197996179),(1413,309517654766519300482801418300),(1414,1670897591410032720),(1415,166077403523400067533589672062420030636054),(1417,15237492524133038555183),(1419,102816753819802),(1420,2535603294400404433201347168796728),(1421,2535603294400404433201347169058872),(1422,1026942225236975816),(1423,102816283836477),(1424,14757656497436332810258),(1425,3088755),(1426,1040450275608486035),(1427,1855518784765788208),(1428,69521425946094037854437510),(1429,3121521),(1430,916113412504594915006008148018),(1431,13355929156955920621615),(1432,74962256293719262833090758),(1433,1237054),(1434,9298276039463032791218),(1435,1153058408300978281),(1436,1099011913835307155),(1437,67103352950434546278785162),(1438,129207784136843),(1439,940905462587282706735481454635),(1440,129207784038539),(1441,113643491664804369251631160),(1442,896313094615187591),(1443,1661864000788824112),(1444,1080994218402029740),(1445,12618090910408166268950),(1446,8191345281055680061587),(1447,3481963),(1448,132505044336838),(1449,103915594293390),(1450,96218677321870),(1451,122060489121946),(1452,9298248997517256466510),(1453,633894217077173510417893834912),(1454,8966090515553747280019),(1455,9445872510600199282875),(1456,14020088508102268911676),(1457,77681896593925265436033159),(1458,8191345281055679766675),(1459,1058466322915647686),(1460,69519986937908557633470598),(1461,8486326530506415587462),(1462,58337644507934519264084014),(1463,9150449853405299318936),(1464,125908712800351),(1465,633901471628318969761451409588),(1466,13577366650333239574576),(1468,1040449725315760270),(1469,1094477526070542490),(1470,129207314784410),(1471,2535603294400404428686750948720690),(1472,999913480378343563),(1473,869297544030929050),(1474,8412710713540291920066),(1476,224308023312483),(1477,8412710712439907877058),(1478,116009685147786),(1479,8191291231262544814215),(1481,846779546028163211),(1482,15643401989336615862331),(1483,8412710709141372993730),(1484,633901471628318969762189869268),(1486,11326751249810657181730),(1487,1058448728716075162),(1488,1094503917571096746),(1489,8966135555399117086874),(1490,1099011912359174291),(1492,114852565098906733326589981),(1493,77380587624863328481271981),(1494,76171182131347188388020378),(1495,2535600816102142132265419658395682),(1497,9482563316422213492875),(1498,1085463729074946190),(1499,1094498968359362743),(1500,770107),(1501,8191286724913870004363),(1502,981904030141407378),(1503,127007620407335),(1504,70730351792736862400528588),(1505,8486322025257252274310),(1506,599234011597371693571340157135),(1507,113813010899089),(1508,999920078253801619),(1509,13356005721448725102666),(1510,1058466322848276625),(1511,309521886412797393246775640126),(1512,8670987648019868237962),(1513,1558304301117038671),(1514,9445602263833613959321),(1515,134702725243050),(1516,1040449725517127830),(1517,1157529020164047004),(1519,9445602261634590703773),(1520,299617156656127344562657493030),(1521,999917328870719577),(1522,133604756594739),(1525,103366643761299),(1527,1237087),(1528,292188005410719009064314601542),(1529,75264635363109006095343816),(1530,16712081630),(1531,1818817),(1532,1360178900847951919),(1533,348491019439542550971688863033688302649547),(1534,916112505662633731795905372215),(1536,1950092726733496362),(1537,2097247),(1538,9298023808193931911324),(1539,873796744135131270),(1540,1053944578863079562),(1541,1974494),(1542,69521425950599287017750662),(1543,8486331036855090659496),(1544,1094498968963571893),(1545,2040030),(1546,1040432681274695830),(1547,64684099083895969310842941),(1548,8412584591307564245134),(1549,999917878962176135),(1550,9298276039463032750258),(1551,102266259095598),(1552,999913480378728583),(1553,968391031765778567),(1554,11142297325370740178991),(1555,480376352582730880333418471562),(1556,1040455773166624934),(1557,599232499111764944048062873734),(1558,111829918476951087208980562),(1559,309521886338996906153726148656),(1560,140752857792632),(1561,125908511481958),(1562,73146875099735434166681735),(1563,599232499111764944048062873743),(1564,127008760782983),(1565,102265051635847),(1566,4908892835657731691631724427624587),(1567,1099011911687790739),(1568,916112505662633731796509712434),(1569,111829918476951087208980530),(1570,129207784546474),(1571,13577312602188029493265),(1572,770095),(1574,8929034874177625145458),(1575,1116991675178483832),(1576,77380439803182519239966893),(1579,7158183480145401471146),(1580,7158183480145401471149),(1581,1089992620489990290),(1582,108203325499062034197397574),(1583,77380587624863328548389044),(1584,864790096045736000),(1586,842269349196808334),(1587,58035339234529919429312576),(1588,833262149740863630),(1590,74961998034795331998515350),(1591,9445602263833748349104),(1592,282281160255261575416230772770),(1593,70730351788228314701971594),(1594,968374537145409671),(1596,124826092412252982841327666),(1597,73146948904731627220058258),(1600,9445602263284059644064),(1603,1117024664621293736),(1604,1121523865061171383),(1606,9445602261084432310432),(1607,7489792475124877279295),(1608,963870382124089369),(1609,13688047119723903418428),(1610,2535603293493636277010480419717180),(1611,8929061902373466046630),(1612,941344690761965702),(1613,128104850071694),(1614,68915892994512863035252908),(1616,6899884020519520125071),(1617,58639839069350577686372486),(1618,1103511113872875695),(1620,2072783),(1621,17181663439),(1622,623996741945458426917663637672),(1624,1058471821681836238),(1626,7121276478999942758446),(1629,9150666051479267508390),(1630,896322990488346762),(1632,9298240006267967209642),(1633,7121276479000144109688),(1634,9298249001915302977622),(1635,1094498968359288949),(1638,981870491076845706),(1641,120960977551514)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1315411 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x185430c842702e9 0x12dc17886d48197 0x29c44c3899b0742 0x141406587cb0f9a) (w 0xa5c2d086f30a06 0x266c25a83a08197 0x1f3453889870da6 0x223a066c6f30f96)) (q (w 0x32c0668c47153e 0x14c1a081131082 0x5e40c1808b104e 0x1c4c09c813702de) (w 0x7a4445889510aa 0x1d444e80710b42 0xa2404680a7113e 0x29f402d88a1005e))) (q (q (w 0x14e068801d1562 0x18542f385dd1135 0x209c14e80cb019a 0x70c08981171082) (w 0x14c10e8253036e 0x225442a8713077e 0x1c42d081e91116 0xbc144808d014e)) (q (w 0x29f4068805b1142 0x1d400e889d1562 0x28540bc898080a7 0x18cc26e86e080e3) (w 0x8445b6834080eb 0x14c4068119042a 0xa2404680a700e2 0x1c4c02d88a1005e)))) (q (q (q (w 0x34400e8a7d1562 0x86c65a8c80805f 0x32d2029c2150422 0x16e1a2834305ea) (w 0x14e389811900a6 0xcd445081b704cd 0x227a038c2a9196a 0xf44c088a10c9e)) (q (w 0x16c038825302f2 0xf4018821c80b7 0x16c19d864f1142 0xc638989e100a6) (w 0xb5416b804d1719 0x143c4c086470502 0xcec19c8031113e 0x2784029805b0c9a))) (q (q (w 0x193c45040318e26 0x86c03e889f00de 0x16c19f8a0d05e6 0xc438989e100a6) (w 0x2ac453e80d1005e 0x193c0fc4031803a 0xc415483371142 0xbc326805300b6)) (q (w 0x2ac453e80d113c2 0x3272017c713003a 0xc619d833718b2 0xd0c16a81d91831) (w 0xf419a817a807b 0x95c1ab85770062 0xa94154829f0482 0x252c327894e8063))))) (q (q (q (q (w 0x193c626403d929a 0x3400887ed145e 0x2e0a029c03d000e 0x5540ef405b8332) (w 0x1b2038c04700df 0x4640f0815f153e 0x1bc02d80710686 0x14c0ff82f50332)) (q (w 0xaa415287130062 0x26a029c02f053e 0x1bc03680050012 0x4640cc805b00e2) (w 0xbd401781ff0686 0x16e3898a9f0e26 0xaa44a68cc31939 0x29c403a8bca80df))) (q (q (w 0x1f843f18af31602 0x251c2d085610d22 0x252c4a78937128a 0x1c637b86f31292) (w 0x177203ac52f17ed 0xefc2bd8071034a 0x82c0368c1880e3 0x1c464e8007001a)) (q (w 0xa7c144801d00de 0xbc0188075054a 0xc602d80530e26 0x1c00680110259) (w 0x1ec01840538aee 0x58465d40318e26 0xaa4017801d0062 0xa7c152805b00a6)))) (q (q (q (w 0xc611a8328805f 0x258202dc1ff1419 0x5ea037c9650c9e 0x1c619f81e102a6) (w 0xbcc56f81d7067d 0xcfc165807080f7 0x65a038c13b040a 0x81419f407d8366)) (q (w 0x23618f88ac8117 0x1be418f8c911051 0x1042053c059022e 0x1534065c39106a2) (w 0x69462b40cd8a5e 0x3ce29288ae81a3 0xd5c1a9835d1205 0x3fe04b864a81eb))) (q (q (w 0x190a081c53309f1 0x115460d415588aa 0x277c08b80f282bb 0x1c4c54288a500b2) (w 0x3a427b405993be 0x16618f805881e7 0x2dd20b5c3d70e6d 0xc20bdcb611656)) (q (w 0x6ce16d82d905fe 0x6e617d823505a5 0x9fa0ecc0e105a5 0x77e0188c0f02ca) (w 0x9044c080270501 0x564018828083f3 0x1c1c5d5420b804e 0x2a441d28b8a841b)))))) (q (q (q (q (q (w 0x832108c4a50956 0x83617a819f13aa 0x3c2109c4b31695 0x2d2422e42178a32) (w 0x2912129c6e718be 0x11c5a9425b8046 0x57c0f3426785b6 0x6e607281b884fb)) (q (w 0xb5214bc25b04f9 0x6fc024426784ce 0x14042f78a74853b 0xa02159c6f90de6) (w 0x111415942b7811e 0x94c0e18c5e8567 0x33040e185dc84a7 0xaf60c28cba8573))) (q (q (w 0xa02100ccad0401 0x58413f42cb8186 0xa140ad8030859b 0x291c53a42cf8502) (w 0x3ec36b42f18d5e 0x2dcc64440fb89c6 0xcde29a86fe866b 0xd142ab818301f1)) (q (w 0x184a0c1c713022e 0x25fc5748c5d0802 0x168436a87f10ff2 0x45c1a243398c9e) (w 0x9c219dc713056a 0x324c31a434d845a 0x2bac02943918d5e 0x8b41c8439b8882)))) (q (q (q (w 0x9fa1c8c67705ca 0x61c16783a1997a 0x56c2ca859d158a 0xf6e17e82d682b7) (w 0x302a1f7c75708d5 0x149c41943f58a3a 0x12842748410884b 0xdec55b851d084f)) (q (w 0x20dc283836d084a 0x20d2215c509105e 0x10ae21584438a46 0x20dc2158a370885) (w 0x14a4418442b905e 0x1fba215c42b08a7 0x251c008800d000e 0xaac0a9828488f3))) (q (q (w 0x12260cc8bea88ff 0x122e00880070251 0x44006800710d1 0x8dc13f448d922a) (w 0xb1e35f82c6846f 0x18e224bc2f905a9 0x2e5c60d44b18b1a 0x2b441944b38012)) (q (w 0x53445340b7816e 0x133e18d89a4896f 0x232226ec1af03c5 0x22ba271c82b015e) (w 0x2de05b8829015e 0x1012279c3050681 0x1742202c1d10e86 0x1cb439744f9876a))))) (q (q (q (q (w 0xe8c1d4896c8a07 0x143e5258b808a0b 0x301a289c31b1729 0x2d1c3c9451b817a) (w 0x17645db451f83e6 0x3ac556845b05b6 0x1a5c23545258dfa 0x62c0e7453384ae)) (q (w 0x177430e82b88a9b 0x15b610582848573 0x193438e85ed0da9 0x157c09286450f5a) (w 0xb1618d82c48b1f 0x168e1218c3f0501 0x9fa2d5cc07187d 0x2fc09445af8552))) (q (q (w 0x19f449745b78176 0x15e435145b98cee 0x25bc47545c18afa 0x288c18745ef903a) (w 0x17ee2f38b2e8be7 0x1234018807b04fd 0x245419f805b040a 0x1c413f45fd8dfa)) (q (w 0xbe4246802f02a6 0x231c37e82f305ea 0xc5446f808d0636 0x782038c321111e) (w 0x6640ff82d504ee 0x17f4152829f091a 0x23446f888f00e2 0xc6c46383150642)))) (q (q (q (w 0xd541af8a2080e3 0x904323408d86ae 0x26404884a483ff 0x4f45b7435f8dfa) (w 0x17f60b08688891b 0x1bdc16f82950e75 0x4dc0a28cba85bf 0x181e0c581ab039e)) (q (w 0x238230dc9bf11c1 0x1c3c389892d0f26 0x23842d083108c3b 0x18ae3878713125a) (w 0x12f659a84bd1839 0x24aa2e5c5cb0c55 0x157c2f285c70bb6 0x90425e45c7876a))) (q (q (w 0x1ad449784bd9192 0x2002315c9330d5e 0x1ad449788c9194a 0x195450e467d8d5e) (w 0x34446446898c9e 0x24cc47b82dd05ca 0x34638888e10e06 0x78c1eb80231431)) (q (w 0x69412285e303c2 0x24bc49188c9183a 0x1abc35986b50cfa 0x1c3c496467d9266) (w 0x436175810c8d33 0x194c1ce85eb138d 0x1a4430c86150c9e 0x1d943b3898715d2))))))) (q (q (q (q (q (q (w 0xe740ba46a3865a 0x1b5430c84690d4b 0x1d9c5388ae90dae 0xa5419886e38ec6) (w 0x23d435182990d1a 0x24c44bc886b124a 0x1a544c4832c8d1b 0x18542f686888dcf)) (q (w 0x1d9c4c38ae91336 0xcc4374c5a10eca 0x249434686e70532 0x16842bf897910d6) (w 0x315a346c6991262 0xb9446481a50572 0x1c0e36188f705ba 0x19f446481a50571))) (q (q (w 0x1c0c34687158d6a 0x1a36495855f0d86 0x287238fc7051265 0x1c7a170c6bb05c2) (w 0xa54371468d8d1a 0x52437486890d46 0x17742f6818b039e 0x1e4c38285e51266)) (q (w 0x1d843b3899515d2 0x157c435892511ea 0x1684495857f12f2 0x1a3444889310d32) (w 0x2f450c46bb8662 0x51457282850dc7 0x29bc14d81cf1066 0x1774348818b0512)))) (q (q (q (w 0x2ba43c985e50d9a 0x1d943b38995130e 0x16842bf89790ec2 0x213c43b83231262) (w 0xb9446482dd05de 0x311426846e98666 0x15b400f819f01ba 0x43c50c80bd050a)) (q (w 0x29bc14d883315ca 0x213c43b86e90512 0x1c7c17282ef1192 0x23dc49386bb05ba) (w 0x24c434c892b0abe 0x7e34688910646 0x29bc351c6a30dcd 0x249447a86c30c56))) (q (q (w 0xc8c49889790abe 0x1a642d0857f0e3e 0x1aee00f868d1262 0x1b1c3648a010d21) (w 0x15fc4bc871f0d8f 0x7c49886990b42 0x129c0ef46c98d76 0x17740da819f1432)) (q (w 0x15b20efcae5124e 0x248c3918a19017a 0x1b6c235892f0d72 0x2b940ef86df0bee) (w 0x18ac41982e11192 0xa64537829b052a 0x7c35d86c90512 0x21ac49389250d1a))))) (q (q (q (q (w 0x24c42bf855f0dfa 0x1f9200fc3231256 0x25e443589250d12 0x2942170c71f1262) (w 0x243a253cab5144e 0x5d421983990806 0x11a42e386110aaa 0xc2450f84fb095a)) (q (w 0x129c37d82f11366 0x23d43618689022a 0x24ac4bc855f0dfa 0x494316829b1066) (w 0xb8414a87770f5a 0x7dc0fd81fd1032 0x24c42bf860b0b42 0x7c34c892510d6))) (q (q (w 0x1c0c38f41258e3e 0x2244495855f024a 0x49634c801f03e6 0x224409287050cf9) (w 0x157c00f81e903e6 0x24ca00fc6991256 0x1c4c47041258e2a 0x315a00fc01f05c3)) (q (w 0x177466082b9038a 0x11ac66242b9834a 0xc8444844038c9a 0x182c47b82b90adb) (w 0x23822e3c31b1192 0x171c3838611862a 0x157c4958699003e 0xfbc2878a50803f)))) (q (q (q (w 0x9045c68473183a 0x26044e78bb708d6 0xa2453789bf1192 0x1f243b4899d0666) (w 0x23dc49386150fa6 0xfbe19189330dfa 0x11ce0f187251315 0x243c5b0805f0ff6)) (q (w 0x72c358841f07ca 0x1fac02f8472883f 0xe742108b43121e 0x894121841f0ee2) (w 0x19543298645025e 0x21ac49288f50c9a 0x1372239c1cb0d62 0x243c5e3805f0f82))) (q (q (w 0x4f43b883950842 0x89404c8247083e 0x11cc3228643025e 0x2c6432686550ca6) (w 0x23d446482e50c7a 0x15fc37e886b124a 0x179c35885a10b8a 0x10621cac41d0396)) (q (w 0x2b4402f8a19168a 0x294420fc1cb0dfa 0x1934322824508e7 0x1dc226ec63d1632) (w 0x174434a83e1073a 0xc245a789870ca6 0x179c35886fb147a 0x11ce5d2847287c3)))))) (q (q (q (q (q (w 0xed41ff8bc7121d 0x1a443f08af30ba2 0x62c1f084730c9a 0xb741758c57025e) (w 0x23d420e839509ba 0x168447b886b124a 0x27b21cac5e70d62 0x51402481e500c2)) (q (w 0x232420188af0f06 0x19343228225137a 0x1da454a89870d22 0xe5430987d30f9a) (w 0x24cc2f385a111ee 0x1084401890e872b 0x15543b884d1177a 0x190c2d184fb07ca))) (q (q (w 0x29c432686530db2 0x249447a8add0612 0x107437e88f7124e 0x2040dd81ae87c3) (w 0x2f1c03283d303c6 0x10741f08ab514a2 0x62c2e84473822a 0x19457983b503c6)) (q (w 0x184c52887c9178e 0xdc62f386b106e2 0x11cc5288ae5083d 0x4541b8841d07c2) (w 0xa6c14a8833025e 0xe54144832b14de 0x7f40fb81fb1032 0x21ac49283ef03d2)))) (q (q (q (w 0x16842e2857f12f2 0x24cc2f386b11262 0x64c25e43958646 0x2bcc19985d114de) (w 0x172c3e987c90ed2 0xe5444881f30f26 0x24bc2bf855f0646 0x179c35889310ac2)) (q (w 0x13e200fc01f1266 0x1940f184170316 0x7c17043e18dfa 0x107e12289f0803f) (w 0x7e34c8705003d 0x7e00f831505c1 0x7a239c761137d 0xa64348401f8e16))) (q (q (w 0x33040d38c06897b 0x20cc0d8827f017a 0xa5438e8161182a 0x22141448a6f0536) (w 0x23dc4358925061e 0x1b0c19189290abe 0x7c1e187ad1256 0x1c2c498870f125a)) (q (w 0x157c31684a689bb 0x12f227cc70f0d86 0x1934126858f0b52 0x13e44978645183a) (w 0x261c1628225133a 0x1d8c3b289a914e2 0x21ac49284dd0ec2 0x24b449586c30abe))))) (q (q (q (q (w 0x1ad438589310e1e 0x181a25ec8c905ca 0x1c2c38785dd036a 0x169c1f2877089f3) (w 0x1b6430a86170ca6 0x2ba427c85e50daa 0x1d8c3b3899514e2 0x22444df850f8ec2)) (q (w 0x232435a82e5097a 0x24a42af892511ea 0x7c1e187ab1256 0x1c2c498870f125a) (w 0x56c5378690897b 0x5142ca8cbb0b3e 0x6d40c5819f039e 0x24a42af89270bba))) (q (q (w 0x1c3c3858931003e 0x1d944c38761132a 0x7bc08686d48b47 0x21ac49285a30bca) (w 0x7c1e187ad0646 0x22443858931125a 0x1c3c36184bd0572 0x29c447b855f1256)) (q (w 0x4363b38ae90ec6 0x1654176859f0d45 0x9bc0a381450d12 0x19144578a6f044a) (w 0x23d43268cc50806 0x7c494886b124a 0x224438589310646 0x24ac36184bd0572)))) (q (q (q (w 0x1c3c49688f70abe 0x62c1eb85e28b8f 0x51401581cf1432 0x167c20f85951326) (w 0x1acc30a892f1246 0x168c08685e50d5e 0x265452c8ae90b8e 0x7c49487610ece)) (q (w 0x12f415c88910646 0x23dc2af892b0d86 0x1b8a086c70f125a 0x6c466082cf0352) (w 0xa54419871d15ca 0xa2414c8a6f0536 0x157c4358927124a 0x1eb449583231252))) (q (q (w 0x24c4387801f0786 0x171c348441f8e16 0x74c39f89870e9e 0x5bc2d48cbb028a) (w 0xcb417582ed0e3a 0xae4448810d083e 0x23dc4358925097a 0x24ac36189290abe)) (q (w 0x24b400f83c30f5a 0x43638589310e1e 0x89420fcb3504fd 0x157c44882c502c2) (w 0x143a25ec01f1252 0x1d844d484bd0396 0x24a42af892511ea 0xf0c3d5892b0d86)))))))) (q (q (q (q (q (q (q (w 0x24c4387892d003e 0x1fea2d1c8c90e16 0x17b40c686d50632 0xa54342871d1122) (w 0xc3c44284dd0512 0x249446482e50b46 0x7c1e187ad10d6 0x2794377870f125a)) (q (w 0x24c4086866b125e 0x6a45eb418d8e16 0x273c4c08c1d171a 0x95c2358241176e) (w 0x19ac497818d0353 0x1c2c498810d13ca 0x43649586c30abe 0x17720c6c5e50369))) (q (q (w 0x5bc2f2886d0336 0x193432d858f0daa 0x24bc33f8645044e 0x24b416282250c62) (w 0x21ac49286810e12 0xf0c3b7892b0abe 0x1d844d486b5003e 0x5be448876314e2)) (q (w 0x18c43178b3f0585 0x1d844d486b50abe 0x330226ec76314e2 0xb0c123818b027a) (w 0x191432182250132 0x8940a38782848f 0xa122c7c645115e 0x24ba05ec165017a)))) (q (q (q (w 0x24c44f2866b0352 0xa54444876c8b47 0x7dc0fd87770d12 0x1c3c385892d1262) (w 0xf0c3d6886b124a 0x1d8c538810d003e 0x22422e3c765130e 0x23dc49682b903e6)) (q (w 0x24ac086870f0b97 0x171c464855f0d86 0x167402483a08b8f 0xa245378161182a) (w 0x157c47b8891065e 0xb940f483231252 0x7c08685c70e16 0x181e4fd81ea8743))) (q (q (w 0x249438589310742 0x7c1e1876b10d6 0x29ba1d0c5c7021a 0x3440f0832f02c2) (w 0x27ec0f58891034a 0x23242e58bf51262 0x21ac49285c70742 0xc8c494855f0dfa)) (q (w 0xf0c3b5892b0d86 0x34608681e9003e 0x1b0c0b784bd13c9 0x24bc3b089a90dde) (w 0x1a620b7c92b09ba 0x434172816f03e6 0x2fd42d1416f81a2 0x325a1d0c6fd0b96))))) (q (q (q (q (w 0x22bc33f81610c5a 0x93419782890516 0x24b40f987771122 0x21ac49286810e12) (w 0x90c20f428b9252 0x1240f280251432 0x24a42af81610b3a 0x181c448441f803e)) (q (w 0x2794335892f083e 0xb940b7828b1262 0x7a406883a11192 0x1eb43b5876f021a) (w 0x21ac492892b0786 0x346361801f0abe 0xf94236864f13f1 0x2d8436a8615073e))) (q (q (w 0x43635885e716ea 0x1b543bb864f1711 0x24b42f3810d0eda 0x23d4172899d07ea) (w 0x29c400f886b124a 0x24c43b38ae90ec6 0x34435887610e16 0xa2e1fa899c82df)) (q (w 0x23d4086839f925a 0x1d8c538801f124a 0x1c2c498876715d2 0x43606886b10ec2) (w 0xe86327865518e1 0x179c0fb81fb0daa 0x4341cf83c38d62 0x29c400f886b124a)))) (q (q (q (w 0x1d8438589310ec6 0x18da086c0d10d62 0x13f423388fb0996 0x1b8432783e50eea) (w 0x1c7401587ad06f2 0x169c2d485950b26 0x179c5ba86150b3e 0x1d821cfc6b10abe)) (q (w 0xa2e06886b10516 0xf8c23485a70ee9 0x193c2e886930d22 0x315c1bc818b0dc2) (w 0x7cc3bb88910f5a 0x179c1cf81e90656 0xbb4427828b125a 0x43416e82eb05de))) (q (q (w 0x1c2c498816f1192 0x2c04538898715d2 0x1d8c3b2876715e6 0x21ac49288f50ec2) (w 0x1ac400f892911ee 0x5be4df810d81a2 0x32ec0f080491811 0x89c3bb87ac8517)) (q (w 0x29bc267878306f2 0xa2c0a28161115e 0x24c41e187fb152a 0x7a40f988910e16) (w 0x21ac492892d02de 0xc8c00f89290abe 0x232417280d10b8a 0x89e537832e82df)))))) (q (q (q (q (q (w 0x1dac0f58891083e 0x3314327865506f2 0xc8c00f886b124a 0xf0e0f489310d86) (w 0x17243978725058d 0xfd406886b10daa 0x5bc38489bf0786 0x291c08688c905ca)) (q (w 0x344358816f07ea 0xf0e086833082df 0x32ec024813702b5 0x224411384bd82c2) (w 0x24b41e181e903e6 0x7c494855f124e 0x4340b7870b0646 0x58415e42278e1e))) (q (q (w 0xcca15ec4bd1426 0x249c15e83c394de 0x5bc38589290abe 0x12f6191801f021a) (w 0x3314201858f0741 0x157c43589250c9a 0x117a265c6c3003e 0x22ec31680fd0146)) (q (w 0x1eb455a837901d2 0x20cc38e810f15ca 0xa24537829b0532 0x249436984fb0666) (w 0x179c19186fd10d6 0x132c49686b1133a 0x24c425e889114b2 0xbac177884f0e16)))) (q (q (q (w 0x7c068810d05ba 0x28e0b7822705da 0x18542cf8bf90b29 0x265405187f915d2) (w 0x179c00f89290abe 0x12f444880d1125a 0x13f447d82d88147 0xf940e787750316)) (q (w 0x1b4c3a281450056 0x1c743ee85950b26 0xe7c2cf85a70742 0x1fc45ba861503de) (w 0x12f444880a30f92 0x249447a892d0bce 0x1ac4494855f10d6 0x213c38589310582))) (q (q (w 0xb7417582ed05de 0x7c068816f044e 0x143407940a38e1e 0x26742e88ab5076a) (w 0xe32079c6fd15e6 0x15540b183a30866 0x167c27d85950b26 0x1a4c34886e1095a)) (q (w 0x62c07987e10fe2 0x1eb462b811106f2 0x1ddc44888190742 0x179c0f981fd03f6) (w 0x23dc4358925125a 0x1ac4494855f0dfa 0xbbc427870b1262 0x5bc16e82eb05da))))) (q (q (q (q (w 0xcac0f4801f01a2 0xb5a051c2270146 0x28a079c0e10476 0x61414540a38e1e) (w 0x279450981611976 0x24a42af80fd8e16 0x34405185c5003e 0x7cc5898472821b)) (q (w 0x2324086889101a2 0xaf44f2410d925a 0x24a4051810d0e16 0x5be493855f003e) (w 0x6b450c85811839 0x2edc12b81f90482 0x19ac497822788d6 0x5bc385893113ca))) (q (q (w 0x1714361855f021a 0x107a086c0a301a2 0x24a42af8a130c42 0x17a20b7c709003e) (w 0xa6418c871d0ff6 0xb7c39d82890d0a 0x95e0c982e50d62 0xa5460e82250f65)) (q (w 0x64c12b81eb049a 0x3442af886b124a 0x7c1bc876b0f5a 0x19ac497816f1122) (w 0x28c38489e51262 0x23220f5c6c3021a 0x24bc0b781eb044e 0x1c2449889e50cd6)))) (q (q (q (w 0x3442e280a3021a 0x47a051c55f0d86 0x1e0c13887330032 0x28e051871e8033) (w 0x167c603818d0c29 0x1654142827f0052 0x21411940298b3a 0x3460278a18810b)) (q (w 0x165465d81870051 0x28e05182e08053 0x436051870d0c21 0x249c02c82bd0ad9) (w 0x232400f89290abe 0x182c08680a30636 0x24b43888610803f 0x65a00fc0a3003e))) (q (q (w 0x68c13340a3807e 0x9fc0128c06821b 0x61c64d8049182a 0x5842ce8cbb030a) (w 0x2cd4253411f9426 0x161c112814504fe 0x26a44bf899d0586 0x5be2ee818b003e)) (q (w 0x24a42d0897908e6 0x4943818931023e 0x1b0c15c88c90e16 0xeea0c6c8f70c16) (w 0x17941f78615198a 0x25e43818125031a 0x182c08f89290b42 0x1b0c385893111ee))))))) (q (q (q (q (q (q (w 0x13ec2788922831b 0x1b8421f84df076a 0x2c045388c2d1796 0x1f243e5830915e6) (w 0xe5430a892f198a 0x63449586b10bce 0x25e400f86fd0d86 0x182c08f89290b42)) (q (w 0x2384385893111ee 0x91c662418d8e3e 0xb9a0cbc8c90c9a 0x11a40ba85dd0316) (w 0x1a4c2d385a90bca 0x65c34886d50dae 0x1d944d48a71130e 0x232419687610ec6))) (q (q (w 0x23d415c8703024a 0x22bc30588f710d6 0x1b0c38589e51262 0x64432984ae824b) (w 0xf9c36a876d0c2a 0x2bcc5388ae90b9e 0x17cc3b087630ece 0x179c35882e5061e)) (q (w 0xffc2d387788323 0xfc26d83e30ca6 0x2d8436a8b750c2a 0x29c45748bcb0b9e) (w 0x1d8c3b38af3133a 0x179c358832d0ec2 0xb640748ab483d7 0x2bcc4ce85cf0316)))) (q (q (q (w 0x2f2c05185ce844f 0x2862051c5e70d62 0x89454482d701c2 0x28c3e28a9504de) (w 0x24a42ca814502c6 0x18542cf85a10b52 0xbb442782270f92 0x7ac16e82eb05de)) (q (w 0x1ac42f381911192 0x249447a81251256 0x22bc0e5801f10d6 0x1c7c38589e51262) (w 0x23840c6870b14de 0x160c2ca8928824b 0x15d20c6c1450b3e 0x52434886950732))) (q (q (w 0xa449485a118ba 0x1d943b3898715d2 0x23dc43588f5065a 0x514498860b003e) (w 0xa1428d8832848f 0x91c144829b04fe 0x6d40c581cf028a 0x24c447b85e50bba)) (q (w 0x4ba123c97f132a 0xb0435a876d0a1e 0x2ba40f7876314e2 0x2fac06842578ece) (w 0x71412b88c9175a 0x178c2ee8cc10362 0x5140b281cf0316 0x2ba430e89290052))))) (q (q (q (q (w 0x21ac49288f50ece 0x1b0c448860b11ee 0x91c19880d19262 0x6c63858891132a) (w 0x1ad449781a91191 0x1b52123c6c30d5e 0x6c459342578d16 0x21b40798a188363)) (q (w 0x249c014815b02ca 0x56e43b860b11ee 0xa2414d81df1065 0x1f240ad89290dd2) (w 0x17740c5819f14f6 0x213c16e89311122 0x6c417288c905de 0x22d430b415b8e16))) (q (q (w 0x1f2423385a70b52 0x26745e783090e72 0x24bc0ad85e5094e 0xbb446484030352) (w 0x23d40d882eb05ca 0x182c00f886b124a 0x1c2c12389310d86 0x1a1c3428c2e82b7)) (q (w 0x1794068832d0353 0x91c498889109f2 0x168c46482e512f2 0x346361870b02b6) (w 0x1d1c16180830461 0x6d438b818b1432 0x18542f285ed0bba 0xa414a868702ca)))) (q (q (q (w 0x1d843e4832d110a 0x34439e89951456 0x19ac2d188c905ca 0x24c4123815b12f2) (w 0x21ac49282690e16 0x494470860b11ee 0x153466040298d86 0x26642ca8137028a)) (q (w 0x18641ce857481a3 0x3442cf86910d2a 0x73c0a681471252 0x23d42f285dd0316) (w 0x1b0c448860b10d6 0x2ba43b28987115e 0x167c068415b8ece 0x56c30e86151252))) (q (q (w 0x2244305876715d2 0x3a4058415b8d86 0x1bf455a8a510a1a 0x168406889288163) (w 0x2c44ce86c70b3e 0xc3c17788c9109e 0x182c4ca815b065a 0x18520adc6c31122)) (q (w 0x2120d8c6910d9a 0x1bec13987830d5e 0x1cfc3a081450e9e 0x1c5c06885950e8e) (w 0x167c2d085a91252 0x232442780b10362 0xc3c17582ef05da 0x1d843e487e1065a)))))) (q (q (q (q (q (w 0x24c453789e502b6 0x24ac01488af0e16 0x2384305886b124a 0xa636181251122) (w 0x179c3588a250da9 0xbbc113884e810b 0x100c04280d185ba 0x7c57985fb1192)) (q (w 0x179c38589310d86 0x95c0f540858d62 0x117a0adc5e70d62 0x305c45d8241047e) (w 0x118c27e892311f6 0x1b4c27d83e50ee2 0x4bc464884f0806 0xbac17282ef05da))) (q (q (w 0x24a42ca816502b6 0x18740f7859f0b4e 0x1f243f88b750c2a 0x23d43858931010a) (w 0x7c37e886b124a 0x1b0c092889111c2 0x21601485e70d62 0x30720dac18b13a9)) (q (w 0x62c235824117ae 0x7c2fd85cf1192 0x77e2f386b10d86 0x73c16e81b51191) (w 0x1a1c0c686d50322 0x1f243f886150d06 0x77c3e28af30e8a 0x1c2c498866b125e)))) (q (q (q (w 0x21ac49288f5010a 0x49444888e1003e 0x21601485e70d62 0x213c113876113ad) (w 0x7ac46482dd05de 0x1c2c4988a6f0322 0x7c435892511ea 0x1ac4092889111c2)) (q (w 0xa604280290bce 0x214014870b13c9 0x5342c340298e3e 0x2e7a042c9290b42) (w 0x4b411f877b011e 0x4964e5806900ce 0x2eba0c6c0b9050d 0x6d636a869108ce))) (q (q (w 0x1d94538898714ea 0x9fc144832d0ec6 0x18cc31a82250456 0x15a40b0892f198a) (w 0x1ad400f886b11ea 0x2ad20efc93305ca 0x1074200890f16ce 0x317424381ef86de)) (q (w 0x26740ef89290b42 0x2c044bf801f0d6a 0x77e499870b1262 0x584092c12514a1) (w 0x161c0a28124844f 0x267411389290b42 0x1c2c498897f003e 0x4b41cd81f8824b))))) (q (q (q (q (w 0x2e7c04d80ed037e 0x248c12089d50a4a 0x49435786b3125e 0x24cc0ef88c9034a) (w 0x2244495870511ee 0x24bc6628bfc824b 0x18620efc9330d6a 0x24a42d08c5d03de)) (q (w 0x1d9c57481df0ad2 0x1c2c4988a6f061e 0x238400f86b5133a 0x22bc580897f0052) (w 0x3a442742279266 0x261c0da86d681d3 0xcb43b1876514e2 0x89411482d505ba))) (q (q (w 0x24bc66286330c6a 0x24cc00f886b11ea 0xbbc058884e836b 0x1f4c3b4832d0163) (w 0x168462e81ef0c32 0x26740da85691252 0x694580897f003e 0x6d6499870b1262)) (q (w 0x2ba434886c50c29 0xcb43b28767130e 0x15a449485a10d8e 0x29bc0da86af125e) (w 0x89c464870b1262 0x22bc01488e11266 0x238444881250e0a 0xd62092c92b0052)))) (q (q (q (w 0x1e2430c890f0842 0x248c1178baf0efa 0x17ac27d84d908ce 0x29c457486d514ee) (w 0x249447a87630ece 0x26fc0dac43f10d6 0x18cc31a80890456 0x2c0400f892f198a)) (q (w 0xb944ce870b1262 0x11a436b42279266 0x10042ba81510d1e 0x187430c85eb072e) (w 0x1d9c538898715d2 0x249447a87630eca 0x1c2c49885a110d6 0x6c0a489bf0457))) (q (q (w 0x24a42d08c5d0b0e 0x7c17282270ad2 0x1c2c498893312fe 0x119c3c34227933a) (w 0x2e74091422f89b2 0x17b41178a7505d6 0x185c35685a70bd6 0x1d8c53880890c32)) (q (w 0x1d9c5748765130e 0xa5414c81748247 0x1a4430a8465073a 0xf9411741758d1e) (w 0x5d42d3860d0da6 0x29c44c38ae90246 0x2243b187650ece 0x4b40b58ab48247))))))))) (q (q (q (q (q (q (q (q (w 0xa0441981650172 0x1bf4144829b04fe 0x48c196870b1262 0x18cc31a843f044a) (w 0x23d449783bf198a 0x9a400f886b124a 0x2324058870b1262 0xa2419641239266)) (q (w 0x5140a489810456 0x168462e85870036 0x2c409185691252 0x1c2c49882271192) (w 0x2c044bf801f133a 0x3a460b41239266 0xa244c040e985de 0x161c36281450d22))) (q (q (w 0x1c2c49885a10c3a 0x1d943b3898715d2 0x24a435a88c9003e 0x5ae357892f0ad2) (w 0xa240fc8a9b0259 0x1494074816b065a 0x24bc49188c90482 0x48c35786b30d6a)) (q (w 0xcb2091c93312fe 0x22411480b1036a 0x77c31986351192 0x24cc00f892f198a) (w 0x212044c70b1262 0x24c453780890ad2 0x25fc00f899d0e16 0xa409188af1602)))) (q (q (q (w 0x3094494408591c2 0x214357892f0ad2 0x23844998123115e 0x2a22042c9950052) (w 0x212044c00d0602 0x21649581250e0a 0x4b2058c6f50215 0x2a244e781f91306)) (q (w 0xcc419982dd0512 0x2c404241238482 0x7ac06888c8810b 0x21ac49288f50322) (w 0x1c2c49885e7003e 0x19c52840d18d62 0x2afc010827f180e 0x2ad2092cc1502c2))) (q (q (w 0x2b9416d812d01da 0x22442fd88c90482 0xa6c4198125017a 0x62c068828914de) (w 0x267438585cf1262 0x7c47b86b10bce 0x1ffc2b58af311c2 0x21601480850b8a)) (q (w 0x1c7a031c06315ed 0x6a40c84085810a 0x34617285e70dde 0x186a042c0b10109) (w 0x49649980850ec2 0xb741778877109d 0x2f4572812d0662 0xa6c41982891266))))) (q (q (q (q (w 0x1c2c498833314de 0x2143b0802911c2 0x2f649581251192 0x2384199812314dd) (w 0x232405e83bf0e16 0x2143b08029024a 0x2ad445b40bd8e0a 0x9044ea80e90316)) (q (w 0x232416e86b1003e 0x18540ad83c305ca 0x249447a89330bce 0x1fc43e48761003e) (w 0xa42e2856b010a 0x238405e870b1262 0x197c09741238e0a 0xf9417582ed1246))) (q (q (w 0x90436986d501d2 0x232434185a90b4e 0x179c5ba80d10c2a 0x7c435892511ea) (w 0x24c44f2871f0dde 0x17142b581230e16 0x2143e487f1017a 0x26d2014c8e10052)) (q (w 0x77c1c88b010c1e 0x238400f88af14de 0x24c4662892f1266 0x17940b787e0810b) (w 0x1ad44988b190d22 0xe6462e40bd9266 0x26cc4d784670972 0x129c28982f10e72)))) (q (q (q (w 0xa6c14a87770f2a 0x47c49485a1017a 0x24944978cc5010a 0x224400f88f710d6) (w 0x182c498802903e6 0x24cc47082e50d6a 0x1c5c112801881a3 0x1a4432686550c8a)) (q (w 0xcba00cc9870e9e 0x21ac49280190eca 0x15fc49988c905ca 0x1d3c3c14123915e) (w 0x65c3228759044a 0x232417286b50c9a 0x1b52092c8af1266 0x514092812f960e))) (q (q (w 0x48c2cf860f0b2a 0x7dc47b811f14de 0xa40f9889103f6 0xb9435a860b1262) (w 0x2324068893311c2 0x31740a785868247 0xb143ad89af029f 0x191438b82250e66)) (q (w 0x168435a864d0caa 0x53e2d0814e82b7 0x2ad452881ed0999 0x1ccc0a789af0df6) (w 0x56c05e82950e2e 0x1bf4435892504d2 0x22440fd81f7003e 0xa40fe881903e6)))))) (q (q (q (q (q (w 0x238417286b50c16 0x168449580d11266 0x286205ec70b1262 0x18602481e500c2) (w 0x191432181450132 0x29bc3f2864d024a 0x48c49485a1017a 0x22440f4860b01a2)) (q (w 0xa40fe881903e6 0xb9438589311256 0x2f649988e11192 0x62c0328a510ee5) (w 0x1ad40b081e103ca 0x48e3b489bc81a3 0x1c5c399814f0f72 0x7cc0fd870b1262))) (q (q (w 0x7c470802903ee 0x1f92092c92510d6 0x238417281250caa 0x49638589310b42) (w 0x1bec5288bcd1569 0x1c5c399814f135e 0x3444948125052a 0x7c435892504d2)) (q (w 0x22440fd81f703d2 0xa40fe881903e6 0x1ad438589311256 0x24cc47088c905ca) (w 0x1dd41f2861281a3 0xe643bb857511fa 0x1a4434a86550ca6 0x1da4538898718ba)))) (q (q (q (w 0x2b7451e8ae9135e 0x1ad40fd85130e5e 0x184a092c5a105ca 0x2d0c0f783990aea) (w 0x25fc4c38ae918ba 0x23d43b087650ece 0xcbc2d0801f10d6 0x24a409282e503f6)) (q (w 0x2f449580850ad2 0x24cc46480d114de 0x2384014870b1262 0x23d4492886b003e) (w 0x1a4409187ea824b 0x15a449485a1024a 0x2f40688a6f010a 0x24ac47080291192))) (q (q (w 0x2f6499870b1262 0x29c44c388890da9 0x33143578add147a 0x5842b48a6f125e) (w 0x24c447081f31122 0x1acc49140d19266 0x2c244d780eb0df6 0x24a41df85a10b0e)) (q (w 0x17450c8a5101a2 0xb740a2802300ca 0x69462b81e103c6 0x23dc49980bd0572) (w 0x22440f4860b003e 0xa40fe881903e6 0x1c2c498892b11c2 0x1941c640bd8e0a))))) (q (q (q (q (w 0x794393859d1872 0x2c605880bc81a3 0x243c579843307c1 0xc2436a83390fe2) (w 0xb941ca892f198a 0x7a400f86c30bce 0x7f440c81f31122 0x24c42d088e10052)) (q (w 0x1c7c05886bf0e16 0x224408f8929017b 0x182c470802903e6 0x28a091c70b11ee) (w 0x2c643f8829515e6 0x4962f386b10daa 0xbac1958aff0145 0x24943618403024a))) (q (q (w 0x7cc0fb801f10d6 0x48c38f88c903f6 0x23dc08f89290b42 0xa40f988910c16) (w 0x1c2c49880b111c2 0x169c1f1883e8247 0x2f2c36c876d0daa 0x28f45a78a710032)) (q (w 0x179c35f851315ba 0x194528401985ca 0x78c0c58220824b 0x21400c814f824a) (w 0x23d436185e705ca 0x7a400f886b124a 0x7cc44881fb03ee 0x238401481fd1032)))) (q (q (q (w 0x48c53788af1262 0x2f438f80b10e16 0xbac32a86d48033 0x2b745a78a710146) (w 0x2162f386b10df6 0x193c55a80e90da9 0x1cac3c187490466 0x93411d8a950fe2)) (q (w 0x21b43e28af30106 0x68c0cc85cf1432 0x21409281e30316 0x21ac49286b10bce) (w 0x2c40fd81f7003e 0x1c2c09188af1262 0x58c0a280191192 0x7f440c80d102ae))) (q (q (w 0xa40f9889103d2 0x1f82051c71f11c2 0x78c348818b0f76 0x2141ca8125198a) (w 0x249436186b10bce 0x7dc0f4801f10d6 0x20640f9889103f6 0x2c4470802903fa)) (q (w 0x168400c812314de 0x1c2c49880a31252 0x10841b840198e3e 0x2f1c3ba890f0b4e) (w 0xed41f1877708da 0x2f2c3b686d90daa 0x144c56e8b4f14e2 0x7c435892511ea))))))) (q (q (q (q (q (q (w 0x20640f9889103d2 0x1afc498802903fa 0x238417280b10bce 0x179c172814f0e16) (w 0x7cc44881e9003e 0x238401481fd1032 0x2942051c71f0162 0x4940f2859113de)) (q (w 0x7c4358925010a 0x22440fd81f703d2 0xa40fe881903e6 0x1ffc385893111c2) (w 0x28c05885c50032 0x17456740198e3e 0x1840b18a18803f 0x224430580fc80bb))) (q (q (w 0x1714470802903e6 0x21616080190162 0x64042870b12f1 0x28e0248c26810b) (w 0x6bc121818d0919 0x78402480610146 0x18647b89e502c2 0x18205ec1610145)) (q (w 0x2142b587ff0e16 0x7cc44881e90582 0x238401481fd1032 0x18600c80b10b8a) (w 0x192c0cc80971611 0x16e411e824510da 0x1740ab8161115e 0x28a042c01f01a2)))) (q (q (q (w 0x2edc29989cf171a 0x24a433d8adb115e 0x7c47b8701010a 0x279408f8978810b) (w 0x15ba042c8f7010a 0x279c36e838d06c6 0x19413082bf05ae 0x7942d580b9011e)) (q (w 0x27940b080bd0ef6 0x17400282450e16 0x7c042856b0ffe 0x171400c80611192) (w 0x7f444888190162 0x238401481e903e6 0x78a00cc60b11ee 0x6200fc1a700ce))) (q (q (w 0xfd408540198e26 0x79200cc019125a 0x2e32014c25b02be 0xc5400c405d87a6) (w 0x2a7c528401985c2 0x29441e88ab480c3 0x192c40583f680cb 0x28e5dc88c8810b)) (q (w 0x2c65388aa301f5 0x28e00c80610145 0x14ac1b385091475 0x3460898340817b) (w 0x3a6148814704dd 0x1e0a07dc52f142d 0x3f60a6879310c2 0x48e39e8a2b058d))))) (q (q (q (q (w 0x4960db81c30bbd 0x305413f80490771 0x12421b414782c2 0x55e2b08638829f) (w 0x9fa0adc1870ba9 0x1b520b1c25904ba 0x48c4f4416b966e 0x68c42b41238326)) (q (w 0x34093828682df 0xc40a18011000e 0x7140de82d882eb 0x2c635980b0830f) (w 0x256a0c6c5f90bbd 0x6320c8c6b10d5e 0x1a40f34193833e 0x50c006848a832f))) (q (q (w 0x4400680f0833f 0xaac15081748353 0x6d61808202835f 0x24120d7c1af0501) (w 0x49c13f41df8602 0x7be003800d03d7 0x7de0cf81a905b5 0x6ba0eac14503a9)) (q (w 0x2a2409641af8062 0x7ee12081f9010a 0x9040fc812d0109 0xc00280f08407) (w 0x3401883da81e3 0x7de19481f68443 0x7aa0f7c32903dd 0x5f414241eb8256)))) (q (q (q (w 0x2594358895882fb 0x1c00887de844f 0xdcc467422b801a 0x1c00887c6845f) (w 0x23e44d54231801a 0x372119c93510de 0x7142ee417d82fa 0x8f61808c608477)) (q (w 0x139a122c0ed05b5 0x1b4a123c6bd0782 0x1adc4af4257945a 0x1bf41828bd484cf) (w 0x50c00881ee84d3 0x4e409e821c83df 0x246c0fa881684df 0x14c65881f68517))) (q (q (w 0x2f44658819e8523 0x2e4093429980a6 0x2e6140827f0b66 0xa862cf81450b35) (w 0x44006800710e1 0x8c64a482308573 0x125a15cc9370571 0xaf653c8031033e)) (q (w 0xb0e5d081bd0dc9 0x5e40c289810669 0x248a162c2a50272 0x325a163c9410cde) (w 0xb0c474416382c6 0x30c2161c3b5077a 0xb7e1948c4f0e1a 0x25a2170c70d0b49)))))) (q (q (q (q (q (w 0x30320c8c19104ce 0x99e14284ab0056 0x30c4bb812d1661 0x1c845ec838503e2) (w 0xbc659884a885cf 0xc265b5802316c5 0xc6606180c50259 0xc8e335866d12a5)) (q (w 0xbc2195c67312cd 0x19a2178c3851866 0x321c0f8897300ba 0x30cc51c8b310e6a) (w 0x17665d857f070a 0x30aa178c57f05e1 0xcd606d89a30056 0xc8e191832b12a9))) (q (q (w 0xa1a195c5790b25 0x1c5b543098612 0xd4c4e043398652 0xc21acc38516f2) (w 0x2164140828502f2 0xdc638382f914f2 0x19a431483ed10a5 0x11541734379870a)) (q (w 0xe362f285de85cf 0xa1401580991855 0x30406a84a9094a 0x25640378c4081ab) (w 0x2144115439192c2 0xd4c1e981ea8457 0x3740be8038872b 0x1c6297807081bb)))) (q (q (q (w 0x17ba0aec53102b9 0xbec079417d8396 0x3ee38780fa81e7 0x31420e5c3650b59) (w 0x19dc267439b8e1a 0x91e2918246873b 0x260a1cfc35d1005 0x19bc0b640918122)) (q (w 0xd3633b834c82db 0x16aa0c1c2b50305 0x19c407442b5800a 0x48e18d812281d3) (w 0x2ea21acc53506b1 0x189c56b43a18d6a 0xeee28888728773 0x134a1b2c36513b1))) (q (q (w 0xc8401743c18cda 0x1f6090807c805f 0x12da090c31b13a5 0x19b45f043c3863a) (w 0xb1638682c487c7 0xe42178c53505e1 0x14d402e43918cda 0xf96033862280bb)) (q (w 0x275a1a6c31b0699 0x4c15a43ef8626 0x3a618e80e8856b 0xd9218ec65d0775) (w 0xa7c03d43658752 0xc4e189851e80f7 0xe421d4c67b0785 0x12c61e4227844e))))) (q (q (q (q (w 0x258c11389508723 0xc141378c6e844f 0xa7c279426f8e0e 0x90c45943058e0e) (w 0xeee32584f509e2 0x2112091c2e90245 0x16ba174c8cb0a02 0x1c0068011024e)) (q (w 0xbcc162814305be 0x1c341548ae10d02 0x1c1c15e4007837e 0xbe44ea8343036e) (w 0x266a008c3050e0e 0x2a3a0a1c719131e 0x3d462b41bf82a6 0x459040f5834a))) (q (q (w 0x5de0bb86908003 0x307c17982f50435 0x80610083b88437 0x37e2ad8c9901bd) (w 0x1f215ec30714d5 0x1a440b9803f04a2 0x161c2e685cf0daa 0x25fc5798a71130e)) (q (w 0x18543e487cb0f9a 0x16842f385610c9e 0x228c44c889f1136 0xc8c44e88951142) (w 0x27fc2c541738322 0x106c20e836f16ea 0x5fc02e4191882e 0x17651c8c2905e2)))) (q (q (q (w 0x1aa0bfc29f17bd 0x1ae1c28c290862 0x11541dd88091441 0xb16285877c84a3) (w 0xd0412982a50021 0x4618282f90686 0x1f2129c23f0595 0x173c01f824f02e2)) (q (w 0x2cc36a86350b0e 0x5cc44d85e70ac2 0x2bcc4bf85a1112a 0x1f8c53887e11602) (w 0x227c32788991336 0x328a0b8c89d1142 0x5ce0648013011e 0x93e13f81d705a9))) (q (q (w 0x1ff40cfc199033d 0x8fc13b804903c2 0x93e018824e83c3 0x12413f8c070509) (w 0x2a2a165c02902a6 0xa6c1e042df8186 0xc8e17f82d285e3 0xd0e1208b690261)) (q (w 0x177c20b81c315e1 0x69c1ea806703c6 0xdbc21f87d68773 0xeee2d0864f0ac2) (w 0xf061e884e11791 0xf0e14380991345 0xfde16c83010441 0xf6e16d83db18cd)))))))) (q (q (q (q (q (w 0x6761fb819d0441 0xb6416b823f0251 0xfde3b483ee8443 0x6941ffc23f05b5) (w 0x238c33188de8803 0x90c4f8440391d2 0xd8c237838e883f 0x14452a436388c2)) (q (w 0xd8e1b18c0c871f 0x7c5d9861f0bbd 0x283a00fc1a707aa 0x10441b0836907da) (w 0x2c61e442190a6 0x2e4c110405180a2 0x88402882d8886f 0x36c615405196ae))) (q (q (w 0x88615888de81b7 0x119602780471651 0x2ca207fc09501fd 0x11b61e980670cce) (w 0x292a239c70b1805 0x1be4505448788a2 0x149c051448b8de2 0x29c40b581cc8147)) (q (w 0x179c19887630ece 0x1c2c37886f905de 0x14745ad416b83e6 0x12be293892a894f) (w 0x12de29185291221 0x6225cc51d1531 0x147437f84bd8a4e 0x133e2f381428997)))) (q (q (q (w 0x12143c780f71875 0x2e142eb8c7313ee 0x23cc25d84c1156e 0x30440aa8563176e) (w 0xc28e845502ba 0x132c06284730012 0xf1461b841481ef 0x134e3828c0282ab)) (q (w 0x15842f381cd0fd1 0x253c01e85a11336 0x25144a3894b1292 0x12b455b8045129a) (w 0x1364214815489b3 0x3dc2398009000a 0xe1c25485650ffe 0x556265851d018a))) (q (q (w 0x5540af80690dd9 0x14a448a41558006 0x12a422587b689bb 0x2428e8ab71836) (w 0x179c0f9814289bf 0x246448d8b591242 0x14a448b41438a52 0x13e6256814289e7)) (q (w 0x2d64490828b099d 0x159c29489191236 0x147425684f9005a 0x306c19a84a8899f) (w 0x247c062851d099e 0x30d455984f308e6 0x55426e84df0a12 0x132c062800509a6))))) (q (q (q (w 0x18e20aac7ff01ee 0x280c0e889690b92 0x1bc437a86f9140a 0x2c043f587450b42) (w 0x310a19acb430fc2 0xcd40fa881f1046 0xcd65a187e11602 0xcd44ad8b2d12bd)) (q (w 0x1bd45a187e11602 0x270c11343358de2 0x228a037c6f500de 0x5c637886f502e2) (w 0xcd44a98b7f12ad 0x89e37886f500de 0x2f2c0ca80ab0695 0x1d145a781d1020a))) (q (q (w 0x158431c87dd0fb6 0x25744b3883b03ea 0x20844aa896b12c6 0x5c4113887f1212) (w 0x96c1438289044a 0xf142098415171e 0x1be426c83df0852 0x5c00486f10dea)) (q (w 0x1ffc07b84d708e6 0xfec26981550582 0x158c21f88a90aca 0x3141c384a9095a) (w 0x55c4cb0a3a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1338782651207984607975840436797446),(3,76171513983568989845381297),(6,1026919682631073931),(8,5192923331156962338160412930269344),(10,657604719695413264),(12,17248731222),(14,16174817343),(15,9482711950603415052427),(20,828762948562706567),(22,12885680192),(23,9298028310694450356287),(24,8412557571359201657000),(25,133604085973038),(29,109962371203209),(30,1135043461781430389),(34,112163609231406),(36,96768768655499),(40,4908892835657731628581331590660230),(41,124806650757288),(43,1558314196654506013),(44,1491007),(45,9445602263284059594925),(46,74962330121229603585056975),(47,932325396946477102),(48,17181622367),(49,8523395675534191108231),(50,129206979223647),(53,596756922740564275981603684496),(55,2810231495336859317013293811008507836629450802),(56,14965915711),(58,1695937),(60,17181663447),(61,77378373740822466848481447),(62,247606446115881703097323814922),(63,71636529436903901433528456),(66,8966135553199758000274),(68,76472970648195005167239307),(69,9445602263833815408809),(70,138555110088899),(72,103366643605651),(77,7158129430352400441490),(78,873791246241448070),(79,101167352037439),(80,1085492868750647490),(81,14362820703),(83,963876435680215103),(85,4868357730336101693807195285676127),(88,1032515441575152629865475956796),(89,309521584070648513799190675530),(90,12416393279),(91,117659959230487),(92,7158165463548002771082),(94,1089991520709894349),(101,69521425959608685430431946),(102,8486479672687170502817),(103,37783396492986990186438681),(104,1153027620096901277),(106,40213812376413212409443425865071706265),(108,4665503920413985492081744547479746),(109,599232500034115663481835536518),(110,4381495706021814894946548746158214),(111,42539799094895032361569162746576109702),(113,299616552525281457371286798416),(116,11437526291494759424041),(120,119857237680263),(121,102816485187731),(122,76171182131326297667141807),(123,73450877635749143024558175),(124,633892101235511144746671349896),(125,132505648357536),(126,299615645646426766220475121711),(127,133605830647955),(129,986403781008244890),(132,1058466323251216591),(134,842270998598623371),(142,80273610948643),(143,74962256293718161173700783),(144,37783101309046964621803567),(145,4612167936026331176989),(146,129206173704365),(147,873790146729820294),(148,873792345753075846),(149,873796743799586950),(150,124804368777350),(151,309521886338974364513270726712),(152,1094477526070509718),(153,873793445264703622),(154,873797843311214726),(161,343044839871536187955167690313023472803887),(163,8523269561548874842287),(165,13208413748962376736809),(167,7158165463547868733606),(168,247614002861602096447494873094),(170,594281949503918652249951232095),(171,916112505662629223798567223346),(173,1040455771153162409),(174,1094495120471548039),(177,8929075414271926919334),(179,8523413684433464967302),(180,27808651527896491276943423),(181,338957129144721909585992956103711558852637),(182,13872496542762007986201),(183,846779546028187787),(185,64684468167423723425685638),(186,68915671624575129729958038),(187,19084694424250683660294996100217810697411620567986068158693410),(189,37783101309053563100954672),(190,1080969473349263407),(191,9445602261084834889885),(193,999917877485445273),(195,130304678666394),(198,1058458625931321514),(199,2170465435547780508135207559380998),(200,2475664504402597011011734032930053148352315430),(201,1058458625931436205),(203,932341341542989959),(206,76472970648196653763477643),(207,8412557569709665771688),(208,606659230254743012681494085688),(212,68916815309192502525001883),(213,837765199746654346),(214,1053958323832209555),(215,68915671624570731414888598),(216,62481180038146774022523921011011158064),(217,68915671624569631903293594),(218,1139541010403442861),(220,6899906541816393212043),(223,8670811988390934077609),(224,67103537435899578898014406),(227,8744666513181148037259),(229,1135039612953878729),(230,8620303888645783627377463232553007),(234,1360178900847943722),(236,6936818042713054355603),(237,100067437764751),(239,1139539910891774106),(240,3793268689012395841456770915827846),(245,7158165463545855164550),(246,8670969627573977735313),(247,8412544060560386654376),(248,1040450275608510671),(251,68916815340722098231640220),(252,1094477526137757831),(253,601704753445917053985316331666),(255,1099011913835569335),(256,5192920855276920660908350777950376),(257,601704753445912548736354107530),(261,68915671629080378624761991),(262,76473708734137883092770989),(263,72846340947968885301567633),(264,68916963067816319242567830),(265,103367622207080622914215958),(267,9335047916671852494986),(268,7084382987553988771984),(269,7121294488450246623278),(271,1080969475564880016),(272,8486466157489234174016),(277,810742502202245148),(279,8486339991271142645818),(280,1080962878159519856),(281,539769061058762446553242501160),(283,828762948898177171),(285,1058470169930997930),(286,76471642491632745759178816),(290,986391134678106251),(291,1558304301049856011),(292,1089971177462849682),(293,1089973376486105234),(295,4624854911611423452702424729747624),(296,41875712506513727203578876721913847964),(297,968376736571383955),(298,42540407646428534054161238162688008392),(299,12802603404185844940892),(303,67103352950441142543122578),(305,117659421892654),(307,569519521387309359251695526038),(308,9335056910128956833945),(309,930967483902603385387201486887),(310,42540407646428534054161238162688016584),(311,76473413397076021429518480),(318,824254950485901447),(325,8855364976073895190575),(326,11806425149669825175577),(328,581897712522198556958854021276),(331,828762948495556743),(332,71032435610616092207415434),(334,851276548451647627),(336,127006881423399),(343,102816283992218),(344,8486466149785069477952),(345,309521584070549423609587662877),(346,1099011909875818634),(347,828762948696760467),(348,981883686357368922),(349,633900564749369700820314235032),(350,9445602256686251507869),(353,601708681643106455508897849408),(354,1139539913039560911),(355,1117012568717582426),(356,626472622208501129054197973186),(357,7158165463547868733609),(358,1040432681274720431),(359,69823878640316744065187990),(367,8191340775807120760979),(368,1121502422705299616),(369,1134992872366907451),(371,41210997089147122151711531976957223095),(372,8043618171438351753274),(376,36574175471422335386771481),(386,1139516820879220896),(388,5213148789473255324212195369533590),(391,11806479192865622130736),(392,4169450606597081784362),(393,36574175493948579860906031),(395,1040450824827379878),(396,1022435325195247754),(398,9335147007963584700620),(401,6899884019420209848474),(402,8523413697629349601415),(403,2535600817613557584629098766360601),(404,1026919683100868776),(405,127008962789574),(411,17181630671),(412,569521333595312034896233693334),(413,106114684625049),(414,1026937277300359313),(417,73450729886136376067539078),(419,80273610948675),(420,108505556931442195259129912),(422,11437499272096421175318),(428,69823878775441777262977166),(431,1157543865919889555),(433,4908912643605202254936924618899590),(434,9445868009750827507913),(437,9335174029561080512725),(440,76471679376112044857458838),(442,3514715),(444,42540184505257550028470982361428385968),(454,129206173646957),(455,999913480378474635),(456,4908892835657731624059587538313355),(457,1035945575865442438),(458,66196326490279354777616518),(461,9187347846252058771629),(462,11437499272096421175334),(463,8486488679886492393677),(464,14020088505352482938909),(468,31435871654542306642878486),(472,1121521666105114818),(475,13208413754460270772294),(476,76171182131344990706983051),(477,4280081164289571454312211127558247),(479,16242229475),(480,623994324019996186519405191315),(481,8929174493463661822102),(487,3394610780564324139071),(492,981897982156300426),(493,626455695217627941818929987648),(494,1053962173263995018),(496,60152779903581206476121598942426005611),(497,36573843430029008950460454),(498,9482711935208104616075),(499,13355992207350704087117),(503,1441214007528063023),(506,1974367),(507,1950120765420929071),(511,842273747041992851),(512,8670811988390866796691),(513,7018293144695921616968265065185344),(514,232756908816962648371146121258),(527,1094498968963309715),(528,42540326499456843129689906039785906374),(530,117657945497624),(531,549712178674889350332869632198),(533,121506236194840),(535,1085485721589465289),(539,58639839069354977142194310),(541,633900564749477784462659281063),(544,102816753819818),(545,119856968753176),(547,132505916866767),(548,990912328639307915),(551,68916704768357243050016915),(553,113259898986520),(558,1117027414004367540),(559,1089988771796639890),(560,1089990970819895442),(562,69521425946094034700296326),(565,1099011914909311159),(566,4929195053208890782803180108472454),(569,2039903),(572,1053941280395296874),(575,824254950418882710),(578,139104060407996),(579,73450656243290664817254594),(580,846779546028318867),(581,3505174140969902555184),(582,1116998273120706712),(584,8412692696942356586638),(587,1139516821147631786),(589,129207314825421),(590,119861331779735),(595,633894216966479530228079394911),(599,128657222615135),(600,104878816388611050562011186),(601,564567761451555793583522513031),(603,14631419999),(604,16980123743),(606,17248731231),(607,132505044336775),(611,77380439933802303408644280),(612,68916963040788673358667911),(613,1753183),(614,76171182131347190535807180),(616,1026940025743884441),(617,2072671),(622,15369617503),(623,68916852360324227879985247),(624,9298240006267967611082),(625,963872585039691799),(633,126457662455903),(639,76171292834334579537576138),(641,302093036365578554061766344742),(642,1094495120404390089),(656,12765709907790410670109),(686,34155991687204314250936368),(689,968389382498336903),(690,118211393167510),(693,16242262243),(710,3039579),(727,1121502422369714342),(729,101167352135815),(730,9298280542513911234761),(731,7932973744041330139274),(733,1117024664621465800),(734,1117024664621465768),(735,42540407648904716585547831254831497416),(736,140754200338648),(737,1117024664621220008),(745,109412288162616967747461162),(747,1135043461982617780),(766,1067480117562171565),(768,1135039063399416012),(769,1135039063399415980),(770,1080994218401956012),(772,1135039063399170220),(797,65893393987040003142942866),(799,113643491687329514817773593),(808,999917328870269063),(811,1139547611231781052),(816,70730683825120790760251596),(818,141294291443776),(819,1094495120404332698),(820,1040449725382910154),(828,77380587624863328548651225),(845,15385147574505182167132),(846,9482747978299311702166),(848,131957033476281),(850,20771479616322353415997049023817383970),(852,1153027620096901273),(864,114852565098911132782780508),(869,1117027414004408500),(871,999913480377688135),(872,73148203422957272563351750),(880,114852565094406983399596124),(908,13577348635934797389872),(909,1049460773398061206),(912,8523395679382683443335),(913,8670969634721742938251),(915,127008761258150),(920,932341341542989963),(922,74962256293719262832951494),(930,3547439),(933,113947862964516032384262166),(934,2974007),(938,136903963369680),(942,8523395679932774531207),(943,80273610948709),(948,3547457),(958,1058466873409683663),(962,9335079440773222514848),(965,1139531664957218976),(969,111225640025577860217970735),(972,68916963067816319242608790),(975,119858445148206),(977,139104597270716),(978,287236849347511855567058911254),(979,1035908187906162790),(980,1089951383434608754),(983,16980517086),(987,68916704772860842610278535),(990,3416427),(995,1080944184179867760),(1000,8412683686994054316182),(1002,124826092412252982841458770),(1003,302092432677621179267322363974),(1004,3449203),(1007,702641815480746012),(1011,113261375111214),(1014,1116972981198831736),(1015,1053922586415644778),(1017,633894216708189084399529672864),(1018,1153035317819261088),(1022,125903880405126),(1023,15705358563),(1026,130870573684138970530070550),(1027,1855518784765755440),(1028,133605831188693),(1034,7933036814229268979851),(1041,9298248963432396005392),(1042,684627416971264024),(1061,8191345281055680241869),(1065,70730351783723615630491846),(1068,1139516821147680944),(1069,945869184734249055),(1070,58639469985834371799629882),(1073,77380550699845585422909644),(1074,972895730972352647),(1075,8966117537150907105427),(1076,927821796849270862),(1080,981864992377716826),(1082,8523395679382683172999),(1084,73148203431966121018425546),(1085,14899978449),(1086,72846193346999097115558048),(1088,633901471333135027538138595529),(1089,9298028306845622304814),(1106,12483739711),(1108,118210788794518),(1109,70730278001252019864174786),(1145,16309330130),(1153,76171182131347189529133243),(1157,8892357585203753402528),(1167,136353267253343),(1206,1094495120471548102),(1207,864786795631353905),(1208,1612353544764842051),(1210,1612353544764842019),(1213,13208413749512468447302),(1214,911181903773496907051444265040),(1215,3383655),(1216,1094477526137757862),(1218,13245307245357341409336),(1219,3449209),(1222,1121502422705299632),(1224,11806425166163170754577),(1227,3088687),(1229,13872496542763753201752),(1230,1860053724232925246),(1231,3088695),(1233,8929061901822569136274),(1235,36574286196931022469922886),(1238,71032730754029767500349595),(1240,576949579732942313738684973250),(1243,8523395679932774801543),(1244,633901471628318969762189910232),(1245,8929206035155875651785),(1247,1441220604597854256),(1250,9445872505652396908717),(1252,73450766883216111613165715),(1253,1058448728514674830),(1254,770113),(1255,1094477526137757846),(1256,828762948495417479),(1258,1094478076094898346),(1262,9445854489604351516841),(1263,12886392895),(1264,14295613486),(1273,77380550699845585355874505),(1274,8191291231262746394763),(1278,999917328803635350),(1279,3023207),(1281,299617156988191264684867256368),(1282,309521583996834513706558095408),(1283,1062978716488294539),(1284,16175055041),(1287,633900262407324427256386420936),(1292,963850593868234838),(1293,3121523),(1295,3481935),(1296,9298276039463033012434),(1299,623994928667413969166757707983),(1302,3121499),(1303,1134987379708313724),(1304,864771402066083904),(1305,837768498281513018),(1306,4908925023005668913736418567250122),(1307,8412710713539755106498),(1311,1139536064882999490),(1313,8966104026902922125513),(1316,2398355983548685869094),(1317,1026937277300465858),(1318,67103352950441144355512523),(1319,138552827412575),(1320,14362984543),(1321,107214867234971),(1323,122060556427459),(1325,309521584070535900716010537016),(1326,284745856367872714507865743382),(1327,140754468774108),(1328,3449175),(1330,3088727),(1331,819735405792378934),(1332,8670987650219026014347),(1334,9445872482559632711840),(1336,3416445),(1338,14020088512500852293692),(1339,14020088509752073224252),(1340,140754468774076),(1342,12215238719),(1343,2072798),(1344,846779546028261515),(1345,1026942225639629000),(1347,9445602263284059619501),(1350,67102135172563114608607318),(1352,122060220686486),(1353,1062978718233223343),(1354,3547447),(1358,1094504467595583658),(1359,2097359),(1361,3416411),(1362,8966117537701804040339),(1364,1121529913046393045),(1365,15369683039),(1366,8966117539350199099539),(1367,77380550699845585422909643),(1368,12483674175),(1369,113261375381550),(1370,14631485535),(1371,1026940026482163906),(1372,8670969628123868012742),(1373,1044962120432017583),(1374,14362894431),(1375,1040432130981970062),(1376,579423041812295384992337985737),(1377,12886327359),(1379,136354072559711),(1380,108203325499062034197168166),(1381,136353804124255),(1384,932347939015483531),(1388,869295345141883022),(1390,1873564523115036734),(1392,140754200338616),(1393,842274297670189203),(1394,842274297670213779),(1396,3481969),(1397,101716571013289),(1398,70730351783727463988322505),(1399,129206173802669),(1401,3383659),(1403,8523395675534191083655),(1406,3023211),(1408,3383667),(1409,3039553),(1410,93998484012079387989655602),(1413,309517654766519300482801418300),(1414,1670897591410032720),(1415,166077403523400067533589672062420030636054),(1419,102816753819802),(1420,2535603294400404433201347168796728),(1421,2535603294400404433201347169058872),(1422,1026942225236975816),(1423,102816283836477),(1425,3088755),(1426,1040450275608486035),(1430,916113412504594915006008148018),(1432,74962256293719262833090758),(1433,1237054),(1436,1099011913835307155),(1437,67103352950434546278785162),(1438,129207784136843),(1440,129207784038539),(1441,113643491664804369251631160),(1446,8191345281055680061587),(1447,3481963),(1448,132505044336838),(1449,103915594293390),(1450,96218677321870),(1452,9298248997517256466510),(1454,8966090515553747280019),(1455,9445872510600199282875),(1456,14020088508102268911676),(1458,8191345281055679766675),(1459,1058466322915647686),(1461,8486326530506415587462),(1464,125908712800351),(1466,13577366650333239574576),(1469,1094477526070542490),(1470,129207314784410),(1472,999913480378343563),(1474,8412710713540291920066),(1478,116009685147786),(1484,633901471628318969762189869268),(1487,1058448728716075162),(1489,8966135555399117086874),(1494,76171182131347188388020378),(1495,2535600816102142132265419658395682),(1497,9482563316422213492875),(1498,1085463729074946190),(1499,1094498968359362743),(1501,8191286724913870004363),(1503,127007620407335),(1504,70730351792736862400528588),(1505,8486322025257252274310),(1506,599234011597371693571340157135),(1507,113813010899089),(1508,999920078253801619),(1509,13356005721448725102666),(1513,1558304301117038671),(1516,1040449725517127830),(1517,1157529020164047004),(1521,999917328870719577),(1522,133604756594739),(1525,103366643761299),(1527,1237087),(1528,292188005410719009064314601542),(1529,75264635363109006095343816),(1530,16712081630),(1531,1818817),(1533,348491019439542550971688863033688302649547),(1536,1950092726733496362),(1537,2097247),(1538,9298023808193931911324),(1539,873796744135131270),(1541,1974494),(1542,69521425950599287017750662),(1545,2040030),(1546,1040432681274695830),(1549,999917878962176135),(1552,999913480378728583),(1553,968391031765778567),(1556,1040455773166624934),(1558,111829918476951087208980562),(1561,125908511481958),(1569,111829918476951087208980530),(1570,129207784546474),(1572,770095),(1581,1089992620489990290),(1583,77380587624863328548389044),(1584,864790096045736000),(1586,842269349196808334),(1587,58035339234529919429312576),(1588,833262149740863630),(1590,74961998034795331998515350),(1594,968374537145409671),(1596,124826092412252982841327666),(1597,73146948904731627220058258),(1606,9445602261084432310432),(1607,7489792475124877279295),(1610,2535603293493636277010480419717180),(1616,6899884020519520125071),(1617,58639839069350577686372486),(1620,2072783),(1621,17181663439),(1626,7121276478999942758446),(1629,9150666051479267508390),(1632,9298240006267967209642),(1634,9298249001915302977622),(1635,1094498968359288949),(1638,981870491076845706),(1641,120960977551514)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1315411 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a437f854b0831 0x14741c384a90156 0xb2055c4cb018a 0x2acc37f87130286) (w 0x50e279891f0a3a 0x246448e8b591885 0x2d0c3f08b010a52 0xa14112828900de)) (q (w 0x12b40a1815f18ea 0x13cc239891f018a 0x1a442948b5880df 0x16841f78765130e) (w 0x246a0a1c91f0dea 0x1c4c01641718a52 0x147455981430dfe 0x67a0a1c17109e6))) (q (q (w 0x6560f281e70302 0xa1411a82890286 0x12a40158025050e 0x134c05584dd00de) (w 0x314239851d02aa 0xfd43ff80f70996 0x2ae177884480df 0xe2c22a856b0b39)) (q (w 0x147403781650e42 0x23cc26f406f8996 0x178207bc4550936 0x15ec26e81ab07a2) (w 0xf2c4d64143827e 0xc0a184df16fa 0x31403780f7077e 0x32a426641438996)))) (q (q (q (w 0x30820aac4df09ba 0x67e004851d1496 0xa94168818d0671 0xda41428287053e) (w 0x82c168818c8357 0x6361b480c50502 0x5640c6829f0671 0x64c5be83690356)) (q (w 0x1bc26580c50796 0xa1c1688cc08357 0x265c0e7420b8326 0x1104256818b0d2a) (w 0x63419c84a90512 0x82c0a281590056 0x64c0d5802d03e6 0x5c448f8ab30b42))) (q (q (w 0xf2c164819f09e6 0xd841b4836716fa 0x1be428e814302aa 0xefc23980090dea) (w 0x132c062806f01ee 0x268c0d28c448057 0x14015815f02aa 0x31403780f7077e)) (q (w 0xb8c245402b8996 0xae1fa802a8287 0x4dc14182cf0495 0x15e42e186a10272) (w 0xe2c2cd84c11816 0x3dc0158165136e 0x147426580c500de 0x2ad4015c473000a))))) (q (q (q (q (w 0x12a422687b680df 0x2428e8ab71836 0x4e6291893881ef 0x556389833700dd) (w 0x20d20acc5231285 0xb4291893d05e2 0x11cc563803302aa 0x3dc1b0802b0272)) (q (w 0xe1c25484ad1152 0x3de037851d018a 0x12a407b80690921 0x31428e83870ac6) (w 0x142b1846100de 0x31401584b71846 0x148c49b40f780de 0x3de01580f702ab))) (q (q (w 0xda45b883dd097d 0x2c0c596418d8006 0x3de1fa80f68327 0x19042cd86a10505) (w 0x59406284b71852 0x26dc25d84610716 0x3dc39080050056 0xde20d5c06f0a3a)) (q (w 0x63405080630432 0x15a438780090a3a 0x31d4141848d096e 0x6ac2ce86411412) (w 0xe2c26284bb08c2 0x3dc0b28721136e 0x11cc015806f018a 0x11b2015c51d000a)))) (q (q (q (w 0x1b043f7406f88ca 0x3de37887c7145e 0x294c38584c706d9 0x1424283850d1442) (w 0xe5433384f10a16 0x23cc015851d04f2 0x11545db864b083e 0x4ac284844882cb)) (q (w 0x14740b28a910fa2 0x192c20f88f30056 0x14a4434416588aa 0x9440738ba2831b) (w 0x1e4269870b1442 0x63422a8bb70a3a 0x596015841f02ca 0x12920d5c5291241))) (q (q (w 0x126c55b81cf97de 0x23cc0b283570ffe 0x596265851d08aa 0x24f2105c52310e1) (w 0x32a425b42198a46 0x1042125c165044f 0x12ec24c82519496 0x12c20c425b8a3a)) (q (w 0x12ec24e8a208507 0x27d442942c98986 0x113424f8a4b14d2 0x2882167c00f0a3a) (w 0x232a168ca4b0eaa 0x50e0f985230286 0x18640a482950d49 0x2b2436a86910d1e)))))) (q (q (q (q (q (w 0x261c574897512e2 0x1d943b3897f14e2 0x1be419887610ec6 0x7cc2d086f10dea) (w 0xb7402a81c88293 0x87c0c48149001a 0x1e7c0a18111006e 0xb40ac81550432)) (q (w 0x29a41c786010e62 0xde25b851d0aaa 0x18644be81e90091 0x10cc34887e915d2) (w 0xdc2d0829b083a 0x1c4c56385bb005a 0xcdc1b384631552 0x9e4326836f06f6))) (q (q (w 0xb44112823904f6 0x192c5db86430942 0x1bd428e82c9059e 0x82c00784b70272) (w 0x55410c802b0186 0x59455a80c10886 0x127c12840378496 0x44628e844d00ab)) (q (w 0x1f243f081b10659 0x5263dc897f0ed2 0x7cc2d0829b076e 0x1c4c3cf8ac7005a) (w 0x147437f83b90e16 0x12dc09c86f50df2 0x15720c4c1590432 0x6220d8c5a10536)))) (q (q (q (w 0x96c08884a106de 0x7262af87ff07aa 0x3c25b851d006e 0x55401580c30416) (w 0x59455a80c10886 0xa0c08840378496 0x292c24f800f0a3a 0x12dc01b88090223)) (q (w 0xac061820b001e 0x87e0b28ab502aa 0x87c510870b153d 0x59412584b71012) (w 0x147412581c9006e 0x30c105800f096e 0x30422181550056 0x44201bc165156a))) (q (q (w 0x6c2088c00f089a 0x19645f941b18df2 0xdbc4d38ac68393 0x12b4261864d0abe) (w 0x2a94323864b0956 0x87e28e824308b2 0xf24121c4930821 0x1474548844d06da)) (q (w 0x87c10581550aca 0x2ad401b81390432 0x154a125c02b02ca 0x94628e8705147e) (w 0x40212dc5231195 0x43c30181c5014a 0x8642a4814307f2 0x50a052c713005a))))) (q (q (q (q (w 0x10405285550a2e 0xd0c3cf82250472 0xc245c08417005a 0x94460187131766) (w 0x11341b683c90496 0x5542b2851d1522 0x4e410c821f0416 0xac0b28ab5006e)) (q (w 0x12ec26985d68083 0x190c25282390986 0x147453480410c96 0x4e410c821f0416) (w 0xac0b28ab5006e 0x292c22687d08083 0x19045b540a58852 0x62422141018056))) (q (q (w 0x12943e884c50bea 0x177c1b780670202 0xf541c78411082e 0x82c020855f0ffe) (w 0x86409c802b043e 0x14745488155014a 0x12dc0b28ab5006e 0x2cc497403782ca)) (q (w 0x4062938a188083 0xc4a0a1c5271251 0x149c49641658bce 0x1f243f881768313) (w 0x12d43df8af3130e 0x1bc437a80b31796 0x5de2b085e70b42 0x4d406082bf03d5)))) (q (q (q (w 0x12e4546802b013a 0x142c52b84cb0902 0x1d5204ec02b0a3a 0x274261836b1496) (w 0x295c265802b031a 0x1c142858a5f0a3a 0x30341e287d0813b 0x27406184571792)) (q (w 0xac28e850b14be 0x1f4204ec7050996 0x7ae2b28013089e 0x15204ec09d044d) (w 0x147452b84f10896 0xdbc21f8be280ab 0x261c1db8c2d0d1e 0x1fc43fb897f1602))) (q (q (w 0x16842b086f50a3a 0x20941da8176843f 0x4743fe80c100aa 0x193c01583470ebe) (w 0x87c07b84fb151a 0x28bc240851d0c9e 0x15601587ef0f8e 0x112c07bca4d09e1)) (q (w 0x147452b87551496 0x5ac02f42278986 0x16bc08d8415005a 0x4ac25380c109d2) (w 0x15942168b3b0942 0x16fc3ef83a706b6 0x89c283850d1372 0x1543f6870b0986))))))) (q (q (q (q (q (q (w 0x1fbc0c68a2f0ac2 0x1ea43d387c70ffa 0x132c01b802b0a3a 0x2cc4a64055813a) (w 0x25244a58947129e 0xed41e281eb128a 0x2f242a08a9e82d7 0x303425684c302d6)) (q (w 0x154061845705be 0x132c01b802b0a3a 0x148c49f4055813a 0x86409c80b302d7) (w 0x92e54f84b68473 0xedc1f08561103d 0x7f44bf8af30f3e 0xdbc3f081e903e6))) (q (q (w 0xa6c2088b43140a 0x131411c8443076a 0x4e4378851d095a 0xb410c85e7096e) (w 0xf8441142518e26 0x2644199869103d2 0x25fc3b487bd0fc2 0xa242c487b90f62)) (q (w 0x2dac140836f028a 0x9441af86d1050e 0x179c1258713005a 0x1bc437a86f90a3a) (w 0xd9c0ac80370056 0x55406181eb0852 0x8642d084b70996 0x148c49d42798272)))) (q (q (q (w 0xac13c820a8507 0x9e604e80550506 0x2b1c38584c30b7d 0x15940f5836704f2) (w 0x12dc0aa820b0186 0xdc015809d00aa 0x142c30440558996 0x4a40de835d14ae)) (q (w 0x6341e885e30bb6 0xb14266409d8a3a 0x30c22b849b181a 0xefc015851d013a) (w 0x4a602a84cb006e 0x7f40dec5231035 0x12942568a0304f3 0x77414283c30512))) (q (q (w 0xc443cf81ed034a 0x168454f8713005a 0x17941f98755158e 0x311420b85db0316) (w 0x30c0f58429078e 0x12dc10c81550416 0x147402a81290272 0xdc1df802b0dea)) (q (w 0x127c20d40558996 0x4fc11141298a3a 0x2ecc5e3809b1496 0x2a7c06d8b550e26) (w 0x3b4023804d0252 0xac2248cd30896 0x2c00784cb006e 0xeca04dc05507a6))))) (q (q (q (q (w 0x87c3704035806a 0x253c01e894d01b7 0x25144a4894b128e 0x253410f86d28253) (w 0x179c4a586f1007a 0x130c2e041dd929e 0x25244a381dd0e16 0x2fbc2b2836d128a)) (q (w 0x26c27d85090a0e 0x15400784cb006e 0xf34278409b89a6 0x147424a8ab70447) (w 0x14a448e4295801e 0x2bcc5e58561058b 0xb262f386130f92 0x30b2167c5291231))) (q (q (w 0x1f242788b01087e 0x193c1648613076a 0xb3c2f3851d0b42 0x3642df42c9858a) (w 0x1074164891f06ca 0x13cc26e851d0aa6 0x12206cc1ab02e2 0x161c3f381e9028a)) (q (w 0x1da44bf81cd0666 0x1a443f587e10fd2 0xb42d0864f0536 0x3643858713123e) (w 0x1be4060829508a6 0x15400784cb0dea 0x6ac0b885e709ba 0xdc162856109a6)))) (q (q (q (w 0x73604d84f3059e 0x193c6168b231335 0xa5625684c3123e 0x247c2d0864f0fad) (w 0x12a406c836f0e16 0x734606843f052a 0x132c01586f10a3a 0x6ac0b88055001e)) (q (w 0xdc162856109a6 0x36604d84f3059e 0x30b206dc64f01b5 0x73637886d31436) (w 0x13ec06d8473123d 0x6ac16782c501b2 0x134c04d84f302e2 0x178a04dc4cb006e))) (q (q (w 0x142c06cccd3009a 0x26c1eb8037077e 0xefc06c42d180aa 0x15404d803707ae) (w 0xb4402a83d709c2 0x26e04d8037077e 0x6f206cc4c11375 0x94454f42d183ea)) (q (w 0x132c01b84bb1496 0x55425b8055001e 0x134c0ac8ac70506 0xb6406a42518136) (w 0xa2414d82dd0886 0x2e041c783130662 0x7cc25b86f90a3a 0x1e7c3c987d30ed2)))))) (q (q (q (q (q (w 0x11d406b40d58272 0x37415587d10072 0x6c401cc4430182 0x10cc2148a4b0aa2) (w 0x1e7c0f980d5083a 0x55409c800f0056 0x1c4c01684b701b2 0x2b244ff871881ab)) (q (w 0x78c1b7814503d2 0x14741c7841903ce 0x208a06bc0670dea 0xa6c0d8869103fa) (w 0x261c01c85a10dea 0x292c2a886130f9a 0x35c20e84330852 0x300c389802d01aa))) (q (q (w 0x154007802b04a2 0x132c25b80d902aa 0x4e456385a1006e 0x86426981590bce) (w 0x1474609809b0506 0x71c65486088073 0x2d0459e85db0852 0x12dc01c83d514d2)) (q (w 0xefc28e80550136 0x1b3c4d34037806e 0xf42b080b30073 0x38a02ac94b128e) (w 0x251c4a7803d0bce 0x112c0e7409b8b42 0xd541a884a081ab 0x3c009820a81af)))) (q (q (q (w 0x173457e861281bb 0x2c3461640e38de2 0xb4410c41c78bce 0x71436587a2839f) (w 0x142c3828679027a 0x9445e2860484a3 0x142c382851d0cf2 0xfd401b4251817a)) (q (w 0x3340328bfa806f 0x2aac55e870f0762 0x33655a8431073e 0x32c5c280651101) (w 0x1c3c28e80fb0ab2 0x10c41cf8aab157a 0x124c27842ab956a 0x2aba168c51d16a2))) (q (q (w 0x70212ac2550af2 0x7061b6842f06f6 0x9b6431857904d9 0x44625081110415) (w 0xdec50783f304d9 0xebc557426d8842 0x32e06583d104aa 0x9562bc857b0c49)) (q (w 0xb661e680ed09ed 0xb94171c529118d 0x6ac37c829b14b6 0x2e0427b42f1858a) (w 0xcac598430987a6 0x2cec0968c288623 0x219a195c385164a 0x4b62b5812d0632))))) (q (q (q (q (w 0x5841bc807700d5 0x1cd44858c290e1e 0x2a0c1e28ab9025a 0xcac26184c1156e) (w 0xe1420c83530096 0xac28e8c330cd2 0x1ae26580370afe 0x21341458123118d)) (q (w 0x1de0d582cf0a52 0xb640c684571699 0x4c0c641238a3a 0x15ac39a400f801e) (w 0x2f02096c4550926 0xa6c1fb42238446 0x30430a84530fa6 0x14742c984a90b3e))) (q (q (w 0x7cc03584cb006e 0x180c01d807e8517 0x10c03b83f9022a 0xf0c27b80e7008e) (w 0x127c1b68123079a 0x47c559828b0702 0x88c22a844b0ad6 0x14742a782df031a)) (q (w 0x247c26e84cb006e 0x1c4c016802b001e 0x6ac0b882cf0bce 0xee0358c030e0a) (w 0x30c42d89c905e1 0x4b40918223031a 0x13142608ab708a6 0x147401d8555095a)))) (q (q (q (w 0x247c26e84cb006e 0x1c14015806b001e 0xee6018713005a 0x1da44df80ab0661) (w 0x18cc55987dd03e6 0xb142af8abf0c9e 0x2cf40738047009a 0x13c427b843f08aa)) (q (w 0xb7c0c683d70e46 0x1bd437c851d0a9e 0x132c01b802b0de2 0xb403587050356) (w 0x115417840438e26 0x2adc22981230936 0x10c2aa84ad098a 0x1c14389802d0076))) (q (q (w 0x1374265851d1806 0x1ac007891f02e2 0x7cc30a403b8056 0x1fe4559859f15d2) (w 0x179c370811f0b26 0x5c401b82cf0ad6 0xb14015800f123e 0x2eba021c713005a)) (q (w 0xbbc175883d1092 0x1a443698a77096a 0x2c043f087f10d26 0x10c270855f0c66) (w 0x300c389802d0536 0x10fc27484530c9e 0x25b425080c1058a 0x2adc1b683810952)))))))) (q (q (q (q (q (q (q (w 0x1424283850d0356 0x3c01d84fb0a16 0x147426e8171123e 0xdc01586f10dea) (w 0x26e201dc06b0996 0xdb41c085b112da 0x35c28585090a0e 0x1c2c26185c10eaa)) (q (w 0x132c01b851d0076 0xc9a01dc06b096e 0xea021c6f50df2 0x3541b6403b87ea) (w 0x2adc28e84b70872 0x2944015800f086a 0x1ae01d843109ba 0x13c203bc529102d))) (q (q (w 0x10f203fcbc107ae 0x1d1416c81d3177e 0x185c09087d305c6 0x112c559833d02fa) (w 0x15ac11185e7023e 0x107401b86f9059e 0x1ac0b8800f09ba 0xb7c0c687130e16)) (q (w 0x12dc528803b0a96 0x3252055c02b0a3a 0xb942ef855f0bca 0xb8c21f804d167a) (w 0xf5c39184f109ee 0xb7c327818d0156 0x1c4c2a5891f005a 0x14740d58c030e16)))) (q (q (q (w 0xec01586f10dea 0x134c16284b714a2 0x2adc1f88678809b 0x2adc16f40ab8986) (w 0x13c402783e9031a 0x1474026845509ea 0x12dc26e8a510076 0x147443d802b001e)) (q (w 0xa8430c404d8076 0x1f6c3a28ae903a6 0x107401b86f90fba 0x149c40c40c18076) (w 0x2322061c18903ea 0x112c0f840d58a4e 0x147452b8a4b156e 0x15fc619803b0852))) (q (q (w 0x25bc06040e7806e 0xf543198bbb0f3e 0x2b1c2af856b0c9e 0x1bd4385871300ba) (w 0x8641c284330de2 0x1474195816b00d6 0x37455b81f1087e 0x10a42bf8c330056)) (q (w 0x1bfc01b804d0076 0x13428e80e702b2 0x30628e86ff097a 0x7c406b8a3718b5) (w 0x15fc28e8c33164a 0x39e01d853f006e 0x2ad455e8aab146d 0x39e026803b01ce))))) (q (q (q (q (w 0x30607384d30181 0x147417384c312d9 0x15fc61980c100d6 0x39e0268037070a) (w 0x292c55b844d03e1 0xac61980e701ba 0x13421480370afe 0x2dd2073c0c10076)) (q (w 0x2aec3e482630186 0x38c2e6859f15e6 0x102c2f3841f0abe 0xc740808a4f076a) (w 0x42422484f1095e 0x6245258a3708a2 0x39c55a8abd1556 0x13421984290182))) (q (q (w 0xac378851d00d6 0xae01d841d006e 0xde01585291159 0x297201dc0ad0699) (w 0x24007404d8df2 0x48c01d82e2801f 0x2adc26087350716 0x1fac54a84dd001e)) (q (w 0x131422982930d26 0x12b437a803714a2 0x166201dc91f0c9e 0xb2035c59f028a) (w 0x244c0a840ad8232 0x2cc1cb83fd08ce 0x120416480db052a 0x13740078ab707be)))) (q (q (q (w 0x25fc2c383b70036 0xa4c2568b430fc2 0xdc52884c508a6 0xb3c2b086f50b42) (w 0x1be4097401b858a 0x48c45540b38de2 0x3c528851d1836 0x48c1c587348183)) (q (w 0x38e26e8a5106c2 0x9c0768ca302cd 0xe0439384a91676 0x30422580e306da) (w 0x2cc16e82e505c6 0x1374015851d0076 0x247c147864f001e 0x179c01b8a510eaa))) (q (q (w 0x30201dc171059e 0x2c041718c2d087e 0x1a4458c87e105ca 0xec27985a10036) (w 0x1bd4167856b0bce 0x193c38781710de2 0xa3c16287050356 0x247c6018713005a)) (q (w 0x6e01b8a510eaa 0x126c3f0843f18f1 0x1bd42568ab70d26 0x10fc596403b8de2) (w 0x2a43b084a51602 0xb9401d804d065e 0x1bd437c851d045a 0xee147864f0de2)))))) (q (q (q (q (q (w 0x1f842af843f0fa9 0x2adc34980e30936 0x294437886f5095a 0x13648f800f09ba) (w 0x147460d8b4d0319 0x2c0c31940b394a2 0x1674559855f051a 0x9c01084531396)) (q (w 0x6343ae838b017e 0x134059843f08ae 0xa3c0b886f10dea 0xdc5288755123e) (w 0x2aca013c51d0e46 0x176c0d285e50f26 0x1f9a026c3cb188a 0x13bc5d683ef034a))) (q (q (w 0x13455b89030166 0x1fac3f4876915d2 0x13cc1df85a10d22 0xec1718723004e) (w 0xb4327828f0036 0x1c3c38981ab02e2 0x1d5448f8c030e0a 0x294437a86f90a3a)) (q (w 0x3c01b82c509ba 0x147442588aa8037 0xe041d58592804f 0x28452880e306da) (w 0xc3a01dc4dd001e 0xec3e982e30ed2 0xa3c0fe84f316ea 0x6ac48f802d0592)))) (q (q (q (w 0x300c382870b0e26 0x28419e817100ee 0xb3c2b580270896 0x3c01b84dd14a2) (w 0x63201dc01b083a 0x126c27a807f011e 0x294428e8c1b094a 0x1fe08b802c809b)) (q (w 0xdc149828f08a6 0x8b40c9830e8167 0x30614786f10dea 0x2acc3198c010fb9) (w 0x177c549855f0316 0x1be41f483f10bb6 0x38e16286f10dea 0x166c22981b109e5))) (q (q (w 0xeac1d18b8d017e 0x634071836d09be 0x7f406082e30e46 0x115c225833d00ee) (w 0xb4026864f087e 0x1c4c2a5891f02e2 0x1474601870b0e1e 0xdc16284dd14a2)) (q (w 0xec00d841d001e 0x6c53f81aa8037 0x2ccc251401b8a3a 0xd4c1e28ab68077) (w 0x251404d894880ef 0xb4412a80768137 0x1544a640bf8e1e 0x1dc4a28949129e))))) (q (q (q (q (w 0x15ac02e84ad0a3a 0x38e12184f080ab 0x2fc3aa851d00aa 0x1dc07140558036) (w 0x147402a870514be 0x124c3be40558036 0x15600d805516ce 0x1f1c3d483bb0fdd)) (q (w 0x104451787ed0f4e 0xc243788bc909e2 0x23c12f40bf8a3a 0xac28e84f5094a) (w 0x2094327817681c7 0x4741a3875f0fde 0x28bc3d387c70f52 0xcac22380e308ae))) (q (q (w 0x39e28e8a570036 0x13d4252808f01dd 0x540fe80c081df 0x28bc3e38a670f52) (w 0x43c077843f08ae 0xac28e80e7022a 0x306160801b088e 0x1fb422b8b6503d5)) (q (w 0x2f6a084c51d129a 0x16dc16a8133026a 0x12940778c07011e 0x3be28e8a5709ea) (w 0x115c277812b10b9 0x39c060810f01de 0x2fc1da83c50212 0x1c1422385550eaa)))) (q (q (q (w 0x21941958713005a 0x1542a9801b0612 0x27205fc51d14ae 0xcac1df80bf0782) (w 0x111c382830910ca 0x295c00d80550aa6 0x149c45740558a3a 0x21c082409d8056)) (q (w 0x2cb4074824d031e 0x15c416a82250492 0x173416e818b069e 0x1bd437c86d50ba2) (w 0x21e327802b0de2 0x15ac28e83250199 0x21c41c40bf8202 0x2a545798b0114e2))) (q (q (w 0x1f4c3e487cb0526 0x30c2cf86151406 0x1a401182630b2e 0x147457b80630712) (w 0x5c2b5809d0dea 0x5e25781890bce 0x50c020c5270081 0x28c05f8189002e)) (q (w 0x2b2c26884ad0202 0x2aac05e8a570762 0x156402a84af149e 0x13c41da801b0892) (w 0x14740518b4d0a3a 0x32840d6401780aa 0x25c04c85970832 0x622031c3a5075e))))))) (q (q (q (q (q (q (w 0x18c0a180cb0082 0x117c43c84d5076a 0x12b4051801708de 0x295c1d88acb09a2) (w 0x2aac00d80bd0a3a 0x154257856b149e 0x28d200bc055097a 0x10600d851d00ca)) (q (w 0x10400b83f504a1 0x2aac05e8a570762 0x5e28e801b00aa 0x15400b84bd0aa5) (w 0x17404d40178a3a 0x2adc2bb894d099a 0xea020c4ad0986 0xee37c84f10816))) (q (q (w 0x295c20e84290082 0x6c00b84310a3a 0x25142d081c680ab 0x252c4a6803d128e) (w 0x112c5258949129e 0x17402a8063887e 0x107428e8a570ad6 0x15600d80170862)) (q (w 0x133422585771495 0x21e21484310efa 0x10402a85c1044d 0x21c20e84310852) (w 0x6c28e8a57002e 0x17403180f680ab 0x21c2b580550e16 0x107428e8a570082)))) (q (q (q (w 0x6c00b84290862 0x292c225803a8083 0x1043828a5f0156 0x6c00b851d14ae) (w 0xee2938cc4802f 0xe32020c28f0059 0x2ba40e886170316 0x1be43ee87db0e8a)) (q (w 0x12f4655801a80ab 0x7f42ae4017802e 0x76c314401b805a 0x30a41ac866107da) (w 0x148c45840638cd2 0x53403e40878056 0x1b542e6803f0ae6 0x8b411485850b16))) (q (q (w 0xdbc2f2814b0b9e 0x108450785611886 0x2c0453880630272 0x1f843f1897f15e6) (w 0x130422182930d26 0x111c25684c50976 0x1bc437a851d0e1e 0x55425b8ab50056)) (q (w 0x5ac563864f010e 0xfe2b580170506 0x12dc28e80390471 0x4e42b082190c9e) (w 0x136c119403982d6 0x52c5e583e70732 0x1f844bf8af312f6 0xa3c17582ed0d22))))) (q (q (q (q (w 0x87c01684690daa 0x12b42a9871301b6 0x4e42d085610072 0xfc10c805d0bce) (w 0x2ad437886f50a3a 0x2b1c3278087096e 0x15ac00b828302d6 0x161c1358c428073)) (q (w 0x1f344bf8b01130e 0x16842b086130f92 0x86402e85e70272 0x15ac01c841d0862) (w 0x12dc55a86f50506 0x5ac563864f010e 0xf1c55b4039802e 0x17c455b403f86a6))) (q (q (w 0x19a45a88a0f06a2 0x1c3c22384c1007e 0xfc432832a80c7 0x174334835707aa) (w 0x2644408407d8a3a 0x178c01681a50086 0x1e7c0f68a9f0e26 0x25fc55b8ac9029a)) (q (w 0xa4c06e836f0ed2 0x67c20887eb0fc2 0x12ec01f899b0886 0x1bd428e84ad098a) (w 0x12dc0438155156a 0xb9407a825a8087 0xcbc0f4879f05ba 0x1fac3b4833307de)))) (q (q (q (w 0x1c4c016828f0d22 0xefc2d080430aa6 0x18c10c807d0272 0x2ad437a86f90a3a) (w 0x193c0438155096e 0x56401c816b158e 0x67c06e4043802e 0x2ad425d803f156e)) (q (w 0x18fa04cc155096e 0x13242cd84430b3e 0x55437a820b1676 0x12dc5928385010e) (w 0x147404c8ab501ae 0x1e7c0e780548137 0x1f8404d83d51776 0x157c21f86331602))) (q (q (w 0x147402e838503e2 0x5ac55a86f10dea 0x26410c84b7158e 0x1fc2214055802e) (w 0x1fe0438293051e 0x7940a2839d04b5 0x176c20685dd034a 0x17940f481cf0f3e)) (q (w 0x2a5457486130c32 0x1fc34887eb0fd2 0x21c37a851d0aae 0x4e42d083bf0132) (w 0x1074219842900aa 0x5ac0ac864f0072 0x10c2188219158e 0x186204dc017096e)))))) (q (q (q (q (q (w 0x1a443f48ae904f2 0x26c389802d051e 0x86402a81390b42 0x107421884330852) (w 0x2b1c32780390086 0x21c0b584b70dea 0xe6239801702b2 0xe2021c00901b9)) (q (w 0x5e00b84b71952 0x9c40c680a910e9 0x19343238225012a 0x1efc54a89870d26) (w 0x1bd437c851d0f8a 0x13142298293095a 0xfd40b84039806e 0x13c1da80391796))) (q (q (w 0x5c22a84f509e2 0x2ec0c640398a3a 0xe40ae80e3094a 0xd9c510855f0ffe) (w 0xb3c48f81ab1782 0x115427a84f1009e 0x3ba01cc51d002e 0x154c2aa80e3021e)) (q (w 0x23cc01c807702ba 0x115427a84f1009e 0x3da01cc51d002e 0x13c401c802700ee) (w 0x5c52b845511e6 0x45c21240398a3a 0x274149828f005a 0x30c18980ac80ab)))) (q (q (q (w 0x40203bc18900aa 0x29441848bc91842 0x1d342e640958a3a 0x164c0a2855f04e6) (w 0x1be41d783a5062e 0x132a04dc6f10dea 0x9a01cc4d30072 0x1154261875501ee)) (q (w 0x1c2c030851d14ae 0x132013c0170072 0x23cc3be849b156e 0x147400b8a5708aa) (w 0x121c04a4039804e 0x294455580650efa 0x147452b80270072 0x2a45ec4027802e))) (q (q (w 0x8c093827308b2 0x1a542cf859b028a 0x1f143df8a95130e 0x8e1c286f50df2) (w 0x2f2a01cc0270495 0xed41e4855f0046 0x19a41c283590622 0x8e55b84bb095a)) (q (w 0x104402580690029 0x124c248803300be 0x28840f981fd08b2 0x8c09c87ff140a) (w 0x1c4c0ac8219005a 0xa4c01c87050e1e 0x131425d84c10886 0x55425b851d095a))))) (q (q (q (q (w 0xa0c00b8043010e 0x9c55a8755158e 0x19841e4832a802b 0xd7c32540238cd2) (w 0x1e7c40a820b08b2 0x8c09c87ff02ca 0x1fc4328159005a 0x155438287130432)) (q (w 0x2b1c00a8553088e 0x12dc015851d0eaa 0xa0c00b8ab50086 0x8946634015804e) (w 0x1bd437c82710d22 0xb438985568067 0xcc01cc28f00fe 0x1f4c3e68a95130e))) (q (q (w 0x179c56385a10c26 0x56409c87ff0392 0x113418e80a903e2 0x292c0528219156e) (w 0x1074218842d0852 0x12dc28e8283002a 0x2ad4021808702aa 0x288200ac017004e)) (q (w 0x25fc1db855f1952 0xdbc2498b430fc2 0x19a420882930272 0x131425d803f0886) (w 0x5c043851d095a 0x540318219158e 0x2ad425b81550eaa 0xf541954033804e)))) (q (q (q (w 0x192a01fc8650cd2 0x82c60382b50342 0x2a41d4879f00ce 0x219404386f5094a) (w 0x4e42d0855500fe 0x10c00b8033007e 0x1d540318219158e 0xdbc20b8ab502aa)) (q (w 0x12dc28e80150822 0x1794189404d804e 0xe3c40a85df0f3e 0xac02684590416) (w 0x21940aa80630432 0x1d54563855500fe 0x4e42a98713005a 0x5c00a8033007e))) (q (q (w 0x147455a84b70086 0x2f0c3cf404d804e 0xdbc20785d90752 0xd7c05484a10c96) (w 0xf1c10581eb08b2 0x4e42d0804d07aa 0x1554432807f007e 0x2b1c10c80330aa6)) (q (w 0xac28e875500c6 0x2ad4021808702aa 0x9c25b8015002e 0x21c28e80388067) (w 0x11340f881c9158e 0x292c00a84290132 0x10b455a81550086 0x5c25b80330862))))))))) (q (q (q (q (q (q (q (w 0x10cc0de4039804e 0x13601384b70066 0x13454f87130035 0x72456385a10072) (w 0x26422681f10272 0x10b42148a4b0432 0x54019841d0862 0x2ad425b81550086)) (q (w 0x5637c8017004e 0x16c42f381cd09e5 0x1aac0b8843f0c9a 0x247c2da84c70d4e) (w 0x13ec28e855b0166 0xa240d582c5002a 0x1c4c020891e802f 0xdc00b801b8e16))) (q (q (w 0x9cc0358690802f 0x1fec3fb8a95130e 0x5c425486e10152 0x1be428e81cb0702) (w 0xdc00a84fb0dea 0x9e0d5864f059e 0x142c28e89b110c5 0x142400784dd156e)) (q (w 0x167c4314033802a 0x30b458087e10d22 0x36c0b88033087e 0x193c28484fb0dea) (w 0x13cc00a850b0356 0xdb42858027059e 0x3c26e8ab70a0e 0xd32019c0150a12)))) (q (q (q (w 0x31ec171822d160a 0x193435380d30576 0x13ac0548561039a 0x179c279843f08ae) (w 0x5c42d889b10e36 0xcc48f85b51732 0x1bc437a851d0ab6 0xdc16284fb0056)) (q (w 0xb3c00b856b0356 0x137455b850706da 0x542858509001e 0x9c06d84f28067) (w 0x1c2c387891f02e2 0x15ac16780170066 0x142c0d582c509f6 0x1424007836d156e))) (q (q (w 0x5e26e80150a0e 0x13a42d883bf09c1 0x247c2da84c70d56 0x142c28e855b0166) (w 0x1424007836d156e 0x5c26e80150a0e 0x6e01b801b0512 0x1fc41718b1f14e9)) (q (w 0x1e945808225045a 0x2a4270855f0c66 0x12a421f84e909d6 0x1bc437a851d0942) (w 0x137455b803709f6 0x6ac3278509001e 0x1f9a019c0150a16 0xd341d482e3173e))))) (q (q (q (q (w 0x8446038a950152 0x13a427683d70fd6 0xefc2d084e10d22 0xdbc1c0838309e6) (w 0x247c0b8864f0066 0x6c601870b0e1e 0x3c0d5836d002e 0x147426e82c5006e)) (q (w 0x142428586f50df2 0x1fca00bc0150a0e 0x150c2608ab706a2 0x6e12a85070a12) (w 0x95400d80d70381 0xce28385090a3a 0x2400980c71521 0xfc2b54009956e))) (q (q (w 0x2512009c0d700ba 0x159201cc94703ba 0x4a201fc36d1666 0xdec1df836d099a) (w 0x150406b84270026 0x13ec28e870b0e1e 0x4e28385090a16 0x17433483d10ad5)) (q (w 0x147409480088083 0x142428584fb0056 0x133426284c3002a 0x130c00d8041077e) (w 0x5c00985090a16 0xe142134009802a 0x25242e080388037 0x6c1df84cd007e)))) (q (q (q (w 0x13ec37c803301ae 0x2428385090a16 0x147400a80170026 0x9c45f286908013) (w 0x1ee44bf8a950fc2 0xa3c2d0855f0b0a 0x247c5108171005a 0x1e4385870f0e26)) (q (w 0x25b41b7838109e6 0xdc0078ab706da 0x141c28586f50df2 0x142428e82110152) (w 0x2422a88f3002a 0x2adc521836c8027 0x35a00bc45511e6 0x4c00b808d0986))) (q (q (w 0x1424285851d0012 0xb2004c0150a0e 0xa4c147842b01f2 0x151429f85470512) (w 0x141c284836d075a 0xb142b580268027 0x5142af8b0e802f 0x1be400b859b09c2)) (q (w 0xdc00a86f10dea 0x193c28e84a1087e 0xb3a00bc2c50356 0x13cc1df80db09c2) (w 0x247c2748013002e 0x27f41b284a10152 0x151429f84fb0a3a 0x142c0d58037058a)))))) (q (q (q (q (q (w 0xe8c1d580a102e2 0x141c284800f06da 0x3e00484dd002a 0x30cc26681dd08f1) (w 0x4ec09f89490b82 0x35c51b81410aee 0x142428584fb0a3a 0x3c21885450a7e)) (q (w 0xdb2007c009002a 0x115428280d711e6 0x1474004853f001e 0x2600a85070a12) (w 0x179c18b82ab0311 0x29c413986d3028a 0x1a4c3f587e3152a 0x2dc5b38293095e))) (q (q (w 0x150c26883a50856 0x1bc437a86f9095a 0x293c04e84fb0056 0xdb45288a370a16) (w 0x5428385091556 0x213a007c009157a 0x2400a850d0a4e 0xb4389855a8027)) (q (w 0x27428e828f00aa 0x2af400a8aab146e 0x1a6a00bc00914a2 0x1a4425787e30bce) (w 0x50c1df85a1144e 0x294427d86f10dea 0x54285803b149e 0x2c6a00dc0090312)))) (q (q (q (w 0x12bc2c985e70b3e 0x6c1be8b670ad6 0x3c1fa8189002e 0x13ec37886f50076) (w 0x294451b850b149e 0x141c2848aab06da 0x6e0048abd002a 0x2400d84731595)) (q (w 0x5c268842a8037 0x2af400a85090526 0x5e004809d1556 0xe945b389f30195) (w 0x10441da809a804f 0x1912019c3a50a3a 0x50c3ff8b430e96 0x9c0c485e70066))) (q (q (w 0x2dc5b3864d095e 0x150426883a5001e 0x1bd437c851d095a 0x142c527809d0056) (w 0x2aac1b68a51146e 0x2af400a85070a12 0x2456580170036 0xbbc03a802c801f)) (q (w 0x13a4510855f1616 0x14741be8411076a 0xdb45288a3709f6 0x2af428385091556) (w 0x6242f3801b0026 0x142c0048a4f07ea 0x1dc38c4027802a 0x25fc00c87c90ab6))))) (q (q (q (q (w 0xea456483e30906 0x4040378263029a 0x1bd428e836f06fe 0xdb45288a37013a) (w 0x5428385091556 0x168400b801b157a 0x6600481890286 0x2884274845b0822)) (q (w 0x12bc2f380270ffe 0x142c52785070a3a 0x2af400a8aab146e 0x3c565801b14a2) (w 0x9e00483f50312 0x641d08aad01a9 0x2452784fb0a3a 0x6c00980150a16))) (q (q (w 0x116c59c81028027 0x17942ef838f0202 0x1f84348864d0026 0x16843d8897f14e2) (w 0x157c1b78143076e 0x13345b3819f09fe 0xfd40c4802707a2 0x142c37a851d001e)) (q (w 0x2aac51b85070a12 0x6c5288abd002a 0x11cc0048acb002e 0x19a41f586608013) (w 0x1474387843104da 0x55425b8ab5002a 0x36c09c400f8012 0x15ac007821900ba)))) (q (q (q (w 0x5ac56384fb0506 0x12dc06c8a3f02b2 0x540aa8043156a 0x19a450740138012) (w 0x138200bc3eb07e6 0x5540218a3f07d6 0x96a00cc009002a 0x1e7c54a8b9f069a)) (q (w 0x23c34883a90fd6 0xb41058c07051e 0xdbc601871314d2 0x12cc10884a10152) (w 0x641b68ab708e2 0x1f409c83bf0b42 0x193c04386f50a3a 0x5540218a3f02b2))) (q (q (w 0xfd410c8ac7002a 0x2ad425b80d90026 0x37a00cc00902d6 0xa3c215802d0306) (w 0x5428e82890526 0xd3200dc009010e 0x96c00d8691133e 0x4e41df89030b42)) (q (w 0x12840f880a90816 0x12cc238847d0f32 0x14fc2a284331496 0x86400c84290a8e) (w 0x564327801307ea 0x1bd428e80d9147e 0x55425b8ab5002a 0x5ac5638043010e))))))) (q (q (q (q (q (q (w 0x145456040138012 0x5428e800f147e 0x10c0aa84b7156a 0x1ffc510400f8012) (w 0x2a0c3fa86690926 0x11dc2a18541156e 0x28fc55a8013096e 0x2400a81550086)) (q (w 0x1bc437a8b1a8033 0x542a486fe804f 0x89407e40338a3a 0x2054326879f0c8a) (w 0x1164147820b004e 0x1c4c4048a21005a 0x1ffc2d080330ab6 0x6443280230272))) (q (q (w 0x147451f81590bce 0x12dc00a84fb0056 0x2b1c021808702aa 0x8641418ab50026) (w 0x14745768009001e 0x3e00484b7156a 0x8943e9801b1009 0x1ffc2d086490c26)) (q (w 0x5640f885e70272 0x113423e847b0152 0x29425987850432 0x10c4219842d1496) (w 0x10a42a3853f0a8a 0x1474141800f083a 0x12dc00a86f50df2 0x2b1c021808702aa)))) (q (q (q (w 0x3e0048ab50026 0x138200cc14d0f3d 0x6e4048a21163a 0x1c3c00b8ab701f5) (w 0xa4c1a483b68047 0x2643fa842b06de 0x542568541098a 0x3c5638087156a)) (q (w 0x161a013c009096e 0x1be40a681f30292 0xde14785a10dea 0xdbc3268985076d) (w 0x11641af84a10c8e 0xdc3cf88150416 0x156c389802d051e 0x4e42d0802710ca))) (q (q (w 0x86400d855f0ad2 0x28fc0ac80330046 0x5401586f50a3a 0x2b1c021808702aa) (w 0x12dc0078013156a 0x219408840238012 0x13041bd8b5d0aca 0x4c0aa851d0046)) (q (w 0x8e00484b7156a 0x177c13a81a70031 0x2fc43dc85e5152a 0x89460385a1076e) (w 0x191c09c836f0816 0x2a42af85690942 0x86400d844d08f6 0x292c05284b30f0a))))) (q (q (q (q (w 0x151c29f8431085a 0x3c011841d0852 0x1be428e8ac70026 0x12dc55a80150dea) (w 0x24021808702aa 0x12a2004c51d1826 0x2f4a007c0250042 0x2f4a009c5e704ae)) (q (w 0x312200acb61145a 0xef45e540198012 0x8e004810a8037 0x204c1de84230809) (w 0x240be88e911d6 0x1e745a7801a804f 0xae17b80d08037 0x125a016c0091399))) (q (q (w 0x101a019c2f90c76 0x2408340378012 0xee00484e48073 0x139a01fc009091d) (w 0x2420440418012 0x136004899c8087 0x2c202ac00915b9 0x24281405d8012)) (q (w 0x186004821a80bf 0xa02004c0090805 0x18e0ba80310882 0x18c0a98aeb0509) (w 0x86010827c80c7 0x10a032c29d1501 0x2bc01c4069943e 0x1a6034879c80d7)))) (q (q (q (w 0x15aa01ac3930069 0xc40c0815b037e 0x58460a8287091a 0x1d637b8a4880df) (w 0x76203bc4fb16c1 0x1c1c5af4079847e 0x1bf415386a880fb 0x1bcc034800880ff)) (q (w 0xdcc2e283bd07f6 0x1ac416400989ae 0x319c1ff4069816a 0x57c09382530546) (w 0x54c18d88c311ba 0x1292043c9df1586 0x49c04380970a5a 0x277c46e8ac302be))) (q (q (w 0x129404b82d6810f 0x21c15f825d0a5a 0x2d411f8153095a 0x2b0c0af812704a6) (w 0xc6c46189df11ba 0xc6c58b88c2811b 0x25463382da812b 0x49c129823f02a6)) (q (w 0x277c46e8ac302be 0x21a04ac31b1186 0x94c05a848d0986 0x2374093831b1186) (w 0x21e56189df02be 0x5c107811b10f9 0x130455b84bb1496 0x129429688dd11ca)))))) (q (q (q (q (q (w 0xf8c2d0866511d6 0x31b460684ab06de 0x58447381450a5a 0x2d414480e1011a) (w 0xa8c4778095012e 0x94c0a9808718c2 0x2374561815f024e 0x5e18d88c313be)) (q (w 0x7142fe89d5077d 0x69454980630bc6 0x23941da83bd11d2 0x21e054803880c7) (w 0x23611f808f05b5 0x2561b78abb0561 0xde3c88a1f006d 0x26611f808d0501))) (q (q (w 0x11143bf8aa30081 0x88403188ed0086 0x4340b0827b0482 0xc6c46186f300ca) (w 0x14bc03889df1586 0x14ac471852d11c2 0x10c04381ae8087 0x239457289d11462)) (q (w 0x277c561831b1186 0x23a41de83ce80c7 0x211c47881a50a02 0x32417d82fd011a) (w 0xa042d9822102e6 0xc6c4618235059a 0x1c429689df1586 0x19629588e30a5e)))) (q (q (q (w 0x28c2021c04318c1 0x319c04c8043052e 0xc6c461806300ca 0x2382021c9df1586) (w 0x10c031c52d00d2 0x108c01b803e8087 0x2544758813088a 0x82410380a911da)) (q (w 0x53c1428981030a 0x238c021815300c6 0x14b4295807111c2 0xc6c46186f711ba) (w 0x27a01bc9df1586 0x10e4ef8ac302a6 0x3182031c2fd0479 0x230c0dc80e50646))) (q (q (w 0x18c16a40658636 0x1482031c31b1186 0x99c470401b8036 0x10204ac43f088a) (w 0xef404a86390b1a 0x238c2f188e90ac2 0x1bdc37980ed009e 0xefc47383fb006e)) (q (w 0x21c1408225182a 0xc6c46181a311da 0x148204cc9df1586 0x1bdc37980950962) (w 0x239c2b083fb006e 0x2564ef8ac3182a 0x23ac04dcbf511dd 0x13dc27d8b6114ea))))) (q (q (q (q (w 0x23a416e88f1006e 0x301401881c5140e 0xa0400188dd086e 0x6740d181b311da) (w 0x230c02188e513be 0x23aa04ecac30636 0xed40258bcb176a 0x2c045a787f1013a)) (q (w 0x23a42b088f10fb6 0x301401881c5140e 0xa0400188dd086e 0x23940ce81a30366) (w 0x239c18d88c30086 0x23b44ef8ac3182a 0x99c1c88b52813b 0x238c04e8639087e))) (q (q (w 0x281c4748561012a 0x23c44238c05038a 0x2640ce81b3086e 0xdc37b86f311ba) (w 0x239c005800307f6 0xa040188225182a 0x2b0c0d188ed010e 0x230c02188e513be)) (q (w 0x21c14040958636 0xc6c46180950482 0x10043ff409593be 0x5845c6808f176e) (w 0x2660fc89811462 0x28c2004c4450011 0xc6c4618253018a 0x2600488e0813b)))) (w 0x28c204fc28513bd 0x25404f815f15c6 0x277c561831b1186 0x95810e))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1338782651207984607975840436797446),(3,76171513983568989845381297),(4,4340911058917108437823430356107327),(6,1026919682631073931),(7,999917878961627271),(8,5192923331156962338160412930269344),(9,309521886338996905603165282383),(10,37783101309053563839307836),(11,64986847106194233012781119),(12,47),(13,37783101309056862374191133),(14,16174817343),(15,9482711950603415052427),(16,824254950485975175),(17,62),(19,39881586432807230450748808650998276138),(20,828762948562706567),(21,1153027620029792413),(22,65),(23,9298028310694450356287),(24,8412557571359201657000),(25,76472601740338977031028882),(26,315820256189040086022676158314906763001990),(27,122608431923263),(28,22),(29,1558312547454246986),(30,1135043461781430389),(31,12618104419007622332438),(32,1558312547387064394),(33,105565465681983),(34,112163609231406),(36,96768768655499),(38,227057339383870),(40,4908892835657731628581331590660230),(41,124806650757288),(42,228706606825534),(43,1558314196654506013),(44,1491007),(45,9445602263284059594925),(46,126039482614154373628649532),(47,36876591209097153613217830),(48,869298643609649198),(49,76471642442083803203108927),(50,3894675783758970793105603238035519),(52,864792839119700031),(53,712729),(55,41210976784453689770216333021700882582),(56,14965915711),(58,4390617854308199555110),(59,14020520860263969022012),(60,6936818045461833425043),(61,77378373740822466848481447),(62,1139544860908855483),(63,1004408832393666713),(66,8966135553199758000274),(67,151),(68,76472970648195005167239307),(69,9445602263833815408809),(70,842273747041968275),(72,103366643605651),(74,864792288827015231),(76,4929100959186512792102731569512512),(77,1085489568872857664),(78,532372252121281081286322552895),(83,963876435680215103),(90,12416393279),(92,7158165463548002771082),(103,37783396492986990186438681),(120,119857237680263),(121,102816485187731),(127,133605830647955),(134,842270998598623371),(146,129206173704365),(147,873790146729820294),(149,873796743799586950),(152,1094477526070509718),(163,8523269561548874842287),(171,916112505662629223798567223346),(177,8929075414271926919334),(180,27808651527896491276943423),(182,13872496542762007986201),(183,846779546028187787),(189,37783101309053563100954672),(190,1080969473349263407),(191,9445602261084834889885),(195,130304678666394),(200,2475664504402597011011734032930053148352315430),(202,68915671633582329186009230),(203,932341341542989959),(206,76472970648196653763477643),(212,68916815309192502525001883),(217,68915671624569631903293594),(218,1139541010403442861),(223,8670811988390934077609),(234,1360178900847943722),(239,1139539910891774106),(240,3793268689012395841456770915827846),(247,8412544060560386654376),(251,68916815340722098231640220),(253,601704753445917053985316331666),(255,1099011913835569335),(256,5192920855276920660908350777950376),(257,601704753445912548736354107530),(262,76473708734137883092770989),(265,103367622207080622914215958),(267,9335047916671852494986),(272,8486466157489234174016),(277,810742502202245148),(279,8486339991271142645818),(280,1080962878159519856),(283,828762948898177171),(285,1058470169930997930),(290,986391134678106251),(291,1558304301049856011),(295,4624854911611423452702424729747624),(308,9335056910128956833945),(311,76473413397076021429518480),(328,581897712522198556958854021276),(332,71032435610616092207415434),(343,102816283992218),(345,309521584070549423609587662877),(347,828762948696760467),(348,981883686357368922),(350,9445602256686251507869),(353,601708681643106455508897849408),(355,1117012568717582426),(357,7158165463547868733609),(358,1040432681274720431),(368,1121502422705299616),(372,8043618171438351753274),(386,1139516820879220896),(404,1026919683100868776),(413,106114684625049),(433,4908912643605202254936924618899590),(440,76471679376112044857458838),(442,3514715),(461,9187347846252058771629),(476,76171182131344990706983051),(479,16242229475),(492,981897982156300426),(493,626455695217627941818929987648),(498,9482711935208104616075),(539,58639839069354977142194310),(541,633900564749477784462659281063),(544,102816753819818),(558,1117027414004367540),(565,1099011914909311159),(572,1053941280395296874),(575,824254950418882710),(578,139104060407996),(580,846779546028318867),(582,1116998273120706712),(625,963872585039691799),(693,16242262243),(734,1117024664621465768),(745,109412288162616967747461162),(808,999917328870269063),(811,1139547611231781052),(846,9482747978299311702166),(930,3547439),(965,1139531664957218976),(983,16980517086),(1004,3449203),(1011,113261375111214),(1023,15705358563),(1027,1855518784765755440),(1068,1139516821147680944),(1089,9298028306845622304814),(1106,12483739711),(1216,1094477526137757862),(1222,1121502422705299632),(1250,9445872505652396908717),(1253,1058448728514674830),(1255,1094477526137757846),(1258,1094478076094898346),(1262,9445854489604351516841),(1263,12886392895),(1264,14295613486),(1304,864771402066083904),(1305,837768498281513018),(1328,3449175),(1330,3088727),(1334,9445872482559632711840),(1340,140754468774076),(1342,12215238719),(1347,9445602263284059619501),(1358,1094504467595583658),(1359,2097359),(1361,3416411),(1368,12483674175),(1373,1044962120432017583),(1375,1040432130981970062),(1377,12886327359),(1384,932347939015483531),(1388,869295345141883022),(1392,140754200338616),(1399,129206173802669),(1401,3383659),(1408,3383667),(1419,102816753819802),(1440,129207784038539),(1446,8191345281055680061587),(1447,3481963),(1449,103915594293390),(1469,1094477526070542490),(1472,999913480378343563),(1487,1058448728716075162),(1498,1085463729074946190),(1525,103366643761299),(1531,1818817),(1538,9298023808193931911324),(1539,873796744135131270),(1546,1040432681274695830),(1583,77380587624863328548389044),(1584,864790096045736000),(1586,842269349196808334),(1587,58035339234529919429312576),(1588,833262149740863630),(1606,9445602261084432310432),(1607,7489792475124877279295),(1626,7121276478999942758446),(1629,9150666051479267508390),(1632,9298240006267967209642),(1638,981870491076845706)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s1315411 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x65c0cc803104fd 0x237c02188e502be 0x230c56189df012a 0x75c11b409f8636) (w 0x230c5618c6713be 0x802050c0430636 0xdc04d86810e1e 0xc6c46181990086)) (q (w 0x23744ef8ac3028e 0x2d3416e80768137 0xddc000405180a2 0x1114123803f0c72) (w 0xdd43f8805111c6 0x1f0c5798a610fb2 0x23ac2f385cf0f7e 0x51c47385610136))) (q (q (w 0x62c633824d0142 0x1bcc46d885f11ba 0xdc18f89df0dee 0x20c47488e111da) (w 0x230c1ed88f11462 0x23456180430636 0x28c4603808f0126 0x26405488dd013e)) (q (w 0x27418d88c31586 0x84518400193be 0x230c00081a5011a 0x64ef8ac30636) (w 0x7e1dc801f0dfd 0x1074475850102f5 0x2e0416e83e511c6 0xb6c16a86ff01da)))) (q (q (q (w 0x2b440f481a3006e 0xc6c46188df1586 0x23c4423801f11d2 0x79c13d806300ca) (w 0x230c00081a300ce 0xdc4ef8ac30636 0x604a88df0086 0x23c200fc0370dfd)) (q (w 0x23a42b081910e0a 0x319447585dd009e 0xefc0188bb50386 0x7c4e7828111da) (w 0x19c0f481e7028a 0x1bdc47281a315a2 0x10c01b831b1186 0x3054473809511be))) (q (q (w 0x7e4ef8ac30002 0xa040af823f024d 0x2374000801f050a 0x277c561831b1186) (w 0x23c406788e28003 0x3cc38280eb108e 0xc6c46186ff162e 0x23bc05a882d006e)) (q (w 0x23b400089df0546 0x319c3ff826108d6 0x418d88c3034a 0x277c561816102a6) (w 0x1a0422082be803f 0x405a831b1186 0x10e17f80788043 0xfc3858a9f0441))))) (q (q (q (q (w 0x1bdc02b879b14c2 0x2d441688e1015e 0x1a5c37f40518002 0x14422288ed03fe) (w 0xb6c075809711c6 0xa8c6308043108e 0x18c478802111de 0x5c09388e1003e)) (q (w 0xa1c0af816102a6 0x2b0c18d88c311ba 0x5e000803713be 0x2aea00fc0690001) (w 0x1bfc0ca869d004a 0x29940b6402180de 0x23ac3d788f0804b 0x1a5434985a10c9e))) (q (q (w 0x414480370dee 0x8d413b81948087 0x2b0c4ef8001002e 0x146472831b1186) (w 0x401b869f0dfd 0x2c040ab88e880af 0x10c0c087e1037e 0x10fc02b88ef057e)) (q (w 0x1440078651095a 0x84473801f11c2 0x8fc13b812b11da 0x5c1128241046a) (w 0x1bdc37988dd11ca 0x277c561831b1186 0x3e00080b5006e 0x10dc285850d0619)))) (q (q (q (w 0x2200bc4f7162e 0x239c00b88e306c6 0x230c46e88e500de 0xc01b89df0636) (w 0x237c02580470016 0x12340078ac300ce 0x264768001016a 0x1bc47483bf1681)) (q (w 0x3c05a88e50012 0x230c4ef80011586 0x301402440098636 0xb6c21b81b304ee) (w 0xab40ce800311ba 0x2b0c0d18b7b0012 0x11c47289df0002 0xe18d88c3001e))) (q (q (w 0x158400d819111bd 0x275416988ed009e 0x1bdc5da8b5311d6 0x51455f88e7006e) (w 0x19442381e303d2 0x79c13b806311e2 0x40018c6913be 0xc6c461800f0346)) (q (w 0x110400640099586 0x31a447288e30012 0x3c0d180010006 0x914561831b1186) (w 0x44ef81e704ee 0xc6c461800f0346 0x3182004c0031586 0x272c2208277021a)))))) (q (q (q (q (q (w 0xc634800911d2 0xc6c461800f0346 0x21c00089df1586 0x84c32780248003) (w 0x261f583d88007 0x2006c04d100d 0x3e0118001862a 0xd1200bc0710045)) (q (w 0x2200dc6fd0232 0x4944e281df009e 0x85400d40098dfa 0x7e17a800e8037) (w 0x8612082b70405 0x409881d51135 0x6640088ccd0ba6 0xb5429c85190316))) (q (q (w 0x2240da84850cae 0x5c29586fd0602 0x1d1412082af027e 0x963ce8b4f0f42) (w 0x174c0c5801f05a9 0x1e745a7802512be 0x7e2af8241002e 0x96000802f150d)) (q (w 0xb0a01bc6fd0046 0x14e401d8011005a 0x6d4242865709f6 0x1bf400f80370602) (w 0x7e3ff8241002e 0x447181f30019 0x66414480111126 0xb540108539058e)))) (q (q (q (w 0x2240da84850cae 0x1bf44a1893d0602 0xabc09f852d0a56 0x3fc042400d8482) (w 0x904157800d003e 0x17a006c52d0a56 0x1f9c0be802700ea 0x1cc15480810002)) (q (w 0x14e40c581b70376 0x2fac2448c5f0a6e 0x1bf418081b5090a 0x2c002852f002e) (w 0xa1c0a282810512 0x2002c2af011e 0x1045518055005e 0x25a41de8675088a))) (q (q (w 0xa04002893312be 0xabc00b852d011e 0x15437e80248003 0x19d422280411546) (w 0x24cc4af8969077a 0x1212002c0170a5a 0xc0404481b5042e 0x4fc2958001000a)) (q (w 0x224a000c2af001a 0xc0416a81990032 0x629580011286 0x1628c81130f15) (w 0x112005c2e10021 0x16f401a85ff0032 0x32ec29e853b0a5e 0xcfc13b856b0736))))) (q (q (q (q (w 0x3c408c852d0386 0x2c29c86eb030e 0x1fc002852b0dfa 0xcfc07881e10602) (w 0x14e437581c3030e 0x14ac37e80050016 0x61808001001a 0x20ac271800311ad)) (q (w 0xc6c14480b50552 0xc2c0898c8c8007 0x191a006c6fd03de 0x8ea008c26504b2) (w 0xa9400640178336 0x323a006c8cd1466 0xba454e88cf06e6 0x66c18381c515de))) (q (q (w 0x111446a8011001a 0x22945588071087e 0x14ac465852d1192 0x5a2008c31b11b2) (w 0xba454e83b5045e 0x66c18381c515de 0xfa00cc31b1196 0x2a402e83730f1a)) (q (w 0xb3414082e9119e 0x3414f82590606 0x2ac403886f70032 0x232c29688c9114a) (w 0xb7418d88d90a56 0x33c46b40118022 0x2e421d88451056 0x69c13282590606)))) (q (q (q (w 0xefc00b8cc1001a 0x2354001816302c2 0x2ac400e86fd0022 0x231429688c9114a) (w 0xc6c46c852b1196 0x32340bf8a328007 0x2342006c113057a 0x1c416e8003002a)) (q (w 0xba4465801d11a6 0x1bf455888a5001a 0xe295831b11b2 0xc03f84e30071) (w 0xe18d88a50a5a 0x9a423f8a6d1465 0x1bf405484e3022e 0x229400180390a5a))) (q (q (w 0x2e7a001c31b1562 0x323418283290352 0xbe453c8a6d0016 0x1bf4152808a801b) (w 0xa7c03d82368023 0x29e401881f70066 0x17dc000401585f2 0x14e43758015027a)) (q (w 0x1bcc29586fd001a 0xc17c8011003a 0x2c0bf8298801b 0x34089800502de) (w 0x14ac29786fd0022 0x29c00182f9003a 0xcfa002c0030a5a 0x1bf402d8011049e))))))) (q (q (q (q (w 0x7dc44182ca8017 0x16c00582f705e6 0x164017894f121a 0xc8429586fd000a) (w 0x6144ee40058006 0x9bc10e81fb08ba 0x14ec08c809100fa 0x21641a083710a72)) (q (w 0x14b429586fd196a 0xbe44f08a7d003a 0xc19080051146 0x834004898c801b) (w 0x3409e81370002 0x144518a7d05f2 0xc84379852b0a5e 0x209a000c003003a))) (q (q (w 0x16403f800580d6 0x26190852d1122 0x22844c082b3113d 0xb74361800702f2) (w 0x1e17b884100c2 0x184003833b0009 0x14ac44988910012 0x1b0c01783210a5a)) (q (w 0x1600080590006 0x2b640a9804900d9 0x14bc102801b0052 0x16400186c3005e) (w 0xaa003c0050002 0xc361802f0dfa 0x2a004c00100b2 0xf2005c14105e6)))) (q (q (w 0x15f4570801308d6 0x14c115850108f2 0x8c415c829103ee 0x16c00380090016) (w 0x1b0c02c802f000a 0x1c400e80030002 0x14ac29786fd0de6 0x78bf70046)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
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
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1963 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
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
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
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
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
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
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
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
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  intro h7 h13 h15 h16 h55 h64 h95 h112 h119 h123 h125 h143
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u13 := negOk (f:=f) (i:=13) (fun eq => h13 ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u143 := negOk (f:=f) (i:=143) (fun eq => h143 ((endpointIff z 14 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s1315411 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3882,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1211,Z1963,Z2800⟩,⟨⟨Z403,Z4014,Z403,Z403⟩,(R (R Z1390 u95 95) u123 123),Z2170,Z3071⟩,⟨⟨Z722,Z4092,Z722,Z722⟩,Z1535,Z2339,(R u127 Z3291 127)⟩,⟨(R u82 Z1007 82),Z1780,Z2597,Z3683⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3916,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1233,Z2017,Z2903⟩,⟨⟨Z472,Z4032,Z472,Z472⟩,Z1423,(R Z2217 u123 123),Z3117⟩,⟨⟨(R u18 (R u1 Z836 1) 18),Z4113,(R u18 (R u1 Z836 1) 18),(R u18 (R u1 Z836 1) 18)⟩,(R u63 (R u15 Z1573 15) 63),(R u63 Z2396 63),Z3333⟩,⟨Z1059,(R u34 Z1813 34),Z2652,Z3741⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3943,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1274,Z2065,Z2958⟩,⟨⟨Z548,Z4049,Z548,Z548⟩,Z1447,(R u112 Z2254 112),(R u63 Z3140 63)⟩,⟨⟨(R u82 Z914 82),Z4131,(R u82 Z914 82),(R u82 Z914 82)⟩,(R Z1655 u95 95),(R u112 Z2473 112),Z3540⟩,⟨(R u82 Z1114 82),Z1872,Z2697,Z3806⟩⟩,⟨⟨⟨Z332,Z3988,Z332,Z332⟩,(R u82 Z1329 82),Z2115,Z3003⟩,⟨⟨Z650,Z4068,Z650,Z650⟩,Z1502,Z2297,Z3221⟩,⟨⟨Z961,Z4162,Z961,Z961⟩,(R u98 Z1735 98),Z2499,Z3614⟩,⟨(R (R Z1177 u95 95) u119 119),(R u34 Z1906 34),(R Z2751 u125 125),Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3886,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1215,(R (R Z1984 u7 7) u55 55),Z2805⟩,⟨⟨(R u1 Z426 1),Z4019,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1394,Z2193,Z3085⟩,⟨⟨(R (R (R u15 (R Z747 u13 13) 15) u16 16) u143 143),Z4099,(R (R (R u15 (R Z747 u13 13) 15) u16 16) u143 143),(R (R (R u15 (R Z747 u13 13) 15) u16 16) u143 143)⟩,Z1541,(R u112 Z2357 112),(R u127 Z3295 127)⟩,⟨Z1021,Z1791,(R Z2619 u55 55),Z3703⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3923,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1239,(R u112 Z2039 112),(R Z2909 u119 119)⟩,⟨⟨Z512,Z4036,Z512,Z512⟩,Z1427,(R Z2221 u123 123),(R Z3121 u123 123)⟩,⟨⟨(R u82 (R u65 Z862 65) 82),Z4118,(R u82 (R u65 Z862 65) 82),(R u82 (R u65 Z862 65) 82)⟩,Z1611,(R u63 (R u15 Z2402 15) 63),Z3439⟩,⟨Z1069,(R u98 Z1836 98),Z2665,Z3767⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3947,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1285,Z2086,(R Z2962 u123 123)⟩,⟨⟨(R Z560 u79 79),Z4054,(R Z560 u79 79),(R Z560 u79 79)⟩,(R Z1473 u13 13),Z2258,Z3186⟩,⟨⟨Z924,Z4146,Z924,Z924⟩,(R u34 (R u1 Z1663 1) 34),(R u112 Z2477 112),Z3559⟩,⟨Z1126,Z1882,Z2707,Z3826⟩⟩,⟨⟨⟨Z345,Z3994,Z345,Z345⟩,Z1341,(R u34 Z2128 34),Z3017⟩,⟨⟨Z654,Z4074,Z654,Z654⟩,Z1510,Z2307,(R Z3226 u125 125)⟩,⟨⟨Z966,Z4166,Z966,Z966⟩,(R u98 Z1740 98),Z2525,Z3619⟩,⟨Z1182,(R u98 Z1932 98),Z2762,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3902,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1222,(R Z2005 u119 119),Z2875⟩,⟨⟨(R u65 Z446 65),Z4023,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1403,Z2197,(R Z3093 u64 64)⟩,⟨⟨(R u112 Z818 112),Z4104,(R u112 Z818 112),(R u112 Z818 112)⟩,(R u63 Z1560 63),(R u112 Z2367 112),(R u127 Z3299 127)⟩,⟨Z1032,Z1796,Z2636,Z3721⟩⟩,⟨⟨⟨Z158,Z3928,Z158,Z158⟩,Z1259,(R u112 Z2045 112),Z2927⟩,⟨⟨Z522,Z4040,Z522,Z522⟩,Z1432,Z2231,(R u63 Z3126 63)⟩,⟨⟨(R u82 Z901 82),Z4122,(R u82 Z901 82),(R u82 Z901 82)⟩,(R (R Z1630 u16 16) u64 64),(R u127 Z2420 127),Z3496⟩,⟨Z1076,(R u98 Z1840 98),Z2681,Z3786⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3954,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u18 Z1299 18),Z2096,Z2972⟩,⟨⟨Z592,Z4060,Z592,Z592⟩,Z1490,(R u112 Z2267 112),Z3197⟩,⟨⟨Z940,Z4154,Z940,Z940⟩,(R u98 (R u65 Z1689 65) 98),(R u112 Z2481 112),Z3577⟩,⟨(R (R Z1153 u7 7) u55 55),Z1892,(R Z2724 u55 55),Z3830⟩⟩,⟨⟨⟨(R Z351 u79 79),Z3998,(R Z351 u79 79),(R Z351 u79 79)⟩,Z1364,(R u98 Z2148 98),(R u63 Z3025 63)⟩,⟨⟨(R Z666 u79 79),Z4078,(R Z666 u79 79),(R Z666 u79 79)⟩,Z1520,(R Z2323 u125 125),(R u63 Z3239 63)⟩,⟨(R u18 Z971 18),Z1752,(R u34 (R u18 Z2551 18) 34),Z3637⟩,⟨Z1190,(R u98 Z1943 98),Z2782,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3907,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1229,(R Z2009 u119 119),(R (R Z2884 u55 55) u64 64)⟩,⟨⟨(R u65 Z452 65),Z4028,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1412,Z2205,Z3111⟩,⟨⟨(R u112 Z823 112),Z4109,(R u112 Z823 112),(R u112 Z823 112)⟩,(R u63 Z1568 63),(R u112 Z2371 112),Z3325⟩,⟨Z1051,(R u34 Z1801 34),(R Z2644 u123 123),Z3735⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3937,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1265,(R u112 Z2054 112),Z2938⟩,⟨⟨Z541,Z4045,Z541,Z541⟩,Z1439,(R Z2245 u48 48),(R u63 Z3136 63)⟩,⟨⟨(R u82 Z907 82),Z4127,(R u82 Z907 82),(R u82 Z907 82)⟩,Z1646,(R u112 Z2465 112),Z3517⟩,⟨(R u82 Z1107 82),Z1855,Z2692,Z3792⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3983,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u82 Z1319 82),Z2106,Z2994⟩,⟨⟨Z614,Z4064,Z614,Z614⟩,(R (R Z1497 u95 95) u125 125),Z2277,(R Z3201 u64 64)⟩,⟨⟨Z951,Z4158,Z951,Z951⟩,(R u34 (R Z1729 u2 2) 34),(R u112 Z2485 112),Z3593⟩,⟨Z1158,Z1900,Z2745,Z3837⟩⟩,⟨⟨⟨Z388,Z4008,Z388,Z388⟩,Z1370,(R u98 Z2157 98),(R u63 Z3035 63)⟩,⟨⟨Z716,Z4083,Z716,Z716⟩,Z1530,(R Z2328 u125 125),(R u63 Z3246 63)⟩,⟨(R u82 Z997 82),Z1768,(R u98 (R u82 Z2583 82) 98),Z3661⟩,⟨Z1198,Z1955,Z2789,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3883,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1212,(R Z1979 u55 55),Z2801⟩,⟨⟨Z406,Z4016,Z406,Z406⟩,(R Z1391 u123 123),Z2177,Z3073⟩,⟨⟨Z723,Z4094,Z723,Z723⟩,Z1538,Z2348,(R u127 Z3292 127)⟩,⟨(R u82 Z1008 82),Z1781,Z2603,Z3684⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3917,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1234,Z2021,Z2905⟩,⟨⟨Z498,Z4033,Z498,Z498⟩,Z1424,Z2218,(R Z3118 u123 123)⟩,⟨⟨(R u18 (R u1 Z838 1) 18),Z4114,(R u18 (R u1 Z838 1) 18),(R u18 (R u1 Z838 1) 18)⟩,Z1606,(R u63 (R u15 Z2398 15) 63),Z3335⟩,⟨Z1063,(R u98 Z1826 98),Z2654,Z3756⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3944,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1277,Z2067,(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z554,Z4050,Z554,Z554⟩,Z1469,(R u112 Z2255 112),Z3177⟩,⟨⟨(R u82 (R Z916 u66 66) 82),Z4132,(R u82 (R Z916 u66 66) 82),(R u82 (R Z916 u66 66) 82)⟩,(R Z1656 u95 95),(R u112 Z2474 112),Z3542⟩,⟨(R u82 Z1115 82),Z1874,Z2699,Z3808⟩⟩,⟨⟨⟨Z333,Z3990,Z333,Z333⟩,(R u82 Z1331 82),Z2117,Z3007⟩,⟨⟨Z651,Z4069,Z651,Z651⟩,Z1503,(R Z2299 u13 13),Z3222⟩,⟨⟨Z962,Z4163,Z962,Z962⟩,(R u98 Z1736 98),Z2511,Z3615⟩,⟨(R (R Z1179 u95 95) u119 119),(R u34 Z1910 34),(R (R Z2752 u119 119) u125 125),Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3899,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1216,Z1985,Z2859⟩,⟨⟨(R u65 Z434 65),Z4020,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1395,Z2194,Z3086⟩,⟨⟨(R (R (R u15 (R (R Z748 u7 7) u13 13) 15) u16 16) u143 143),Z4100,(R (R (R u15 (R (R Z748 u7 7) u13 13) 15) u16 16) u143 143),(R (R (R u15 (R (R Z748 u7 7) u13 13) 15) u16 16) u143 143)⟩,Z1551,(R u112 Z2358 112),(R u127 (R u112 Z3296 112) 127)⟩,⟨Z1023,Z1792,(R Z2620 u55 55),Z3716⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3924,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1242,Z2041,(R Z2910 u119 119)⟩,⟨⟨(R u15 Z513 15),Z4037,(R u15 Z513 15),(R u15 Z513 15)⟩,Z1428,(R Z2222 u123 123),(R Z3122 u123 123)⟩,⟨⟨(R u82 (R u65 Z864 65) 82),Z4119,(R u82 (R u65 Z864 65) 82),(R u82 (R u65 Z864 65) 82)⟩,Z1617,(R u127 (R u112 Z2411 112) 127),Z3488⟩,⟨Z1070,(R u98 Z1837 98),Z2678,Z3773⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3948,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1286,Z2091,(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z565,Z4055,Z565,Z565⟩,Z1478,(R u112 Z2261 112),Z3194⟩,⟨⟨Z926,Z4148,Z926,Z926⟩,(R u34 (R u1 Z1666 1) 34),(R u112 Z2478 112),Z3572⟩,⟨Z1129,Z1886,Z2719,Z3827⟩⟩,⟨⟨⟨(R Z347 u79 79),Z3995,(R Z347 u79 79),(R Z347 u79 79)⟩,Z1343,(R u34 Z2131 34),(R u63 Z3019 63)⟩,⟨⟨Z663,Z4075,Z663,Z663⟩,Z1513,Z2309,(R Z3227 u125 125)⟩,⟨⟨Z967,Z4167,Z967,Z967⟩,(R u98 Z1742 98),Z2537,Z3620⟩,⟨Z1184,(R u98 Z1936 98),Z2767,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3903,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1223,Z2006,(R (R Z2880 u55 55) u64 64)⟩,⟨⟨(R u65 Z447 65),Z4024,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1404,Z2198,(R Z3094 u64 64)⟩,⟨⟨(R u112 Z819 112),Z4106,(R u112 Z819 112),(R u112 Z819 112)⟩,(R u63 Z1562 63),(R u112 Z2368 112),(R u127 (R u112 Z3300 112) 127)⟩,⟨Z1038,Z1798,(R (R Z2641 u119 119) u123 123),Z3722⟩⟩,⟨⟨⟨Z159,Z3929,Z159,Z159⟩,Z1260,(R u112 Z2046 112),Z2933⟩,⟨⟨(R u15 Z525 15),Z4042,(R u15 Z525 15),(R u15 Z525 15)⟩,Z1433,Z2233,(R u63 Z3127 63)⟩,⟨⟨(R u82 Z902 82),Z4123,(R u82 Z902 82),(R u82 Z902 82)⟩,(R (R Z1631 u16 16) u64 64),(R u127 Z2422 127),Z3498⟩,⟨(R u18 Z1081 18),Z1850,Z2682,Z3787⟩⟩,⟨⟨⟨Z244,Z3960,Z244,Z244⟩,(R u18 Z1303 18),Z2100,Z2977⟩,⟨⟨Z597,Z4061,Z597,Z597⟩,(R Z1494 u95 95),(R u112 Z2268 112),(R Z3198 u64 64)⟩,⟨⟨Z948,Z4155,Z948,Z948⟩,(R u98 (R u65 Z1692 65) 98),(R u112 Z2482 112),Z3579⟩,⟨(R (R Z1154 u7 7) u55 55),Z1893,(R Z2726 u55 55),Z3832⟩⟩,⟨⟨⟨(R Z352 u79 79),Z4003,(R Z352 u79 79),(R Z352 u79 79)⟩,Z1366,(R u98 Z2151 98),(R u63 Z3029 63)⟩,⟨⟨(R Z670 u79 79),Z4080,(R Z670 u79 79),(R Z670 u79 79)⟩,Z1527,Z2324,(R u63 Z3240 63)⟩,⟨(R u18 Z972 18),Z1763,(R u34 (R u18 Z2557 18) 34),Z3639⟩,⟨Z1191,(R u98 Z1948 98),Z2783,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3908,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1230,(R Z2010 u119 119),Z2897⟩,⟨⟨Z455,Z4029,Z455,Z455⟩,Z1413,Z2207,Z3112⟩,⟨⟨(R Z824 u79 79),Z4110,(R Z824 u79 79),(R Z824 u79 79)⟩,(R u63 (R u15 Z1569 15) 63),Z2380,Z3327⟩,⟨Z1053,(R u34 Z1803 34),(R (R Z2645 u119 119) u123 123),Z3737⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3938,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1267,(R u112 Z2055 112),Z2946⟩,⟨⟨Z542,Z4046,Z542,Z542⟩,Z1441,(R u112 Z2250 112),(R u63 Z3137 63)⟩,⟨⟨(R u82 Z909 82),Z4128,(R u82 Z909 82),(R u82 Z909 82)⟩,Z1649,(R u112 Z2468 112),Z3536⟩,⟨(R u82 Z1108 82),Z1860,Z2694,Z3801⟩⟩,⟨⟨⟨(R Z299 u66 66),Z3984,(R Z299 u66 66),(R Z299 u66 66)⟩,(R u82 Z1323 82),Z2109,Z2995⟩,⟨⟨Z615,Z4065,Z615,Z615⟩,(R (R Z1499 u95 95) u125 125),Z2278,Z3214⟩,⟨⟨Z952,Z4159,Z952,Z952⟩,(R u98 Z1730 98),(R u112 Z2486 112),Z3594⟩,⟨Z1161,Z1901,(R (R Z2747 u119 119) u125 125),Z3839⟩⟩,⟨⟨⟨Z395,Z4010,Z395,Z395⟩,Z1381,(R u98 Z2160 98),(R u63 Z3036 63)⟩,⟨⟨Z718,Z4084,Z718,Z718⟩,Z1532,Z2329,(R (R u63 (R Z3247 u55 55) 63) u64 64)⟩,⟨(R u82 Z998 82),Z1777,(R u98 (R u82 Z2586 82) 98),Z3670⟩,⟨Z1200,Z1958,Z2794,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3884,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1213,(R (R Z1982 u7 7) u55 55),Z2802⟩,⟨⟨(R u1 Z420 1),Z4017,(R u1 Z420 1),(R u1 Z420 1)⟩,(R (R Z1392 u95 95) u123 123),Z2179,Z3075⟩,⟨⟨(R (R (R u15 (R (R Z745 u7 7) u13 13) 15) u16 16) u143 143),Z4096,(R (R (R u15 (R (R Z745 u7 7) u13 13) 15) u16 16) u143 143),(R (R (R u15 (R (R Z745 u7 7) u13 13) 15) u16 16) u143 143)⟩,Z1539,Z2349,(R u127 (R u112 Z3293 112) 127)⟩,⟨(R u82 Z1009 82),Z1789,(R Z2615 u55 55),Z3686⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3921,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1235,Z2027,(R Z2906 u119 119)⟩,⟨⟨(R Z509 u66 66),Z4034,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1425,(R Z2219 u123 123),(R Z3119 u123 123)⟩,⟨⟨(R u18 (R u1 Z840 1) 18),Z4116,(R u18 (R u1 Z840 1) 18),(R u18 (R u1 Z840 1) 18)⟩,Z1607,(R u63 Z2399 63),Z3339⟩,⟨Z1064,(R u98 Z1827 98),Z2656,Z3763⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3945,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1280,Z2076,(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z558,Z4052,Z558,Z558⟩,(R Z1470 u13 13),(R u112 Z2256 112),Z3182⟩,⟨⟨Z917,Z4142,Z917,Z917⟩,(R Z1657 u95 95),(R u112 Z2475 112),Z3543⟩,⟨(R u82 Z1120 82),Z1880,Z2700,Z3809⟩⟩,⟨⟨⟨Z336,Z3991,Z336,Z336⟩,(R u82 Z1332 82),(R u34 Z2119 34),Z3015⟩,⟨⟨Z652,Z4072,Z652,Z652⟩,Z1504,(R Z2300 u13 13),(R Z3224 u125 125)⟩,⟨⟨Z963,Z4164,Z963,Z963⟩,(R u98 Z1737 98),Z2512,Z3616⟩,⟨(R (R Z1180 u95 95) u119 119),(R u34 Z1916 34),Z2753,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3900,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1217,Z1988,Z2871⟩,⟨⟨(R u65 Z441 65),Z4021,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1400,Z2195,Z3087⟩,⟨⟨(R (R (R u15 (R Z749 u7 7) 15) u16 16) u143 143),Z4102,(R (R (R u15 (R Z749 u7 7) 15) u16 16) u143 143),(R (R (R u15 (R Z749 u7 7) 15) u16 16) u143 143)⟩,Z1552,(R u112 Z2359 112),(R u127 Z3297 127)⟩,⟨Z1025,Z1794,Z2624,Z3718⟩⟩,⟨⟨⟨Z139,Z3925,Z139,Z139⟩,Z1248,(R u112 Z2042 112),Z2912⟩,⟨⟨(R u15 Z518 15),Z4038,(R u15 Z518 15),(R u15 Z518 15)⟩,Z1429,Z2223,Z3123⟩,⟨⟨(R u82 (R u65 Z866 65) 82),Z4120,(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,(R Z1628 u64 64),(R u127 (R u112 Z2414 112) 127),Z3493⟩,⟨Z1072,(R u98 Z1838 98),Z2679,Z3774⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3949,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1288,Z2093,Z2965⟩,⟨⟨(R Z588 u16 16),Z4058,(R Z588 u16 16),(R Z588 u16 16)⟩,Z1479,(R u112 Z2262 112),Z3195⟩,⟨⟨Z935,Z4150,Z935,Z935⟩,(R u34 (R u1 Z1668 1) 34),(R u112 Z2479 112),Z3574⟩,⟨Z1130,Z1887,(R Z2721 u55 55),Z3828⟩⟩,⟨⟨⟨(R Z348 u79 79),Z3996,(R Z348 u79 79),(R Z348 u79 79)⟩,Z1347,(R u34 Z2134 34),(R u63 Z3023 63)⟩,⟨⟨Z664,Z4076,Z664,Z664⟩,Z1515,Z2311,(R Z3228 u125 125)⟩,⟨Z969,(R u98 (R Z1745 u66 66) 98),Z2538,Z3632⟩,⟨Z1187,(R u98 Z1937 98),Z2768,Z3866⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3905,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1225,(R Z2007 u119 119),(R (R Z2881 u55 55) u64 64)⟩,⟨⟨(R u65 Z449 65),Z4026,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1407,Z2200,(R Z3096 u64 64)⟩,⟨⟨(R u112 Z821 112),Z4107,(R u112 Z821 112),(R u112 Z821 112)⟩,(R u63 (R u15 Z1563 15) 63),(R u112 Z2369 112),Z3317⟩,⟨Z1039,Z1799,(R (R Z2642 u119 119) u123 123),Z3732⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3930,(R Z188 u66 66),(R Z188 u66 66)⟩,Z1262,(R u112 Z2051 112),Z2934⟩,⟨⟨(R u15 Z530 15),Z4043,(R u15 Z530 15),(R u15 Z530 15)⟩,Z1437,Z2239,(R u63 Z3128 63)⟩,⟨⟨(R u82 Z903 82),Z4125,(R u82 Z903 82),(R u82 Z903 82)⟩,Z1643,(R u127 Z2425 127),Z3505⟩,⟨(R u18 Z1087 18),Z1852,Z2690,Z3789⟩⟩,⟨⟨⟨Z281,Z3981,Z281,Z281⟩,(R u18 Z1306 18),Z2102,Z2978⟩,⟨⟨Z598,Z4062,Z598,Z598⟩,(R (R Z1495 u95 95) u125 125),Z2273,(R Z3199 u64 64)⟩,⟨⟨Z949,Z4156,Z949,Z949⟩,(R u98 (R u65 Z1694 65) 98),(R u112 Z2483 112),Z3589⟩,⟨(R (R Z1155 u7 7) u55 55),Z1894,Z2732,Z3833⟩⟩,⟨⟨⟨Z353,Z4004,Z353,Z353⟩,Z1367,(R u98 Z2152 98),(R u63 Z3030 63)⟩,⟨⟨Z690,Z4081,Z690,Z690⟩,Z1528,(R Z2325 u125 125),(R u63 Z3242 63)⟩,⟨(R u18 Z974 18),Z1765,(R u34 (R u18 Z2560 18) 34),Z3641⟩,⟨Z1192,(R u98 Z1949 98),Z2787,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3914,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1231,Z2011,Z2900⟩,⟨⟨Z460,Z4030,Z460,Z460⟩,Z1414,Z2209,Z3115⟩,⟨⟨Z830,Z4111,Z830,Z830⟩,(R u63 Z1571 63),Z2382,Z3328⟩,⟨Z1057,(R u34 Z1810 34),(R (R Z2646 u119 119) u123 123),Z3738⟩⟩,⟨⟨⟨Z194,Z3941,Z194,Z194⟩,Z1268,Z2060,Z2947⟩,⟨⟨Z546,Z4047,Z546,Z546⟩,Z1444,Z2252,(R u63 Z3138 63)⟩,⟨⟨(R u82 Z910 82),Z4129,(R u82 Z910 82),(R u82 Z910 82)⟩,Z1650,(R u112 Z2470 112),Z3538⟩,⟨(R u82 Z1109 82),Z1866,Z2695,Z3803⟩⟩,⟨⟨⟨Z329,Z3986,Z329,Z329⟩,(R u82 Z1325 82),Z2112,Z2997⟩,⟨⟨Z616,Z4066,Z616,Z616⟩,Z1500,Z2281,Z3216⟩,⟨⟨Z953,Z4160,Z953,Z953⟩,(R u98 Z1731 98),(R u112 Z2487 112),Z3596⟩,⟨Z1167,Z1903,(R (R Z2748 u119 119) u125 125),Z3841⟩⟩,⟨⟨⟨Z398,Z4012,Z398,Z398⟩,(R Z1388 u95 95),(R u98 Z2161 98),(R u63 Z3037 63)⟩,⟨⟨Z720,Z4089,Z720,Z720⟩,Z1533,Z2335,(R u127 Z3251 127)⟩,⟨(R u82 Z999 82),Z1778,(R u98 (R u82 Z2587 82) 98),Z3680⟩,⟨Z1202,Z1959,Z2795,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3885,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1214,(R (R Z1983 u7 7) u55 55),Z2804⟩,⟨⟨(R u1 Z421 1),Z4018,(R u1 Z421 1),(R u1 Z421 1)⟩,(R (R Z1393 u95 95) u123 123),Z2191,Z3080⟩,⟨⟨(R (R (R u15 (R (R Z746 u7 7) u13 13) 15) u16 16) u143 143),Z4098,(R (R (R u15 (R (R Z746 u7 7) u13 13) 15) u16 16) u143 143),(R (R (R u15 (R (R Z746 u7 7) u13 13) 15) u16 16) u143 143)⟩,Z1540,(R u112 Z2356 112),(R u127 Z3294 127)⟩,⟨(R u82 Z1011 82),Z1790,(R Z2616 u55 55),Z3697⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3922,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1236,Z2030,(R Z2907 u119 119)⟩,⟨⟨(R Z510 u66 66),Z4035,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1426,(R Z2220 u123 123),(R Z3120 u123 123)⟩,⟨⟨(R u82 (R u65 Z859 65) 82),Z4117,(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,Z1608,(R u63 (R u15 Z2401 15) 63),Z3341⟩,⟨Z1065,(R u98 Z1828 98),Z2664,Z3765⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3946,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1282,Z2077,(R (R Z2961 u123 123) u125 125)⟩,⟨⟨(R Z559 u79 79),Z4053,(R Z559 u79 79),(R Z559 u79 79)⟩,(R Z1471 u13 13),Z2257,Z3184⟩,⟨⟨Z922,Z4144,Z922,Z922⟩,Z1659,(R u112 Z2476 112),Z3553⟩,⟨(R u82 Z1121 82),Z1881,Z2706,Z3823⟩⟩,⟨⟨⟨Z342,Z3992,Z342,Z342⟩,Z1337,(R u34 Z2122 34),Z3016⟩,⟨⟨Z653,Z4073,Z653,Z653⟩,Z1507,(R Z2302 u13 13),(R Z3225 u125 125)⟩,⟨⟨Z964,Z4165,Z964,Z964⟩,(R u98 Z1739 98),Z2513,Z3617⟩,⟨(R (R Z1181 u95 95) u119 119),(R u34 Z1922 34),Z2755,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3901,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1218,Z1997,Z2872⟩,⟨⟨(R u65 Z443 65),Z4022,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1401,Z2196,(R Z3092 u64 64)⟩,⟨⟨(R u112 Z816 112),Z4103,(R u112 Z816 112),(R u112 Z816 112)⟩,(R u63 Z1557 63),Z2361,(R u127 (R u112 Z3298 112) 127)⟩,⟨Z1027,Z1795,Z2630,Z3719⟩⟩,⟨⟨⟨Z146,Z3927,Z146,Z146⟩,Z1256,Z2043,Z2914⟩,⟨⟨(R u15 Z519 15),Z4039,(R u15 Z519 15),(R u15 Z519 15)⟩,Z1430,Z2226,(R u63 Z3125 63)⟩,⟨⟨(R u18 (R Z900 u2 2) 18),Z4121,(R u18 (R Z900 u2 2) 18),(R u18 (R Z900 u2 2) 18)⟩,(R (R Z1629 u16 16) u64 64),(R u127 (R u112 Z2416 112) 127),Z3495⟩,⟨Z1074,(R u98 Z1839 98),Z2680,Z3784⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3950,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u18 Z1293 18),Z2094,Z2966⟩,⟨⟨(R Z590 u16 16),Z4059,(R Z590 u16 16),(R Z590 u16 16)⟩,Z1481,(R u112 Z2266 112),Z3196⟩,⟨⟨Z938,Z4152,Z938,Z938⟩,(R u34 (R u1 Z1669 1) 34),(R u112 Z2480 112),Z3575⟩,⟨(R Z1151 u55 55),Z1888,(R Z2722 u55 55),Z3829⟩⟩,⟨⟨⟨(R Z350 u79 79),Z3997,(R Z350 u79 79),(R Z350 u79 79)⟩,Z1363,(R u98 Z2145 98),(R u63 Z3024 63)⟩,⟨⟨(R Z665 u79 79),Z4077,(R Z665 u79 79),(R Z665 u79 79)⟩,Z1516,Z2320,(R u63 Z3237 63)⟩,⟨Z970,Z1746,Z2539,Z3633⟩,⟨Z1189,(R u98 Z1942 98),Z2781,Z3868⟩⟩⟩,⟨⟨⟨⟨Z88,Z3906,Z88,Z88⟩,Z1226,(R Z2008 u119 119),(R (R Z2883 u55 55) u64 64)⟩,⟨⟨(R u65 Z450 65),Z4027,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1410,Z2203,Z3110⟩,⟨⟨(R u112 Z822 112),Z4108,(R u112 Z822 112),(R u112 Z822 112)⟩,(R u63 Z1566 63),(R u112 Z2370 112),Z3323⟩,⟨Z1044,(R u34 Z1800 34),(R Z2643 u119 119),Z3733⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3933,(R Z189 u66 66),(R Z189 u66 66)⟩,Z1264,(R u112 Z2052 112),Z2935⟩,⟨⟨(R u15 Z531 15),Z4044,(R u15 Z531 15),(R u15 Z531 15)⟩,Z1438,Z2243,(R u63 Z3135 63)⟩,⟨⟨(R u82 Z906 82),Z4126,(R u82 Z906 82),(R u82 Z906 82)⟩,Z1644,(R u112 Z2463 112),Z3506⟩,⟨(R u82 Z1103 82),Z1854,Z2691,Z3791⟩⟩,⟨⟨⟨(R Z294 u66 66),Z3982,(R Z294 u66 66),(R Z294 u66 66)⟩,(R u82 Z1316 82),Z2103,Z2992⟩,⟨⟨Z613,Z4063,Z613,Z613⟩,(R (R Z1496 u95 95) u125 125),Z2276,(R Z3200 u64 64)⟩,⟨⟨Z950,Z4157,Z950,Z950⟩,(R u98 (R u65 Z1695 65) 98),(R u112 Z2484 112),Z3591⟩,⟨Z1156,Z1898,Z2733,Z3835⟩⟩,⟨⟨⟨Z387,Z4006,Z387,Z387⟩,Z1369,(R u98 Z2154 98),(R u63 Z3031 63)⟩,⟨⟨Z700,Z4082,Z700,Z700⟩,Z1529,(R Z2326 u125 125),(R u63 Z3243 63)⟩,⟨(R u18 Z981 18),Z1766,(R u98 (R u82 Z2577 82) 98),Z3644⟩,⟨Z1197,(R u98 Z1950 98),Z2788,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3915,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1232,Z2014,Z2901⟩,⟨⟨Z471,Z4031,Z471,Z471⟩,Z1421,Z2211,Z3116⟩,⟨⟨(R u18 (R u1 Z833 1) 18),Z4112,(R u18 (R u1 Z833 1) 18),(R u18 (R u1 Z833 1) 18)⟩,(R u63 (R u15 Z1572 15) 63),(R u63 Z2394 63),Z3331⟩,⟨Z1058,(R u34 Z1811 34),Z2647,Z3739⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3942,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1273,Z2064,Z2948⟩,⟨⟨Z547,Z4048,Z547,Z547⟩,Z1446,Z2253,(R u63 Z3139 63)⟩,⟨⟨(R u82 Z912 82),Z4130,(R u82 Z912 82),(R u82 Z912 82)⟩,(R Z1654 u95 95),(R u112 Z2472 112),Z3539⟩,⟨(R u82 Z1113 82),Z1867,Z2696,Z3805⟩⟩,⟨⟨⟨Z330,Z3987,Z330,Z330⟩,(R u82 Z1328 82),Z2114,Z3001⟩,⟨⟨Z617,Z4067,Z617,Z617⟩,Z1501,Z2287,Z3217⟩,⟨⟨Z960,Z4161,Z960,Z960⟩,(R u98 Z1732 98),Z2488,Z3613⟩,⟨(R Z1176 u95 95),Z1905,(R (R Z2750 u119 119) u125 125),Z3852⟩⟩,⟨⟨⟨Z402,Z4013,Z402,Z402⟩,(R (R Z1389 u95 95) u123 123),(R u98 Z2163 98),Z3042⟩,⟨⟨Z721,Z4090,Z721,Z721⟩,Z1534,Z2337,(R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127)⟩,⟨(R u82 Z1000 82),Z1779,Z2594,Z3682⟩,⟨Z1210,Z1960,Z2799,Z3881⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
