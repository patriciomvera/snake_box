import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2242575 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 123154966773776) (lf 155655) (lf 155655)) (lf 61026049810447) (lf 132505178595533) (lf 68727597867061)) (node (node (lf 43433863667727) (lf 16643981347) (lf 43433863667727) (lf 43433863667727)) (lf 65424767508531) (lf 136903762043033) (lf 1007735)) (node (node (lf 119309428007061) (lf 15704342595) (lf 119309428007061) (lf 119309428007061)) (lf 68723570860085) (lf 15101272273) (lf 3309873)) (node (lf 6510092305) (lf 7047028807) (lf 129207784521898) (lf 3457383))) (node (node (node (lf 11208302727) (lf 119856968712216) (lf 11208302727) (lf 11208302727)) (lf 1450033) (lf 63228026200147) (lf 7986896951)) (node (node (lf 936845489248256140) (lf 138550143057966) (lf 936845489248256140) (lf 936845489248256140)) (lf 101167352135830) (lf 12765696388745191374922) (lf 8657838145)) (node (node (lf 32437673615371) (lf 138552290541646) (lf 32437673615371) (lf 32437673615371)) (lf 1581121) (lf 57731273482279) (lf 3506491)) (node (lf 127005875364007) (lf 50033081278475) (lf 16980517101) (lf 3375473))) (node (node (node (lf 5033287691) (lf 123155772080156) (lf 5033287691) (lf 5033287691)) (lf 132503030849681) (lf 7852433491) (lf 136905641107641)) (node (node (lf 14161207443) (lf 113262180548666) (lf 14161207443) (lf 14161207443)) (lf 94300641436780481642561560) (lf 68725718605853) (lf 3326223)) (node (node (lf 121506572230805) (lf 136354072559706) (lf 121506572230805) (lf 121506572230805)) (lf 1630403) (lf 1908841) (lf 3211591)) (node (lf 58827026554891) (lf 6241787981) (lf 111225898279995991999184976) (lf 3252619))) (node (node (node (lf 10537246859) (lf 827422) (lf 10537246859) (lf 10537246859)) (lf 133603213631667) (lf 14564384919) (lf 2072701)) (node (node (lf 100615582834835) (lf 123158187999296) (lf 100615582834835) (lf 100615582834835)) (lf 67623924949035) (lf 9298167940976811278492) (lf 3326245)) (node (node (lf 4362330141) (lf 138553901154406) (lf 4362330141) (lf 4362330141)) (lf 56630151028807) (lf 136355080093896) (lf 3490139)) (node (lf 1400973) (lf 12322920481182758518798) (lf 111830139851395719213236274) (lf 3383707)))) (node (node (node (node (lf 1597575) (lf 136349106503696) (lf 1597575) (lf 1597575)) (lf 91277957943850287122169870) (lf 123709085556881) (lf 139104933028083)) (node (node (lf 113811198697611) (lf 11677491246) (lf 113811198697611) (lf 113811198697611)) (lf 65424633258023) (lf 136904298930377) (lf 974911)) (node (node (lf 972878684850667668) (lf 16241942642) (lf 972878684850667668) (lf 972878684850667668)) (lf 11658900734477227950108) (lf 106993846205060452603936802) (lf 3309875)) (node (lf 811043) (lf 15638012103) (lf 68726792478797) (lf 3342697))) (node (node (node (lf 13355835527) (lf 131951596797976) (lf 13355835527) (lf 13355835527)) (lf 35737416622097) (lf 12470512450370236071954) (lf 66528440393817)) (node (node (lf 1812127763) (lf 113261912113206) (lf 1812127763) (lf 1812127763)) (lf 35737953558581) (lf 14832853195) (lf 3227907)) (node (node (lf 50031738707979) (lf 15436791910) (lf 50031738707979) (lf 50031738707979)) (lf 4362543153) (lf 108203214782563847118798918) (lf 3375425)) (node (lf 126456052433063) (lf 129206509478091) (lf 7584211047) (lf 3482023))) (node (node (node (lf 10403029131) (lf 136349911810076) (lf 10403029131) (lf 10403029131)) (lf 132504104607889) (lf 14832804051) (lf 136905573990584)) (node (node (lf 7748434236364146507923) (lf 12483076154) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 136902151184537) (lf 139103053766861) (lf 3293463)) (node (node (lf 990878240020267148) (lf 128657893703776) (lf 990878240020267148) (lf 990878240020267148)) (lf 630857) (lf 66527500754985) (lf 3359055)) (node (lf 10994736881380117200906) (lf 14832738507) (lf 132507057856721) (lf 3449251))) (node (node (node (lf 112710479126669) (lf 16241279006) (lf 112710479126669) (lf 112710479126669)) (lf 133053390700723) (lf 972895731106496662) (lf 114852675792889672658419772)) (node (node (lf 118209782161559) (lf 131954281152576) (lf 118209782161559) (lf 118209782161559)) (lf 94905178124558541550665770) (lf 1843407) (lf 3162411)) (node (node (lf 6509813785) (lf 138554169589866) (lf 6509813785) (lf 6509813785)) (lf 127007486189767) (lf 59930565173291) (lf 3408225)) (node (lf 1941645) (lf 936862535504150670) (lf 134706483585203) (lf 3506559)))) (node (node (node (node (lf 106662426919046) (lf 95667712540696) (lf 106662426919046) (lf 106662426919046)) (lf 97318524510351) (lf 132505178546321) (lf 138555110105330)) (node (node (lf 927837190414786694) (lf 119858445107246) (lf 927837190414786694) (lf 927837190414786694)) (lf 93696104730989123407855638) (lf 8265118743802991411352) (lf 8658067569)) (node (node (lf 1269787) (lf 119860592590926) (lf 1269787) (lf 1269787)) (lf 4362592303) (lf 128658297348290) (lf 3473719)) (node (lf 30239724216359) (lf 14027399305) (lf 13429788193594314358860) (lf 3457387))) (node (node (node (lf 7305658333200028598407) (lf 10469228572) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 62126769446929) (lf 133605361377491) (lf 66528306077785)) (node (node (lf 5570256915) (lf 126456051843126) (lf 5570256915) (lf 5570256915)) (lf 35737953558553) (lf 14698504347) (lf 3350935)) (node (node (lf 120409073885339) (lf 16644751480) (lf 120409073885339) (lf 120409073885339)) (lf 12953518256) (lf 128108608643271) (lf 3547567)) (node (lf 3825541159) (lf 129206509461643) (lf 7449960527) (lf 3391859))) (node (node (node (lf 13624270987) (lf 12482723870) (lf 13624270987) (lf 13624270987)) (lf 63225610018867) (lf 16443449557) (lf 8389615707)) (node (node (lf 116558702747794) (lf 133053390143546) (lf 116558702747794) (lf 116558702747794)) (lf 136352328261784) (lf 139103322218701) (lf 3473695)) (node (node (lf 120956816359564) (lf 138553498501216) (lf 120956816359564) (lf 120956816359564)) (lf 1646787) (lf 108807751456828358694338600) (lf 3539279)) (node (lf 12550758539) (lf 15906611405) (lf 132506990739632) (lf 3219847))) (node (node (node (lf 25840603766799) (lf 12482723875) (lf 25840603766799) (lf 25840603766799)) (lf 7852171315) (lf 66526963769369) (lf 139104597410012)) (node (node (lf 963853893275631750) (lf 13825065027) (lf 963853893275631750) (lf 963853893275631750)) (lf 102816351084699) (lf 123159933796558) (lf 3359023)) (node (node (lf 4362313753) (lf 136355683172466) (lf 4362313753) (lf 4362313753)) (lf 127008023109831) (lf 109412288176133265261412394) (lf 3514795)) (node (lf 34637904994347) (lf 53331750412361) (lf 134156727763122) (lf 9663922192)))) (node (node (node (node (lf 4764852231) (lf 10201096216) (lf 4764852231) (lf 4764852231)) (lf 792729753094504590) (lf 8855378520966094717072) (lf 8121147507)) (node (node (lf 114908697043081) (lf 128654538260526) (lf 114908697043081) (lf 114908697043081)) (lf 101717107957911) (lf 51133398278171) (lf 8658034785)) (node (node (lf 32437539397643) (lf 128656685744206) (lf 32437539397643) (lf 32437539397643)) (lf 4228341791) (lf 860261) (lf 3359035)) (node (lf 88858040197222780681601030) (lf 8560262142083443769480) (lf 139104127639757) (lf 3244397))) (node (node (node (lf 109961364447366) (lf 105563585773596) (lf 109961364447366) (lf 109961364447366)) (lf 11879702673) (lf 8929206032956583854226) (lf 113643749955258445950812216)) (node (node (lf 10403094675) (lf 136351656640566) (lf 10403094675) (lf 10403094675)) (lf 66524279136281) (lf 68725987057755) (lf 3547567)) (node (node (lf 981886983818403978) (lf 126458467762266) (lf 981886983818403978) (lf 981886983818403978)) (lf 581699) (lf 127558852821190) (lf 3260741)) (node (lf 7046897705) (lf 1679437) (lf 7449731119) (lf 3539315))) (node (node (node (lf 7453250302387237781643) (lf 13825064990) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 63225610002451) (lf 16443416725) (lf 8255332411)) (node (node (lf 30238650327059) (lf 13087801408) (lf 30238650327059) (lf 30238650327059)) (lf 33539064422427) (lf 139103053652125) (lf 3195173)) (node (node (lf 17044242358287) (lf 128658296356966) (lf 17044242358287) (lf 17044242358287)) (lf 1745097) (lf 136904835915977) (lf 3342675)) (node (lf 129205167055019) (lf 1695823) (lf 1990771) (lf 3473789))) (node (node (node (lf 43433863536651) (lf 14630469667) (lf 43433863536651) (lf 43433863536651)) (lf 7852171285) (lf 136904298930391) (lf 1056891)) (node (node (lf 101715094462601) (lf 14630469699) (lf 101715094462601) (lf 101715094462601)) (lf 12550750362) (lf 6510288977) (lf 3506479)) (node (lf 6510092317) (lf 8486466154191170060422) (lf 129207851638955) (lf 3309923)) (node (lf 61026184060967) (lf 62127843434513) (lf 68727597867123) (lf 105562780467216))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 128652524994576) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 61026049777679) (lf 132505178595529) (lf 112434528969722038816768052)) (node (node (lf 81605370651179753903570950) (lf 100067235512366) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 31339772698647) (lf 136904298930389) (lf 1007727)) (node (node (lf 119309428007049) (lf 15705071722) (lf 119309428007049) (lf 119309428007049)) (lf 68723570860061) (lf 123709823844560) (lf 3326257)) (node (lf 319523) (lf 7047159881) (lf 1941613) (lf 3506535))) (node (node (node (lf 13355786375) (lf 123155503644696) (lf 13355786375) (lf 13355786375)) (lf 35737416622121) (lf 63228026183699) (lf 7986798647)) (node (node (lf 936845489248256136) (lf 102266795671606) (lf 936845489248256136) (lf 936845489248256136)) (lf 101167352037526) (lf 12765696388745191374874) (lf 3162371)) (node (node (lf 50029859659787) (lf 14631485530) (lf 50029859659787) (lf 50029859659787)) (lf 4362575929) (lf 65427989127239) (lf 3522875)) (node (lf 127005338427527) (lf 58829174300683) (lf 16175177933) (lf 3408241))) (node (node (node (lf 2885902347) (lf 126454307012636) (lf 2885902347) (lf 2885902347)) (lf 12953460881) (lf 6241853525) (lf 136904835801273)) (node (node (lf 12013756563) (lf 14362820666) (lf 12013756563) (lf 12013756563)) (lf 106115288719513) (lf 68725987057741) (lf 3391763)) (node (node (lf 121506572230797) (lf 138553095848026) (lf 121506572230797) (lf 121506572230797)) (lf 1663171) (lf 66528037642343) (lf 3293511)) (node (lf 58827831861259) (lf 7315529805) (lf 111225898279995991999184944) (lf 3375481))) (node (node (node (lf 112710479093899) (lf 15435874334) (lf 112710479093899) (lf 112710479093899)) (lf 133602945163411) (lf 14430134471) (lf 68727329366109)) (node (node (lf 118207768879251) (lf 12885729344) (lf 118207768879251) (lf 118207768879251)) (lf 67623924949019) (lf 9298154428528259072156) (lf 3211559)) (node (node (lf 6509813789) (lf 131957099724906) (lf 6509813789) (lf 6509813789)) (lf 56630151012359) (lf 136355549880520) (lf 3539291)) (node (lf 1941675) (lf 12322920480632667160590) (lf 111830139851395168316571698) (lf 3408255)))) (node (node (node (node (lf 1204363) (lf 138548129792016) (lf 1204363) (lf 1204363)) (lf 91277957943850287122137102) (lf 132505178579089) (lf 136905641320661)) (node (node (lf 113811198697607) (lf 13087653934) (lf 113811198697607) (lf 113811198697607)) (lf 65424633258007) (lf 123709622395033) (lf 909375)) (node (node (lf 7969822186296669536392) (lf 16644595832) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 11658900736126696718364) (lf 106994141352965631956762658) (lf 3359031)) (node (lf 434217) (lf 13490512009) (lf 68727060930637) (lf 3359083))) (node (node (node (lf 11208417415) (lf 133051108442136) (lf 11208417415) (lf 11208417415)) (lf 62126769446959) (lf 133605092925651) (lf 66528440393785)) (node (node (lf 3422740499) (lf 14362787894) (lf 3422740499) (lf 3422740499)) (lf 31339772813337) (lf 14832853147) (lf 3260675)) (node (node (lf 85231410240267290920763402) (lf 15705227370) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 8657575993) (lf 108203214782563847118798886) (lf 3408193)) (node (lf 126455515504774) (lf 129207314784459) (lf 7584211023) (lf 3506545))) (node (node (node (lf 13624254603) (lf 286750) (lf 13624254603) (lf 13624254603)) (lf 1080969475564880016) (lf 16443416787) (lf 136904768684216)) (node (node (lf 86321931657363) (lf 126456320278586) (lf 86321931657363) (lf 86321931657363)) (lf 105565532897432) (lf 139103053766813) (lf 3244315)) (node (node (lf 120956816408724) (lf 131956428636256) (lf 120956816408724) (lf 120956816408724)) (lf 696393) (lf 66528037642313) (lf 3408207)) (node (lf 12550791339) (lf 15906480331) (lf 132507057856689) (lf 3473785))) (node (node (node (lf 13758505101) (lf 16643981342) (lf 13758505101) (lf 13758505101)) (lf 133053122240658) (lf 1777753) (lf 114852675792889672658288700)) (node (node (lf 118209782145171) (lf 133053792796736) (lf 118209782145171) (lf 118209782145171)) (lf 94905178124558541550665754) (lf 1794263) (lf 3244331)) (node (node (lf 4362330129) (lf 133057014022256) (lf 4362330129) (lf 4362330129)) (lf 127008023060679) (lf 59930564976683) (lf 3440993)) (node (lf 129754184630412) (lf 1712209) (lf 133605898215603) (lf 3539327)))) (node (node (node (node (lf 1105927) (lf 100065759117336) (lf 1105927) (lf 1105927)) (lf 97318524477583) (lf 132506252353681) (lf 136355885498580)) (node (node (lf 927837190347636870) (lf 123156980039726) (lf 927837190347636870) (lf 927837190347636870)) (lf 93696104730989123407757334) (lf 9150593986187708924056) (lf 8658067553)) (node (node (lf 32437673631771) (lf 123159127523406) (lf 32437673631771) (lf 32437673631771)) (lf 4362592287) (lf 133056343859394) (lf 3506487)) (node (lf 56628540153895) (lf 15638143177) (lf 139104396091627) (lf 3506539))) (node (node (node (lf 84122371432583) (lf 95667980976156) (lf 84122371432583) (lf 84122371432583)) (lf 11215908654132681310224) (lf 133605092909203) (lf 66528305946681)) (node (node (lf 5570453523) (lf 128655075131446) (lf 5570453523) (lf 5570453523)) (lf 66524816023607) (lf 1810525) (lf 3449251)) (node (node (lf 120409073868939) (lf 16913186940) (lf 120409073868939) (lf 120409073868939)) (lf 1581240) (lf 128108608643239) (lf 3178821)) (node (lf 7046766631) (lf 129207314768011) (lf 7449960495) (lf 3424627))) (node (node (node (lf 11476885643) (lf 12885426206) (lf 11476885643) (lf 11476885643)) (lf 63225878454323) (lf 14564368533) (lf 8389615675)) (node (node (lf 1237015) (lf 136351925076026) (lf 1237015) (lf 1237015)) (lf 1531963) (lf 123709890863261) (lf 3490079)) (node (node (lf 2080595991) (lf 15704342629) (lf 2080595991) (lf 2080595991)) (lf 1679555) (lf 108807751488355205353373736) (lf 3162451)) (node (lf 15772115115) (lf 14832738445) (lf 132506990543024) (lf 3375485))) (node (node (node (lf 43432789811215) (lf 12885426211) (lf 43432789811215) (lf 43432789811215)) (lf 4094107701) (lf 136903762043093) (lf 16980541676)) (node (node (lf 1253401) (lf 13826023502) (lf 1253401) (lf 1253401)) (lf 102816283967642) (lf 1843297) (lf 3408175)) (node (node (lf 6509797401) (lf 138554706460786) (lf 6509797401) (lf 6509797401)) (lf 127008023044231) (lf 109412288176132714901618730) (lf 3539297)) (node (lf 61026184060971) (lf 62127843434569) (lf 1099011914909499570) (lf 95667175669776)))) (node (node (node (node (lf 2617434119) (lf 13087473688) (lf 2617434119) (lf 2617434119)) (lf 96768768688270) (lf 8855446076609906966672) (lf 8121147495)) (node (node (lf 792713258540826760) (lf 131953073193006) (lf 792713258540826760) (lf 792713258540826760)) (lf 101717107859607) (lf 67626206978123) (lf 8658034753)) (node (node (lf 50031738724379) (lf 131955220676686) (lf 50031738724379) (lf 50031738724379)) (lf 4228309039) (lf 893029) (lf 3391803)) (node (lf 88859811120685952419553314) (lf 1663051) (lf 16980484331) (lf 3309933))) (node (node (node (lf 1138699) (lf 113260167282716) (lf 1138699) (lf 1138699)) (lf 16174686383) (lf 1744981) (lf 113643749955258445145505848)) (node (node (lf 12013707411) (lf 138550679928886) (lf 12013707411) (lf 12013707411)) (lf 66524816023605) (lf 53332555816989) (lf 3383707)) (node (node (lf 981886983751221386) (lf 128657491050586) (lf 981886983751221386) (lf 981886983751221386)) (lf 614467) (lf 127558852821158) (lf 3293509)) (node (lf 1400875) (lf 5436448843) (lf 1974385) (lf 3277173))) (node (node (node (lf 1207006483456327693) (lf 1753118) (lf 1207006483456327693) (lf 1207006483456327693)) (lf 92487031301390908245950482) (lf 9003002018649834406036) (lf 8255266907)) (node (node (lf 30238650327047) (lf 113262583201856) (lf 30238650327047) (lf 30238650327047)) (lf 67624059232299) (lf 9298167940976811344076) (lf 3227941)) (node (node (lf 10551816850382935736334) (lf 131956831289446) (lf 10551816850382935736334) (lf 10551816850382935736334)) (lf 1745101) (lf 136905372803273) (lf 3359067)) (node (lf 129204361715851) (lf 44535523139655) (lf 64329148555347) (lf 3506557))) (node (node (node (lf 25840603750407) (lf 15033172003) (lf 25840603750407) (lf 25840603750407)) (lf 1499191) (lf 123709622509721) (lf 1056887)) (node (node (lf 119307280507017) (lf 14631329882) (lf 119307280507017) (lf 119307280507017)) (lf 35738222026805) (lf 12987084341976316444752) (lf 3522863)) (node (lf 4362280977) (lf 1646665) (lf 129758144512202) (lf 3342691)) (node (lf 34637904994319) (lf 62128917192781) (lf 66528306159701) (lf 113259361976336))))) (node (node (node (node (node (lf 1138823) (lf 131951059927056) (lf 1138823) (lf 1138823)) (lf 91276186993368266130636814) (lf 132505178595473) (lf 112434676543674628493180980)) (node (node (lf 96216999387275) (lf 102266258800686) (lf 96216999387275) (lf 96216999387275)) (lf 65424767508519) (lf 123709622493337) (lf 1007679)) (node (node (lf 828746454143238280) (lf 16107724912) (lf 828746454143238280) (lf 828746454143238280)) (lf 68723839311925) (lf 1859683) (lf 3162419)) (node (lf 352291) (lf 14027399367) (lf 68727060930667) (lf 3539303))) (node (node (node (lf 10134610055) (lf 126454038577176) (lf 10134610055) (lf 10134610055)) (lf 26941189333009) (lf 12470512453668838203458) (lf 2039929)) (node (node (lf 936845489248239752) (lf 105565330604086) (lf 936845489248239752) (lf 936845489248239752)) (lf 100617260679318) (lf 12765696388745191309338) (lf 3187075)) (node (node (lf 50031738740763) (lf 15034138720) (lf 50031738740763) (lf 50031738740763)) (lf 4362575921) (lf 57731273252903) (lf 3277117)) (node (lf 127005875298439) (lf 58829979607051) (lf 16980484301) (lf 3441009))) (node (node (node (lf 5033385995) (lf 128653330300956) (lf 5033385995) (lf 5033385995)) (lf 16174817457) (lf 7852466261) (lf 136905574121688)) (node (node (lf 14161240211) (lf 119859250413626) (lf 14161240211) (lf 14161240211)) (lf 136902151184567) (lf 139103322218715) (lf 3211543)) (node (node (lf 121506572181645) (lf 15033213024) (lf 121506572181645) (lf 121506572181645)) (lf 1728707) (lf 62129454243881) (lf 3342663)) (node (lf 10994520702000933650442) (lf 7315628109) (lf 111225898279995991998988336) (lf 3408249))) (node (node (node (lf 13758472331) (lf 15704342558) (lf 13758472331) (lf 13758472331)) (lf 133603213598867) (lf 14430134423) (lf 68727329366077)) (node (node (lf 100615582834823) (lf 126456722931776) (lf 100615582834823) (lf 100615582834823)) (lf 67623924883483) (lf 1843419) (lf 3227943)) (node (node (lf 2080579601) (lf 133056611369066) (lf 2080579601) (lf 2080579601)) (lf 12027628456416746422278) (lf 1925227) (lf 3318163)) (node (lf 1450125) (lf 14027448523) (lf 134706483716307) (lf 3441023)))) (node (node (node (node (lf 1597579) (lf 85772107743256) (lf 1597579) (lf 1597579)) (lf 91277957943849737030778894) (lf 132506252353737) (lf 139104664576213)) (node (node (lf 927820697673220230) (lf 113261375242286) (lf 927820697673220230) (lf 927820697673220230)) (lf 65424633159703) (lf 136904298930329) (lf 14093889000144529899582)) (node (node (lf 972878684850667656) (lf 16913031292) (lf 972878684850667656) (lf 972878684850667656)) (lf 4362592315) (lf 106994141370980030466244642) (lf 3408183)) (node (lf 1315106070263562274) (lf 14564335817) (lf 13429734148749317144652) (lf 3391851))) (node (node (node (lf 13355901063) (lf 136349643374616) (lf 13355901063) (lf 13355901063)) (lf 62125695688721) (lf 118211795902611) (lf 66528440295513)) (node (node (lf 5570224147) (lf 119858981978166) (lf 5570224147) (lf 5570224147)) (lf 66524279136309) (lf 121510733439131) (lf 3293443)) (node (node (lf 102814874558611) (lf 16107880560) (lf 102814874558611) (lf 102814874558611)) (lf 96718788228421268288241712) (lf 108203214782563847118569510) (lf 3473729)) (node (lf 126456052375686) (lf 129206375243915) (lf 7584210991) (lf 3539313))) (node (node (node (lf 10403045515) (lf 11677319198) (lf 10403045515) (lf 10403045515)) (lf 1466419) (lf 14295916693) (lf 8389615731)) (node (node (lf 117108525703317) (lf 128655343566906) (lf 117108525703317) (lf 117108525703317)) (lf 136352328261814) (lf 139103322218709) (lf 3408159)) (node (node (lf 120956816408716) (lf 133055940280416) (lf 120956816408716) (lf 120956816408716)) (lf 696397) (lf 66528037642281) (lf 3457359)) (node (lf 11745452171) (lf 13758980237) (lf 132506789224625) (lf 3506553))) (node (node (node (lf 13758603405) (lf 16912449566) (lf 13758603405) (lf 13758603405)) (lf 133053390676114) (lf 66526963769429) (lf 114852675792889672121417788)) (node (node (lf 118209782145159) (lf 136352327729216) (lf 118209782145159) (lf 118209782145159)) (lf 94905178124558541550600218) (lf 1794255) (lf 3309867)) (node (node (lf 6509813777) (lf 136355548954736) (lf 6509813777) (lf 6509813777)) (lf 118210990497927) (lf 109412288176133265261609034) (lf 3473761)) (node (lf 1433647) (lf 53331750412365) (lf 134156727894226) (lf 83572547584016)))) (node (node (node (node (lf 1543626759) (lf 102264782405656) (lf 1543626759) (lf 1543626759)) (lf 96218744414351) (lf 8855446076609906966728) (lf 138554908754132)) (node (node (lf 5435957263) (lf 11677769774) (lf 5435957263) (lf 5435957263)) (lf 93696104730988573316399126) (lf 1794139) (lf 8658067521)) (node (node (lf 50029859676187) (lf 13825253454) (lf 50029859676187) (lf 50029859676187)) (lf 4228341815) (lf 133056612294850) (lf 3522871)) (node (lf 30239724199943) (lf 14564270217) (lf 132507057873101) (lf 3539307))) (node (node (node (lf 110511187435657) (lf 100066027552796) (lf 110511187435657) (lf 110511187435657)) (lf 11216124835161333628944) (lf 133605361344659) (lf 113643749955258445950943320)) (node (node (lf 82814444134824463330082835) (lf 131953610063926) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 31339772715033) (lf 53332555817045) (lf 3482023)) (node (node (lf 981870491076804746) (lf 123159932829786) (lf 981870491076804746) (lf 981870491076804746)) (lf 1581232) (lf 128108608413863) (lf 3195205)) (node (lf 3825606697) (lf 8043708269824413548682) (lf 7449927759) (lf 3473779))) (node (node (node (lf 13624369291) (lf 548894) (lf 13624369291) (lf 13624369291)) (lf 32439284424723) (lf 16443482325) (lf 8255332459)) (node (node (lf 30238247673875) (lf 138550948364346) (lf 30238247673875) (lf 30238247673875)) (lf 33539064487979) (lf 139103322218653) (lf 3522847)) (node (node (lf 2080595983) (lf 16241279077) (lf 2080595983) (lf 2080595983)) (lf 1745091) (lf 136905372803303) (lf 3277139)) (node (lf 15771984011) (lf 15906480269) (lf 132506722107568) (lf 3391869))) (node (node (node (lf 43433863553039) (lf 13825064995) (lf 43433863553039) (lf 43433863553039)) (lf 7852204085) (lf 119311441764505) (lf 16980541660)) (node (node (lf 5972893719) (lf 1753155) (lf 5972893719) (lf 5972893719)) (lf 12550815914) (lf 6510321753) (lf 3440943)) (node (node (lf 4362313745) (lf 138555109113976) (lf 4362313745) (lf 4362313745)) (lf 7896134315035445444742) (lf 130307900334283) (lf 3162467)) (node (lf 34637904994343) (lf 62128917192783) (lf 133605831098546) (lf 100065222246416)))) (node (node (node (node (lf 4764917767) (lf 113259898847256) (lf 4764917767) (lf 4764917767)) (lf 96768768655502) (lf 8855446076609906933904) (lf 8121147447)) (node (node (lf 936828446616682632) (lf 133052584837166) (lf 936828446616682632) (lf 936828446616682632)) (lf 100617327796375) (lf 50033349713947) (lf 8657969249)) (node (node (lf 32437673615379) (lf 133054732320846) (lf 32437673615379) (lf 32437673615379)) (lf 4228309023) (lf 958565) (lf 3440955)) (node (lf 88859811120682653817520134) (lf 50033081294923) (lf 15906726093) (lf 3342701))) (node (node (node (lf 1812062219) (lf 14362574876) (lf 1812062219) (lf 1812062219)) (lf 106114751783057) (lf 5973385299) (lf 136905641238745)) (node (node (lf 10403111059) (lf 105565599039546) (lf 10403111059) (lf 10403111059)) (lf 66524816023593) (lf 68725718605909) (lf 3490059)) (node (node (lf 1286173) (lf 131956025983066) (lf 1286173) (lf 1286173)) (lf 680003) (lf 127558852591782) (lf 3342661)) (node (lf 32438747488267) (lf 6241755211) (lf 62129856946225) (lf 3309941))) (node (node (node (lf 86321394720907) (lf 14630469662) (lf 86321394720907) (lf 86321394720907)) (lf 92487031319405306755432466) (lf 14564384979) (lf 8255266875)) (node (node (lf 10256524826167014998022) (lf 14362869824) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 67624059232283) (lf 8265136760400524181660) (lf 3260709)) (node (node (lf 2080612377) (lf 133056342933606) (lf 2080612377) (lf 2080612377)) (lf 116561924391106) (lf 136355549880550) (lf 3391835)) (node (lf 129205167022219) (lf 12322920481182758551622) (lf 111830139851395719213367378) (lf 3539325))) (node (node (node (lf 43432789794823) (lf 15704342563) (lf 43432789794823) (lf 43432789794823)) (lf 31339772796967) (lf 136903762043081) (lf 1056879)) (node (node (lf 101715094446217) (lf 15033172035) (lf 101715094446217) (lf 101715094446217)) (lf 35738222026781) (lf 15101305049) (lf 3211569)) (node (lf 6509764625) (lf 5436416071) (lf 129758144512170) (lf 3359079)) (node (lf 25841409253391) (lf 62128917192777) (lf 66528306159669) (lf 14362476560))))) (node (node (node (node (node (lf 1204359) (lf 133050571571216) (lf 1204359) (lf 1204359)) (lf 91277957943850287122169894) (lf 132506252353741) (lf 112434676557187076642734132)) (node (node (lf 96216999387271) (lf 105564793733166) (lf 96216999387271) (lf 96216999387271)) (lf 30239992635415) (lf 136903762026649) (lf 974959)) (node (node (lf 972861642219094152) (lf 16241279043) (lf 972861642219094152) (lf 972861642219094152)) (lf 68723570810909) (lf 63229100089443) (lf 3195187)) (node (lf 417827) (lf 14564270279) (lf 62129722712141) (lf 3309929))) (node (node (node (lf 11208351879) (lf 128653061865496) (lf 11208351879) (lf 11208351879)) (lf 62125695688745) (lf 12470404363979179180050) (lf 66528440393833)) (node (node (lf 1204243) (lf 13087719478) (lf 1204243) (lf 1204243)) (lf 1515577) (lf 12765696388194831515674) (lf 3195139)) (node (node (lf 50031738707987) (lf 1753189) (lf 50031738707987) (lf 50031738707987)) (lf 8657575997) (lf 65427854876743) (lf 3350935)) (node (lf 100067236438150) (lf 99740291233316286277107722) (lf 7584211051) (lf 3457393))) (node (node (node (lf 80396297311661228071944203) (lf 131951865233436) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (lf 16174686353) (lf 14564368595) (lf 136905574121656)) (node (node (lf 14161436819) (lf 123157785346106) (lf 14161436819) (lf 14161436819)) (lf 136901614297241) (lf 139103053766869) (lf 3277079)) (node (node (lf 86321998758028) (lf 126458870415456) (lf 86321998758028) (lf 86321998758028)) (lf 1859779) (lf 66527500755017) (lf 3293515)) (node (lf 10994736874783047434250) (lf 14027432139) (lf 111225898279995991730552880) (lf 3424633))) (node (node (node (lf 10537279629) (lf 16107044894) (lf 10537279629) (lf 10537279629)) (lf 102266796662930) (lf 14430036119) (lf 114852675792889672658419804)) (node (node (lf 118207768879239) (lf 128655746220096) (lf 118207768879239) (lf 118207768879239)) (lf 94902964506261946789871642) (lf 1843415) (lf 3309863)) (node (node (lf 4362330137) (lf 136355146301546) (lf 4362330137) (lf 4362330137)) (lf 12027736542807803314182) (lf 61030211084387) (lf 3375457)) (node (lf 1941681) (lf 13893197967) (lf 134706483716275) (lf 3473791)))) (node (node (node (node (lf 1597587) (lf 10200793112) (lf 1597587) (lf 1597587)) (lf 97318524510375) (lf 123709085524113) (lf 139104933028053)) (node (node (lf 927837190414786698) (lf 14362722350) (lf 927837190414786698) (lf 927837190414786698)) (lf 93696104730989123407855654) (lf 136903761928345) (lf 8658067577)) (node (node (lf 972878684850651272) (lf 14362984526) (lf 972878684850651272) (lf 972878684850651272)) (lf 4362592311) (lf 133606435250403) (lf 3424567)) (node (lf 1368103) (lf 15638077641) (lf 13429788191944845590604) (lf 3441003))) (node (node (node (lf 13356032135) (lf 138548666662936) (lf 13356032135) (lf 13356032135)) (lf 62126769446953) (lf 133605361361107) (lf 66528440295481)) (node (node (lf 3422773267) (lf 123157516910646) (lf 3422773267) (lf 3422773267)) (lf 35737953558569) (lf 14698569931) (lf 3326211)) (node (node (lf 102814874558603) (lf 16242098290) (lf 102814874558603) (lf 102814874558603)) (lf 12953518256) (lf 108203214782563297027211302) (lf 3522881)) (node (lf 3288670247) (lf 129207314800843) (lf 7449960551) (lf 3359091))) (node (node (node (lf 11476787339) (lf 12214255646) (lf 11476787339) (lf 11476787339)) (lf 32439284441139) (lf 14832836821) (lf 8389615723)) (node (node (lf 116558434312338) (lf 131953878499386) (lf 116558434312338) (lf 116558434312338)) (lf 136351858475160) (lf 123709890928797) (lf 3440927)) (node (node (lf 990878240020267148) (lf 136354475212896) (lf 990878240020267148) (lf 990878240020267148)) (lf 11953940565911115726914) (lf 108807456308923179341512744) (lf 3490127)) (node (lf 15772016811) (lf 14832771277) (lf 132506990739664) (lf 3187075))) (node (node (node (lf 1171471) (lf 11677319203) (lf 1171471) (lf 1171471)) (lf 4094074931) (lf 66526963769417) (lf 139104664527069)) (node (node (lf 819738705199775878) (lf 138551351017536) (lf 819738705199775878) (lf 819738705199775878)) (lf 94905178124557991190806554) (lf 1761487) (lf 3326251)) (node (node (lf 6510092319) (lf 138554572243056) (lf 6510092319) (lf 6510092319)) (lf 127007083520135) (lf 109412288176133265261609002) (lf 3490145)) (node (lf 26941189349415) (lf 62127843434573) (lf 134156727894194) (lf 85771570872336)))) (node (node (node (node (lf 2617368583) (lf 105563317338136) (lf 2617368583) (lf 2617368583)) (lf 96768768688294) (lf 8265082710607389065360) (lf 138555110105300)) (node (node (lf 114908697059465) (lf 126455514972206) (lf 114908697059465) (lf 114908697059465)) (lf 101717107957927) (lf 51133398278219) (lf 8658034801)) (node (node (lf 32437539397651) (lf 126457662455886) (lf 32437539397651) (lf 32437539397651)) (lf 4228341807) (lf 827491) (lf 3277113)) (node (lf 56628540203047) (lf 15638012041) (lf 16175177963) (lf 3178861))) (node (node (node (lf 109960827576454) (lf 102265050841116) (lf 109960827576454) (lf 109960827576454)) (lf 12953460911) (lf 8043744303020015894674) (lf 113643749955258445950943288)) (node (node (lf 10134659219) (lf 133053121708086) (lf 10134659219) (lf 10134659219)) (lf 66524279136297) (lf 53332555817037) (lf 3514795)) (node (node (lf 981886983818403986) (lf 14630559834) (lf 981886983818403986) (lf 981886983818403986)) (lf 12953518256) (lf 127008828350631) (lf 3227973)) (node (lf 7046832169) (lf 8634058124478159274122) (lf 7449927727) (lf 3506547))) (node (node (node (lf 13624500363) (lf 1597470) (lf 13624500363) (lf 13624500363)) (lf 63225878470707) (lf 14832803989) (lf 8255332443)) (node (node (lf 30238650343447) (lf 12885450816) (lf 30238650343447) (lf 30238650343447)) (lf 33539064487963) (lf 139103053717661) (lf 3178789)) (node (node (lf 2080563215) (lf 16643981413) (lf 2080563215) (lf 2080563215)) (lf 1679561) (lf 132506789404873) (lf 3293523)) (node (lf 102816082649227) (lf 8707854109071898132620) (lf 1085497268139327664) (lf 3416479))) (node (node (node (lf 25840603750411) (lf 1753123) (lf 25840603750411) (lf 25840603750411)) (lf 7852236853) (lf 123709622509769) (lf 16980476124)) (node (node (lf 101715094462613) (lf 1753283) (lf 101715094462613) (lf 101715094462613)) (lf 12550815898) (lf 6510321745) (lf 3457327)) (node (lf 6509797393) (lf 8486430125394151096454) (lf 130307900137643) (lf 3260771)) (node (lf 26941189316623) (lf 53331750412305) (lf 2007157) (lf 102264245534736)))) (node (node (node (node (lf 9597689991) (lf 14362542104) (lf 9597689991) (lf 9597689991)) (lf 96218677297294) (lf 1728595) (lf 7986896999)) (node (node (lf 7674638247921714299016) (lf 136351119769646) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 101167352135846) (lf 67626072629275) (lf 8657969217)) (node (node (lf 50029859659795) (lf 136353267253326) (lf 50029859659795) (lf 50029859659795)) (lf 4228243487) (lf 1892455) (lf 3473723)) (node (lf 100617059360903) (lf 58829979639883) (lf 139104396091597) (lf 3285391))) (node (node (node (lf 2885804043) (lf 119857237147676) (lf 2885804043) (lf 2885804043)) (lf 132504104607919) (lf 6241820755) (lf 136905641238713)) (node (node (lf 12013723795) (lf 13087752250) (lf 12013723795) (lf 12013723795)) (lf 66524816023577) (lf 68725718605901) (lf 3326221)) (node (node (lf 86322065875085) (lf 133055537627226) (lf 86322065875085) (lf 86322065875085)) (lf 811075) (lf 127008761233574) (lf 3162439)) (node (lf 58827831894059) (lf 7315497035) (lf 62129722695729) (lf 3342709))) (node (node (node (lf 9731940491) (lf 15033171998) (lf 9731940491) (lf 9731940491)) (lf 102816619585683) (lf 14564384967) (lf 8255135803)) (node (node (lf 10256632912558071889926) (lf 119859653066816) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 32439015923739) (lf 9298167940976811344028) (lf 3309861)) (node (node (lf 2080612369) (lf 136354877866086) (lf 2080612369) (lf 2080612369)) (lf 1630279) (lf 131957033582792) (lf 3473755)) (node (lf 1450155) (lf 12322920481182758551566) (lf 111830139851395719213367346) (lf 3359103))) (node (node (node (lf 43433863536647) (lf 16241279011) (lf 43433863536647) (lf 43433863536647)) (lf 31339772796951) (lf 119311441666201) (lf 1056831)) (node (node (lf 119307280490633) (lf 15033983072) (lf 119307280490633) (lf 119307280490633)) (lf 68723839311931) (lf 15101305041) (lf 3244337)) (node (lf 6510092313) (lf 5973286983) (lf 129758144315562) (lf 3424615)) (node (lf 61026049810471) (lf 62128917192721) (lf 68727597867093) (lf 119856431841296))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf724bbc51b0b1d 0x245a4bcc3f50b56 0xd724bdc5a90b56 0x186c294497d871a) (w 0x256c2d6889692ff 0x16a42db889a9303 0x1f843be49819302 0x26160b788669307)) (q (w 0x5bc43149879296 0x262e3e486f49313 0x150c4a7498d8efe 0x5bc435498f928e) (w 0x1cbe35c872e9323 0x1e924c9c7c90f8d 0x217a3d2c7c70f92 0x143c29c499582ce))) (q (q (w 0x266623f835c932f 0x220a378c7e10de1 0x1daa4cdc311061e 0x18d23e3c7c70f92) (w 0x1a324cec5430c36 0x1f0a4cfc6bb0fbe 0x1f843b349a18fc2 0x26963f087de9347)) (q (w 0x1e0238cc7e10e31 0x26a629789a78d6a 0x1a344d2c9a50f85 0x186c4ce85a91357) (w 0x26be0b7885a935b 0x26c61a183470af5 0x1e824d9c16f10c9 0x26de3ef89b58fc2)))) (q (q (q (w 0x1b524dcc3d706b9 0x1f043cc49bb8d72 0x163e1a7858f0e6e 0x1e8239bc1d9043d) (w 0x1fa434649bd8de2 0x1a3435c87ea8fd3 0xa8236ac6d5137f 0xc7442949c181a6)) (q (w 0x197446249c3914a 0x186c49449c58cb6 0x187445549c79262 0x187445849c99262) (w 0x188c4af49cb8c36 0x8224e5c9cb1172 0x213442889cd837e 0x5bc0b58800939f))) (q (q (w 0xc44186888493a3 0x2756132801093a7 0x186c49f850f1271 0x1f3c38249d78c32) (w 0x1c160c6825b0dae 0xcb24ecc2b3051d 0xc0433449db85fe 0x170a4eec68f0c02)) (q (w 0x6aa4efc2270a9a 0x15fa4f0c02f06d6 0x78c33949e380a2 0xba438c872893cb) (w 0x27a62c985ce93cf 0x15544f5c1a10a75 0x23a444388a511ca 0x120432549ed91da))))) (q (q (q (q (w 0x27c630485f093df 0x1f4a4f9c8f70021 0x1dc43b749f58d76 0x1d363d4874c93ef) (w 0x1dc43a749f98fce 0x1c3a4fdc6f90e9f 0x1f5c39546b38d66 0xc5442849fd8faa)) (q (w 0x1d6e3f0875a93ff 0x194446a4a018ece 0x1adc3904a03918a 0x281e3eb871a940b) (w 0x28143b04a098d9a 0x282e34a8950940b 0x1f4a506c8fb0021 0x24340084a0f8eb6))) (q (q (w 0x284e46c80109423 0x4250ac8ff0021 0x1ac439e4a17917e 0x1a3250cc6e1069e) (w 0x26fc38a4a1b8fca 0x1344266835c937f 0x287e0f38334943b 0x11d44cc4a218cee)) (q (w 0x288e0d082169333 0x1bda512c4e9121d 0x2c09b4a278d6a 0x1f8438541378272) (w 0x1c2e12682ea8273 0x28a648f861d1151 0x28ae186831910a5 0x1f9a453c8a70021)))) (q (q (q (w 0x1a3437b8a2d8f52 0x1bea517c20b0def 0x73410d46fb8d72 0x28ce11b83349463) (w 0x237445582b31261 0x28de0d082a4946b 0x1f52264c4c906b9 0x1adc3694a398fae)) (q (w 0x1b4e24086488d6f 0x22bc47082b3129d 0x28f6326866a9477 0x272251fc733069d) (w 0x21aa520c47b091a 0x153a521c84f0c3a 0x1b82522c5ad0b6e 0x87a358c18d0d62))) (q (q (w 0xa5c00886e1809a 0x72c17c82f50186 0x2926187884e948f 0x1234525c6090c91) (w 0xcc40ef82f4949b 0xbdc02982f4949f 0x294e18d888694a3 0x23aa52ac1d90afd)) (q (w 0x23b252bc8ed0c32 0x253a52cc8a50c3a 0x1c3252dc8af0c3a 0x18242f74a5d940e) (w 0x2986287857c94bf 0x1d9c531c7e10e91 0x299e3eb875c94cb 0x29a634a868f11d9)))))) (q (q (q (q (q (w 0x219a535c6090c89 0x217c431869d0aaa 0x24b42aa892894db 0x1a4c347894e94df) (w 0x217c34c886a94e3 0x1a5c34e894e94e7 0x29de2cf85d294eb 0x29e6470869911d9)) (q (w 0x29e4350869b129d 0x1c3e4c5870e94f3 0x91419a498b8416 0x29f6161833294f7) (w 0x2714466865f1275 0x213418c8884938b 0xc7c18b885094ff 0x68410f4a7f94fe))) (q (q (w 0x218c2da88589503 0x21642d888649507 0x21a41308850950b 0x2a1e436864d0ca6) (w 0x2a26476854311d1 0x2a2e44385b911b5 0x2a3642983111099 0x2a34189831f110d)) (q (w 0xd041a3853e951b 0x75c37082f8951f 0x2a4644580108dc3 0x2e422b814101a1) (w 0x243c2da89289527 0x2a5e4798010952b 0x2a66434850710c9 0x158254dc5071291)))) (q (q (q (w 0x2a762e985d1071e 0x25b254fc61f125d 0x29d653a894b0d32 0x2a86070825f0541) (w 0x2a8e1c683930ba9 0x171c35ac6b50f4d 0x1542bf85148f4f 0x1f843c54aa5801a)) (q (w 0xc0c0df82ec954f 0x2aae4de85c29553 0x1c74556c7c90f65 0x2ac64da878a955f) (w 0x1742559c7e10f5d 0x2a9c3e94ab58b06 0x2ae63eb870c956f 0x2aee0dd824d05e9))) (q (q (w 0x18ea3d7c9f50f5d 0x2ac42b849f58f86 0x2afe51c87c4957b 0x1a8a560c70f051d) (w 0xc36b8ac38f9e 0x2b1e0e08ac5831a 0x2002564c5410c6d 0x11c431c4acb82be)) (q (w 0x2b3e2fc886a959b 0x1f0a3d8c7d70f61 0x832568c5df1566 0x2b3c4364ad3837e) (w 0x1a943518002959f 0x1a963c585708d47 0x1a923c5ca390f45 0x17dc33446a58d76))))) (q (q (q (q (w 0x1e8e3eb86f28d77 0xacc416471b8e36 0x2adc2b94ad58562 0x5744114ab78cd6) (w 0x5ce0b9883095af 0x832201c40306b9 0x1ae43914ad9832e 0x1c8e15c8acc8d73)) (q (w 0x1f4a566c2ff11b5 0x1542c04adb8e32 0x160c2be4add80a6 0x1602570c1bb15bf) (w 0x243a571c04f00a2 0x164c2be4ae5875e 0x2ba62fb85de95cf 0x171c4dac9b50e91))) (q (q (w 0x2bb622a84dc95d7 0x214a577ca5d051d 0xacc4854af18566 0x131c2644af391b2) (w 0x13265558208898f 0x1fc257ac15d1081 0x20020bbc83102ee 0x6044294af782ca)) (q (w 0x2bde57b885e95f3 0x1e4252eca5d05d1 0x2bf638f8afb8f52 0x15c257fc25705d5) (w 0x2bf41764b01837e 0x1f5c3c64afd8ae2 0x19ca582c70d1607 0x19da583c5830bee)))) (q (q (q (w 0x1f243c74b098b06 0x1ae4174478f8f66 0x26f64de82088f67 0x1e32585c17d0ff9) (w 0x65c147478d8f46 0x2c3622a86768f47 0x1d4e39987cf0ea5 0x23b2587c5850cd9)) (q (w 0x16142e24b118572 0x2c563e4877e9627 0xd72555caab0415 0x19144764b17889e) (w 0x1d2258cc5f70bf2 0x15842e747499342 0x1c3e38782069343 0x1d72244c48906b9))) (q (q (w 0x6fc45e4ab99572 0x2c76224835c9637 0x239a58fc6150c89 0x157c3224b218a0e) (w 0x206e40d80109647 0x19b2592c221066d 0x2b0c3994b278fa6 0x2b12561c34f0006)) (q (w 0xcca594c24f04aa 0x10341ae4b2b859e 0x2cbe13082a4965b 0x19c250cca190319) (w 0x1ae41754b3188a2 0x1a4c35088ee9667 0x137c1ad84e0966b 0x13863b887aa89bf))))))) (q (q (q (q (q (q (w 0x19d259bc4550bd9 0x187439144c5898a 0x2ce613085f48e47 0x18e259dc7d70d99) (w 0x17e44d2c68d134a 0x299c3f14b3d8c32 0x12e459fc68d0942 0xe845614b418d26)) (q (w 0xe1429e4ac3873a 0x299427d4b43871e 0x29962d583f507be 0x193c2d385850ad9) (w 0x2d1e2aa85d4968b 0xd723aecb3b0eb9 0x122259dc48b090a 0x101c59644898906))) (q (q (w 0xe7c08a84a4880f 0x79c2e741158cb6 0x1ea43af4b2d8baa 0x73400847918f22) (w 0xd725a4c1a30f53 0x2d2e55185d10b46 0x294050801f0071 0x194425c84a4969b)) (q (w 0x17743b887b6969f 0x16642bd4b518ec2 0x1386270876e96a7 0x17ba5aac22f0b85) (w 0xc943364b5784c2 0x2d562a68b5496b3 0x17b45adc59b0c2d 0x2d7e273888e96bb)))) (q (q (q (w 0x224c50f816f110d 0x2d8e0b687f296c3 0x213444784e716c1 0x2d96275888e96c3) (w 0x17025b3c4ef111d 0x58c4194b6987ea 0x2db63f1868c96d7 0x1f8a5b7c1e30b01)) (q (w 0x1a343eac7d50fae 0x12e45b8c6670fc7 0x2dd639e834e96e7 0x1e025bbc31d1105) (w 0x25fc3c0c68d145a 0x28b644d89810a86 0x13ea4fec9fd0cd9 0x19b24d1c7df1346))) (q (q (w 0x27523eac68d0faa 0x1ae43f54b7983ba 0x2df634682ef16f7 0x1fac38ac7310e29) (w 0x2cca398c68d0522 0xc0c1754b33824a 0x170427084fa96ff 0x2e06153833689c3)) (q (w 0xfa25c1c3f50b89 0x6aa1bcc4ef06f2 0xfa614f82a10056 0x220a5c2c12516f9) (w 0x2e1e53f831d04c2 0x22425c4cb5f1125 0x5b44264b8b96ca 0x2e3e0b7884c971b))))) (q (q (q (q (w 0x1cca4dbc9b70d19 0x1cce1a787750f9e 0x2e460b78335110d 0x199a5c9c54312fd) (w 0x18a45cac5c10f16 0xbc1ba4b978c5a 0x14e25ccc5390a76 0x15543224b9b8ac6)) (q (w 0x6ec1cd857e973b 0x2e8609282ee973f 0xcca5d1c2c70545 0x20444438ba58592) (w 0x224c426816902de 0x12925d4c4e7174f 0x2ea44474bab824a 0x2eb639d834e9753))) (q (q (w 0x1b7c4bf876506c2 0x6d42f6818d0a0a 0x171c2fb85ff0c02 0x1e0c3d5899d0c76) (w 0x13ec3b787710f9a 0xfd42a1861b0d2e 0x2ebe328868c8edf 0x17b25d8c5050bd9)) (q (w 0x17dc3384bb38c2e 0x1f0c27d899d0966 0x8ca5dac6970ece 0x14ac0b7816d035e) (w 0x1f243d0877f0b8e 0x1dfe3ef87e50fc2 0x1f2607482c30541 0x2a3418e888304c2)))) (q (q (q (w 0x1c043bf868d14fe 0x20441a7873b0eca 0x1414238846f08da 0x12e43288bb30ede) (w 0x225443788890cc2 0x227c2a1861b0d2e 0x163a380c3f5109a 0x2ed42e0846f08da)) (q (w 0x1a5c44a88890f42 0x18d23f2c8a10a86 0x12cc2fb84fb0f8e 0x150c3e3c6770ce6) (w 0x225c30d83f51142 0x15fa5dac89b0d2e 0x38c00883ad03ba 0x25fc1af846901ce))) (q (q (w 0x1cec3b287790a1a 0x11bc2368811069e 0x22145da846b08e2 0x21bc444868d0cbe) (w 0x1a5c2ec888b112a 0x1f7c3be85430c36 0x26041fa87e50fc2 0x159444b83b91136)) (q (w 0x1df63e488108e77 0x1f1c441847104c2 0x1cec53f8a8d063a 0x22441fa87011142) (w 0x13ac449884d111a 0x26041dc84e709de 0x227c2a1861b0d2e 0x2ea444788971136)))))) (q (q (q (q (q (w 0x1c06445835d16c2 0x1a3239dc40b0ba5 0x91c5b147c79346 0x1f965c687f28f93) (w 0x2684203840b1126 0x222c1ae8b611752 0x1d4c1a747018e02 0x1d863b887608ea7)) (q (w 0x28b24c0cb7b0d19 0x13824d1c8970c36 0x2e1c4264a2d8b16 0x116e066845a96c7) (w 0x274e4e982611335 0x15f42bd80570769 0x26064c082ea96f7 0x150c3b783f51459))) (q (q (w 0x28b65bb884c8edf 0x2dde30684cd0ce1 0x1a3c34c88a11126 0x1cf42c5834e970f) (w 0x1c0c3d087270b82 0x1f7c3bf837f0fc2 0x12e45d789a30ede 0x225443788890ca2)) (q (w 0x225c2a185b50c36 0x11a2381c89b07ea 0x2daa39ec35f01a6 0x1c0c450867109ae) (w 0x2a723bfcb870876 0x2d8c3bf87df8f92 0x1dfe426889f0be2 0xc74238877d1105)))) (q (q (q (w 0x226c381876f151a 0x213444a886f1112 0x1f7c25c88970b6a 0x1dfc30685e71142) (w 0x22344488b7b0a0a 0x13bc2758893109a 0x227c5c3888f09ce 0x1c041ad843b1752)) (q (w 0x19c2380cb611116 0x13941da4703943a 0xd6c27480571116 0x222c5b283b48edf) (w 0x29845b3835b00ae 0x1c045b0850f0af6 0xba456d866a8efb 0x221444382ff13a6))) (q (q (w 0x18fc0ef81d30662 0x1dfe12685f70376 0xbc0088263034d 0x19443bf85390a76) (w 0x19dc4508bb30972 0x29842fa80570bda 0x22441e48b5f1126 0x222c3be835d0756)) (q (w 0x1c045b0850f0af6 0x1dfe2aa85ce8efb 0x22845d986911136 0xd741e483c70cee) (w 0x22823b7c88b0ede 0x1a64349889f0c12 0x15ec3be876f1126 0x1c042878a610bda))))) (q (q (q (q (w 0x27e4346470196c2 0xa84015829e8edf 0x1f8616286488efb 0x342289c3470a25) (w 0xd1421b49d38176 0xdd61a08374886f 0xed221cc3450871 0xd041bb43b58686)) (q (w 0xede1a183b686ef 0x26720e3c185038d 0x14642a7499d8d2e 0x181628e86048a9f) (w 0xd9a4eec65313b9 0xcec1d343678672 0x7260c281c8874f 0x154a2a8c5190aa1))) (q (q (w 0x147430345538a32 0x180e28e86028c0f 0x96a12ec18704b9 0x60c0cc425b830e) (w 0x164628d85908333 0x10922c6c51b0b19 0xcf42134425867a 0x10a619e8428884f)) (q (w 0x6720e2c1850389 0x60c0cd419d8306 0xd9619c83648337 0x1422285c1890a15) (w 0x62428645098312 0x27e628c8a448a1b 0x1c8a522ca6d14e5 0x1a5c4ef47238d32)))) (q (q (q (w 0x276e18689da93bf 0x1c124ecc30f13b1 0x194c5544705830e 0x299634e8a6494db) (w 0x273a539c6511681 0x61456349cf94fe 0xcee19d8ac29553 0x2e5a270c69d09c1)) (q (w 0x1ab40014ac38d0e 0x1abe35780028d5b 0xa353c6a70005 0x1aac00146a98d52) (w 0x11e35e80468007 0x63205ac6c30169 0x1b640c646ab8dae 0x1b0e36d818c8d7b))) (q (q (w 0x63236bc6dd0319 0x1cd41a7418d8dbe 0xd3e39c834e8db3 0x1a3236dc7eb0d19) (w 0x1f5c05a468d8fce 0x11e3b88046816b 0x1cfa36ec7cf0ee9 0x1f3c37446df8f9e)) (q (w 0x1c1e3e887068dd3 0x1af2353c7d10d4d 0x1f4436c46bd8fa2 0x1b963e086e48db3) (w 0x1b0a354c7c10d51 0x1e7c3bb46c38f82 0xe3cf80028e6b 0xd3a36bc79f0dad)))))))) (q (q (q (q (q (q (q (w 0x1d94364434f8f3e 0x1ce63b287428d93 0x1d5a39fc7650e8d 0x1d9435647438eca) (w 0x1d1e3b28bac8d5b 0x1b0235fc7270d7d 0x1c9c37746c18e4e 0x1abe39386ae8ddf)) (q (w 0x1422285c33f0a15 0xcfc2864509867e 0x142e28b850a8a1b 0x1432284c5170a11) (w 0xd1c288450d8a2e 0x1c9e1a380108a23 0x423abc8570021 0x240c0084765920a))) (q (q (w 0x1dd62d689de8ee3 0x27623bbc69513b5 0xc5c536479f8c3a 0x1f3e0298aa48f83) (w 0x99a3e8c6971585 0x299c3a547d7834a 0x1fae08d8b7e8fcf 0x174a4ecc29904cd)) (q (w 0x152450c49db87a2 0x267c39445478a8e 0x29b64db85c493bf 0x1c22552c2d90ae1) (w 0x63c1514ac38d5a 0x2d062cf89a0958f 0x17d259bc449166d 0x12925b5c5ef0896)))) (q (q (q (w 0x130408d866d141e 0x182c5ce4b7f8606 0x15342a58a18970f 0x2e5e5338b6c971b) (w 0x2ec25d4c4c10229 0x31c21b4bad883e 0x2ec630b85f0975f 0x142c5dac6af0ef5)) (q (w 0x1e2e3c58668976f 0x17c25dcc791094d 0xb441504bbb883e 0x2efe2aa8b2c977b) (w 0x2e1a536c58514d9 0x28e43354bc18906 0x2f16211833a9787 0x267a5e3c7d30cd5))) (q (q (w 0xa9c1994bc98b56 0x17044da83dc9797 0x165c2e94bcd8b56 0x2f462c1857a979f) (w 0x27025e9c0270021 0x1d1c3c349c1849a 0x16343a3879a8f0f 0x2f565da85088f37)) (q (w 0x171a5ebc58b1431 0x26dc2e04bd98442 0x2f6e2c285c0936f 0x17423f5c6b90fd5) (w 0x2d442504bdd8b2e 0x88419a4b518cae 0x18d42a085ce97bf 0x2f8e309867097c3))))) (q (q (q (q (w 0x5a44438a7d1021 0x1874441884d02de 0xd9c1a5842897cb 0x2c435787450eb2) (w 0x12842528019007a 0x167c33b4be792f2 0xd74306867497d3 0x1d4e3a9842897d7)) (q (w 0x2fb62bd83c90ced 0x2cfa5f7c1d30af9 0xd9a59fc5b1073e 0xf7c4bc8bf18032) (w 0x6325f9c3f50b56 0x2fd643788950bfa 0x14245fa84970bb9 0x1d043bc8bf3073e))) (q (q (w 0x15342a586d90e8e 0x222444a85c10a86 0x2ab41fa84b5096e 0x1e843f4874f1436) (w 0x195c30c85ab133e 0x2fd64fb84fa892f 0x1f1e2d583f50f8d 0x174c3e4c7c91099)) (q (w 0x1abc3a24bf787d6 0x108c0218bf98032 0x12944bc83df17e6 0x299c1cf8b3f0ae2) (w 0x1fa43a78b6d1606 0x2fe25fdc3f50cae 0xf7c5f98423007a 0x195c25084a512f2)))) (q (q (q (w 0x740ad4bf387ea 0xcec426807d07c2 0x14242ee8423093a 0x2fcc1ce87470ef2) (w 0x1704318854317f6 0x11bc4378889112a 0x2ab436d89bb08da 0x1d3c5b68a671436)) (q (w 0x18644cf87a10fd2 0xd7224ec3f50cae 0x19dc5f9c4d709b2 0x222c0b1883317f3) (w 0x21325fdc84d1067 0x1d3c25283df02aa 0xe7c5b687e914ce 0x15ec1cd84a082ab))) (q (q (w 0x2ff6380850f083e 0x2fee5b08bfb1141 0x116e306842b08b5 0x1fa25ffcbfb1125) (w 0x1e72600c6190cae 0x2d8433b4c038d62 0x91c2e94c058966 0x2cc62278b30980f)) (q (w 0x2682604c1df0ba5 0x6d431b4c0b97fa 0x1422606c54d0b8e 0x9cc2ef86370a86) (w 0x1de4606818d04de 0x199c51e858b0e8e 0x28e435a846f08da 0x1a343e38aad1326)))))) (q (q (q (q (q (w 0x18642fc8a1b16da 0xa42607c3f50b56 0x63405480af055a 0xd8c0d781990676) (w 0x14342e389a30a56 0x225c37187790a86 0x2ff425186d90e8e 0x1ad4237846d073a)) (q (w 0x29cc38a8b1514ce 0x286c5b6868d0f8e 0x16ac5b083f50db6 0x303c44e8701083e) (w 0x21bc25c86511136 0x304644c88951112 0x143c609c4631735 0x304430d888f112e))) (q (q (w 0x2264607889d0e02 0x227c4378889112a 0x304644d86510972 0x17e460785850ccd) (w 0x16ac5b68a390972 0x227c5fd8c0f8c32 0x305644a888910de 0x19ca24ec5ab0939)) (q (w 0xd6445085d90c26 0x22244378c0f0b06 0x1f1c24e8c15112a 0x125a24ec89f0c32) (w 0xd642ec8be30b06 0x228424e84b3182a 0x2224437889f181e 0x1e642c64497912a)))) (q (q (q (w 0xdac2ab8538893b 0x303e2cb88988f33 0x226c53d8b8f110d 0x92419a4497892e) (w 0x30561b58538971f 0x15042a188970a1e 0x55435a88990b82 0x305e1fa85ab0d1a)) (q (w 0x171c1108b911099 0x1ad428788970a86 0x16ac0aa88990d1a 0xd5c5bd889b07ea) (w 0x222c0aa889917fe 0x16ac24a84f307b2 0x227444d8b6107ea 0x227c5f2889f092e))) (q (q (w 0x180415686369723 0x171c0d78199031a 0x268c2a183630a56 0x2c544378895112e) (w 0x1a3435a8a1b1326 0x2dea0ccc89b0b56 0x1de428681990a1e 0x162c36c87470dc6)) (q (w 0x30441ab8c170b06 0x225444581551132 0x11bc24a83d91112 0x125c44e888f08da) (w 0x226c1fa85ab113e 0xd5c5bd41999722 0x22642878c111347 0x1f4444b85830b0a))))) (q (q (q (q (w 0x222c5c881990c36 0x227424a889f07b2 0x66644d83f5092e 0x213408f87550851) (w 0x299c1f684a5069e 0xe7c59f8b6d02aa 0x55644488950b62 0x10a23e8c50f0f31)) (q (w 0x5546074b918162 0x173a5f2c46f08da 0x1f92607c389070a 0x302c215835d0816) (w 0x17423f2c88b0e02 0x1f24608c5d3071e 0x22745b68a670fca 0x11bc23681551132))) (q (q (w 0x125c447819917ca 0xf1c60447c9913e 0x2984287857b16f6 0x2f943e485b5112e) (w 0xf6444581551132 0x2274236846f092a 0x5560cc889f092e 0x142c21487430ef1)) (q (w 0x2d3c250856d0162 0x199c3e9875b154e 0xdcc0d2853e8f93 0x1c041d684331522) (w 0x143c3e8857b16f6 0x2e4425047e59116 0x2fc41ee4b91969e 0x1d3427c8be587be)))) (q (q (q (w 0x1d043aa8b910ebe 0x1f242c486d9069e 0xd3e1cf8889112a 0x11a43e4c5e50ce5) (w 0x22845fd8c0f0f32 0x2d843f28899069e 0x18a444b888301d2 0x554343861b0c3a)) (q (w 0x11bc235849507b2 0x125c44e888f08da 0x66444f84711022 0x143c4d18bfc82ab) (w 0x29920ccc4951116 0x66444c839f17ce 0x225c531875b16c2 0x1f1c27d861b0ece))) (q (q (w 0xf64437888907ea 0x55424b889d113e 0x199c2cf88a08333 0x222c21d844106ba) (w 0xfac605434f8b06 0x1fa453389f709f6 0x8404e49a396da 0xfdc29f87f3004e)) (q (w 0x1da454884fb06e6 0x299c1d683cd078e 0x225c2878bfd0af6 0x10cc1ae89a30b6a) (w 0x2d8444587010856 0x226c24b889d02aa 0x91c60843ad8332 0x27dc27d83f70fe6))))))) (q (q (q (q (q (q (w 0x1f4444b85b50fd2 0x226c5b0889d075a 0xeb624b81550332 0xfb43a9844117c1) (w 0x13ec05883eb07e2 0x264c53389f7094a 0x2cfc50d8b6d0fd2 0xeb444c85b1073e)) (q (w 0x227c444889516c2 0x66444d8155092e 0x2d843f243ad911e 0x640588bb68e03) (w 0x1294250856d007a 0x1d6c55383dd07be 0xe7c27d876714c6 0x15b42828bb28ed3))) (q (q (w 0xd743e9859f154e 0x107c3a9843b069e 0x222c25284a10162 0x160c44e8889112a) (w 0x1d1c2ff8666869f 0x15b4285877917fe 0x1d7c3ad8afb0fa6 0x227c4448895069e)) (q (w 0x225c380889909e6 0xd3e2c18495113a 0xfb41a785571659 0x160c3b483eb07e2) (w 0x1a1c0aa886f1112 0x220c3808899073e 0x227c30d88970c3a 0x66444d83ad111e)))) (q (q (q (w 0xf6424a8497113a 0x10a41a58be4869f 0xc35387550e82 0x128401e80190162) (w 0x1d6c1ee83df094a 0x2fdc27d876714c6 0x1c0444c839f069e 0x187444788971106)) (q (w 0x226c1d686870c36 0x21bc44481550332 0x227424a889f07b2 0x143c2bd4155892e) (w 0x18ec13a86048333 0xd3e21585ec8697 0x55425c8c051141 0xd3e306834e82ab))) (q (q (w 0xe9a1a5c34b0c69 0xe9e1f083dd0082 0x163a0aac1551715 0xef42b643ad878a) (w 0x1ac43c443bd878a 0x1c065b78198892f 0xe2429d47418a1e 0x4c417b47558a7e)) (q (w 0x126e24d84fa8ed3 0x143c0cc83c916f5 0x1f962f386728fa3 0xd341a547f385ee) (w 0x1ac43ce87bf12ee 0x267431d81b504ea 0x1dac35a89930b8e 0x150c27d84e10eda))))) (q (q (q (q (w 0xe341c989e8869b 0x143c2cd8b7a8ed7 0x22823b6c3571116 0x196c44c86510b36) (w 0x224432888a10cee 0xbe2441c15516ca 0x268e0ee8889825e 0x19444508b611065)) (q (w 0x21340aa8b651122 0x1db42c987de9067 0x39c0718a908fbf 0x4b406580c894cb) (w 0x11a41b68a9113aa 0x11ac238881114ca 0x1f7c44d83f5069a 0x227c43788951116))) (q (q (w 0x213425986810d06 0x195c44e876d112e 0x22844d183d9111e 0x13cc1ab84dd0ca2) (w 0x2264441883306b2 0x224432f88850cb6 0x2dea064c15516ca 0x3242cd834d8f92)) (q (w 0x228444c883306ae 0x195c328865b113a 0x222c0aa8b651122 0xaf43bb40c987b2) (w 0x16fc31b4155845e 0xed400584368edb 0xaf4117832c8f93 0x19ac30085ff17ae)))) (q (q (q (w 0x74c2c047df8cda 0x20ce0e982f89023 0xfbc2c5c58b0b81 0x21be2fb89a487df) (w 0x342441c261053d 0x2de086810f016e 0x15ea064c0c91711 0xca4147488596de)) (q (w 0x14e401781a6912b 0x9b415248978a76 0x22762ca857a9133 0xd72532c55b06b9) (w 0x14e2548c47d08e6 0x156460a4b618ab2 0x14e41c38b9896cb 0x123c243835c96df))) (q (q (w 0x2e261648336890f 0x15545ce8455163d 0x113c1e7897c9717 0xd642ad8b1e92fb) (w 0x2ede2ca85ce9723 0x192a5f0c59b0ced 0xeac5a94be78592 0xbe4061826a96a7)) (q (w 0x2c7a5fbc2f517e3 0x14e258fc359071e 0xe6c5e84bfb8a82 0x2ff612f82a497a3) (w 0xa8c225853508d1 0xb1c074864b0c92 0x301620f846897ff 0x15f2064cba70191)))))) (q (q (q (q (q (w 0x2d7c0644ba78a0a 0x302e2d286768193 0x2eda210c4211789 0xfac2e94bb7880e) (w 0x303e1628336978b 0x13861fa858509c1 0xbda399c7330a15 0xfd45ed4c1584c2)) (q (w 0x305e033809a97b7 0x19ca60cc6090ce5 0x2ebc2f74c1b8b42 0x143c5b24baf8bda) (w 0x307e2aa81aa983b 0x19ca610c60f06b9 0x19c0a34c238b36 0x301e2cb8c06984b))) (q (q (w 0x309e32582c7112d 0x28f244ec3a91139 0xd6426e4a3d8bf2 0x30ae11786b09853) (w 0x64e2a481930a55 0x180e3a387bd0c05 0xcd2616c3c9162d 0x1d842524c2f8486)) (q (w 0xa9c1474c318fd2 0x9dc22286029867 0x30de157818c986b 0x30e6215860b0bd9) (w 0x30d63368c350ccd 0x17b2200c4010805 0x2cc41ae4403885e 0x56a3b5c5930ed6)))) (q (q (q (w 0x1d7609284a50eba 0x309a58ec3c91639 0x2d9c4464b318aaa 0x156432240c98192) (w 0x1d1e3a387bc911b 0x2e6a0e1c1c30ae5 0x2d825b3c5390726 0x9dc31b4b6186d2)) (q (w 0x30f64ea82f69877 0xa7a61fca0505d9 0x167c6104c41849a 0x222c2ad86770cea) (w 0x168412285d29843 0x1a7444d86a1110e 0xd72621c6931142 0x30841e7867308aa))) (q (q (w 0x1726445838f0b92 0x17242d082450ba1 0x227c35088871886 0x228434e889b0d32) (w 0x19122e4c8930d26 0x1e4a445c67112fa 0x1ae417648938e9e 0x3245af85c89137)) (q (w 0x17260f386728193 0x158a44fc4510c29 0x17fc5eb48a18726 0x46c2514c218c02) (w 0x31162878b9a9887 0x42623ca3b0c6d 0x822060c02b0182 0xafc45c4c498376))))) (q (q (q (q (w 0x312e2878580857f 0x2c4a626c9df0eed 0x193c5874b138b4e 0x47409086ae961f) (w 0x314611186aa989f 0x1ab25d5c65f1755 0xd72629c11f0246 0x164262ac4d3099e)) (q (w 0x102c53b43c38786 0x315e111818c94ef 0x17b25fdc50517f5 0x87262cc451088e) (w 0x5bc4274c5b810e 0x317e0ec82f898bb 0x22a2630c17f1025 0x8ec10d4c6389da))) (q (q (w 0x319e223843698cb 0x31a610e81df043d 0x120e2418bb70911 0x16042be83cb0769) (w 0xd2e3a3834a98d7 0x2e60a680b902a1 0x1d1e05283971699 0x199a5a6c1e70ced)) (q (w 0x2eb45a24c6d8c62 0xbe406182f498df 0x31ce1e889a098e3 0x31d6420816110bd) (w 0xc0c3e08adb161d 0x2b6e12b85de8f83 0x210263bc23b1539 0x6fc4de4c7982c2)))) (q (q (q (w 0xf1c20b49bd9626 0x31ee05f8010882f 0xa8a63ec2670be9 0x78c2e84c7f8342) (w 0x320e0d3853e9903 0x321640081751081 0xbaa3d3c7a70f69 0x1c6c17447b595de)) (q (w 0x1e363c6857095df 0x14fa643c17f1039 0xf4426e4c8986e2 0x170a645c6750ce6) (w 0x15042fb878b8f16 0x1aaa646c64b0c92 0x1bec10346e98dd2 0x324612b828e991f))) (q (q (w 0xcfe19f85171589 0xa3a649c2450661 0x14fa64ac7290272 0x170a64bc0270052) (w 0x6f45624c998a82 0xba40c78c409937 0x310637d86b9040e 0xba255fcabf0cd1)) (q (w 0xc5618a824f0602 0x2d5a64ec5350355 0x156c2e74c9f8c12 0x328e3048c229943) (w 0x32962be83cb0b01 0x132634f822b0991 0x329e03a80810fe1 0x329c42c80710ff5))))))))) (q (q (q (q (q (q (q (q (w 0x21640b788da9953 0xfe42e34cab9226 0x266c52988a4995b 0x294e1c9855e9337) (w 0x32be18f831b109d 0x1fe2658c1510269 0x23844298cb382da 0x32de2cb857c996b)) (q (w 0x160417c80551961 0x10bc59b857d03d2 0x74c652835d089a 0xd142f780c704ce) (w 0x274465a442f8bda 0x12bc5d7444d814a 0x1a7c4b744af8bda 0x13bc02a83b49963))) (q (q (w 0xd64257843105f2 0x74c6528581085e 0x17bc2f680c704ce 0x10c61fa83de885f) (w 0x170c1fa822b11b5 0x5e441844af8b82 0x2da634e8b689973 0xbfc3d9c7b30db5)) (q (w 0x2044294cbb8ca6 0x1ab43764cbd91b6 0x8f44754cbf838a 0x27fc4274807900e) (w 0x85c0268bd293ff 0xc644514bd38436 0x28b24ffc9ff063a 0x32be5198a2d995e)))) (q (q (q (w 0x31c45e94cc18586 0x33160e58cc385f2 0xc4c5244cc790ae 0x112421c49c39386) (w 0x60442f4439895a 0x292642d84e7095b 0x332633984550c25 0x29243f84ccb8cee)) (q (w 0x29264288cc70472 0x2a645678ad10c6d 0x19fc126826110d2 0x2b4643586890d0a) (w 0x1a1433f8abf0c6d 0x2b4417a4abf8d12 0x214a568c86b0a86 0x29265468a2b1492))) (q (q (w 0x15f45904ccd9982 0x2f4c28981e70bbe 0x150c31b87c31566 0x1a24342867f0a3e) (w 0x2364638824d05f2 0x72c17a826111d6 0x177c2a087a69643 0x236c282853d07f2)) (q (w 0x22c64b80290ff2 0x87c52382210472 0x1e9e59088e517a6 0x1a2c34486850cfe) (w 0xbe416388ed054e 0x23646388297049a 0x72c17a826111d6 0x270c51588bd151a))))) (q (q (q (q (w 0x2c866608ccd0626 0x2c842fb85c9042d 0x270c0e582f5052e 0x333418988bd151a) (w 0x2f4a590ccc11456 0xbe44748ccf8476 0x72c46c8b2118e2 0xc4c5468a2b117a)) (q (w 0x23a2590ccc1199a 0x23ac2fc8ccf0f4e 0xbe41268261052e 0x1a24342867f05ea) (w 0x23b446c82a70d16 0x28ac45e81cb058e 0x2c8447789c3151a 0x31c466683131982))) (q (q (w 0x2a3451588bd0396 0x1e9e66683131982 0x2c862f78b6b0c2d 0x41a660c39f11bd) (w 0xa5c1664ccd806e 0x334e3aa837499a3 0x33262cd8cc917c1 0x184a66ac35f0a7d)) (q (w 0x166c2be4b0d961a 0xbe266cc1cf19af 0x2c343084cdb8396 0xfdc1ff891a8c23) (w 0x337620385d4961b 0x142a66fc5930ba1 0x338e3588ce18ef6 0xf7a672c39f07b9)))) (q (q (q (w 0x67c152433b8676 0x33a60ef82f899cf 0xcca675c237066d 0xc743ab4ced8f4e) (w 0x7646354cef914e 0x2eee2fb8bba99e3 0x33ce42f84e710b5 0x2162657ccaf1385)) (q (w 0x87267ac85f09d2 0x4267bcc970346 0x72c10d8087010a 0x32541964cf990ae) (w 0x1024207835c992b 0x94015821c99f7 0x12e433b886c99fb 0x31ee67e8c7a99ff))) (q (q (w 0xf3c50e84c709b9 0x2794680c45517e6 0x2142681c1e30cee 0x193c329886503a6) (w 0x341e0f38cc69a0b 0x32da684c26105e9 0x294c3244d0b839e 0x16b42e34a538c8e)) (q (w 0x106c1ab841c9a1b 0x78c0f382168837 0x343e2a185c2883b 0x144a688c5b70456) (w 0x340433b4d138bce 0x15542e84d018ce6 0x217c1228af89a2b 0x304420887f1081a)))))) (q (q (q (q (q (w 0x1d3c1ef440d8b42 0x1fc257cc39f1802 0x10346804d1782ea 0x310a206c5a110ae) (w 0x5fc4294c438cbe 0x5fc4074d19901e 0x2db4581856e9a37 0x5f44074d1d837e)) (q (w 0x5ce0b9880e9a3f 0x12922f9c5f310d1 0x10441ae4d21873e 0x34962aa88629a47) (w 0x26de3488585136d 0x2282633ca9118cd 0x62c12d46438c86 0x1ab43738709033a))) (q (q (w 0xba41768017015e 0x1bc438c82070412 0x16cc32e832d0e52 0xf41764017837e) (w 0x1ca437887190412 0x16cc32e832d002e 0x6fc2b74017837e 0x62e25c885c815f)) (q (w 0x96e1c98387132d 0x2dfc0f4814f1061 0x1b9e43686510b06 0x2eca1b8c37110b5) (w 0x1f441da867706b6 0x225c1c4837509d6 0x1c0638263039e 0x15dc1b8850f10ae)))) (q (q (q (w 0xdcc42d470980ae 0x1c2602b87090eae 0x2dfe1ba8007086d 0x349e1b984330ead) (w 0x2dfe1ae83ab16fd 0xdbc5bd84350ead 0x2dac6938b7f06ae 0x15dc02b87090bea)) (q (w 0x15de1b8850f10ae 0x1f2421a83b30ead 0xdac1b78b5d086b 0x32942be837106b2) (w 0xdd2384c50f0aee 0x158a3e4c00709d6 0x1d5c1b98b99196e 0x1c241b883b30f92))) (q (q (w 0x1f2628788570aee 0x21446838261112d 0x15f465b85630dce 0x32941ae8b6b166e) (w 0x21b4347850f10ae 0xd3c2f6845910d6 0x1402a83750856 0xd743e4885d076a)) (q (w 0xe6c2bb8ca50e12 0x15de1b8850f10ae 0x1c02373c1e30331 0x27a2bbc50f0aee) (w 0x8341038ca90442 0x1f26329868c8e13 0x1c025aec36b10b5 0x143c1ab836f086a))))) (q (q (q (q (w 0xdbe2bb860b06e2 0xd745bf86e71949 0x143c42b8d2706de 0xdbe2bb860b06e2) (w 0x225c01782630ead 0x1fac3a847018a76 0x217c0a789791062 0x1d5c27380c30176)) (q (w 0x93442c835f06ea 0xa8c13347eb8ca2 0x18fc3f58007005a 0x214453f87010a6a) (w 0x1dfc43381d3039e 0xf241e583cd10ba 0x1b9c1cd83ab078e 0xdc442b835d194a))) (q (q (w 0x143c2fa85770c16 0xb6436836f16ba 0xb42f68d2710b5 0x2794530402d8a1e) (w 0xdd21b7c6090b36 0x319c32284630ab2 0x2c00288570bda 0x7542c083b3194a)) (q (w 0x143c2bb836f005a 0xa5c325437586e2 0xe1c1d9c5590eaa 0x32941ba860b06ba) (w 0xdbc016885703aa 0x225a1bac50f0aee 0x32941ae85591a0e 0x182c1338b790afa)))) (q (q (q (w 0x2c002850f10ae 0xdd42bb836f005a 0xdd62878375085e 0x32941ae836b0869) (w 0x141b888570b02 0x17d42bb836f005a 0x754287837516d6 0xb62bb836f005a)) (q (w 0xdbe2ca855706b9 0x320a1b8c43310b5 0x185c003863f0542 0x73c22585e9086e) (w 0xb429f80c1132e 0x30642b81d50a1e 0x31c1bac7d70ead 0xf2e37d8762870f))) (q (q (w 0x325c01084a10e12 0x10cc42f875719fe 0x16b442e80c109ce 0x219c1d483c70756) (w 0x15642aa835d163a 0xe1c2f78b6b0c2e 0x6ec0c78857083e 0x78c0cc839b03aa)) (q (w 0x73c53f884d03c2 0x14fc682866103a6 0x30601689970a1e 0xdd400382631905) (w 0xdc42fa43758a7e 0x74c0ea81cf06ea 0x174a1b8c02d0a1e 0xffc67a4387881a))))))) (q (q (q (q (q (q (w 0x1bc43d085c7195a 0x27c3f8822d040e 0xe3c1cb8757192e 0x158c1b886970b5a) (w 0x1824435838710ce 0x17bc2fa80c110da 0x74c4268a7f06ea 0x78c0ef81e1039e)) (q (w 0x63c2a081bb03aa 0xb44cb850f0a7e 0xdc62878cd70183 0xea60d08d0704cd) (w 0x1fc4654822d1555 0x29fc57183b1013e 0x63c4cb854106ea 0x160c2c0802d0a7e))) (q (q (w 0x16b428780c10afa 0xadc3744375909a 0xa3c01f81c9055a 0x1bec38a82070416) (w 0x1fc411685c30f5a 0x28b46418c97013e 0xb4c130884f1486 0xea442685ad06ea)) (q (w 0xe5c30b85ef049a 0x21ac2b18359071e 0x15042b288611096 0xb44cb853f031e) (w 0x21b443386910b06 0x15f41b881e903ce 0x216a1b8c50f0182 0xdc42ac835d1872)))) (q (q (q (w 0x3294016899710ae 0x30465b850f0182 0x30465b43718a1e 0x182c62243758a1e) (w 0x15641ae43a986b2 0x17b42cd83a91766 0xb44cb8857018e 0x143c0608ca50afa)) (q (w 0x2d6a1b8c37506e2 0x17bc5b5835d0ab2 0x3042be8ca506e2 0x215c287802d132e) (w 0x30602a813a805b 0x29c44a8869912e9 0x2cd450588e086e3 0x141c4d4868c86eb))) (q (q (w 0x46c61843a98caa 0xe3c2b143ab862e 0x17a4063826c8763 0x10d63d085c0881b) (w 0x85a21bc7af0cd1 0x2fc136404f809e 0x18da225c2a3053e 0x13c10e4577960e)) (q (w 0xf7c5cf8864809f 0x16e41fb89cf0412 0x21343f888591952 0x188c69246e794fe) (w 0x21a2374c84f1486 0x1864380c863005a 0x12b43f847098c36 0xc8c5e144ad93a2))))) (q (q (q (q (w 0x194425c8b6d134a 0x1d7632f875c8f5f 0x14523ebc5b31399 0x31421c4515868e) (w 0x1fae2568cb48873 0x2c724bcc3431859 0x1a4458949a9868a 0x282e2d58b6893a3)) (q (w 0x28f218ac6530629 0x1a445874a3d8d1e 0x2aae0e78c6494e3 0x116a583c0ed19cd) (w 0x16ac1f7445b88ea 0x64e30e819287df 0xcfa218c5ab0861 0x16ac656433f8312))) (q (q (w 0x2be32e80ae961f 0x1d4a589c6971a21 0x14743014753867a 0x2c7634e8bda8c07) (w 0x32fa3e0c6910f81 0xc442644b35830a 0x26b634b89ac8993 0x2cf218cc3190eb9)) (q (w 0x1a445ca475d8d1e 0x1f1e34e87c6967b 0x303259fc65b167d 0x11cc5ff4b5b8d2e) (w 0x2d7628d8bd688e7 0x12ba5b4c51b1841 0xc3465d44af8d3a 0x151e28c8546861b)))) (q (q (q (w 0x26da57cc5b115f1 0x16bc1d449b78b4e 0xeae32f83aa8753 0x32324dec5b31379) (w 0xc5c6204b798d22 0x23c0028090862f 0x15f402b83b4811f 0x135c22d40578af6)) (q (w 0xfbe34883ee8123 0x2c72057c5b3015d 0x16b4264445b8b62 0x1d76326875c8993) (w 0x12ba270c5b109c1 0x1a5418644af8b5a 0x26de32789b6861b 0x26f21d4c61f0751))) (q (q (w 0xd141a649bd8d22 0x2c762a18528869b 0x284a5bdc1e3042d 0x14325bfc00d001e) (w 0xf1c1da4b958ef6 0x9b400381aa973f 0x2f5e19a8a2a9787 0x1ea65bf82630f51)) (q (w 0x158a5bfc05317a5 0x2825edc53b0eaa 0x150c4ba4bff83c2 0xb4c53f4c0d92c2) (w 0x30b60ef8a609843 0x4224bc4970aa1 0xfe44894551833e 0x2243ab4c319002)))))) (q (q (q (q (q (w 0x8dc6104c418116 0x334c29f4bd797ae 0x31161cf84a69843 0x24ca515cbd71455) (w 0x15ca5ebc92f0bf2 0x16841c34c67873e 0x32360e78216870f 0x303a656c3970071)) (q (w 0x3a41504cb5848a 0x32fe1308b209977 0x19da3c8c7910ae5 0x184460d4cd38b42) (w 0x78c17a4ce78b42 0x2d7e5198b5e99eb 0x2f6a67fc1d90af9 0x1b5c3924d058342))) (q (q (w 0x217418e88ac9a23 0x349e56788689a4b 0x31c417c80550269 0x34ae2a186369a53) (w 0x2042696c1d91985 0x2742408c3470686 0x75c4444d2f8d6a 0x5f412187f09a63)) (q (w 0x34ce0ef833482fb 0x984441802b0541 0x2ff405e82f29107 0x72c10f8c4104be) (w 0x1e9c0bd880e9883 0x13404680250546 0x87c17c87f110a6 0x5ee11c81cb1882)))) (q (q (q (w 0x218c5688a1f1995 0x219c153851517b6 0xa5c68482c514f6 0x2b46515885105ea) (w 0x11c42e84230d45 0xc1c418805b0262 0x28fc5ba86bf0d62 0x7ec1e0852d06fa)) (q (w 0x10fc11681f503e2 0x199c3ba85c30b82 0x2acc51c86b50bc2 0x1f143e587cd1306) (w 0x2afc31b80130f86 0x1544368acf0eae 0x16042c1859b0736 0x147c2a185130afa))) (q (q (w 0x19fc430884b10aa 0x214434586890d0a 0x444434886b1456 0x203c2388cf2808f) (w 0x341c023884c80b7 0x14145ed857d10c6 0x18e43e18ab30bbe 0x2b446648acf00b6)) (q (w 0xbe4638824d052e 0x1a24342867f05ea 0x29ec43387a7054e 0x342443482c510d6) (w 0x11e6998a2b10a2 0x331a02dc1711061 0x5c651588510426 0x20c4096812f0ead))))) (q (q (q (q (w 0x86c11c87f102ea 0x67c14b82f302e2 0x11c54681cb10a6 0x85a0b8ca2b10a2) (w 0x2a340e5817102f6 0x11e5158851008e 0x5c628883730a79 0xa8a023c047195d)) (q (w 0x192a0bac027004a 0x3c20bdc38f071a 0x98430a41f1891a 0x7ee11d821683eb) (w 0xcca179c1e71995 0x79c2be4047808e 0x11c60d081fa860f 0x2922342c0eb0541))) (q (q (w 0x1f8c51e4047808e 0x19aa35fc68f0c9a 0x1f4c3bac4a31776 0x19443f4899f0ec2) (w 0x1f1630c86be8f4f 0x1f2e328899f178d 0x192a4c1c02d10c9 0xa42524c647113e)) (q (w 0x10dc2ef4abf84ae 0x1d3c1f144378c9a 0xb2c3244ad19802 0x28e439487de9777) (w 0x2f1e3478b6d133e 0x22a2620c1cb18e1 0x82a663c917032e 0x16cc4ac498d931a)))) (q (q (q (w 0x29fc0644cf38b6e 0x6fc3c687d694ff 0x177a3c6c5b30cba 0x196428380af0f1e) (w 0x155444b478f84ae 0x6fc2d98afc9a0f 0x24d257eca2b0cba 0xbb269ac913073e)) (q (w 0x156c3814d378cba 0x2bc582828e8e07 0xc6c3108507032e 0x11043c34b0584ae) (w 0xe040db8553077e 0x14bc2b985e30bbe 0x6fc58282070a56 0x289c2db86550a0e))) (q (q (w 0x1ec43888afb134e 0x65c12b828f0e1a 0x23323c3c31b0c46 0x2572582c6590caa) (w 0x35c40f4d398c46 0x32465158c909a77 0x22aa672c5b119c9 0x35c4124d3b9a76)) (q (w 0x5a44004d3d832e 0x65c6484d3f82ca 0x8244fd83de9a83 0x323e64786da93f7) (w 0x350e45c819712bd 0x3516401816d10c9 0x1f226a3c4050ba9 0x2b123e4ca2b0d22)))))))) (q (q (q (q (q (q (q (w 0xfe1058207007e 0x286c3598b81051d 0x28ac4c042db85b6 0x35260b388229303) (w 0x74c66b4d4b90be 0x35360e98d0899af 0x28ac05482550529 0xbac02181c69a9f)) (q (w 0x426a8ca2b05d2 0x24926a9c0e301ce 0x11a6aac93509d6 0xc7c0234d578626) (w 0x18dc2908c909ab3 0x267c36d87c30e2a 0x12643354d5b9456 0x1ec451c82eb0bc2))) (q (q (w 0x1a0c345867d140e 0xaa40cd44998d0e 0x16f419681b10d86 0x1bbc372879d0b1a) (w 0x10c1e281c70dd6 0xbac174866b03fe 0x146c39786b90fa6 0x177c21b87b91566)) (q (w 0x1a1c341868b0cfa 0x24ba0c1c18305fe 0x65c4ac419b8c42 0x6c610587d71166) (w 0x1b963bb869513f9 0x27f62dc85b31231 0x2ba626c6951899 0x23dc59d4d5d8b0a)))) (q (q (q (w 0x11ee23d883d09a6 0xcd26afc00b04cd 0xd545d94d61847a 0x17c26b1c347068a) (w 0xfe45364d6584c2 0x30fc2524d678d22 0x68420e4c3f8cbe 0xbec15d8016883b)) (q (w 0x187430d86890cf6 0x79c05042bb8c32 0x2843fe4d6983d2 0x1ac204ac3eb012a) (w 0xfec2c54d6b860a 0x35b60dd85708b17 0x81a6b7c4c30a8d 0x17642254aef95de))) (q (q (w 0x17e43008ce29ae3 0x35ce615877a99c7 0x34342e183fb12ed 0x5b442d43fb8b5a) (w 0x31b427d49778ffa 0xadc15686b098db 0x35de0eb82f49aeb 0x27742e185ff1719)) (q (w 0x28e435a83bd0cd2 0x1ca4395872d154e 0x193c17f87770dca 0x27ca1dec5850b4e) (w 0x1bc04a46e5825a 0x18bc315878a812b 0x1cae05187fc8c5f 0x14aa3c5c75506b9))))) (q (q (q (q (w 0x13b44914b8d832e 0x24bc5eb8ada9af3 0x243a6bdc9330ca6 0x143c4944d7d89da) (w 0x24ba6bfc6230336 0x24c44e386190a1e 0x169c31783bc9b03 0xef617f85850d02)) (q (w 0x248a317c7810a55 0x4942134781873e 0x361609289229b07 0x1f7c5ba83c10b81) (w 0x17fc1bf8c2b16d2 0x2c7431b863b0c02 0x269c3978a391326 0x1b6c5b68a1b0d6a))) (q (q (w 0xbfc329822f0f92 0x76c10d422f8a86 0x29b62d38a6c8783 0x2dd258ecc971841) (w 0x2abc1744d879aea 0x4843514d898bbe 0x36360b788dc9b17 0x19226c7c5550c8d)) (q (w 0x11ec0844d91891a 0x249209ec13d0292 0x1b0c24e4d9382de 0x36560b3881e893b) (w 0x226a6cbc16b0ff9 0x24aa6ccc6db024a 0x78c68a4d9b839e 0x226c36d4d9d925a)))) (q (q (q (w 0x248c2d88d989137 0x28ac27484e5121e 0x6ec17f86950ca6 0x363646e8d8d124a) (w 0x77c6ce4d9990b6 0x368627289229b3f 0x1ae41768da3824a 0x367c2c2856f0f2a)) (q (w 0x1a1c4e4816f124a 0x17bc28285111b32 0x237417f86531456 0x366c2b281bb10b6) (w 0x8ec6ce4d999186 0x36346cd4d9f925a 0x19a26c6c8c310b6 0x1dda3f1c5850fc6))) (q (q (w 0x15bc140850b1ae6 0x1ae455382e9062a 0x19a43ee87d30e5e 0x188c4948d9f0b0a) (w 0x17dc6c686871392 0x28ac43b89271b32 0xbfc34a86531156 0x230c6cd81bb11ba)) (q (w 0x159c36d4d738bb2 0x24c46bd8bd70cd2 0x1a5432986611456 0x22ac0cd88dd05fe) (w 0x6ec2d7830c8acf 0x3674107853a9b1b 0xc32107c92914de 0xc3646181bb0b4e)))))) (q (q (q (q (q (w 0x159c1868d8d041d 0x1c6435c8aad0fa6 0x145412b82e90e3a 0x15946b9892f0336) (w 0x22ac51581bb1b36 0x230c46e82ff0ca6 0x248c0928b4e841f 0x2492186c39b075e)) (q (w 0x35ce0b7856789d2 0x8843bb4d8d952a 0x1f741c2872f0baa 0xd741b78669132e) (w 0x16542f78b6b0bee 0x194c530850f0b06 0x14aa1b7c2ff0d2a 0x93c25f84bd0a8e))) (q (q (w 0x85c4c087a7031e 0x248c4d38221024a 0x1414272868d189a 0x24c443b88f50bde) (w 0x36340b789251252 0xbfc42d88f706de 0x366651586530d2a 0x18dc33485411569)) (q (w 0x1f0c3e98221156b 0x36642fb899f189a 0x28ac47b836f1b1a 0x216c17f86950ca6) (w 0x8bc626436f9262 0x16a434a86531456 0x2c84282850f1252 0x24c451a836f125a)))) (q (q (q (w 0x22ac43b892711ea 0x2f3a117c8dd0cc2 0x5ac1b7c7fd0826 0x5bc4928c4d0442) (w 0x3634515865310b6 0x12346c94d9990b6 0x15fc1e385d29b37 0x156c1ae85970476)) (q (w 0x366c324864b0c16 0x366415382b1103e 0x2926ccc85b11ee 0xe3c01a8d9d80ce) (w 0x123441e8b230c8a 0x59c3fe881f02c2 0x24b462682210462 0x194c42d816f124a))) (q (q (w 0x12342814d9f9456 0x1ff440f84b319f6 0x1f4c11881670cd6 0x17dc305899f189a) (w 0x23dc0b789251b3e 0xbfc34a86531456 0x3542118c92d10b6 0x1414375852b04fa)) (q (w 0x19a42c1857d0d86 0x1a343e986b9134e 0x194c515899f0db6 0xaa415782ff0d2a) (w 0x192432585f70a82 0xa9c158881f1b36 0x24a46c68d990462 0x216c0f68877124e))))) (q (q (q (q (w 0x2f2449642319256 0x2d843e98597121e 0x2dac2fb835d0cd2 0x143c2c1842f194a) (w 0x23dc117823114c2 0x1a5432988ab1456 0x8be49588dd05fe 0xd7c1ee809507c5)) (q (w 0x79c487899714c6 0x2d842ac87d303d2 0x160c1cd835d0cd2 0x15f42c08b6b0bee) (w 0x35fc494842f194a 0x8bc34389c90c46 0x1a5432988ab11ee 0x8be49588dd05fe))) (q (q (w 0x1c843b0830d0acd 0xebc491812505d6 0x28ac2898a950b02 0x24bc12b82ff0ca6) (w 0x1424627877a8463 0x2afc1758d7b0036 0x4e438c8ab30f3e 0x1984515887711ea)) (q (w 0x95c0cd82ff0ca6 0x16f43cd401b925e 0x19a42218383078a 0x1ddc31c8637147a) (w 0x6c39487c30fa6 0x23d44988a3517ae 0x1a543298661124e 0x66c49788dd05fe)))) (q (q (q (w 0x1c54648401b9156 0x14142ef81830f72 0x2e4427485f71732 0x5bc4928483173a) (w 0x194c33088f70aaa 0x24bc12b819b1256 0x35cc48741838a3e 0x60c49685ab078b)) (q (w 0x28920c1c92b0462 0x12343258a6f0b56 0xac440f816f124a 0x147c00d8183054e) (w 0x22ac49588dd0462 0x26040a987308037 0x1a5432981539456 0x66c42d88dd05fe))) (q (q (w 0x60e455892f04ae 0x1bac2ef8aaf1aa1 0x160c2be86c30a0a 0x17dc4cf87d30cd2) (w 0x207c6c9848d0c92 0x28d415782a90562 0x249c00d8183054e 0x1a543298a2b10ee)) (q (w 0x24ac42d88dd05fe 0x22ac49782570336 0xf1200dc1ed045e 0x140a117c8dd0b62) (w 0x19ac118c46b0966 0x2dac2fb8cfb134a 0xf164cf87d30bde 0x107c221c1251889))))))) (q (q (q (q (q (q (w 0x243c27285f51246 0x24945b68a6709d2 0x1a543298a2b02de 0x188c2b2851110b6) (w 0x8bc46e88ab1252 0xdf43a9448390b6 0x129c1f183df01b2 0x2eac25f84bd0526)) (q (w 0x63c0378125073e 0x243c10b821b1246 0x299c11084e909ca 0x2db462687150e9a) (w 0x28ac49386db0d1a 0x176442d86950ca6 0x33741208d968acf 0x16f647b85551782))) (q (q (w 0x4941cf8bb90ad9 0x141420f84e51246 0x161432985ef0be2 0x134c01a835c8dd7) (w 0x33ec0338503014a 0x88452087fd107a 0x1ddc40f816b02c2 0x19a43ee872f02ce)) (q (w 0x161437585f70c16 0x13a448785bd125a 0x23dc6c985671392 0xbfc34a86531156) (w 0x13943c0456790b6 0x13a4285890f168a 0x30ac3e9877b154e 0x29bc2c28b790cd2)))) (q (q (q (w 0x1234324864b0bee 0xaa4158881f1b26 0x147c2b382a7146a 0x249c2ec822f0906) (w 0x1a5432988ab10ee 0x6c42d88dd05fe 0x159e6c289808907 0x5bc49285bd89ca)) (q (w 0x66c17f86950ca6 0x24a42d7892f04ae 0x1bae455885b11ba 0x192453785f70fc5) (w 0x207c6c9848d0c96 0x60c1538a350562 0x66c375851f045e 0x28ac107801b0906))) (q (q (w 0xbfc34a86531156 0x6e42d88c311ba 0x216a0c1c22f1255 0x14c4f9420f8ace) (w 0x2f605e821b19fa 0x8be5a38bc1080d 0x120e51c8a670ee9 0x56a2b3c18f042d)) (q (w 0x28ac17686eb9412 0x6e519801a8eeb 0x90448785ab1259 0x5ac49287fd09d2) (w 0x1e0642d88dd02de 0x1acc610818f0f3d 0x8bc38e8cf71262 0x60c49682eb0a1e))))) (q (q (q (q (w 0x2a5449185ab024a 0x249427484e5121e 0x22ac51588f702de 0x1e0446e82ff0ca6) (w 0x230c00d824d10b6 0x1a8a0c1c01b04d2 0x2e1c1ae422f81b6 0x2d1c2058411090e)) (q (w 0x52401a8c5484d3 0x30c05d8067020e 0x83c5208267017e 0x24943fe883d09ca) (w 0x23dc0b7816b02c2 0x1a5400d824d0ca6 0x216c46188dd05fe 0x216c46e8d950306))) (q (q (w 0x30445f9401b9466 0x2b220c1c5a10cee 0xe442ea47818bee 0x2e45e947e3872e) (w 0x23dc0f181e9029a 0x282600d89330cee 0x1cc251ec0270359 0xb7651582d705ba)) (q (w 0x1f0c520c1b70c6d 0x181e2208606955f 0x2eaa5b0c55b19b9 0x293451a4b91940a) (w 0x33ec2814a4d854e 0x28225dcc48d0c1e 0x58441e84d50472 0x5bc492816b0ffa)))) (q (q (q (w 0x6c49988dd10b6 0x28260948b7c8037 0x2bfe515865915fd 0x267a5e4c6090ce9) (w 0x153419f4a95952a 0x6e519801a8a9b 0x19644958ca3125d 0xa241744c4f8cba)) (q (w 0x2d2a6a8c20719fb 0x29bc6c7864b08a2 0x114649488f7125a 0x2d2e42d8d9311b9) (w 0x18ea6b9c5b91449 0x160c2a0866d0462 0x1ff420985d30baa 0x8841158229125a))) (q (q (w 0x267c62687c30fa6 0xbfc34a86531456 0x36160de86a28463 0x272451a8d730461) (w 0x223a6c6c8dd1262 0x28ac6a84d979ae6 0x1adc13f815a9aa3 0x28ac62687e9041e)) (q (w 0x49417f86950ca6 0x2cb26ccc85b1246 0x366e4968a6f0826 0x161457ec39f15f9) (w 0x33726d2c92b1b3f 0x23dc4968a6f1782 0x160c35d4bc19252 0x361235dca61085e)))))) (q (q (q (q (q (w 0x56c1768c5101b6 0x1adc35c824f04aa 0x1fa436d820f1b32 0x28ac43b892711ea) (w 0x49417f86950ca6 0x140a107c85b1246 0x156467d835d09a6 0x35fc2178c270c16)) (q (w 0x24a40cd848d11ee 0x366c6d288ab0c46 0x494040820f0c46 0x13942748923121e) (w 0x58440f87fd107a 0xbfc455816702d6 0x36346cb885b11ba 0x230c5a5888f1266))) (q (q (w 0x102c02b420f8036 0x14bc1c0855299bb 0x353c4c045538a56 0x28ac36d871504aa) (w 0x36362a08d469b0b 0x354637887191aa1 0x1ddc140828515dd 0x194c5158d510e52)) (q (w 0x14340c9428585fe 0x1a8c35686ab0ef2 0x2a8c1e8835c95df 0x143c35d4d998ba6) (w 0x28ac52e828e8d77 0x366e2878b2094bb 0x29741268257125e 0x1a1c49986531156)))) (q (q (q (w 0x16dc49485b31256 0x1d8418688849b4b 0x93417487211b4f 0x194c515850f1b36) (w 0x16cc49589331186 0x16e448785b71252 0x36ae00d8da9911e 0x1c7429d89931591)) (q (w 0x95c6c482e90a0a 0x28ac6d5892f17ae 0x1a4c46186531156 0x24a43438933124a) (w 0x24c400d888f0b6e 0x36ae23789f89593 0x230c6d2818f1591 0xa3a564c01b111e))) (q (q (w 0x312c126830d1572 0x2ae64998a2b1b36 0x324438684991af1 0x2ae44978bd704ae) (w 0x7fc49886871266 0x230c4558ac90376 0x24a42d9892b124a 0x223c2dc890f0b6e)) (q (w 0x36435644998036 0x81414a807700f6 0x1c743bc8a270d66 0x362417485090e3e) (w 0x36a44978bd704ae 0x22ac515887711ea 0x1a1c46189330ca6 0x6c44785b70b66))))) (q (q (q (w 0x4946bc4ac99262 0x80c14187751af3 0x230c49986531592 0x223c2dc890f124a) (w 0x22ac42d84990036 0x1d8c59989228407 0x312c126830d075e 0x24cc3298a2b1b36)) (q (w 0x1f4c261866a9593 0x95c21b8ab30b1a 0x2b244978bd71af6 0x35d43bd879d0a12) (w 0x249c24c82030376 0x230c32988ab10ee 0x24cc492869310b6 0x16cc49585ad0d0e))) (w 0x16e448785b71252 0x80e498801b111e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(11,95791385696512750625230446789075657602576056309899298),(13,117660227911855),(22,133606435250206),(31,27587070081730625922346102322659392353519133671430),(35,516126),(39,96768768655499),(43,8707921672962785788108),(45,85766269288473),(71,113261375783055),(72,9335146994218279608473),(74,963867086676434959),(87,13355929156955920621615),(90,126033542186047456325828627),(91,7969948304129068834952),(92,120956816351372),(94,7895999193299775840398),(96,981896331680506002),(100,11677450286),(138,104576031414278396255133725),(155,119859250954395),(156,3383607),(158,557128634059094674256763715724),(169,21270122678717396415516813720818171935),(170,96718677800186443045756969),(184,8634121186418619629703),(185,85772108308510),(186,101167351849095),(187,85771571437598),(189,136903225057464),(190,869292041371369497),(193,1139543209896444061),(197,981853444753825822),(198,1819509228529057826),(201,108203325463027739284398121),(204,1094504467595583690),(205,133055269232695),(206,10847144912192706764806),(216,50183103494235256947628264095243165710),(225,896305464738879200474060775435),(226,1342104577880973322),(227,1342130966160039946),(228,1342130966965346314),(248,75263934283242612441890950),(250,9298262511619103187123),(253,132502896591014),(257,5111781306087448438103432459943984),(263,1135024766727962806),(279,963137299869344482792256454666),(280,37388878126627524564205742632028536879),(301,1094503917571219657),(302,11289920815357093109778),(308,616567590700032047328494035089),(322,2535595863433667105373334754680874),(349,20106987307928805207888022819974799394),(351,9150404751430072582169),(365,2152261491714559003093909136361344430806229030),(366,2596440616364395971932587259289622),(377,139104865894577),(387,129207784317098),(390,7018295619367111311143578477486111),(394,11585118260682304167978),(395,71948197688348574202777934867376496682),(396,27808651491856696255627278),(413,3724374189013255132143877580911734081615675398),(415,3652689535766555082758),(421,34346715893769085497495991580828807711499473190978),(422,626471110829865676385589772492),(423,1139544311555875029),(434,1468216364308684806),(435,1468229558448218118),(439,8892389113149856808976),(440,138555109933185),(442,138553499058305),(443,1035941177416278150),(444,569515289851756770775348134022),(451,139104395591710),(467,6775141881294957427093696311558214),(468,38689869460746876463071270),(469,2596440616365539814190241200594973),(470,307042076882518961542083969090),(472,136355549880529),(473,75264155684704996470218931),(474,981897982156300426),(475,1053962173398212746),(478,11693407059938571657924576191812237569196810436642),(480,1058442681200525451),(481,1639378441600868433),(482,1489754799553632993318004354443249457819764834626869624888),(485,2842927),(500,1035929081647349934),(503,13577366650333038239821),(509,61151870920151990288516444850930188335),(512,1085484072456282306),(513,1099011914909573333),(515,1085491219483205826),(518,134704335896755),(523,8265082710607321956496),(525,1080987069898670224),(526,130307631538351),(528,2332724719933924086383570313297926),(530,1522279352254496851),(531,1522266157712302098),(532,1522279351851835410),(535,1099011915513610422),(536,12322934001327489499150),(538,124524082295756912920952912),(540,133055739748507),(545,856691383370994500845236084767),(549,1089973376754573478),(550,67707520608741791831752735),(552,9187442420194495823974),(557,111225787599529900205940815),(568,1085494516071653546),(569,9187518998433074962585),(573,1013431426757107740),(577,69290938346567771455082516362423664666),(579,1121515617918664857),(580,1121520016837673154),(587,297137347494842340577020018722),(589,871548477821471322992663986251),(590,277331515939669825596508405794),(598,15033565249),(599,911186135677808726171221499951),(610,139104597319899),(611,1139532216458084546),(612,34156139369243293977493518),(623,1135030266232520860),(624,309519165923820841466545766479),(644,194620672491619),(645,194621209362531),(646,194621209395299),(648,15705358563),(649,16242229475),(650,16242262243),(675,299613227610234533880162320418),(678,299615645535728280230399393798),(679,13282160193960348811304),(680,7158160955549590634634),(681,59822521210100598451419113466395688998),(691,96768768688167),(699,931007378823608075322500382776),(709,911162559152462536124746440781),(711,307042076882518956593744773186),(712,1639378441600868428),(734,37388878134055467031372925189937840159),(740,16980541617),(761,9003029036946714148894),(769,297140974714950986839901093940),(770,13724936101522781667380),(771,13724936103172250427444),(776,136355885498604),(791,2596450522304369877811092978647078),(801,131957033476281),(834,968375087236792467),(838,15643415502336132235326),(849,14351864145614343323654),(850,124826092376219787238916138),(851,14499438098204019736582),(852,14647012050793696149510),(853,1747451634491129890),(854,14942159955973048975366),(855,15089733908562725388294),(856,1842027226665910306),(857,3449143),(858,3481969),(859,3514655),(860,3547451),(861,63143259007218831964435853726870093884),(862,1769969632627982370),(863,309521584181337987089231757372),(864,3350799),(865,1787984031137464354),(868,3318039),(873,1121530462063755417),(874,10589007626139715092542),(875,1805998429646946338),(876,14499591248083033849922),(877,15938563407515485061182),(878,3187043),(879,3187015),(880,102816082608267),(882,7896048723000072159366),(883,55501394696090505583584120917939585054),(884,1085495615515713566),(885,11621728006658089730062),(887,3350827),(888,3383599),(891,11179303436498420744254),(893,3547439),(896,129200267509790),(897,626472924513770035003550081218),(898,34458075451054643992657938),(899,3219763),(900,129200737411102),(901,94907281323600021660590106),(903,93998041037983202765258790),(906,3547447),(908,3383611),(909,2580783),(913,13872496542762679066649),(915,124804368777350),(917,7896143309036734971920),(919,3547457),(920,2596450522304369688634067220054038),(921,282281160255261593010564563010),(922,3285347),(923,1058448728514674830),(924,3318087),(925,1085497266327126161),(926,972895731105456151),(927,3318091),(928,133606435250378),(929,3318099),(931,8597119583838369095820),(932,3088719),(934,3481935),(935,3514703),(937,34458075586179676921987090),(938,127008761258150),(939,80273610948638),(941,3383643),(942,37783396492997435614281784),(944,3514715),(946,1080944184179867760),(948,120409074057373),(949,9335137998014409965762),(950,7626502960197445134178155145658417),(951,12359895057215832047678),(952,1053922586415644778),(954,302075505649831975439258796046),(955,11806479192865622130736),(958,101167352135815),(959,1121528814205984976),(960,113648066997780350145314872),(963,163354646046384696539016463816118745096239),(965,8523413692131522920614),(966,267427389981714209233359462414),(967,2393611570080613610831851221868591),(968,104878816352577855496470570),(972,1085494518957662409),(973,277331515939669829996165791810),(975,11437526296992653131814),(977,767558491468922935149192429615),(978,3088753),(979,330784038566516350809177764173717298446362),(980,601696894284350887331099623488),(983,174245343505418383557792881452535511523390),(984,3416435),(985,2596450522304369688636266511745066),(986,20273120413575898894542489486824357914),(992,309519165923766777377276010522),(994,37783396492997435882717244),(995,302093037066712479041694851134),(996,15643401989337891323963),(997,2596457949944826978037176868519996),(999,1090000867430719627),(1000,601710194387062244390360170690),(1002,2596457951153826584636897041563708),(1003,91277847263391892245962766),(1007,2329632686237818421138839405581404890183520599456237453346),(1008,1121530462130938039),(1009,132504641470601),(1010,1139544312227061939),(1011,2842959),(1012,15790989454925808648254),(1013,15033958544),(1017,9335147005764091469978),(1027,8929021365024385925136),(1032,15772180667),(1037,684627416971264024),(1049,15772115098),(1079,4969507302421418453014713356238904),(1089,1094477526137757831),(1090,15772434634),(1092,102815746990219),(1093,76473745668182069678317762),(1094,1121530463137759433),(1097,2974031),(1098,767558490066970384997175140390),(1099,1044962122311057582),(1100,8929061901822569136274),(1101,2596450522304369688636266511679514),(1102,1085496717980852429),(1103,138554908754137),(1104,136355549880537),(1107,819735405792378934),(1211,14362476641),(1212,121510599155912),(1213,126457662546031),(1214,121510599205058),(1215,108203325463028289376108614),(1216,316949526648482626907777941530),(1217,133606165790750),(1218,131948912320577),(1219,131956428636225),(1220,126450683093057),(1221,93998041037983202765225998),(1222,108505150873358752861700110),(1223,9150621011627119288416),(1224,136347495702593),(1225,3449209),(1226,123151745294361),(1227,1094503917638443206),(1228,977399330331181209),(1229,105565331505215),(1230,13872496542763753201752),(1231,15237587132714522099774),(1232,9150670557827942711496),(1233,129205166907531),(1234,2596450523211359444474287360557112),(1235,3481959),(1236,121510196502728),(1237,13909421559407434383422),(1238,36876702132791713634910270),(1239,14362091585),(1240,15839617219),(1241,128649974784065),(1242,3023183),(1243,37783285803524145908678718),(1244,584374197285134641396436189324),(1245,3547423),(1246,2535581007247054731934273276076046),(1247,11474451341677773570110),(1248,101167351095319),(1249,12886392895),(1250,128657491705979),(1251,136354878636151),(1252,136353804632183),(1253,136354878374007),(1254,747749033136291575730931097614),(1255,747772005198944158732723142670),(1256,13577366650333239574576),(1257,116560246309013),(1258,8965991420966902775942),(1259,8670992151613790937178),(1260,837771247530205330),(1261,1085489020191482032),(1262,14020088512500382261301),(1263,11843386223151964602430),(1264,968384434159337639),(1265,1062978716085379211),(1266,16980541611),(1267,97020798308884142606401578),(1268,1139543212648366288),(1269,1044962122311065775),(1270,559606930624056423382736355374),(1271,1121523864993988761),(1272,1139547611231568050),(1273,117657543196806),(1274,124524082331790107717861432),(1275,3514721),(1276,13282155690358707970088),(1277,2231263150686984742239585045921806),(1278,128656685785135),(1279,12483739711),(1280,2892123),(1281,1135026965348048954),(1282,2842939),(1283,3416379),(1284,21270122678717397559228458738624315403),(1285,13577312604388730871887),(1286,981864992377716826),(1287,3121499),(1288,1134987379708313724),(1289,864771402066083904),(1290,1008886590141939808),(1291,837749804301860922),(1292,247613398103517356856889901090),(1293,15495841549746455822398),(1294,1139534415615557826),(1295,1941697),(1296,16980345025),(1297,1040432131049119914),(1298,15101247566),(1299,3481903),(1300,1117005969500332110),(1301,516155),(1302,12215238719),(1303,2596450522304369688629668636573710),(1304,96768768458891),(1305,1581231),(1306,1117010368218447929),(1307,1040432131183337622),(1308,3416445),(1309,9150593972441799458873),(1310,126456052375695),(1311,14315123807345938333762),(1312,930969599633477189226906132521),(1313,136351656632350),(1314,1049461867137515550),(1315,7158178975446732234886),(1316,1135044011537268920),(1317,1139547611231617208),(1318,626471110423942716876207104057),(1319,106115422945458),(1320,12550815883),(1321,1121530463741853880),(1322,1062978718233223343),(1323,1117025761380720704),(1324,1116998272918937664),(1325,1117015865104982112),(1326,2474746143630839403718395256193062),(1327,1139547611231699122),(1328,1094504467595583658),(1329,3383631),(1330,9187564044324886380738),(1331,3416411),(1332,136352327803005),(1333,1139547611231748312),(1334,2596457951153826598147145362554928),(1335,1121524414682103910),(1336,14020088508102268911676),(1337,309520677191744295698673778750),(1338,136355549806721),(1339,1139543210634641553),(1340,136354475802753),(1341,1974465),(1342,12953510041),(1343,12483674158),(1344,1040432130981970062),(1345,126457662529566),(1346,128656685785118),(1347,1135007723424800798),(1348,9150666030030670061632),(1349,927847088032440384),(1350,12886327359),(1351,15503745190),(1352,1121515618656944322),(1353,14832328853),(1354,1022607993580486223692081053758),(1355,927821796849270862),(1356,1089999759597133854),(1357,8634085096041432768608),(1358,1117025214578606256),(1359,133055269232743),(1360,842274297670213779),(1361,132505715417264),(1362,7342534367140935344304050072412187),(1363,3383659),(1364,2170465435547780508135207559380998),(1365,132506923163790),(1366,3449203),(1367,1020101282462024569019643076649),(1368,3023211),(1369,3383667),(1370,4237653412447230882402102242905430427596980280),(1371,174245343525695839587788004973145590562858),(1372,1544941103023894466934539135604534459517711291744459735071),(1373,12549775403),(1374,111527908360458866317148202),(1375,767558491911644794567556259862),(1376,91580484546663522352119846),(1377,11326598117525976858630),(1378,247607957051741242705001398278),(1379,101167351906343),(1381,1008885487810895901),(1382,7600923318221502128187),(1383,1135043453391888414),(1384,21270102388880153671922322583323131918),(1385,747749033136291575730863915022),(1386,1116976274834137143),(1387,1008889885857407005),(1388,747749032988717620942164279310),(1389,916112505662633731795905372215),(1390,129207784136843),(1391,129207784259693),(1392,129207783759915),(1393,129207784038539),(1394,1058466323318267982),(1395,1139543212648317098),(1396,111834677768453349784174642),(1397,101252260268175301039226928),(1398,9039913523944877555868),(1399,267898457993629714420432542402839656134277001625288710),(1400,864757652734271518),(1401,1116999922856960055),(1402,1008892084880662553),(1403,123154966773785),(1404,2596448045517486203315688227454990),(1405,3481963),(1406,267427390608980069483643527194),(1407,11585073225236054728730),(1408,896305464738883709021490470959),(1409,3416427),(1410,128655343706227),(1411,968374537145409671),(1412,16980344941),(1413,117657408643097),(1414,1080977166776803345),(1415,111225898279992691517685777),(1416,9150449786876590481433),(1417,111225640025577860217970735),(1418,3449191),(1419,995414828352340162),(1420,70125667395848190443806784),(1421,7084387452663326171179),(1422,8523413693231168536719),(1423,9298280542512233455817),(1424,1135043461848514738),(1425,9187577558973267247304),(1426,12953518129),(1427,124524082349806705519067196),(1428,2028404386284037923460473700827142),(1429,136352395346072),(1430,16175136976),(1431,1094477526070509718),(1432,75264524642109967362801817),(1434,19949416053143155257720838),(1435,133605831188693),(1436,1094498968359362743),(1437,1013429226861772953),(1438,2535603292889062664220725840937040),(1439,316948317316753594907674402878),(1440,76473708761179823231574216),(1441,127007620407462),(1442,13356005721448725102666),(1443,1121528813870252208),(1444,8523269556600267137170),(1445,15034138816),(1446,16980345009),(1447,12765709902292852490266),(1448,292188912363311109422581432394),(1449,1139539913509396685),(1450,911162559004888583535338201129),(1451,1099011914909311159),(1452,940873120095352194018654560305),(1453,7627097171416302116710106792591401),(1454,2535581007851665260734022372622370),(1455,15101075502),(1456,75264524615080672010715312),(1457,1094473127419174958),(1458,1121523315976626377),(1459,9150666051479267909830),(1460,2535600817311215543840439949131810),(1461,133605831123122),(1462,15348267597156779409470),(1463,70126220951343373106135234),(1464,2596457951153826611659595391402046),(1465,21270183535852147602715405446701342782),(1466,15052993570294320398402),(1467,1139544312227045589),(1468,41376602824879613195339986905502023728),(1469,130303940485286),(1470,2596450522304369688635716151885850),(1471,7158129430351393734795),(1472,12953452601),(1473,911162558709727166456853553200),(1474,21270122678717397559228458738624315423),(1475,9187573055923462799573),(1476,136902151110809),(1477,76171514204273961841959128),(1478,886400735498763035597200613423),(1479,16174817425),(1480,11621863147635481206815),(1481,108203325476542386793103430),(1482,224308023345251),(1483,12802616914984861286462),(1484,70126220951341723301773506),(1485,9150666051479267770566),(1486,1121530463808970968),(1487,981899631557959818),(1488,777463220266303735857462722591),(1489,1121496923670519958),(1490,16711688345),(1491,129758144053347),(1492,104576695564619044209549341),(1493,12765561280205473407007),(1494,134156726853715),(1495,9003105606939157643476),(1496,9298276039462093471922),(1497,9298276039463033012434),(1498,13097485548602093813766),(1499,72846451646454874102145218),(1500,626472924550591456758220398737),(1501,9187577545776577298584),(1502,9150449852305653301398),(1503,136905372786896),(1504,75264598402058064682156134),(1505,8929260061856313491623),(1506,132506990280785),(1507,93547250088518151465653268542511439294458527759171618),(1508,139104933011676),(1509,1581113),(1510,316946806196426601916638249030),(1511,132506923434160),(1512,129207783759947),(1513,7158129430352400441490),(1514,262474119589653374185372729350),(1515,1135040161366614133),(1516,111227706128470859347460176),(1517,1117024664487215270),(1518,132506923630768),(1519,1581105),(1520,16980467932),(1521,9335169527061367455956),(1522,827042477755675723274213998664),(1523,1121523865061171353),(1524,139104395952333),(1525,9335146996966455050434),(1526,1139540463869247693),(1527,129758144512187),(1528,1089973926376136874),(1529,1139532215182966941),(1530,15827882929327587393616),(1531,133053457809578),(1532,1139540461520175261),(1533,127006881423459),(1534,842273746773524627),(1535,936845490993111182),(1536,129359785610246975551922238),(1537,1643868843061608482),(1538,972895730300797011),(1539,132506923434129),(1540,132506990543019),(1541,16980345037),(1542,9298276032309361516649),(1543,136902151168176),(1544,132506990485680),(1545,74962256293718162583216328),(1546,133603213631642),(1547,792719855811936392),(1548,139104933011692),(1549,16980541681),(1550,9187573052624927908041),(1551,9187564044322335940742),(1552,8523413693231168536710),(1553,16980541675),(1554,86321998758033),(1555,75264192600716640590872729),(1556,8265136760399987286172),(1557,123616834470152191827386402),(1558,1094504467595583665),(1559,1581201),(1560,8265069165717538734161),(1561,93698576846899878155403302),(1562,34712091304463106888794960173574668351694030045250),(1563,122105197422657604107534370),(1564,1121529913046393045),(1565,930969599633477182630171967541),(1566,8965991420965225054342),(1567,227808473021303582470382632986),(1568,12550791315),(1569,12765561280206010277917),(1570,104576584884154602153959450),(1571,511825890460695956644882892534924610175072),(1572,91280208662807758449795086),(1573,1094503917571096746),(1574,2535603293493414690876323151675440),(1575,1139547609284698171),(1576,117269494144196338226946082),(1577,122407096840658888262115334),(1578,1013431425616593053),(1579,122105197422654854925770786),(1580,133605831155925),(1581,792729752825897095),(1582,100062068219958),(1583,129205167055002),(1584,819738701575233590),(1585,120408737693750),(1586,132502896590990),(1587,896305464738879200475201789994),(1588,11745411214),(1589,8670987648019868237962),(1590,517287686348098951916674426899431129055312),(1591,896342341883292443312474710090),(1592,12550750355),(1593,74962293182699961126068424),(1594,123155772080193),(1595,1117025214578606255),(1596,1008892084880941087),(1597,7158142941701373878410),(1598,8966135548799832473746),(1599,1040432681274695830),(1600,132506721845419),(1601,8523413684433464967302),(1602,1008892088102420545),(1603,927825092632232001),(1604,1040455773166624934),(1605,9335151502766045298844),(1606,129204428857510),(1607,2596450522304369688629668636606502),(1608,93696104969681552993083430),(1609,16174817464),(1610,21270041417842830534735921893435899942),(1611,127008760782983),(1612,111229772163807114817273904),(1613,16616688732437931827063051094646210566),(1614,1049448126262599814),(1615,9335174031210079281335),(1616,1121528814205796553),(1617,139104933011691),(1618,129207784546474),(1619,79170139185167),(1620,113259361722383),(1621,123159128309838),(1622,128103306305670),(1623,1491007),(1624,1135039056150757441),(1625,864770299802419231),(1626,136905372475575),(1627,132506923581610),(1628,85768417058846),(1629,968375087236792473),(1630,927847080649941007),(1631,9298276039463032807607),(1632,8043645166094993940544),(1633,873801143859667114),(1634,106665178693807),(1635,8486430115490425069607),(1636,139104865894635),(1637,139104865894636),(1638,65289373645952675547840646),(1639,8892204438074390962322),(1640,1116998273120755879),(1641,16980517084),(1642,127008760971335),(1643,139103993348283),(1644,139103993348271),(1645,12550791322),(1646,596758434229898203642755399825),(1647,1139543212648366256),(1648,224308023312483),(1649,309521584144385946649568280610),(1650,12322906976431257542726),(1651,139104865894641),(1652,12550807706),(1653,12953518255),(1654,12953264191),(1655,819735405792378943),(1656,71032730812578761746538634),(1657,128658296397871),(1658,15906332850),(1659,1040455770549117063),(1660,6899875013318856024094),(1661,1013426478418247825),(1662,6368978708884040945955287148609575),(1663,1062978719843836079),(1664,1139540462124204226),(1665,1139525618113200299),(1666,9150666051479267631279),(1667,9187564043226314096814),(1668,133603213631658),(1669,132506923581615),(1670,111225898279992691584794671),(1671,911162559004888583535338512432),(1672,1427696060947824674),(1673,134705611301043),(1674,1121528814205984944),(1675,79169199521821),(1676,105563317608478),(1677,83569393803294),(1678,21270122678717398186620440669262929967),(1679,83569393516561),(1680,104576584884155152513753114),(1681,8892285521561663324305),(1682,119858981978175),(1683,1135043461780512798),(1684,981896331747737756),(1685,930969599633477189230731780152),(1686,1058452577610760367),(1687,15680295474736128458800),(1688,102816082534539),(1689,1581227),(1690,8265123242997524987979),(1691,94904624722236330264051738),(1692,1089997561647743031),(1693,963870386016215063),(1694,69518842685763405895426071),(1695,123154966241305),(1696,767558491911829442152278450223),(1697,9150620988537844391975),(1698,128652524994657),(1699,1085495067438088337),(1700,1008889885857685535),(1701,123155503644737),(1702,133606434889911),(1703,93696104717477773628891155),(1704,68623870031030904466285700242878095402),(1705,968380582781444234),(1706,15033172058),(1707,532543),(1708,516143),(1709,1427413770607984346845389361307795174537494583),(1710,109412398870107956040917039),(1711,102266796662923),(1712,12953444497),(1713,138555110088899),(1714,1099011913835569335),(1715,20771662180298961502433189843016482833),(1716,130306087723150),(1717,123617277192009961460531234),(1718,109414096011096783904923722),(1719,20771641865699894035115448613267210274),(1720,837770698042949747),(1721,123709420331055),(1722,15089981642828732096546),(1723,102816284008587),(1724,963884123670437915),(1725,7505115548278825726668077567270967),(1726,14698594382),(1727,1058470721364090935),(1728,1117021915439612023),(1729,102157331184271755212709906),(1730,2596450522304369679628517232656403),(1731,2454419175439955638654474631176226),(1733,963137300016918435382201303046),(1734,1085481321462112361),(1735,1121530463808970936),(1736,1121530462734844057),(1737,123159664140319),(1738,117657945251871),(1739,123709420847215),(1740,72845935070059668730036400),(1741,9298276039463637147826),(1742,936845490053587080),(1743,2535581007247460636865639045521434),(1744,15101247578),(1745,1013427567862210587),(1747,8701735620097235687606518301548575),(1749,891353402387167256116585685032)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2242575,get4 s2242575 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2242575 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x32da102cac10409 0x10de066815103c2 0x2cdc21b8169103d 0x8140c7875506ba) (w 0x249442d88ab11ee 0x24a4287889d0d0e 0x243c2d6892d0b6e 0x9342d9892b0b72)) (q (w 0x10146b485d2886f 0x1bc03887fd0492 0x24b45158d9b086e 0x24a42d9892b0b5a) (w 0x20f42dc890f0b6e 0x216c49982030606 0x230c00d888f041e 0x18e46d58636880b))) (q (q (w 0x14246bd8ab30f86 0x249c358877b0f12 0x16cc343869310ee 0x2f5c49983010b6e) (w 0x18dc1248d8c886f 0x4e403887c30ffa 0x10dc0c8828f040a 0x10144978bd704ae)) (q (w 0x83c45588c31456 0x24cc492869310b6 0x243c2d6892d0d0e 0x24c400d888f0b72) (w 0x172c44b40718406 0x1ff2102c50f185a 0xcbc124840582da 0x2494038832f854e)))) (q (q (q (w 0x83c42d85ad125a 0x2ae2038c01b111e 0x36c5ea432f865e 0x1ec40ad8d7b01b2) (w 0x23d4389870d0d6e 0x2b1224cca2b10ee 0x36406d84c3856e 0x126414a8c910b1b)) (q (w 0xb6416a832f125e 0x6ec10081ff037a 0x23d4101830100e2 0x230c5158877124e) (w 0x216c10789331156 0x16b44968687124a 0x16dc49485b31256 0x6c44785b9121e))) (q (q (w 0x369c38940719262 0x28ac6cd824d051e 0x249446189331156 0x143c2dc890f0d0e) (w 0x16dc49485b31256 0x83c5c0801b111e 0x4e455784368403 0x1a4c3298c9114ba)) (q (w 0x7e40f986871266 0x2e04497825717ae 0x1c411081f90402 0x83c46188ab1262) (w 0x6c447892510b6 0x10141248d4680e3 0x24b4487807114de 0x223c2d685b70b72))))) (q (q (q (q (w 0x249442d820f0036 0x28ac6bc82ec80e3 0x17fc6b741f38ca6 0x19a433689dd0a56) (w 0x24a42c18505032e 0x6ec625857f0b02 0x21dc47a830d03e6 0x24a20f9c6930ca6)) (q (w 0x9340cb82019b36 0x194c51582e9041a 0x36c57742039266 0x28ac12782df02b6) (w 0x36c15684c285bf 0x361416f8295051e 0x1c543f486b7032e 0x28ac50d8b150db6))) (q (q (w 0x13dc33642df837a 0x29841cd858307be 0x6ec16f89291896 0x7cc48780810406) (w 0x22ac43b892711ea 0x1d843a78931111e 0x1b6c35c86fb0fd2 0x286c58a899f0fa6)) (q (w 0x249434986531392 0x15942ec8a2b1266 0x80e5ef820683e7 0x28ac197c929032e) (w 0x6c44788ab1186 0xa542c6828e880b 0x10140cb81bd05aa 0x23d418687411252)))) (q (q (q (w 0x22ac5158877124e 0xc04107801b111e 0x822186c8c31266 0x230c515840597be) (w 0x10de107801b111e 0x126615b8191051d 0x36406d86a30d56 0x6f416c82d502b6)) (q (w 0xc344878081086e 0x249c47a81f30602 0x6c44788ab10ee 0x1fa43b086b71262) (w 0x272436d87150df6 0x24cc49286930ca6 0x2b120f9c8c31456 0x5b411a430d8322))) (q (q (w 0x1dec37f850b1aba 0x8340c886b10d86 0xc8443b89270fae 0xc545b68b030df6) (w 0x194c36d86b9037e 0x80a11aca2b0d26 0x10de0df82039456 0x28ac08e825516f9)) (q (w 0x10de0c884368987 0x1dc03d86a30d56 0xcbc28f84c3046a 0x7cc49581bf062a) (w 0x21dc49388f50bb2 0x83c00d888f1156 0x272436d86b90df6 0x24cc49286930ca6)))))) (q (q (q (q (q (w 0xa520f9c8c31456 0xcfa11ac20d02b2 0x48411a81950322 0x1bec18a84c316fa) (w 0x194c36d86b90e2a 0x2b7c334432f9456 0x194c515899f0fa6 0x36406d833e89ef)) (q (w 0x65c6ad8295056e 0x95c51586db0e2a 0x1ac40c88c908b1b 0x1634284877b1aea) (w 0x249c2b284f70602 0x194c36d871510ee 0x6f40dd85051456 0x13de42d8257065e))) (q (q (w 0x13dc2c6c1bf1255 0x2f5c6bd8257065e 0x286c55681f3125e 0x22ac51589311392) (w 0x230c329801b111e 0x24cc492869310b6 0x2046be407180e2 0x14340db852a83e7)) (q (w 0x1abc351877b0d56 0x81c106807700f6 0xa1c0ad432f832e 0x29bc6a345cb841a) (w 0x4746c546c3925a 0x47437582ee823b 0xa3414481910d56 0x56a375ca2b032a)))) (q (q (q (w 0x1bfe51582d70516 0x83c0b48ba5103d 0x156444b489d924a 0x10bc3058ca506ba) (w 0x27763118d7f1252 0x64408ec11d0d55 0x2df418a8235032a 0x1b6c35c87150df6)) (q (w 0x82a557ca2b0ca6 0x2f2c6484ab997be 0x216c44e80709583 0x194c515889a80e3) (w 0x1c46d1801b1b2e 0x1a3c4e488c310b6 0x80244ec9331262 0x249c47a8565065e))) (q (q (w 0xc042ec888f10ee 0x1bec45584c3113a 0x93450d8b150db6 0x194c498868f16fa) (w 0x6c6cb89c91266 0x216c0388da31456 0x10dc59442019186 0x24ac2e5807700f6)) (q (w 0x2df435b86fb0402 0x249c47a87e90db6 0x223c4558a2b10ee 0x368c00d8d970ca6) (w 0x24c434789c910b6 0x1c410788c31266 0x82c11287fc8403 0xa1c28783c51652))))) (q (q (q (q (w 0x56c49480db04fe 0x21dc49388f505be 0x24ac0de85d911ee 0x1bec3f486b7037e) (w 0x26041268a2b0db6 0x289216fc68f0ca6 0x22ac16f832f8102 0x36411742df9b46)) (q (w 0x56c0fe8294845f 0xb5424c86ab045e 0x1adc38a82df0602 0x249c47a87e90db6) (w 0x194c4558a2b10ee 0x8040de868f1b46 0x24cc44789311392 0x6c0388d9710b6))) (q (q (w 0x65c5e041fd9186 0x806104820d0442 0x289c5b68691065e 0xb7e42d871f140e) (w 0x1b6c35b86fb0b95 0xb2464943c58fd2 0x1be435b815b1a76 0xf14348892d0402)) (q (w 0xb7c177832f1156 0x368c32988ab1456 0x289c106420190b6 0xbb43ba871f051a) (w 0x1bfc17742df9456 0x1bcc37c8a070d6e 0xb7c18086eb041a 0x80419786531456)))) (q (q (q (w 0x22ac43b892711ea 0x14aa100c85b1b46 0xf163bc82df8a1a 0x12345f386ad0a82) (w 0x34ec06d82871252 0x1f4c58a815b0d76 0x1fa44cf8a1b0d6e 0x1764455887711ea)) (q (w 0x14342a944379256 0x2f04358877b0f12 0x249c1058221044a 0x130e31285d910ee) (w 0x6f40ca81911651 0x172e117815a8aa7 0x8943c286ab1376 0x21dc49388f50986))) (q (q (w 0x82c110836f0416 0x10dc348892d0aa6 0x249c47a824f04aa 0x194c4558a2b10ee) (w 0x24ac0de81bb1b46 0x9145e74225837e 0xb246c8860b080e 0x24b435b815b1a76)) (q (w 0x260417586910e42 0x368c3298a2b11ee 0x15041e28a6e86df 0x36c2468be70d5a) (w 0x2c5435b815b1a76 0x10dc37a86f90d22 0xdbc12a8553044a 0x28ac43b892711ea))))))) (q (q (q (q (q (q (w 0x368c2ec86531156 0x6fc49581bd0376 0xdbe5d28d3a844b 0x24b449482051781) (w 0x1fa414a8691032e 0x56c36786b70d66 0x28ac11282d506de 0x216c6d186531156)) (q (w 0x7f410081bf1256 0x24cc10780711b2e 0x81600d888f1186 0x89645588f713b9) (w 0x24ac112832f0409 0x7f410081bb037e 0x365c42d8933111e 0x230c00d820f00e2))) (q (q (w 0x23d43478aae83fb 0x216c4998877124e 0x80649782570336 0xa9c1648d3b157d) (w 0x834110819708a2 0x1c7451386b30412 0xcbc4558a2b0e3e 0x194c5158da305de)) (q (w 0x22ac12b885b1266 0x8143488aae840b 0x249c47a82011262 0x66c42d893310ee) (w 0x806455892f04ae 0x286c27b8aad1af5 0x66c49786531456 0x8165eb89330d1e)))) (q (q (q (w 0x1852112c5bd10b5 0xb240848d9108b2 0x56c0698d3b091a 0x10de5e58abe878b) (w 0x1acc4558a2b06de 0x28ac6d183c50d9e 0x24c4197892f0336 0x6fc49588ab040a)) (q (w 0x223c42d8d970402 0x6c461807103fa 0x11bc27d4071841e 0x806287830683fb) (w 0x1eca102cc330665 0x83e51585b3037e 0x64a1b7ca2b0f69 0x95459486af172a))) (q (q (w 0x18dc1c189f8878b 0x1ec43e18b6d0c72 0x26bc49244519566 0x24ac126820e8987) (w 0x141427bcca314be 0x182432385410a56 0x16dc50d8b15032e 0x16f651588ab0c46)) (q (w 0x174a30accdf1259 0x143c616857b07ca 0x24b4495890f0b26 0x223c2d685b30b72) (w 0xcb21f2c0710036 0x28ac0fc81ff13ce 0xd74306840283f3 0x24b20ffc18f0eaa))))) (q (q (q (q (w 0x160c110822b1a2a 0x24ac0df856f040e 0x100e51585050a1e 0x1b6c58186fb09ee) (w 0xcb227bca2b16da 0x15be5158d510e52 0x2a8c223859f06b9 0x8ac4968b9d1a2a)) (q (w 0x24ac0df856f0442 0xa0452f85f11afe 0xa0630488f7049a 0x1ff45ce86c316dd) (w 0x8ac114892d14de 0x2bec10384030442 0x6fc174871f144e 0x13dc1408ca31256))) (q (q (w 0x24a44558a2b11ee 0x183c20042818c12 0x243c2c9877f1116 0x16b42dc892d14de) (w 0x178a201c92911ee 0x1424223c5df0c0e 0x1ac436e84f78f7e 0x1e0429d456f8d56)) (q (w 0x28222cfc50f0bde 0x2b421386ad037a 0x1ec42ef85e30bf6 0x109e3a18a2b16da) (w 0x24aa2fdc70f0f3d 0x2c22201c5b30806 0x11449185710996 0x56442d46078252)))) (q (q (q (w 0x5645c0829282b3 0x18e6103820d0442 0x16dc323ca2b05da 0x150c30a46bb832e) (w 0x82c29682210a82 0x18562db8015003a 0x24b4105822119bd 0x14bc2a085430032)) (q (w 0x35d43bd850d0a56 0x6f41e286150526 0x249c47a892b0d76 0x65c2db8a2b10ee) (w 0x6fc31c8d368033 0x185456243c59456 0xa3c14a81bd055a 0x249c47a82e90932))) (q (q (w 0x18560cb8a2b10ee 0x24ac30a82570031 0x1bec38a8b15078a 0x1b6c50d8d85140e) (w 0x28ac2db819716da 0x24ac2c98cca8033 0x16b42d983e5125a 0x1856038801b111e)) (q (w 0x6ec31cc59b14c1 0x1bec1e2892b0c8e 0x1b6c38a8b6d140e 0x1a6400c89291456) (w 0x564592820a878b 0x216a323c295054e 0x2ca2089c83d0226 0xbb449581130c0e)))))) (q (q (q (q (q (w 0x93413e85530b3e 0x28ac43b892711ea 0x6440ca818f1252 0x15042e1892c8227) (w 0x298429d8ae70b06 0x6ec0f786bb8a1e 0x44c10782e91256 0x6449483c5031e)) (q (w 0x264c5b68b03140e 0x28ac4cf87a11436 0x191c64843c58d32 0x177a323ca2b04ae) (w 0x1de40c685090bfa 0x1b3e5e587308d87 0x65436186ad0152 0xba424c81bd0c8e))) (q (q (w 0x24bc12b8aff041e 0x1ec437d8715078a 0x18545b686db140e 0x249c47a80191252) (w 0x22ac4618a2b10ee 0x2d2c038801b111e 0x249449886991392 0x191e03b885a878b)) (q (w 0x89c49685931539 0x5411086471652 0x249c47a820d040e 0x65c28f8a2b10ee) (w 0x143400e8bb48dd7 0x181237fc52b0a5a 0x143423687350f76 0x1a6429586370c76)))) (q (q (q (w 0x24b41228cde8e1f 0x1c3a39ac5410a86 0xa4a3c0c993162a 0x1bae0cb8a2b0dd6) (w 0x4e44d387c30e1d 0x1e0437a86eb0e22 0x65c49589310cc2 0x1ec42d46eb849e)) (q (w 0x23d410686471652 0xadc5158877124e 0xd8c6be47819262 0x1ece461865f1246) (w 0x1ab4323815b10b5 0x14b428687790f66 0x1be458a86b70a56 0x21dc47a87810dea))) (q (q (w 0xb8c12a81971456 0x1cd417086eb04fe 0x1a0c32e86591256 0x1c44928b4b1392) (w 0x24c4461801b111e 0x99c2f746eb9156 0x21dc47a86ff014e 0x65c2958505125e)) (q (w 0x1e0600d888f1156 0x1e043d980b50d59 0x109410181bd05ca 0x11b413c87790e86) (w 0x18ec387850d0bee 0x1f0c295852d0c6e 0x1c3409c8a27134e 0x21dc47a828f0e22))))) (q (q (q (q (w 0x1a644e486611456 0x65c32f8683124a 0x1cd400d888f1156 0x230c32e892b0cb2) (w 0x1bac0388b4b1262 0x56417340b5878a 0x1e1438a86b9052a 0x35d43bd850d0a56)) (q (w 0x28ac43b8927041a 0x1b2406e4203832e 0x143437f87790242 0x14ac2968d4f003a) (w 0x1acc58a82e7052a 0x80c37986f5140e 0x65c515887711ea 0x88410542038572))) (q (q (w 0xa54117885a84f3 0x143429587850e2a 0x6f46ba86ab0ef6 0x2d415682b70406) (w 0x23d40cb87350dd6 0x22ac5158877124e 0x2d2c038801b111e 0x24ac34189c91262)) (q (w 0x230c1e286590cba 0x225c2ab892c816b 0x2ca2101c88f044e 0xa4c3238425802a) (w 0x28ac43b892711ea 0xe2c1c2872a8dd7 0x15042a78997045a 0x1bac09c87c30c6e)))) (q (q (q (w 0x88410186b10f12 0x249c106820700de 0x1a644478a2b10ee 0x22ac12789290a1e) (w 0x150444b420386f6 0x1bd44c9838b8c6e 0x2d4c1ae86990406 0x80e49488f70a1e)) (q (w 0x1fc6418369121d 0x22121b4c88f0026 0xda4594807915ca 0x21dc49388f5041a) (w 0x223c45588c31456 0x9345b5835d0036 0x23dc287807116a6 0x243c1d7874086d3))) (q (q (w 0x1be435b815b0102 0x80c15b827f06d2 0xb842f78b6b0bee 0x22ac515824d05c6) (w 0x2494038801b111e 0x24a442d850f0d06 0x1964497865d1256 0x80e461865f1246)) (q (w 0x1aaa0f9c1f3111d 0x56c147822f055a 0x10c43a889bb0e2a 0xebc496890f044e) (w 0xb946258ae70736 0x82c10681bb037a 0x28ac43b892711ea 0x197c4918683124a)))))))) (q (q (q (q (q (q (q (w 0x24bc32e892b0a1e 0x47417342278cb2 0x28ac43b892711ea 0xab406d80d91936) (w 0x1acc24c828f052a 0x89c37986f5140e 0x21dc49388f50406 0x1c444788ab1456)) (q (w 0x216c0f989c91262 0x197c49180b51252 0x7fc00d83c51186 0x2d4494850f16a6) (w 0x19644958923125e 0x23dc1e2865d0cbe 0x144205ac0711186 0x93460c8a5f0b36))) (q (q (w 0x147c2de82a7051e 0x188c36d8715032e 0x29ec49685ad1156 0x56455c411d9456) (w 0x95c57f81f3852a 0x1bec38a811d125e 0x65c5b686db140e 0x16b44558a2b0c46)) (q (w 0x47653d892d0d3a 0x11ac106809509f5 0x1e4c32286fb13ee 0x79c0f485590f2a) (w 0x11242c1835d015e 0x19d460c84b307a2 0x23dc52f85f10a0a 0x24b434e85ad1456)))) (q (q (q (w 0x6fc304892914f6 0x160c60c40959256 0x99a0ffc505015e 0x89e2f68203818e) (w 0xba438f8afb03fe 0x6fc3048a2b049a 0x230c0388ca31256 0x2db213fc01b111e)) (q (w 0x1e5458186b919fa 0x9fc52f809503fe 0x28ac651892b037e 0x24b434e85ad1156) (w 0x24945a5811d14f6 0x230c00d888f00e2 0x7cc4c04095816a 0x1a7436d87150df6))) (q (q (w 0x7ce12b8a2b0b5a 0x14142ef85f71845 0x160c64c427f9256 0x7bc13f857d0a76) (w 0xba40dd81f3031e 0x281c3d887a11256 0x95c5b6899f041e 0x24a404a892f0336)) (q (w 0x22ac4618a2b023a 0x1a7400d888f0b5a 0x1c405a8a7b125a 0x1ab204ac9251696) (w 0x25203bc07b00ee 0x1c446180b5189e 0x1ef4236860480f7 0x6dc35686370c76))))) (q (q (q (q (w 0xa4c00a86eb0c8e 0x83410382211702 0x23d4127825505aa 0x188c3308a2b10ee) (w 0x249449886990bb2 0x2562db81971326 0x17642b2873505bd 0x2df40ac820c816b)) (q (w 0x2d449581bf023b 0xa3c14a8d750ef6 0x1bec38a8b15012a 0x24c434c86db1436) (w 0x24945158877124e 0x2560cb85b70c46 0x144405ac22714bd 0x2543048c190b36))) (q (q (w 0x1ec5a580711186 0x6c44788ab0a3e 0x1b6c37d811c812b 0x1c54560411d9456) (w 0x28ac49886990db6 0x1e5c36f836483e7 0x34341fd83f507fa 0x89e34e85b70a5a)) (q (w 0xfc38b80d50581 0x5411385450dae 0x65c2db86230416 0x88416d403f84e6) (w 0xa5408e81bf007e 0x1c5458a87a11922 0x1b6c50d899f0df6 0x189453d892d0d3a)))) (q (q (q (w 0x254497825703e6 0x23d431185b7032e 0x230c5158877124e 0x198400d888f1156) (w 0x2d2c190892500e2 0x104253403f80f6 0x6dc1b48b291246 0x17d42fb841f0c6e)) (q (w 0x249c47a850f0bde 0x264c3f4876110ee 0x54103824d1436 0x83445587150526) (w 0x1b6c37d801b111e 0x290204ac8c31456 0x1043398b290bee 0x35605785730b06))) (q (q (w 0x1b2403b872301b9 0x142c2f787790bee 0x25449580d50a0a 0x8845c08293002a) (w 0xb5c16a820d040e 0x249c47a824d04aa 0x1c545b68b0310ee 0x1b6c37d8a1b1326)) (q (w 0x24bc51589310d32 0xfc494861503e6 0x24945a5807b1392 0x230c455801b111e) (w 0x2d2c455820500e2 0x24a430a86db0e2a 0x24c434c89c9007e 0x3564618a2b124a)))))) (q (q (q (q (q (w 0x16443eb85f70ed9 0x160c1df80410ce6 0x1e7428580af0ae6 0x2ca435586b10dba) (w 0xb5413e859f1256 0x249c47a824d049e 0x24a43308a2b10ee 0x17640c88195031e)) (q (w 0x2d4c2638bea83e7 0x1d5442d81251246 0x1642102c8f70a1e 0x17dc3ce86370b7e) (w 0xefc02286730d5e 0x198405785730b06 0x464303883c808b 0x1abc67080448233))) (q (q (w 0xa440ac80a90fae 0x464515887711ea 0x1c9408b830a808b 0x24ac5e58044822f) (w 0x2c0c4948b7d040a 0x1b6c38a86fb16da 0x17645158a1b1326 0x7bc35d892a808b)) (q (w 0x7cc02281bb037e 0x1bec5b68b031252 0x1e8450d89930db6 0x6540c78a2b133e) (w 0x1ac413b8722808b 0x1424090877b01ba 0x1b0c36484270d5a 0x21dc49388f50152)))) (q (q (q (w 0x286c4c98b6d0f62 0x1a64515825716fa 0x4845e582dc8243 0x28ac12b8b7d0aca) (w 0x360c06e41218d32 0x26942f0872308da 0x1d6436386ab04ee 0x2a435780030d46)) (q (w 0x21dc49388f5157e 0x1b6c38a8b6d0f62 0x28ac34c8a1b1326 0x24ac08c8bcb04ae) (w 0x2db45818b7d0242 0x24bc12b8a2b0d32 0x1dec2fe86b08007 0x109c05685090bc2))) (q (q (w 0x28ac5b687b10d86 0x1b0c35686cf0243 0x95c00181bf037a 0x6540c88045125e) (w 0x18545b687b101aa 0x23d449889c90d32 0x230c5158877124e 0x1c400d888f1156)) (q (w 0x24a403d8b4b124a 0x7fc4954003807e 0x95c4978ca314be 0x2d206ac8ab049a) (w 0x328c304892b03fe 0x1c400d888f1186 0x1dec27b40b58006 0x54117808283df))))) (q (q (q (q (w 0xfec1fa83ff0f2e 0x6d40dc820b1a1a 0x6f40f786c10d62 0xa54139811d037e) (w 0x21dc49388f5051e 0x1c5437d8b6d0f62 0x28ac4cf87a10db6 0x56420240158d3a)) (q (w 0x249c35840839456 0x45c19f411d90ee 0x7bc22381190dae 0xb74139811d0f7e) (w 0x21dc4938b7d0106 0x189419086611156 0x35436d86fb0f62 0x28ac2018b6d1606))) (q (q (w 0x9cc0568abe8107 0x1784284877b0d5e 0x6f42b782770bbe 0x6540c88083037e) (w 0x35405a892f002a 0x1b6c58187b10e2a 0x21dc49388f516da 0x198445588c31456)) (q (w 0xfc201862500f6 0x24b434e801b111e 0x2d2c038800314f6 0x287c60c4015924a) (w 0x22ac00180150336 0x1c3a001cb4b00e2 0x4e44d387c31876 0x2f8200ac28f0e22)))) (q (q (q (w 0x24940b1883d0996 0x197c491865d1256 0x230c001807110b6 0xfe2c985d28007) (w 0x34dc106803d0849 0x104c01f892b037e 0x8a4111892d0ffa 0x1e7c14982210456)) (q (w 0x1cbc37d8715065a 0x23d45b686db140e 0x1a6c5158877124e 0xfa03dc1970b6e) (w 0x8a449687fd0826 0x1634041c2210456 0x2d65158c9514ba 0x24b437887a11625))) (q (q (w 0x16dc0418593040e 0x88c21240d58b06 0x81c10682930082 0x2c0c37d87150ae2) (w 0x1065158b6d0db6 0x19dc2c180d51256 0x21dc49388f505aa 0x65c2db869b1456)) (q (w 0x1ec17e883d09aa 0x3564df879e80f7 0x28ac2db819700f6 0x277c196407b8d36) (w 0x16842e941179456 0x24b43fe84130233 0x45c110822b0452 0x1a6c12b892f07ca))))))) (q (q (q (q (q (q (w 0x237451a807b1252 0x1c400189311392 0x230c455801b111e 0x1b0c35d892e822f) (w 0x2a40dd81bd0d5a 0x1ad414882eb05d2 0x1cb409c87191566 0x24ac041832d0e52)) (q (w 0x28ac43b892711ea 0x6540c7807b1252 0x1a6c05a81f90322 0x28d434d8117041e) (w 0xc49889c911ba 0x22ac00d888f00e2 0x63c04a40b59186 0x143c2cc835d0eaa))) (q (q (w 0xb5416b869b11ee 0x28d403d892907ca 0x6c44789311392 0x135433a860d0cee) (w 0xc46e82fd107a 0x22ac12b892f016a 0x10204ac0711186 0x1a6c43b892711ea)) (q (w 0x1b742858d1c8083 0x24ac02081910d56 0xf9433b8583012a 0x249c12b82d5125e) (w 0x24a434d8a2b10ee 0x24c44e48a3500f6 0xbec455801b111e 0x2d417e883d09aa)))) (q (q (q (w 0xc03888dd1186 0x143c306878a8083 0x24bc22885de812b 0x1b743c48509012a) (w 0x63c0c886ab0d62 0x23dc43b89270bf6 0x24ac494869b1456 0x48449741178bee)) (q (w 0x6540c680950d5a 0x1e7c24c8291031e 0x16b408b81bd137e 0x19d42c98599125a) (w 0x23d449580830cee 0x28ac47b8877124e 0x135403d89290d36 0x20e34d80d480f7))) (q (q (w 0x2c0c05486070d59 0x23d45b6873116fa 0x6440c68a2b10ee 0x16cc0df8083032a) (w 0xbec41e804100f6 0x28d434d80b505fa 0x28ac43b892711ba 0x6c44788ab1186)) (q (w 0x2724498800300e2 0x16dc1f289288083 0x1bda03dc01b111e 0x56414940839456) (w 0x1b6c503871505da 0x101a04aca2b16da 0x2d62c9803f16ee 0x28ac04180950419))))) (q (q (q (q (w 0x24a44d5859e8107 0x256497818f032e 0x24bc00c86391251 0x91405a40199156) (w 0x6ec00c40b591ee 0x28ac49580950106 0x664558257049a 0x44a041c1bf0105)) (q (w 0x286c5038b031326 0x95c4978a2b16da 0x22ac00c8083032e 0x20e6d1885a8033) (w 0x28ac3798a071a6e 0x834197885a812b 0x6fc515809501ab 0x44e2278d98812b))) (q (q (w 0x243c6d180810ee9 0x25414384e910b6 0x24b405a892b037e 0x95c49780190d2e) (w 0x1bec06a40199156 0x65c02240958db6 0x24bc5158095008b 0x22ac12b801905aa)) (q (w 0x1a5c53d892c8033 0x27244988019012b 0x35636a815a8033 0x2f2c00c411790b6) (w 0x230c12b892f00f6 0x1c400d888f1156 0x2db200cc0410006 0x28ac1748a07012a)))) (q (q (q (w 0x24b434b8224823b 0x4740df892b016a 0x28ac022828e816b 0x28ac4df80b51156) (w 0x230c03d8bcb012a 0xc038801b111e 0x6402089c91262 0x1ab40cb86c2808b)) (q (w 0x6fc0de8499051e 0x1ec438a80db01b2 0x2db436d873116fa 0x8bc355407b9456) (w 0x368c04a807a816b 0x2724497885b1ae6 0x23d449388771156 0x1414574407b9262))) (q (q (w 0x1ee03d888e823b 0x2df408b81bd0169 0x28ac43b892711ea 0x243c42d80810b72) (w 0x216c6d18095016b 0x24c427482b7055a 0x10400c804500f6 0x223c45588c31392)) (q (w 0xa0200cc0030036 0x123432285410c5e 0x216c6ca86091456 0x2f2426a883c8083) (w 0x154c44d404585fa 0x21dc49388f50082 0x216c6d188ab1456 0x93452f8505008a)))))) (q (q (q (q (q (w 0x188c14482808083 0x10602288ab0082 0x123432285a10e05 0x365403dc60911ee) (w 0x216c020869f125a 0xac4526881e8083 0x24b204ac8dd1156 0x59c115881f00f6)) (q (w 0x1ec69d4121865a 0x19ec34f8291125a 0x1c6435987290242 0x25402082eb0e3a) (w 0x22ac5158da3008a 0x54a020c85b11ba 0x64405a404584ae 0x1c544918c91024a))) (q (q (w 0x28ac27486db09ca 0x11417d825710b6 0x2e72022c8ab10b6 0x24a4537853b023a) (w 0x1c740c78197155a 0x12346d18aff06de 0x3654193892d04ae 0x22ac42d80450d3e)) (q (w 0x66c27480b4808b 0x368c455892f04ae 0xabc154832b10b6 0x104497819b008a) (w 0x223c45588c31b2e 0x6400180710036 0x2234288404191ba 0x28742668baf0912)))) (q (q (q (w 0x2f24262859b0b4a 0x1c430488f71832 0x56a022c0190006 0x28ac38986b7065e) (w 0x368c5d28d3b086e 0x1ee4558a2b10b6 0x256515898b1921 0x114497819b00f5)) (q (w 0x22ac46180190082 0x66001801b111e 0x230c00c865f1b41 0x49424140198006) (w 0x49438586530972 0x2eaa00dc6531456 0x79c2bf4041873e 0x168c532404583be))) (q (q (w 0x348a03dc5d30baa 0x47603d80b58816 0x31fc14f804f18f5 0x304468041218342) (w 0x38607089f282a7 0x17520accc030b21 0x192a0dac5570822 0x6e61638559091e)) (q (w 0x2db40f9cb030ae5 0x7fe1b0852883f3 0x2a52102c4b31755 0xe7c5804225938e) (w 0xed2113c5b90cbe 0x13a45a5427f80a2 0x40c09085608503 0xa1e12085d5014a))))) (q (q (q (q (w 0x2f5c30c89ab0c69 0x174c2a08c2d125e 0x23dc2ca8bb71342 0x230c49986531456) (w 0x1c6c69b42899262 0x24ac14ac1bf0fae 0x223c2dc80810512 0x2cec2458069050e)) (q (w 0x23dc235848d090a 0xbfc34a80191456 0x20c140890f1266 0x207c0b0883d1186) (w 0x5ac3fe841302ce 0xa265a588dd10b6 0x6d42c18225164d 0x91c112cb611822))) (q (q (w 0x12cc26784d306ba 0x1ff420982890a06 0x216c0b0816b107a 0x194c5a58a2b11ee) (w 0x230c49982ff0d2a 0x223a140c28111ba 0x1654143892b15fa 0x12345518b3b00d2)) (q (w 0x248c00c88c311ee 0x104c2e9858309ca 0x8941ae42879696 0x140c25984cf09a6) (w 0x1ff440f8413050e 0x5840b58167107a 0x13a4041885b121e 0x1a5417f82810442)))) (q (q (q (w 0x28ac47b89330ca6 0x89646e8b4b1186 0x104c2818be91675 0x20f43fe881f09aa) (w 0x216c0b0816b02ce 0x2d2c46e88f7044a 0x4f406189f2844b 0x3ec07f80850542)) (q (w 0x29405081030066 0x140c59d80690472 0x36044f5428191ee 0xa9c62683b1138e) (w 0x230c32980191456 0x26405e8148850f 0x25e084810f012e 0x1ddc4958d2f0e59))) (q (q (w 0x8e404b82a7050e 0xfac2808cfb019a 0x6446188f70502 0x13a448785ab1266) (w 0x58441e8225125a 0x59c40f816b0ffa 0x25e46e8b4b10b6 0x11204cc10102a1)) (q (w 0x5d404980bd80a2 0x27407f8150850f 0x4f204cc099050e 0x3ec07f8093009a) (w 0x29405081030066 0x140c59d80690132 0x271c6c08b988133 0xa9c11880fb8762))))))))) (q (q (q (q (q (q (q (w 0x24ac49885ab11ee 0x248c274890f1b3e 0x24cc17f808309ca 0x103c4618225125a) (w 0x237442d816b0ffa 0x3ec08b40ff9696 0x33407f810901a6 0x264280840f19f6)) (q (w 0x223c0408d9f1256 0x6451588f7012e 0x24cc17f86530d3e 0x139449188c30106) (w 0x24b4274890f0b56 0x1ff40b0883d044a 0x216c0b3881f02d6 0x15a041c8dd1696))) (q (q (w 0x112c495855f0a66 0x33ec30585830b0a 0x192c5bc840f0812 0x123416385031b22) (w 0x194c00c88f70106 0x1394461893305fe 0x24b4274890f0b56 0x207c0b587fd044a)) (q (w 0x23745a5885b02ce 0x33403381508107 0x223c140809799f6 0x6447b80830456) (w 0x58441e8225125a 0x59c40f816b0ffa 0x20e46e8b4b10b6 0x143c28283bd1255)))) (q (q (q (w 0x2f1c49789c7175e 0x23d449886170f8a 0x1a7c5158877124e 0x26649982ff0ca6) (w 0x27cc05280bd0139 0x32c0a280e51256 0x2de4087810d0b0a 0xbfc3298099058e)) (q (w 0x16ac27288c31266 0x89449684e9121e 0xd41bd84ff0966 0x23dc26984cf06ba) (w 0x20c27e816b0ffa 0x58441e8167103e 0x6446e8b4b10b6 0x2641108d9c8133))) (q (q (w 0x133c269835d006a 0x1ff440f808309fe 0x5840b58167107a 0x2d2c46e88f710b6) (w 0xe7c584878c8107 0x223c0408be11256 0x2d2c00c8a2b0502 0x58441e88c3121e)) (q (w 0x59c40f816b0ffa 0x25a04cc8dd10b6 0x8ac04c409791ee 0x207c04b8281111e) (w 0x5ac0b3883d0ffa 0x13a442d892302c2 0x2d2c46e801909ca 0x25e0418225125a))))) (q (q (q (q (w 0x20f404cc16110b5 0x20c04b84d5017b 0x30bc041cb4b11ba 0x193c328893a812f) (w 0x3fe326893e81f7 0x42a08bcac304b9 0x78c17c410b8042 0x22b41fb8c62827b)) (q (w 0x87406442258fea 0x884037818f03ee 0x8c6688830883ef 0x15fa140c50f1949) (w 0x194407f42878b3a 0x193c326896481ff 0x2a140168a828513 0xa1e0e98286855f))) (q (q (w 0x177a045c08b043d 0x169c48d42b18ad2 0x155445a42b78b62 0xfd440242c19162) (w 0x2e3216acb0d0ff6 0x195c4b942d78a1a 0x245a07fc0ff1286 0x7d216dc5b90b6e)) (q (w 0x1a444a542dd88aa 0xb8625c87ca85bf 0xb8e0e582390435 0xafe56a82bf1025) (w 0xb9656a8b11102d 0xb9e32b865b12c9 0x188c2db8197145d 0xc2e32d89488613)))) (q (q (q (w 0xc9e30c86570db5 0x1ea197c1e317e1 0x306c0ef860f02a6 0x246a03dc13d05f2) (w 0x2e0a1b2c5b90b5a 0x1d43fc43698456 0x4f4665436f91b6 0x2d3a1d7c2f704c2)) (q (w 0x11644e943bd873e 0x62e0c5886c877f 0xf7a1e2c37708d1 0x102c26e43e58ede) (w 0x168466984550ba6 0x24021fdc2471836 0xff619e88f9167e 0x11cc066810b0355))) (q (q (w 0xb1c07482a30902 0xffe1308d9a8217 0x884115838710cd 0x10160de8b288807) (w 0x250a203c24d1301 0x146431a44098ca6 0xa9c151440f8a3a 0x18840f74425831e)) (q (w 0x328c17d894d0d62 0x65c0c8855305d6 0x23f443d8945115e 0x7be31289511292) (w 0x197c0f780e91745 0x7be0c784eb126a 0x109e41a861d1091 0x33d221bc5550c95)))))) (q (q (q (q (q (w 0xd0429c432f865e 0x74c5fb4447868e 0x19da241cca308a3 0x24fa242cbc9065e) (w 0xb9e173893b0caa 0x1b92245c1d105f1 0x1c09a448f825e 0x114c4e94499800a)) (q (w 0x51a229c10d020a 0x114a262c2f903c2 0x3943be82a30042 0x14003813a88a7) (w 0x133e1238bdc899b 0x43a269c2470305 0x2e406044f7806e 0xa74086452d87ae))) (q (q (w 0xd740dc839707d2 0x121c32586490c1e 0x13646054545858e 0x102632f84088a9f) (w 0x8322b0c37d06cd 0xfea2b4c28f1576 0x2b641b343fb8306 0x1abc37687450392)) (q (w 0xce408f812318a6 0x37e36280de8393 0x10340108c9d08d1 0x32ec32482a3021a) (w 0x3a424082c713de 0x29443be801086cf 0x4bc0968a148adf 0xc9462482f88b1b)))) (q (q (q (w 0x1dc61b82928b23 0x954127855302b6 0x226c4c086b70e2a 0x1a5418987e90db6) (w 0x15dc589407785fe 0x93e4a78947131e 0x8a44a582691001 0x95647f82210456)) (q (w 0x1adc4c089c102b5 0x165c4a445778fd2 0x167e0dd81bf03d6 0xe841ef856107c5) (w 0x1d142b0c15b045e 0x16446b586ab0222 0x2042dc8313060a 0x56c629818c8b47))) (q (q (w 0x168c19682a90506 0x1bec10581950322 0x1b6c35b874f0e5e 0x23f443d89450fd2) (w 0x25442dc84eb126a 0xdd418980810612 0xaa62778913115e 0x82c088828d02b5)) (q (w 0x6ec37d89bb05f2 0xc4c2e184c90f5a 0x354c1b984688993 0x179417b8a510b1a) (w 0x23fc32288970bce 0x74c53045a38902 0x13242c185851292 0x168c2a085551296))))) (q (q (q (q (w 0x13bc48980810b72 0x18844a683130192 0xaa4457861d129e 0xc244a381611082) (w 0x364c27789130102 0xdd445783130192 0x2532154c16f12a2 0x18844a7894704aa)) (q (w 0x180a12ac61d0c46 0x12fc25e850704e2 0x19b4334856d051e 0x174c4a38583032e) (w 0xf8c1f5837d168e 0x24d447e8d3507be 0x1b6c38a87e90e9e 0x1a3457d899f0fa6))) (q (q (w 0x9c631289130b72 0x15a21bec555099d 0x25241be8947032e 0x1c5437d84eb04e2) (w 0x13bc48985b90db6 0xc4c2b442718192 0x13bc48980810b72 0xf8c2828cd486fb)) (q (w 0x13264898d350ae6 0x19c0e9859703d5 0x1ce462985608ad3 0x16e41898c5718a2) (w 0x180455a45618102 0xdf40ca81970ac2 0xc941948271129e 0x1bec38a87c30fa6)))) (q (q (q (w 0x1b6c4cf86b70e9e 0x252c40082550fd2 0xaa4110822b0452 0x21ec4a2837512a2) (w 0x16e4275893511fa 0x364c27789130102 0x5bc45783130192 0xaa65a18d0084e3)) (q (w 0x17ac4a7848108d1 0x8c413b826b0c6e 0x14f429f832d0a82 0x56c07383730506) (w 0x31c417a81110b1a 0x6ec0c7819105f2 0x1bec3e182090416 0x267c4a386b70e5e))) (q (q (w 0xc4c18487e90db6 0x2042dc887b128a 0x22bc46384ef1226 0x134c4a542319082) (w 0x2104118869f04d7 0x198447f8161095a 0x19142ac8bf28463 0x12043048841090a)) (q (w 0x253c4a3894d02c2 0x8c430e86230c42 0x8c645788c711fe 0x252c40088ff07f5) (w 0x8c4110822b0452 0x3246c984eb04e2 0x8c60b788c70626 0x251a138c1f50c91))))))) (q (q (q (q (q (q (w 0x150428285210a76 0x253c2fc86370bbe 0x253412682a7058e 0x63c59782a50546) (w 0x1bec3e18aad0416 0x9de36d899f1436 0x42c32481f51975 0xbda085c481058e)) (q (w 0x98459781a50b1a 0x186430d894d128e 0x9dc0858283929e 0xdd44a881611082) (w 0x13bc48980810b72 0x3a418980c902de 0x8460f42779b26 0x252c1bec10d0546))) (q (q (w 0x1a7c24082c713de 0x2be2242c0e914f2 0x7a44a4844d07d6 0x253c665859b03ce) (w 0x25342c682c70066 0x63c68482f90546 0x16e4104820b0376 0x153c2a244d38102)) (q (w 0x23fc16382a30a8b 0x289c346828301d2 0x584256884109a6 0x16e4275893504ee) (w 0xc4c06484ef1226 0x8c424280e9118e 0x307a13bc16f1b26 0x27bc08582a308a6)))) (q (q (q (w 0x24a141c0e9058e 0x28409e801f025e 0x114e03385d3014a 0x2dac23485370a21) (w 0x25342158261165e 0x104457c899906ba 0x252422983eb0816 0x253c0b088410ad2)) (q (w 0x20427589350506 0x88424284ef1226 0x8ac4a582291002 0x23fc18980c904ee) (w 0x231c1188d9301d2 0x252c40083fb02de 0x9dc110822b0452 0x13ac47f83130192))) (q (q (w 0x15fa118c16f1b26 0x153c0e9859b076a 0x21044d184eb09de 0x19444a888c702c2) (w 0x24d4118865b1292 0x8c60b78d9309d6 0x1f441e3852d0299 0xd742ce806d0332)) (q (w 0x13bc47f8c1d1872 0x313213bc50f09d6 0x22bc4a78a3b0c3a 0x188412b89808823) (w 0x253413b8c7888a7 0xc244a3841108a6 0x197c16985b9115e 0xbfc14a894906ea))))) (q (q (q (q (w 0x13bc489808112a2 0x13ac49a8231024a 0x5bc18980c91b26 0x3134153857684ef) (w 0x1dda208c2ff0626 0x289c394820b084a 0x366a212c71f0e32 0x1864175894d049a)) (q (w 0x104430d8947084a 0x16e40748367129e 0xa544a4865f05a6 0x244c040895105fe) (w 0x13ac49a812509de 0x364c13b83130192 0x9de118816f06ea 0x226c4c080db0809))) (q (q (w 0x2514189825500ee 0x88c17f88fd10f6 0x301c2878cdc80ef 0x63c26489490b2e) (w 0x289c3a68afb041a 0xbb430d871f128e 0x197c48985b91136 0x298454e4255926a)) (q (w 0x6fc2cf894903d2 0x13ac27782550376 0x12743344255929e 0x12fc3e981bf04a6) (w 0x1f144cf889b1302 0x94e32f86190bf2 0x253c12982551299 0x200403b88af06ce)))) (q (q (q (w 0x8ac11482231296 0x254417f82770442 0x16e443d894506ea 0x32427789130102) (w 0x49432f82d30626 0x364c27589350462 0x34d43c6407782de 0x328c60c89490b06)) (q (w 0xbec0de830c84a7 0x82410580d901b6 0x1cbc37d815b065a 0x18743f486db0d6e) (w 0x2514189894f1476 0x6f645788fd10f6 0x2ab40df81ef0415 0x286c5be86fb0d72))) (q (q (w 0x253431082570db6 0x16e418981bd04a6 0x197c27789130102 0x19842758935024a) (w 0xcac04a41bd915e 0xaa43bf40958cf6 0x2540c78197128e 0x252c2d08c19129a)) (q (w 0x23fc0de8a790d3e 0x13bc48980810b72 0x93c1354095915e 0x21040c782a3054e) (w 0x1f0c0b084ad0416 0x1b6c4cf86fb0f42 0x23fc18989470c36 0x6f64a780810b72)))))) (q (q (q (q (q (w 0x160c53382050ced 0x34d43eb878d0de6 0x7be4898081126a 0x166c102c7d10ced) (w 0x244c27588ff037a 0x30920dec0e909de 0xa9444c80cb0186 0x12b41058841031e)) (q (w 0x253419386fb02c2 0xc4c0f78949037a 0x13bc48980810b72 0x13ac49a865f05a6) (w 0xd9c242894f01d2 0xb4c18980c9012a 0x1dc0b78d930462 0x5840c18840812b))) (q (q (w 0x23fc110822b1296 0x3240b78077012a 0x13b442e40778626 0xfd4536409590b2) (w 0x7be5b78b30837b 0x4aa118c07710b5 0x2c4095c6a90d96 0x5e459f8761169e)) (q (w 0xe7c25c86a10fd2 0x94e3288932849f 0x194418881c1049d 0xfd468642558b72) (w 0x219c1238cde84d7 0x325400a85410a86 0xacc33086a1049a 0x219401688630bb2)))) (q (q (q (w 0x15b45d68b3e802b 0x30645e485830966 0x323a13bc39f0c12 0x1fc1054295831e) (w 0x1b6c64786fb04aa 0xaa62dc83110d42 0x93c5a7803d0411 0x6543b086fb04aa)) (q (w 0x1a8415487e90db6 0xe7c32d85b90622 0x16141fa8b3c807b 0x1ba422d8866849f) (w 0x179461342558a82 0xdcc23482550c8a 0x20c4096812f0eae 0x2d3c3af86b502f2))) (q (q (w 0x13ac42e839f0222 0x188c43184ef10b2 0x1204427862110d2 0x161455e836885f7) (w 0x6ec0ef8d1510ce 0x16e435082f9027a 0x1ad412a853c861b 0x39c233875f034e)) (q (w 0xc3408882fb169e 0x13ac42e839f0cb6 0x188c43184ef10b2 0x21b401e8a43109e) (w 0x216442a884b10a2 0x213c275885d09de 0x340c0ef8bfe807b 0x1bc654886316ca))))) (q (q (q (q (w 0x6ec6478209032e 0x215c13b851517ee 0x2bec36d86fb109e 0x13bc42c85b90d1a) (w 0x13ac42e88650cb6 0x13d4437867484ef 0x1fc09542fb8966 0x444058859100f2)) (q (w 0x5e417d8b3f094a 0x9dc43582b3065a 0x1b6c3b0872f0df6 0x214418886a10fd2) (w 0x213c2dc88551096 0x2174432839f0cb6 0x9de277885909d6 0x19142ac8bf31971))) (q (q (w 0x21a424086091792 0x188c3108a4310c6 0x215c432803d04ee 0x6ec5d3403d909e) (w 0x269c0cb8c8f0a56 0x9ac43342778d1a 0x160c13b88630aaa 0x19242a085f716e2)) (q (w 0x267c3d0818b13de 0x13ac42e886d0ca2 0x120427788590b72 0xa3c0cb886284d7) (w 0xbd45fb824d005a 0x213c13582a703a6 0x21642dc86db0e2a 0x2174436865109de)))) (q (q (q (w 0x2aec647426b89d6 0xc4436d87150f3e 0x13e42108be484ef 0x17e43ae85dd08de) (w 0x1dec3a288690a12 0x6444318d6b005a 0xcb413b8195032e 0x2ab4135886b0566)) (q (w 0x1b6c50d874f0e5e 0x212c18886a10fd2 0x13bc42c85b910c2 0x21b43288565109e) (w 0x1c02135c4eb10ba 0x7f2186c6230c42 0x108425141fd87e2 0x2a40954313894a))) (q (q (w 0x164412680790e62 0x7f4189811105ee 0xcb4431802d10d2 0x5e417d8195032e) (w 0x1d844fb872f0df6 0x1a843f486db04ee 0x215442588510622 0xacc18685b910c2)) (w 0x153 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,123159665131702),(10,1551067337896156222658762222709318362738890834110623039518),(11,95791385696512750625230446789075657602576056309899298),(12,14362820790),(13,69292378558581835830669461811630661663),(22,133606435250206),(30,318540022132214518659069813240675132891166),(31,1139543212648169648),(32,104576031414278396255363103),(34,15772238001),(35,516126),(39,96768768655499),(43,8707921672962785788108),(45,85766269288473),(56,138552827920566),(59,8265006131818114064415),(61,9335174030108420169882),(65,14362869946),(69,932341341542989959),(71,113261375783055),(72,9335146994218279608473),(74,6040436766),(75,14362820753),(76,14361829405),(84,23112615143933631340788174406972985629717649809438),(87,13355929156955920621615),(90,1085484072456175761),(91,7969948304129068834952),(92,120956816351372),(94,14362574913),(96,981896331680506002),(100,11677450286),(106,2596450522304369688620321378320398),(111,14462490561363849658374),(112,7896030706402270986374),(125,128657491206267),(127,138554707230843),(133,623997043365044894657701716121),(137,8892326058356624605360),(138,104576031414278396255133725),(139,2312358120432819174024336059219974),(140,139104395854000),(142,9187564032778806100113),(144,8523269561548874842287),(155,119859250954395),(156,3383607),(158,15906332826),(169,9335137998563628826800),(170,96718677800186443045756969),(172,307042983687564127608225726498),(184,8634121186418619629703),(185,85772108308510),(186,101167351849095),(187,85771571437598),(189,136903225057464),(190,869292041371369497),(193,1139543209896444061),(197,1135026959375114270),(198,1819509228529057826),(201,108203325463027739284398121),(204,1094504467595583690),(205,133055269232695),(206,10847144912192706764806),(216,50183103494235256947628264095243165710),(218,1085494517279621265),(220,1121523314298642585),(222,21270183535852147492021424157039771696),(225,896305464738879200474060775435),(226,1342104577880973322),(227,1342130966160039946),(228,1851336934821671346586121246125585668046629795526221086726),(247,41377110003993988630094563326511399065),(248,75263934283242612441890950),(249,126035018195833866053828650),(250,9298262511619103187123),(251,34088149114895),(252,2596450522304369891319141471076394),(253,132502896591014),(254,106390195037559124419797065),(255,886400735498763035597200810057),(256,1094503917570891946),(257,116010960470195),(258,626471110829865683532885115074),(263,316949526648469116108895830063),(274,6715263414508972548150),(275,109411771653779054783848495),(279,117570471175457090184601610),(280,8265105220906930872385),(282,3457026586479831237007000344157016830582710299),(295,20771662175347201345291682489664503887),(297,138552827404379),(298,7464503669212858717691932341559326),(301,1094503917571219657),(302,11289920815357093109778),(308,616567590700032047328494035089),(309,2810213796166559845961073087490938218769408030),(312,623997043402050974995499638963),(316,91280430023736642897231886),(319,981897982156300431),(320,1094503917571121322),(321,623997044324401689479792148633),(322,2535595863433667105373334754680874),(323,129206375235771),(324,133056611459195),(330,3387479353336477443427197516111914),(340,766339072450986463927266534884756846617952732419113369630),(343,133604488110110),(344,7504793646388295530878107344322603),(347,131955220668523),(349,20106987307928805207888022819974799394),(351,1116992773347090489),(352,9187527987483609186358),(362,1080977169931051089),(363,59490133076562985719745340040293048367),(365,126457662529583),(366,9298262516566905512115),(367,1080987064529297504),(368,2596457949944826978039925647589436),(369,102816082436238),(370,1116998270905163831),(371,133056612221051),(377,139104865894577),(387,129207784317098),(388,316949526094864129164860317710),(389,1053965466362183771),(390,129200602669086),(393,470971068878239273636822928933991622066182),(394,11585118260682304167978),(395,71948197688348574202777934867376496682),(396,27808651491856696255627278),(403,130568711429861604726628414),(407,133056813293750),(413,3724374189013255132143877580911734081615675398),(415,3652689535766555082758),(421,34346715893769085497495991580828807711499473190978),(422,626471110829865676385589772492),(423,1139544311555875029),(434,131955220668463),(435,9187446924894105092249),(436,7464243680950084947614544307953711),(439,7600923328665922953231),(440,138555109933185),(442,138553499058305),(443,1035941177416278150),(444,569515289851756770775348134022),(446,5050916748836100303610307329335446),(451,139104395591710),(453,62478401598113399864174678461677207608),(467,6775141881294957427093696311558214),(468,38689869460746876463071270),(469,2596440616365539814190241200594973),(470,307042076882518961542083969090),(471,1139547057717436570),(472,136355549880529),(473,75264155684704996470218931),(474,981897982156300426),(475,1053962173398212746),(478,104576695564622343550132250),(479,134702188167317),(480,1058442681200525451),(481,1639378441600868433),(482,569517707998579937309006938246),(485,2842927),(498,2596450522304369769711506171609102),(500,1035929081647349934),(503,13577366650333038239821),(509,76473450430194999623024785),(510,579421829565624924151323582526),(511,76171477315286115515064503),(512,1085484072456282306),(513,1139446443141357598),(515,443221224191930845765803925530),(516,138553095839803),(518,134704335896755),(519,13872528070710259392600),(523,8265082710607321956496),(525,1080987069898670224),(526,130307631538351),(531,1116992773615968284),(532,1522279351851835410),(535,1099011915513610422),(536,12322934001327489499150),(538,124524082295756912920952912),(539,1121528813870317752),(540,133055739748507),(545,856691383370994500845236084767),(547,15571148995),(549,1089973376754573478),(550,67707520608741791831752735),(552,133056679076022),(553,316949526537802162465520672794),(557,111225787599529900205940815),(568,1085494516071653546),(569,9187518998433074962585),(573,1013431426757107740),(577,1139547610694508726),(579,1121515617918664857),(580,1121520016837673154),(581,12550619275),(583,963873135131844742),(587,297137347494842340577020018722),(588,119857237680263),(589,871548477821471322992663986251),(590,277331515939669825596508405794),(598,15033565249),(599,911186135677808726171221499951),(609,15034138689),(610,102814874550420),(611,1139532216458084546),(614,119859250946183),(615,132506923630737),(623,1135030266232520860),(624,309519165923820841466545766479),(635,65289373785565913263767686),(645,194621209362531),(646,194621209395299),(648,15705358563),(649,16242229475),(650,16242262243),(674,626472922668834384764917227673),(675,299613227610234533880162320418),(678,299615645535728280230399393798),(679,16980222109),(680,7158160955549590634634),(681,2028404386284037923464322595741730),(691,96768768688167),(695,7158178974896976445586),(709,911162559152462536124746440781),(711,307042076882518956593744773186),(712,6125750736425199831882386221948942),(740,16980541617),(741,64639512227615004262858077798448349194),(761,9003029036946714148894),(769,297140974714950986839901093940),(776,136355885498604),(801,131957033476281),(834,968375087236792467),(838,15643415502336132235326),(850,124826092376219787238916138),(851,14499438098204019736582),(854,14942159955973048975366),(855,15089733908562725388294),(856,1842027226665910306),(857,3449143),(858,3481969),(859,3514655),(860,3547451),(862,1769969632627982370),(863,309521584181337987089231757372),(873,1121530462063755417),(876,14499591248083033849922),(877,15938563407515485061182),(878,3187043),(880,102816082608267),(883,55501394696090505583584120917939585054),(884,1085495615515713566),(887,3350827),(888,3383599),(891,11179303436498420744254),(893,3547439),(898,34458075451054643992657938),(899,3219763),(900,129200737411102),(906,3547447),(908,3383611),(915,124804368777350),(919,3547457),(920,2596450522304369688634067220054038),(921,282281160255261593010564563010),(923,1058448728514674830),(925,1085497266327126161),(926,972895731105456151),(927,3318091),(928,133606435250378),(931,8597119583838369095820),(932,3088719),(934,3481935),(935,3514703),(937,34458075586179676921987090),(938,127008761258150),(939,80273610948638),(941,3383643),(942,37783396492997435614281784),(944,3514715),(946,1080944184179867760),(948,120409074057373),(949,9335137998014409965762),(952,1053922586415644778),(959,1121528814205984976),(963,163354646046384696539016463816118745096239),(967,2393611570080613610831851221868591),(968,104878816352577855496470570),(972,1085494518957662409),(973,277331515939669829996165791810),(975,11437526296992653131814),(977,767558491468922935149192429615),(978,3088753),(979,330784038566516350809177764173717298446362),(980,601696894284350887331099623488),(983,174245343505418383557792881452535511523390),(984,3416435),(992,309519165923766777377276010522),(994,37783396492997435882717244),(995,302093037066712479041694851134),(996,15643401989337891323963),(999,1090000867430719627),(1000,601710194387062244390360170690),(1002,2596457951153826584636897041563708),(1003,91277847263391892245962766),(1007,2329632686237818421138839405581404890183520599456237453346),(1008,1121530462130938039),(1009,132504641470601),(1010,1139544312227061939),(1011,2842959),(1012,15790989454925808648254),(1013,15033958544),(1017,9335147005764091469978),(1027,8929021365024385925136),(1032,15772180667),(1037,684627416971264024),(1049,15772115098),(1089,1094477526137757831),(1090,15772434634),(1092,102815746990219),(1093,76473745668182069678317762),(1097,2974031),(1098,767558490066970384997175140390),(1099,1044962122311057582),(1103,138554908754137),(1104,136355549880537),(1107,819735405792378934),(1211,14362476641),(1212,121510599155912),(1213,126457662546031),(1214,121510599205058),(1215,108203325463028289376108614),(1216,316949526648482626907777941530),(1217,133606165790750),(1218,131948912320577),(1219,131956428636225),(1220,126450683093057),(1222,108505150873358752861700110),(1223,9150621011627119288416),(1224,136347495702593),(1225,3449209),(1226,123151745294361),(1227,1094503917638443206),(1228,977399330331181209),(1229,105565331505215),(1230,13872496542763753201752),(1231,15237587132714522099774),(1232,9150670557827942711496),(1233,129205166907531),(1234,2596450523211359444474287360557112),(1235,3481959),(1236,121510196502728),(1238,36876702132791713634910270),(1240,15839617219),(1241,128649974784065),(1242,3023183),(1243,37783285803524145908678718),(1244,584374197285134641396436189324),(1245,3547423),(1246,2535581007247054731934273276076046),(1249,12886392895),(1250,128657491705979),(1252,136353804632183),(1253,136354878374007),(1254,747749033136291575730931097614),(1255,747772005198944158732723142670),(1256,13577366650333239574576),(1257,116560246309013),(1258,8965991420966902775942),(1259,8670992151613790937178),(1260,837771247530205330),(1261,1085489020191482032),(1264,968384434159337639),(1265,1062978716085379211),(1266,16980541611),(1268,1139543212648366288),(1269,1044962122311065775),(1270,559606930624056423382736355374),(1271,1121523864993988761),(1272,1139547611231568050),(1273,117657543196806),(1274,124524082331790107717861432),(1275,3514721),(1277,2231263150686984742239585045921806),(1278,128656685785135),(1279,12483739711),(1280,2892123),(1281,1135026965348048954),(1282,2842939),(1283,3416379),(1285,13577312604388730871887),(1286,981864992377716826),(1287,3121499),(1288,1134987379708313724),(1289,864771402066083904),(1290,1008886590141939808),(1291,837749804301860922),(1292,247613398103517356856889901090),(1293,15495841549746455822398),(1294,1139534415615557826),(1296,16980345025),(1297,1040432131049119914),(1299,3481903),(1300,1117005969500332110),(1301,516155),(1302,12215238719),(1304,96768768458891),(1305,1581231),(1307,1040432131183337622),(1308,3416445),(1309,9150593972441799458873),(1310,126456052375695),(1311,14315123807345938333762),(1313,136351656632350),(1314,1049461867137515550),(1315,7158178975446732234886),(1316,1135044011537268920),(1317,1139547611231617208),(1319,106115422945458),(1320,12550815883),(1321,1121530463741853880),(1322,1062978718233223343),(1323,1117025761380720704),(1324,1116998272918937664),(1325,1117015865104982112),(1327,1139547611231699122),(1328,1094504467595583658),(1329,3383631),(1331,3416411),(1332,136352327803005),(1333,1139547611231748312),(1336,14020088508102268911676),(1337,309520677191744295698673778750),(1338,136355549806721),(1339,1139543210634641553),(1340,136354475802753),(1341,1974465),(1342,12953510041),(1343,12483674158),(1344,1040432130981970062),(1345,126457662529566),(1347,1135007723424800798),(1348,9150666030030670061632),(1349,927847088032440384),(1350,12886327359),(1351,15503745190),(1352,1121515618656944322),(1353,14832328853),(1355,927821796849270862),(1356,1089999759597133854),(1357,8634085096041432768608),(1358,1117025214578606256),(1359,133055269232743),(1360,842274297670213779),(1361,132505715417264),(1362,7342534367140935344304050072412187),(1363,3383659),(1364,2170465435547780508135207559380998),(1365,132506923163790),(1366,3449203),(1367,11693407055853687609605208276125465695437935886367),(1368,3023211),(1371,174245343525695839587788004973145590562858),(1373,12549775403),(1375,767558491911644794567556259862),(1378,247607957051741242705001398278),(1379,101167351906343),(1381,1008885487810895901),(1382,7600923318221502128187),(1383,1135043453391888414),(1384,21270102388880153671922322583323131918),(1385,747749033136291575730863915022),(1387,1008889885857407005),(1389,916112505662633731795905372215),(1390,129207784136843),(1392,129207783759915),(1393,129207784038539),(1395,1139543212648317098),(1397,101252260268175301039226928),(1398,9039913523944877555868),(1400,864757652734271518),(1401,1116999922856960055),(1402,1008892084880662553),(1403,123154966773785),(1404,2596448045517486203315688227454990),(1405,3481963),(1409,3416427),(1410,128655343706227),(1411,968374537145409671),(1413,117657408643097),(1415,111225898279992691517685777),(1418,3449191),(1419,995414828352340162),(1420,70125667395848190443806784),(1421,7084387452663326171179),(1422,8523413693231168536719),(1423,9298280542512233455817),(1424,1135043461848514738),(1425,9187577558973267247304),(1426,12953518129),(1429,136352395346072),(1430,16175136976),(1431,1094477526070509718),(1432,75264524642109967362801817),(1434,19949416053143155257720838),(1435,133605831188693),(1436,1094498968359362743),(1437,1013429226861772953),(1438,2535603292889062664220725840937040),(1439,316948317316753594907674402878),(1440,76473708761179823231574216),(1441,127007620407462),(1442,13356005721448725102666),(1444,8523269556600267137170),(1446,16980345009),(1447,12765709902292852490266),(1448,292188912363311109422581432394),(1450,911162559004888583535338201129),(1451,1099011914909311159),(1452,940873120095352194018654560305),(1453,7627097171416302116710106792591401),(1454,2535581007851665260734022372622370),(1455,15101075502),(1457,1094473127419174958),(1458,1121523315976626377),(1459,9150666051479267909830),(1460,2535600817311215543840439949131810),(1461,133605831123122),(1462,15348267597156779409470),(1464,2596457951153826611659595391402046),(1465,21270183535852147602715405446701342782),(1466,15052993570294320398402),(1469,130303940485286),(1470,2596450522304369688635716151885850),(1471,7158129430351393734795),(1474,21270122678717397559228458738624315423),(1475,9187573055923462799573),(1476,136902151110809),(1477,76171514204273961841959128),(1479,16174817425),(1480,11621863147635481206815),(1481,108203325476542386793103430),(1482,224308023345251),(1483,12802616914984861286462),(1485,9150666051479267770566),(1486,1121530463808970968),(1487,981899631557959818),(1488,777463220266303735857462722591),(1490,16711688345),(1492,104576695564619044209549341),(1493,12765561280205473407007),(1496,9298276039462093471922),(1497,9298276039463033012434),(1500,626472924550591456758220398737),(1501,9187577545776577298584),(1502,9150449852305653301398),(1503,136905372786896),(1505,8929260061856313491623),(1506,132506990280785),(1508,139104933011676),(1509,1581113),(1510,316946806196426601916638249030),(1512,129207783759947),(1513,7158129430352400441490),(1516,111227706128470859347460176),(1517,1117024664487215270),(1519,1581105),(1520,16980467932),(1521,9335169527061367455956),(1522,827042477755675723274213998664),(1523,1121523865061171353),(1524,139104395952333),(1526,1139540463869247693),(1527,129758144512187),(1529,1139532215182966941),(1530,15827882929327587393616),(1531,133053457809578),(1532,1139540461520175261),(1533,127006881423459),(1534,842273746773524627),(1536,129359785610246975551922238),(1538,972895730300797011),(1540,132506990543019),(1541,16980345037),(1542,9298276032309361516649),(1543,136902151168176),(1544,132506990485680),(1545,74962256293718162583216328),(1546,133603213631642),(1547,792719855811936392),(1548,139104933011692),(1549,16980541681),(1550,9187573052624927908041),(1552,8523413693231168536710),(1553,16980541675),(1555,75264192600716640590872729),(1556,8265136760399987286172),(1557,123616834470152191827386402),(1558,1094504467595583665),(1559,1581201),(1560,8265069165717538734161),(1562,34712091304463106888794960173574668351694030045250),(1564,1121529913046393045),(1566,8965991420965225054342),(1567,227808473021303582470382632986),(1568,12550791315),(1569,12765561280206010277917),(1570,104576584884154602153959450),(1571,511825890460695956644882892534924610175072),(1572,91280208662807758449795086),(1573,1094503917571096746),(1574,2535603293493414690876323151675440),(1576,117269494144196338226946082),(1578,1013431425616593053),(1580,133605831155925),(1581,792729752825897095),(1582,100062068219958),(1583,129205167055002),(1584,819738701575233590),(1586,132502896590990),(1587,896305464738879200475201789994),(1588,11745411214),(1589,8670987648019868237962),(1590,517287686348098951916674426899431129055312),(1591,896342341883292443312474710090),(1593,74962293182699961126068424),(1594,123155772080193),(1595,1117025214578606255),(1598,8966135548799832473746),(1599,1040432681274695830),(1600,132506721845419),(1601,8523413684433464967302),(1602,1008892088102420545),(1603,927825092632232001),(1604,1040455773166624934),(1605,9335151502766045298844),(1606,129204428857510),(1607,2596450522304369688629668636606502),(1608,93696104969681552993083430),(1609,16174817464),(1611,127008760782983),(1615,9335174031210079281335),(1616,1121528814205796553),(1617,139104933011691),(1618,129207784546474),(1619,79170139185167),(1620,113259361722383),(1621,123159128309838),(1622,128103306305670),(1623,1491007),(1624,1135039056150757441),(1625,864770299802419231),(1626,136905372475575),(1627,132506923581610),(1629,968375087236792473),(1630,927847080649941007),(1631,9298276039463032807607),(1632,8043645166094993940544),(1633,873801143859667114),(1634,106665178693807),(1635,8486430115490425069607),(1636,139104865894635),(1637,139104865894636),(1638,65289373645952675547840646),(1639,8892204438074390962322),(1640,1116998273120755879),(1641,16980517084),(1643,139103993348283),(1644,139103993348271),(1645,12550791322),(1647,1139543212648366256),(1649,309521584144385946649568280610),(1650,12322906976431257542726),(1651,139104865894641),(1652,12550807706),(1653,12953518255),(1654,12953264191),(1655,819735405792378943),(1656,71032730812578761746538634),(1657,128658296397871),(1658,15906332850),(1659,1040455770549117063),(1660,6899875013318856024094),(1661,1013426478418247825),(1663,1062978719843836079),(1664,1139540462124204226),(1666,9150666051479267631279),(1667,9187564043226314096814),(1668,133603213631658),(1669,132506923581615),(1670,111225898279992691584794671),(1671,911162559004888583535338512432),(1673,134705611301043),(1674,1121528814205984944),(1675,79169199521821),(1676,105563317608478),(1677,83569393803294),(1679,83569393516561),(1680,104576584884155152513753114),(1682,119858981978175),(1683,1135043461780512798),(1684,981896331747737756),(1685,930969599633477189230731780152),(1686,1058452577610760367),(1688,102816082534539),(1689,1581227),(1690,8265123242997524987979),(1691,94904624722236330264051738),(1692,1089997561647743031),(1694,69518842685763405895426071),(1695,123154966241305),(1696,767558491911829442152278450223),(1697,9150620988537844391975),(1698,128652524994657),(1700,1008889885857685535),(1701,123155503644737),(1702,133606434889911),(1705,968380582781444234),(1706,15033172058),(1707,532543),(1708,516143),(1711,102266796662923),(1712,12953444497),(1713,138555110088899),(1714,1099011913835569335),(1715,20771662180298961502433189843016482833),(1716,130306087723150),(1718,109414096011096783904923722),(1720,837770698042949747),(1722,15089981642828732096546),(1723,102816284008587),(1731,2454419175439955638654474631176226),(1735,1121530463808970936),(1742,936845490053587080)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2242575 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4e41038abb0f3d 0x1b12095c3110de2 0x9bc06e825d0e0e 0x1acc3cf82930156) (w 0x81c3ab86f50026 0xbd417b81bb025a 0x12b441880151346 0x4ac394832d02f2)) (q (w 0x21a40168863032e 0x21ac15980a90cae 0x1594186826b0906 0x1a84079884f007a) (w 0x13ac42e88510622 0x5627788590b72 0x1e403f81b3067d 0x164431b85df060a))) (q (q (w 0x44405885f90d7e 0x21ac434824d054e 0x2cbc15282a3094a 0x1bec3e18aad0506) (w 0x286c433818f0ec2 0x2cfc3f486db133e 0xc4435081bd0552 0x16e442a884b10a2)) (q (w 0x21741cf865b01d2 0x13ac0c584ef10b2 0xefc65d403d90da 0xb1c08586490212) (w 0x1bca054c0e90902 0x63c103850503e6 0x98459781bb1642 0x21ac30c88691a12)))) (q (q (q (w 0x2144188803d0152 0xe7c32d80e90b72 0x13bc42c84eb10ba 0xa8c2a283be807b) (w 0xb1c32481091976 0x2ae07488570902 0x342459781bb0529 0xda4673886681bb)) (q (w 0x1e8406e8ccb0b06 0x16e418886a1133e 0x1bcc53384a481bb 0x44433b82070966) (w 0x6ec17b8cf5031e 0x21a46848261165e 0x2ac43580dd0c32 0x219432d839f007a))) (q (q (w 0x13ac42e88510622 0x3a427788590b72 0x177c2828bee807b 0xc4a06ec2a5049a) (w 0x6ec03f82f90222 0x3740c78c8f0416 0x1bec556846f0b06 0x286c3d78b710ec2)) (q (w 0x21ac3848c01064e 0x62c43680a9159e 0x218442583110d42 0x3a427788590b72) (w 0x21746a688690cae 0x1e841b440dd89d6 0x160c2c9899f10ce 0x2ac4358ccb0e12))))) (q (q (q (q (w 0x3534434865701ba 0x21742dc8015007a 0x13bc275885110b2 0x213418886a10462) (w 0x165439d401580ee 0x17442c18b58807b 0x1a844cf87d30442 0x37619785d08157)) (q (w 0x3ec4a1865b12d1 0x2ae25c80aa81f7 0x42e4b786511279 0xfac1ef81f71129) (w 0x6ec2b885830ba6 0x44417b82f9049a 0x1d8438a8afb169e 0x1fa436d868d0e9e))) (q (q (w 0xe7c32882210d42 0x218c5c3811c8257 0x1ba4311848101ba 0x884432812b1486) (w 0x2174277885910ae 0x376275886d109e 0x1414095c59700ad 0x155443181970a56)) (q (w 0xc3434689a70a82 0x21642dc885d0ca2 0x1b7416b88628273 0x18044348c51005a) (w 0x21ac1598637159e 0x15043e189a70272 0xc34055899f0d1a 0x194406e8565007a)))) (q (q (q (w 0x88418886a110da 0x8ac43388611096 0x13ac42e82290fe2 0x213c27788590b72) (w 0x219c42b822107f6 0x13ac11487f10456 0x2b3c6b2886881bb 0x1f0c20f86370bee)) (q (w 0x267c1948b3f0a82 0x21b432886a10156 0x14cc2e841b390d6 0x98459781e31642) (w 0x186c43488631a12 0x7ce43583870c32 0x219431b8d4d1a4d 0xca40d985410f86))) (q (q (w 0x21ac0f980ab133e 0x21b40c580a90ca2 0x16e406e80e9070e 0x2144433885910ba) (w 0x8ac11884ef09d6 0xc4435080150442 0x246a00ac077109a 0x24a206ec9190b0a)) (q (w 0x186c43141b3953e 0xd45fc41f390d6 0x7de033809d1ad2 0x2862118c1bf18cd) (w 0x97649b887911f2 0x1272135cd1314a5 0x9de27d866d07da 0x80e2f682030bdd)))))) (q (q (q (q (q (w 0xa5600a82d30105 0x304422a8bf309b9 0x2192154c6730cee 0xaa42c18593044e) (w 0x8a443387f114ee 0x217442b82210456 0x21ac23686348553 0x14843ac8c190852)) (q (w 0x218c3578a990a0e 0x2cfc25287550162 0x14142fb84b317e6 0x15cc0c786730cee) (w 0x323c03c807f0b06 0x6fc4e78227073e 0x212c42b82d310ca 0x1bec3f4876110aa))) (q (q (w 0x2bec4cf87c30db6 0x2c62dc865f0d1a 0x164c0c182470dcd 0x141402b418390ae) (w 0x19dc2fb84d90bbe 0x219c1b485830ce6 0x328c43482570306 0xb4c3508367109e)) (q (w 0x197c27788590b72 0x1842159c4eb10ba 0x150c3398863005a 0xfd41b485c70b06) (w 0xacc435818310ce 0xaa40bc88310162 0x1bec3f4874f05a6 0x2bec4cf87a10db6)))) (q (q (q (w 0x197c50d8aad0d1a 0xc4435084eb10ba 0x60e27788590b72 0x176c12685050be5) (w 0x2cfc1078573083e 0x1a3457d81bf073e 0x83e2fb85b90cbe 0x13bc1b38139109d)) (q (w 0xb454e413989d6 0x102c09c8acf10d2 0x219c3f880ab0ba6 0xb4c110822b0452) (w 0x267c3e9866d0b06 0xb8410788650cbe 0x62c43682ff0b72 0x13bc42c84eb10ba))) (q (q (w 0x9da055c6a10622 0x7f431982bd0fbe 0xa9c13a86d310d6 0x17dc10780ab189a) (w 0x21b40c582ff05c2 0x27dc39787d30306 0x197c3f486db133e 0x218442c885d0b72)) (q (w 0x13bc275884b10aa 0x213418886a1052a 0x3432055c01500ee 0x15041fa85731562) (w 0x80c32288670a0a 0x1a843048403173a 0x219c13487f08273 0xa14110822b0452))))) (q (q (q (q (w 0x6fc1cf813910da 0x1204432886310d2 0x290c18686230c42 0x1a0434382d3109e) (w 0x2174277885910ae 0x91c3f5413989d6 0x49c2a64183870e 0x1e8417785730b8e)) (q (w 0x1bcc3788a071606 0xa8c126818f040e 0x81e0df80e91976 0x11a404d85e50b91) (w 0xec41c280350a72 0x7dc033899906ba 0xbf441880910a9e 0x1fc10382a7002e))) (q (q (w 0x27ec0378079194e 0xaec0c1886707ea 0x1a1c18886a10806 0x215442588570d02) (w 0x186c43180e904f6 0x1c24432839f037e 0x13bc42c84eb10ba 0x4e4435861910d2)) (q (w 0x15cc671866a80f3 0x1c7c38c8afb0fa6 0x18042828ab68307 0xba412687051642) (w 0x9ec18882230306 0x19aa0c1c2ff037e 0xa9c31583170fba 0x30fc0938183002e)))) (q (q (q (w 0x1e4436818b05fe 0x219443481bf073e 0x21ac38486190c36 0x217409c827b06ce) (w 0x212c42a886110b2 0x1a0414a84ef09d6 0x5416980ab0d0e 0x1dc350884d0622)) (q (w 0x5e09486ac802b 0x7ba03cc54119bd 0x5ec68040ab8aaa 0x60e3f282f48273) (w 0x15cc2b681bb0b06 0x26820c5c5050a2a 0x15c2bd8357078e 0x81466541ef8b26))) (q (q (w 0x353466441f791fe 0x1dc00a885e840b 0x5e0938016802b 0x15a03bc6091835) (w 0x222c4f4420797da 0x23aa107c5550b26 0x194432b88ef1946 0x8a66ba863a8447)) (q (w 0x133c0228b43082d 0x4e41538c91031e 0x164c3bf8d150aaa 0x9a627788dc8273) (w 0x65c0df820d197a 0x16dc31186db0df6 0x23a41f5811884eb 0xc2421883df0442))))))) (q (q (q (q (q (q (w 0x236c65e88df073e 0x1d3c46e84ef09d6 0x4662db86230fd2 0x2d3c0dd811105f1) (w 0x32f446f839f041a 0x237427784eb11b6 0x9d445e811911de 0x1fa436d87610df6)) (q (w 0x221c0cb86230b6e 0x13ac46e411991ce 0x196c13bc8df04eb 0x46647288e70232) (w 0x2b9c1cd843111d1 0x120453542858b02 0xa5466f8a88852b 0x1414289852b0a82))) (q (q (w 0x13bc46d88e5050a 0xfc41b181c8852b 0x2d3c1ef83e31756 0x30d2154c4b90b6e) (w 0xe041ed84fb18da 0x160c295852f0bb2 0x16042bf85050a26 0x12e4154839b073a)) (q (w 0x8840dd829511de 0x32f446f8309041a 0x237427784eb11b6 0x27dc37d87d3134e) (w 0x267c346874f0ec2 0x21cc47187e90db6 0x16dc42988e111ae 0x229447281970c46)))) (q (q (q (w 0x15d40c142a98aca 0x126c21841838af2 0xace1fa874f13ee 0x1e0c29582291729) (w 0x188c2db82b30f9a 0x8a62a18657032e 0xe8424f85cb147d 0x1adc3a78431073a)) (q (w 0x83457085c08567 0x11bc15986f90f56 0xfd42a1822908da 0x328c47681ef11d2) (w 0x16dc46b887311c6 0x159445288e5032e 0x237c32b88eb11b6 0x56c08887f283df))) (q (q (w 0x1d3c24d83de8577 0x263429542bd93ee 0x27a401f85410442 0x88403c42d78b6e) (w 0x1be43c1820b0a56 0x23a416b83eb057a 0x16dc43988e30452 0x1e62b281970c46)) (q (w 0xfac06c80db0675 0x23a42c982d70576 0x238c35b874f0566 0x188c2db88d710e6) (w 0x23ac32f88bd032e 0x23a206cc5050cae 0x8842a0854319be 0x1be43c1820b0a56))))) (q (q (q (q (w 0x1e4236846f01b2 0x7bc2828ca311da 0x32f446f865711d6 0x237427784eb11b6) (w 0x188c2db885311c2 0xaa445288e5032e 0x23bc328827680f3 0x464154807901b3)) (q (w 0x2294443899b11c2 0x91c3fc4079802a 0x4661f583f70ba6 0x82c11081530ba5) (w 0x4641ef87510df6 0x238446f839f0b42 0x54e65e88db11b2 0x23940cb85b704ea))) (q (q (w 0x238434e88e906ea 0x7be452826911ce 0x12541038ca30a25 0x29e41ba82770b26) (w 0x7bc470869d11d2 0x54443899b00f2 0x23aa03cc01504d2 0x12bc31085831832)) (q (w 0x298c3a687a10d1a 0x309c47485410862 0x22944cd88871662 0x2c6c2b941ef91b6) (w 0x10c43a58b030316 0x14543048b9d11d2 0x13c424081ef0a0a 0x238424a865b073e)))) (q (q (q (w 0x236c47385b300f2 0x9dc00a8887197a 0x9e4051418b802a 0x14fc64b8021031e) (w 0x8bc15d41ef9906 0x160c1e188bd0f2e 0x15cc2b681bf0382 0x1fe40f785050a2a)) (q (w 0xf8c1f583f706be 0x1bec57d843107be 0x1b6c34686b70e9e 0x21cc32d839f0fd2) (w 0x16cc452899b11ae 0x706330888711ce 0xfac1fb81ef0ff1 0x70413b422986be))) (q (q (w 0x214c470818b14b2 0x221c65e88db00f2 0x26d4218418b802a 0x2cc42a088e908b6) (w 0xe7c2788481184e 0x32f446d88e1092a 0x5403c8277110e 0xf8c11483de8383)) (q (w 0x9da114c99b110e 0x1bec114822f873e 0x29643f486db0e9e 0x1e44cd88e10382) (w 0x221c65e88db0b66 0x1dfa0e0c64f002a 0xfac08888bd027a 0xf7c5a78bab11d2)))))) (q (q (q (q (q (w 0xe7c3a787610862 0x179c17a42798972 0x6ec0df8b9d117a 0x1e4c5a2857311d2) (w 0x193c2d9848104f2 0x46213cc39f0a0a 0x15b447482a98b06 0x2bec21883df0567)) (q (w 0x29643f4868d0e9e 0x12541cf84f104f2 0x236c2d9885311c2 0x9dc282864f197a) (w 0x62c47781c10a2a 0x221c47380791336 0x62e00a8269002a 0x1e841148bd1095d))) (q (q (w 0x1b6c4cf874f0df6 0x236c4cd88870fd2 0x1f9c5d541c19516 0x66445e839b0862) (w 0x2cf4652858303a6 0x23bc2fb835d0972 0x23ac651842f1872 0x229446c81c10c42)) (q (w 0x236c1fa8b651516 0x2cc42a088e90446 0x12542788481184e 0x62c03c885311c2) (w 0x9dc00a8887197a 0x4e445e41c1802a 0x229431088d90906 0x17dc56d88bc8447)))) (q (q (q (w 0xe6c2bf89e503a6 0x166c11188e90862 0x229431088db11c2 0x95c22888bc8447) (w 0x286c5568b190bbe 0x120445288eb0c42 0xc4c09281c884f3 0x15fc0dd820d032a)) (q (w 0xf841cd837f0b06 0xfd421887c7095e 0x9e42a0855511d2 0x13c411188ef0972) (w 0x238443988e3092a 0x32f446d856510a6 0x1d843a78505110e 0x1b6c38a86fb0fd2))) (q (q (w 0x286c556899f0f42 0x70428788eb0c42 0x266c452818b00f2 0x5413b80151516) (w 0x72632b8276832b 0x70428788eb032a 0x65600a818b00f2 0x236c114839b1109)) (q (w 0x1b6c37d87e90e9e 0xc4a0e0ca8b1336 0xbdc088815b01b6 0x1d8435b84b903fa) (w 0x22f413b87e913ee 0x17e42ef824d04ae 0x143c4758cc911de 0x286c55681c10a0a))))) (q (q (q (q (w 0x266c470887311c6 0x2a2c46d8853114a 0x29644768887197a 0x197c66b88bc81b7) (w 0x72447582770a1e 0x65406d80d901b6 0x9a40c58079002a 0x120459840d9802a)) (q (w 0x1c5409c40ab8156 0x141412b85df0f72 0x183c20085f71a0e 0x36e2aa89e9041e) (w 0x145406d84831179 0x23a403b88eb1a0e 0x19ec1ba8a790d3a 0x229403c80d90cf2))) (q (q (w 0x1de00a88d911c2 0xd9c1418ac702a5 0x2a3446e84eb01d2 0x221c03b85b7058e) (w 0x8bc2184079802a 0x1a343a6807911d2 0x187c32a8a8d197a 0x236c44385b711c2)) (q (w 0x32f44434079802a 0x32ec52581f481b3 0x120461c83670da6 0x1e447588dd058e) (w 0x144447388e500ee 0x10c41594079802a 0x13ac46f839f15f2 0x1a343a68afb11ba)))) (q (q (q (w 0x19542838a8d197a 0x186c46d88870b6e 0x89c68488bc81b7 0x23a408c858303c6) (w 0x1d3457d83df0862 0x237c32d839f0d1a 0x221c2db88dd09d6 0x23ac06c861b11b6)) (q (w 0x1e447688e101b6 0x5403b88e511ce 0x1e600a8269151a 0x23741b38cd70151) (w 0x144c00a807900ee 0x160c2fc8b7281b3 0x195c142857d11de 0x22f206dcc010e9e))) (q (q (w 0xa9412681d3170a 0x36c0dd820d031e 0x237c32b83270df6 0x13ac0748853197a) (w 0x187c06c88ed11ba 0x1dc47088eb0a26 0x1e444388e50b6e 0x2a206cc01511b6)) (q (w 0x237424083671496 0x4e603b8015058e 0x197c47782051179 0x12a433b41538ca2) (w 0x2dc20cac57b0317 0x15fc3a985830bfe 0x128c1cd839d015a 0x23bc25c8b4f03fa)))))))) (q (q (q (q (q (q (q (w 0x8840dd815b052a 0x22f4105820d024a 0x32ec1518261031e 0x214c07485d911c6) (w 0x1d9c46e84eb11be 0x269c3a68a27133e 0x1adc5b68a670d1a 0x23942db861b0fd2)) (q (w 0x11a44f082a48383 0x26641a6835d0bce 0x2442a782070ce6 0x72607484eb0b36) (w 0x1d4c21e85ff1349 0x7f4251839d015a 0x72447784b9169e 0x4940ad81631072))) (q (q (w 0x176446d88d911c6 0x1d9c27588df10a6 0x1adc5b68a67133e 0x22f20e4c8dd0fd2) (w 0x70415381c91a9a 0x186c46d88870b6e 0x13ac46f815311ca 0x4e44768cbd11ba)) (q (w 0x1dc44388e101b2 0x20e203cc079002a 0x9a403c40d982c6 0x27ba03cc015151a) (w 0xb1c24080e906fa 0x54e0df8ba08273 0x1a74474813911b9 0x1dc03c8a7911c2)))) (q (q (q (w 0x5446e4079802a 0x2a842a780d08273 0x3a41b3835d0212 0x6e416384730902) (w 0x236446e83670152 0x2a603b8079002a 0xfd447485a10231 0x45625d811481a3)) (q (w 0x44409283af1179 0xdac234841f094e 0x2442a7899906ba 0x1d2c53381151072) (w 0x34457c83df11d6 0x32f446f865b073e 0x13ac0748a8d10a6 0x1dc46c88e10272))) (q (q (w 0x2a44768a7900f2 0x236c44388e70b66 0xac41064091802a 0x286c37d8b71155a) (w 0x23ac52b83270bf2 0x34632785b311da 0x22f408ccb9102a5 0x9340c780d104c2)) (q (w 0x3a43278cbb0546 0x34627588df10a6 0x29cc1af846b1809 0x23ac52b8ad10eba) (w 0x93408c41b991da 0x193c65f8b21117a 0x1e445d5411991de 0xbd20e0c5b3037e))))) (q (q (q (q (w 0xf7a0e4c20d0376 0x2c0c3a7856d0552 0x16cc0e486f30df2 0x10c44498b448393) (w 0x2cbc0c781c911d2 0x14140e088bd04c2 0x34415381b90232 0x32f446f839f0972)) (q (w 0x4e427580e910a6 0x2a453c807711c2 0x193c46d88870b66 0x54473809111de) (w 0xe942534091951a 0x242068c65b0246 0x15fa048c01504d2 0x11fc2cc8be312f2))) (q (q (w 0x11a4477899908ea 0x178c2ef841f0bf2 0x6ec06d85050a6e 0xa8c126818f041a) (w 0x1bec07488d91976 0x286c55688ed064e 0x23ac27588df0cae 0x16fc62440db94ae)) (q (w 0xe742c1879b0afe 0x11b431b8b710736 0x1d742fc81b903fa 0xa9c66488ef0972) (w 0x27dc37d87c301b6 0x195c6008327133e 0x13ac0748cbd11be 0x238c4758a570272)))) (q (q (q (w 0x1dc44388e111ae 0x2a44768a7900f2 0x2a2c46d80910aca 0x98c00840db802a) (w 0x166c0ca82068233 0x1f9c21841238a1e 0x32dc1cd88e9169e 0x2d3a0cac50f1896)) (q (w 0x664390839b0ec2 0x6540dd81e305de 0x194445e824d024a 0x48c47783ff1642) (w 0x13ac4298cbd11be 0x238406d850f0272 0x2a403c8077110e 0x1de00a88db0122))) (q (q (w 0x1da03cca0f0ccd 0x5600a8a8d04d2 0x213a03bc1df17ed 0x22c2048c8690c42) (w 0x22da054c6210c3e 0x54a054c0a91a72 0x65c56940db84ae 0x257448e89650102)) (q (w 0x27f44688869116e 0x4e619980148247 0x25920cac0810361 0x66658288d10cba) (w 0x24aa0dcc4eb0005 0x25620e4c92f0caa 0x81646688b31a82 0x15241cf8aa90ae5)))))) (q (q (q (q (q (w 0x230446488d3003a 0x14ac19c825904a2 0xea41478c910526 0x286c58a86b3032e) (w 0x81e2838b6d1606 0x81c45182311151 0x81e5b68b030a0e 0x232c43180db1161)) (q (w 0x1acc0918205040e 0x1bec5b68a071436 0x2a44fe81990db6 0x2314275801881b7) (w 0x22b2102c1971922 0x24e2102c2050372 0x36c09182050372 0x286c36d86b30df6))) (q (q (w 0x2a605489fd0332 0x29d206dc32f1995 0xb2406d80a919ce 0x32400a8139054e) (w 0x48e275807081b7 0x48c45642059276 0x48e09188c4840f 0x83e422816310c9)) (q (w 0x20ea111c65512d1 0x24ba114c85902c6 0x1dc19a422f89d6 0xa9c16480a900ef) (w 0x2a600a80c90272 0x36c0548ba506e1 0x30bc40140a9802a 0xbca06dc86502da)))) (q (q (q (w 0x8c619983350592 0x20c442884bb0755 0x966118801484a3 0x9de1fa8b2513f5) (w 0xb244358acf0715 0x95c1998153054e 0x7bc3fb42798192 0xf7c1af83eb07ee)) (q (w 0x3241cf808107c6 0x5413c88511182 0x2db4503899f0f86 0x1a343a686db0df6) (w 0x12e45d5884e83df 0x228c45488bb073e 0x2db453380db03de 0x145406489fd002a))) (q (q (w 0x36e12c81990152 0x17dc2a0824f0581 0xb2436989ef0972 0x22e445488b31176) (w 0x36c30c862100e2 0x147c06489fd002a 0x1c612c81990152 0x36e4358acf0c6d)) (q (w 0x36c0408bdf0fad 0xa9c16488970a82 0x267c3e180c90666 0x5409186db0df6) (w 0x6fc12b8aae81b7 0x21d448a80951242 0x27f406d88c111e2 0x66412c8071040a))))) (q (q (q (q (w 0x25606485150152 0xf841f580a30449 0x308458e835f0046 0x834110818f0a7e) (w 0x6fc04084eb0412 0x228c454884f115a 0x1bec3a68205012a 0x3244fe86db0d1a)) (q (w 0x9640cc80a90a2a 0x1884103402380e2 0x8e12c80710046 0x8e01180770029) (w 0x5c0c8807f0419 0x25cc18a8b4f0d62 0x142c3bc877b04b2 0x22dc28f839f0ae6))) (q (q (w 0x6fc43f890712aa 0x281c064896511a2 0x1bec5b68b0314ce 0x24fa00bc1990db6) (w 0x2a44fe80170372 0x5e0648023123a 0xe7c598827712d5 0x24fc16484810102)) (q (w 0x1874275897110d2 0x23440df80170336 0x145406489fd002a 0x259448e88b70152) (w 0x5e00a80770046 0x95c32a815310bd 0x281c4638d55129a 0x27f44a4865516da)))) (q (q (q (w 0x253445786210192 0x5e00a8077002e 0x24341b880ab12dd 0x252a011c6930d3a) (w 0x25441b886910156 0x5c118802280e3 0x8e00a85150152 0x8c47f823100e1)) (q (w 0x5428a80a9002e 0x8e3048202802f 0x1c642e8163107d 0x25644b18d2b12cd) (w 0x3240ca80b080ef 0x233c69588d280ff 0x1fc42e40959196 0x6c46478cc70102))) (q (q (w 0x13ac03b8095037e 0xa9c2fb82210032 0x1f0c1998203066a 0x27f436d86fb133e) (w 0x144401189cb0192 0x454218884680ff 0x8a41cf82510102 0x1a343a68b6d14ce)) (q (w 0x2a40dc80708153 0x272c4fe807f041e 0x5c53d85110046 0x271203fc0150192) (w 0x1fe03f80a98372 0x8c03f8a7b14e9 0x8e00b80150a22 0x201203fca7b0029))))))) (q (q (q (q (q (q (w 0x1a346868a4302da 0x82c3788a270f42 0x63c1218ca905aa 0x88444b8bdb0a82) (w 0x5419983350592 0x1fc01180c913fa 0x250430e88ac8157 0x1fdc0df88028163)) (q (w 0x32a4373820902da 0xcd4110824303ce 0x1b6c34686fb0e9a 0x36e00a80c913fa) (w 0x201208ac163084d 0x1b440b686b51a1a 0x51c2a0811102b6 0x34c07c80f70732))) (q (q (w 0x2fcc4cc836b08d2 0x19cc2f281150a9e 0x79c65482d50836 0x884510824303ca) (w 0x290c4e48333066a 0x2ac1a38ba501b6 0x5c064801500fe 0x197442840238046)) (q (w 0x5b43f740ab90ca 0x2a401140db82c6 0x29ec5d28a748047 0x8e00a80230153) (w 0x331c0cb8d211271 0x348445640f7851e 0x299c03b80f71152 0x286c5b687c30d66)))) (q (q (q (w 0x3de4e589fd133e 0x217407cc16d0ffd 0x3de07b8d450cb6 0x69c1cb802b020d) (w 0x225c5ed86430ac6 0x9342fb85e701ee 0x19cc08884ab1526 0x79c17c84b305ea)) (q (w 0x29ec510824303be 0xccc19a82a70592 0x5401180170192 0x422011c0150152) (w 0x52054c46508ba 0x1a4c4b740f7974a 0x1f5c48c41158d3a 0x6fc4b141239182))) (q (q (w 0x14f44ac4195919e 0x34342b585410a4a 0xf841af81950b8a 0x48c104818f07be) (w 0x1e8437d874d0416 0x27f44cf86db0d1a 0x5b414687f48247 0x1bec4dd820b02b6)) (q (w 0x258c1de893c832b 0x1eb42e3896f1236 0x53408881950ec6 0x158c1ab835909b6) (w 0xb5408a89fd0a82 0x202c4de88048333 0x290c0b687f71006 0x90c16a8ca90246))))) (q (q (q (q (w 0x271408a83350442 0x5407b800309d6 0xe011807f0192 0x3de45d861d12e9) (w 0x219443681bd10cd 0x20120d8c11510b2 0x1fec401880b037a 0x6c60d8816d022a)) (q (w 0x17ac0dcc46b08d1 0x12e429c877309f6 0x2c41b981950332 0x6c44e58a4301ee) (w 0x13c407d89d501ce 0x4544fe8131025e 0x44465482d51ac6 0x2194327886c8333))) (q (q (w 0x290a0f7c0db037b 0x6640f781b101b6 0x77c0f282f905ea 0xcd41108ba50486) (w 0xc00b80c9002a 0x48a001c02300fe 0x1d44a78a750c3a 0x79c4008c311832)) (q (w 0x244c19a82210486 0x252c4a488c70cba 0x30c403a89bc8047 0x88412189131002) (w 0x252c0118951066a 0x32400a88c714f6 0xc4578949002e 0x34d432d83e4802f)))) (q (q (q (w 0xbe403a84ab126a 0x77c30e88011862 0x253c53a8a210486 0x29ec4a583330592) (w 0x359a011c913066a 0x90c4a788010c3a 0xccc19a82c90442 0x25443278a7b1296)) (q (w 0x3244fe80150046 0xc45789491226 0x36c0bb4003802e 0x5453e8002802f) (w 0x8e12183368007 0xa06dc61f12b1 0x114a001c01519da 0x102450141238cb2))) (q (q (w 0x22d4184895a82ef 0x14f42bf85830b8a 0x8241cd835f0376 0x1bec35a83df07c2) (w 0x1fa436d868d0e9e 0x6c6186884e8333 0x7be428865f10b9 0x2102102c3350029)) (q (w 0x5c103c85f1596 0x19cc1e48aec841f 0x5b43fd42259442 0xd940cc822990b2) (w 0x3e2118c2d51952 0x1d241ef40f98cbe 0x7bc07c88c1012a 0x6a42ae89cb0462)))))) (q (q (q (q (q (w 0x132c2fb86110a1e 0xd941538a210ce6 0x15f4654822114ea 0x1141cd81e703be) (w 0xb24102824305aa 0xc51680c90272 0x177a07cc07f002a 0x30b42a5891d16d2)) (q (w 0x6442a985c50b8e 0x246c48f8921198e 0x230447889151152 0x82410583df030a) (w 0x1bec35a874d155a 0xd9436d868d1436 0x1d8a0c2c2210192 0x6465d58125032a))) (q (q (w 0x644451861d11a5 0x3dc27580b10972 0x53207bc9c90362 0x6620c8c4a90962) (w 0x30c40d4855d0cbe 0x252c0fb89350c3a 0x244c45788c7129e 0x88453a836501f2)) (q (w 0x1140c881e71952 0x324164824303ca 0x81403f8003145a 0x61207cc139002a) (w 0x8841b282d501ee 0x61207bc0c91952 0x253c4a5861d1862 0x3e40bb80f7115e)))) (q (q (q (w 0x7946548a750322 0x15f428280450736 0xb2412181e703be 0x4e403f8a2d0192) (w 0x3de0018205002a 0x3e651084a90449 0x187461886530309 0x231c4a7894b12a2)) (q (w 0x3dc07c8017115e 0x1142be839b0a0a 0x90c65481df03ce 0xb2403f8a75040a) (w 0x28b406480030272 0x194449c4017802a 0x171c6a18c0d0a86 0x42c37d87a10416))) (q (q (w 0xf740cc875114c6 0xb5411480f79396 0x3da07ccca906ca 0x3e4489894b1862) (w 0x54407e803106be 0x6a42ae83c901ce 0xed400884f10306 0x23c654839b0686)) (q (w 0x4c45fb8c6b14c2 0x79c1218045025a 0x88441981d303ca 0x29d41b289a3066a) (w 0x5c03f81390592 0x540018a2d0192 0x3de022833480ff 0x3da07cc1d31a52))))) (q (q (q (q (w 0x1fc41980f90962 0x29f400b80150006 0x141c0574003802a 0xcd41218976802f) (w 0x249400a800309de 0x23a2001c00309de 0x234200ac82902fe 0x205a03fc6570cbe)) (q (w 0x24fa07cc16f02d2 0x1fe03f88c50cb2 0x25b207ec16f1a35 0x2092085c8b50c3a) (w 0x20aa09cc8130c46 0x1fb20bfc8210cae 0x60e0b681690486 0x5cc0b481631019))) (q (q (w 0x5ce32d8d2082c7 0x207a0c2c0f910a5 0x5f440741919616 0x7b400183350306) (w 0x5b468f417d89e6 0x1fc40b487ec832b 0x1d43ff4195832a 0x8b410541999222)) (q (w 0xd9449e87ff0332 0x248406e866c8333 0xc0be818483ef 0x2cba102c4f303da) (w 0x88c4b9420b804a 0x186c46942238512 0x3b439342259196 0x186c4ae422981d6)))) (q (q (q (w 0x187c4b8422d8c32 0x2472116c22d12be 0x2592118c9170c3e 0x267c4fa40db81b6) (w 0x230432f89108487 0x9462a18242849f 0x1f1c4cf86630869 0xfd430d8543135a)) (q (w 0xfa45e1844a84b3 0x9e62c28b7084ef 0x259a141ca711279 0xe4401c42858c36) (w 0x2d8a144c09b0142 0x4bc245428d9ab2 0xa5651582ea8527 0xbba154ca2b05d9))) (q (q (w 0x28ac3eb42b19456 0xaee3108c908567 0x2afa15eca2b1a6d 0x1a442c542c18c42) (w 0xb5e34b8d0e85ab 0x3e20fec69903f9 0x35645af41838306 0xbae28c849685d3)) (q (w 0x338a176c51b0f35 0x187c3c741898312 0xbee5158c3e85df 0xc2217ec51b0759) (w 0x196c0a943098636 0x70632f81c082a7 0x2df20acc51b02b1 0x1a4c170430d9456))))))))) (q (q (q (q (q (q (q (q (w 0xc462d88d6685c3 0x31b211ac31f0469 0x103c1a543138d32 0xc5e34f87de862b) (w 0x2e4a18fc50f0bd9 0x28ac16043278b52 0xb5e2d482d68583 0x622194c38d163d)) (q (w 0x28ac0a941898a3a 0x476123811c82a7 0x6a188c64f0621 0x16144a4401b8d26) (w 0x209c32e88148657 0xcde1a285ec865f 0x24aa19dc11b0f81 0x34cc684433f873e))) (q (q (w 0xb5c3d2899c8697 0x256c2da891a85af 0x2044661434d92f6 0x2a3c090436783b2) (w 0x16d448943698342 0x1f8c01b437d928e 0x9462d48250806f 0x20c442e84c10675)) (q (w 0xcee433885110ca 0x6721bfcb371765 0x1af438286e30002 0x146c0574001830e) (w 0x9bc0d780010a2e 0xacc0a982bd041a 0x16c448b4001837e 0x9be1268152833b)))) (q (q (q (w 0x252215ec58305ad 0x5ca16bc8c70cba 0xd2c17943878236 0x98c34242f3866a) (w 0xe2e04283c08697 0x2cba1c6c0f91a31 0x261447443918356 0x38607480e0874b)) (q (w 0x214a1d4c12f1061 0x38440d40d981b2 0xeb60758bfc8757 0xebe45e865f11bd) (w 0x3640bc816f1061 0xec64c488e481b3 0x239c46f8c4511b5 0x284c0b78756877b))) (q (q (w 0xebe0b783ae8783 0xd721e1c7e719c9 0x165c63b43dd9682 0x232c2da88c087cb) (w 0x6760ce895887d3 0x6742d785b51231 0x22f400b88ea833b 0x17d200bc8e711ca)) (q (w 0x7ba1f6c0c3018a 0x141c63341ef875e 0x23ac46f88e711b6 0xfc659b84da875f) (w 0x13ec5a783bb0a8d 0x1d9c53386010bfe 0x267c5b689a50486 0x6a121c4b90c36))))) (q (q (q (q (w 0xaf200dca0705fe 0xaf633a86770bee 0x28c21ddc1cb043d 0x10cc2fa43f7846e) (w 0xa8a1ffc26307f7 0xca420c440385a2 0xe261c483768653 0x10161a883411735)) (q (w 0x170a204c1bb0d49 0x26a4442440b964a 0x31f2207cb371766 0x10461a38345001e) (w 0x5ca20bc61d1165 0xb9445243c38786 0x1a5c347896e85cb 0xadc2d589628833))) (q (q (w 0xa0e141893a8843 0x1096347869112d9 0x217442c8b3f10c9 0x10a609284a2884f) (w 0x6560ca8af71045 0x10d64a4816f11cd 0xf0a225c16f11bd 0x352447043c3824a)) (q (w 0x114e0b788ee88a3 0x11ce4a8846f90da 0xbfc5d58a0f14e1 0x24d44a48d3510be) (w 0x2172241c8e11296 0x10d4432444b8896 0x125e0b78850890b 0x20fa24dc75b02e5)))) (q (q (q (w 0x574429449d82c2 0x20320aec839102e 0xc0c17d449f82ce 0xb64538411b8236) (w 0x1d843e9857102e6 0x1f243f4899f15f6 0xb662c286911456 0xa0e46f82ff0505)) (q (w 0xfd4181cbf50fb5 0x29c2254c93d0506 0x5bc43383f50606 0x280427d430385fe) (w 0x23a442983f51756 0x12a4242839f0606 0x105c4b3430389e6 0x24f40208866882f))) (q (q (w 0xe7c55281728083 0x1e9a256caa70eb6 0x138a203ca2b080e 0x1f4428783d1166e) (w 0x217424e88de895f 0xd5c1ac84da893b 0x236c2d888e68963 0x24ec2d889108977)) (q (w 0x132627387ea897f 0x65c31186f70419 0x1ba42c187d4841b 0x132e2598b2d0ba6) (w 0x15b40fe85890ea5 0x109c58189f7024e 0x290c5b687e9080e 0x2cdc5c3850510d6)))))) (q (q (q (q (q (w 0x132c1e784db0876 0x5dc51585d90966 0xe7c430885f05a6 0x21c08c44cb90ca) (w 0x68410e804f054a 0x904265811981d2 0x217c1c6800309ce 0x139c65584c906ea)) (q (w 0x112426d44cb85fe 0x160c2e985f1079e 0x19b4120824d0bee 0x1f4c53f82950cd6) (w 0x1d8c3ad81bf0d72 0x4941cf817305f6 0xb4c0bb84b3086a 0x90400142fb86ea))) (q (q (w 0xf3c1e885d3099f 0xe342888b3709b6 0x132417d885f0996 0x132e17f84e71956) (w 0x2962269cb870239 0x46612084d30232 0x54c18c828b0001 0x147c08c80c9197a)) (q (w 0xe344738a2b0bb2 0x23b208cc853024a 0x239459b861b023a 0xe7c47081190a22) (w 0x2bec3b186b90df6 0x5cc5338b6d0ebe 0x239c6558853024a 0x5dc27383750966)))) (q (q (q (w 0x13242658a2b05a6 0x54e22589348233 0x32aa08cc4e70232 0x12ec17f82af05f6) (w 0x139c2648119097e 0x143c1e883f08233 0x21c555428b8fa2 0x11542f882630022)) (q (w 0xf41c584db0892 0x6bc56242fb8482 0x25fc196852b06c6 0x15c31886330a0a) (w 0x26841f583cf09f6 0x49c300866d0b06 0x28e44fb8b150252 0x286c20382e10e5e))) (q (q (w 0x7cc36d8b6d0fd2 0xbfc51584b310d6 0x218c425885510c2 0x15fc13f82188633) (w 0x14ac1e781cf031e 0x160c2a085050ba6 0x17dc3368645085e 0x286c1708a39162a)) (q (w 0x12cc17d81b116da 0xc145886310be 0x217c1c68319099e 0x12c416981771456) (w 0xbfc08c828b06ea 0x8662738cab0fd6 0x22bc13fc2fb0005 0x101c4a388230c46))))) (q (q (q (q (w 0x864092816f02ce 0x5dc25982ff0fd6 0x464145837505a6 0x71c186421989ce) (w 0x1d4c5ba80b30dde 0x90401e84db0876 0xe841ce800303da 0x27dc5d5842903fa)) (q (w 0x186c5b687e914ce 0x5dc51585d90966 0x494273856505a6 0x29c1b087528633) (w 0x14142a082670a52 0x115459b86450be2 0xbec01e84db0876 0xe7420f80030482))) (q (q (w 0x299c58a8bab0852 0x17642598b6d1436 0x139c16981771456 0x188c13f88a4807b) (w 0xe3418c88ed007a 0x238442988e50fd6 0x86447188db11ae 0x139c08c828b06ea)) (q (w 0x8661e789da807b 0xf6273803d02a5 0x5bc46d85b511c9 0xa2c01e8a8306fa) (w 0xaa201ec4e70232 0x4660928429140a 0x17fc33681fd05d9 0x1fa41708a3913ee)))) (q (q (q (w 0x216443581f316da 0xbfc08c885f10aa 0x186c5cb41199456 0xbb6282837e84ff) (w 0x31ca01eca7b0079 0xc6626d82fb879e 0x200406480731399 0x28ac1108249047e)) (q (w 0x8621bfc85f1226 0xf121f8c3c9008a 0x1d1a25fc007017e 0xf3c12485d71712) (w 0x99a124c3d307a2 0x114c4a844cb897e 0xf4267c86d09ce 0x1f84265403d94f6))) (q (q (w 0x132e22484550be2 0x7de46d82ff03ed 0x101c0b982ff11cd 0x134e5158b6d14ce) (w 0x239c16cc39f05b1 0x134c56644e391d2 0x186c47244d3880e 0x108448c44ed91da)) (q (w 0x7f418b42b7856e 0x252443e896312ce 0x1086212866d0a36 0x19b4210858510cd) (w 0x7dc1fe84e305fe 0x1cbc51c89f7024a 0x1b6c5b687e909a6 0x109416981771456))))))) (q (q (q (q (q (q (w 0x18b459e4421856e 0x16141fa84e38c52 0x13e6432886710d6 0x32ac241830302de) (w 0xadc21282d302ee 0xc0a284c4b30842 0x239c1fa858509c6 0x236c47088e911da)) (q (w 0x5dc25984210a12 0x108615b842505a6 0x267c35a862d08b5 0x24ec25487d30fb2) (w 0x244449e82831282 0x12cc2738421126a 0x109416981771456 0x109a141c03d056e))) (q (q (w 0x35843fd44218852 0x14140578a7f02da 0x2164214841f0bda 0x37448c8b710bee) (w 0x2c0c53382d31226 0x28ac21282b716da 0xb6616c8040815f 0xc340ad8081038d)) (q (w 0x2dd405980ad0dde 0x11b41d0839d0ea6 0x7f40928bab0852 0x258c4b388650f8e) (w 0xff416c894912a6 0x26ec53389f7015e 0x176436d8b6d0fd2 0x109416981771456)))) (q (q (q (w 0x28cc53f40ad856e 0x71e48980af82fa 0xff616980af1295 0x1d7c0648afb044d) (w 0x28ac42f8bab1466 0x13e427d4227873e 0x1f6c3ad89f71756 0x1382254c4250fa6)) (q (w 0x12a433386270c52 0xff42c2822707ea 0xe7c0bb82b7084a 0xbaa113c2d3038e) (w 0x274429181b70702 0x29c435a830108b6 0x2eac1e184a90ebe 0x21ac440896d07ea))) (q (q (w 0x5dc1cf8227129e 0x71e16981c7056e 0x2b40e380af1291 0xf416984b309ce) (w 0x18c44db40ad8506 0x71e1fa87c704f2 0x2b427380af1269 0xc9a056c2d30506)) (q (w 0x7f45b442278a0a 0x216442f88551096 0x5544294283824a 0x19ac09288670506) (w 0x1b6c39784070cda 0x1fa44fb8b6d1472 0x2d6a141ca2b069a 0x282c2368b5d0cca))))) (q (q (q (q (w 0x150c1fa87c703fa 0x235c47488e511c2 0xbfc180887311b6 0x27dc3d087c30506) (w 0xd3451587e9133e 0x186c1d889468507 0x109416981770506 0x253c4c888ec8507)) (q (w 0x139c14582830703 0xa0e056803d0966 0xa1fec43304cd 0x20a4254c335047a) (w 0x219c0b68169100a 0xe6c07b44e19296 0x2db453384b3094a 0x28ac1698177084a))) (q (q (w 0xc9c1b186ae81ef 0x11b416a850516ea 0x9640fe8543081e 0x218c42c88551096) (w 0x494093885f10c2 0x1fa44fb84b30252 0x286c58a899f0f42 0x4a65158425069a)) (q (w 0x216416ac1691039 0x138409480f686c7 0xa2c1a684b10506 0x5dc01e80ad09ce) (w 0x12a441640f785a6 0x21ac0b681691012 0x139c14180f7129e 0xb4c057894681ef)))) (q (q (q (w 0x186c057894e8253 0x139c14580f70252 0x2be05682d30506 0x24e439f8361074d) (w 0x160c30087d1031a 0x19b4335834907e6 0x28e43a78155062e 0x1b6c5b687e90e5e)) (q (w 0x23e42b28a2b0966 0x24442d58879126e 0x27c0cc40f785fe 0xed40288a7f03ce) (w 0x1f741cb838f0df6 0x63c0d0866d132e 0x160c1e881e906d6 0x1f4420788850eaa))) (q (q (w 0x275c058861b1272 0x28ac25982ff01ee 0x24f421282d302ee 0x139c14540f79282) (w 0x19ac139863682ab 0x14ac0d78b6916ba 0x11b451f86dd0a1a 0x96450581fd0b8e)) (q (w 0xfbc273893507ea 0x27dc3d087c3162a 0x1fa44cf8a1b1472 0x28ac2ec84b316da) (w 0x23e42b282d302ee 0x24442d58879126e 0x2b40aa89390a86 0x250401e893d084a)))))) (q (q (q (q (q (w 0x55449c861b015e 0x2b605680af1282 0x28e40fb82d910c9 0x134c5b6812514ce) (w 0x5dc51584b3056e 0xa2a057c03d05a6 0x2bc60e84af18aa 0x4942034155815a)) (q (w 0x236c42c82ff031b 0x1d4c1c181fe8333 0x1f1c186843d0166 0x14140dd81250852) (w 0x23a442988e511c2 0xee41e4857b0afe 0x136c2c1851b05fe 0x17dc22a8b710cd6))) (q (q (w 0x139c25881991646 0x299c51c8b15015e 0x5541a68b6d1436 0x5dc51585d90966) (w 0x2be056803d05a6 0x116c0db838305d5 0x1d9c3d089d109f6 0x23842c284ad07ea)) (q (w 0x21cc46d88e911ce 0x239a0aac2ff0602 0xd7c5fd41999366 0x1ad4672856d08b6) (w 0x1f4c3ec8a63154e 0xe7c538858507ea 0x32ac0cc83a5035f 0x139c14581550906)))) (q (q (q (w 0xb4c0bb84b30a3e 0x1a1c0568625007a 0x188c4594155815e 0x2fc4ec41b792b2) (w 0x161403c817283ef 0x15b429383b080f3 0x1f4c5318aa719ca 0x2614538858507ea)) (q (w 0x5dc2418199073e 0x32ea0ccc68705a6 0xa0e1c68273858e 0xaa409281b110be) (w 0x15fc44281bb0bce 0x1f741e883c90d72 0x17dc22a866b09b6 0xb4c0bb8cab0332))) (q (q (w 0x2b4057815509ce 0x2b459184b3007a 0xf427384b102aa 0xa5412682828333) (w 0x17dc33587dd0d72 0x2c8c16981770966 0x23840928623114a 0x2b40cc885311ca)) (q (w 0x139c2588155015e 0xee43014199807a 0x1e422284db06c2 0x239c1818b370786) (w 0x5dc2ec84b30a22 0xfd447288d705a6 0x214c09288e111d2 0x103413980f88507))))) (q (q (q (q (w 0x8a4234429585a6 0x179c58381db06ee 0x8142bf857b14fe 0x136c1e883c9052a) (w 0x238425882d308aa 0x188c45282831646 0xbfc180885311ca 0x139c2588cab0332)) (q (w 0x189401e80af02aa 0x1a5447440af815a 0xf405781558d22 0x1ae413785ee807b) (w 0x5cc0e087630a0a 0x652057c125073e 0xc0ca4199985e 0x139c0e0cc2f1466))) (q (q (w 0x17ba01ec03d0453 0x9be3f085ed07fa 0xa0e4ad86231169 0xf414ac4e702a5) (w 0x217416481828553 0x2b415483350666 0xf601e84e7126a 0x133a056c1691041)) (q (w 0x10644ba4183807a 0x5b4617880a8553 0x60c273895110da 0x58424f403d807a) (w 0xb664d0834c8307 0x236a175c3030905 0x252a180c913190e 0x186c0c643038656)))) (q (q (q (w 0x4620c6c94710be 0x17fc0fe88530ea6 0x27dc09281270a3a 0x186c3f4840705c2) (w 0x28ac2ec818d0762 0x9f4297411986ea 0x13ec65d83db114a 0x27dc58a824d1756)) (q (w 0x286c18682a714ce 0x186c1218b6d0fd2 0x238442988e5024a 0x46417f887311ae) (w 0x14140dd83751456 0x15942dd857b0afe 0xbfc0c641198702 0x6c433412791c2))) (q (q (w 0x186c12c8b6d11d2 0x28ac08c81270762 0x238200dc3750702 0x49e1c681199a96) (w 0x219a0c6c2490329 0x2172121c82902d2 0x8f453f425982d2 0x56c03780810142)) (q (w 0x35c3f486b71a7e 0xb4c51588af0c46 0x90a11ec125128e 0x5a409c42438f8e) (w 0x1faa0d8c2430362 0x32ac17581130482 0xdc44be846b0966 0x13f425884930006)))))))) (q (q (q (q (w 0x237a089c03d089e 0xbec16c801b01ee 0x28cc65581130516 0x5dc25984930006) (w 0x25e44be846b05a6 0x136c1e883b90962 0x6e01e844f09fa 0x173c288863d0bd9)) (q (w 0xbac65540f7977e 0x1044b1411386ea 0x9f61cf8b448083 0xb6641082591269) (w 0xf4407b81990225 0x11744be844f09b6 0x6c24084b308d6 0x49a07bc03d09fa))) (q (q (w 0xf427e801b0902 0xb1413582a08227 0x252c348823c84d7 0x24d4489882310be) (w 0x6c41b1423d869a 0x44c0c6826b047a 0x120407b828b0af6 0x25e41e883d30036)) (q (w 0x118425884db12fa 0x5dc51584b309fa 0xf4227846b05a6 0x3de27384730037) (w 0x124c089ca330005 0xf422784e70962 0x5a443640f781ee 0x3dc240818d905e)))) (q (q (q (w 0xf400d84e712a2 0xf614289588037 0x236c42c816b0ff5 0x6c61c3884081ef) (w 0x8f606c8c7511c1 0x252469a8bab10bd 0x290c0b78a5884d7 0x27145158420850b)) (q (w 0x16c44a442e185a6 0x107433942eb9226 0x68468282a50bce 0xc5e273800301d2) (w 0x28ac13582eb172d 0x6d2195c2d3138a 0x8e404d41b58482 0x39c1e0805d010a))) (q (q (w 0xb8420f846901c6 0x6d415b8b6d14ce 0xb4c4e28a2b06d6 0xe3401a8003047a) (w 0x139c3f58a790656 0xd8e1208c108693 0xe0e06580e3020d 0xdb411c804f0021)) (q (w 0x3a4086846919a2 0x107c2fa838318fa 0x6745b68a6705c2 0xc01a83490a22) (w 0x12cc195838d17e6 0xb4c4e2801b1456 0x139c11e87eb14f2 0x33b)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2219288533456152178342371030618103156562222436227444064270),(1,15033811097),(10,1080969473886650465),(11,7342831510231565632045059540516911),(12,14362820790),(13,623995230197816030781236592699),(17,12953518225),(22,133606435250206),(27,1085464276884332678),(30,1117021365884346474),(31,1139543212648169648),(32,856727051368718100774339076155),(34,15772238001),(35,516126),(39,96768768655499),(43,8707921672962785788108),(45,85766269288473),(56,119857237205082),(59,62478746433754701144252858047463768120),(60,21270183535851543029111614094478794778),(61,9335174030108420169882),(63,133055538217083),(65,14362869946),(69,932341341542989959),(71,113261375783055),(72,133053121749022),(74,62478746433753490595119764931848126520),(75,14362820753),(76,14361829405),(84,968389930710671508),(85,128655343706142),(86,981868288160776223),(87,4949509614492260563728624028868639),(88,1117012566570098778),(90,1085484072456175761),(91,7969948304129068834952),(92,120956816351372),(94,14362574913),(96,981896331680506002),(100,11677450286),(104,12765628834200420605963),(106,2596450522304369688620321378320398),(108,12886179937),(109,1089999768120123498),(110,8855491110951476633678),(111,14462490561363849658374),(112,824242854582894726),(123,113262583742542),(124,105563317608479),(125,138554170359931),(126,10201342017),(127,138554707230843),(133,1117024661198004336),(137,15033966745),(138,138554572284001),(139,2312358120432819174024336059219974),(140,123158188458080),(141,37782326473734976247775261),(142,1121528812595069073),(144,8523269561548874842287),(145,38689869474234035106930714),(147,15033958552),(148,1035951072550371387),(149,8892389113699881304268),(155,119859250954395),(156,1035927980054863896),(158,15906332826),(169,123159933616218),(170,131954281291901),(172,37480832969660159670681634),(174,105563586494528),(177,10470228065),(184,8634121186418619629703),(185,12765628834750780792858),(186,101167351849095),(187,138553096355963),(189,136903225057464),(190,12952805423),(191,1089990966792642584),(193,85772108046367),(194,105563317608512),(196,4612231018310575874088),(197,139104060399819),(198,138548666663009),(200,117657945899105),(201,108203325463027739284398121),(202,15033630864),(204,15033966744),(205,133055269232695),(206,22655985237711636486350920279979287154597644951611),(215,314441678697115058894462626449786212573244),(216,7018268367153132817647363280199739),(217,133056343752823),(218,1085494517279613073),(219,1053968768856678506),(220,968389381894357081),(222,138554169581598),(224,1835201),(225,896305464738879200474060775435),(226,1342104577880973322),(227,1427417854162601749760032055177059166266712126),(228,133056612188283),(247,981890284366291041),(248,75263934283242612441890950),(249,136354877857822),(250,9298262511619103187123),(251,102266997989527),(252,2596450522304369891319141471076394),(253,132502896591014),(254,12987052816778924777545),(255,886400735498763035597200810057),(256,1094503917570891946),(257,1099011914909302966),(258,6510084143),(259,123155772473440),(261,8965959893569615552647),(262,2596450519886259794987226644168718),(263,15033663632),(268,132505983885488),(273,138554707361915),(274,1117019163908300858),(275,13208891140419489685574),(276,1761473),(278,136355684073591),(279,16242139250),(280,1089997567486255182),(282,422000315732401271932901431418968512651291),(286,15033958556),(289,4868154675524935024098242221170750),(292,9187564037727346761873),(295,981897980947685454),(296,2596450523211359430959640187748408),(297,138552827404379),(298,7464503669212858717691932341559326),(300,119853277724697),(301,1094503917571219657),(302,65889777961274712714018856),(308,13893107776),(309,7018293146509753131284078854365243),(311,616567893005251421379734544570),(312,623997043402050974995499638963),(313,1121514516997619865),(314,14698414144),(315,8929260061856649109678),(316,21270183535852147602728917345766178878),(318,109412398870107956041179215),(319,104879037767557632926474302),(320,1094503917571121322),(321,1080990366620901488),(322,1116998272918937697),(323,129206375235771),(324,6493938540813246103686),(325,5111768930012228948697653322563778),(326,133602676686911),(329,12550643851),(330,119861197406298),(340,1135043461646393468),(343,133604488110110),(344,11585104749883086422042),(345,11142315338119512449038),(347,131957100494959),(349,11437499272096421175334),(350,76472675203015411734609968),(351,1116992773347090489),(352,11437499272096421175318),(362,927825092632231967),(363,1053965470590263392),(364,123159933288538),(365,126457662529583),(366,9298262516566905512115),(367,1080987064529297504),(369,102816082436238),(370,9150449851754151936057),(371,133056612221051),(372,15101075519),(373,1053965471932342368),(374,9298276039462697451619),(375,287236849716500806075570118703),(377,1139547058120122551),(381,9150670554528803823816),(382,37480722275694266527842370),(384,1008919579114799182),(385,8855491120847081283680),(387,129207784317098),(388,38690127697123120131727374),(389,1053965466362183771),(390,316949526648482626357418082330),(392,309520677302469789538792636433),(393,63145469517485875874361892038716915792),(394,4192714342501109069518553659715096171256545346),(395,626472622245417136849222557849),(396,5111781311225973638434198656811208),(399,1099011915513651410),(403,13208413754460270772294),(404,623997044361407779714067169424),(405,38884462676264128787645234364411502651),(407,1053944577587634200),(411,134156727894211),(413,594281949061048159196651315230),(415,1053959966656421963),(421,1094492919300546707),(422,131956832059503),(423,1139544311555875029),(433,1085497266058682513),(434,131955220668463),(435,129205167063215),(436,1040432681274704047),(439,7600923328665922953231),(440,138555109933185),(442,138553499058305),(443,1035941177416278150),(444,569515289851756770775348134022),(446,1035951073422860384),(447,50183245456254458655491814436700422203),(448,136354475802744),(449,7969961800084342595720),(452,1049465170840576134),(453,1058442681200550027),(454,12886147169),(456,73450729886136376067539078),(466,131954281152609),(468,842258351797813276),(469,6752188454795039784984),(470,968376736504135827),(471,492769081195015040178504886105628226355242),(472,126456722931809),(473,75264155684704996470218931),(474,981897982156300426),(475,1053962173398212746),(477,102816082608270),(478,7018293144695921616968264259731482),(479,134702188167317),(480,864771402066083937),(482,569517707998579937309006938246),(485,2842927),(494,626472622171585114112280559810),(498,1117025214511497391),(500,1035941176476033082),(502,133605830647955),(503,13577366650333038239821),(504,132506923540685),(507,106114617294987),(509,1094498968694833299),(511,1094498968694874259),(512,1085484072456282306),(513,9150449852304847995030),(514,1117024664487215299),(516,124827900211183305882427466),(517,911182206373814630190643249256),(518,134704335896755),(520,133603750527158),(523,1117021362663121002),(525,1080987069898670224),(530,136355549028477),(531,4746623651376021913115124029702174),(532,104576584816600607743238175),(535,1099011915513610422),(536,12322934001327489499150),(538,1053965470992777247),(539,1121528813870317752),(540,133055739748507),(545,856691383370994500845236084767),(547,15571148995),(549,119859653124186),(550,67707520608741791831752735),(552,1008911879848591391),(553,1135012667535925279),(557,111225787599529900205940815),(567,138551351017569),(568,1085494516071653546),(569,138553499058300),(573,1013431426757107740),(578,128657894408298),(579,1121515617918664857),(580,1121520016837673154),(581,12550619275),(583,963873135131844742),(587,102261091475514),(588,119857237680263),(589,15237492540627860709402),(590,119859653607514),(596,123158255575185),(600,1135030266232520905),(605,1053955575388168256),(607,569517707998579937309007175827),(609,15034138689),(610,102814874550420),(611,1139532216458084546),(612,14429978768),(613,338961617419128120056336216252524655026362),(614,119859250946183),(623,1135030266232520860),(630,1117019164310954048),(635,65289373785565913263767686),(645,194621209362531),(648,15705358563),(649,16242229475),(650,16242262243),(679,16980222109),(680,7158160955549590634634),(691,96768768688167),(695,7158178974896976445586),(711,307042076882518956593744773186),(740,16980541617),(838,15643415502336132235326),(851,14499438098204019736582),(857,3449143),(858,3481969),(859,3514655),(860,3547451),(876,14499591248083033849922),(877,15938563407515485061182),(880,102816082608267),(887,3350827),(893,3547439),(906,3547447),(915,124804368777350),(920,2596450522304369688634067220054038),(921,282281160255261593010564563010),(923,1058448728514674830),(926,972895731105456151),(928,133606435250378),(934,3481935),(935,3514703),(937,34458075586179676921987090),(939,80273610948638),(941,3383643),(944,3514715),(946,1080944184179867760),(948,120409074057373),(949,9335137998014409965762),(952,1053922586415644778),(959,1121528814205984976),(963,163354646046384696539016463816118745096239),(972,1085494518957662409),(977,767558491468922935149192429615),(980,601696894284350887331099623488),(984,3416435),(994,37783396492997435882717244),(995,302093037066712479041694851134),(996,15643401989337891323963),(999,1090000867430719627),(1000,601710194387062244390360170690),(1008,1121530462130938039),(1012,15790989454925808648254),(1013,15033958544),(1027,8929021365024385925136),(1049,15772115098),(1089,1094477526137757831),(1092,102815746990219),(1103,138554908754137),(1104,136355549880537),(1107,819735405792378934),(1214,121510599205058),(1216,316949526648482626907777941530),(1217,133606165790750),(1219,131956428636225),(1223,9150621011627119288416),(1225,3449209),(1226,123151745294361),(1228,977399330331181209),(1229,105565331505215),(1231,15237587132714522099774),(1234,2596450523211359444474287360557112),(1238,36876702132791713634910270),(1240,15839617219),(1242,3023183),(1244,584374197285134641396436189324),(1245,3547423),(1249,12886392895),(1250,128657491705979),(1252,136353804632183),(1253,136354878374007),(1256,13577366650333239574576),(1257,116560246309013),(1258,8965991420966902775942),(1265,1062978716085379211),(1266,16980541611),(1269,1044962122311065775),(1270,559606930624056423382736355374),(1271,1121523864993988761),(1272,1139547611231568050),(1273,117657543196806),(1275,3514721),(1279,12483739711),(1285,13577312604388730871887),(1286,981864992377716826),(1287,3121499),(1288,1134987379708313724),(1289,864771402066083904),(1290,1008886590141939808),(1291,837749804301860922),(1293,15495841549746455822398),(1294,1139534415615557826),(1296,16980345025),(1297,1040432131049119914),(1299,3481903),(1300,1117005969500332110),(1301,516155),(1305,1581231),(1307,1040432131183337622),(1309,9150593972441799458873),(1310,126456052375695),(1313,136351656632350),(1314,1049461867137515550),(1315,7158178975446732234886),(1316,1135044011537268920),(1317,1139547611231617208),(1319,106115422945458),(1320,12550815883),(1322,1062978718233223343),(1323,1117025761380720704),(1325,1117015865104982112),(1327,1139547611231699122),(1328,1094504467595583658),(1329,3383631),(1331,3416411),(1332,136352327803005),(1338,136355549806721),(1340,136354475802753),(1341,1974465),(1342,12953510041),(1343,12483674158),(1344,1040432130981970062),(1347,1135007723424800798),(1350,12886327359),(1352,1121515618656944322),(1355,927821796849270862),(1356,1089999759597133854),(1357,8634085096041432768608),(1358,1117025214578606256),(1361,132505715417264),(1363,3383659),(1387,1008889885857407005),(1390,129207784136843),(1393,129207784038539),(1395,1139543212648317098),(1397,101252260268175301039226928),(1400,864757652734271518),(1401,1116999922856960055),(1402,1008892084880662553),(1405,3481963),(1409,3416427),(1411,968374537145409671),(1415,111225898279992691517685777),(1418,3449191),(1419,995414828352340162),(1424,1135043461848514738),(1425,9187577558973267247304),(1429,136352395346072),(1431,1094477526070509718),(1434,19949416053143155257720838),(1435,133605831188693),(1436,1094498968359362743),(1437,1013429226861772953),(1438,2535603292889062664220725840937040),(1439,316948317316753594907674402878),(1442,13356005721448725102666),(1444,8523269556600267137170),(1446,16980345009),(1448,292188912363311109422581432394),(1450,911162559004888583535338201129),(1451,1099011914909311159),(1453,7627097171416302116710106792591401),(1458,1121523315976626377),(1459,9150666051479267909830),(1461,133605831123122),(1462,15348267597156779409470),(1469,130303940485286),(1471,7158129430351393734795),(1477,76171514204273961841959128),(1479,16174817425),(1483,12802616914984861286462),(1485,9150666051479267770566),(1487,981899631557959818),(1490,16711688345),(1492,104576695564619044209549341),(1493,12765561280205473407007),(1496,9298276039462093471922),(1497,9298276039463033012434),(1500,626472924550591456758220398737),(1501,9187577545776577298584),(1502,9150449852305653301398),(1506,132506990280785),(1508,139104933011676),(1509,1581113),(1510,316946806196426601916638249030),(1513,7158129430352400441490),(1516,111227706128470859347460176),(1517,1117024664487215270),(1520,16980467932),(1522,827042477755675723274213998664),(1523,1121523865061171353),(1524,139104395952333),(1529,1139532215182966941),(1531,133053457809578),(1540,132506990543019),(1541,16980345037),(1543,136902151168176),(1544,132506990485680),(1545,74962256293718162583216328),(1546,133603213631642),(1547,792719855811936392),(1548,139104933011692),(1550,9187573052624927908041),(1552,8523413693231168536710),(1553,16980541675),(1556,8265136760399987286172),(1557,123616834470152191827386402),(1559,1581201),(1564,1121529913046393045),(1566,8965991420965225054342),(1568,12550791315),(1569,12765561280206010277917),(1571,511825890460695956644882892534924610175072),(1578,1013431425616593053),(1580,133605831155925),(1581,792729752825897095),(1582,100062068219958),(1583,129205167055002),(1584,819738701575233590),(1586,132502896590990),(1587,896305464738879200475201789994),(1588,11745411214),(1589,8670987648019868237962),(1591,896342341883292443312474710090),(1598,8966135548799832473746),(1599,1040432681274695830),(1600,132506721845419),(1601,8523413684433464967302),(1602,1008892088102420545),(1604,1040455773166624934),(1605,9335151502766045298844),(1606,129204428857510),(1609,16174817464),(1611,127008760782983),(1615,9335174031210079281335),(1616,1121528814205796553),(1617,139104933011691),(1618,129207784546474),(1620,113259361722383),(1621,123159128309838),(1622,128103306305670),(1623,1491007),(1624,1135039056150757441),(1625,864770299802419231),(1626,136905372475575),(1627,132506923581610),(1630,927847080649941007),(1631,9298276039463032807607),(1632,8043645166094993940544),(1633,873801143859667114),(1634,106665178693807),(1635,8486430115490425069607),(1636,139104865894635),(1638,65289373645952675547840646),(1639,8892204438074390962322),(1640,1116998273120755879),(1641,16980517084),(1643,139103993348283),(1644,139103993348271),(1645,12550791322),(1650,12322906976431257542726),(1652,12550807706),(1653,12953518255),(1655,819735405792378943),(1656,71032730812578761746538634),(1657,128658296397871),(1658,15906332850),(1659,1040455770549117063),(1660,6899875013318856024094),(1661,1013426478418247825),(1663,1062978719843836079),(1664,1139540462124204226),(1666,9150666051479267631279),(1668,133603213631658),(1669,132506923581615),(1675,79169199521821),(1682,119858981978175),(1685,930969599633477189230731780152),(1686,1058452577610760367),(1688,102816082534539),(1689,1581227),(1690,8265123242997524987979),(1694,69518842685763405895426071),(1701,123155503644737),(1702,133606434889911),(1705,968380582781444234),(1707,532543),(1708,516143),(1711,102266796662923),(1712,12953444497),(1713,138555110088899),(1714,1099011913835569335),(1718,109414096011096783904923722),(1720,837770698042949747),(1722,15089981642828732096546),(1723,102816284008587),(1731,2454419175439955638654474631176226),(1735,1121530463808970936),(1742,936845490053587080)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2242575 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x208c18b81b50005 0x2fcc30d8167128e 0x253c52d88e110be 0xb86273823d0fd6) (w 0xc0da83170509 0x5bc27641b589ce 0xe345f981b503e6 0x1fac11e819d05c2)) (q (w 0x139c0a984e70036 0x6762c98c1082a7 0x143c1e8834f09b9 0x166c3e841b58fa2) (w 0xd5c61442858036 0x21641fa88668693 0xe9e32f8428870f 0x21044a3827f1885))) (q (q (w 0x9fe32f8a2b129e 0x163a1e1c0850781 0x11b45058bab073a 0x1f1c2a187a10ec2) (w 0x13b4474899f0fd2 0x238c46b885311da 0xd8a1cec65f1456 0x63c01843638b26)) (q (w 0x14ac6a9836d010e 0x15fc28281db0022 0x89a0c7c03500ae 0x19bc2e085ed07b6) (w 0x252c4c7818f0b06 0x2eac20f839b06c6 0x1e843b08b15074e 0x286c00180350706)))) (q (q (q (w 0x251c411899f0fd2 0x197c142816706fa 0x24d44a788e110be 0x29e451584b305c2) (w 0x54c1ae87eb1956 0x139c11e84d909ae 0x19bc10142278036 0xb863e8850f062e)) (q (w 0x8840c7838b0769 0x2c5450585c70b06 0x267c50d85430f42 0x21ac0f98867070e) (w 0xd341d8839d02de 0xd41c1836305c2 0x112c1c681ef0006 0x135c1ae837b044e))) (q (q (w 0x32ac3f5823d09b2 0x54c2b284e714f2 0x19841698a2b0966 0x1a8447441538036) (w 0x7dc4f8418f8d3a 0x139c11e41ef88ca 0x244c057885e83e7 0x29fc1c68949126a)) (q (w 0xb1c4f285c9042e 0x14442f78203052e 0x12cc0f98bf30ab2 0x18243228a4b05a6) (w 0x328c273801b02a6 0x258a057c01b02a6 0xcd20a9c9670d2e 0x1c449a41f78b92))))) (q (q (q (q (w 0x89e5cb83a680e3 0x58c4208ad710bd 0xd8e6b0819485c3 0x28cc1b6c0031655) (w 0xe1e057838389ce 0xb82056c0030159 0xb0c67542e189ce 0xf6e53d80ae873b)) (q (w 0xe1c1feca7d06c5 0x2203c0af09ce 0x1d7c37d86b915f6 0x186c09280810ec6) (w 0x244c42f826b0656 0x29fc102894f1292 0x176425982b7080e 0x2bc19082d31456))) (q (q (w 0xf6c53a838704f6 0x3d4128400189ce 0xccc4dd82a702b6 0xa14094861b0db6) (w 0x217c41181250102 0x8144a789131296 0x41fe8a7f06ca 0xc841698a2b0cbe)) (q (w 0x29d4057838714fa 0x29f416c84e707b6 0x605784e7070e 0xd7422481ef08d1) (w 0x14441e885590a62 0x19141378c231832 0x2bc00086091496 0x2872000c01b05a6)))) (q (q (q (w 0x6d417d40af88ee 0x6c448940f58692 0x2db40578a671292 0x4a632f8a2b0966) (w 0x6c600084fd0479 0x13644cc84fd024d 0x6c6000801b0362 0x124c10c823f0005)) (q (w 0x113c27e834909ba 0xdfa0f7c1b10002 0xd74551826b0796 0x135426c82eb1292) (w 0x422784b303de 0xa0f7c01b0362 0x4a42498a5b073a 0x29d415b844f0692))) (q (q (w 0x40d881ef09ce 0x11fc0cc41298036 0x4273812917e6 0x3d2094c01b0362) (w 0x7fa07ac76b09b2 0x2c542f683150a0a 0x286c2fb84410f86 0x107c30d89ad133e)) (q (w 0x9fc4a3898f0772 0x176425981b509ba 0x113c23586611456 0x29d447e894f0cbe) (w 0x244c07a894b0b56 0x6c000812909ce 0x19cc2c1840a836b 0x267c2fb82a70f42)))))) (q (q (q (q (q (w 0x263c30d89ad04a2 0x6d45f9825b128e 0x3d453a894b0b56 0x4a4273894f1226) (w 0x6c4000846b1456 0x29fa07ac65f0036 0xe0c102812987fa 0xc8416980f509e6)) (q (w 0x2bc03840f58362 0x1c607a801b0002 0x13644cc82591041 0x4057893500e2) (w 0x322a038c0f50036 0x11e400d8609089e 0x6c5f9800100e2 0x6000807108fa))) (q (q (w 0xd4c1aa84e709b9 0xd5427384da8037 0x241e0407186a6 0x2be47f800f001a) (w 0x23fc057817d0251 0x104400d807109aa 0x23ba000c2d30002 0x6e53489750d36)) (q (w 0x203a07ac61716ad 0x16e0ae818300b6 0x2cfc58185f718dd 0x4a61cf8b6d04f2) (w 0x21620aec4250551 0x60e43288670252 0x199a0d8c4e709bd 0x37606e891b0d22)))) (q (q (q (w 0x229203ac0750419 0x356465e88e5041a 0x7be6988c3c836b 0x7fe45e8497118d) (w 0x316a128c00109ce 0x4b400842598346 0x7bc135c12f04b7 0x1fac120825904df)) (q (w 0x9060d884e704a2 0x9e60d280ed165d 0x342460a805304b5 0x59c001882284b7) (w 0x9fe27388e110be 0x9fc142c0030719 0x90612084e704ff 0x2cdc27384b10631))) (q (q (w 0x1faa154c2410a22 0xaa427382d3823a 0x29ec1208511166e 0x199c5aa81888483) (w 0x1ad457d87d304fa 0xe7c250875f0eb6 0xc4c22d41898b0a 0x2a9c4fb87a10fa6)) (q (w 0xaa61fa85850f26 0x231c15482ed04f9 0x234c0c4841f09ce 0x233446a88bd119e) (w 0x147c15b84b31182 0x4b439341898036 0x5c2096cd3103de 0x4b40d181718ac6))))) (q (q (q (q (w 0x304c5d941ef8312 0x4a20f7c1ef166e 0x25444a4894b14b6 0xadc07d8cab071a) (w 0xb6654680030036 0x96a176c465165d 0x7bc25982d904f2 0x9040c484e70962)) (q (w 0x62600081b101f6 0x2a9c3d0832513a1 0x126c3d041ef87ea 0x30ac0e289d10086) (w 0x15c4285877b0dde 0xfd418281ef168a 0x231c1cf81af0b0a 0x232446a88bd119e))) (q (q (w 0xadc43888c1119a 0xeea021c1ed0a3e 0xdcc0d18469004a 0x72c17a412d825a) (w 0x1faa096c12d0bd6 0x72c0f581af8472 0x4b454883d107a6 0x12cc2ec84e70086)) (q (w 0xdcc0d1853e825b 0x10c096826f03df 0x3ec00085d90966 0x6c40c484e70482) (w 0x4b604e87ea8087 0x9fa0c4c003024d 0x10e14a84e70086 0x9fe135848b1879)))) (q (q (q (w 0x1bbc50b803b0389 0x2ecc0f7877b0866 0x15c4282850b166e 0xe7c2c282a9168a) (w 0x235446788d3118e 0x176425988c1119a 0xee0f6851f056e 0xdcc0d185630a79)) (q (w 0xee273803b04de 0x716463817d14fd 0x139c258803b04fe 0x10c00080fb0482) (w 0x9e41b6427f8362 0x12c401d81c504fe 0x3ec0d8800109ce 0x7ba01dc0430482))) (q (q (w 0x5c613781a302e2 0x24d40b8817d1121 0xec46284e70962 0x10c12081b10002) (w 0x5c65d281988077 0xee021803b09ce 0x1ad422d84e7118d 0xe7c2a184a10ebe)) (q (w 0x235446788d31196 0x10e25988c1119a 0x299c251811119b5 0x32fc4e58caf16da) (w 0x68e0ae8511056e 0x71666382351151 0x2044ac820d1165 0x6ec12681c5167e))))))) (q (q (q (q (q (q (w 0x128c08882f905ee 0x1a3453386b3144e 0x109c0648b6d1436 0x68c07a89cb195e) (w 0x3ec00084b30086 0x107c120815d056e 0xec2888b371766 0x17dc5ab8d248087)) (q (w 0x24d40e383f5167a 0x16142a1861b09ce 0x24ec49e89411272 0x10c4888943118a) (w 0x3ec00084b302ba 0xec2888241056e 0x188c4ff81288087 0x29fa07ac6911146))) (q (q (w 0xb140d1c17d19d6 0x139c46381ff01ea 0x233446a88cf1196 0x3d615b84b31182) (w 0x5560aa8cb111dd 0x4a400ac0151295 0x1f4c20482f8838b 0xe7c03c86670222)) (q (w 0x6dc12141c78b0a 0x5bc47441b79292 0xadc09481831296 0x4a40e382828253) (w 0x17dc24289c3056e 0x265447041299646 0x6dc0e28139071a 0x11cc094846b0902)))) (q (q (q (w 0x55425882b71386 0x407a84e71956 0x3ec120803b0086 0x2c1c12d41298966) (w 0x9c096413984c2 0x11941c88b2f0042 0x3d40948b390272 0x6c407d82410086)) (q (w 0x136c1e983cf0002 0xec2888b3709ce 0xee02184e702e2 0x208427381691269) (w 0xec14a8ba510ba 0x1bf4119403b8086 0x5a440a40438db2 0x4a6519825081eb))) (q (q (w 0x231c428800301e9 0x4a6000812909ce 0x4b61e883c914a9 0xa4209cc98711d1) (w 0x22bc51d83270e7a 0x33e20aac9cb128e 0x5bc3f5854317b2 0x60e65583f50762)) (q (w 0x5b41f780430b8d 0x7f41fa85430326 0x235c47288a510a6 0x60c47788e311b6) (w 0x1fa44fb81ed02aa 0x2c54359899f0f42 0x272c00d89c31436 0x6e1a681390702))))) (q (q (q (q (w 0x6e00d865108e5 0xf9400d82371985 0x17c4282824d04ca 0x115459b844f1aca) (w 0x4b426d843b0892 0x12cc0ec84e70516 0x218a00dc1290076 0x1cc414781971a7a)) (q (w 0x22ba021ca1b0d66 0x272c15f804318c2 0x229417287a28087 0x286c359804311ca) (w 0x3f44a840439396 0x934021865111de 0x136c22484550be2 0x32416d800305f6))) (q (q (w 0xdc4258801b1336 0xdb401d84e70516 0x22ba09cc4e70036 0xe8408b415598ba) (w 0x1294009833d0166 0xbdc088826b0946 0x9340c385d9060a 0xcb411580148027)) (q (w 0x2382009c2bf0026 0x1ca42398013030a 0x267c180804314ce 0xd344e5837116da) (w 0x19440c689508027 0x3240018013002b 0x6c400084b31336 0x139c145801b0252)))) (q (q (q (w 0x6c1b681390076 0x11546b2401389ce 0xf24143401b8892 0x2ce00d84db0087) (w 0x4a427380130076 0x6d407e81188027 0x45416f8950822f 0x99466784c4822b)) (q (w 0x112422b84550be2 0x4660ec812d09b6 0x62209cc4551775 0x139c0ff81b10232) (w 0x2c8a08cc0010076 0x12c426d8a9108aa 0xd341ba81168307 0xc06481bb002a))) (q (q (w 0xf441e4812d0afe 0x40ff81190306 0x139c01d828b0026 0x2a442654015995e) (w 0xa2c258801309b6 0x45e00a84e70076 0x8fc3fb807514fd 0x2f9a03ac2190492)) (q (w 0x11ac0b488150abe 0x6ec03a88cf0f8e 0x45c1e883c90afe 0x231c42886230d26) (w 0x5dc1f488cb1146 0x425988c111aa 0x139c14584b10026 0x1d600a8caf0076)))))) (q (q (q (q (q (w 0x1d453d80430305 0x139c1458013002a 0x2cc12840158076 0xee00a803b09ce) (w 0x10e16281a3118d 0xd2c02182610add 0x139c00a803b058a 0xa54009c0010026)) (q (w 0x24d451980ac802b 0x4c00a885d09ce 0x560bc88c68027 0xb8a01dc4971179) (w 0x352a021c26f010e 0x1fac021800301fa 0x4c0f9812909aa 0x1fe4021828480eb))) (q (q (w 0x1d442988e102da 0x4c09481f309aa 0x331203acb2b0087 0x1d400180ad846e) (w 0x10e27381290086 0x1824645844f0271 0x79c661407589ce 0x1d400181cb1832)) (q (w 0x4c021812909ce 0x4c021860903ee 0x2eec661800280eb 0x182454885c903c6) (w 0x30640fb84d909aa 0x4a4021860900ea 0x139c00a40438026 0x5600088bd106e)))) (q (q (q (w 0x400a84d503fd 0x14c68440158026 0xd2c0084053982a 0x8ec0018a5105a2) (w 0x98410c83dd04f2 0x1d61e784e70036 0x4d2059c2611779 0x14c61e80b301d6)) (q (w 0x4d2059c279062e 0x14441ff8c1500a6 0xd2426e80750166 0x5400d801309ce) (w 0xc168401b8086 0x96c583888300eb 0x54130801b09aa 0x1faa00dc0430026))) (q (q (w 0x353402140b38136 0x3d200ac01b002a 0x21441028a7f073a 0x5419084e7118e) (w 0x5200dc0010086 0x10c00d801305e6 0x9e40298726802b 0x18246b28433193e)) (q (w 0x6c6a685108037 0xf4460c401b993e 0x6c12887e11522 0x4c02180150c12) (w 0x269406981b88027 0x18742d8865b0e62 0x6e2bd8902802b 0x2bcc187869b002a))))) (q (q (q (q (w 0x229c1a1834111b2 0x24006800f1672 0x17b42fb85f5049a 0x10e4858347068a) (w 0x6c34c8bcb0029 0x10c27388ff19de 0x17dc33786091216 0x17d42f688a7049a)) (q (w 0x23cc45f80711672 0x34007834311f6 0xd1c00483450682 0x25c2000c0010026) (w 0x42009c61d0c42 0x561528b0701d6 0xa740088025043d 0x139c497401b84be))) (q (q (w 0x14e1dd80c88087 0xcda038c21b0191 0x130408d40f5868e 0x4e5d2801281fb) (w 0x2440b784e71299 0x66c13d801311d6 0x139c0b4894c8027 0x244009882b0336)) (q (w 0x12d417e401384f6 0x45e0b4882a8123 0x25340be8ceb0191 0x22dc16286890086) (w 0x323208cc8eb0026 0x6845ed8515046e 0x3242dd8119045a 0x4c45b88eb02fa)))) (q (q (q (w 0x4663448043129a 0x484161811710d1 0x25ac11f8909045a 0x22dc0be80c90232) (w 0x1a24021894d0026 0x25ac11f8c0f11d6 0x23ac0be80c90232 0x253400988b70d12)) (q (w 0x5bc43440138086 0x46627784be822f 0x4c02181171299 0x45e001882a8027) (w 0x46e083897d0149 0x9aa090c00b16fd 0x2cec281412984b2 0x1f3c25583b48273))) (q (q (w 0x335c4198a55025a 0x2a02096c59b17c2 0x4b452a851307ce 0x4b60ec859b19ae) (w 0x4b6096822f05cd 0x5b447588070669 0x21a44a6817982de 0x4b609680ff09ca)) (q (w 0x5f62cd818b0089 0x4b6096822f00fd 0x23640cf8c410021 0x270c5468a2b117a) (w 0x284c0438cb28307 0x214c1d686e1043e 0x22f454681cb1386 0x21417141859456)))))))) (q (q (q (q (q (q (q (w 0x60c0b687f9030f 0x2a344298a2b117a 0x60e47088dd030a 0x22604580890021) (w 0x60c045c4e711b9 0x61600a88dc8307 0x23820c4c1a10a7d 0x8ec13b418b840a)) (q (w 0x174c3bf85cf0c7e 0x3241b782b2831b 0x340460882210476 0x236433f818d016a) (w 0x19cc30788e1031e 0x64e45e8a7906ea 0x5ec165823b0005 0x65e46c8d011822))) (q (q (w 0x205c15582b502b1 0xc3c3801702b3 0xfc411d88e70192 0x3284472835d0772) (w 0x22940cb85d30efe 0x236433086250cfe 0x23ac46b887311c6 0x19dc470818f0d3a)) (q (w 0x29e41ba86730c1e 0x9d41d74017917a 0x239c29c81bf11ca 0x22f433e86790a2a) (w 0x183c200838f070a 0x3404608823b0192 0x29e43398017031a 0x23840c788d906ea)))) (q (q (q (w 0x11a446e419b8cfe 0x14f45a8829b083e 0x141428988df0736 0x66c573817d008a) (w 0x30441c7817b03be 0x634680838512fa 0x23ac46c867b002e 0x19cc2fb88e1031e)) (q (w 0xdd433b84b314f2 0xe6c1b783de802f 0x239c11d80450192 0x1d3c60888db0326) (w 0x2d468084010df6 0x6343ca879307d6 0x236433f867d002e 0x183c60c88e1031e))) (q (q (w 0x5e53c83750ce6 0x5f402287cf0769 0x1004608883319ae 0x306446c8d01079e) (w 0x5f6339860f0cee 0x5f43bf851319ad 0x9a446d417d9832 0x177c3db876102e6)) (q (w 0x1ec17a8111049a 0x131c28388df03be 0x174c3bf8ca111ca 0x23ac46c867b0cf2) (w 0x12cc33985f71832 0x5c0be88e70cee 0x29e41ba88e1031e 0xa6423484f082fb))))) (q (q (q (q (w 0x1ec17a84390956 0x25f4608817b03be 0x5f468083850802 0x23840c788d9002e) (w 0x19cc30786771832 0xbba00bca7906ea 0x239c45e878702b2 0xfc45fb80c90006)) (q (w 0xd741dc81df0476 0x174c3bf8ca111ca 0x183c00b88a5032e 0x19cc33b88eb0bee) (w 0x29e4312867f1832 0x238c46c83750cc2 0x63c34e88d710e6 0x28f410b401791c2))) (q (q (w 0x19c45f9823c80f7 0x252c650837511fe 0x29e400b86a10d3e 0x4742a78c8482b3) (w 0x32840ac860f06ba 0x252c47f837514f2 0x56600b86a10d3e 0x23fc30780b50fd5)) (q (w 0xdd40ac869f1296 0x19cc00b86a114f2 0x204029401786ea 0x16844a540b580de) (w 0xdd400b88e10d3e 0x5642d0818e82b3 0x22c00bc375002e 0x1a6c27389308117)))) (q (q (q (w 0x328447b8a1c82b3 0x5ee273867709fe 0x22c00b81590b42 0x1a7c00b84e7125a) (w 0x22c34a89330116 0xed200bc01709ce 0x3204632408b8792 0x93415841598476)) (q (w 0x6362aa844682fb 0x34020c7cd570305 0x15a0c9c5931362 0x33120cbc57b078e) (w 0x3154281419b8476 0x19c05280350206 0x287401a80b68207 0x140c23582bc816f))) (q (q (w 0x93c11388c08347 0x139c48741b19222 0x135451041b589d2 0xfac19f83de836f) (w 0x6cc3f4874f0a06 0x32424483b30102 0xd441ac8cc30c26 0x14540c7801709ce)) (q (w 0x21c01980a28367 0x6fe47b819a8373 0x20a0e2c16710b5 0x23720dfc1bf171e) (w 0x40a0e2cc2f038a 0x6fc47b80030826 0x237405e81c5103e 0x26446e40bd985e)))))) (q (q (q (q (q (w 0x315409c4099985e 0x28405183d5006a 0x40e247813c8147 0x29408683d51675) (w 0x28c0818033004a 0x20f400184130ba6 0x71440f80bd0132 0x91c04b81bf11ee)) (q (w 0x27cc06584c4812f 0x207c04c883d0106 0x30bc46e885b02ce 0x26441e80830526) (w 0x33a405240a3985e 0x33ec05180330106 0x216c0b3881f019a 0x26441e8c2f11ba))) (q (q (w 0x51409c40a391ee 0x33467d80a300d2 0x207c04c883d11ee 0x30bc46e885b02ce) (w 0x20f46178083098a 0x15fc19f40a38132 0x8241ef85830376 0x1ad4513874d0b8a)) (q (w 0x8ac040815b0da2 0xac01280530b56 0x14045cf810701a6 0x44400b892d07d6) (w 0x4c4491818f025e 0xcc2748097036a 0x237442d8167103e 0x26441e80a3091e)))) (q (q (q (w 0x542015cc2f0106 0x23dc015813900d2 0x237442d8167103e 0xae6178099107a) (w 0x50c08380250139 0xcc015847b09fe 0x237442d8167103e 0x26441e80a3091e)) (q (w 0x94a012cc2f0106 0x22ac49483090346 0x24c445081750a7a 0x8842468101111e) (w 0x1bc0438029004e 0x33ec04e80a50a06 0x94066813f0282 0x248c0b3881f0066))) (q (q (w 0x28c247813110b6 0x5c04b892d11ee 0x20f461788dd0106 0x30bc46e84c30132) (w 0x64408988dc804b 0x943fe89250302 0xc2453089288057 0x57418886511256)) (q (w 0x9140db892d1266 0x27240ef8bf703ce 0x29f44558019174a 0xcd4174888f0442) (w 0x5ac03988dd1466 0x13a442d8923121e 0xac01287fd09ca 0x20f40af885a8033))))) (q (q (q (q (w 0x6601287fd0032 0x6440f816510b5 0x124200cc0250ffa 0xb2c325402b8006) (w 0x1a60f3836680a7 0x2ee2039c07b0435 0x1ee324860f016e 0x20e6c7889f086d)) (q (w 0x23a204bc50f18d5 0x5bc40288290952 0x2664a5816d02d2 0xa7410f804d0035) (w 0x5c0c78b6c8037 0x29619d886c8147 0xc3205bc0f911c1 0x4a05ec62104ae))) (q (q (w 0xc7402340138c3e 0x38607280e081f3 0xc0bf816910d1 0x2fda072c043129a) (w 0x1fc07281d9025a 0xb1466440e585ce 0x3fc03f82e717ee 0x4241ca8b1681ff)) (q (w 0x74c03f4101820a 0x1fe19980ff05ce 0x7ac2bf804b0115 0x12e0e9859b17c2) (w 0x195c03f82951245 0x5bc50a407f81ca 0x22e0428a130eae 0x1faa072c2990665)))) (q (q (q (w 0xe4c13840ff810a 0x984524855f06b2 0x41614e86e08207 0x284c3ab81670755) (w 0xaa072c25f01ca 0x62015c46103e2 0x2da072c0e501da 0x8c09340b782ce)) (q (w 0x2a6c4a34023832a 0x41e14c802281db 0x216a086c4d11815 0x177c2fb864908c2) (w 0x4c4348cb71532 0x3242db80a30f62 0x4c0e88c9303f6 0x20c543851310c6))) (q (q (w 0xa64072829d049a 0x345a051c261008e 0xea402481eb048e 0x214c2d081d10916) (w 0x28e07280a314f6 0x4bc53d817b0479 0x44e07285a10916 0x3c2096c1d703f5)) (q (w 0xaa098ca91090e 0x1412f813106b6 0x156c14e812d001a 0xa6413081131492) (w 0x104c01b402b81ca 0x16c11e8503021e 0x2ea449c4037996a 0x36c11889611086))))))) (q (q (q (q (q (q (w 0x1adc53387e90026 0xde4654815b0d9a 0x44402680550266 0xdc12385cd05f2) (w 0xb740fa84591112 0x14069802b0c92 0x5c2ad80a3001a 0x74465b8cf30446)) (q (w 0x63c06485131492 0x9840898083196a 0xa740728299025a 0xae02f82888027) (w 0x1407884e7020d 0xde53e825f01ca 0x63c064810501c9 0x19bc0d94037806e))) (q (q (w 0x12c0f5835d10b6 0x3a412580f70c1e 0x127402d807b0c92 0x124097813100fe) (w 0x122c0e8810d0266 0x34002825f04c2 0xdc1b281ed01ca 0xde14c83330026)) (q (w 0x17409883290a05 0x4bc62a814d00c6 0x62025c00d000a 0x1564025805b01d2) (w 0x98401b8a490206 0xccc00980e504be 0x3a401240138532 0xccc00980230fd6)))) (q (q (q (w 0xc06740138532 0x7440724023829e 0x4bc274823c804b 0x394199802505f2) (w 0xbe2009c2990026 0xaa012c1dd15ba 0x34cc17a402b800a 0x13ac2778000806f)) (q (w 0xbac0d08c8c8003 0xe6c07e404b86fa 0x1562be857b0376 0x208a02fc1bb02f9) (w 0xfe41f0406395ea 0x20e0c6890480f7 0xa8a051c0f901a9 0x9c10540138026))) (q (q (w 0x35627581c881a7 0xb9a009c013053d 0x197447340d581aa 0x197446340db917a) (w 0x36e06d843502de 0x3963fb865d1005 0x392078c4e51389 0x5a40b6832f0952)) (q (w 0x3c416b80ab01b6 0x83c617823c8157 0x2ac272876901b7 0x3c6185893481cb) (w 0x13cc225865b0909 0x43409c40f781ca 0x1834413880319f6 0x219433a816702d6))))) (q (q (q (q (w 0x3e648180d509aa 0x3e4422816110c9 0x39407b80f111ce 0x3f667a867681f3) (w 0x3e432d849d09aa 0x39405580f701e2 0x2aa072c0ab006e 0x13944a84037806e)) (q (w 0x3ec47781bd02de 0x10d2055c03701ca 0x39407d81bd09ca 0xde01b80ab0c9e) (w 0x2da055c6090bd9 0x3409040b781e6 0x1ee2d5807a81cb 0x33fa07bc65b18cd))) (q (q (w 0x6340cd406980d2 0x40e2db820c81f3 0x6a063c0c70231 0xf403b401b85e2) (w 0x1de1128094807b 0x109a03cc65b00f1 0x278c6324047808e 0x3da04ac1cf0b2e)) (q (w 0xc6c08140f78b62 0xf60a9803c8207 0x213a03cc69100f1 0x196c42e410595e2) (w 0x139c00c410790ca 0xaa087c1c1021b 0x139c06d402b809a 0x18e0b180628227)))) (q (q (q (w 0x466273816310bd 0x3292090c10f031d 0x3074287835d039e 0x86a041c60b0106) (w 0x76c5718a6103ce 0x143c21981ef0022 0xd32096c0f5063e 0x16e406484ef07ca)) (q (w 0x357c590412f8d16 0x73c0348cd9012e 0x4bc2878d0b1a0a 0x16e406484eb09de) (w 0x20c096412f8d16 0x174c5cf857e8107 0x165c0e780950476 0x4bc041834d012b))) (q (q (w 0x3242d584ef09d6 0x10d2041c68b0b72 0x1a2c2dc80c91466 0xabc27380830b62) (w 0x29ec655408389de 0x139c2778083056e 0x13bc2758095025b 0x4c60128cf0825f)) (q (w 0xd3427581cf012d 0x4ce09684ef025e 0x4e657183070435 0xd34287813303b6) (w 0x4b609684ef025e 0x32942ca81971811 0x4b400182d4825f 0x13bc15780831226)))))) (q (q (q (q (q (w 0xe4226408389ce 0x53c001810f0232 0x145718add0436 0x7a40f381e318d6) (w 0x11642738001082a 0x13ac02b842b0bda 0x4b61ac835b09de 0x4b202dc14b00b5)) (q (w 0x13ac27780570b2e 0x35c398412d86b6 0x4ce411894f0572 0x11a4014802f0775) (w 0x6b437040e781ce 0x31c00180e70022 0x4cc42f40e789ce 0x4f6595838c8267))) (q (q (w 0x39c09e8133115d 0x20c6578c7d1396 0x30e41b8824d06aa 0x4b407d842b09ce) (w 0x2dac063834f09d6 0x2602063cc5906b2 0x238417f81250c36 0x24d44638947129e)) (q (w 0x39e1b8885f12a2 0xddc014802f18d1 0xe3400180e908d2 0x31c087826101ce) (w 0xd6404184e709de 0x2dac1268c3918b2 0x13ac09680fb0856 0x8ec5ed40c7869e)))) (q (q (q (w 0xffc0d08011009e 0xc0f78c3906aa 0x422073c0c709ce 0x39c63e80bf059a) (w 0x116461c8b6b18b2 0x4fe1c6842b0bda 0x4ec09b804902a1 0x4660318118826f)) (q (w 0x114209fc10f027d 0xbfc4c08a5b01ce 0x231c092810f11c2 0x4fc42f8951126a) (w 0xdc45b5824d0106 0x4b407d84e71872 0x2102073c34f09d6 0x7bc5d48a150526))) (q (q (w 0x4cc3f480030ec2 0x24d448988af14b6 0x13bc42f89511292 0x30e41b8824d0106) (w 0x13ac09680fb09ce 0x9846578265018e 0x4b61a78b6b01ce 0x330c13782370479)) (q (w 0x7bc27389d503ae 0x2dac07380c706aa 0x31c001813c818f 0x30e40738261025a) (w 0x4f2063c4e716d6 0x2d9c23440e784c2 0x19d41ae85e906d6 0x18f4234412d8002))))) (q (q (q (q (w 0xd0422380f5027f 0x4fc2f64141868a 0x27541498162827f 0x98407780e70282) (w 0x61c66640e784ca 0x27542338293077e 0x139c00184470a72 0x13da077c48116ca)) (q (w 0xc1498187077e 0xfd425c8b3c8283 0x2a5c50887650b0a 0x18fc0a08771141a) (w 0x17dc07d80ef0a82 0x13ac27785ed0156 0x12045b282650106 0x39c00180f900d2))) (q (q (w 0x274c666406989ce 0x11944ea8293030e 0x2d942408069068a 0x139c0738003018e) (w 0x19dc0f38cc480d3 0x274c66880a91766 0x3414986e1015a 0x139c00180c70002)) (q (w 0x358c6698b9a8153 0x2a44ea83510682 0x1a603480e70002 0xc1498187040d) (w 0x9942738069142a 0x285414980628153 0x1a442f80a904ca 0x30bc05b406989ce)))) (q (q (q (w 0x2a642f8823032a 0x58c0a880670329 0x99406380cf0002 0x1a40f780030152) (w 0x297c436406989ce 0x1ad45b682551486 0xe7c253875f14ce 0xb44c18107148a)) (q (w 0x147c42c885d10be 0x114c22d8098805b 0x37204cc4350a82 0x248425c84a3141e) (w 0x5bc1de40ab9222 0x2ac04c87a10eb6 0x297c2aa863f149e 0x44401685ef0bee))) (q (q (w 0x107c231853905ee 0x13ac27380830bea 0x25a016c03709de 0xbd204ccadd03a6) (w 0x129c3af8afb1ada 0x25441818949073e 0x2ae07d89351226 0x2ac1508caf0059)) (q (w 0x185c2aa863f0132 0x14e417b811101fa 0x17bc20f846508c6 0x13ac27780690bea) (w 0x31c041800109ce 0x79c20d83d6805b 0x7340248bd30472 0x1334060813b1906))))))))) (q (q (q (q (q (q (q (q (w 0x1a60d7821a8093 0x1faa04cc05107ee 0x16410980850662 0x140328c830132) (w 0x5240b140598a7e 0x1ae0ca806b00cb 0x7bc5a480590021 0x17bc31f82a10092)) (q (w 0x31c5b2835d08ca 0x118c29f85390aaa 0xb42fa83450866 0x13bc27584e70002) (w 0xc067806a80b3 0x18fc150804900b2 0x2d941ae84650bde 0x118c29c8555018e))) (q (q (w 0xb42fa83450866 0x13bc27584e70002 0x73c011884080b3 0xa042ce8055079a) (w 0xfcc39940238e82 0x1ad457d85c104fa 0x1e425384bd0ebe 0x8c18189491a6a)) (q (w 0x231c4a8894b024a 0x251447e89351226 0xee4024805910be 0xd740bb81150542) (w 0x2d9452f85550c7e 0x139c27584ef0bb2 0x147c06380830002 0x119420f8345005a)))) (q (q (q (w 0x15042f785f70866 0x8e2fa84630a72 0x43c51b80750541 0x155c53a8b6c8093) (w 0x302c253835d14ce 0x252452d81251a6a 0x14e442f8935118e 0x161c12e405593fe)) (q (w 0x2d6c50582ad08da 0x24f431b863507ea 0x1662218941115a 0x258c1d380911415) (w 0x16602c89011276 0x18dc25b84b51b0d 0x22a448f81b100d7 0x23c4488891510ea))) (q (q (w 0x264c5b68a6700b2 0x1664cf87a11436 0x213c435806b008d 0x2154425886110ba) (w 0x2f946ba8744808f 0x233c1cf863707ea 0x232446688d31146 0x16446088c510e2)) (q (w 0x286c3a78993008e 0xdec2ab8a750fd2 0x11e4ff85410a3e 0x19840238c0b06b9) (w 0x107c231853900aa 0x13bc27584e7068a 0x20408f8b34808f 0x110c253857100fa))))) (q (q (q (q (w 0x1d6c553843101a2 0x2f343d0833914c6 0xfd433b85831416 0x28a41cf8cd30216) (w 0x19ec52180b1082e 0x13bc01b8055008e 0x150420f834509d6 0x119423185390092)) (q (w 0x8c5908be109ce 0x42fa85ef0bee 0x8e01680c70106 0x44c030800102a1) (w 0x654015814a806f 0x31c06780368057 0xc1a281a50022 0x10cc133853f0342))) (q (q (w 0x139c016802308c6 0xa74202812c806f 0x19dc2d085a517b6 0xa8a023c0010c12) (w 0x14ec29f863f08ce 0x117c29a864a8093 0x16609f853880ab 0x12414e829700aa)) (q (w 0x11c30b40498bda 0x17b401180c70092 0x296c0994047806e 0x2fa41ae4049915e) (w 0x302c09640618f32 0x31c000860900c2 0x31f405f84110bda 0x8c0168037008e)))) (q (q (q (w 0x139c1b182ca80c3 0x52c11e406b834e 0x4273806b17ce 0x15622f853500aa) (w 0x42410b8d3300b5 0x4634808d0472 0x18c052406b89de 0x522031c4e709d6)) (q (w 0xc064806300da 0x27fc00084e700d6 0xcc40a7823c80c7 0x1d0404b83cd03be) (w 0x14ec2aa863f00c6 0xd7402c845f00aa 0x2fc0308bb316ca 0x1c00583ed0176))) (q (q (w 0x17b4023841118fa 0x13bc0168023006e 0x31c00084e709d6 0x31ac57180b28047) (w 0x79c0f181e90662 0x157c1ab839700ae 0x2043288102805b 0x244c4a38951115e)) (q (w 0xb201bc85f126a 0x139c01184eb09de 0x1ca016c42f0c7e 0x77c1834047839e) (w 0x19202ac023008e 0x13ac00384cd019e 0x139c00180c70002 0xe404f819480b3)))))) (q (q (q (q (q (w 0x15c1ab80590126 0x7840f18037032e 0x6ec0e981df03aa 0x139c00181150046) (w 0x13ac2778caf0192 0x2a4419a80528073 0x31ac6528307001a 0xb402a80030072)) (q (w 0xb627384ef09d6 0x3240dd813d006d 0x940988c6b0006 0x32bc01686170406) (w 0x8c06384eb09de 0x31aa016c4e7022a 0x16a012c02503a6 0x43c00081d50276))) (q (q (w 0x942738003019e 0x13ac063802d07fe 0x2b7402d402589de 0xc067802518d6) (w 0x31c00084eb09de 0xb408783ff09ce 0x73c09c8c6a804b 0x9627584ef004a)) (q (w 0x13ac012812f0255 0x4dc02d402589de 0xde1768b38805b 0xe61a0802b0021) (w 0x401c84cd0295 0x31c06784e709d6 0xb1c11e846907fe 0x139c2f68bb30c82)))) (q (q (q (w 0xa8c01b810f018e 0x4ec0a581128073 0x15600084eb009e 0xc40478d9d0225) (w 0xac089403189de 0x33c02a80310022 0x2c8c1638397071e 0x8c06380010c8a)) (q (w 0xd1415183ff09ce 0xe4206846308ba 0x26e2015c2a5006e 0x15620d80318732) (w 0x4404381e1003e 0x87410b8b7b076e 0xb442ae8003009e 0xd1422e84630056))) (q (q (w 0x139c27584ef0072 0x9401180c70002 0x7e15183ff021e 0xb4454e8b7b0005) (w 0x3d432084688057 0xac16983450682 0x139c01180c7003e 0xb200fc2a3021e)) (q (w 0x43c00084eb019e 0xe6026813a8057 0x7c01581af0005 0xffc08780c709ce) (w 0x43c016401f806e 0x33c01b84eb0002 0x7c07480c707fe 0xa7423285f4803f))))) (q (q (q (q (w 0x73407f8068806f 0x43c1ff80f50022 0x7c2738003033e 0x17a41c48468809b) (w 0xb1c139848113de 0xc0cf804d0c2e 0x8c06384e709de 0x31c015801f006e)) (q (w 0x784059402b87fe 0x34c01081df006f 0x43c14980111a12 0x12646bb81aa8023) (w 0x30541a28011026a 0x7c01582611672 0x8c27384eb07fe 0x2b417184c88023))) (q (q (w 0x79c11c8054803f 0x26c20d402b83ca 0x1cc0f181e10062 0x139c27781590056) (w 0xdc039402b8002 0xac273863f19d6 0x185c0038c7d08ba 0x141db801f0406)) (q (w 0x9c01784eb09de 0x6a40d680090042 0x31c01180250022 0x18fc67584e7035e) (w 0x1c63e845d0056 0xedc00f82030c2e 0x8401784ef000a 0x31c27580250012)))) (q (q (q (w 0x440d481ad004e 0xfb401c40058046 0xc1648cea8013 0x185c27381f305c2) (w 0x7e06380110406 0x4410181710c2d 0x17d2010c4e7018e 0x22c219814f0176)) (q (w 0x42738067010e 0x31a43f584eb0012 0x8400f800509ce 0x33c05d83fa804f) (w 0x139c01087ea8057 0x157c1c7809c805f 0x31f422e8053195a 0x8c26683ed0012))) (q (q (w 0x9c001802109d6 0x80c30b811d09ce 0x19c0088411018e 0xac0a5801f005e) (w 0x139c00f80270006 0x46200fc0c70002 0xac00f84e7098a 0x2d40514021818e)) (q (w 0x22bc411862301ae 0x9e42f8913128e 0x9c017c1990719 0x8c04184e709de) (w 0x32bc275802501f6 0x44400f80050022 0x29ec08a40058042 0x162738005002e))))))) (q (q (q (q (q (q (w 0x1cc11b82390991 0x7c00280030396 0x16008802309ce 0x46002800119a5) (w 0x2400fc14d0479 0x13340a781128013 0x86c00181ab0056 0x78c01180c709ce)) (q (w 0x433b81e703d2 0x22010c4eb000a 0x1433b81e9021e 0x2627584e70002) (w 0x86c01080030805 0x78c08784e70012 0x45e4867703ce 0xac0164009800a))) (q (q (w 0x43c1ff800901d2 0x2627580c70002 0x311a010c4e7024d 0x29d44a5894f131e) (w 0x13d402040259396 0x299c03b89a51a56 0x271450d899316da 0x26b427a8baa804f)) (q (w 0x10d447488bd073e 0xe04013810502de 0x299c65583b10896 0x286c4c9802516da) (w 0x271453a89ff1396 0x1d4c0538c7c804b 0x218c695886a8057 0x245c695891e805b)))) (q (q (q (w 0x17dc27780248063 0x80c30480830046 0x4427380050012 0x34ac4a7402589d6) (w 0x13d40b94037928e 0x26946958939024a 0x286c4c98b6d14ce 0xd8425b802a8083)) (q (w 0x33940b9841f087e 0x255c4a081250886 0xdc1fa804112be 0x299c2ec802d0062) (w 0x264c3f4874f16da 0xae4ff89cb1436 0x246c4ad802712d9 0xf403b802b1296))) (q (q (w 0x27fc4e58a1b1326 0x945e589c514ea 0x17dc30480830046 0x1400880090406) (w 0x2627784eb09ce 0x13bc275859b00ad 0x442cc86768023 0x2600280090002)) (q (w 0x4600280011791 0x5c1c680f10091 0xa341678be10662 0x2d3407e824d04c2) (w 0x79c03940258006 0x3f40e582610cee 0x140048011004a 0x427384eb0046))))) (q (q (q (q (w 0x2b40d740058106 0x141a384e7198a 0x46273802e8013 0x2400184e70152) (w 0x11d45d8400989ce 0x143c023402388ba 0x5340728726804b 0x8f412c80670172)) (q (w 0x6bc28880010fd6 0x139c00282290006 0x9c0d78024804f 0x8a400284e70006) (w 0x9611484e7024e 0x6bc10b81e1003d 0x28dc63482630072 0xc00084eb0342))) (q (q (w 0xf12013c0e909ce 0x9cc30b802306b2 0x13bc21982630be2 0x94010802701d2) (w 0xe2a011c0090452 0x8a43f5402b8472 0x154410b402d89ce 0x98c01682390056)) (q (w 0x9c28881cf068e 0x8a401084e70006 0xb60048005004a 0x8c393802b0fd5) (w 0x139c001802d160e 0x9401080270a22 0x2f8400280090452 0x9401080270a22)))) (q (q (q (w 0x1400080090452 0x16044821e8003 0x305a004c0010031 0x1c2010c0870066) (w 0x1fa011c06f0102 0x2372012c4eb0002 0x26d45874027821e 0x25340b481168057)) (q (w 0x64a016c8690086 0x5e4016402f833a 0xb64348043129a 0x2baa017c02f007d) (w 0xfe429e83df0a82 0x291c1cd87f90052 0x1bc00b80450472 0x16ac10b82210e6e))) (q (q (w 0x97c46c800511b6 0x76423888e90342 0x6c62f4005821e 0x43c46c800518fe) (w 0x85a002c1d905ea 0x2a0402881a1008a 0x237200dc10f1426 0x28dc087801b01d6)) (q (w 0x6c0ed81848037 0x6e08781a111b2 0x43c00d8b0711b9 0x85c67b87a88037) (w 0x802014c1a1021e 0x6c287802903be 0x2c277808c8053 0x2a0411c826d000e)))))) (q (q (q (q (q (w 0x77c00280290036 0x221c0d08027191a 0x322446e4005821e 0x9e0d0810f0037) (w 0x1a343a68bc507c1 0x2f6c01384bb11b6 0x3540d08183002e 0x1454037818906be)) (q (w 0x9e0878887000a 0x30841f184eb1981 0x1447381a111b6 0x43c443818906be) (w 0x1a343a6801b0053 0x9c31289ed0b4e 0x147c0c1801704f6 0x1bc06a88e70342))) (q (q (w 0x221c0028515192e 0x116c4774027821e 0x298c33988e10f42 0x27b446d802909ce) (w 0x237430c863f1912 0x2dec013868714ae 0x1bc1088c9706d2 0x239c0d0851f04f6)) (q (w 0x14544f58541005a 0x31a40878887000a 0x9e08788870342 0x236a014c02b00f5) (w 0x23a43fc80290036 0x1bc110823b0472 0xd7c0138a81042e 0x14544f581890a82)))) (q (q (q (w 0x1444381a1002e 0x446e4005821e 0x5a002c005021e 0x240164017821e) (w 0x6000802c8013 0x6e0c5800511c9 0x1b6a013c5d90a25 0x5c50d4029802e)) (q (w 0xb600b87e88057 0x2e2a018c0170d19 0x5c09140338bb2 0xe600b80bc806f) (w 0x3da00bc01703f1 0x4ec0a6403d8a0e 0x554452403f8172 0x10608680031466))) (q (q (w 0x1044098169109d 0x12020c10d115e 0x28cc46b40058316 0x2062021c8fd02de) (w 0x23f4021800302d2 0x10c27388f48087 0x446e404390aa 0x187c00d40458c42)) (q (w 0x23740228001114a 0x600084f08037 0xa2022c12102b5 0x48401540298242) (w 0xb6090802c8057 0x1a9a018c1210061 0x4843e240438086 0x5e0908016808f))))) (q (q (q (q (w 0x12011c1210045 0xe8c0e14005821e 0x13604383c28093 0x120407082c70211) (w 0xdc1c080410032 0x3342798001008e 0x12e42d580d9071a 0xf6424a800b08de)) (q (w 0x55c1f040478076 0x1043a686b30582 0x6c00287c90056 0x4241af8377054e) (w 0x38c23a842d08d2 0xbfc42980090032 0xd64279803b008e 0xf6406c838d019a))) (q (q (w 0x11bc32883f50b56 0x1741e04005800e 0x3641c680a10372 0x2627987eb009a) (w 0x10408780af0029 0x4c6b8401589ce 0x13ac27780010342 0x139c00182c709ce)) (q (w 0x6e02180de8027 0x252a015c199024d 0xdc17585ab012a 0x16ac017894a806f) (w 0xaea017c91305d6 0xe438a81bb0ace 0xc8c4a8802f0052 0x217c092803705fe)))) (q (q (q (w 0xcd447080031226 0x401289350056 0xbe27384eb09de 0x5c076812919b5) (w 0x6ec24282eb073e 0x244c47f8cc31a5a 0x449a802b0006 0xbc46387eb047a)) (q (w 0x13bc2758025066a 0x7400d401789ce 0x6ec011804507c6 0x251c076803d0092) (w 0x6e1cf812510f6 0x76511805f146d 0x121422184230035 0x31aa00dc10f10be))) (q (q (w 0x9c00d838b039e 0x1d8435c8afb003a 0xa401886b70e9e 0xc0798913005a) (w 0x43c3f580010056 0x217c49a8125115e 0xac02580028037 0x231a00ec4ef09ce)) (q (w 0x3a400e801b198a 0xc47f8017115e 0x13bc27580250056 0x4c4a7401789ce) (w 0x188430c8947115e 0x13ac000802b0c3e 0x1faa009c4ef09ce 0x5c00dc239046e)))))))) (q (q (q (q (w 0x139c01580030026 0x139c62080028027 0xf0411c8020802f 0x76001823d0fd6) (w 0x5c2738013021e 0x5c69880da802f 0xcd200bc4e70006 0x6c00140218036)) (q (w 0x19c11e401b89ce 0x139c00180210fd6 0x28dc01982cc8047 0x11a40028377074a) (w 0x44cc84db0202 0x1c2778cab0896 0x51c06180c50222 0x38c08d803517e6))) (q (q (w 0xfc3f580cb0036 0x3c27580170046 0xc010823d003a 0x52002c4e70026) (w 0x6ec10a85ab0072 0x8640f580a1074a 0x30c00283d1079e 0x8c0a3803f0222)) (q (w 0x13ac000801d0196 0x8f42778cab004a 0xc010803b0fd6 0x6c00b801309ce) (w 0xd4066835c8003 0x2cc0a3801f079e 0x17404280e50012 0x6c000800d0016)))) (w 0x4c010823d0fd6 0x4c00884e70006 0x32 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2085 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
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
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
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
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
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
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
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
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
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
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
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
  intro h16 h43 h79 h86 h94 h95 h111 h128
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u86 (R u82 Z902 82) 86)
  have u84 := (R u86 (R u82 Z906 82) 86)
  have u90 := (R u86 (R u82 Z910 82) 86)
  have u114 := (R u86 (R u82 Z912 82) 86)
  have u22 := (R u86 Z1076 86)
  have u34 := Z1712
  have u98 := Z1713
  have u47 := (R u111 Z2382 111)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u111 Z3255 111) 127)
  have u123 := (R u127 (R u111 Z3258 111) 127)
  have u119 := (R u127 (R u111 Z3260 111) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2242575 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3909,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1145,Z2040,Z2978⟩,⟨⟨Z320,Z4013,Z320,Z320⟩,Z1345,Z2259,(R u63 Z3237 63)⟩,⟨⟨Z607,Z4093,Z607,Z607⟩,Z1507,(R u111 Z2466 111),Z3550⟩,⟨(R u16 Z797 16),(R u34 Z1802 34),(R (R Z2752 u119 119) u125 125),Z3789⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3930,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1182,Z2070,(R u63 Z3031 63)⟩,⟨⟨(R Z403 u80 80),Z4033,(R Z403 u80 80),(R Z403 u80 80)⟩,(R (R Z1390 u95 95) u123 123),(R Z2297 u47 47),(R u63 Z3274 63)⟩,⟨⟨Z632,Z4113,Z632,Z632⟩,Z1606,Z2598,Z3595⟩,⟨Z961,Z1867,(R u86 Z2794 86),Z3826⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3952,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1218,(R u34 Z2125 34),Z3113⟩,⟨⟨(R u65 Z447 65),Z4053,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1420,Z2339,Z3390⟩,⟨⟨Z704,Z4131,Z704,Z704⟩,(R u98 (R u65 Z1689 65) 98),Z2647,Z3644⟩,⟨Z1039,(R u34 Z1916 34),Z2880,Z3854⟩⟩,⟨⟨⟨(R u86 Z281 86),(R Z3973 u79 79),(R u86 Z281 86),(R u86 Z281 86)⟩,Z1274,(R u111 Z2203 111),Z3177⟩,⟨⟨Z541,Z4070,Z541,Z541⟩,Z1465,Z2379,Z3496⟩,⟨⟨(R u16 Z780 16),Z4157,(R u16 Z780 16),(R u16 Z780 16)⟩,Z1752,(R (R Z2697 u84 84) u114 114),Z3739⟩,⟨(R u86 (R u82 Z1108 82) 86),(R Z1983 u47 47),Z2935,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3916,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1153,Z2052,Z2992⟩,⟨⟨Z342,Z4020,Z342,Z342⟩,Z1356,Z2266,(R u63 Z3243 63)⟩,⟨⟨(R Z614 u80 80),Z4098,(R Z614 u80 80),(R Z614 u80 80)⟩,(R Z1525 u22 22),Z2511,Z3560⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1828 98),Z2761,Z3800⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3936,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1190,(R Z2088 u43 43),Z3074⟩,⟨⟨(R u1 Z417 1),Z4038,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1395,(R u111 Z2304 111),Z3321⟩,⟨⟨Z638,(R Z4118 u43 43),Z638,Z638⟩,(R u16 Z1623 16),Z2615,Z3614⟩,⟨(R (R Z965 u81 81) u84 84),Z1881,(R u63 Z2811 63),Z3830⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3959,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1228,(R u98 Z2148 98),(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z455,Z4057,Z455,Z455⟩,Z1439,Z2363,Z3428⟩,⟨⟨(R Z719 u80 80),Z4136,(R Z719 u80 80),(R Z719 u80 80)⟩,(R u34 Z1719 34),Z2656,Z3680⟩,⟨(R Z1048 u22 22),(R u98 Z1936 98),Z2897,Z3861⟩⟩,⟨⟨⟨Z288,(R Z3978 u79 79),Z288,Z288⟩,(R (R Z1283 u81 81) u90 90),(R Z2220 u123 123),Z3199⟩,⟨⟨Z548,Z4075,Z548,Z548⟩,Z1469,(R u127 (R u111 Z2416 111) 127),Z3517⟩,⟨⟨(R u16 Z784 16),Z4161,(R u16 Z784 16),(R u16 Z784 16)⟩,Z1778,Z2707,Z3759⟩,⟨(R u86 (R u82 Z1121 82) 86),(R Z2007 u119 119),Z2948,Z3885⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z3922,(R (R (R u65 Z34 65) u66 66) u81 81),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,Z1158,Z2056,(R (R Z3013 u90 90) u114 114)⟩,⟨⟨(R Z351 u79 79),Z4024,(R Z351 u79 79),(R Z351 u79 79)⟩,Z1364,Z2271,(R u63 Z3266 63)⟩,⟨⟨Z618,Z4104,Z618,Z618⟩,(R u63 Z1562 63),(R (R Z2537 u81 81) u114 114),Z3577⟩,⟨Z922,(R u98 Z1838 98),(R Z2779 u22 22),Z3806⟩⟩,⟨⟨⟨Z139,(R Z3940 u79 79),Z139,Z139⟩,Z1202,Z2102,Z3085⟩,⟨⟨(R u1 Z424 1),Z4044,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1400,(R u111 Z2317 111),Z3328⟩,⟨⟨Z654,(R Z4122 u43 43),Z654,Z654⟩,(R (R (R Z1654 u94 94) u95 95) u128 128),Z2623,Z3620⟩,⟨(R u18 Z972 18),Z1894,(R u63 Z2820 63),Z3835⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z3965 u79 79),(R u65 Z233 65),(R u65 Z233 65)⟩,Z1239,(R u98 Z2157 98),(R u63 Z3127 63)⟩,⟨⟨(R (R Z510 u66 66) u90 90),Z4062,(R (R Z510 u66 66) u90 90),(R (R Z510 u66 66) u90 90)⟩,(R (R Z1446 u84 84) u90 90),Z2369,Z3464⟩,⟨⟨(R (R Z723 u80 80) u94 94),Z4140,(R (R Z723 u80 80) u94 94),(R (R Z723 u80 80) u94 94)⟩,(R u98 Z1730 98),Z2671,Z3688⟩,⟨(R u86 Z1057 86),(R u98 Z1948 98),(R (R Z2907 u119 119) u128 128),Z3868⟩⟩,⟨⟨⟨Z308,Z3985,Z308,Z308⟩,(R u18 Z1297 18),Z2242,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨(R Z560 u79 79),Z4079,(R Z560 u79 79),(R Z560 u79 79)⟩,Z1490,(R u111 (R Z2430 u79 79) 111),Z3536⟩,⟨⟨(R u16 Z789 16),Z4165,(R u16 Z789 16),(R u16 Z789 16)⟩,Z1789,Z2724,Z3763⟩,⟨Z1131,Z2016,(R (R Z2961 u123 123) u125 125),(R Z3897 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3926,(R u1 Z101 1),(R u1 Z101 1)⟩,(R Z1178 u119 119),Z2060,(R u63 Z3019 63)⟩,⟨⟨Z392,Z4029,Z392,Z392⟩,Z1370,Z2283,(R u63 Z3270 63)⟩,⟨⟨Z626,Z4109,Z626,Z626⟩,(R u63 Z1569 63),(R u34 (R u18 Z2557 18) 34),Z3589⟩,⟨Z938,Z1850,Z2787,Z3813⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u84 84),Z3946,(R (R Z191 u66 66) u84 84),(R (R Z191 u66 66) u84 84)⟩,(R u86 Z1211 86),Z2115,Z3094⟩,⟨⟨(R u65 Z437 65),Z4048,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1404,Z2332,Z3339⟩,⟨⟨(R Z668 u79 79),Z4127,(R Z668 u79 79),(R Z668 u79 79)⟩,(R u34 (R u1 Z1663 1) 34),(R (R Z2641 u119 119) u123 123),Z3637⟩,⟨(R u18 Z985 18),Z1905,(R u63 Z2826 63),Z3841⟩⟩,⟨⟨⟨Z244,(R Z3969 u79 79),Z244,Z244⟩,Z1251,(R u98 Z2163 98),(R u63 Z3137 63)⟩,⟨⟨Z524,Z4066,Z524,Z524⟩,Z1455,Z2375,Z3489⟩,⟨⟨Z735,Z4153,Z735,Z735⟩,(R u98 Z1736 98),Z2681,Z3706⟩,⟨Z1064,Z1958,Z2912,Z3877⟩⟩,⟨⟨⟨Z316,Z3997,Z316,Z316⟩,(R u18 Z1308 18),Z2255,(R u63 Z3232 63)⟩,⟨⟨Z599,Z4083,Z599,Z599⟩,(R (R (R Z1497 u94 94) u95 95) u125 125),(R u16 Z2453 16),Z3542⟩,⟨(R u16 Z793 16),Z1796,Z2745,Z3773⟩,⟨Z1136,Z2021,Z2966,Z3903⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3913,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1148,Z2043,Z2989⟩,⟨⟨Z322,Z4017,Z322,Z322⟩,Z1349,Z2261,(R u63 Z3238 63)⟩,⟨⟨Z611,Z4094,Z611,Z611⟩,Z1510,(R (R Z2487 u80 80) u128 128),Z3551⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1813 34),Z2753,Z3791⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3931,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1187,Z2083,(R u63 Z3036 63)⟩,⟨⟨(R Z404 u80 80),Z4034,(R Z404 u80 80),(R Z404 u80 80)⟩,(R (R Z1392 u95 95) u123 123),(R Z2299 u47 47),Z3317⟩,⟨⟨Z633,(R Z4114 u43 43),Z633,Z633⟩,(R u16 Z1618 16),Z2602,Z3596⟩,⟨Z962,Z1868,(R u86 Z2795 86),Z3827⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3955,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u86 Z1222 86),(R u34 Z2128 34),Z3117⟩,⟨⟨(R u65 Z449 65),(R Z4054 u43 43),(R u65 Z449 65),(R u65 Z449 65)⟩,Z1426,Z2343,Z3403⟩,⟨⟨Z706,Z4132,Z706,Z706⟩,(R u98 (R u65 Z1692 65) 98),Z2652,Z3649⟩,⟨Z1043,(R u34 Z1917 34),Z2881,Z3858⟩⟩,⟨⟨⟨Z282,(R Z3975 u79 79),Z282,Z282⟩,Z1277,(R u111 Z2207 111),Z3194⟩,⟨⟨Z542,Z4071,Z542,Z542⟩,Z1466,Z2380,Z3500⟩,⟨⟨(R u16 Z781 16),Z4158,(R u16 Z781 16),(R u16 Z781 16)⟩,Z1765,(R (R Z2699 u84 84) u114 114),Z3741⟩,⟨(R u86 (R u82 Z1109 82) 86),(R Z1984 u47 47),Z2938,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3917,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1154,Z2053,Z2994⟩,⟨⟨Z345,Z4021,Z345,Z345⟩,Z1357,Z2267,(R u63 Z3245 63)⟩,⟨⟨Z615,Z4100,Z615,Z615⟩,(R Z1526 u22 22),Z2512,Z3572⟩,⟨(R u18 Z891 18),(R u98 Z1829 98),Z2767,Z3801⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3937,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1191,Z2093,Z3075⟩,⟨⟨(R u1 Z420 1),(R Z4039 u43 43),(R u1 Z420 1),(R u1 Z420 1)⟩,Z1397,(R u111 Z2306 111),Z3323⟩,⟨⟨Z639,(R Z4119 u43 43),Z639,Z639⟩,(R u16 Z1625 16),Z2616,Z3615⟩,⟨(R (R Z966 u81 81) u84 84),Z1886,(R u63 Z2814 63),Z3831⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z3961 u79 79),(R u65 Z227 65),(R u65 Z227 65)⟩,(R Z1233 u84 84),(R u98 Z2151 98),(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z486,Z4059,Z486,Z486⟩,(R (R Z1441 u84 84) u90 90),Z2365,Z3445⟩,⟨⟨(R (R Z720 u80 80) u94 94),Z4137,(R (R Z720 u80 80) u94 94),(R (R Z720 u80 80) u94 94)⟩,(R u34 Z1720 34),Z2664,Z3682⟩,⟨(R u86 Z1051 86),(R u98 Z1937 98),Z2898,Z3862⟩⟩,⟨⟨⟨(R u86 Z289 86),(R Z3979 u79 79),(R u86 Z289 86),(R u86 Z289 86)⟩,(R (R Z1285 u81 81) u90 90),Z2223,Z3200⟩,⟨⟨Z554,Z4076,Z554,Z554⟩,Z1470,(R u127 (R u111 Z2420 111) 127),Z3521⟩,⟨⟨(R u16 Z785 16),Z4162,(R u16 Z785 16),(R u16 Z785 16)⟩,Z1780,Z2710,Z3760⟩,⟨(R (R u86 Z1126 86) u94 94),Z2011,Z2958,Z3886⟩⟩⟩,⟨⟨⟨⟨Z88,Z3923,Z88,Z88⟩,Z1161,Z2057,(R (R Z3015 u90 90) u114 114)⟩,⟨⟨(R Z352 u79 79),Z4025,(R Z352 u79 79),(R Z352 u79 79)⟩,Z1366,Z2275,(R u63 Z3267 63)⟩,⟨⟨Z621,Z4105,Z621,Z621⟩,(R u63 Z1563 63),(R (R Z2538 u81 81) u114 114),Z3578⟩,⟨Z926,(R u98 Z1839 98),Z2781,Z3808⟩⟩,⟨⟨⟨Z172,Z3943,Z172,Z172⟩,(R Z1203 u22 22),Z2106,Z3087⟩,⟨⟨(R u1 Z426 1),Z4045,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1401,Z2329,Z3333⟩,⟨⟨Z664,(R Z4123 u43 43),Z664,Z664⟩,(R (R (R (R Z1655 u80 80) u94 94) u95 95) u128 128),Z2624,Z3632⟩,⟨(R u18 Z974 18),Z1898,(R u63 Z2821 63),Z3837⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z3966 u79 79),(R u65 Z237 65),(R u65 Z237 65)⟩,Z1242,(R u98 Z2158 98),(R u63 Z3128 63)⟩,⟨⟨Z512,Z4063,Z512,Z512⟩,Z1447,Z2370,Z3465⟩,⟨⟨(R u16 Z725 16),Z4143,(R u16 Z725 16),(R u16 Z725 16)⟩,(R u98 Z1731 98),Z2673,Z3697⟩,⟨(R u86 Z1058 86),(R u98 Z1949 98),(R (R Z2909 u119 119) u128 128),Z3873⟩⟩,⟨⟨⟨Z309,Z3987,Z309,Z309⟩,(R u18 Z1299 18),Z2252,(R (R (R Z3225 u94 94) u125 125) u128 128)⟩,⟨⟨Z565,Z4080,Z565,Z565⟩,(R (R Z1494 u94 94) u95 95),Z2435,Z3538⟩,⟨⟨(R u16 Z790 16),Z4166,(R u16 Z790 16),(R u16 Z790 16)⟩,Z1792,Z2726,Z3764⟩,⟨Z1133,Z2017,(R Z2963 u125 125),Z3900⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3927,(R u1 Z102 1),(R u1 Z102 1)⟩,(R (R Z1179 u95 95) u119 119),Z2061,(R u63 Z3023 63)⟩,⟨⟨(R Z400 u80 80),Z4030,(R Z400 u80 80),(R Z400 u80 80)⟩,Z1375,Z2284,(R u63 Z3271 63)⟩,⟨⟨Z628,Z4110,Z628,Z628⟩,(R u63 Z1571 63),(R u34 (R u18 Z2560 18) 34),Z3591⟩,⟨Z939,Z1852,(R u86 Z2788 86),Z3816⟩⟩,⟨⟨⟨Z194,Z3949,Z194,Z194⟩,(R u86 Z1212 86),Z2117,Z3096⟩,⟨⟨(R u65 Z440 65),Z4049,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1407,Z2333,Z3341⟩,⟨⟨(R Z670 u79 79),Z4128,(R Z670 u79 79),(R Z670 u79 79)⟩,(R u34 (R u1 Z1666 1) 34),(R (R Z2642 u119 119) u123 123),Z3639⟩,⟨Z1023,(R u34 Z1906 34),Z2859,Z3847⟩⟩,⟨⟨⟨(R (R Z273 u2 2) u22 22),(R (R Z3970 u43 43) u79 79),(R (R Z273 u2 2) u22 22),(R (R Z273 u2 2) u22 22)⟩,Z1259,Z2166,(R u63 Z3138 63)⟩,⟨⟨Z529,Z4067,Z529,Z529⟩,Z1456,Z2376,Z3491⟩,⟨⟨(R Z750 u47 47),Z4154,(R Z750 u47 47),(R Z750 u47 47)⟩,(R u98 Z1739 98),Z2690,Z3733⟩,⟨Z1065,Z1959,Z2920,Z3878⟩⟩,⟨⟨⟨Z317,Z3999,Z317,Z317⟩,Z1341,Z2256,(R u63 Z3233 63)⟩,⟨⟨Z600,Z4084,Z600,Z600⟩,Z1501,(R Z2456 u47 47),Z3543⟩,⟨(R u16 Z794 16),Z1799,(R (R Z2747 u119 119) u125 125),Z3774⟩,⟨Z1137,Z2025,Z2968,Z3906⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3914,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1150,Z2047,Z2990⟩,⟨⟨Z329,Z4018,Z329,Z329⟩,Z1350,Z2262,(R u63 Z3240 63)⟩,⟨⟨(R Z612 u80 80),Z4096,(R Z612 u80 80),(R Z612 u80 80)⟩,Z1513,Z2488,Z3553⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1826 98),Z2755,Z3792⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3934,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1188,(R Z2085 u43 43),Z3071⟩,⟨⟨(R Z405 u80 80),Z4035,(R Z405 u80 80),(R Z405 u80 80)⟩,(R (R Z1393 u95 95) u123 123),(R Z2300 u47 47),Z3318⟩,⟨⟨Z634,(R Z4115 u43 43),Z634,Z634⟩,(R u16 Z1620 16),Z2604,Z3602⟩,⟨Z963,Z1872,(R u86 Z2799 86),Z3828⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3956,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u86 Z1223 86),(R u34 Z2131 34),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨(R u65 Z450 65),Z4055,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1427,Z2358,Z3424⟩,⟨⟨Z715,Z4133,Z715,Z715⟩,(R u98 (R u65 Z1694 65) 98),Z2654,Z3651⟩,⟨(R Z1044 u22 22),(R u34 Z1922 34),Z2883,Z3859⟩⟩,⟨⟨⟨(R u86 Z283 86),(R Z3976 u79 79),(R u86 Z283 86),(R u86 Z283 86)⟩,Z1280,(R u111 Z2209 111),Z3195⟩,⟨⟨Z546,Z4073,Z546,Z546⟩,Z1467,(R u127 (R u111 Z2411 111) 127),Z3501⟩,⟨⟨(R u16 Z782 16),Z4159,(R u16 Z782 16),(R u16 Z782 16)⟩,(R Z1768 u43 43),Z2700,Z3756⟩,⟨(R u86 (R u82 Z1114 82) 86),(R u111 Z1986 111),Z2946,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3918,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1155,Z2054,Z2997⟩,⟨⟨(R Z348 u79 79),Z4022,(R Z348 u79 79),(R Z348 u79 79)⟩,Z1361,Z2268,(R u63 (R Z3247 u47 47) 63)⟩,⟨⟨(R Z616 u80 80),Z4102,(R Z616 u80 80),(R Z616 u80 80)⟩,(R u63 Z1557 63),Z2513,Z3574⟩,⟨(R (R u18 (R Z900 u2 2) 18) u22 22),(R u98 Z1836 98),(R Z2776 u22 22),Z3803⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3938,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1192,Z2094,Z3079⟩,⟨⟨(R u1 Z421 1),Z4040,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1398,Z2309,Z3325⟩,⟨⟨Z650,(R Z4120 u43 43),Z650,Z650⟩,Z1628,Z2619,Z3617⟩,⟨(R (R Z967 u81 81) u84 84),Z1888,(R u63 Z2815 63),Z3832⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z3963 u79 79),(R u65 Z231 65),(R u65 Z231 65)⟩,Z1235,(R u98 Z2152 98),(R u63 Z3125 63)⟩,⟨⟨Z498,Z4060,Z498,Z498⟩,(R (R Z1442 u84 84) u90 90),Z2367,Z3462⟩,⟨⟨(R (R Z721 u80 80) u94 94),Z4138,(R (R Z721 u80 80) u94 94),(R (R Z721 u80 80) u94 94)⟩,(R u34 Z1723 34),Z2665,Z3684⟩,⟨(R u86 Z1052 86),(R u98 Z1938 98),Z2904,Z3863⟩⟩,⟨⟨⟨(R u86 Z293 86),(R Z3980 u79 79),(R u86 Z293 86),(R u86 Z293 86)⟩,(R (R Z1286 u81 81) u90 90),Z2235,Z3201⟩,⟨⟨Z558,Z4077,Z558,Z558⟩,Z1471,(R u127 (R u111 Z2422 111) 127),Z3524⟩,⟨⟨(R u16 Z786 16),Z4163,(R u16 Z786 16),(R u16 Z786 16)⟩,Z1781,Z2721,Z3761⟩,⟨Z1129,Z2013,(R (R Z2959 u123 123) u125 125),Z3895⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3924,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1167,Z2058,(R (R Z3016 u90 90) u114 114)⟩,⟨⟨(R u16 Z362 16),Z4026,(R u16 Z362 16),(R u16 Z362 16)⟩,Z1367,Z2276,(R u63 Z3268 63)⟩,⟨⟨Z622,Z4106,Z622,Z622⟩,(R u63 Z1566 63),(R (R Z2539 u81 81) u114 114),Z3579⟩,⟨Z934,(R u98 Z1840 98),Z2782,Z3809⟩⟩,⟨⟨⟨Z185,Z3944,Z185,Z185⟩,(R Z1208 u22 22),Z2109,Z3092⟩,⟨⟨Z429,Z4046,Z429,Z429⟩,Z1402,Z2330,Z3335⟩,⟨⟨(R Z666 u79 79),Z4124,(R Z666 u79 79),(R Z666 u79 79)⟩,(R (R (R (R Z1656 u80 80) u94 94) u95 95) u128 128),Z2630,Z3633⟩,⟨(R u18 Z981 18),Z1900,(R u63 Z2823 63),Z3839⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z3967 u79 79),(R u65 Z238 65),(R u65 Z238 65)⟩,Z1247,(R u98 Z2160 98),(R u63 Z3135 63)⟩,⟨⟨Z515,Z4064,Z515,Z515⟩,Z1452,Z2371,Z3467⟩,⟨⟨(R u16 Z726 16),Z4147,(R u16 Z726 16),(R u16 Z726 16)⟩,(R u98 Z1732 98),Z2678,Z3703⟩,⟨(R u86 Z1059 86),(R u98 Z1950 98),(R (R Z2910 u119 119) u128 128),Z3874⟩⟩,⟨⟨⟨Z310,Z3993,Z310,Z310⟩,(R u18 Z1303 18),Z2253,(R (R (R Z3226 u94 94) u125 125) u128 128)⟩,⟨⟨(R u16 Z572 16),(R Z4081 u43 43),(R u16 Z572 16),(R u16 Z572 16)⟩,(R (R (R Z1495 u94 94) u95 95) u125 125),(R u16 Z2448 16),Z3539⟩,⟨⟨(R u16 Z791 16),Z4167,(R u16 Z791 16),(R u16 Z791 16)⟩,Z1794,Z2732,Z3765⟩,⟨Z1134,Z2019,(R (R Z2964 u123 123) u125 125),Z3901⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3928,(R u1 Z103 1),(R u1 Z103 1)⟩,(R (R Z1180 u95 95) u119 119),Z2062,(R u63 Z3025 63)⟩,⟨⟨(R Z401 u80 80),Z4031,(R Z401 u80 80),(R Z401 u80 80)⟩,Z1381,Z2294,(R u63 Z3272 63)⟩,⟨⟨Z630,Z4111,Z630,Z630⟩,(R u63 Z1572 63),(R u34 (R u18 Z2561 18) 34),Z3593⟩,⟨Z941,Z1854,(R u86 Z2789 86),Z3817⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z3950 u43 43),(R u1 Z205 1),(R u1 Z205 1)⟩,Z1216,(R u34 Z2119 34),Z3111⟩,⟨⟨(R u65 Z443 65),Z4050,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1412,Z2335,Z3368⟩,⟨⟨Z671,Z4129,Z671,Z671⟩,(R u34 (R u1 Z1668 1) 34),(R (R Z2645 u119 119) u123 123),Z3641⟩,⟨Z1037,(R u34 Z1910 34),Z2863,Z3848⟩⟩,⟨⟨⟨Z275,(R Z3971 u79 79),Z275,Z275⟩,Z1260,(R u111 Z2197 111),(R u63 Z3139 63)⟩,⟨⟨(R Z534 u43 43),(R Z4068 u43 43),(R Z534 u43 43),(R Z534 u43 43)⟩,Z1457,Z2377,Z3493⟩,⟨⟨(R u16 Z778 16),Z4155,(R u16 Z778 16),(R u16 Z778 16)⟩,(R (R u98 (R Z1745 u66 66) 98) u114 114),(R (R Z2695 u84 84) u114 114),Z3735⟩,⟨Z1069,(R Z1979 u47 47),Z2933,Z3879⟩⟩,⟨⟨⟨Z318,Z4007,Z318,Z318⟩,Z1343,Z2257,(R u63 Z3234 63)⟩,⟨⟨Z605,Z4085,Z605,Z605⟩,Z1503,(R u111 Z2462 111),Z3546⟩,⟨(R u16 Z795 16),(R u34 Z1800 34),(R (R Z2748 u119 119) u125 125),Z3784⟩,⟨Z1141,Z2028,Z2969,(R Z3907 u43 43)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3915,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1151,Z2051,Z2991⟩,⟨⟨Z332,Z4019,Z332,Z332⟩,Z1355,Z2265,(R u63 Z3241 63)⟩,⟨⟨(R Z613 u80 80),Z4097,(R Z613 u80 80),(R Z613 u80 80)⟩,Z1519,Z2499,Z3555⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1827 98),Z2756,Z3799⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3935,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1189,(R Z2086 u43 43),Z3073⟩,⟨⟨Z406,Z4037,Z406,Z406⟩,Z1394,(R Z2302 u47 47),Z3319⟩,⟨⟨Z637,(R Z4116 u43 43),Z637,Z637⟩,(R u16 Z1622 16),Z2608,Z3613⟩,⟨(R (R Z964 u81 81) u84 84),Z1877,(R u63 Z2808 63),Z3829⟩⟩,⟨⟨⟨Z218,Z3957,Z218,Z218⟩,(R u86 Z1224 86),(R u98 Z2145 98),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨(R u65 Z452 65),Z4056,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1430,Z2361,Z3427⟩,⟨⟨(R (R Z718 u80 80) u94 94),Z4135,(R (R Z718 u80 80) u94 94),(R (R Z718 u80 80) u94 94)⟩,(R u98 (R u65 Z1695 65) 98),Z2655,Z3668⟩,⟨(R Z1046 u22 22),(R u98 Z1932 98),Z2884,Z3860⟩⟩,⟨⟨⟨(R u86 Z287 86),(R Z3977 u79 79),(R u86 Z287 86),(R u86 Z287 86)⟩,(R (R Z1282 u81 81) u90 90),(R u111 Z2214 111),Z3198⟩,⟨⟨Z547,Z4074,Z547,Z547⟩,Z1468,(R u127 (R u111 Z2414 111) 127),Z3505⟩,⟨⟨(R u16 Z783 16),Z4160,(R u16 Z783 16),(R u16 Z783 16)⟩,(R Z1770 u43 43),Z2701,Z3758⟩,⟨(R u86 (R u82 Z1115 82) 86),(R u111 Z1999 111),Z2947,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3919 u79 79),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1156,Z2055,Z3003⟩,⟨⟨(R Z350 u79 79),(R Z4023 u43 43),(R Z350 u79 79),(R Z350 u79 79)⟩,Z1363,Z2269,(R u63 Z3265 63)⟩,⟨⟨(R Z617 u80 80),(R Z4103 u43 43),(R Z617 u80 80),(R Z617 u80 80)⟩,(R u63 Z1560 63),Z2525,Z3575⟩,⟨Z917,(R u98 Z1837 98),(R Z2778 u22 22),Z3805⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3939,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1200,Z2096,Z3080⟩,⟨⟨(R u1 Z423 1),Z4041,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1399,(R u111 Z2313 111),Z3327⟩,⟨⟨Z652,(R Z4121 u43 43),Z652,Z652⟩,(R (R (R Z1653 u80 80) u94 94) u95 95),Z2620,Z3619⟩,⟨(R u18 Z971 18),Z1892,(R u63 Z2817 63),Z3833⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z3964 u79 79),(R u65 Z232 65),(R u65 Z232 65)⟩,Z1236,(R u98 Z2154 98),(R u63 Z3126 63)⟩,⟨⟨(R (R Z509 u66 66) u90 90),Z4061,(R (R Z509 u66 66) u90 90),(R (R Z509 u66 66) u90 90)⟩,(R (R Z1444 u84 84) u90 90),Z2368,Z3463⟩,⟨⟨(R Z722 u94 94),Z4139,(R Z722 u94 94),(R Z722 u94 94)⟩,(R u34 (R Z1729 u2 2) 34),Z2670,Z3686⟩,⟨(R u86 Z1053 86),(R u98 Z1942 98),(R (R Z2906 u119 119) u128 128),Z3866⟩⟩,⟨⟨⟨Z300,Z3981,Z300,Z300⟩,(R u18 Z1293 18),Z2240,Z3220⟩,⟨⟨(R Z559 u79 79),Z4078,(R Z559 u79 79),(R Z559 u79 79)⟩,Z1473,(R u127 (R u111 Z2425 111) 127),Z3525⟩,⟨⟨(R u16 Z787 16),Z4164,(R u16 Z787 16),(R u16 Z787 16)⟩,Z1782,Z2722,Z3762⟩,⟨Z1130,Z2014,(R (R Z2960 u123 123) u125 125),Z3896⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3925,(R u1 Z100 1),(R u1 Z100 1)⟩,(R (R Z1177 u95 95) u119 119),Z2059,(R (R Z3017 u90 90) u114 114)⟩,⟨⟨Z386,Z4028,Z386,Z386⟩,Z1369,Z2281,(R u63 Z3269 63)⟩,⟨⟨Z624,Z4108,Z624,Z624⟩,(R u63 Z1568 63),(R u34 (R u18 Z2551 18) 34),Z3585⟩,⟨Z935,(R u98 Z1841 98),(R u86 Z2783 86),Z3810⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u84 84),Z3945,(R (R Z190 u66 66) u84 84),(R (R Z190 u66 66) u84 84)⟩,(R u86 Z1210 86),Z2112,Z3093⟩,⟨⟨(R u65 Z434 65),Z4047,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1403,Z2331,Z3337⟩,⟨⟨(R Z667 u79 79),Z4125,(R Z667 u79 79),(R Z667 u79 79)⟩,(R (R (R Z1657 u80 80) u95 95) u128 128),Z2636,Z3635⟩,⟨(R u18 Z983 18),Z1904,(R u63 Z2824 63),Z3840⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z3968 u79 79),(R u65 Z239 65),(R u65 Z239 65)⟩,Z1248,(R u98 Z2161 98),(R u63 Z3136 63)⟩,⟨⟨Z518,Z4065,Z518,Z518⟩,Z1453,Z2374,Z3488⟩,⟨⟨(R u16 Z729 16),Z4149,(R u16 Z729 16),(R u16 Z729 16)⟩,(R u98 Z1735 98),Z2679,Z3704⟩,⟨Z1063,Z1955,(R Z2911 u128 128),Z3875⟩⟩,⟨⟨⟨Z314,(R Z3995 u43 43),Z314,Z314⟩,(R u18 Z1306 18),Z2254,(R (R (R Z3227 u94 94) u125 125) u128 128)⟩,⟨⟨Z594,(R Z4082 u43 43),Z594,Z594⟩,(R (R (R Z1496 u94 94) u95 95) u125 125),(R u16 Z2450 16),Z3540⟩,⟨(R u16 Z792 16),Z1795,Z2736,Z3771⟩,⟨Z1135,Z2020,Z2965,Z3902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),(R Z3929 u43 43),(R u65 Z115 65),(R u65 Z115 65)⟩,(R (R Z1181 u95 95) u119 119),Z2064,(R u63 Z3029 63)⟩,⟨⟨Z402,Z4032,Z402,Z402⟩,(R (R Z1389 u95 95) u123 123),Z2296,(R u63 Z3273 63)⟩,⟨⟨Z631,Z4112,Z631,Z631⟩,(R u63 Z1573 63),Z2594,Z3594⟩,⟨Z960,Z1866,Z2793,Z3823⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3951,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1217,(R u34 Z2122 34),Z3112⟩,⟨⟨(R u65 Z446 65),Z4052,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1413,Z2337,Z3380⟩,⟨⟨Z702,Z4130,Z702,Z702⟩,(R u34 (R u1 Z1669 1) 34),(R (R Z2646 u119 119) u123 123),Z3642⟩,⟨Z1038,(R u34 Z1911 34),Z2872,Z3849⟩⟩,⟨⟨⟨(R u86 Z276 86),(R Z3972 u79 79),(R u86 Z276 86),(R u86 Z276 86)⟩,Z1273,(R u111 Z2201 111),(R u63 Z3140 63)⟩,⟨⟨(R Z536 u43 43),Z4069,(R Z536 u43 43),(R Z536 u43 43)⟩,Z1464,Z2378,Z3495⟩,⟨⟨(R u16 Z779 16),Z4156,(R u16 Z779 16),(R u16 Z779 16)⟩,Z1746,(R (R Z2696 u84 84) u114 114),Z3738⟩,⟨(R u86 (R u82 Z1103 82) 86),(R Z1982 u47 47),Z2934,Z3880⟩⟩,⟨⟨⟨Z319,Z4011,Z319,Z319⟩,Z1344,Z2258,(R u63 Z3236 63)⟩,⟨⟨Z606,Z4086,Z606,Z606⟩,Z1504,(R u111 Z2463 111),Z3547⟩,⟨(R u16 Z796 16),(R u34 Z1801 34),(R (R Z2750 u119 119) u125 125),Z3787⟩,⟨Z1142,Z2031,Z2977,Z3908⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
