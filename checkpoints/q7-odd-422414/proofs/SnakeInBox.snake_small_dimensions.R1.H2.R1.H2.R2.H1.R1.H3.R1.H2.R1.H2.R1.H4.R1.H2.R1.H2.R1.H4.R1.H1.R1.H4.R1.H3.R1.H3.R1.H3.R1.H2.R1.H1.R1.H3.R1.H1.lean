import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s2404126 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 86871887822876) (lf 155655) (lf 155655)) (lf 8265006124671624741008) (lf 5973352521) (lf 1648379043383132238)) (node (node (lf 43432789794823) (lf 12215238710) (lf 43432789794823) (lf 43432789794823)) (lf 4094042157) (lf 6107603027) (lf 3187075)) (node (node (lf 47832446984199) (lf 117661569302606) (lf 47832446984199) (lf 47832446984199)) (lf 1499191) (lf 136904298930377) (lf 3178821)) (node (lf 85837127663781805736280084) (lf 139101174472885) (lf 7047274595) (lf 3457393))) (node (node (node (lf 4764917767) (lf 131951865233436) (lf 4764917767) (lf 4764917767)) (lf 1876137) (lf 129207314784459) (lf 7852548147)) (node (node (lf 6420178585566483398790) (lf 105565330604086) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 11879702695) (lf 5973385237) (lf 3424537)) (node (node (lf 48932092846103) (lf 131955757547606) (lf 48932092846103) (lf 48932092846103)) (lf 35737953558569) (lf 14698561690) (lf 3440975)) (node (lf 18144022454287) (lf 1499295) (lf 66527500754985) (lf 3539321))) (node (node (node (lf 900812294115631238) (lf 126454441230366) (lf 900812294115631238) (lf 900812294115631238)) (lf 3288670247) (lf 5436448781) (lf 139104664330421)) (node (node (lf 1812111379) (lf 117660227125306) (lf 1812111379) (lf 1812111379)) (lf 132503030849709) (lf 119311441748119) (lf 3260709)) (node (node (lf 1269787) (lf 136354475212896) (lf 1269787) (lf 1269787)) (lf 106115288604825) (lf 68725718491165) (lf 3440987)) (node (lf 35736342749213) (lf 614467) (lf 7315742819) (lf 100065222246416))) (node (node (node (lf 11476885643) (lf 14362632278) (lf 11476885643) (lf 11476885643)) (lf 15637749897) (lf 13893189830) (lf 136904768684216)) (node (node (lf 86321931657363) (lf 15369502784) (lf 86321931657363) (lf 86321931657363)) (lf 3959873587) (lf 66526963769429) (lf 3506487)) (node (node (lf 87421711769739) (lf 131957099724906) (lf 87421711769739) (lf 87421711769739)) (lf 35738222026797) (lf 1843360) (lf 3228003)) (node (lf 53330676293649) (lf 56630687883271) (lf 132507057873069) (lf 86871619387416)))) (node (node (node (node (lf 1204359) (lf 100066027552796) (lf 1204359) (lf 1204359)) (lf 811043) (lf 14564270279) (lf 7584194609)) (node (node (lf 113809185431691) (lf 13825851470) (lf 113809185431691) (lf 113809185431691)) (lf 7315234829) (lf 102157552558725185994768402) (lf 3326211)) (node (node (lf 87421443301511) (lf 15369617486) (lf 87421443301511) (lf 87421443301511)) (lf 1396146674501828646) (lf 9150593986187843240136) (lf 3293509)) (node (lf 103914386186389) (lf 139100905971869) (lf 6913024039) (lf 3424627))) (node (node (node (lf 10134610055) (lf 10940039198) (lf 10134610055) (lf 10134610055)) (lf 1026919682631073954) (lf 129206509461643) (lf 203417436438578)) (node (node (lf 82209907429036952849072140) (lf 119858981978166) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 11745452175) (lf 16443416787) (lf 3391773)) (node (node (lf 84122774184073) (lf 14630559834) (lf 84122774184073) (lf 84122774184073)) (lf 66524279136281) (lf 53332555817045) (lf 3162451)) (node (lf 1288047087694594062) (lf 35738222010417) (lf 132506789404873) (lf 3391869))) (node (node (node (lf 1812062219) (lf 138549069316126) (lf 1812062219) (lf 1812062219)) (lf 3288670217) (lf 13758980237) (lf 1135041811574325428)) (node (node (lf 5570256915) (lf 15369453626) (lf 5570256915) (lf 5570256915)) (lf 132504104607919) (lf 118761685926038) (lf 3309863)) (node (node (lf 32437539397651) (lf 15704342629) (lf 32437539397651) (lf 32437539397651)) (lf 7084382990303170461848) (lf 1843297) (lf 3244381)) (node (lf 53328528793625) (lf 696397) (lf 130307900334283) (lf 113259361976336))) (node (node (node (lf 9887797121271134789642) (lf 15033720928) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 10994736873683535806474) (lf 53331750412365) (lf 1711436585663037532)) (node (node (lf 117108525703317) (lf 136352327729216) (lf 117108525703317) (lf 117108525703317)) (lf 4094074931) (lf 123709622509781) (lf 3440955)) (node (node (lf 102814874558603) (lf 138554572243056) (lf 102814874558603) (lf 102814874558603)) (lf 33539064438813) (lf 106993846205060452603936802) (lf 3228009)) (node (lf 123705863954585) (lf 127008023060679) (lf 139104396091597) (lf 105563317338136)))) (node (node (node (node (lf 1335443) (lf 113260167282716) (lf 1335443) (lf 1335443)) (lf 1859747) (lf 1044953874296258696) (lf 13577312604388730732592)) (node (node (lf 96217938927759) (lf 1425509) (lf 96217938927759) (lf 96217938927759)) (lf 12685025453) (lf 120410953375891) (lf 3482023)) (node (node (lf 118209782161559) (lf 136353267253326) (lf 118209782161559) (lf 118209782161559)) (lf 12416639143) (lf 1794139) (lf 3342663)) (node (lf 6936696433977169445004) (lf 1581243) (lf 127558852821190) (lf 3342709))) (node (node (node (lf 13355901063) (lf 105563719991326) (lf 13355901063) (lf 13355901063)) (lf 10847144904496058220550) (lf 1053962173263995018) (lf 8121131093)) (node (node (lf 6493974569610265067656) (lf 126456051843126) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 35737416605713) (lf 16443416725) (lf 3408159)) (node (node (lf 119307280490633) (lf 131956025983066) (lf 119307280490633) (lf 119307280490633)) (lf 66524279021593) (lf 68725718605909) (lf 3359063)) (node (lf 10805829783) (lf 1441187618913452080) (lf 136905372803273) (lf 3539325))) (node (node (node (lf 5033385995) (lf 12215148598) (lf 5033385995) (lf 5033385995)) (lf 12416524455) (lf 5436465227) (lf 1693419988130267192)) (node (node (lf 14161191059) (lf 136351925076026) (lf 14161191059) (lf 14161191059)) (lf 132503030833297) (lf 53332287348821) (lf 3211569)) (node (node (lf 50029859659795) (lf 16643981413) (lf 50029859659795) (lf 50029859659795)) (lf 1414163272303001626) (lf 53332287299617) (lf 3408225)) (node (lf 35736342732825) (lf 1876169) (lf 129758144315562) (lf 9664503824))) (node (node (node (lf 112711552966797) (lf 15704342563) (lf 112711552966797) (lf 112711552966797)) (lf 129205167022219) (lf 62128917192781) (lf 139104664527037)) (node (node (lf 30238650343447) (lf 14630469699) (lf 30238650343447) (lf 30238650343447)) (lf 4094074901) (lf 136904298930391) (lf 3350935)) (node (lf 120407194820747) (lf 35738221912093) (lf 860261) (lf 3244397)) (node (lf 123705863938201) (lf 127007486173319) (lf 9298226494919463764140) (lf 119856968712216)))) (node (node (node (node (lf 1543626759) (lf 10469810204) (lf 1543626759) (lf 1543626759)) (lf 1417379) (lf 99740291233317385855918146) (lf 132506990739632)) (node (node (lf 113811198697611) (lf 16107552880) (lf 113811198697611) (lf 113811198697611)) (lf 15906218125) (lf 6241820755) (lf 3178765)) (node (node (lf 118209782145159) (lf 14362124374) (lf 118209782145159) (lf 118209782145159)) (lf 828762948696850582) (lf 1558295504352788506) (lf 3244363)) (node (lf 846763051944411276) (lf 1532087) (lf 127008761233574) (lf 3424633))) (node (node (node (lf 84122371432583) (lf 119857371365406) (lf 84122371432583) (lf 84122371432583)) (lf 127005338427527) (lf 6241755211) (lf 112434676557187076642734132)) (node (node (lf 792721505079378056) (lf 138550679928886) (lf 792721505079378056) (lf 792721505079378056)) (lf 62126769446929) (lf 1540279456911474710) (lf 3522847)) (node (node (lf 7969822190145161576596) (lf 15369764960) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 136901614297241) (lf 53332555767837) (lf 3490135)) (node (lf 720663361889681550) (lf 12953559217) (lf 8855486620552901755048) (lf 86871082516496))) (node (node (node (lf 13624254603) (lf 12886237248) (lf 13624254603) (lf 13624254603)) (lf 11879653513) (lf 5302214671) (lf 136905641238713)) (node (node (lf 12013756563) (lf 117660629778496) (lf 12013756563) (lf 12013756563)) (lf 132504104607889) (lf 53332287348761) (lf 3326259)) (node (node (lf 50031738707987) (lf 128658296356966) (lf 50031738707987) (lf 50031738707987)) (lf 12550758555) (lf 1585320401054597152) (lf 3514795)) (node (lf 53330676293661) (lf 125358554317000) (lf 68727060930637) (lf 131951059927056))) (node (node (node (lf 17043571204107) (lf 16643981347) (lf 17043571204107) (lf 17043571204107)) (lf 3288703019) (lf 62128917192721) (lf 16980476092)) (node (node (lf 47830836371475) (lf 15704342595) (lf 47830836371475) (lf 47830836371475)) (lf 16443187381) (lf 136903762043033) (lf 3473729)) (node (lf 8043618172539944263826) (lf 139101174472891) (lf 1908965) (lf 3211631)) (node (lf 123705863905425) (lf 1035945575462789254) (lf 925775) (lf 128653061865496))))) (node (node (node (node (node (lf 548875) (lf 10469269532) (lf 548875) (lf 548875)) (lf 319523) (lf 7047094345) (lf 1974385)) (node (node (lf 9961593089371192508422) (lf 12483674170) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 3288702989) (lf 6107619411) (lf 3195139)) (node (node (lf 87421443301523) (lf 119860592590926) (lf 87421443301523) (lf 87421443301523)) (lf 31339772796951) (lf 123709622395033) (lf 3195205)) (node (lf 85837127663781805736280076) (lf 106115557073053) (lf 57731273482279) (lf 3482023))) (node (node (node (lf 4765048839) (lf 136349911810076) (lf 4765048839) (lf 4765048839)) (lf 1482925) (lf 120410282221707) (lf 7852417075)) (node (node (lf 1187857) (lf 12214362166) (lf 1187857) (lf 1187857)) (lf 97318524477583) (lf 7852499029) (lf 3490073)) (node (node (lf 84628054252200188107210772) (lf 136353804124246) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 35737953558553) (lf 14698496154) (lf 3457359)) (node (lf 18144022421519) (lf 1433759) (lf 66528037642313) (lf 3187075))) (node (node (node (lf 1138699) (lf 128653464518686) (lf 1138699) (lf 1138699)) (lf 3825541159) (lf 7315628109) (lf 1135043461982748884)) (node (node (lf 1812127763) (lf 119859250413626) (lf 1812127763) (lf 1812127763)) (lf 97318524493969) (lf 119311441649815) (lf 3309861)) (node (node (lf 17044376608779) (lf 138553498501216) (lf 17044376608779) (lf 17044376608779)) (lf 136902151184553) (lf 105180088500219139439820828) (lf 3473755)) (node (lf 53328528793629) (lf 680003) (lf 7315742763) (lf 102264245534736))) (node (node (node (lf 13624369291) (lf 14630469667) (lf 13624369291) (lf 13624369291)) (lf 1400875) (lf 13893189774) (lf 2072701)) (node (node (lf 99516071190675) (lf 126456722931776) (lf 99516071190675) (lf 99516071190675)) (lf 92484965266054652776169490) (lf 66526963769417) (lf 3522871)) (node (node (lf 120407194837147) (lf 136355146301546) (lf 120407194837147) (lf 120407194837147)) (lf 35738222026781) (lf 15101264032) (lf 3309923)) (node (lf 88521357631633) (lf 98531217785703672605851654) (lf 139104127639757) (lf 11678187544)))) (node (node (node (node (lf 1335431) (lf 102265050841116) (lf 1335431) (lf 1335431)) (lf 1368227) (lf 15638012103) (lf 7584161873)) (node (node (lf 87420906365063) (lf 14362722390) (lf 87420906365063) (lf 87420906365063)) (lf 11879686315) (lf 120410953392339) (lf 3350935)) (node (node (lf 100615985504407) (lf 126457662455886) (lf 100615985504407) (lf 100615985504407)) (lf 1396146674501828630) (lf 8265118743802991411352) (lf 3342661)) (node (lf 103914386186381) (lf 139100905906333) (lf 128108608643271) (lf 3506547))) (node (node (node (lf 11208351879) (lf 11678236702) (lf 11208351879) (lf 11208351879)) (lf 1368103) (lf 129207314768011) (lf 203416228479026)) (node (node (lf 79724190736521) (lf 123157516910646) (lf 79724190736521) (lf 79724190736521)) (lf 11745419407) (lf 14295916693) (lf 3490077)) (node (node (lf 101715094462613) (lf 15369715802) (lf 101715094462613) (lf 101715094462613)) (lf 66524816023605) (lf 53332555817037) (lf 3277139)) (node (lf 1288047087694561294) (lf 35738222010401) (lf 132506789404841) (lf 3416479))) (node (node (node (lf 2885804043) (lf 1425443) (lf 2885804043) (lf 2885804043)) (lf 7046832169) (lf 15906480269) (lf 2039929)) (node (node (lf 5570453523) (lf 126456320278586) (lf 5570453523) (lf 5570453523)) (lf 132503030849681) (lf 118761685827734) (lf 3244331)) (node (node (lf 32437539397643) (lf 15705350250) (lf 32437539397643) (lf 32437539397643)) (lf 1531963) (lf 53332555800657) (lf 3277149)) (node (lf 35736342749201) (lf 11953940565911115726914) (lf 130307900137643) (lf 117657408552976))) (node (node (node (lf 86321394720907) (lf 1876131) (lf 86321394720907) (lf 86321394720907)) (lf 129204361732267) (lf 53331750412361) (lf 1711436585663037500)) (node (node (lf 117110136348821) (lf 138551351017536) (lf 117110136348821) (lf 117110136348821)) (lf 7852171315) (lf 136903762043093) (lf 3473723)) (node (node (lf 120407060603019) (lf 138555109113976) (lf 120407060603019) (lf 120407060603019)) (lf 68723570860077) (lf 126459139874978) (lf 3309929)) (node (lf 123708011454623) (lf 118210990497927) (lf 139104396091565) (lf 10201096216)))) (node (node (node (node (lf 89070240874630) (lf 117658213859356) (lf 89070240874630) (lf 89070240874630)) (lf 368675) (lf 1663051) (lf 132507057856689)) (node (node (lf 113810124972175) (lf 1876142) (lf 113810124972175) (lf 113810124972175)) (lf 15906250925) (lf 117661972979858) (lf 3514795)) (node (node (lf 118208171532435) (lf 138552290541646) (lf 118208171532435) (lf 118208171532435)) (lf 101717107859607) (lf 1558296054712647754) (lf 3457353)) (node (lf 720662262378037388) (lf 1581239) (lf 127558852821158) (lf 3252619))) (node (node (node (lf 13356032135) (lf 10603749406) (lf 13356032135) (lf 13356032135)) (lf 127005338443943) (lf 1053962173398212746) (lf 8121131061)) (node (node (lf 720655664502898824) (lf 128655075131446) (lf 720655664502898824) (lf 720655664502898824)) (lf 62126769446957) (lf 1098997070630109332) (lf 3440927)) (node (node (lf 119309428007049) (lf 136354072559706) (lf 119309428007049) (lf 119309428007049)) (lf 136901614297269) (lf 68725718605901) (lf 3408215)) (node (lf 10805829775) (lf 1441187618913452064) (lf 136905372803241) (lf 3383707))) (node (node (node (lf 5033517067) (lf 12482723875) (lf 5033517067) (lf 5033517067)) (lf 11342766217) (lf 5436465223) (lf 1693419988130136120)) (node (node (lf 10403111059) (lf 138550948364346) (lf 10403111059) (lf 10403111059)) (lf 106114751733905) (lf 66526426882133) (lf 3244337)) (node (node (lf 32437673615371) (lf 16644874360) (lf 32437673615371) (lf 32437673615371)) (lf 1414163272302936090) (lf 1585320401323098192) (lf 3440993)) (node (lf 53328528777241) (lf 1745101) (lf 129207784521898) (lf 15369109520))) (node (node (node (lf 774704907479523466) (lf 15704809578) (lf 774704907479523466) (lf 774704907479523466)) (lf 6862972516324592599178) (lf 53331750395921) (lf 16980541676)) (node (node (lf 47830836387863) (lf 15033172035) (lf 47830836387863) (lf 47830836387863)) (lf 12685058227) (lf 123709622509721) (lf 3375425)) (node (lf 120409073868947) (lf 68723839311917) (lf 893029) (lf 3309933)) (node (lf 123705863938193) (lf 127008023044231) (lf 9298240007367613317292) (lf 123155503644696)))) (node (node (node (node (lf 2617368583) (lf 15369207836) (lf 2617368583) (lf 2617368583)) (lf 1482915) (lf 99740291179273090748661770) (lf 16175169712)) (node (node (lf 113810124955783) (lf 16644423800) (lf 113810124955783) (lf 113810124955783)) (lf 8707709976289488486540) (lf 7852433491) (lf 3244303)) (node (node (lf 6715326495144419672198) (lf 15369683030) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1515577) (lf 120410684874907) (lf 3260747)) (node (lf 846764701413179532) (lf 1532079) (lf 1908841) (lf 3449251))) (node (node (node (lf 92919001391241) (lf 123155906297886) (lf 92919001391241) (lf 92919001391241)) (lf 6715398561535624495238) (lf 7315497035) (lf 139104933028053)) (node (node (lf 792721505079361672) (lf 105565599039546) (lf 792721505079361672) (lf 792721505079361672)) (lf 11216124826914660876304) (lf 1540279456911376406) (lf 3178789)) (node (node (lf 7969822186296669536392) (lf 126458870415456) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 106115288703129) (lf 68725987057741) (lf 3539287)) (node (lf 1318945) (lf 12953460897) (lf 9150634525732254580904) (lf 9663963152))) (node (node (node (lf 10403045515) (lf 13825064995) (lf 10403045515) (lf 10403045515)) (lf 15637815465) (lf 5302181903) (lf 136905574121688)) (node (node (lf 14161240211) (lf 119859653066816) (lf 14161240211) (lf 14161240211)) (lf 7084346957107568115856) (lf 66526426882121) (lf 3359031)) (node (node (lf 50031738707979) (lf 131956831289446) (lf 50031738707979) (lf 50031738707979)) (lf 846779546229620890) (lf 1843416) (lf 3539297)) (node (lf 35736342700049) (lf 1630279) (lf 110016382146554406048989228) (lf 136349106503696))) (node (node (node (lf 17043571204103) (lf 16644333688) (lf 17043571204103) (lf 17043571204103)) (lf 4094009387) (lf 101553901283135817486237712) (lf 139104597409980)) (node (node (lf 30238650327047) (lf 16107044931) (lf 30238650327047) (lf 30238650327047)) (lf 12685058197) (lf 136904298930389) (lf 3506497)) (node (lf 8043618172539944263818) (lf 139100906021045) (lf 1941733) (lf 3244399)) (node (lf 123708011454617) (lf 1646665) (lf 876647) (lf 131951596797976))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 10940022812) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 352291) (lf 7047159881) (lf 7584194665)) (node (node (lf 87420906365067) (lf 12886327360) (lf 87420906365067) (lf 87420906365067)) (lf 7315267629) (lf 5839151123) (lf 3227907)) (node (node (lf 100615582834835) (lf 123159127523406) (lf 100615582834835) (lf 100615582834835)) (lf 31339772698647) (lf 136904298930329) (lf 3227973)) (node (lf 88521223397517) (lf 139101174472877) (lf 7047274535) (lf 3359091))) (node (node (node (lf 10134560903) (lf 138548935098396) (lf 10134560903) (lf 10134560903)) (lf 1876141) (lf 129207314800843) (lf 203417436569682)) (node (node (lf 44533509398543) (lf 113261912113206) (lf 44533509398543) (lf 44533509398543)) (lf 11879702671) (lf 7852433429) (lf 3522841)) (node (node (lf 84628054252196339615170568) (lf 138552827412566) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 66524816023607) (lf 120410617757850) (lf 3490127)) (node (lf 17044242358287) (lf 864793395251757214) (lf 108807456308923179341512744) (lf 3219847))) (node (node (node (lf 1006739467) (lf 131951999451166) (lf 1006739467) (lf 1006739467)) (lf 7046766631) (lf 6241755149) (lf 1135043461982748852)) (node (node (lf 3422740499) (lf 123157785346106) (lf 3422740499) (lf 3422740499)) (lf 132503030849705) (lf 118211661586583) (lf 3326245)) (node (node (lf 32437673631771) (lf 15435874405) (lf 32437673631771) (lf 32437673631771)) (lf 136902151184537) (lf 105181121517887267174711324) (lf 3490139)) (node (lf 18144022437905) (lf 811075) (lf 7181459499) (lf 105562780467216))) (node (node (node (lf 13624500363) (lf 14631067738) (lf 13624500363) (lf 13624500363)) (lf 58827831877675) (lf 13893157006) (lf 68727329235005)) (node (node (lf 117108257235091) (lf 128655746220096) (lf 117108257235091) (lf 117108257235091)) (lf 1482805) (lf 66526963769369) (lf 3359035)) (node (node (lf 102814874558611) (lf 138554169589866) (lf 102814874558611) (lf 102814874558611)) (lf 68723839311931) (lf 15101264032) (lf 3342691)) (node (lf 123705863954589) (lf 118211393167559) (lf 139104127639725) (lf 100065759117336)))) (node (node (node (node (lf 1204363) (lf 105563585773596) (lf 1204363) (lf 1204363)) (lf 1400995) (lf 15638143177) (lf 7584161841)) (node (node (lf 96216999387271) (lf 14631157850) (lf 96216999387271) (lf 96216999387271)) (lf 12684992683) (lf 118211795902611) (lf 3416479)) (node (node (lf 118208171548823) (lf 128656685744206) (lf 118208171548823) (lf 118208171548823)) (lf 1396146674501730326) (lf 9150562459341049888920) (lf 3162439)) (node (lf 103914654638221) (lf 7084401006900703232156) (lf 128108608643239) (lf 3539315))) (node (node (node (lf 13355835527) (lf 100066161770526) (lf 13355835527) (lf 13355835527)) (lf 56628540153895) (lf 981897982156300426) (lf 2007157)) (node (node (lf 97317584773263) (lf 12214640694) (lf 97317584773263) (lf 97317584773263)) (lf 792729753094504590) (lf 16443449557) (lf 3522845)) (node (node (lf 119307280507017) (lf 126458467762266) (lf 119307280507017) (lf 119307280507017)) (lf 66524816023593) (lf 68725987057755) (lf 3293523)) (node (lf 1288046537603203086) (lf 35738221944865) (lf 136904835915977) (lf 3441021))) (node (node (node (lf 5033287691) (lf 1425571) (lf 5033287691) (lf 5033287691)) (lf 7046897705) (lf 129756131049612) (lf 66528305946681)) (node (node (lf 10134659219) (lf 128655343566906) (lf 10134659219) (lf 10134659219)) (lf 106114751766673) (lf 118211594469526) (lf 3309867)) (node (node (lf 50031738724379) (lf 16107044965) (lf 50031738724379) (lf 50031738724379)) (lf 33539064487979) (lf 53332555800609) (lf 3318163)) (node (lf 53328528793617) (lf 1679561) (lf 129758144512202) (lf 119856431841296))) (node (node (node (lf 95118293082253) (lf 15435874339) (lf 95118293082253) (lf 95118293082253)) (lf 129205167055019) (lf 62128917192783) (lf 1711436585662906428)) (node (node (lf 1237015) (lf 13825065027) (lf 1237015) (lf 1237015)) (lf 4094107701) (lf 119311441764505) (lf 3506491)) (node (lf 120409073885339) (lf 68723570860061) (lf 128658163130530) (lf 3342697)) (node (lf 88521223381137) (lf 127008023109831) (lf 132507057627309) (lf 113259898847256)))) (node (node (node (node (lf 1105927) (lf 119857237147676) (lf 1105927) (lf 1105927)) (lf 368681) (lf 50033081294923) (lf 16175169768)) (node (node (lf 113811198713999) (lf 15436464230) (lf 113811198713999) (lf 113811198713999)) (lf 12684992653) (lf 119860996235410) (lf 3547567)) (node (node (lf 118209782145171) (lf 119861129461846) (lf 118209782145171) (lf 118209782145171)) (lf 12282388647) (lf 1558296054712647706) (lf 3162443)) (node (lf 846764701413228692) (lf 1581231) (lf 1044962122311188646) (lf 3375481))) (node (node (node (lf 1122313) (lf 113260301500446) (lf 1122313) (lf 1122313)) (lf 127005875314855) (lf 1679437) (lf 8389566549)) (node (node (lf 792713258540826760) (lf 131953610063926) (lf 792713258540826760) (lf 792713258540826760)) (lf 35737416572945) (lf 1761367) (lf 3473695)) (node (node (lf 6789122479188201341064) (lf 138553095848026) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 106115288719513) (lf 68725718605853) (lf 3424599)) (node (lf 10671579279) (lf 1441187618913386528) (lf 132506789159081) (lf 83572547584016))) (node (node (node (lf 9597722763) (lf 12483584058) (lf 9597722763) (lf 9597722763)) (lf 15637749927) (lf 5436465167) (lf 1693419987324829752)) (node (node (lf 12013723795) (lf 12885450816) (lf 12013723795) (lf 12013723795)) (lf 132504104607913) (lf 53332287348809) (lf 3162419)) (node (node (lf 50029859659787) (lf 16912449637) (lf 50029859659787) (lf 50029859659787)) (lf 1414162721943142426) (lf 1585320401323098144) (lf 3473761)) (node (lf 35736342732817) (lf 1876173) (lf 1941613) (lf 126453501706256))) (node (node (node (lf 918828891648401546) (lf 16107044899) (lf 918828891648401546) (lf 918828891648401546)) (lf 8633913990596238000266) (lf 62128917192777) (lf 139104597409980)) (node (node (lf 47832447000599) (lf 827459) (lf 47832447000599) (lf 47832447000599)) (lf 12685090997) (lf 136903762043081) (lf 3408193)) (node (lf 120409073868939) (lf 68723839311901) (lf 958565) (lf 3342701)) (node (lf 123708011454621) (lf 963883583378350214) (lf 925803) (lf 15369175064)))) (node (node (node (node (lf 4764852231) (lf 126454307012636) (lf 4764852231) (lf 4764852231)) (lf 1417385) (lf 120410416455883) (lf 16175136944)) (node (node (lf 113811198697607) (lf 16912859260) (lf 113811198697607) (lf 113811198697607)) (lf 97318524510375) (lf 6241853525) (lf 3457297)) (node (node (lf 7896026205551422750854) (lf 126458199326806) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 35737953558581) (lf 14698561738) (lf 3342667)) (node (lf 1302559) (lf 1532063) (lf 66528037642343) (lf 3473785))) (node (node (node (lf 110511187435657) (lf 10604027934) (lf 110511187435657) (lf 110511187435657)) (lf 8486322021408760414342) (lf 6241787981) (lf 139104933028021)) (node (node (lf 1204243) (lf 12482797626) (lf 1204243) (lf 1204243)) (lf 106114751783085) (lf 1540278906820018198) (lf 3195173)) (node (node (lf 7969822190145161576584) (lf 128657893703776) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 136902151184565) (lf 53332555702301) (lf 3359067)) (node (lf 18144022470681) (lf 869298094524989600) (lf 9150666052578913616040) (lf 10939924496))) (node (node (node (lf 11476787339) (lf 13825761358) (lf 11476787339) (lf 11476787339)) (lf 12416524425) (lf 12322785372643846045710) (lf 136905574121656)) (node (node (lf 7748434236364146507923) (lf 123158187999296) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3691421747) (lf 48934106505241) (lf 3408183)) (node (node (lf 85232590957988797898440714) (lf 136354877866086) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 1548349) (lf 15101264032) (lf 3162467)) (node (lf 53328528744465) (lf 47834058006599) (lf 139104396091627) (lf 138548129792016))) (node (node (node (lf 43432789811215) (lf 16912449571) (lf 43432789811215) (lf 43432789811215)) (lf 3020251149) (lf 1728595) (lf 139104597409980)) (node (node (lf 47830836371463) (lf 16643981379) (lf 47830836371463) (lf 47830836371463)) (lf 16443220149) (lf 123709622493337) (lf 3522881)) (node (lf 8043618172539877081226) (lf 139100906021021) (lf 2007269) (lf 3285391)) (node (lf 123708011454609) (lf 5436416071) (lf 876623) (lf 136349643374616))))) (node (node (node (node (node (lf 1138823) (lf 11678220316) (lf 1138823) (lf 1138823)) (lf 417827) (lf 99135754527527676485877768) (lf 7584194641)) (node (node (lf 96216999387275) (lf 1425475) (lf 96216999387275) (lf 96216999387275)) (lf 7315365933) (lf 6107586579) (lf 3293443)) (node (node (lf 118207768879251) (lf 13825253454) (lf 118207768879251) (lf 118207768879251)) (lf 11437233557518980268054) (lf 136903761928345) (lf 3260741)) (node (lf 86322065875085) (lf 139101174472861) (lf 6913024071) (lf 3391859))) (node (node (node (lf 13355786375) (lf 10603487262) (lf 13355786375) (lf 13355786375)) (lf 1876149) (lf 120410416439435) (lf 203417436569650)) (node (node (lf 44533509398537) (lf 117659958689846) (lf 44533509398537) (lf 44533509398537)) (lf 11745452199) (lf 14564368595) (lf 3244315)) (node (node (lf 84628054252200188107210760) (lf 123159932829786) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 66524279136297) (lf 120410617757850) (lf 3211601)) (node (lf 1288047087694594070) (lf 1581121) (lf 136905372803303) (lf 3375485))) (node (node (node (lf 2885787659) (lf 136350046027806) (lf 2885787659) (lf 2885787659)) (lf 3825606697) (lf 15906480331) (lf 1117027413064843444)) (node (node (lf 5570224147) (lf 12483076154) (lf 5570224147) (lf 5570224147)) (lf 106114751783057) (lf 118761685926086) (lf 3162407)) (node (node (lf 50029859676187) (lf 15436914790) (lf 50029859676187) (lf 50029859676187)) (lf 136901614182553) (lf 105181121531399715324264476) (lf 3539291)) (node (lf 35736342749209) (lf 630857) (lf 7181262891) (lf 9664225296))) (node (node (node (lf 42333143965709) (lf 15033172003) (lf 42333143965709) (lf 42333143965709)) (lf 58827831861259) (lf 113813011087502) (lf 68726792364093)) (node (node (lf 99516339658901) (lf 131954281152576) (lf 99516339658901) (lf 99516339658901)) (lf 3825639475) (lf 66526426767385) (lf 3391803)) (node (node (lf 120407060603027) (lf 136355548954736) (lf 120407060603027) (lf 120407060603027)) (lf 68723570860085) (lf 1859683) (lf 3211625)) (node (lf 88521357598865) (lf 127007486189767) (lf 130307900154029) (lf 102264782405656)))) (node (node (node (node (lf 1335435) (lf 10469531676) (lf 1335435) (lf 1335435)) (lf 1466531) (lf 15638012041) (lf 7583965233)) (node (node (lf 113809185431687) (lf 15033811040) (lf 113809185431687) (lf 113809185431687)) (lf 15906218155) (lf 120410819158163) (lf 3449251)) (node (node (lf 118207768879239) (lf 131955220676686) (lf 118207768879239) (lf 118207768879239)) (lf 1396146124410372118) (lf 9150593986187708924056) (lf 3211591)) (node (lf 103914386137229) (lf 9298023808194401697964) (lf 128108608413863) (lf 3277173))) (node (node (node (lf 11208417415) (lf 102265185058846) (lf 11208417415) (lf 11208417415)) (lf 56628540137479) (lf 1053955576194228362) (lf 8389599349)) (node (node (lf 97317584773261) (lf 15369420854) (lf 97317584773261) (lf 97317584773261)) (lf 1450033) (lf 14564368533) (lf 3359007)) (node (node (lf 101715094446217) (lf 128657491050586) (lf 101715094446217) (lf 101715094446217)) (lf 66524816023577) (lf 53332555816989) (lf 3342675)) (node (lf 88521357582479) (lf 11806208974138999439392) (lf 136904835915945) (lf 3506557))) (node (node (node (lf 2885902347) (lf 12214255651) (lf 2885902347) (lf 2885902347)) (lf 11879653543) (lf 1695823) (lf 1693419988130267224)) (node (node (lf 10403094675) (lf 131953878499386) (lf 10403094675) (lf 10403094675)) (lf 132504104607917) (lf 1777753) (lf 3326251)) (node (node (lf 32437673615379) (lf 16108003440) (lf 32437673615379) (lf 32437673615379)) (lf 1414163272303001642) (lf 53332555735073) (lf 3375457)) (node (lf 53330676293663) (lf 1745097) (lf 129758144512170) (lf 123154966773776))) (node (node (node (lf 112710479126669) (lf 15436374118) (lf 112710479126669) (lf 112710479126669)) (lf 129204361715851) (lf 53331750412305) (lf 1711436585126035516)) (node (node (lf 17044108140563) (lf 14362001475) (lf 17044108140563) (lf 17044108140563)) (lf 3825639445) (lf 123709622509769) (lf 3522875)) (node (lf 120407194820755) (lf 68723839311925) (lf 827491) (lf 3178861)) (node (lf 106113677893785) (lf 118211393151111) (lf 8855504637150434525356) (lf 117657945423896)))) (node (node (node (node (lf 1006706695) (lf 123155772080156) (lf 1006706695) (lf 1006706695)) (lf 10773348927599370633250) (lf 50033081278475) (lf 132506990739632)) (node (node (lf 113810124955787) (lf 15704899690) (lf 113810124955787) (lf 113810124955787)) (lf 15906349229) (lf 1744981) (lf 3383707)) (node (node (lf 118208171532423) (lf 123159664394326) (lf 118208171532423) (lf 118208171532423)) (lf 12282290327) (lf 1558296054712582170) (lf 3195211)) (node (lf 846764701413228684) (lf 1581215) (lf 127558852591782) (lf 3408249))) (node (node (node (lf 40134926082057) (lf 117658348077086) (lf 40134926082057) (lf 40134926082057)) (lf 127005875364007) (lf 5436448843) (lf 8389566517)) (node (node (lf 792721505079378060) (lf 136351656640566) (lf 792721505079378060) (lf 792721505079378060)) (lf 62126769446953) (lf 1540279456911474758) (lf 3490079)) (node (node (lf 7969714099905612644488) (lf 15033213024) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 136902151184567) (lf 68725987057749) (lf 3473751)) (node (lf 10671546511) (lf 1441187618644951072) (lf 136904835670185) (lf 85771570872336))) (node (node (node (lf 10403029131) (lf 12885426211) (lf 10403029131) (lf 10403029131)) (lf 12416589993) (lf 5302214727) (lf 136905641238745)) (node (node (lf 14161207443) (lf 113262583201856) (lf 14161207443) (lf 14161207443)) (lf 132503030800529) (lf 66526963769431) (lf 3309875)) (node (node (lf 50031738740763) (lf 16913309820) (lf 50031738740763) (lf 50031738740763)) (lf 12685107371) (lf 1585320401323032608) (lf 3490145)) (node (lf 53328528777233) (lf 1876181) (lf 68726792478765) (lf 128652524994576))) (node (node (node (lf 1171471) (lf 16107462768) (lf 1171471) (lf 1171471)) (lf 1417261) (lf 53331750363153) (lf 16980541628)) (node (node (lf 30238650327059) (lf 15435874371) (lf 30238650327059) (lf 30238650327059)) (lf 12416622741) (lf 119311441666201) (lf 3440961)) (node (lf 6862900449933387776138) (lf 106115557187741) (lf 1876195) (lf 3162479)) (node (lf 106113677861009) (lf 1035941177416278150) (lf 925799) (lf 126454038577176)))) (node (node (node (node (lf 2617434119) (lf 128653330300956) (lf 2617434119) (lf 2617434119)) (lf 1482921) (lf 129206509478091) (lf 132506990739632)) (node (node (lf 113811198828687) (lf 102266795671606) (lf 113811198828687) (lf 113811198828687)) (lf 11879702699) (lf 7852466261) (lf 3227925)) (node (node (lf 1253401) (lf 128657222615126) (lf 1253401) (lf 1253401)) (lf 66524279136309) (lf 120410617757850) (lf 3359055)) (node (lf 18144022454295) (lf 1499311) (lf 66527500755017) (lf 3506553))) (node (node (node (lf 110512261243017) (lf 15369224222) (lf 110512261243017) (lf 110512261243017)) (lf 1384489) (lf 7315529805) (lf 136905641074869)) (node (node (lf 1543675923) (lf 113262180548666) (lf 1543675923) (lf 1543675923)) (lf 97318524526737) (lf 119311441748167) (lf 3227941)) (node (node (lf 7969822190145161560200) (lf 131956428636256) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 136901614280857) (lf 68725987057693) (lf 3391835)) (node (lf 18144022470673) (lf 581699) (lf 1925227) (lf 11678122000))) (node (node (node (lf 13624270987) (lf 14362001443) (lf 13624270987) (lf 13624270987)) (lf 15637881001) (lf 113813078204559) (lf 136905573990584)) (node (node (lf 10182981059645553156114) (lf 12885729344) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 3959857203) (lf 66526426882073) (lf 3424567)) (node (node (lf 87421711769747) (lf 138553901154406) (lf 87421711769747) (lf 87421711769747)) (lf 35738222026805) (lf 15101264032) (lf 3195235)) (node (lf 53330676293657) (lf 43435608825863) (lf 132507057873101) (lf 85772107743256))) (node (node (node (lf 43432789794827) (lf 16912769148) (lf 43432789794827) (lf 43432789794827)) (lf 7315234859) (lf 5839167571) (lf 3162371)) (node (node (lf 47832447049751) (lf 16912449603) (lf 47832447049751) (lf 47832447049751)) (lf 16443154581) (lf 136903762026649) (lf 3547567)) (node (lf 1286173) (lf 106115557138589) (lf 1892455) (lf 3309935)) (node (lf 8265006124671624773776) (lf 5973286983) (lf 843855) (lf 138548666662936))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25b63df82b91109 0x25be2fb85f91215 0x25c644a85f71131 0x1bcc4b9c7b30d5d) (w 0x1bca4bbc1a712eb 0x55c0d349798f66 0x25f604a846292f7 0xedc37ec6950df9)) (q (w 0xedc34986fa92ff 0x1e6c3cc49818d6e 0x19444c2c6f71307 0x55c4624987876e) (w 0x262e27b83d89313 0x1e644c6c79b0ea5 0x263e32985590f33 0x232a4c8c1cf0ab1))) (q (q (w 0x1d3a4c9c92d02ae 0x1ecc3ca499592e6 0x26663d9874e932f 0x1ee24cdc7b30dc9) (w 0x1b6a4cec84508f2 0x109428e4997932e 0x268612a85bc933f 0x1ae24d1c02908c9)) (q (w 0xf6c23346b98d2a 0x269e07f897a934b 0xd8c41049a9839e 0x26b61ed84649357) (w 0x26be23c81dd0ab1 0x256a4d8c10f0995 0x6a24d9c5f50bf6 0x26de0e789b582ae)))) (q (q (q (w 0x26e60e781cb0f9d 0xc2236ac7a30da9 0x163c2dd49bb864a 0xd941d849bd8816) (w 0x72407881aa8763 0x27064cd86f2937f 0xd941d989c3869e 0x177430a49c5839e)) (q (w 0x2044212881e938f 0x1e4c34f49c9902a 0x1d243c987048d3f 0x164a4e5c5430796) (w 0x13e43304237846e 0xed44ba81aa939b 0x1ea43d58750939f 0xe5c1ca882a93a3))) (q (q (w 0x220404f88a493a7 0x275e34b87a693ab 0x1bec3abc7590ead 0x1c8a4edc55713b3) (w 0x1d6439247238f06 0x1a3e34786de8e4b 0x155a357c9d70d5d 0x1eac37a46df932a)) (q (w 0x277e1da89dd8f52 0x27860b3816b0025 0x1d3c4f1c7b30e79 0x279e34986ec93cb) (w 0x1ac4373c7ab0dcd 0x279e4f3874493d3 0x278642a89e11185 0x5a4432c8650025))))) (q (q (q (q (w 0x5a64f0816d02ca 0x4a4f0c9e30f4d 0x216400949eb90fe 0x21a6434801290b3) (w 0x1c2a42ac8550025 0x27b636283cb0d16 0x148a4f7c3ed08c1 0x13b44c549f1883a)) (q (w 0x27ce4ec83b49317 0x5e60bd800d02f1 0x5ee1ec886b0025 0xc32435c7b30db5) (w 0x261432949f5932e 0x27e643586f293ef 0x1a4c37049fb861a 0x15ec2be867293fb))) (q (q (w 0x28063cd873493ff 0x281625d8a038d66 0x1e54503c7b30e61 0x282e34786b29413) (w 0x4a506c0d30239 0xc94491485190a2 0xc3a507c8d9114e 0x135c45b4a1185c2)) (q (w 0x1d3a509c8ab114e 0x1eac3d44a15940e 0x1a4e34986b6942f 0x1cc235bc4f90cbd) (w 0xc944a0473192f2 0x8a24bcc8ab11ba 0xf2a430c91b10c2 0x21fc1144a198e02)))) (q (q (q (w 0x17e441a487f92ae 0x235a50dc84512af 0x287e4738a1d8bf2 0x1a2e10b868b0d89) (w 0xbbe1e582ef0e16 0x1852362c0d70a41 0x9b42e84a218bd2 0xd4437386dc84db)) (q (w 0xb841a84a23861e 0x1c7e3d9871e944b 0x1ccc513c7ab0e7d 0x1192515c5151453) (w 0x169c48e4a2d87ca 0x17a430d4a2f9242 0x22542d388989463 0x118402f80a09467))) (q (q (w 0x28140d54a3588ca 0x28e6415888b146f 0x210a51dc4270a39 0x20d251ec8450bea) (w 0x210a51fc8410bfe 0x2092520c8350bfa 0x2272521c36506c6 0x2592522c80706ea)) (q (w 0x6aa523c81f06ea 0x21340094a499302 0x24042ff891c9497 0x217642e8012949b) (w 0x13b4527c48d0991 0x93c12a861c94a3 0x17ec2fb896094a7 0x15e42be865c94ab)))))) (q (q (q (q (q (w 0x2966206861c94af 0x225a348c6910f01 0x15b23c0c8990bea 0x226a52dc0630ba2) (w 0x249a52ec88b09ae 0x297e40b89430a6a 0x298614682970ba1 0x1e22531c3f108c9)) (q (w 0x299637487898f36 0x1bcc3d9c7b30f09 0x19b2534c62714cf 0x1a343d48a6b8c5e) (w 0x1ea64ee83b28d1b 0x1eac36e4a6d8cda 0x275c3c24a6f8f0e 0x29c612f841093af))) (q (q (w 0x29ce08b81130025 0x1e5a2f8c57b0be1 0x27041a84a75942e 0x19fa53bc2e10766) (w 0x1435d8a798f46 0x166c3284a7b842e 0x29fe318865294fb 0x1e1a540c62f108d)) (q (w 0x1ecc3ca47878f56 0x2a16157861a9507 0x1e1634b87850c4d 0x2a1e4b1832511c9) (w 0x12540ca811091 0x119233fc6810cfe 0x18bc31446818062 0xc344cb86549513)))) (q (q (q (w 0x1a5c3728a249517 0xb8418546e58de6 0x2a3e34b86db151b 0xc943fe4a918de6) (w 0x27041a94a938646 0x22041928884952b 0x2a66191889e952f 0x1bba54dc2e106a9)) (q (w 0x15dc2b546958d2a 0x266c3d3456b8422 0x174a54ec3510ddf 0x19b254fc06100c6) (w 0xc941db4a9d953a 0x2a8e2ee85ce9543 0x19da552c62d0c4d 0x19ca553c62d06ba))) (q (q (w 0xc944184aa98bba 0x2ab6170862a9557 0xc2a557c4ad0c8d 0x18b433b4ab193f2) (w 0x2ad60b985209567 0x2ade33c82fd0ce5 0x185255cc4a90925 0x175430a4abb8b52)) (q (w 0x2afe157861c957b 0x1c52394c7a30e51 0x18bc48947158f46 0x26c04f8a4a9583) (w 0x2b0e21285268137 0x23a2562c96d1131 0xf9c2324ac78652 0x2b2e02d84629593))))) (q (q (q (q (w 0x1942566c36d1019 0xcc26649f593ea 0x27c2314acf805e 0x2b4e1f2846095a3) (w 0x185430d825b0b75 0x13a427783d895ab 0x2b661f784cc95af 0xf6256dc1e50ac1)) (q (w 0x10241ec4add8a02 0x198417c864895bf 0x137c3294ae18cb6 0x197c12f85b895c7) (w 0x1e9c3374ae58cb6 0x29e438046978d2e 0x2b82380c3cb000a 0x85a53cc65b0afa))) (q (q (w 0x12b433949ed93da 0x2ba6253851c95cf 0x2bae44083230fc5 0x1552576c40907e9) (w 0x11e42ac49f393e6 0x2bc64c589b095df 0x197a579c42508c1 0x19d257ac65b04be)) (q (w 0x280c25c435786ae 0x2be607981a695ef 0x6a257dc7ab0d61 0xd940e5835113d2) (w 0x105420b870095fb 0x2bfe27884c8882f 0x10ba580c2970ce5 0x2c0e290851d00c6)))) (q (q (q (w 0x2c161858a0b0355 0xeca583c3750765 0x1a5c39e4b0993ee 0x130c25946978a26) (w 0x169c30e44c3898a 0x12ec50a85588e7b 0x1cfe57d873e9617 0x2bee0ab851712f6)) (q (w 0x2c3628184fd07b1 0xabc587c59b0c39 0xedc589c6551623 0x13ec56e4b15865e) (w 0x2c5e4ca855895bb 0x2c6603e846f0352 0x281258dc145034d 0x2c7657c80f309b2))) (q (q (w 0x2c7e1ec848b0859 0x145a590c3ed0999 0xac51a4b238a5a 0x18c5654b2588ca) (w 0x14544f285549597 0x18943ac878a964f 0x1bc438e4b298e8a 0x2cae002841b0d12)) (q (w 0x107c596c5e30b99 0x155c1d6866e965f 0x2cc60dd83b2875b 0xc2c4fec9fd0e71) (w 0x2cd6505830a9667 0x26342aa4b37834e 0x280c0d547358e6a 0x2c5c0d3498d8972))))))) (q (q (q (q (q (q (w 0x3fc50281a6962f 0x2ce62358558940b 0x201a59dc1c90fc5 0x14bc44e8b3d86fa) (w 0x1c2c1e54b3f8a5a 0x2d0609c87e28e17 0x1b6a5a1c1110fc5 0x72418585551332)) (q (w 0x277433746db81e2 0xd940ef83b31333 0x22141b28882968b 0x1ce63ac8738968f) (w 0x1322371c6ff0dc5 0x11825a4c4c70062 0xb42304b4b87b6 0xe745a34b4d88c6))) (q (q (w 0x22125a3c82b13a6 0xdb41a84b4f86ca 0x2d4e0dd856096a3 0xfde5a483f7098d) (w 0x1efc5aac0931055 0x11845a683f896af 0x155c4ca81a896b3 0x2d6e1c98884932b)) (q (w 0x156a5aec4f115c9 0x27942ab4b5f89e2 0x2d860e7882a93cb 0x2d8e3df81cd1055) (w 0x12e25b2c0ff034d 0x9443304b679402 0xf2a5b4c5af0b26 0x2d5423147058e0a)))) (q (q (q (w 0x164c01983f496d7 0xfc42cc4b6d8b22 0x16444d0859896df 0x2dc62d3865a9343) (w 0x2a5c19481fb0fc5 0x2cec4154b739102 0x4c53981071677 0x274c442484d909a)) (q (w 0x2dd60f081cd14e7 0x107c5ac4b778f7e 0x14725bdc3d916f3 0x18b43344b7d8842) (w 0x2e060ab851696ff 0x131c26681110a1d 0x1c2638483ca9707 0x2d5a5c2ca970765))) (q (q (w 0x1f8a5abc1cf03c2 0x133c27284c9020e 0x51c59e8882970f 0xed44424b3d82ae) (w 0x221416c87be9713 0x1d125c5c1cf039a 0xe7441547458eb2 0x3fc1854b8d9106)) (q (w 0x7240ef8a72971f 0x2e165c288849723 0x173c2e680650859 0x2a5c1978b42885b) (w 0x26141d94b43910a 0x2e56339889c9727 0x3fc4404b978a5a 0x2e6e2cd86169733))))) (q (q (q (q (w 0x166c3274b9d855e 0x226c5b68a5d173f 0x2e8e1f684c69743 0x18525d2c6ef0cd9) (w 0x6f457c4ba78b4e 0x8ee105823a9753 0x191a321c57d0c85 0x15f432446478afa)) (q (w 0x15b6108856c8c93 0x9d2139c20d04e5 0x82c11e4275841a 0x26f62bc89bc847b) (w 0x17ba322c57d0c89 0x15e42dc45ef8af6 0x16f62bc85bc8b73 0x16ea2f9c57b0be5))) (q (q (w 0xe9c56245bb8af2 0x26e04b809a958b 0x9a2557c57d155d 0x15c42d24269840a) (w 0x10661e084188b4b 0x18e220dc3c10835 0x81c17146398aea 0xb8e2b985da840f)) (q (w 0x8c2244c3c30911 0xefc1f142318406 0x15a6104856887c7 0x2caa2edc10714a1) (w 0x84452d4a518782 0x105e1e0841694b7 0x12343c6870009 0x1a0c00246898d12)))) (q (q (q (w 0x1634280048d07 0x85a342c6bb042d 0x1afc10b46bb8d7a 0x1afe36082168d7b) (w 0xf2a10bc6c3042d 0x1c1c1e546c18e06 0x101e38984068797 0x1802361c77b0c01)) (q (w 0x1dfc30047038ef2 0x18063bb86008e0f 0x1a82354c7ab0d51 0x1e0c34e46a18f36) (w 0x101e3c184068d3b 0x1aaa351c7590d45 0x1bfc35246ab8eb2 0x1ab637f86ac8d4b))) (q (q (w 0x1c3237fc7a30eb9 0x1e8c363470d8f46 0x18063d186008d8f 0x1c5a389c7a50ebd) (w 0x1e9434147178f4a 0x1aee3d286ba8d07 0x1d82360c7a50d81 0x1e4c3b447598f26)) (q (w 0x163c980048ebb 0x1c1235ec7930d79 0x1df438d47058f26 0x1afe3be86be8e37) (w 0x1cb21e5c77d0795 0x1d34343472d8e9a 0x1c263a687088d0f 0x1b62367c6f10d9d)))))) (q (q (q (q (q (w 0x1bc434446d98de2 0x82e10580128d13 0x4a10dc21b0025 0x83400942118422) (w 0x83e1078012841b 0x4a10cc2190025 0x21bc00946f19052 0x1d7e43b80128e9b)) (q (w 0x4a3b0c8050025 0x21cc009476990f6 0x4e3de80128eef 0x8a2005c00b0451) (w 0x44114400f801e 0x15bc1e285688023 0x15a62bb856c8453 0x296a2b6c2551379))) (q (q (w 0x73458c477980c2 0x1df60e48b1c8ef7 0x134e26d84d30e11 0xa4c10e85bb0c39) (w 0x5345a845bb8be2 0x1e0e1b183b28eff 0xeda3c9c32f160d 0x16844f6479b865e)) (q (w 0x1bf41da459f8b3e 0x1e961d0882a8f47 0x12e23d5c73f0351 0x2d623dec6531412) (w 0x17a456a4805883a 0x21be51485189053 0x20aa439c3931101 0x17c21848778352)))) (q (q (q (w 0x26f6232846110f7 0x185430e82930be1 0x19dc14b85ee94b7 0x3f407c86888bdf) (w 0xdcc3454b198356 0x2cae1f88a4a963b 0x2d461b2832f0765 0xed25d5c4df1629)) (q (w 0x7cc2b04bad9332 0x19bc35781a8975f 0xedc4c286548d5f 0x1854157859b1763) (w 0x2c5254bb38c36 0x2be25dac00f0022 0x7d43f18807028e 0x2eb25dbc1bb03f6))) (q (q (w 0x185430e85d5055e 0x137c5b34bad8b4e 0xe4c5cc4b678d66 0x4645254b9993a6) (w 0x5b44414119822a 0x2c1c1d9880706ca 0x201c0b1882a960f 0xcbc58381d1038e)) (q (w 0x2eee20e84629773 0x2ef631289d70cd1 0x145428b8487082d 0x2f0637e83b2977f) (w 0x22225e1c9e10a29 0x3d43de4bc58bf2 0x2f1e2fd88968f7b 0x224c19e83431769))))) (q (q (q (q (w 0x2f2e39f85149793 0x20ac3f1814715f2 0x2f360dd81eb03f6 0xdb40a68bc30cd9) (w 0x1dfc31185149787 0x178430d4bcf8cda 0x2f4e1cc888297a3 0x3cc25c8731076d)) (q (w 0x1f8c41584df065e 0x7c40f2896d110a 0x2f560dd81f303ea 0x22025e2cbc51131) (w 0x6525ebc82b0742 0x51c33b88070962 0x12f25ecc141167a 0x2cda5edc46707b6))) (q (q (w 0x220c0788bdd85c2 0xe443f1888116e6 0x6ec0fd89d30726 0xdd44ef866c97bf) (w 0x17ca4efc62f0a6a 0x2f862e685d3051e 0xc6c5a1832f1681 0x1e4c3f14b41910a)) (q (w 0x25b43d881f90dfa 0x14d41ba89df0cda 0x1e4e0dd862f110a 0x120c5db80f316cd) (w 0x7ec3f181eb1056 0x2d9e07a84b893bf 0x2f5a5dbc2e11665 0x281c25c80f301ea)))) (q (q (q (w 0xca43de4bd78de6 0xd745eb83b28f7b 0x221444e832f0cee 0x201c0dd89df0f26) (w 0x158444c848317aa 0x13f4256888b0fc6 0xf642ad84cf09d2 0x18923c9c89b1126)) (q (w 0x7144c64bd58c5a 0x2f4a5ebc4df01e6 0x1ef4584888106ca 0x225a5e9c32f0c5e) (w 0x2f962ee8be38bfa 0x2f9e5e9889d0ce6 0x194a216c5dd0859 0x1e541d98be9954e))) (q (q (w 0x2fae39d8a070dfa 0x2fb617187090ee5 0x51c5ef4bef850e 0x7d40f588071056) (w 0x2fce03e81aa97e3 0x1aec5fac7670b49 0x2fe62c3862497ef 0x25c2184bfb896e)) (q (w 0x3cc23084651056 0x177425b84b907b6 0x2ecc5e9889d17d6 0x22141978be71112) (w 0x222c3f1848313be 0x133c27484fd095a 0x1e4c2b081bb0ab6 0x226c44983d90a22)))))))) (q (q (q (q (q (q (q (w 0x1e4e02f8a4a812f 0x12ec4d6c0771359 0x2ffe4cf878097fb 0x13245a480d31495) (w 0x147429080631803 0x10943c04c038916 0x2b2c5a68a4a980b 0x188c329451b8a36)) (q (w 0x22045b98c078616 0x20ac03e8bd696e7 0x2f5e0fd81eb0fc6 0x302644183991101) (w 0x15825ffcbff1789 0x2ee25efc14117be 0x2f7c442832f13ee 0x2c0c554889d0c5e))) (q (q (w 0x2dcc25c49f78a42 0x1a3c50089830726 0x20ac0798af90d66 0x2c525b9c1bb03d6) (w 0x1acc4b989830de6 0x26c5318a4a9773 0x2ee457c882b02de 0x2dcc44285fb112a)) (q (w 0x267c2b088970376 0x5040318bff13ee 0x222c28e85210fc6 0x13a425384fd095a) (w 0x25c446855b099e 0x25e44d889307b2 0x2f0a5b9c43b14a1 0xe1c0ca4bc38a6a)))) (q (q (q (w 0x5c40b78a4a97bf 0x2ffe50b866a82e3 0x2262605c4831115 0x13ec2ad4c0d8bf2) (w 0x25e04b889307b2 0x19dc2f282f51769 0x18ec57a865f0ce6 0x17bc3394c0f9126)) (q (w 0x50429045ef8c76 0x304e1c888829823 0x19ca60ac1410a45 0x10945f04c178c76) (w 0x30662d38b6c97c3 0x197a60dc47d0991 0x2f3a60ec31b0c5a 0x14525e7c535029a))) (q (q (w 0x2e5260fc1470a6a 0x1f8a5cac62d0c5e 0x7c4442896d0f36 0x19e24b6c1bb03ea) (w 0xbf43234c2185fa 0x25b60f9896c9847 0x144a612c7890e81 0x166c30a4c279652)) (q (w 0x30ae4c18c298c9e 0x14c43844c2d8e82 0xf7411485130ec6 0x1ecc25b862508ae) (w 0x15fc3278795140e 0x30b430a8ad50b36 0x18bc21a85bf0bbe 0x30b42894c2f8906))))) (q (q (q (q (w 0x19cc61186789863 0x30c62098c309847 0x27ca5dac8931769 0x2cfc33c4c3383b2) (w 0x30d62d58614967f 0xe2c5da85ff112a 0x308c33c88070c82 0x22245f2852f172e)) (q (w 0x114c2a94c37911e 0x289c5008751096e 0x285425b4c398e82 0x144c22884570aa6) (w 0x2f1461b8a159872 0x2224447888b0906 0xe2c61a8bb4986f 0x2aa461186790c82))) (q (q (w 0x17f444a88970bba 0x17e444c8c358bfe 0x2224447852f100e 0x30ee12685a49873) (w 0x2ed432a82fb1681 0xb64168859b0cea 0x18543df862d05ae 0x154c2378c2d0c36)) (q (w 0x1d0451389830ea2 0x220261ec5f91132 0x30fe1d0888305c2 0x19d459e882b06ae) (w 0x1ecc312862b0c5a 0x17442a985670e9e 0x145420984510b9a 0x31062fe88970a26)))) (q (q (q (w 0x310e2ee8c291135 0x3b44408b430615 0x20ac26483a113a6 0x18b43118675167a) (w 0x1d4c37189831886 0x11f42ee889b0eb6 0x132408687e29687 0xb64415888503be)) (q (w 0x11bc30d87bf1716 0x220a622c5530aaa 0x1744131835506ae 0x310c209862d0c46) (w 0x2d0c34a89830a2e 0x11f4622875b0ea6 0x225c2ee8c3d1882 0x30e42fc88990bfa))) (q (q (w 0x2274444888f186e 0x120c50a4b439136 0x2d0e5a1888c942b 0xe1c5a083b31109) (w 0x308c33c84b106ba 0x14bc403889b172e 0x8fc2d28650986f 0x1bdc5da8b411306)) (q (w 0x12c432083870716 0x308c5ca8679186e 0x226444b85dd1552 0x1d9c2ff85f90bfa) (w 0x153429786c1100e 0x297444388910a56 0x30de44d84e109c6 0x19e261cc10d0991)))))) (q (q (q (q (q (w 0x73c4038885070e 0xbfc33a4c3d8386 0xed41db835d1682 0xb641688bb5110a) (w 0x186c3df82af05ae 0x18525a0c55708de 0x104c2e68c438b16 0x2e543144c458a26)) (q (w 0xb8462287410f12 0xe841ce88811106 0x43461c84cb08fa 0x17744468c3d1056) (w 0x2cf659e8678821b 0x2cf428b84590351 0x22642fe88970bba 0x278c3ad86b90bf2))) (q (q (w 0x159c3154c458e9e 0x104c17085cd188f 0xe7428988811106 0x20ac61c847d0742) (w 0x1d3c4f187b3188a 0x22642fe88970bba 0x30e44154c498bf2 0x144c28b847d167a)) (q (w 0x155c379845113c6 0x17740868c491682 0x17f444a8899112e 0x222461b85ff0bf2) (w 0x13943f18a5d111a 0x22744478b431136 0x2cf65f2889c821b 0x2cf45a0cae71845)))) (q (q (q (w 0xb445da4b3d913a 0x2f1459e88889687 0x77c3f1410d821a 0x2f160ef83b2967b) (w 0x12525f2cb991109 0x30de26584c701ae 0xa1c1714c4b87d2 0x2efa626c6690cda)) (q (w 0xb8a5dfc1a90032 0x16a42c84c4f8ee2 0x166c55e4c5187d2 0x312a629c64f0cd2) (w 0x113c0864c4b879e 0x155a62ac5110a92 0x133c62a81bb1892 0x226c27287e314ba))) (q (q (w 0x1eac28b4c55913a 0x79c403882b028e 0x11bc3df810d03da 0x31542a8845108aa) (w 0x1f8c2888549089e 0x304a0f3c89b09ca 0x73c440888505c2 0x30e4264882b0222)) (q (w 0x304e312862708fa 0x20ac1ed81a108b9 0x144c23e8c39098e 0x1d8c38484151646) (w 0x221c4488c130452 0x1e9c3d987450e4a 0x10562ea86690343 0x186a0d0c62f0341))))) (q (q (q (q (w 0x304e5a387259716 0x18bc20a81a10cda 0x19b42ea8c128343 0x6843d784158cd2) (w 0x2e741db41a18c5e 0x220c1cc8a970ca2 0x25ea5cec88506ca 0x2e725dfc157177e)) (q (w 0x2d1c5df88830722 0x1754317884b1122 0x285c4c186690cda 0x1d4c37e86b913c6) (w 0x155c3ad874f0ea2 0x18bc2ff85fd0342 0x6ac07684c88343 0x20ac62687b10d72))) (q (q (w 0x8a4613847d1872 0x1c1438487710ec6 0x1544228845508d2 0x133c2fe88871122) (w 0x79c31781a10bfe 0x138c26785f91132 0x13943f18a5d09c2 0x44411d41a19136)) (q (w 0x20ac61e8c4883cf 0x17f444b85dd1872 0x2efc2768c22977f 0x1d3c4f18c4108fa) (w 0x6842fc88990bba 0x2efe44e85fd112e 0x311441581b10991 0x2274288844f021a)))) (q (q (q (w 0x2b9c55d850e8363 0x2efc3f18b910362 0x1d3c4f18c4108fa 0x22742ee81a10a92) (w 0x17f444b85f91132 0x4320d8c5ff112a 0x6c42a485550376 0x28544458511089e)) (q (w 0x1b045fa410d8342 0x193c3298481049a 0x1eb44f189830a26 0x120428941b18f4e) (w 0x17543b88c2d0e0a 0x11a40d88669189a 0x17f42ff845108d6 0xf1c62641b18c5e))) (q (q (w 0x1a2c3b687750b4a 0x194c143824d05da 0x260c334866d0c9e 0x154c3a88753142e) (w 0x43431781b10a1f 0x226c42588871122 0x17f42ff85f91132 0x30d4403410d8342)) (q (w 0x434296852f113a 0x1642086c5f91132 0xdcc10b41a187d2 0x1db61db88848363) (w 0x18723bac3f31361 0xfa42cb49b185b2 0x19cc3168c28977f 0xcb410b4bf59136))))))) (q (q (q (q (q (q (w 0xed41db82e506e2 0xb6416b8885176a 0xdc64258891055e 0x304e0e181d914e5) (w 0x68c41581630371 0xef45c58b468347 0x68a1d5c3ab110a 0x68e07681bb00ee)) (q (w 0x186c3df82d106e1 0x15621b8c46f0a9e 0x1d242a283711826 0x221c44887050e12) (w 0x166c148861686e3 0xd412e8407176a 0x12ec07681370272 0x6ec5c887e307ba))) (q (q (w 0x148201ac46b0ab2 0x156461e882b02c6 0xdc429e843d100e 0x1bf45038757006a) (w 0x1e843ca879d0f3e 0xbf425684b10952 0x19e43398c2317ea 0x222c44d889d0bba)) (q (w 0x194a01ac88d14ba 0x81a1b8c64f1876 0x22141b283b70606 0x101e17482af05b2) (w 0xc0c5cc8b4f040d 0x2c1c290430385d2 0x11f4242830317ca 0x114c2a784b70976)))) (q (q (q (w 0x1e7643988848607 0x20ac44181cf05c2 0x11f4290816302da 0xc0c439c6250ab2) (w 0x285c3ab86270cd6 0x1e7c37e8a070f66 0xdc43d087950f2e 0x1d9c3b186d70452)) (q (w 0x221c44886c10e12 0x201c317853b0c06 0xc0e2fe85d50a7e 0x2e840b685c90a49) (w 0x2e6444283651106 0x1d4c50b89830cd6 0x14962ea888b0ea2 0x58c41581cf17c9))) (q (q (w 0x222c29285590a42 0x12dc25d847d14ba 0xeaa292ca5d1116 0x194c1ae81bb0636) (w 0x1d4c3ca866b0ab2 0x1ccc5008a07142e 0xfec23583dd0a4a 0x222c22785d50606)) (q (w 0x201c44d862f14ba 0x225c44680350a7e 0x4342ff88950bfa 0xed420386268607) (w 0x1e843ca86fd0f66 0xb643278229110a 0xabc24287630dae 0x12ec38487bf0b36))))) (q (q (q (q (w 0x153c30a861b096e 0x2244229846b08de 0x18bc29d85fd110e 0x12ec0d1845c8757) (w 0x1d5c43986268347 0x8a43ca879f0f66 0x1c243b3876306e2 0x180c44388910d82)) (q (w 0x101e403862f0bfa 0x18bc4458b991739 0xed45f245259136 0x166c30b82af0a4a) (w 0x1d4c37e89830c9e 0x297444585590eb6 0x1c82292c89b0c5e 0x147420981a31856))) (q (q (w 0x12dc25d847d0a4a 0x222c1d5840707ba 0x226c317853b14ba 0x223401a853f100e) (w 0x4342ff85fd112e 0x1d9c1b841a38606 0x1e5461443ab8d82 0x18bc18181a3140e)) (q (w 0x225c52e889b006a 0x308a01ac10d0bfa 0x14dc44e81a38bba 0x17f444b8035092e) (w 0xc0e1c48bb4806b 0x101e38287490a89 0x122201ac0351819 0x32e31386250196)))) (q (q (q (w 0x18bc1d587950f66 0x8a2292ca190e52 0x149638485250ec6 0x10ac210898b1801) (w 0x1516449851d0a42 0x153e2ef84210b99 0x122c31283d90ace 0x2e443f1854508fa)) (q (w 0x1e7c3d987570ab2 0x165a36bc8930f2a 0x59c52583f3159e 0x1c8628e85210856) (w 0x5b4139828b0c31 0x10842e8852300c2 0x1c8424583d90bbe 0x11ac36b864f0b36))) (q (q (w 0x18bc403852507f6 0x2244449853f0a76 0x17f444b84b5110e 0x17fc44a85f91132) (w 0x12b46014061911a 0x14962ee8aa91846 0x149444e853700c1 0x17e42fe8899112e)) (q (w 0xd4086888d1136 0x12440b58a4a80c3 0x2cea30cc51d0a46 0x45e4268117021e) (w 0xf6452583e915e1 0x1b5e44984210856 0x124436b87750c31 0x225444b85451806)))))) (q (q (q (q (q (w 0x14fc40385ff0bfa 0x13943f184cf111a 0x226429288968a8b 0x186644e85f90bfa) (w 0x43444680350a8a 0x313201ac89b00c2 0xeac3b88797142e 0x1dc2030c62f0e0a)) (q (w 0x151662683710eba 0x1ccc5038a170f2a 0x11a4030847f096e 0x17f42ff845308d6) (w 0x17fc317850f0c5e 0x16ac5a140618bfa 0x11bc4e3861b0f7e 0x19043cf87570aa6))) (q (q (w 0x17745548bf51846 0x225444b8061113a 0x221c44885ff0bfa 0x222c44c889b1096) (w 0x2a5a030c0350bf2 0x18744d88b8b0f4a 0x260c2a2450f8b36 0x18bc3a88753142e)) (q (w 0x193c28786528a8b 0x1e5c50b84148a1f 0x1efc2a285550a1e 0x2264235846908de) (w 0xf24065450f8c5e 0x1bfc3b88229189a 0x85c34286bd0e5a 0x194c143824d05da)))) (q (q (q (w 0x260c33686690c9e 0x1d443a987b3142e 0x18bc28785530e9e 0x17f425a884b1122) (w 0x223444d86190bfe 0x43403080350bf2 0x9364e8855480c3 0xbb61d989d90aa9)) (q (w 0x220c1b682e11539 0x5040b58175100e 0x44421588810a4e 0x2e1c2648b491496) (w 0x18bc27287e3099e 0x31344eb80ca82eb 0x1d8c3b987290452 0x10421e4c7091432))) (q (q (w 0x165c088823b007e 0xfa42d48af10996 0x122c1e4843507b2 0x224444985bf02ea) (w 0x135c27184cf110e 0x13943f1888d09c2 0x2f8c2bf862f0c06 0x1c243b98c4c807f)) (q (w 0x5d62ff88948223 0x43452e8035007e 0x2f8a01ac89b00c2 0x22340308a5d0a4a) (w 0x303401a889d021a 0xfe3648230806b 0x1862cc840b0b25 0x132a086c3631865))))) (q (q (q (q (w 0x1b7c0d343c987e6 0x149620689c68a1f 0x151608781071495 0x186629180db0925) (w 0x1b5e1e9842116fa 0x133c28189f70fc5 0x7041da47218ab6 0xe4c1d088851056)) (q (w 0x7f45eb87be8e5b 0x140c3f18bd3110a 0x15842ad81bb099e 0xd4447888b1136) (w 0x133c617475d88fa 0x221c44888930ab6 0x223c04b888d1136 0x3cc25d47a5806a))) (q (q (w 0x222c36b87a4909b 0x2f8c01a888f012e 0x113c3ae87208f4b 0xf3401a888f1136) (w 0xca4197879c8e43 0xf3c32187208ebb 0x1f8a390c89d0f4a 0x133c281888517ce)) (q (w 0x15842ad81bb13be 0x120c01a888f1136 0x190c4458721111a 0x303444e87a5079e) (w 0x2bc14580728c87 0x186c2e68779030a 0x177c291844d0ba2 0x2b5c2ad40738842)))) (q (q (q (w 0x224c2b08073015f 0x225c2ef8bb280e7 0x13cc3f185fd065e 0x156c0dd84cf15ae) (w 0x223c32188930ac2 0x2214606889b006a 0x1c862778562830b 0x1de61e685a914b5)) (q (w 0x2f8a3cec0ed1835 0xd4447864300e6 0x285c4c18c5280e7 0x1cc5f8888c8c87) (w 0x223c0c2889b0ac2 0x8a43124073806a 0x1ce0398c0c830b 0x308c2f185e90f01))) (q (q (w 0x308a3d2c3d300e6 0x1e9404b48738bd2 0x148a3d2c035111e 0x124c00680db085e) (w 0x14945f1442f9606 0xd444780730ab6 0x145201ac7a5181a 0x13d41ec40738f3a)) (q (w 0x1e96316865c8f3b 0x1b2e35e86cb04d1 0x30344efc5dd174d 0x2a760ba89f7806a) (w 0xe840198a530475 0x2b3e2d385910b26 0x2c1e2ab89d10cdd 0x30fa59dc0330475))))))))) (q (q (q (q (q (q (q (q (w 0x2cec2c84b43873a 0x13d42654b3b8b26 0x133c32f4b4787d2 0x2e2e0898a4a969f) (w 0x2b825cecb490992 0x292c248848f15da 0x224c2c885930066 0x2dc42548ae09743)) (q (w 0x172430a4bd38b4e 0x148c2158ba117af 0x2cea5d0c5a70a42 0x164c5b486610622) (w 0x147421083d897cf 0x2bb420484bf09d6 0x16442c9803317ce 0x2f4c5eb851c95db))) (q (q (w 0x2f4e44985a715da 0x124a5f8c5df0c29 0x147406d84a70f3a 0x2bb45e98bf117ae) (w 0x225444c85a71742 0x113c44985ff0bf2 0xd144424493806a 0x2bb62ef85cc8f3b)) (q (w 0x2e8627a84eb07b1 0x1642249c4931119 0x16b40d04bd38b5a 0x14dc26885528343) (w 0x16442048b6c97af 0x141c27f83d896db 0x11f46088b6497eb 0xf3c2d88ae09807)))) (q (q (q (w 0x19b460e83b29837 0x95c5da4c1d86ca 0x185c31e86610522 0x177455485a70cf2) (w 0x186630c851c9853 0x30ae2f28a610cf1 0x124a616c3450cc1 0xd941d94493953a)) (q (w 0x30ce0b38520985f 0x2f9a61ac3650769 0xccc32e4c398b4e 0x124c5f143338c7a) (w 0x2cb62108b2c8927 0x18f41bdc37b0ced 0x7240798b0a9877 0x310612b861c987f))) (q (q (w 0x311630a85e1176a 0x2dc457086610c7e 0x17e444a88990b4e 0x312601a88930bfe) (w 0x19e2039c073034d 0x31562f28c538716 0xc0a5eac22917a9 0x3122181c67715ea)) (q (w 0x95c33049f793ee 0x95e2ee85b30c2e 0x2ed2624c59b138d 0x2cf44424c578c7a) (w 0x27de4fb8174967b 0x31661e783d3012d 0x28ce2ff85f91465 0x16e62dc821f0c91))))) (q (q (q (q (w 0x2ed2519ca330069 0x2f8a62dc3890716 0x2fc444b49f793ee 0x17e444c85a70bfa) (w 0x285444588931742 0xd4249852d099e 0xd944f9449393ee 0x317e0ab882a98bb)) (q (w 0x14bc4038c5b0ced 0x14bc62a880698c3 0x124c54e889c98c7 0x1552249c88f17c6) (w 0x124c0ba4a9d9722 0x2b745f88c0c82eb 0x27dc01a81751126 0x155201acbe31466))) (q (q (w 0x2da459d41758e4a 0x1c961b28bac8927 0x201c1c281d91109 0x27de17a8c5b176a) (w 0x1472519c0f1034d 0x77c2ac4be3888e 0xcdc3f1888509b2 0x2af43344c0d8672)) (q (w 0x2cf255ec52d0f4e 0x2cf65da8bc9067e 0x296a632c5eb0ce9 0x104c5a54c45988a) (w 0x31a602e827298cf 0x27bc2b58aed12e1 0xdb45e74c6b883e 0x224c6358ba0979f)))) (q (q (q (w 0x1b02636c0351112 0xf8c334870f0c6a 0xff42fb860708e2 0x12dc633851298df) (w 0x9ca633ca0713c6 0x22142f3805d0722 0x162c5ab85cd0ba6 0x107c5ac846108c6)) (q (w 0x2e443f184ff07b2 0x224c633874f0aaa 0x120c444840d099e 0x31c601a8c6d1116) (w 0x31ce5f083d30c31 0x2d6423085a70b16 0x22346368c75884a 0x103401a888918e2))) (q (q (w 0x1e042d3889498e3 0x31c463bc8970bf6 0x177c1ec4c71911e 0x226428384ff0c2a) (w 0x224c0ee84790fc6 0x19a41a287a498f3 0x22645ab8607110a 0xf6420f8bf108c6)) (q (w 0x2e443f1850709fe 0x1d3c3d385550aa6 0x2224267889318ce 0xd4636888b0906) (w 0x5040da88768f4b 0x281c25b847d0a4e 0x15543ad874f0d72 0x13fc30c4c7b80ee)))))) (q (q (q (q (q (w 0xf6c63d8b910fc6 0xd4444846108c6 0x31b463ec88b099e 0x22243d2888d084a) (w 0xfb42c847a5806a 0x9442f68b3c98db 0x18b432e861514b6 0x281c3a98abd0aaa)) (q (w 0x227424184b71402 0x296c2238c7c8bdb 0xf6c2f6888d0c2a 0x31b444584cf0b26) (w 0x15a42c880351112 0x1e0444b85fb112a 0x223c638889d0f4a 0x11842048b588bdb))) (q (q (w 0x31c6253899e8f4b 0xd44448c6b18ed 0x222263fc8931742 0x1e02640c03518d6) (w 0x2e8463f8c811442 0x31a2510c5ed1126 0x17442318a6106ae 0xf642f1841f0cea)) (q (w 0x15545c887e309fe 0x133c4498c670e9e 0x2986206865718ee 0x178c20f8c3d16d5) (w 0x1f8c28384ff07b2 0x224c63c87bf1722 0x1f8c2f48bf496d7 0x2dac3c08b910c2a)))) (q (q (q (w 0x319c3a785550aa6 0x120c53084cf1126 0xd44448a211116 0x21da2f6c5ed111e) (w 0x1ae423280770136 0x124425f85550eb6 0x1f8c28e81411722 0x2e8427c841d13e2)) (q (w 0x133c01a88891126 0x22242128c7c897f 0x107430c4a21806a 0x141c27f83d914c3) (w 0xf6c426882a8a0f 0x17ec44a8591159e 0x225c2b48c770f02 0x1d3c503888b1442))) (q (q (w 0x1f8c2678b910aaa 0x17b444684bf0a0e 0x223c01a88891126 0x1c441e383e2897f) (w 0x144061868914a2 0x12dc28985150042 0x5c443b43c78972 0x12dc23e85270282)) (q (w 0x118c5a683db00ee 0x44c52745ed88c2 0xf644da882b0136 0x118423183e500ee) (w 0x2e7441547119126 0x2c8c289815708fa 0x278c38884130852 0x15543ad874f0d72))))) (q (q (q (q (w 0x9ca43bc0351112 0x17341c8805d051e 0x2d5c2b588850ba6 0x292a510c46313de) (w 0x1f8c1388a4f8bb6 0x15ac1ec89bf0ba6 0x2d344f783e500ee 0x9c6449846108c6)) (q (w 0x8b4117837314f5 0x1b6c18683b305ba 0x3b42a287e315d6 0x11f45d184c9112a) (w 0x9c420984290a26 0x2214039815502a2 0xe741c888811056 0x1ae437189e30732))) (q (q (w 0x1d6c3a788830dfa 0x221c448855510ee 0x1b6e01a88891096 0xf941f78a4f07b1) (w 0x1f8c21485450996 0x31ac36d8b911442 0xd4444889318ee 0x293e5c5882a90ef)) (q (w 0x188c20d805306a9 0x10dc50c81110e2a 0x2dae0ab8afb0a2a 0x2dac41581130135) (w 0x2224443889101da 0x26c62f4b6b806a 0x132423e848d0a2a 0x1d3c2ab840116d6)))) (q (q (q (w 0x25cc3738a27142e 0x125c23187110d62 0x222423083e507b2 0x197a388c893006a) (w 0xb3c5e48bb50c7e 0xaec35d86d096d7 0xc341b9822d0da3 0x1acc50b868f0cde)) (q (w 0x9c40518a490d62 0x22143f1832301e2 0xb94440882b0142 0xe641ce83910bb6) (w 0xa3c4418a4b176a 0x16cc388805d0baa 0xf642fb85d30b9a 0x1dc44a856b12e2))) (q (q (w 0x2d344f78a2107ca 0x2244449846108c6 0x31ac2df88771096 0x28601a888918ee) (w 0x6dc2a281190235 0x132c232848d0052 0x2e8c62583ed07b2 0x6c453641199126)) (q (w 0x8b416e86230d0e 0xc2c28981550036 0x278c03989bf061a 0x186a039c97310d6) (w 0xd74157835b0b96 0x1cc37983b3076e 0x1f8c57580bd01aa 0x300407685450236))))))) (q (q (q (q (q (q (w 0x221c44884c91692 0x222421484131096 0x20ac1cc8881006a 0x1ce1c88885073a) (w 0x6c61f789a30995 0x45c57d80731105 0x132407681131056 0xf640d88a4b091a)) (q (w 0x46444a89711836 0x31ac05084130852 0xd4444889318ee 0x25c2039c89d0a22) (w 0x12a41e98ba3188a 0x196c3308ae10c7e 0xd4444889300e6 0x28631d8ae480e7))) (q (q (w 0x17342f185dd07b2 0x11844f783e50ad6 0x9c660783d8836f 0x9ca050c3cf0141) (w 0xf64145863b06ae 0x177430d85b10b9e 0x4642b58971138e 0x224c63581b70852)) (q (w 0x17ec63688948233 0x6de44b856918ee 0xd444480730232 0x22423340738a22) (w 0x23c0448a4a8233 0x12fc039888e8e23 0x286438a841a80e7 0x67c5ab8a728e2b)))) (q (q (q (w 0x118423183db097a 0x18ac1758638833f 0x40453d42eb8c4a 0x22043088277056e) (w 0xce444c8bb5110a 0x2dc42cd833f068a 0x18dc32d865f15ea 0x12f433480c30c5a)) (q (w 0x1c541ed843b086e 0x104c02887e308c2 0x145426a84d109b2 0x319c3488a170a26) (w 0x1d543a88a0713c6 0x212c44388910e9e 0x12f23aac4831112 0x118c1ed8b5717ca))) (q (q (w 0x73c5c6487788c2 0xd14440888505c2 0x18ac316865f181a 0x1e7432f49a38c4a) (w 0x19a4308862d075a 0x166c2d388990bb2 0x17645bf865a875b 0x1c4c38483ad0e06)) (q (w 0x1e9c4d182290ec6 0x1d044f186910f12 0x15fc44388910e86 0x1f8c26a855717ae) (w 0x30b22ecc55309b2 0x22143488a17075a 0x1c545ab87370e66 0x104c0288463033e))))) (q (q (q (q (w 0x1f8c2ec85130a2a 0x155c2a984d509b2 0x2224443889117ae 0x2a720cfc7550906) (w 0x18d45de43ad89b2 0x8a430384750e0a 0x1c6438b87590e06 0x145421b80510836)) (q (w 0x176644388910a26 0x197c18d83450ed9 0x181c30786690c5a 0x2dc43898bd48c23) (w 0x1a462bf88990e06 0x12dc25c802118dd 0x1e9c34886110aa2 0x278c37e8a010f12))) (q (q (w 0x1f8c2ec87470e82 0x22443aa819f075a 0x16fc2418035110e 0x10d4138419f8afe) (w 0x144230871507ce 0x135426880518826 0x278c63385130a2a 0x222444388911126)) (q (w 0x14428a42718b7e 0x221c44888930a26 0x19d2028c5bf1112 0x197c59e89f70bca) (w 0x16b420f83d90c76 0x159c5b48be710ee 0x1d0450087891346 0x135426887e300a2)))) (q (q (q (w 0x224c2ab85531722 0x120c138874f1112 0x20ac2f18c3c875b 0x15541f3809307b2) (w 0x125c268846108c6 0x224c28980510826 0x8a417540519112 0xf2c384878f0ec6)) (q (w 0x11945ab88848bb3 0x12dc25c83db1732 0x1e242ec84d10aaa 0x1efc02887411402) (w 0xeb4238847508f2 0x30a444c82710e9e 0x221c448819f113a 0x120c32580351112))) (q (q (w 0x1cc445857f0b7e 0x2cf2028c88f097e 0x197c57a8b6b17a2 0x309c5ab862d110a) (w 0x12dc1ed858708ca 0x1d443a08a010aaa 0x67e2418513144e 0xedc1b982b50d15)) (q (w 0xc6c1a288850766 0x18dc393865f08f6 0x44438586c10c5a 0x9c642588871122) (w 0x2ed42f082d10c35 0x18b432f8af5067e 0x11cc21f87bf0cd2 0x16fc01a855704e2)))))) (q (q (q (q (q (w 0x3034184888084e3 0x18b4310865f0636 0x15444d18589082a 0x135426c87e304e2) (w 0x1e243a887a7033e 0x278c24b86fd0dc6 0xf643a38741144e 0x2d64209841f0a26)) (q (w 0x2224449889d1836 0x17dc4b88483006a 0xd5a0cfc88b112a 0x10a45da82730c7a) (w 0x173c2e6861b0516 0x22240cf85dd04ae 0x1444b8856b006a 0x14644784bf00e6))) (q (q (w 0x13640ef8735096d 0xce419b87e3110a 0x22542c8849307b6 0x15a463b85fb0cc2) (w 0x222c2418051112e 0x14625f888f00e6 0x1ce01a8af31111 0x222444583ed036e)) (q (w 0x303c30c419f806a 0x2b84254899e84e3 0xf9c1388c750cb6 0x9c6212889308c2) (w 0x269219bc4d916cd 0x8ea1abc4bd00ee 0x9c444443118622 0x22340cf84b5006a)))) (q (q (q (w 0x124a0cfc4bf00a2 0x1c42138c6610672 0x118c30c851d091e 0xeb62f783d88673) (w 0xeb420ac3d314c1 0x15a45f385ad0b4e 0x15a463b8be688f7 0x149a0cfc4bf033e)) (q (w 0x292c139849106b2 0xd660d8846300ba 0x10942e685d3051e 0xd4444888b036e) (w 0xf3c30c41b7911a 0xf62249c42516b2 0x124c5e34551982e 0x22542b581b7096a))) (q (q (w 0x2224028888d033e 0x1192028c4bf006a 0xfb44f781b10f26 0x6de2128c72833f) (w 0xfe401880270275 0xc63c782ea804f 0x3b401481ab149d 0x278c289847d099a)) (q (w 0x15543ad874f0d72 0x1dc4c587e31722 0x1194209841f0852 0x222444983ed13de) (w 0x6b2249c4cf006a 0x1cec5cc86b917b2 0x12dc28488851056 0x102403b8b570126))))) (q (q (q (q (w 0x223c230846307b6 0x12fe0dd888b099e 0x12e425b802107c5 0x144c3a08a010bdf) (w 0x1c3c25f86118826 0x18bc318889d0d82 0x11c430587bf0c9e 0x15542a9847908ea)) (q (w 0x120c633874f0f2a 0x224426784931116 0x14444d888f110e 0x12fe2bf80351112) (w 0xfb40cf80d70995 0x55c0d6419f9746 0x2e641c886b91106 0x12dc442882b0e76))) (q (q (w 0xf6c03b8b570126 0x1844310c46108c6 0x193c31886c10e1e 0x11d4238860b0f7e) (w 0x1e542aa855308f2 0x29742418c670e9e 0x224425f819f1116 0x14444d888f110e)) (q (w 0x12fe2bf80351112 0x18bc32786050cd1 0xf642f18c228c23 0xf1e24183c68c6f) (w 0x12fe44c84bf1119 0x25c2348c1170995 0x10ec62644bf897e 0x309c3c487ad0cd2)))) (q (q (q (w 0x1dbc38982290c4a 0x227431786010e06 0x30dc23e84a91552 0x15fc1f684931746) (w 0x223401a88890b7e 0x2e7c55e44938c06 0x1d4432187528c03 0x2e4438bc5550c87)) (q (w 0x224c635898b0fc6 0x2b5238cc62f099e 0x1c6444e85dd0a4a 0xd4444889b1126) (w 0xf3c1f28c368e4f 0x17602e84628e6f 0x1b6a3a1c4290ba6 0x12342648b87022e))) (q (q (w 0xf6444e87431496 0x6c456a85df0bba 0xd4444889b1126 0x1c9c39b87270ad6) (w 0xd4444889b0926 0x1e543004117911a 0x281c3d98bfa8927 0x1806241862f0926)) (q (w 0x1c0c3d987130309 0x180c31786010926 0xe8454b41858906 0x5d432a882b13a6) (w 0x271c3a787950b36 0x61444e85dd18ce 0x45c4458a5d0906 0x226c447888d097e)))))))) (q (q (q (q (q (q (q (w 0xd444485bf00a2 0x22241f68072822f 0x5d64b88073806a 0x31ec5ba83390f7d) (w 0x2224230846307b6 0x18420c2c88b006a 0x1d443a98a171306 0x29740c244bf8aa6)) (q (w 0x184601a8889084a 0x45c0ba888f00a2 0x1b6e21289ee82eb 0x2274212871906b1) (w 0x17342e985e10bba 0x226c44780730ad6 0x222408b842500a2 0x45c3088175006a))) (q (q (w 0x1f8a039c051111e 0x133c27284cb0a8a 0x195430683b6822f 0xd6620f8aec82eb) (w 0x148c28dc0db0a35 0x30c22a2c425133e 0x111c5c1847d172a 0x2684218823b07a6)) (q (w 0x133c206805f0056 0x224c0cf89ef08ca 0x166412a80511136 0x1cc2b48c6d07da) (w 0x184644680351112 0x132c3f1800703cd 0x45e26784e5022e 0x8ec24581151641)))) (q (q (q (w 0x109c01583d91496 0x27bc232840d083a 0x9541f68893033e 0x31b42cc8611022b) (w 0x2224039856907da 0x10d436041e7806a 0x1c3c32784310c62 0x11941f1859b00be)) (q (w 0xf6c1fe80210b22 0x1d0450084b70972 0x1e542bf84130a26 0x2dda308c48318ce) (w 0x15542a986110c42 0x221c4488c670e9e 0x223424180351112 0x15a444581850c23))) (q (q (w 0x2d5c5ad823a830b 0x164423282550056 0x39406e46218b32 0x2c540d487e30282) (w 0x1ae44c188851056 0xc541c983a10dfa 0x1d6c3a9848f062e 0x15541ec8a4b0476)) (q (w 0x9542d480770056 0x16642c884650c42 0x37601a88891126 0xb7c141804514f5) (w 0xd440c183b3048e 0x3f44428363021a 0x1a540d381a91732 0x1d6c37e86b90d5a))))) (q (q (q (q (w 0x220c41581c30aaa 0x59c0b9816f100e 0x2f424785210282 0xfc41f38a4b07b2) (w 0x1074213878101ba 0x221c4488893030a 0x184401a88891096 0x79c52e85691116)) (q (w 0x1cc028889b111e 0x3763cc855480a3 0x1074213898b0d21 0x2e443f1889308c2) (w 0x6162fd889481cb 0x1b0438741e7912e 0x1cc02881e685bf 0xe141c08bb480a3))) (q (q (w 0xc56317864280e7 0xc5e15982b70d15 0x182c3348a750c9d 0x12fe31784bf0c0e) (w 0x19da308c0ff0355 0x120c6334691870e 0x1c662e2862a8d5b 0x104c231472788fa)) (q (w 0xe745b088848eab 0x10a4231476d8722 0x1e763888a4b0f27 0x27bc43bc4470c29) (w 0x40c3f149a38b4e 0x27de20f8460934b 0xf62510c3cd16f1 0x293e2ee852515ce)))) (q (q (q (w 0x11924bfc97f0eb5 0x21ee1f689ef10f6 0x14261e683d30a11 0x296a2ddc4470b75) (w 0x16ec56a487790ee 0x2e645fe81aa8b77 0x1cfc0d649d393a6 0x2e12539c1570a2e)) (q (w 0xf1a1bcc35d06f2 0x15543a78a0713c6 0x2a5e2d38c6c94eb 0x31b42cc85ab022d) (w 0x2eec52d411787da 0x2a7625a8a3900ee 0x14429685451119 0x2af601a8889111e))) (q (q (w 0x2cf644e8aed8f02 0x1e025adc3f108cd 0x15144444b618a8a 0x4542cc4b67806a) (w 0x6141f6811598da 0x223c028852d111a 0x22244458897113a 0x45c44d4b6b806a)) (q (w 0x141c3f14117952e 0x2f9c1ed8a9d01e6 0x67444985a70b22 0xeaa283c4b50ad2) (w 0x15641d5c64f0806 0x148254ec74f0f2a 0x6a45258141091e 0x16a403b802b07b2)))))) (q (q (q (q (q (w 0x224c2c884650b32 0x292c23e8c3296f3 0x2de41ed83f1096e 0x201c2f68427083a) (w 0x2224296888d0a7e 0x2a745038973006a 0x14ec301857f0c5e 0x221c44780510a6e)) (q (w 0x2234283889b1122 0x222444780510a5a 0x2af42b48b6b006a 0x225c0c28b3d113a) (w 0x612283c89d157a 0x141c2678a5d1872 0x225c2b48b6b096a 0x22744478b3d157a))) (q (q (w 0xf6404d8a2c8a0f 0x1484449848b0922 0x20ac0b18523083a 0x222429f88070a0e) (w 0x2274296888d006a 0x18a22f6c88f00a2 0x18bc54e87b31686 0x22442bf8acf1136)) (q (w 0x1e043018569110e 0x148c212852108fa 0xd4444888d02c6 0x14fc40385071056) (w 0x14429685370a76 0x2f1a516c88f113a 0x201c0b18523084a 0x144296888d0a7e)))) (q (q (q (w 0x2af601a8889111e 0x28b452e8acf0f01 0x15a42f68abd112a 0x20ac0b18523084a) (w 0x223429f88070a0e 0x223c028889d0a5a 0x1252283c0351112 0xa459085ed894e)) (q (w 0x67c232805f1496 0x2224516c3ed13de 0x26fc6044abd806a 0x17246114acf936a) (w 0x129c1ec840d18da 0x2b3c41581131642 0x262c03b8ba10fc6 0x27bc0cf8465083e))) (q (q (w 0xfb4283888f1126 0x2e8a089c0351112 0x2cf61f684cb01ae 0x1d6c35c81131579) (w 0x1952089c88d1116 0x1acc4c1860b0eba 0x262c44d87e3159e 0x107c03b882b1742)) (q (w 0x27bc0cf84650126 0x44c2ac8aef0f7e 0x222c1f688991126 0x223c44680351112) (w 0x93c2cb41138f02 0x19e462d85ab0c2e 0x3445c1475d8bba 0xac1e981990476))))) (q (q (q (q (w 0x119443d8a2d0892 0x16442cc825513de 0x95462d83ed0ad2 0x16642c88a9718a2) (w 0x141c089875d0ad2 0x144446852f100e 0xd444483ed111e 0x34c59041139116)) (q (w 0x44c516875d81b6 0x44e01a88891116 0x17342e7842904e5 0x21ee2ee8c63167e) (w 0x15ac4b88a2d978e 0x223c4468113112a 0xd444480510a0e 0x67e267819e8227))) (q (q (w 0x15ac54bc87b12e1 0x223c446819f157b 0x67e01a888900a2 0xbc11d83130cbd) (w 0x132c25489a104aa 0x16642c88117186e 0x224c1f68ba31896 0x225c2b48185099e)) (q (w 0x22244458113033e 0x44e4478507006a 0x45e2d7865718c1 0x18945758bc10f19) (w 0xe1c3168235110a 0x19e45cb835d18b6 0x16442cb85670b92 0x201c4498bf5022e)))) (q (q (q (w 0x94c2cb41178a5e 0x18f42d68411176a 0x45c607830307b2 0x14bc403889318c6) (w 0x164420689a0822f 0x18b43ca864e833f 0x9542f78c61140e 0x16642c8870d0b36)) (q (w 0x308c1fd85c91432 0x221c44888930c6e 0x15fc24185290a56 0x183432742359136) (w 0x1e1c37e8797076a 0xe1c31288850f1a 0x172433c8b9506ba 0x8d41e789a10ace))) (q (q (w 0x14429788071126 0x22340898483111e 0x226c44c8507006a 0x2224230841f022e) (w 0x22340898483006a 0x45e44780510a0e 0x8d650c870d0bdd 0x94e1ae83871711)) (q (w 0x1764327862d0cee 0x156423a860b0c1e 0x1bf43c387530f2a 0x1cec3998a01140e) (w 0x224408b83db096e 0x14a42958663110e 0x223c028852f100e 0x16fc44681130906))))))) (q (q (q (q (w 0x45e44c857f0a0e 0x94a181c7390f15 0x1e3430b86fd055e 0x18b462d86250b56) (w 0x177455485670cf2 0x14bc403811710f6 0x44c241888f00a2 0x141c01a8889111a)) (q (w 0x141c01a8889157a 0x45e446888f00a2 0xa4c5da83330475 0xfc430e8615049e) (w 0xc4e2d385910b26 0x2afa199c3d310e5 0x19dc63082530b56 0x281c37e8a9d0c5a))) (q (q (w 0x26f41ed84b70e76 0x201c44388910666 0xc4c44d86030a5e 0x14ac294857f0f02) (w 0x120c08b856900a2 0x223c2838113111a 0x225c0c280351112 0xd1c3304117822e)) (q (w 0x31821fdc5af04a7 0x1e02208cc6318ae 0x10442b482710b4e 0x9c6447805107f6) (w 0x141c01a8a971111 0x15ac5e38051111e 0x13643f18271112a 0x12d408b84cf14ba)))) (w 0x141c447888d0226 0x2d9c2b481148227 0xd4444811307da 0x22b)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14647012050793696149510),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,657604719695413264),(19,569517707961641409315949715604),(24,120906233110589793607778386),(26,1425487),(31,1819510327235371014),(40,15033811036),(46,113813010866315),(48,127008761258150),(57,1139516821281816744),(75,123708749971630),(77,113810124980367),(80,76473745650164372365574357),(87,125359426822348),(101,111838108835818465202454612),(110,1697910392007360544),(114,66196621656206628616937505),(134,29319845722916825340444701),(136,517249969260297448407461202620828462153794),(137,123159933468704),(138,1040454673654726688),(140,932356186828841099),(180,707150362641645626),(184,986383986577334406),(186,931027628072796158036596424736),(188,981886983952629915),(189,7822338331537795268742),(194,15436464235),(207,74962256293719262833090758),(208,1121523315976626377),(209,1139547061341741268),(216,118761685901447),(219,76171182131347190535864527),(243,15705358510),(259,11289668611578937106450),(261,91819019944070),(262,94018043199622),(263,98416089710726),(264,124804368777350),(267,14905419600110310195234),(268,95117554827398),(269,99515601338502),(276,194620672491619),(280,1324114368224616454),(282,465523227633248939804593254790408115388482),(283,1044962122311065775),(285,819750800968704134),(286,1035927981128999046),(294,1715924790516842528),(297,1121523865060974745),(299,9335174030111171870889),(308,1342130966025822218),(310,1062978718233223343),(313,837765199746654346),(314,1053944578930204810),(367,12064621030353373036610),(369,13429734148749316948012),(373,112443752373287389384835154),(374,29319845722916825407619104),(375,16617053857906804222971012032785301525),(385,3039575),(392,833261599850815622),(393,76473745654668521614467246),(394,13024486752276737392728),(395,123616834470152191827386402),(409,139104865886413),(411,12618009843415447429145),(412,8080637788418051784849),(427,103370795438872269179502607),(428,1085496717980852429),(440,931039717331005828323848421448),(444,792358096674445534290504523808),(445,139104597008565),(469,511804786775564539325184919369362681987138),(470,76473745650166571388731592),(472,11806479192865622130736),(483,471007622465586624150619931874369603125282),(484,1040450275608019079),(485,14794739153262386675778),(497,12027736546106405347334),(507,8486475169637500305608),(509,1121523315305160857),(515,2515266406971510306941989988876316),(522,120410886234317),(523,2028466290842674116885172300431366),(524,12175328519692063703115),(525,12175328513094859710474),(534,76473450479738995181469900),(535,8634062632476437233868),(573,42041886266115036010860879326134001838),(580,12470404365078758055954),(585,1020135434764016145685138858072),(607,4612231016111217016920),(609,9002979499001490104468),(617,122408203798455938494070850),(643,138553498910752),(644,1117015867454570701),(647,29319845686869884500394006),(653,986404330763829403),(658,1139543212648243401),(674,129207314800814),(679,1085496717980950733),(680,9335174027361922941128),(692,1917155),(693,1884387),(694,136355079839911),(719,20106703344301110340738612848971055138),(722,13282160193960348811304),(732,76171366621309774797111496),(733,623996742093032377857938645192),(734,1117024664621220008),(749,118211795427475),(758,119861331779730),(759,846849518089030855946956030024),(760,1135037413930401964),(761,1135039063399170220),(768,596724882331992239594839670871),(776,10551929453568162258958),(780,120410886275274),(784,69823804943420137751191585),(795,9335169523212539822280),(796,13724936103172250435636),(801,106696595474651034331873368),(802,138555110105268),(803,136355885252788),(804,138554908508340),(831,14351864145614343323654),(832,113809588076679),(833,14499438098204019736582),(834,14315123789751604543522),(835,14942159955973048975366),(836,15089733908562725388294),(837,15089887040847405711394),(838,1878069772211159100),(839,3449143),(840,139104597057693),(841,3514655),(842,3547451),(843,37782916774058281973399612),(846,3481873),(847,3252501),(848,3449113),(849,3514649),(850,3547417),(852,3416349),(853,3514653),(854,15237942900590597832791),(855,309517654212945806846964482062),(859,1121530462063755417),(860,3547423),(861,14499591230488700059682),(862,14647165183078376472610),(863,14794739135668052885538),(864,14499591248083033849922),(865,1783487032204247118),(866,120406859243667),(867,3186983),(869,262473513392650549699564290058),(871,3350827),(872,277328793864097631546246447120),(874,3186995),(875,129207314858189),(876,3350835),(877,1058472920723677391),(879,1292586425543950368),(881,3547447),(882,1445688469694636058),(883,3416379),(887,3121467),(888,711649014735487006),(894,3547457),(895,3187043),(896,2028448957264014187361744988487686),(897,1765472633694765134),(898,14647165200672710262850),(899,1819515829223211086),(900,14942313105852063088706),(901,15052993570294320398402),(904,932340790176391311),(905,3219811),(906,2150183031385254387290908018622474),(907,596724882332050786390062596128),(908,1666390691502506027),(909,3285323),(911,3383631),(912,123709488177312),(913,3481935),(914,616566985867709920896671506464),(915,1666447867784871979),(916,3187027),(918,11806740461567460376605),(920,2810177),(922,1544788004676763680),(923,981903480452669641),(924,3514711),(926,136905372786864),(927,2842911),(929,129207784562827),(930,3514715),(934,1035908187906162790),(938,13892698187),(939,3514721),(940,3252579),(942,1040449725315375251),(943,1080944184179867760),(944,702641815480746012),(948,1116972981198831736),(950,102816014934049),(954,1040450275608043655),(955,1053922586415644778),(956,1135039612953878729),(957,3579064710499651502097),(958,3579060201952221806617),(959,11585118278274758623261),(960,16108044462),(961,11806208973589243494429),(962,227056936566834),(963,3416435),(964,3449203),(969,129206508961931),(972,3088737),(973,11806461178466374254617),(974,8670902055433665650822),(977,1950094376806252576),(978,1035947225669820618),(980,1715907196183052320),(981,1562766664964194318),(985,3383667),(990,36574286084332234618626073),(1026,8486488679886425268424),(1044,76473708761179824573751496),(1062,12617969311017995591705),(1064,819735405792378934),(1066,837749804301860922),(1068,864771402066083904),(1070,927821796849270862),(1072,963869287847886934),(1074,981864992377716826),(1076,1008886590141939808),(1077,3383607),(1079,1544784705470677018),(1083,1135039612953886923),(1087,1135006073687965820),(1195,113260301787166),(1206,96722367387718359660306545),(1207,15436726385),(1208,16108011694),(1209,3383583),(1210,2629919),(1211,1445673074652561430),(1212,9150593972441799458873),(1213,10551947470165694996502),(1214,113813010899089),(1215,1589806406348177440),(1216,1292568830941724704),(1217,3449209),(1218,3088705),(1219,36574286156377732283760672),(1220,8264979067335235330075),(1221,1026940026482163865),(1222,26599578134303431016497166),(1223,36574286124865180886564896),(1224,12986944725439260139551),(1225,8486484160886587252763),(1226,29319845686869884500393998),(1227,3088695),(1228,1445724207111176252),(1229,3383611),(1230,8855148803293056737310),(1231,129207314825423),(1232,74962256293719262832951494),(1233,9187564043225576104141),(1234,783713756471517208),(1235,86441553801713007995387935),(1236,708131022280062442320593084447),(1237,8855139778499468304443),(1238,13892116495),(1239,12987016787981636935697),(1240,132506721984657),(1241,16108011627),(1242,10551947470165694996494),(1243,86441775180659589822799886),(1244,1008885485730537503),(1245,11437526296992653131814),(1246,1053962173465329862),(1247,10551974489564368805902),(1248,2629947),(1249,1445688469694595114),(1250,309514328670813196232205615135),(1251,139104396075240),(1252,7490080713748104462364),(1253,2028478672963555933725056765018140),(1254,1121523864993988761),(1255,19647258394216945615552526),(1256,3121505),(1257,846837432705123890924247244832),(1258,819742552953045046),(1259,3121523),(1260,2892097),(1261,1445708812874547232),(1262,3121473),(1263,1139547611097555175),(1264,3121499),(1265,3383643),(1266,1562802403186180128),(1267,2842939),(1268,2580767),(1269,1134987379708313724),(1270,2028448957264014187371642338213922),(1271,127008023109834),(1272,120410416455834),(1273,29319845722916825407553568),(1274,36574286156372784414244886),(1275,129206509478086),(1276,2629943),(1277,1445686270402805782),(1278,2810167),(1279,2072805),(1280,3449175),(1281,2810143),(1282,26599578080272879938953242),(1283,3383639),(1284,3088727),(1285,2547999),(1286,7896026205551691227270),(1287,9150548936445525671993),(1288,1396148323769171990),(1289,9150593984536427307062),(1290,3579082731499056455759),(1291,3416445),(1292,14315123807345938333762),(1293,131955221053470),(1294,113262583488576),(1295,131955221332032),(1296,1058472370632253645),(1297,18136064257745605194104854),(1298,1414163272303042586),(1299,3416411),(1300,2842967),(1301,1544785255830536218),(1302,5132046385134754714507186600124507),(1303,9187528005075795230806),(1304,139104395829424),(1305,10551785325735635533849),(1306,7637843854910089724038),(1307,26599578080260235488051214),(1308,529890930916863476570406436878),(1309,120410617798795),(1310,131957100101662),(1311,126457662914590),(1312,128656686170142),(1313,1134992872366907451),(1314,1135002774078496829),(1315,9298212941231439749181),(1316,19647110820264355939139598),(1317,95667310641286),(1318,126458200178774),(1319,9335137998015148269772),(1320,262466865186225991416331452422),(1321,16174620839),(1322,16108044391),(1323,16711983288),(1324,132505715417264),(1325,1135039612953886924),(1326,1117010367009792089),(1327,9298167939323382202461),(1328,986405980367085773),(1329,127007485706375),(1330,3039547),(1331,3039553),(1332,176479401689138),(1333,1711436585998450748),(1334,37783211921949166198521888),(1335,3039543),(1336,7969898772231695442056),(1337,27808651491856696255627278),(1338,144296673199045706213600313230392679481376),(1339,19647258443769737266855962),(1340,1135044010866049236),(1341,2028404384168011861222355525255174),(1342,1693481561117065272),(1343,1693419986251063352),(1344,1135043456143368222),(1345,3088755),(1346,16175169585),(1347,9150639008432972570679),(1348,1666400589724663858),(1349,36573843362457421347078166),(1350,1396148323836420118),(1351,1860019085455581206),(1352,1445687919737495574),(1353,1116976274834137143),(1354,1445688469694529562),(1356,6863008486290155315225),(1357,1414162722278686746),(1358,4594118226838975922699558120440898972495134752),(1359,129207784136843),(1360,11806461178466844147744),(1361,1139543212648317098),(1362,203426093613106),(1363,16979501117),(1364,139104597450987),(1365,7084261359569871495198),(1366,1666385743700254775),(1367,136355885293748),(1368,1445686270402904086),(1369,16980082805),(1370,120410617634963),(1371,16980476085),(1372,134704537428114),(1373,132506990731465),(1375,16175136817),(1376,1135020363916157006),(1377,1058466323049865370),(1378,1080959577744744497),(1379,9150449786876590481433),(1380,127007486189710),(1381,13892804747),(1382,7084252354570109820987),(1384,113813010899103),(1385,118211393175753),(1386,9150670557827942875336),(1387,1026944424662982860),(1388,968389382498336903),(1389,15100797085),(1390,1121521666642092236),(1391,1026940026280837319),(1392,9298280537015480680660),(1393,13872496542762007986201),(1394,75264635363109006095352008),(1395,139104060383445),(1396,120411087610058),(1398,131956429144189),(1399,12987016787981636993041),(1400,8412683683694915035271),(1401,129207314800838),(1402,136905573990569),(1403,1292581477406097430),(1404,10551929440923711389721),(1405,27808651491856696322809878),(1406,309504657042854804172140847118),(1407,1121520016703504534),(1408,139104597024941),(1409,1053962723422486732),(1410,16926990841650492131688462),(1411,37782916796576829731733536),(1412,36574286084320138514333728),(1413,29319698144468883111936022),(1414,1026944424662892697),(1415,16174678121),(1416,16174096433),(1417,13873036977466138624049),(1418,931027632500050764523907579929),(1419,29319698112917294823981078),(1420,8296213655892576140887563882840074),(1421,10551803340134145040406),(1422,1012672734756945604285477224482),(1423,564565645462391544464620978314),(1424,1040449725517127830),(1425,12765709902292852490266),(1426,7637843854910693818512),(1427,29319845736440270149648410),(1428,190773052850258),(1429,8523328116589763641482),(1430,1139539913509396685),(1431,1139539913509298381),(1432,1441240395807162424),(1433,1544765462205054998),(1434,1292563883072307222),(1435,16926990841650492131721238),(1436,12986944725439193096224),(1437,8560329705972183711912),(1438,1040450275608486035),(1440,139104865845465),(1442,309517654397557380915957006361),(1443,1121523315238314134),(1444,118761685926023),(1445,13893189703),(1446,13893189767),(1447,136905573728345),(1448,96718677800160054363815961),(1449,1843233),(1450,932340790109265950),(1451,7637735751472508313633),(1452,1035945575932575944),(1453,1040445326933213319),(1454,616567892894588977933727752392),(1455,16711950551),(1456,131956093870254),(1457,783713206245531681),(1458,10551929453568162258970),(1459,15772377262),(1460,1121523315976634537),(1462,8560329705974532849870),(1463,1040455772629418119),(1464,1121530463808970968),(1465,269902967976462551764787347462),(1466,95664021446673),(1467,95667176087585),(1468,3189334633977633639058564159048528796393406495),(1469,71032878431571747421151432),(1470,129207314825421),(1472,12765561280205473407007),(1479,11437373169657520209951),(1480,95664021446681),(1481,1697892797673570336),(1482,129754050011253),(1485,132506990280809),(1487,1693481561117065304),(1488,1121521666105204940),(1489,1040450275608510671),(1490,1418702609883824188),(1491,136905372827879),(1492,10551929440373821358105),(1493,931027632500050763974151766041),(1494,616566985867709920896671514656),(1495,15100780689),(1496,36573843362462369216593952),(1497,72846488039968136470396960),(1498,98967724851368),(1499,1544767111539646486),(1500,86749319432977109074837529),(1503,1044962121573015718),(1505,4612208486017445355549),(1506,11806353092076122865689),(1507,15704899687),(1509,1292583676697788442),(1510,4564020058271003421383545512935453),(1511,114860719424487787185266717),(1513,1121523315976511686),(1516,76472417187314997769003035),(1517,103370795438902506085302294),(1518,17833722122367609568706582),(1519,9334921783996583198868),(1520,76171182131347190535807180),(1521,130306826453197),(1524,13873091020661667110968),(1525,103674723629439686550159392),(1526,2271899778577775247328590166507564),(1527,2271899778577775247328590166507581),(1528,132506923630797),(1529,10551893412126692392977),(1530,1121521666105114777),(1531,2271889873848535090615370251567138),(1532,1666395640714379335),(1535,1878069771875745852),(1537,86446276168209071780134943),(1538,1080984320985358510),(1539,931024605758134528723592339478),(1541,117659421859923),(1544,14698561563),(1545,95664021446685),(1546,14698496027),(1548,75264524642109967228846280),(1549,9298280541963283005641),(1550,7708108006276379231926934898696224),(1551,12765709898993713274909),(1552,139104664518837),(1553,139104865845460),(1554,3039579),(1557,139103993151661),(1559,11806479192865622130720),(1560,4888645083536045251637448691875922),(1561,120410617389203),(1562,11806479192865622065184),(1563,981903480452710598),(1565,139104932552885),(1567,29319698144468883111927833),(1568,132506721919145),(1569,1085497268072374471),(1571,203424885522482),(1572,139104396075113),(1573,1040451375187288265),(1574,940944446718682437742161002572),(1575,14610325769466728251436),(1576,1085494518957662409),(1577,139104060022941),(1578,139103992914077),(1580,15101239470),(1581,1139514621251879069),(1582,309514329667067985550121500704),(1586,1139544862318100653),(1587,124829228241638177446223954),(1589,1058464123825266862),(1590,1044962122311327951),(1592,1058466323519676623),(1595,136904903041198)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2404126,get4 s2404126 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2404126 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2f4a08bcb670225 0x294c188427187ce 0x16442c9865d07e2 0xeb41ec85a70c76) (w 0x45c3c0431184e2 0x2a7431183508823 0x25cc1b1853d0dce 0x221444188070d62)) (q (w 0xe4c1cc81670352 0x6d411d8a4b1056 0x221c44880770056 0x222c23f857f111e) (w 0x14840a08a3b022a 0x147420e83111136 0x180c449805108fa 0x95408985070822))) (q (q (w 0xd444485910b32 0x222423281170ad2 0x99c53d41b5806a 0xd4c12382e704f2) (w 0xd8c1da83b306a2 0x274c0d3888501fa 0x1bf435c8695140e 0x221c448875b0e9e)) (q (w 0x11d601a88891096 0xd4418d86231611 0x22141d283630632 0x25cc4cd8a0713a6) (w 0x1cc1d245d99106 0x18b418d86770632 0x17643ca8a9d0caa 0x221c448859b0ada)))) (q (q (q (w 0x454445847f0afe 0x1074188889b0282 0x180c44981170ad2 0x5cc0b8851d0822) (w 0x201c29e80d901a6 0x6d41f88a4b02ce 0x222423e85211476 0x223c0898507006a)) (q (w 0x188c1d5407380a2 0x1bdc4cd898306a2 0x22141b1872d0de6 0x187459d82af0726) (w 0x15fc443889100e6 0x1074188889b08fe 0x104430188930ad2 0x220c23a85590a7a))) (q (q (w 0x292c0b3880702e6 0xfc40b8882b1476 0x14840a0851d036a 0x1214283805108fa) (w 0x4544458117112e 0x223c01a88890226 0x16ac529859280e7 0x45c2b4841100e6)) (q (w 0xff421e823480e7 0x1d3c24b84b70ab2 0x1acc4b983d91402 0x20ac3c08b790b52) (w 0x954015823b0742 0x224444985990b22 0x15fc028888f110e 0x45c2b481151116))))) (q (q (q (q (w 0x1074213846500e6 0x44c01a888908c2 0x5c6127823a81b3 0x220c1708719069d) (w 0x6d6440835d06f2 0xbcc58d80ed0631 0x16ac62d8bb5100e 0xabc18d861d0ada)) (q (w 0x220c44283b50766 0xe841cc83931056 0x19dc2f5835d036a 0x125c54e862d172a) (w 0xc4c44d833307b2 0x15643c085f5087a 0x1ae434a87870ea6 0x1ccc5008a070dfa))) (q (q (w 0xf6c1f384b70e76 0x221c448889301b2 0x15fc2838051111e 0x45444580351112) (w 0x1cc08b88970ad2 0x133c23d8a5c80e7 0x224c08a811700e6 0x22240898507111e)) (q (w 0x45c5e34073806a 0x27ba039c073112a 0x146c28e40d9888e 0x392089c41d13e2) (w 0x123c61940e587da 0x1074525811587b2 0xfc43df8339084e 0x224c072862116ea)))) (q (q (q (w 0x2bb43bc85450ad2 0x1cc29f88070a8a 0x14444e852d111a 0x79c01a8889111e) (w 0x2274296888d0a8a 0xd4444888f00a2 0x11942138b2a81cb 0x26c5b1411788c6)) (q (w 0x120c25c409b8e22 0xfb46058518836b 0x79e23184650826 0x11941f8879d0f01) (w 0x222444780730136 0x2e444d2409b806a 0x5045ec882b0372 0x12dc3998a2703ce))) (q (q (w 0xf9c44583d90906 0x119420f83db07da 0x8d60dd889308c6 0x4d45fa833b155d) (w 0x66c06980ab026e 0x1f8c2f180e1032a 0xe1c0e486790cee 0x2d5c04988851056)) (q (w 0x224c04d8781046a 0x15340dd80351112 0x14bc40380e500e6 0x2ddc4478051111a) (w 0x316a04dc88f00e6 0x8d605b80b304b2 0x8ee565806b032e 0x19e212cc483096d)))))) (q (q (q (q (q (w 0xf642238449046a 0xf941f78a4b0bb6 0xf6c11d82591116 0x8d6449846308ca) (w 0x6e204dc09b12e1 0x5040ab882b0206 0x11941f881e71496 0x22542b58a2c83cf)) (q (w 0x8ec3998a2703ce 0x1f8c2a681bb046a 0x26c3b688831722 0x394446852f100e) (w 0x1cc01a888900a2 0x2abc09b41e7911e 0x2ac06983450676 0x19dc0cd8195077a))) (q (q (w 0x2214070838705b2 0x22240f38b570e22 0x14bc40381bb006a 0x2e443f18051111a) (w 0x223c04d807301ca 0x223c0398b750f7e 0xf9c08a811680a3 0x2f7a04dc4651126)) (q (w 0x1c44442816701c2 0x26c0c2411596ae 0xd44448545112e 0x1f8c0dd81148137) (w 0x26c60988071722 0x201c01a88890226 0x1cc07280511826 0x1cc4478b77111e)))) (q (q (q (w 0x1ce3178b0880a3 0xcbc1f68bb312e1 0x1f8c267889b0a1a 0x11942048097088e) (w 0x22240288c5908c6 0x31dc30a409b806a 0x107c223809b0f02 0x118c2328409012e)) (q (w 0x26e01a888900a2 0x39607984831319 0x17ec5d980d91129 0xcbc63588970f02) (w 0x222c2788ad71136 0xd4444805101ca 0x26c03b84cf1126 0x28e206cc7e3111a))) (q (q (w 0x222c23080f307b6 0x224c56e84f1083a 0x25a08ac82b099e 0x2264157841d14b2) (w 0x5b44b683b70a46 0xd943d088830dfa 0xcbc31780730ca6 0x156c26781151136)) (q (w 0x7d444281e50376 0x1dc2b081f10fc6 0x221441580d90136 0x6ec0fa81e503e2) (w 0x2224028855b0ac2 0x12f204dc89d006a 0x45624185131452 0x45e231841f0f01))))) (q (q (q (q (w 0x2684230841f0ad1 0x2b544b841e7879a 0x222402884f107da 0x14211ac893006a) (w 0xfb40f3423b8ac2 0x224c01a888912e2 0x2c940d78b2083cf 0x186c2cc847d015a)) (q (w 0x111c2dd85691862 0x6be2328461083e 0x8d444a85df178d 0x18bc0f381af07da) (w 0x13c42778ad71136 0x224c01a888900a2 0x201c44e888d0a6a 0x6be267823b0136))) (q (q (w 0x2b1408b80d916a9 0x226c30d8add0a0a 0x19bc31782af0baa 0x1e9c522866d076a) (w 0x2f3463388850de6 0x133c0d7888b0906 0x224c01a888900a2 0x201c44e888d0a6a)) (q (w 0x26e11d81bb0136 0x156a06cc9e706a5 0x2f1a04dc0510136 0x79c44a856b0a9e) (w 0x13c456b841d13de 0x224c01a888900a2 0x10246028460835f 0x1b5c3c041e7812e)))) (q (q (q (w 0xd4444805103ce 0x296a0f3c09b035e 0x25c206840915e6 0x31640d781e714c2) (w 0x26c01a888900a2 0x20aa04dc0510ab6 0x1dc0d7c0e50366 0x6ec44587e3022e)) (q (w 0x14401a88890ac2 0x224c56e84f10a0a 0x6ba08bc4cf00a2 0x1f8c26785610376) (w 0x1dc277888b0a06 0x2224028840908ca 0x224c62c8637006a 0x1e0408b80510136))) (q (q (w 0x2dec63b4117911a 0x13c42f486150b4e 0x224c62c850115ba 0xd444480510136) (w 0x26c1998096835f 0x26f20d9c1af00a2 0x6cc1e684090a4a 0x26c01a8889022e)) (q (w 0x2d8408bc0510ab6 0x6120d9c0351112 0x15a459281858b2a 0x2b42068545112e) (w 0x25c52c840908ca 0x15842ad81b30226 0x14401a8889022e 0xb6c127818483cf))))))) (q (q (q (q (q (q (w 0x119405681e703d6 0x17ac206840914b2 0x6bc0898c23012e 0x15842ad85690366) (w 0x26c08b8545112e 0xd4444805118b2 0x14631e865e806b 0x1d4204bc0f11609)) (q (w 0x1d204dc5550d1a 0x53428a41138892 0xbc06b820a822f 0x22cc2fe88a4805f) (w 0x6be1b2889e830b 0x15620d9c52d18b9 0x128417741e792fe 0x60412382830882))) (q (q (w 0x57c42841eb8306 0x8d627984ca82bf 0x22da11dc5f913a9 0x276c61a4283865e) (w 0x119445242db8a5a 0xbce1f7846485df 0x30d20afc16102bd 0x109445443119332)) (q (w 0xc6631788b68627 0xbb6272832f05d9 0xce60a781530d11 0xd16195836f0765) (w 0xde60a881550d0d 0x25f2086c52f0219 0x3c42843ab883e 0xbba208c8af0022)))) (q (q (q (w 0xb7a11dc5f90476 0xf1c2f785330a62 0xb7e24189e3140e 0x10242cb82a114b1) (w 0x22d444085ff1162 0x22021e3c40d0bf2 0xa8c0b844758556 0x11d42cb402b8056)) (q (w 0xf1c45284651162 0x18720b8c409081a 0x10242068465054a 0x17dc45a83c7114a) (w 0x16620b8c1711102 0x229444084650556 0x22cc2fd88b10bfa 0x14b438b42a58ad2))) (q (q (w 0x14bc59343c78c5e 0x11ee1e388b888eb 0x2aa2250c00b0821 0x2202280c9c70cae) (w 0x169c2b585cf053e 0x1f02283c6150c36 0x7240ee882d0126 0x1194356874f0aaa)) (q (w 0x229c2968a15114a 0x2fd45d088ab0fca 0x22e428385df15ba 0xa9426788af0a02) (w 0x180450a82de8127 0xb7e31784930a5a 0x77c3e089b11141 0x229c4c587e503ba))))) (q (q (q (q (w 0x193c2cd840305be 0x19a42a987ad1306 0x22bc29683c70c86 0x133c456884f1146) (w 0x115c45241dd8c5e 0x278c35682590a26 0x120c33487a7140e 0x1dc03e82ee85bf)) (q (w 0x7943e0882d01ca 0xb7c29a880903e6 0x15843f288a70376 0x7744558b0d15ae) (w 0x177c2ee88b90c5e 0x16fc26788af0baa 0x2b6c41641e5854a 0x14d40aa88ab1012))) (q (q (w 0x1a1c28985190a5a 0x3142e687630826 0x18a401085670452 0x120c12c84b90c4a) (w 0x862df884f1146 0x6ec3f2879b1141 0x20242b084f303ea 0x31629685351156)) (q (w 0xcc401b80df0249 0x81c35e80ed179e 0x120417484cd0222 0x1894313847d090e) (w 0x1bfc36a869f0452 0x1f94626876f0ee2 0x22bc56b84f3086a 0x133c456884f1146)))) (q (q (q (w 0x18bc3368669050e 0x1f0416c88a0806f 0x444103847706ca 0x189c243848105d2) (w 0x1bfc36a82290c4a 0x154c21f8c4d0ede 0x19a433680371156 0x1d5c01088a7018a)) (q (w 0x281c4f187b3142e 0x1e7c37e86a50d2a 0x193c3d087950f2e 0x133c45688a30c5e) (w 0x166c30182a50b7e 0x15fc30d82af0c2a 0x24c45b81e515aa 0x293a010c171115e))) (q (q (w 0x8445c80378666 0x8615288af0126 0x30d2049c5ff1149 0xe6c416889f0396) (w 0x22843e080c58746 0x186c15782c90596 0x6bc45040df9102 0x175433583950736)) (q (w 0x1e5c37e8a1701be 0x133c317864f0f42 0x165a06fc59b1102 0x169c088c61d0542) (w 0x22e406f8110824b 0x220409288b7006e 0x2bcc45285ff1162 0xa9445780211152)))))) (q (q (q (q (q (w 0x17e44fb88a48043 0x1bcc06288b8806f 0x26d42e4897315ce 0x227c2cc82b90396) (w 0xe541cd82ab1142 0x31c445485f71162 0x220404a87c100ee 0x8ec41685f9114a)) (q (w 0xdc1ec846108ca 0x8445a85f9114a 0x864578171054a 0xde3f28b0d1155) (w 0x2e7a088c52d1429 0xe5445041258c5e 0x22020d7c653065e 0x2bdc4bd41e58746))) (q (q (w 0x264233423b8906 0xaae04c8462854b 0x1d3c16fca0704b1 0x964241886e85d3) (w 0xe6c416889f02ae 0x841ed84cf0746 0xfb445382ef8826 0x22a445985fb1162)) (q (w 0x8415584270852 0x293c28083328557 0x22bc53a852d1172 0x22cc267884f1146) (w 0xaae15588808663 0xf1e41683971141 0x22dc3f28b511141 0x13ec27e81f50376)))) (q (q (q (w 0x15ac1ac44938ac2 0x22c42fb88b50a03 0xd642ef8c428a0f 0x174415484628a37) (w 0xae43988c348a4b 0x228444f82590396 0x1f041ca839b1152 0x107c1e983ab0c32)) (q (w 0x22d41f683db114e 0x146e2f188b90a36 0x151612c84831455 0x2b44416851b0a49) (w 0x133c2838881083e 0x104c29245078042 0x6ba28dc52d0a26 0x2c3445b87e50c5e))) (q (q (w 0x120c28d88ab15ba 0x281c3ca8733144e 0x133c63888a904b2 0x2b9c45c802107b6) (w 0x22bc0b8850707b2 0xbbc23141af9102 0x841fc802d1102 0x141c1ec8c711152)) (q (w 0xbbe45388af02e2 0x22ac3f281c90661 0x81a198c4fb09fe 0xb9c3b284930db2) (w 0x189432988ab0452 0x22dc31781dd0c52 0xfc442880bd0662 0xaac22782ef0afe))))) (q (q (q (q (w 0x1e1c39d86fd0b7e 0x6bc2ea8a070f2a 0x289c2418c1f1012 0x133c45382590e66) (w 0x31c4454802107b6 0x22bc0b8850707b2 0x3f40268a5083bb 0x69c0d480bd0a66)) (q (w 0x6ec42885450a32 0x6640cd83f10282 0x17dc14c82971162 0x20240ee88b50be6) (w 0x113c4278663183e 0x120c25785bf0556 0x1ccc513873b0d72 0xf6463888a904b2))) (q (q (w 0x133c45781710a0e 0x229c0d7802107b6 0x25ec0e78546835f 0x294438d80fd0e96) (w 0xd4c21c80530836 0x22840ab85450a32 0x5fc1be8387113e 0x1a5435c8483109e)) (q (w 0x9643998a270e76 0x1f920eec35d1172 0x14bc4558b0d1752 0x77440481470a8a) (w 0x22c41f88851017a 0x293c33b88b50bee 0x1cec35c81af1172 0xf6c26788a704b2)))) (q (q (q (w 0x16fc155844f0042 0x31c445484ad092e 0x22bc0b8850707b2 0x14b41b282ec835f) (w 0xe6c45c88a1113e 0x22d44408a4f072a 0x1f9445b85f70392 0x262c5d088b11156)) (q (w 0x840d783ed15ae 0x141c1ec8c711152 0x20b20d7c8af02e2 0x6be0d781dd83ca) (w 0x2c34453884d0fc9 0xf6c26788af15ae 0x280c57c42078042 0x5040b7882d040e))) (q (q (w 0x1f942b085210376 0x22bc1ec8b0d094e 0x21441f688a702e2 0x842fd88b107e2) (w 0x10540d788b30556 0x22cc2fd88b107da 0x19aa173c021035e 0xc542aa42ed8b86)) (q (w 0xab2177c8b90a7e 0x4d218ac58f0c26 0x7fc020833185ea 0xb1416482cb0822) (w 0x17ac13a83150c3a 0x22dc1778ae70cee 0x1df40e187e517ea 0x59c506882d1012)))))))) (q (q (q (q (q (q (q (w 0x133c290814102de 0x17d445a888107b6 0xfc442883ed114e 0x6bc45985fb1162) (w 0x117c17388ab0556 0x129c25684af0042 0x22bc0b8841d07b2 0x10741ec84a7156a)) (q (w 0xfc44288171115e 0x6bc45985fb1162 0x14720ffc2ab0042 0x7fc173c52301b6) (w 0x17ec45883f110a2 0xaac01081af1166 0xb7e16f86f283ff 0xd741ba86791171))) (q (q (w 0x186c15782df076a 0x14d435742ef87b6 0x118c45c807706ea 0xbbc2ea84470bd2) (w 0x20b44508809028e 0x7a40dd81fb03e2 0xf4c284850d0ac2 0x17d445a8171099e)) (q (w 0x17ec45883ed114e 0x22a401081af1166 0x1e545d542ef83fe 0x1cec50387e50dfa) (w 0x22d44578207161a 0x22c41f688a70bea 0x2b4441680210bf6 0x22040ff82ab0862)))) (q (q (q (w 0x19da103c1af1166 0x17ac20883158712 0x14b429788b91012 0xdf4174855486fb) (w 0xabc174c61d0b56 0x22d41ed84cf076a 0xfb445383f10bea 0x6bc45985fb1162)) (q (w 0x12b40ff88a90042 0x22ac16f83b5150a 0x22d41ed84cf040e 0x22c41f688a70bea) (w 0x840d788b30bf6 0x5c41ec81ff1152 0x133c17442df915e 0xfc42fa88b507b6))) (q (q (w 0x17ec45883ed114e 0x22a401081af1166 0x17c2174c4ad03fe 0x12b417482c10cee) (w 0x22d4457817107b2 0x6bc45988810bea 0xba433e847a85d3 0x81c16f88ab06ba)) (q (w 0x12b40ff88a9099e 0x2284457817107b2 0x22042fa88b5072a 0xda103c1af1166) (w 0x228410381c7039e 0x10c4568882d072a 0x220415588af05de 0xde45b81ff035e))))) (q (q (q (q (w 0xba2103c3971059 0x197445582f503c2 0x22bc2f4863d15ba 0xfc41628411174e) (w 0xb2445082c10042 0x169c30e82cb0f82 0x220401b85fb1162 0x6bc45985f5116a)) (q (w 0x20240b2819885bf 0xd741ba80e3113e 0x14b45d6850b0e4a 0x21441f681710a92) (w 0x10440ff88a90556 0xb0401083f1058a 0x72c22583d31172 0x296c2238ad1105a))) (q (q (w 0xb2c3e08ba705be 0x169c30e82c91142 0x220401b85fb1162 0x6bc45985f5116a) (w 0x1dc0798a3681c7 0x22ac28284630fca 0x2b4441681cb01c6 0x1f0416f8a5b088e)) (q (w 0x187416482cb1142 0x229c01b85a7174e 0x220445a88b107da 0x6bc45985f50bf6) (w 0xde01083db099e 0x2e9a071cbf115b9 0x17fc45881658bbe 0x17f445985f9116a)))) (q (q (q (w 0x30fa0d7c037114a 0xe8c3e0882d08de 0x1f94453861d0596 0x22ac0d78bf51742) (w 0x133c45785a701c6 0x17f4459802107b6 0x17e445a85ff1162 0x6be01b88a51102)) (q (w 0x15643ad86fd0189 0x22843e0846f03c2 0x31615782c90596 0x133c4e388b90c3a) (w 0x17e445a85fd1166 0x7fe01b88a51102 0x22da155c2330b25 0x22e40ff81af01be))) (q (q (w 0x5c41ec84ad1552 0x22cc2fc88b5115e 0x37e01b88a50bfa 0x186a0b8c36500e5) (w 0x17e445a81ff8bbe 0x173a16fc5fd1166 0x22e44e3858b053e 0x17fc45882df018a)) (q (w 0x17e445a85df1102 0x37c01085fd1166 0x3162678037114a 0x8414f8c430b9d) (w 0x17fc45885fd1166 0x229444085f9116a 0x17e445a861b006e 0x5c2010c037114a)))))) (q (q (q (q (q (w 0x228444f81c7065e 0xe8c1ca839b105a 0x177458688b90fca 0x31445580210bbe) (w 0x22d444081af116e 0x22942fe85f91166 0x8626788af006e 0xde28c8a29096d)) (q (w 0xdfc062c8af0941 0x33c0cd40df8706 0x95411e40cf832e 0x8f6148861a835f) (w 0xb7e19d83410189 0xf62174c1470351 0xdf64f882ef87ce 0x11920ebc1d71001))) (q (q (w 0x189a1f8c3ef011e 0x16e4572441185c2 0x29bc186444b95c2 0x1984316831b0c4a) (w 0xbc265447b8cb6 0x8ac5454493898e 0x12862c885990b36 0xed2256ca830c49)) (q (w 0x27ec1db44af952a 0x13ee2f684ca896f 0x12da06ac0d5041d 0xb84184420f8646) (w 0xed227fc86b096f 0x132a283c36303aa 0x14261f78ad9094e 0x174a285c3ed0b31)))) (q (q (q (w 0x11f4315450d884a 0x133627d84cc8a37 0x2b6428480090929 0x1426532862889f7) (w 0x254a292c2e10c51 0x31b44a3454594ae 0x11922a3c5770af2 0x15bc53d456d87da)) (q (w 0x18544a745b9878a 0x103420584ca8b87 0x1036256864e8817 0x1852256c5a70b25) (w 0x111c2e945d98b62 0x3fc25c46018b9e 0x190e03780ba8c43 0x237441881cd0f89))) (q (q (w 0x1a3621085228cfb 0x22fc41a81451021 0x21140a288208d3f 0x14fc2aa46ad919e) (w 0x1b562f085ce8d5f 0x215236cc0ff1609 0x44464800f0016 0x2c00786f08e1b)) (q (w 0x1c5e41f8011107e 0x2c007801110b1 0x374329471991c2 0xfd603083f481bb) (w 0x1c6e13585e50b9d 0x2092322c6790c89 0x1f7a396c52d0a5e 0x202a398c82309ca))))) (q (q (q (q (w 0x185a3a5c8c50a5e 0xb4266476d8bba 0x205429f8934899b 0x1cd40da476f8e5a) (w 0x1dbe3b78a5e8e6b 0x1dc632984cf0abd 0x1de616282c10e2d 0x148a36ac26b0da9)) (q (w 0x1e6e215877d82d6 0x1c5a3cec03d026d 0x185430e85eb049e 0x17746108aa8849f) (w 0x20ae2d386168f7f 0x2104425c5fb1085 0x21be2d98c40909b 0x21ce2c985fb1081))) (q (q (w 0x1984421856904a2 0x29da43dc5b304ae 0x19da441c363029a 0x223631e888985ea) (w 0x197a448c5dd0ce9 0x1c5c446c63d111a 0x2aa4425487b90f6 0x21ec2d388410cae)) (q (w 0x15a412788729097 0x93e42589c71086 0x18f433b82f50cb9 0x93e425824f10e7) (w 0x164a425c52d1071 0x137c3de487b8b5e 0x177c2d483d88f7b 0x225621284629127)))) (q (q (q (w 0x225e46884df0fcd 0x240244cc4e50fc1 0x19aa44ec7ed09b2 0x12a424a48e193ae) (w 0xf34218846292db 0x26962d9861c9333 0x1c724d8c1bd1465 0x78441d46cf8d9e)) (q (w 0x19e24dcc9b90f72 0xfb44fb49d38bc6 0xb3416980c493ab 0x2856010856293f7) (w 0xf62514c3951101 0x42442846418c82 0x16408941038206 0x28a61c98a288227))) (q (q (w 0xb7a388c0950e21 0x26e433e42df866a 0x40e0858102866b 0x16e2085c3d11835) (w 0x15ec44942098412 0x2861eb80a08b73 0x20121ebc3c10e29 0x15c42cf467d879a)) (q (w 0x1c5627a87368b3f 0x20e002869b0105 0x5da34dc8c90e19 0x6ba003c0070012) (w 0x1f720d7c0330b1e 0x20422c7c91308de 0xda386c7b708de 0xde23183db0826))))))) (q (q (q (q (q (q (w 0x16f20e9c1d31019 0x9ca2dec59300c2 0x9ce2e785cd00ca 0x17ca402c36d14d5) (w 0x1da2449c5cf0c02 0x254c005800f0022 0xfd61fa859892a7 0x13224dcc62f1249)) (q (w 0x34c08d4a2b8952 0x307c4f0866c945b 0x28ce241862493c3 0x19162f5864518c9) (w 0x2c00780110421 0x441054a378aee 0x192625486489473 0x291641185351265))) (q (q (w 0x148a525c09d16b5 0x137c0da4a5382da 0x296e3c3862694af 0x2d624ebc9d714d5) (w 0x2c0433b4a5d884a 0x11f4284835494bf 0x1426291851d0282 0x44007800b0eed)) (q (w 0x2c1064a619296 0x2c42e4a778022 0x2a0e4848011001e 0x2a1632e86710c2d) (w 0xf62545c2d51349 0x16c433b863b1462 0x151632585450c3a 0x16c633a86130cb9)))) (q (q (q (w 0x1512309c1451029 0xb3c5da45b18b62 0x2a2c1ca85b10c7a 0xe545da45458a8a) (w 0x15141c083850b63 0x2a2e3c486b28703 0x2a12309c1570c25 0x15141c082d50b66)) (q (w 0xcf42f585b085ab 0x16c21c0c2d50686 0xcf616a8343067a 0xb5430b865918c9) (w 0xe0419e8385059e 0x3fc07887ee859f 0x44005886885ab 0x55c400433d801e))) (q (q (w 0x51c4054343829a 0x20bc07988c08703 0x3cc45343858fce 0x4a2a2c2d50fca) (w 0x24e419e45b1801e 0x44005874c867b 0xc3232cc947001e 0x71c1d9493981fe)) (q (w 0x13c1344a858646 0x83254ac34f06a2 0x24fa54bc107021e 0x2ad649e8a9d8bea) (w 0x169255ec73f183d 0x120c2924ac5880a 0x2b2e3168b4e8a4b 0x2b3e2be85790cb5))))) (q (q (q (q (w 0x27861ba853513c1 0x2f7206cc0d90a2d 0x2482568c8a70a8a 0x17ac56cc91f0bea) (w 0x1dcc1714ae198aa 0x1dce29b870885c7 0x1c2a572c36f1639 0x174a573c53b0a6e)) (q (w 0x138c59c4aeb8856 0x1dce29d877295db 0x2dba57bc2410461 0x8541184b018472) (w 0xb8425b801f152a 0x2c764cd886b151a 0x1a2a592c01f0461 0x64218fc327063e))) (q (q (w 0x26e42084b2780d6 0x23e0478a629657 0x298e34286c70461 0x14b42ab4b39803e) (w 0x2cfe21282e69677 0x2d325a1c427005d 0x109c2314b4d884a 0x2d460a9867e969f)) (q (w 0x264430781ff1241 0xabc32f84cf17ea 0x73c4e283b5141e 0x1fbc37687571236) (w 0xd3c4cd86f3150a 0x7fe45388d906ca 0x248c50789b90ee1 0x141432f47718cc6)))) (q (q (q (w 0x21ee119887a96ab 0x14ec5abc6bd189d 0x19ac33682850c12 0x1e9c0ff83b50c5a) (w 0xc6c190831d0de6 0xb841a789c51336 0x229c42f8919039e 0x247c13188d906ca)) (q (w 0x186c2e5846283ff 0x17dc14f82a91242 0x1dc25adc91d149a 0x1dc646c8a0f1662) (w 0x2cc63b8833f16a9 0x260c3b8850515e9 0x1bcc54287ef0dd2 0xd94170834f1336))) (q (q (w 0x21825b0c8a711b2 0x1ba44c18b611662 0x266c3798a850fde 0x23641b282e1069e) (w 0x6ec1da4b31914e 0x28bc2af860916c3 0xa9c3b885930a0a 0x18b4313866b0ace)) (q (w 0x1fbc5ad857f1662 0x1e2437987a7150a 0xd3c374899b1306 0x229c0ff891705c2) (w 0x98c41b88d906ca 0x18720ffc91f04d6 0x1dc62bf8921145e 0x2cac4dc85c10cd5)))))) (q (q (q (q (q (w 0x23641b286631246 0xa742c94b31914e 0x17ec48e8a2f0ee2 0x1e243d38b310bea) (w 0xb841a786e91336 0x98c0ff85bf0ad2 0x230446c8365114e 0x24540ab8b2283ff)) (q (w 0x1fba14ec413084a 0x1bcc542855b161a 0xa7448b83651236 0xd44376899b0e8a) (w 0x174c212891502ae 0xd942b58a4d0c02 0xce43b2477185c2 0xd44595801f0452))) (q (q (w 0x266c3d989bb151a 0x198c42f88ef10d6 0x2fb2595c2e106ca 0x127420284430c12) (w 0x1944535866b050a 0x1e543d383b10ca6 0x283c4dc8b2b0de6 0x198c48c88ef1246)) (q (w 0x26e645388d906ca 0x156a595c4890c55 0x1b3458e40e381c6 0x3dc02786870d92) (w 0x2a3458ec351003e 0x1bcc435899b0612 0xd940e789c50766 0x2c741a74b3185c2)))) (q (q (q (w 0x21ac4cd8309151a 0x2d4c1d94b1d85c2 0x2cc448b8b1d0de6 0x15fc1b2885f11de) (w 0x174258ec91f0ee2 0x2454598c5df0842 0x2eb4330852d17ea 0x149a5adc91b0b4e)) (q (w 0x174c48a85670a36 0xd4414e814102ae 0xa764cd89e30f66 0x18244c88acb0cd5) (w 0x1d3c3d383b50c1e 0x17e4480829d0de6 0xd940e78b5b1242 0x11f45618914853b))) (q (q (w 0xd44314814102ae 0x158228dc99b0f66 0x1e9c335860916c2 0x17e4480851b0de6) (w 0x198432f8a2f0c5a 0x1fbc14e89170a0a 0x26e458e831b0646 0x23641b287710afe)) (q (w 0x20dc45382e1123e 0x73c2b08916853b 0x17ec48e451b8376 0x1cbc31a84888a4f) (w 0x55c19c86270c56 0xd4407b80fb0b8a 0x266c3d98a8d069e 0xd941d986f310d6))))) (q (q (q (q (w 0xa8430e463585c2 0x18d45078a2f0b26 0x23bc2fa89210a36 0x15a445388d910be) (w 0x156a150c57f0b7e 0xa842934635899e 0x20dc46081ff053a 0x2cea0ffc3950746)) (q (w 0x3ec33f429d88f2 0x149e13182ac8543 0xc1c1a780770456 0x25cc435899b0356) (w 0x100438043078de6 0x11425280bf0032 0x15542ab866d0882 0x60c0c081a9034e))) (q (q (w 0x1aac34987570f4e 0x14fc1a886ed1336 0x2182022c36d028a 0x248205fc3890716) (w 0x16ac3b641818b66 0x12962f5861a8883 0x24843b685fb123d 0x8cc12a891d0bee)) (q (w 0x149e03b85268d57 0x266c4b981a906a6 0x26e62da861c8ee3 0x2c7648d85e907b2) (w 0x5040ab85231229 0x2d6e2e286269677 0x249231cc49b0c71 0x1a125b0c35d0cee)))) (q (q (q (w 0x91459c4b638d8e 0x19444dd8a8d0b0a 0x217c48c8923141e 0xd7c1b088a705c2) (w 0x315448f4b3991b2 0x96c51788610bea 0x8ac2c4891d0b26 0x12c0d44a2f8ace)) (q (w 0x3ec104815306aa 0xc3c1908b6781ee 0x2ce431e8a2f096e 0x260c5b0862d0c4e) (w 0x25cc435899b0f66 0xb8449286f30dee 0x23641af8361114e 0x28bc5b3830e96c3))) (q (q (w 0x21ac4cd87b30c4e 0x2bba517c2e112e6 0x248433087cb099e 0x245c162825b0586) (w 0xb0462a8ad88f97 0x2b643e5886095b3 0x18b431e8a2f0e9e 0xc6c50783210cee)) (q (w 0x24944538b61076e 0xd7c1b0835d055e 0x1efc43047cb91b2 0x17f4490891f058a) (w 0x1582517cad90bf2 0x20dc3e58ad983e2 0x1484393891e8f97 0x55c59d8915084a))))))))) (q (q (q (q (q (q (q (q (w 0x1ecc1a8834f0282 0xed448086f31336 0x23643e582af145e 0x249445382e1106e) (w 0x19c42d986168e4f 0xfec4304671817e 0x24744c88c55099e 0x17d42fb860f123e)) (q (w 0x8a42bf8a4c8f97 0x1a1c48f8763084a 0x6ac31580fb0b8a 0xab4290807708fa) (w 0x54c59d8263122a 0xd3c0a0814f02ae 0x25cc4cd87b30ee2 0x1dc6170885f11de))) (q (q (w 0x283c32e87cb0301 0x1d3c1d983b50636 0x2fc35587710de6 0x236445383150cee) (w 0x11f42908914817f 0xd44314814102ae 0x21820c0c99b0f66 0x19c433c84a5163a)) (q (w 0x18f431d87cb1242 0x1d3c1d983b5141e 0x2fc31681810de6 0xb8446c81ff124a) (w 0x245a05fc8c1114e 0x1e1205fc0bf15b2 0x19443b287950452 0x283c1db860d062e)))) (q (q (q (w 0x236442f89191246 0x8a20c0c5f70bea 0x2484252c5f50bee 0x8fc3428b1d0dfe) (w 0x2ce431e863b10c2 0x21ac3d989830c4e 0x217c48c86f30dee 0xd7c1b088a705c2)) (q (w 0x298a338c62d11b2 0x26ec546801f0482 0x1aae1af836105c2 0x21ac3ca8b0f0ca1) (w 0x177448f85fb0d56 0x283c0c083b71242 0xb8442f89191246 0x19e446c835f114e))) (q (q (w 0x6061ae86770c5a 0x24744e98bf507f5 0x24842fa85f7123e 0x18f431d8861163a) (w 0x19e457086710302 0x246c05f835d0cee 0x2fe0ff89251182 0x17a42d98bf50cc1)) (q (w 0x1c9c05f4181868e 0x2fe41b81ff1182 0x26442f4860f1241 0x197c48b84cf17ea) (w 0x19c648d867316aa 0x1e448f85f50575 0x1af410485cf0da6 0x19e41c68277051a))))) (q (q (q (q (w 0x8262b3885f1232 0x246c0c085eb10c1 0xaee3b282288303 0x24842fa85f7062e) (w 0x18f431382090302 0x3dc07d86710c5a 0xc6c5078321063a 0xecc1da8b1b0352)) (q (w 0x7fc492885f1232 0x1bcc37487890eae 0xd4437686931336 0xd8c0a288a705c2) (w 0x2fc46088d91026 0xb8446040bf906e 0x2ac41d74181914e 0xc8c41b8545055e))) (q (q (w 0x2a12104c8a70fde 0x229c2a28323060e 0x82641b82090fde 0x18a423e8c1115a1) (w 0x25ec48a86770c5a 0x1b8436e86930f0e 0xc8c104835d151a 0x230405f87ef0a8a)) (q (w 0x23640ff8925114e 0x20dc28d8181106e 0x222c1ca83a311b2 0x6063168410817f) (w 0x2d420ffc6b91369 0x3dc1504209829e 0xc1e27185528543 0x18aa1d7c6ff0451)))) (q (q (q (w 0x1e4411486270c72 0x1a1434586ff0823 0x8a431986268aa7 0x1042314c763042e) (w 0x177430d44118eca 0x19c62a288368c73 0x222a355c06d016d 0x1872369c0bf073e)) (q (w 0x39c0ca47278b52 0x1e460fc85608ee3 0x1f2e4d98a5512b1 0x24ca3f7c3251011) (w 0x194a42fc96b0a5a 0x19963ca83b30cca 0x5722d5c5ab0c39 0x29b2002c0050d4e))) (q (q (w 0xf0c25e415d8c5e 0xad41db46a7877e 0x2d9248bc321114f 0x19b248dc0ff166a) (w 0x179c2e849238a5a 0xa5c148882a8bcf 0x13542358b0a941f 0x17d449843dd87ba)) (q (w 0x17f42fa890e945f 0x298e2078040949b 0x1f92558c5af0b2d 0x1fa2141ca930506) (w 0x1f82549ca93158e 0x2b1e25a854501ea 0x1fb4568c5fd0ff1 0x29de0078a7695c3)))))) (q (q (q (q (q (w 0x2c3e31e833f0cbd 0x9621f1c70f07c5 0x280c3084b1d87b6 0x1f6c19287c0966b) (w 0x2cee21585d09673 0x21225a8c2d70881 0x51c498484b9096 0x14e43854b619042)) (q (w 0xc6c33045398a7a 0x2dae62488e696cf 0x22a25b7c5a70cc1 0x2fba48ac91501fe) (w 0x2dd6334866d087e 0x65a355c2d10d55 0x2b945734b7780da 0x2c00885b096f3))) (q (q (w 0x2dee1ae829a8b63 0x64a5bfc157113d 0xe2c5bb4b8380de 0x39c1c4819496ef) (w 0x5ac0b3885c970b 0x217616b85aa82d7 0x1952183c46b060d 0x208a5c3c32509ae)) (q (w 0xc9448847ef8fde 0xc944a94b89914a 0x443b04b8b818a 0x1d7a5c6c00f0016) (w 0x2e46007800b0022 0x2e5617084830c55 0x21d44a688fb13d9 0x266c3d38a6a93db)))) (q (q (q (w 0xa6e036829a972f 0x2e664b2852d125d 0x2e761c782950325 0x5660ac815b0d0d) (w 0x1c020adc347146d 0x70c406447f88fe 0x2ea62678b1c973f 0x29da5d5c5e9174d)) (q (w 0x96e12d828b8516 0x2eb60e181cd0f6d 0x75e5d681d70f71 0x9ca5d6c1c31635) (w 0x6fc40b4bb58af6 0x73c0e487e89777 0x73c0ef87e0977b 0x3c00588649783))) (q (q (w 0x253c5c84bc78022 0x2f1e4958bc69723 0x25aa2d8c7d30b61 0x9ca3e9c7ff09ca) (w 0x55c49a42738bba 0x67c2654bc991a6 0x4625e6c3ed0a8e 0x2d0c4f741198852)) (q (w 0x67c4d08ba31896 0x16f42bf83ed0a8e 0x26862bf8bcc8b7b 0x16425a1c4470a45) (w 0xfb42654ba38af2 0x3c0058a38979b 0x2f463a588c29473 0x28ae5578a2b0c8d))))) (q (q (q (q (w 0x27bc30d84471379 0x51c4614bd387da 0x2f5e10685d297ab 0x248240dc81b1719) (w 0x23025c6c7fb09b2 0x2b1a5ecc7e709b2 0x88c3224ac78602 0x2f7e2b98bec8c8b)) (q (w 0x1125abc57316ad 0xa3c53b40458386 0x5360a6847497cb 0xd3a23ac5ff1209) (w 0x14d44054be784fe 0x6f44104bed9186 0x1a9c4774bef908a 0x230426b88c497f7))) (q (q (w 0x256c2ff890e9183 0x17ec4af496f92de 0x11d449d4bfd92ca 0x30062ff891288eb) (w 0x75c3e78bbb1075 0x250c26b892483af 0x23342fd88ca924b 0x20742fd881e9777)) (q (w 0x24b42fd892e980b 0x2fbe5f787fa9813 0x205a605c52d1259 0x98c1a947318e62) (w 0x268412a85bc981b 0xd4212acc6d0a16 0xdb61b685bd828a 0x242a402c5351009)))) (q (q (q (w 0x30044af49a18bfa 0x233c2fb88ca9803 0x24fc2fb893a981f 0x305e23e899e9827) (w 0x259c49084d7127d 0x230646088d09837 0x30861a186131071 0x2572613c1cd15dd)) (q (w 0x224a614c9670bee 0x2f044184c2d841a 0x63405a4c31977a 0x17dc3a640b58172) (w 0xe7c4b8418d8ebe 0x14b412689229873 0x2260448792849b 0xf623c9c1ed164d))) (q (q (w 0x4d24f8c3e513e2 0x42593c0e103da 0xec5bb81950712 0x2e7c4184b7781c2) (w 0x145424d83d6973f 0x9bc5754c3d8a2e 0x30fe0f6819095d7 0x1d4c37e898302e9)) (q (w 0x182c5d841758eb6 0x5d60ba85590c1e 0x2e7c0ec81cf1001 0x235c0e78834973f) (w 0x238c0e788409763 0x21640e786f09883 0x238c2fd88e49887 0x176032805c988b))))))) (q (q (q (q (q (q (w 0x1963a685fb0eed 0xf623a6c32d114d 0xa3432248299052 0x2b52139c2731546) (w 0x11841e683d5088e 0x104c23048a7937a 0x31361cf80349893 0x313e46585ff117d)) (q (w 0x24324d0c9a112b1 0x26864d085fb0bfe 0x1c6262bc2f50719 0xf41fc4c59839e) (w 0x11fe242847e87f3 0x1fb262dc41d15b9 0x242664c5d838e 0x15dc1128bb4899b))) (q (q (w 0x317e02f8464976b 0x88c14b8aaf0ced 0x111c30c4aaf9682 0x13bc414444787a6) (w 0x15e443b4c6189d2 0x13c463045bb8b76 0x15e42bd861498c3 0x67e5d1819e98c7)) (q (w 0x2cf424982110a15 0x10ac28e449387da 0x1ea43354b3d9606 0x2e8e5328a248f53) (w 0x29965128a650c55 0x2b5a632c41f15ad 0x31944f78ad50bbe 0x174a633c55b09de)))) (q (q (q (w 0x2b1c3384c698552 0x27bc21484928ce3 0x27fc31b4ac78362 0x8a40654c6b89d2) (w 0x31ce0dd856298df 0x572616c2191859 0x844616415d86ea 0x31d62d38b6c985b)) (q (w 0x157a63bc4f30abd 0x2a4c4504c7983d2 0x29342fc89609527 0xb401484ca98f7) (w 0x72c0e087b6805b 0x31f60ab85148f6f 0x31f263fc07d0fb9 0x2412640c97b0e7e))) (q (q (w 0x73c4724bb19762 0x73c46d4c83927a 0x320c4214c859072 0x20e40e08814990f) (w 0x1fa40de88309913 0x71c3ef41bd901a 0x2a1407889769917 0x235c2fe88e492ef)) (q (w 0x24bc2fe8902950b 0x323e6428926991b 0x324646b85ff11c5 0x324e48185ff1259) (w 0x243264ac5b3178d 0x1dda486ca4d18f6 0x27945c04a4d810a 0x70464549e5839e))))) (q (q (q (q (w 0x20d40e587c898f7 0xfac5784c8b91ae 0x205c0e0883a992f 0x24f264ccb9f11ba) (w 0x4da64dc9050bfa 0x1a1264ec0e1020e 0x21c6214c9f8656 0x328e1a183509943)) (q (w 0xeda4d5c9ab11cd 0x7444004ca58506 0x6f60de8c7b0fc2 0xb5e16882d70d35) (w 0x1662119c2331561 0x1ee2558c3f30472 0x211a0eac80103aa 0x20b263dc941039e))) (q (q (w 0x752653c8ab039e 0x2b0448841d58f6e 0x24442fe89628f6f 0x244c2fe89649583) (w 0x2014377877e9953 0x2e5e5cb8350900b 0x114622c84511329 0x1d3c0d484550aad)) (q (w 0x145c3a389e30d72 0x8ac156445188a2 0x6ac18682af00ee 0x1bf435c86e3076e) (w 0x1514338882c932b 0x1e946318c5a8a8b 0x2ccc25c467189e2 0xb2616480348f4b)))) (q (q (q (w 0x20d2501ca030979 0x240648088a50db2 0x247442086d91161 0x2cce45888cb05c2) (w 0xe0208bc9e7022d 0x144a1c0c1a712f6 0xe4c05f4c5b8826 0x32b61ca80349957)) (q (w 0x1332657c41d13dd 0xab401a44cd8052 0x2dbc17c86489963 0xbe41a4464996e2) (w 0x26d44ba8c2e8693 0x141c4ba81a89967 0x14ac2ab4cb5828a 0x5140d44cb788d2))) (q (q (w 0x126406487009973 0x12662488b208193 0x8f214bc297032d 0x18ec5b8423d8bd6) (w 0x2e9c149873c8e03 0x48c06081a68527 0x5840c940c181de 0x178c2e840ef80d6)) (q (w 0x1596586856482c3 0x2bca0b0c41f02c1 0x90457244098812 0x32f60da88da9977) (w 0x2b8a65fc1c50fd1 0x295e52b862f1412 0x6b2660c62f15c5 0x51448d4cc39406)))))) (q (q (q (q (q (w 0xb8448d4cc585c2 0x33262418518998f 0x1492181c3030979 0xb1401a4ba39746) (w 0x1cfe39f85189997 0x2882666c3a30069 0x17662ec83d9174e 0x246a510c2e1119d)) (q (w 0xd4a667c2e102ae 0x2a4a668c28704fe 0x296c39942838506 0x1e9617087a494b7) (w 0x2282549c39f1169 0x17ac6294cd3989a 0x2da412b856898a7 0x55c39f89b484af))) (q (q (w 0x95c1498a8299ab 0x5ea66bcb710c7a 0x3c00585e904e2 0xa4c5d38a370022) (w 0x95c2be863d19ae 0x1920bdcb710e02 0x15f6008800f0016 0x196c2f5886f0c7a)) (q (w 0x318c4e386150cc2 0x17ac2ee857c8e03 0x15f638085b318c6 0x2c53b8aa300c9) (w 0x318c51b8011001e 0xd2008c7010b66 0x44380c61b0582 0x120c28a40118afa)))) (q (q (q (w 0x4644680108afb 0xbec10d848f0965 0x460bd80108437 0x83a0bdc5fb1279) (w 0x25da107c0f1038e 0x2e2446b42fb838e 0x106c367826890df 0x9ec02984390837)) (q (w 0xd541a88c7d0a32 0x1e343c586950e8a 0x204213dc1570c56 0x51c4d846cf8382) (w 0x26c61cd803492ef 0x2e21cec39d106d 0x1b4a41bc08d0072 0x32aa1cec51b073a))) (q (q (w 0xe761ce88d90722 0xd228dc52d0aa9 0xa409b4b89906e 0xe405d80b9030e) (w 0x2fe1cd80be9957 0x198266bc58b0cb5 0xbba1a4c65b0692 0xbbe2318465083a)) (q (w 0x2fda66cc4790aad 0x166c4c34bf78496 0x261e30d8615055e 0x165466dc02b08c9) (w 0x2fe05f888a99bb 0x1884546864d0a49 0x28043a386e301fe 0x222e24187410f12))))) (q (q (q (q (w 0x337e26884d50e15 0x338637987951629 0x2f0a671c7bf1171 0xbc453d4bc38c5e) (w 0x48c12480170502 0x6ac09383b70182 0xac415a8c9e8247 0x2862124c3b50766)) (q (w 0x31aa178c47308ee 0x7043c14a7b89de 0x48e09183b298d7 0x236a06cc36501b1) (w 0x245441c4c899912 0x22ea64fc2590976 0x233a672c8d1064a 0x2372673c93102ae))) (q (q (w 0x110c5ab4bbd977a 0x285c176834e99d3 0x2af44bb42ed8dce 0x2af64f4836c92ef) (w 0x3d45dbcbb70975 0x42676c4df19d7 0x27e46174cef949e 0x172c13a4cf1951a)) (q (w 0x176156805d051e 0x1762147c45b0975 0x312457d42ad8bbe 0x11940d7805c8b97) (w 0x25430e861b08c6 0x174a02ec39f0596 0xeca0d7c42904de 0x9041238309069a)))) (q (q (q (w 0x176606986c4869b 0x2252362c1ed0f39 0x133c5e6479d80ee 0xf3464b4c4981da) (w 0xc8c0788a48992f 0xc8c0e3809699e7 0x13f42818636812f 0x18ec56f866089fb)) (q (w 0x13dc62545038cba 0x33d60fb80ba95bf 0x33de07f8a030c21 0x20ec5dec1c71779) (w 0x248a67ccc310fe6 0x23624eec3b513ba 0x2e3449f48d9997a 0x32f6425883a971b))) (q (q (w 0x33ee26c80f50975 0x2c6a67eca070979 0x188c4914abd957a 0x285c1a88cff98fa) (w 0x55c35886e7144e 0x1192680c52d136a 0x317441a4d03812a 0x2c0c254842e98bb)) (q (w 0x94e2db82529a0b 0x15522dbc63b0ced 0x135c2ac4d0789ae 0x342e24585209a13) (w 0xef25f2c57b17c9 0x1f12686c2d30682 0x7544068831037e 0x2ef608f8bbc83ab)))))))) (q (q (q (q (q (q (q (w 0x3ba0fbc1f71a19 0x28ec59e40ef83c6 0x28ee0e38cf283c7 0x1b2a56acc6315a9) (w 0x70465a46cb840a 0x2fde2b88bf6967b 0x33b2655c1ed1955 0x141427e4cb58652)) (q (w 0x86e17e821a89fb 0x327a064c3c30191 0xf0c23f42fd896a 0x112e567844a88ff) (w 0x325a567c5751879 0x13c453d43d187a2 0x30f65f584b894f7 0x20b264bc4d701b9))) (q (q (w 0x27646834aab9556 0x327e2418c8093b3 0x21225eac61317a9 0x5a44054c7f98fe) (w 0x5a6288853f0a46 0x185229fc7ab0a29 0x18042ef861b04b6 0x1fc407888a884b7)) (q (w 0x5e402b819a8f57 0x2e740ca405782fa 0x1f9c19788d082f3 0x212416d8830973b) (w 0x22fa16dc839105e 0x20d641a890302ae 0x23a20bec05b02f9 0x2aac4234c7b98f6)))) (q (q (q (w 0x3396672889e99db 0x22d4473832512cd 0x96e12d842c99e7 0x30ba216c6930351) (w 0xae43dc4d0d864a 0xb6e16d8831108a 0x244a687c98b1939 0xdd44694d118a5a)) (q (w 0x652521ca431016 0x33844b4405780ae 0x34444814d138ffe 0x24442ff895c9a23) (w 0xc461b283109a2b 0x2f962e68be50ba5 0xb8428c89e706a9 0x27f425e4d178906))) (q (q (w 0x169c07149fd861e 0x239c2fb88e281c7 0x346e2fb895e9a33 0x3fc4204d1d92d2) (w 0x11b446b4d1f9162 0x13e4264446d91ce 0x269616289a49a43 0xd3c02782790d95)) (q (w 0xd8c6514d2386a2 0x10040f54ca39002 0xf9462f8ad283d7 0xafc161871687cb) (w 0x272e22189ca98bf 0x2012692c6710ab5 0x120c3de480585c2 0x34a62fb88449a4f))))) (q (q (q (q (w 0x17fc3f64d2b9082 0x233c2fa88cc9a5b 0x22cc55089629a5f 0xbdc09b4aa191ca) (w 0xd0c40542f7827a 0x51e30988c3028e 0x235a309cbcb034d 0x33825e5c81106c6)) (q (w 0x2a9c2924d3189be 0x1ac43c386e7144a 0x1fc419188da954f 0x22840e587c09a67) (w 0x2dfe5bf88a89a6b 0x207269bc2c50881 0x208269cc8210bee 0x1f8269dc8450382))) (q (q (w 0x146a69ec84709be 0x8dc4044d3f899e 0x1894544856705c2 0x350e5f88ad69a83) (w 0x27bc232805f0925 0xe4c4064d458362 0x351e194832f1012 0x222262ecc5d11ad)) (q (w 0x114c4c8488985f2 0x1d3c3598a010976 0x7ac2aa499192e6 0x1d3c1da83b30aae) (w 0x1ac44b986a90de6 0x351c3ef41eb86c6 0xab61e982ac9a8f 0x20ea0e8c1d1102d)))) (q (q (q (w 0xf626a4c8ab1236 0x22ea204cc710812 0x1ae44bd8c718736 0x156430586549a97) (w 0xa0c6a5875b0f42 0x23aa305c03511d2 0x146c32a860b16d6 0x13946a5875b0f42)) (q (w 0x15245de828311d2 0x182e3f488a101e2 0x2a3400d80490009 0x26fc0d380c1061a) (w 0x1e8435c86a50dc6 0x23ac31786af0ca6 0x139442b88d5138e 0xc360788549177a))) (q (q (w 0x3c43718a8d18e1 0x1f1417387108d5f 0x11b44d78425112a 0x19542cd830d11ce) (w 0x1abc3ad87a10ab2 0x23a4272860b11b6 0x15245de82831142 0x2162186c0350fd2)) (q (w 0xd4a236c107021e 0x98453144e5974a 0x1f640e588448c17 0x34d441646af91ce) (w 0x1f1456c8cbe8e23 0x72c56c87b4935f 0xa924d7c9af038e 0x124c1f682a58852)))))) (q (q (q (q (q (w 0x1dc44a88da938f 0x298e07f861112f6 0x22ea5b5c62f0a49 0xc344184a6394c6) (w 0x22c08481b8861b 0x2e960ab85188213 0x26bc0ea4bbd8906 0x1fe42fd87f6935f)) (q (w 0x32fe253813698e3 0x15bc4948a331231 0x2f2457c456f8aea 0x1a022bac7ff1092) (w 0xabc5bd46818052 0x65a48cc3b70766 0x2bbc473407180e2 0x32fa0cbc8dd0f8a))) (q (q (w 0x34c5614a338956 0x13cc6394aef81ae 0x32fe64c81bd16f7 0x7540de87911931) (w 0x281c37e86649a6b 0x17e440846658e76 0x20744e388109a97 0x17d42fb85f9103e)) (q (w 0xe4c18f8808938f 0x1744606880a9a9b 0x9b62ea866704da 0x290c1b58d4d1019) (w 0x198c40188191016 0x138c2d1840c8ccf 0x18bc3b28ae70452 0x285c136866a881b)))) (q (q (q (w 0x9b63d087970d2a 0x166c30288e11a81 0x17dc40e88070c5e 0x271c1d180068b47) (w 0x201c26784d71026 0x9b42d1864e800f 0x202c20680070cce 0x11f429181410736)) (q (w 0x20444e4881f133e 0x17e42fb85f5100e 0x1cb4317880f1032 0x9540db40078cc6) (w 0x267c23e86250ace 0x1e54408881f0f66 0x34e432985f90bea 0x208c31786630c06))) (q (q (w 0x1ecc25280ca84db 0xedc1ca880c881b 0x1e54328860d100e 0x1d8c394840d0de6) (w 0x138c2a687731432 0x14ec003826d09ae 0x20643b7872d0a6e 0x208c3178663101e)) (q (w 0x43c4e34007902e 0x201c408881d179a 0x204c136c5f90bee 0x208c267873109ae) (w 0x205c00384bf102e 0x13cc13640079046 0x159c60b862484db 0xe7c40341b7836e))))) (q (q (q (q (w 0x2a346248652881b 0x1e343d986e30f2a 0xe6c40582e10c4e 0x351c2b3840d1012) (w 0x201c411826d04aa 0x207430185f91022 0x33043ef426d8bee 0xc945c7440d9a8e)) (q (w 0x7a40fd8801101a 0x1ecc3718795081a 0x6dc40a440d8f1a 0x204c317866316d6) (w 0x6dc2068560836f 0x20220dbc81305c2 0x201c40581b7073e 0x207c30185f91022))) (q (q (w 0x201c136839b0bea 0x1e411862f000e 0x6de304860f160d 0x2392136c4830f49) (w 0x12b2206c7d70572 0x142a252ca39146e 0x25ea25fc3ed19b6 0x27c2b6454d81e2)) (q (w 0x182666b84c68b47 0x211a306c7450a25 0x258a333c89b0746 0x1ec104472d8bea) (w 0x217a398c1ab034e 0x29c093476f8f7e 0x8f611e8644814f 0xdb61b689e91971)))) (q (q (q (w 0x9f402380670835 0x289c0c183530a2e 0x1582023c6a90dce 0x274233406783f6) (w 0x1916212841b87de 0x15623d2c4531409 0x27cc3ab853705e2 0x1f7e61a83650df6)) (q (w 0xf34401c5e915a9 0x201e241827a879b 0x204e1c9839f1109 0x1fea40cc1c517e5) (w 0x226e3f688858bf2 0x107c4f785f70fed 0x23863f687f515ae 0xa8c05683a11469))) (q (q (w 0x142c5e985610056 0x13c42b484cd04aa 0x27bc20e856d07da 0x1fd456b87ed18e2) (w 0x319c47087fa815b 0x1fd427887ed015a 0xeec65287e8815b 0xa8e0dd82af0732)) (q (w 0x1f9c61a82c90fd1 0x193c3d086fd0546 0x6ec31b87ff0c5e 0x1ff427784cf0ac2) (w 0xabc5f8859b09e2 0x13a456b85df0c36 0x2b4405688850fea 0x1fda056c55b015a))))))) (q (q (q (q (q (w 0xfb46a242a39a5a 0xe661d187e28593 0x3621d0c6cb06a5 0x14ac50c40d98a5a) (w 0x159c5ca43bb8a52 0x1fcc1cc8bc0899b 0x1f0403e88a48733 0x1f6c03e891089df)) (q (w 0x1f8e07a826c8c6f 0x2b23fac3971085 0x3c43f3488581e2 0x271e66e861c91c3) (w 0x55c5ca8a8b0359 0x221416a41ad81fe 0x27262fa88e6910b 0x1e440ea4a3991ca))) (q (q (w 0x97c09f41d5837a 0x1b3e36788d695a3 0x1ae4503828f0c21 0xa3e07f875b0e9e) (w 0x317a1ccc3990fd1 0x2c1e15f82c318b2 0x1ed63dc81c70f69 0x1ed40ed81cb0fc1)) (q (w 0x55c1b283508397 0xb8418e8d2283b7 0x115458547b5848e 0x2c2e4c881ab08b6) (w 0x2fca5e0c0f309b2 0x211a36fc46f0dbe 0x2ce43e248999132 0x2fc64d588ce9673)))) (q (q (q (w 0x3a0aec32502b9 0x1dfa161c2c3057e 0x17f44664117822e 0x3036548877f917e) (w 0x19e433b85e90c81 0x135c4994641844e 0x1bbc3354c49924e 0x28bc49746ef869e)) (q (w 0x22cc2fa88b4945f 0x233c2fc88be98b3 0x207c0e1884298bf 0x28a651488a0994b) (w 0x1862103c1c3040d 0x272c3354ae995d2 0xf1a4e5c62f14d6 0x40a1e3c1c903be))) (q (q (w 0x33060dc80b300d6 0x22d2514cca71451 0x17fc4584cd78bf2 0x7342b088aa99b7) (w 0x8463c4cdd905a 0x81c4554c799156 0x335c45242079012 0x6ec2b182069a47)) (q (w 0x6ec50a42078042 0x22840ec88ab142b 0x28a20ecc809040e 0x81e0dd81350206) (w 0x27ec6608ca71141 0x159410380e7030e 0x2cc05c806f00d6 0x81e0ec81bb115e))))) (q (q (q (w 0x2142660c021027d 0x2142042c0850116 0x22e02d80d30052 0x329a660c1bb1981) (w 0x27ec4508d2d975e 0xa4428806b0176 0x38404280e70376 0x81e10381d91982)) (q (w 0x6ec10380210279 0x61c0848850840f 0x6ec081813701c2 0x34b40ec806b0042) (w 0x76403682df1142 0x22c0c84109840e 0xd044fd80df0162 0x4ac0ec81bb0676))) (q (q (w 0x4ae2b08ca68117 0x22c45081bb0206 0x2202045c2070212 0x6ec059808b010e) (w 0x424059408b8212 0x21409541878376 0x22c09b80e1030e 0x2160ec80210376)) (w 0x21445089fb0175 0x84084808b05ee 0x858376 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1825580289944514897476308764278790),(3,1116978477884383260),(5,1026919682631073927),(7,1026919682631073931),(8,1139547611097399374),(9,657604719695413264),(16,14564114486),(19,569517707961641409315949715604),(21,100067437764751),(22,118761685377159),(23,116009685147786),(24,120906233110589793607778386),(26,174),(27,512567325562958454493633200154),(31,1819510327235371014),(34,2535548817783202240660741470543901),(35,567608602161276519391595796357003050434577),(40,1139547609419415733),(43,539798683504857145659517730962),(46,1085481322133446801),(48,127008761258150),(50,1053968766440915078),(51,15101075609),(56,7564011842069356322970),(57,37783396371375504784556064),(65,193138594659002634868287946758),(66,6715303973296984735777),(68,129206508986507),(71,127007485730951),(73,113261912318006),(75,2398324455051618361358),(77,37783396411922746716946464),(80,9335174029561080512725),(83,5679292590952196048860084468629521),(86,123709487775768),(87,125359426822348),(90,6973661979718022447240),(95,14362787926),(96,708186330525489717430808944659),(98,819754099772031030),(100,2028471242300489109506482273075206),(101,111838108835818465202454612),(103,846764701413171340),(106,98416425255046),(108,309514329630111447007919161370),(110,36574286124867380446691360),(111,7121294492848293650486),(113,9187564045425673273569),(114,27506309415020548453507086),(119,716158662347989131),(129,716156463526002742),(133,1135044011470029001),(134,29319808829428677921341469),(136,4612122917624928198735),(137,111611974123661),(138,3394610784962370650134),(139,37782326473739374294351901),(140,1058459725174284427),(145,239478555724302879372056982676053456799775627191435274),(146,1693481561385541720),(163,8043618172539943247899),(166,29319808829438023770046493),(172,122407096840672632358789126),(173,9187500967539676381337),(174,37783396389389902958297117),(175,6715331001493094449206),(176,1139539912234213546),(178,1121528814138876109),(180,542278794823679445675146977338),(181,8080601732130087682126),(184,37783396371375504717447200),(186,36574175444400737622622240),(188,623979815102172692073891971220),(189,128657893679200),(190,8043618172539877081231),(192,1666466558878638135),(194,128656686366774),(198,1080990364205138054),(203,871582331471090706600543387680),(207,9150666051479267909830),(208,1121523315976626377),(209,1139547061341741268),(214,29622040279825436784189454),(215,1058470171138973835),(216,118761685901447),(217,309514329630174497402702397472),(218,1540281106246066198),(219,37783101264017565484982304),(222,864778000343957537),(229,711652313672458273),(232,8264843959344669401113),(233,7084252339176946802713),(234,1013415479879106593),(235,1008893188419747873),(236,100066027552801),(237,94905288935630121780789279),(238,12214255646),(241,120410617774219),(242,12215115830),(243,29319698112935438443741216),(245,390660774542806199975480254115423709274138),(251,869298093518168209),(255,15975290227836303171598),(260,117570471193471488694116358),(261,91819019944070),(262,94018043199622),(263,2398324453952576544793),(264,124804368777350),(267,14905419600110310195234),(268,95117554827398),(269,66196658576711426468036742),(276,194620672491619),(280,1324114368224616454),(281,1121523314097250473),(282,1013428126947156118),(283,1044962122311065775),(285,27506309415035391927640086),(286,139104865886381),(292,7870367244415686452791706793541649),(294,37783211944481459865616416),(295,9335174030106943537182),(297,1121515067961319577),(298,9150666051479267893455),(299,9335174030110903435433),(300,1540281106246066246),(301,626470506330030860124707995828),(308,1342130966025822218),(310,27506309415035393538449430),(312,1121523315976560841),(313,76473708761182573218447534),(314,1053944578930204810),(317,262472910368757936162890727455),(321,1116998272919207993),(325,1026919682966642856),(327,106690950599804599530684447),(329,136905372786861),(331,8744535901645330137228),(333,71333560125763489681875089),(334,106390084321065885076029457),(336,117570471175457090184601610),(337,126457662865432),(338,1058459725174530187),(341,1044962122311000233),(342,75264524660125465249964237),(349,224307486441571),(353,8412526042863006523531),(356,127008090284239),(359,139104932995265),(362,963853886832238615),(363,8892168412026620747834),(365,343044507118220237439298888728319677956126),(369,14905473674646081077292),(371,14698496147),(372,10551947455322220896270),(373,112443752373287389384835154),(374,126035128903319903525101618),(375,8523422703179605336206),(376,117269494288329120636485649),(377,118211392684167),(379,7969808679346279465096),(381,2398346975798534291481),(382,103371201177208931308200006),(385,1670883296013762582),(387,12987052816778924777545),(390,614089290961820442122248790080),(392,37782916774043986778521632),(393,8670902071378999722038),(394,139104596959389),(395,123616834470152191827386402),(396,1116992771535577142),(399,123617129618052973334986786),(408,57128423418805974448898184),(409,139104865886413),(410,1008911880251637793),(411,12618009843415447429145),(412,123615100291544634567647238),(414,1008905284121591904),(417,711654509138894875),(418,11806479223652350337056),(420,75264192533143952200892568),(422,6491138615640113003696900110884896),(427,103370795438872269179502607),(428,1085496717980852429),(438,37781108803955435071840270),(440,931039717331005828323848421448),(444,122407096840658888262115334),(445,139104597008565),(446,69823878784447326914666650),(448,86445058993852977741291542),(450,7896044219949998620695),(460,1008911879848075288),(462,14362001441),(464,52174349017582079009859652012376014858),(469,1058459725644292241),(470,76473745650166571388731592),(471,213862125977699),(472,11806479192865622130736),(477,117269494288334069109948482),(483,819708462119526425),(484,1040450275608019079),(485,14794739153262386675778),(486,1139547061341700301),(488,118210990121095),(491,262473514573395310948597170186),(494,3579060206902842753046),(497,14462706763836066160646),(498,118211393167499),(504,118211392708743),(506,8523413693231168536710),(507,8486475169637500305608),(508,69521130730605173451858054),(509,1121523315305160857),(515,2515266406971510306941989988876316),(516,8670996655769617293516),(517,128107534688406),(518,8633940996796946661425),(520,1010270902270517678032560750642),(522,120410886234317),(523,2028466290842674116885172300431366),(524,12175328519692063703115),(525,968387732895555719),(534,1932061834408574990),(535,8634062632476437233868),(544,9335137998015349260457),(547,130306826485965),(549,76171514195260714266558664),(552,29319845736435318991872026),(566,7932964726946336424000),(570,126458871267424),(573,616564265231091863081573466134),(575,247614305056154502556540813318),(580,12470404365078758055954),(585,8523368657784717525126),(588,8523382168583599734931),(592,571996609764109550677930729494),(594,75264524642111064458494120),(598,1121528813870399654),(599,19647258443765338347929626),(603,1396148323836420134),(607,8523413693780991590577),(609,9002979499001490104468),(614,13651612981694099316791),(617,122408203798455938494070850),(626,37783211921946417352228890),(631,7600878292668978028559),(637,981902930159517831),(638,9335110972568892022937),(639,1860019085455581222),(640,1085496718249287885),(641,76473745614134474224230584),(643,11806208973588706598929),(644,8080583695185146691626),(645,1040455773166624934),(646,1058470171944542378),(647,29319845686869884500394006),(653,12987070831177367224352),(658,13651113082135461191735),(659,792729752825061391),(668,123314123386407213708361757),(671,27808651527870649867649038),(674,963870386419859479),(675,125908511481958),(678,86441553675610017862246425),(679,1085496717980950733),(680,9335174027361922941128),(681,503638508511075218679651362702857299361826),(690,1026944423790117017),(692,1917155),(693,1884387),(694,127008023109774),(695,203424282624101),(698,5801393134317497642352485331558432),(702,1558296054712688666),(711,9298086833846011830353),(719,2454431560583041301546289728946210),(721,1040449725315539103),(722,13282160193960348811304),(725,132506654736553),(728,810742502202146832),(731,139104932765884),(732,8892398125847945208020),(733,76171477306278366437531848),(734,11584825526706189361181),(737,129757943210096),(741,512567021486829127518774353942),(748,14698078355),(749,118211795427475),(755,1058458625931321514),(758,119861331779730),(759,846849518089030855946956030024),(760,1135037413930401964),(761,1135039063399170220),(768,129207784546474),(772,75264635322574959376261330),(773,128102769434758),(774,1932094823784398922),(776,10551929453568162258958),(777,27808651527870649867649046),(780,120410886275274),(784,12617969311018801094687),(788,67133518578305132504567109716080394274),(794,1843289),(795,9150512881256066441231),(796,139104396075184),(800,1139543210299195573),(801,7563957791726800871560),(802,8670956121173276352647),(803,136355885252788),(804,9298280541963484332243),(812,1035926881885814886),(818,849264650346164774728439889952),(819,16643981342),(824,75264524637605818181296335),(830,1035948325181448397),(831,14351864145614343323654),(832,13892771975),(833,14499438098204019736582),(834,14315123789751604543522),(835,14942159955973048975366),(836,15089733908562725388294),(837,15089887040847405711394),(838,129207314784410),(839,3449143),(840,139104597057693),(841,3514655),(842,3547451),(843,37782916774058281973399612),(845,837768498281513018),(846,3481873),(847,7600896314770914394139),(848,3449113),(849,3514649),(850,3547417),(851,188022327369750),(852,3416349),(853,8892109854235006476430),(854,8855274911783164182555),(855,8855301933380123099169),(859,1121530462063755417),(860,3547423),(861,14499591230488700059682),(862,14647165183078376472610),(863,14794739135668052885538),(864,14499591248083033849922),(865,1783487032204247118),(866,65289410557456870878118033),(867,3186983),(869,32040223802813787805122570),(871,7600923335263932129311),(872,277328793864097631546246447120),(873,14362820694),(874,1085496717980590253),(875,129207314858189),(876,26296202859679909463449614),(877,1058472920723677391),(879,29319845682366284872990737),(881,3547447),(882,1445688469694636058),(883,3416379),(887,37783211994004011390222378),(888,711649014735487006),(894,3547457),(895,3187043),(896,16175169709),(897,1765472633694765134),(898,14647165200672710262850),(899,1819515829223211086),(900,14942313105852063088706),(901,15052993570294320398402),(902,7600761199081552486428),(904,7084369466307731963937),(905,3219811),(906,1121516168412782793),(907,810742502202261534),(908,864790096045736000),(909,1139539913509036205),(911,3383631),(912,123709488177312),(913,3481935),(914,616566985867709920896671506464),(915,132506654941360),(916,3187027),(918,136355146301553),(920,7890565457472423925014783756255249),(922,29319845736440270485192726),(923,981903480452669641),(924,3514711),(926,136905372786864),(927,1292583126337929242),(929,129207784562827),(930,3514715),(933,8264979100320718872634),(934,11806461178465904492561),(938,13892698187),(939,3514721),(940,3252579),(942,1040449725315375251),(943,1080944184179867760),(944,702641815480746012),(948,1116972981198831736),(950,1139543212648366256),(951,614091105937131996633853861981),(952,6936791011218813042841),(953,122408351372412926619615298),(954,1040450275608043655),(955,1053922586415644778),(956,8892141388779454971934),(957,3579064710499651502097),(958,120410080518283),(959,128656686399546),(960,16108044462),(961,11806208973589243494429),(962,227056936566834),(963,3416435),(964,3449203),(968,15100747921),(969,56825306493165181198278795),(972,3088737),(973,129207314391179),(974,129207314800655),(977,1950094376806252576),(978,217903744039531901117022855194),(980,37783211994006760236449824),(981,8043600154838469697559),(985,3383667),(986,6368939089060496851081444188414001),(987,1135043459364593742),(990,4464634531228745654297),(991,139104396075189),(997,16108044518),(1001,9298275989428407902297),(1007,528139004677211781937263213393462801203217),(1009,27506309415035393538449433),(1015,9150404801458388541468),(1018,128655813328926),(1025,9335169526511208865992),(1026,4612231004014038671389),(1027,262472910368780454161027579935),(1033,1499200),(1036,10551893411576533925905),(1037,810742502202245148),(1044,76473708761179824573808840),(1045,1121528814205984944),(1050,8043708259925788049435),(1051,6494042131851751071879),(1061,9298140884736309698590),(1062,128658296782878),(1064,819735405792378934),(1066,837749804301860922),(1068,864771402066083904),(1070,132506654679185),(1071,9298276025712023183453),(1072,963869287847886934),(1074,981864992377716826),(1076,1008886590141939808),(1077,3383607),(1079,9150512907648506642489),(1081,139104932921525),(1083,1135039612953886923),(1085,1121523315976298665),(1087,1135006073687965820),(1089,27505460738705563997962269),(1090,1013393482733314071),(1092,16980058293),(1093,104878779373510317423648799),(1094,139104932790453),(1096,1139544862318485692),(1097,9298240006267967209642),(1098,129207314800782),(1099,9150422813659485626426),(1100,9150296712870456139806),(1101,131955221004312),(1102,7896134288640320413774),(1107,74962293200719308108980422),(1120,9150593984536695742522),(1132,103371201321342811081539606),(1136,6862873374452841963543),(1152,4340945741489597362302450498011150),(1158,16108044494),(1162,8043744286519219970071),(1163,11806208971389213605905),(1164,792352958149339777467081490464),(1165,26296202859679909463449626),(1169,14020088509750865256508),(1170,9298167937122211668057),(1180,11437373169657520111647),(1193,1116991675178483832),(1195,113260301787166),(1206,134704805863570),(1207,16108011726),(1208,16108011694),(1209,3383583),(1210,2629919),(1211,37782289539703984942719001),(1212,9150593972441799458873),(1213,10551947470165694996502),(1214,113813010899089),(1215,1589806406348177440),(1216,1292568830941724704),(1217,3449209),(1218,3088705),(1219,72846488039983529633185824),(1220,8264979067335235330075),(1221,1026940026482163865),(1222,26599578134303431016497166),(1223,36574286124865180886564896),(1224,710606902247952746125117874198),(1225,8486484160886587252763),(1226,8782716688776668839248514517295126),(1227,3088695),(1228,8634058125027780444298),(1229,3383611),(1230,8855148803293056737310),(1231,129207314825423),(1232,15705358542),(1233,9187564043225576104141),(1234,136905372328105),(1235,86441553801713007995387935),(1236,708131022280062442320593084447),(1237,8855301932278463569979),(1238,13892116495),(1239,8301899611168835903519),(1240,187),(1241,16108011627),(1242,10551947470165694996494),(1243,86441775180659589822799886),(1244,132504641470633),(1245,11437526296992653131814),(1246,1053962173465329862),(1247,10551974489564368805902),(1248,2629947),(1249,1445688469694595114),(1250,309514328670813196232205615135),(1251,72846340961487381637677238),(1252,131954281111616),(1253,517249969361679782842093185660525251887132),(1254,1121523864993988761),(1255,19647258394216945615552526),(1256,3121505),(1257,139103993176252),(1258,1058472920455176397),(1259,1670904189352116284),(1260,11843354684208932642848),(1261,1445708812874547232),(1262,309520072249192106574746091552),(1263,1139547611097555175),(1264,37783211917454912755327005),(1265,3383643),(1266,240188176272882659873069162527),(1267,2842939),(1268,2580767),(1269,1134987379708313724),(1270,594245071879327059109264850984),(1271,127008023109834),(1272,68916852360328629752225946),(1273,29319845722916825407553568),(1274,36574286156372784414244886),(1275,129206509478086),(1276,2629943),(1278,26297162157928486757777430),(1279,2072805),(1280,3449175),(1281,1292580927314640918),(1282,26599578080272879938953242),(1283,3383639),(1284,3088727),(1285,2547999),(1286,7896026205551691227270),(1287,1121528813870096557),(1288,1396148323769171990),(1289,9150593984536427307062),(1290,123707272380449),(1291,3416445),(1292,14315123807345938333762),(1293,131955221053470),(1294,113262583488576),(1295,131955221332032),(1296,1080966172666945587),(1297,18136064257745605194104854),(1298,1414163272303042586),(1299,3416411),(1300,1008906382692761633),(1301,1117027412192166038),(1302,6715326496793754263686),(1303,131957100593242),(1304,139104395829424),(1305,7859263322892843270280),(1306,7637843854910089724038),(1307,124806650757288),(1308,131957100380224),(1309,2398324453952106733582),(1310,131957100101662),(1311,126457662914590),(1312,128656686170142),(1313,1135009371148263485),(1314,9150566931049000927325),(1315,9298212941231439749181),(1316,19647110820264355939139598),(1317,1040445326933483655),(1318,70728027169676516144496746),(1319,9335137998015148269772),(1320,262466865186225991416331452422),(1321,120410080764061),(1322,16108044391),(1323,37783396384898398025883670),(1324,132505715417264),(1325,188574029594674),(1326,8671005662968670707912),(1327,16980541613),(1328,1053941280395296874),(1329,47524667728132812164930309793295630367),(1330,29621708116834920073412634),(1331,3039553),(1332,176479401689138),(1333,1711436585998450748),(1334,37783211921949166198521888),(1335,3039543),(1336,7969898772231695442056),(1337,27808651491856696255627278),(1338,144296673199045706213600313230392679481376),(1339,1026919682631098536),(1340,1135044010866049236),(1341,1139539913442271447),(1342,1693481561117065272),(1343,1693419986251063352),(1344,1135043456143368222),(1345,927840490828922958),(1346,128656686448704),(1347,9150639008432972570679),(1348,1666400589724663858),(1349,3039519),(1350,1396148323836420118),(1351,1860019085455581206),(1352,1445687919737495574),(1353,131953140301878),(1354,94911671576630870917136428),(1355,968367938397724810),(1356,6863008486290155315225),(1357,1414162722278686746),(1358,131956428595296),(1359,129207784136843),(1360,792356587177400500631468638240),(1361,1139543212648317098),(1362,203426093613106),(1363,86749762019726339124682778),(1364,139104597450987),(1365,7084369466306188484638),(1366,1666385743700254775),(1367,139104865689773),(1368,1040455773166362759),(1369,16980082805),(1370,131957100642400),(1371,16980476085),(1372,134704537428114),(1373,132506990731465),(1374,37781108803955435071840278),(1375,16175136817),(1376,136355147006072),(1377,1058466323049865370),(1378,13282160193960348950568),(1379,1058472920522350799),(1380,127007486189710),(1381,136901546647641),(1382,7084252354570109820987),(1383,57491484122092335728539755907505143818),(1384,70427898747188300177637512),(1385,118211393175753),(1386,1117025214578606280),(1387,1026944424662982860),(1388,15100780697),(1389,15100797085),(1390,1121521666642092236),(1391,1040451375120064665),(1392,128656686120984),(1393,13872496542762007986201),(1394,123617277192009961460531234),(1395,123315045737123898500644930),(1396,120411087618250),(1397,1058470171944280203),(1398,12987052816778052313120),(1399,1058466322848080019),(1400,8412683683694915035271),(1401,129207314800838),(1402,136905573990569),(1403,1324114368828596230),(1404,10551929440923711389721),(1405,27808651491856696322809878),(1406,309504657042854804172140847118),(1407,1121520016703504534),(1408,1040455772629491847),(1409,1053962723422486732),(1410,16926990841650492131688462),(1411,475423383278404302773246763041),(1412,36574286084320138514333728),(1413,240186967199484584104573526038),(1414,1026944424662892697),(1415,1139547609419391129),(1416,16174096433),(1417,13873036977466138624049),(1418,931027632500050764523907579929),(1419,29319698112917294823981078),(1420,8296213655892576140887563882840074),(1421,10551803340134145040406),(1422,1540340480075300951),(1423,564565645462391544464620978314),(1424,1040449725517127830),(1425,12765709902292852490266),(1426,1324114368224616471),(1427,55616380669045303061651592),(1428,190773052850258),(1429,916177786918906049288787607570),(1430,1139539913509396685),(1431,1139539913509298381),(1432,1085496717511073962),(1433,4665484103398464278813431497490446),(1434,12654858277971051143182),(1435,16926990841650492131721238),(1436,9150449851753615007760),(1437,1062978719373934731),(1438,19647221500728248306376718),(1439,129207314800787),(1440,139104865845465),(1441,130306826412186),(1442,309517654397557380915957006361),(1443,1121523315238314134),(1444,118761685926023),(1445,13893189703),(1446,129207314800775),(1447,120410415939723),(1448,9335137998015349203089),(1449,1843233),(1450,1121530462734844057),(1451,277331515939561726010775109666),(1452,1035945575932575944),(1453,1666395640982552619),(1454,616567892894588977933727752392),(1455,16711950551),(1456,8855419025868774957083),(1457,10884029392041627942946),(1458,10551929453568162258970),(1459,136904768684089),(1460,1121523315976634537),(1461,111830250545357214578073655),(1462,8560329705974532849870),(1463,1121528813870317752),(1464,1121530463808970968),(1465,269902967976462551764787347462),(1466,517249969260297448407461202620828797698114),(1467,5132014178744612506526785484234889),(1468,20771215915288153484462613428554760226),(1469,123709487783969),(1470,129207314825421),(1471,8043618185727237677083),(1472,12765561280205473407007),(1473,7563885732483294199953),(1474,9334867740801054752921),(1475,113643491624268673533354039),(1476,792721505616273543),(1477,74960116241692341310070841),(1478,8855446079355061403737),(1479,11437373169657520209951),(1480,1080962878159519856),(1481,1697892797673570336),(1482,13651032017342168522807),(1483,37783396389387154447810586),(1484,9298212975316300472413),(1485,132506990280809),(1486,9150422813657874776121),(1487,864778000343506977),(1488,1121521666105204940),(1489,35062206468091818094813210),(1490,12765556771658043711519),(1491,136905372827879),(1492,1540350382927732823),(1493,1139547611097522381),(1494,10551974491763392094230),(1495,15100780689),(1496,8265069192108837552161),(1497,72846488039968136470396960),(1498,129207985717422),(1499,26599578080275080573018134),(1500,86749319432977109074837529),(1501,128658297012282),(1502,12765556774406822780959),(1503,1044962121573015718),(1504,29319661214943689786515481),(1505,4612231004015582208029),(1506,11806353092076122865689),(1507,981883686357368922),(1508,9298140900131283918875),(1509,7600923335263932358715),(1510,1040450275608486038),(1511,114860719424487787185266717),(1512,8265123232005697019962),(1513,72846414748459278966317232),(1514,8043618171432042995739),(1515,8670987639219748421766),(1516,7896044216647773003834),(1517,103370795438902506085302294),(1518,17833722122367609568706582),(1519,277331515939597768003812868140),(1520,76171182131347190535807180),(1521,130306826453197),(1522,1058470170803470504),(1523,11585046203638290464813),(1524,13873091020661667110968),(1525,103674723629439686550159392),(1526,8043618171438351753274),(1527,8855148809893817745441),(1528,8855301948774091194429),(1529,10551893412126692392977),(1530,1121521666105114777),(1531,277330306866150144393750085666),(1532,1666395640714379335),(1533,188030850195478),(1534,138554170458236),(1535,1878069771875745852),(1536,138553901826172),(1537,86446276168209071780134943),(1538,128658296766492),(1539,931024605758134528723592339478),(1540,128658297274458),(1541,8486484127351483146333),(1542,97024931028144268918579222),(1543,131956831895610),(1544,14698561563),(1545,131956832206944),(1546,14698496027),(1547,129207314800723),(1548,75264524642109967228846280),(1549,9150666047630171045977),(1550,7708108006276379231926934898696224),(1551,12765709898993713274909),(1552,981871590654828571),(1553,139104865845460),(1554,3039579),(1555,12987016787981636984849),(1556,136355549855864),(1557,139103993151661),(1558,9298240006262598221958),(1559,11806479192865622130720),(1560,864778000075071521),(1561,120410617389203),(1562,11806479192865622065184),(1563,981903480452710598),(1564,16108011703),(1565,139104932552885),(1566,5131749237812957813606754799583254),(1567,56825306493165181198278796),(1568,8486367051903113371681),(1569,58034269170230913495998497),(1570,128658297061440),(1571,203424885522482),(1572,9150593986729276547159),(1573,1040451375187288265),(1574,183),(1575,126457663143994),(1576,1085494518957662409),(1577,139104395567261),(1578,139103992914077),(1579,7084401006901038776476),(1580,131957100298294),(1581,1558357077675171922),(1582,7600923336368410181665),(1583,131955221282874),(1584,76473450457222097026097367),(1585,1974501),(1586,71032804631086303169601739),(1587,74962293205221808694550735),(1588,1058470170803429519),(1589,11806208973589243486237),(1590,1044962122311327951),(1591,7505368117057443985594019069214804),(1592,128658296733720),(1593,15101263905),(1594,75264524642109967430238414),(1595,123709487841433),(1596,819742553624281142),(1597,9150593972440189042721),(1598,12765561280206010277919),(1599,9297870661063897899023),(1600,27808651527885493341773846),(1601,8634085138372831223839),(1602,8043645194133748531233),(1603,8634085138376321482785),(1604,8043645194137707954209),(1605,7600923336367873310753),(1606,128657491869786),(1607,8265123235304366096417),(1608,126457663193152),(1609,126458468614234),(1610,75264524651112766155096154),(1611,36574286124867380379582496),(1612,1008911880251736097),(1613,128657894522976),(1614,65289927079803932852248712),(1615,27808651550403491478626326),(1616,3894655970672827581642032573849633),(1617,777474102996887604790609461278),(1618,8633787881006215995425),(1619,8264961087019841667105),(1620,138554170261628),(1621,65288488220254285113467015),(1622,193),(1623,1040451924875927757),(1624,96768433111182),(1625,309512515282083774287235506190),(1626,4464503917492159569945),(1627,12986944727088460570656),(1628,10551803340134145040398),(1629,1012672734756945604285275889698),(1630,9298167939323516395550),(1631,968379483605401633),(1633,26297162157915291007500302),(1634,26296313544650700127199261),(1635,26296313544650700127199258),(1636,1558295504688332826),(1637,16174686377),(1638,159),(1639,27506272395444807218233375),(1640,1414190210337841178),(1641,12885426230),(1642,27506087995559712257204238),(1643,131953609793590),(1644,12987016787981905428497),(1645,126456051654710),(1646,6715335505635698810897),(1647,123314123386405015691821122),(1648,124528251295934270784405529),(1649,8892389089508141793334),(1650,9150449853955188408377),(1651,8855419042361449373723),(1652,277331515939638287204440408098),(1653,26599578080275080573018137),(1654,9150449851754554531870),(1655,76473745654670720771915854),(1656,37781330205429911982964758),(1657,9150666030035837517881),(1658,7121235930108675588232),(1659,26297162157928485549760526),(1660,1008911880251703329),(1661,12618009843414642122777),(1662,1860034480363323414),(1663,63145347823020697107979014712485896223),(1664,309514329630048393312789061646),(1665,113812742463633),(1666,9039958558841371214028),(1667,12987052816778924843040),(1668,12987052816778589241376),(1669,120410953392282),(1670,96718677800160054364004384),(1671,564565645203929936007949082760),(1672,9298140911124588765262),(1673,8356976724428044529208138765180960),(1674,136354878570616),(1675,27506272463000450896314394),(1676,131956831944768),(1677,138553901154417),(1678,138554573111420),(1679,8486322015906839584791),(1680,1121514518809354390),(1681,131955221250102),(1682,9187564042676491477199),(1683,4464634533428104454169),(1684,131951999377438),(1685,131956831666206),(1687,131957100331066),(1688,124528251295933721028591641),(1689,8043645190834743615543),(1690,105563720744993),(1691,9335137998015349252265),(1693,8855148809891133005857),(1694,9150296712869919252510),(1695,12987485177736650776608),(1697,72846451646456524242100439),(1700,4543710409148386094868209466605594),(1701,113260167569436)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2404126 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x644074807107b1 0x1c60ec81bb115e 0x37c45081e5194d 0x2202038c1d900e2) (w 0xdfc4508ca70122 0x1c406280e7187e 0x37c0cd407183b2 0x329c42888a101c2)) (q (w 0x6ec038815f00b6 0xec01c803d03b2 0x7645d780850156 0x22e5d781d880e3) (w 0x40a048c06f0ac9 0x57c0dc812901de 0x6ec06f88a1194e 0x21401d803903b2))) (q (q (w 0x40a055c08b00e2 0x57c0dc81290f26 0x21401c81d90376 0x22c51480ab00e2) (w 0x6ec1cb8cdc80e3 0x31e2042c0710f82 0x214450871103c2 0x22aa038c0710f82)) (q (w 0x1c43f28a15078e 0x3b45e6854480e3 0x22e010855a810b 0x2ae45885f71169) (w 0x23444628ce5192d 0x113c32b801081bf 0x15ac55189a10c2e 0x19e45078291051a)))) (q (q (q (w 0x3be11e8a5f0bd6 0x2332081cccd0669 0x24bc40f88e51106 0x4a62cd86548213) (w 0x235c095cb930ca1 0x4aa0afc86f1222 0x2c94184412b864a 0xe8c62041878616)) (q (w 0x6e60dd85611276 0x1fdc0088a3117e9 0x251c192832312ba 0x6e61d381b883b3) (w 0x7640f2c39f1161 0x2ccc4d68bb683b3 0x196461d83a31196 0x22c407780f5134a))) (q (q (w 0x1fdc48e81d9073e 0x251c5188bf51742 0x133c4d080350372 0x7664ac85fd0022) (w 0x2a3407883a31081 0x30ec0f288cb006a 0x6e41db86f310d6 0xb041628659055e)) (q (w 0xd416788e303b2 0x238c19181e48373 0x6e401a87cb059e 0xe2433d41b98f96) (w 0x232c496810d103a 0x30ec49d85e90cfa 0x1fdc2828bf509f2 0xb0432c863d0372))))) (q (q (q (q (w 0x133c0ec82af058a 0x251c167801111c6 0xd42fe87cb1342 0x17ec458410d92b2) (w 0x29042fe8c828373 0x70c3b041d99762 0x73400941e590d2 0xb2c01a420790d2)) (q (w 0x7460ef81d0847b 0xe640e881d311b9 0x74e18d8c2e83a3 0x1dcc18c876b06e1) (w 0xa3645b88a3115a 0x2272148c2cb0e79 0x18bc3de42cf8bf2 0x25ac65a88d285bf))) (q (q (w 0x1a6a184c8b90ffe 0x29bc5ca4371867e 0x275c5b543c7896e 0x2dc417c84a48acb) (w 0x185e16282c116de 0x250232bc2570691 0xc941d9471190be 0x1fec2fa87f88ec3)) (q (w 0x25940db893c8f27 0x18bc53e47bd8bea 0x306463a810a8fcb 0x290c56688ea9103) (w 0x22763d38c1c9107 0x1d8241fc3a3107d 0x17dc2e1491d93b2 0x88432c857b0af2)))) (q (q (q (w 0x252a2bdc225044e 0x17e42fa890917c2 0xf561ea8577129e 0x170e19284d702e9) (w 0x120c4fe80ff107d 0x24ac484854710c2 0x22bc17083d50bf2 0x8ac1ed8bb5046e)) (q (w 0x15e42bb85930b22 0x27fc4648c63129e 0x15fc11382250442 0x17d44a542218af6) (w 0xe6c631894f0442 0x310c4344221806a 0x12e45048654844b 0x25ec0ab873e844f))) (q (q (w 0x5ee0bd893a846f 0xf5602c80630325 0x8da2a3c1cf11cd 0x24944b545778826) (w 0x220c52188ba8af3 0x35c340811c8af7 0x17dc496473f989a 0x6c408d483f9262)) (q (w 0x1cfc26080d7189a 0x220e1cd8a3490c3 0x172a0f7c1ef0325 0x21a44f588550a5a) (w 0x172e4418035054a 0x2194152c2a50069 0x10a40c645cb8b96 0x1bc2441c2c908c2)))))) (q (q (q (q (q (w 0x7ba152c5cb054a 0x10a4233805b00aa 0x15410386f080ab 0x220a02ac33503ae) (w 0x43c02a82a51552 0x35c4b680ed10c2 0x13042628c370956 0x2aa40c640558e7e)) (q (w 0x104c1ae869683af 0x173c2e9835b0baa 0x184c640814110aa 0x21940eb89eb0a5a) (w 0x84406a849310d2 0x3b40878a970de2 0x130406b896d08fa 0xfc408d40d58e7e))) (q (q (w 0x35c62680d503af 0x2e206ac0550e7e 0x9401486770772 0x960dd811b19f2) (w 0x21a40f286911885 0x96012810f0de2 0x119442a807714e5 0x8442e983910826)) (q (w 0x219462189eb0a5a 0x43c54b86f110d2 0x15406a802501da 0x313439f896d098a) (w 0x313406b81d701ae 0x15408c80550e7e 0x1314579873f098a 0x131423040258e7e)))) (q (q (q (w 0xe6c45e40558e7e 0x35c340806481ab 0x154213802f0a16 0x15639f80250ad2) (w 0x46649a823711a5 0x46e4548237113d 0x30dc1e980251379 0x15439f84c1098a)) (q (w 0x6ec1ea8c98804b 0x1cfc260855a80ab 0x186a012cccd004a 0x18bc2bc41d78532) (w 0xf620f2c6510caa 0x8844c541ef8442 0xa661108af0840f 0x2c7a152c22115ad))) (q (q (w 0x8845ae435b8442 0xee61108adc8723 0x3a1eac2211619 0x884005400f8442) (w 0xf6611085508017 0xeb21f8c2211741 0x88452743ad8442 0x10a61108bf4884f)) (q (w 0x29da1bec22106f9 0x88441444938442 0x13161108c608983 0x319a2a8c22113e1) (w 0x88463245798442 0xa2e110828a8b97 0x140a340c22119dd 0x88427e45038442))))) (q (q (q (q (w 0x38e11080e289fb 0xbba348c2211a85 0x88415642ef8442 0x96e110825a855b) (w 0x1022252c2210949 0x88416144098442 0x1cfe1108b768587 0x2ba048c2210121)) (q (w 0x88468740af8442 0x88611086169053 0x3fc63589751635 0x3fc5fd41c18382) (w 0x17f4476461791de 0x220e1f882c890c3 0xe8c41948af9346 0x1ce435380ff1193))) (q (q (w 0xf14170862b0f16 0xd445e89098786 0x335447849259362 0x11940e78caf00ee) (w 0xf04279820711e6 0x24ae16483ed0786 0x1fac03b82e1012d 0x22f449288ef1256)) (q (w 0x32b446a88611362 0x249447783ed08ca 0x218601a88c910c2 0x352492c1670329) (w 0x1a9c39d86b91636 0x133c05346a781fe 0x23542ad8a3b0646 0x1a84391845d072a)))) (q (q (q (w 0x71440c86b30d6a 0x22145d787c700fa 0xf041df8ad90fd6 0xac418e83a0814f) (w 0x141c48b8c6b06c6 0xe5437386f311aa 0x51465c86b112e6 0x1f40df839b117a)) (q (w 0x342a001c00311ea 0xbec47888ef0282 0x1fac1ba89770d4e 0x7e42dc88ff11aa) (w 0x187431c81bb03fa 0x1f1c16585610c36 0xf0c053880f0006 0x2352001c86111f2))) (q (q (w 0x1ed461a40a7872a 0xe5446a8365185e 0x18ac3c686fd0d2a 0xf0c47a83c505c2) (w 0x7e6430839b117a 0xc941db82af0c71 0x1bcc3d98aac83fb 0x23544ef88fd03fa)) (q (w 0x22f40fc88ff072a 0x23e41e183c50736 0x73c05341f990c2 0xe00188f303f2) (w 0x9ec47786db11e1 0xf0c1e282e11212 0xc476886111f2 0xf14556400381aa))))))) (q (q (q (q (q (q (w 0xf045d240a78786 0xc44341f98786 0x20cc1d188868007 0x268c5a040038006) (w 0xe8616485dd084e 0xefe2128c691129 0xefc47881f91191 0x1e2c3a285ff11da)) (q (w 0xc2b588f7014e 0x23e20fcc88701aa 0xc47b81f90bf6 0x7e627882c88007) (w 0xc47d85f711ed 0x3543c580a6877f 0x185c46440a7910e 0x3560538739110e))) (q (q (w 0xa921e0c3bf0ada 0x1f1c61388f313ee 0xf0404f80951066 0x1d5c443800311f6) (w 0xb2426783ed014e 0x20ca1e0c3bf01aa 0x1fac2d18077137e 0x13c427c846511e6)) (q (w 0xfb41e08569033e 0xefc00180d50592 0x29e0538693110e 0x23ec05385f911d9) (w 0x34fc60e40038006 0x3561b185bc814f 0x67e210835b0a41 0x27ba1dfc5230856)))) (q (q (q (w 0x221a1e0cac70b96 0xe00188a3073e 0xf0e03f81550351 0xf160d389750765) (w 0x2fda2d1c9810351 0x16f632a86530c66 0x165a2e5c63f03dd 0xf24017835b0b52)) (q (w 0x1322017cb4907e6 0x122c0f7435b899e 0x148c17381768c2f 0xf461e881ee8c67) (w 0x17dc4828b211275 0x20c2350c93f0bf2 0x72c3f487c5038a 0xb6e4ce82da8397))) (q (q (w 0x6cc1db8a990fcd 0x6ce28d875b0dfa 0x14b428d89d10cd1 0x7844bf8cd88d4f) (w 0x1f164fb82068d6b 0xe2c14d47c787da 0x28042298cfa8537 0xa3c50d47eb8d66)) (q (w 0x1efc12d480f8ab2 0x102e2058bbe84b7 0x206616484f904a9 0x7c464e825d0271) (w 0xb8a12ec0e109e6 0x10ec02682890d0e 0x60c33780c70032 0x285c0d38c1f0a2e))))) (q (q (q (q (w 0x1bd44b989e30d52 0x31e00185350de6 0xe544738bf105f5 0x34846794183908a) (w 0x1bcc5b28c6b1242 0x354376899b0d26 0x1fec1ca88e71a76 0x36c06981410306)) (q (w 0x59c410816f108a 0x22d40b988cf05c2 0x5be3c887d881a7 0xe7c0694173927e) (w 0x6fc0b940d3806a 0x20844228bef0386 0x2e3c4cb865282e7 0x24845e087fa8387))) (q (q (w 0x2af2144c93f039e 0xb8e422882102e6 0x256a17dcb3f0f01 0x159c2c3822b0b2a) (w 0x4ec315830f0c16 0xf6c26787870d1e 0x33dc4c686b10d66 0x24fa21dc0ff0c22)) (q (w 0x19e35781cd00ce 0x34423e80090876 0xe8c42284911242 0x2e32004c7d901ae) (w 0x7144c684cf0ab6 0x1b62068c9210ff6 0x344004831b00ce 0x211407f847d0fb2)))) (q (q (q (w 0x2624889210746 0x25444a82ef0f95 0x7ba004c48f0012 0x1f2c291841d1592) (w 0x123c0048077112a 0x233a004ca9301a6 0xe7c45a82e10736 0x33c2004c2fb0012)) (q (w 0x19e19180f1038e 0x2606980090a41 0xa5404881130a45 0x3840f881950326) (w 0x3540fd88e68123 0x2c6c35886e70ac2 0x244422882102e6 0x2464d888cf01a6))) (q (q (w 0x239c3ec807d012d 0x243c2b081f503e6 0xd2068c8b505c2 0x1fec06886ad0306) (w 0x22d417080ff0122 0x26c44678009189a 0x26fa048c921108a 0x22d440787eb08aa)) (q (w 0x2e340e488e70726 0x211448787fb0512 0x7ba068c93f1242 0x44e29086d7091e) (w 0x196c17c8c551721 0xf3c2d6866114f2 0x25bc48680d30226 0x27a406a41738012)))))) (q (q (q (q (q (w 0xfec0b94183975a 0x60c410800912de 0x133c60d839511ce 0x26c446782e1127e) (w 0x5ce01a892101fe 0x73c0d58455101d 0x12ea0fdc0ff1322 0xa262298455166a)) (q (w 0x5cc0fd839511cd 0x24fc4908845121e 0x2401a809101a2 0x24462688b48123) (w 0x24424885208123 0x2a443c1409181a6 0x246666809081a7 0x5ce29689db185d))) (q (q (w 0x7ee3b089750c21 0x10214ac7870a49 0x10664e825d0e42 0x9764678ce717b9) (w 0x7d447383231362 0x22142b081bb0ff6 0x211462688b515b2 0x48a0fac091199a)) (q (w 0x1e437e86b90d4a 0xc0da80e50e76 0xe544d58a2481cb 0x7d45b0839b119e) (w 0x1b9c0488ccd108a 0x7d45b081a70d62 0xd466688450122 0x2fbc0df816e85df)))) (q (q (q (w 0x21140fa882105de 0x13cc2ad416f999a 0x5bc07f8921110a 0x13220b7cccd108a) (w 0xc26941bf820e 0xbbe001868683eb 0x2c6217dc0030d11 0xc203443b8006)) (q (w 0x114e0018704880f 0x1c221e5c0030795 0xc50c44d38006 0x182e001870a8b2b) (w 0x19fa343c0030d81 0xc341467f8006 0xde600183788d07 0xce2344c00314e9))) (q (q (w 0xc2cf43398006 0x1aa60018bde8b3f 0x2b9a360c0030ee5 0xc02247058006) (w 0xa8600182a0808b 0x14e2104c0030411 0xc00245398006 0x1c260018b74800b)) (q (w 0x48a0acc00302b1 0xc66f41238006 0xbc600182f08e17 0x7aa041c0030105) (w 0xc39841eb8006 0x1cc600187de8e43 0xeea3b9c00316f1 0xc4e543bb8006))))) (q (q (q (q (w 0x1f7e04c875e8007 0x1721a5c34b0da5 0x5fc5ea405d8736 0x51e0ce814682ff) (w 0x2f0236fc1cd0dbd 0x71407247eb8392 0x7164d7833481cb 0x2d92407c099169d)) (q (w 0xeb2419c0ff1406 0x3fc62c43ad882a 0x17d440f4861947a 0x23346868962910f) (w 0x228e4b288b311ca 0x1b8c1d9830b1141 0x22f625e873b0dfa 0x33da407c80f0069))) (q (q (w 0x2cfc5eb48c988fa 0xb9c4078211101e 0xbce04e82f291ab 0x25a2476c325180d) (w 0x7840f348ef8bf2 0x15820f0c0a30b1e 0x88439e41e783d2 0x1ffc0ed87f083d3)) (q (w 0x23ce4e18c3491e3 0x13e1a7804f06a1 0x1abc0e78baf127d 0xd4647388451a76) (w 0x18ec5c8825303dd 0xe43af4253961e 0x7b409c813d01c2 0x1abe37283b48273)))) (q (q (q (w 0x239c5f886ad1a76 0x3c412e46e5919e 0x171c1aa48f58646 0x171e35882370dce) (w 0x2fc07f8b650906 0xc044b085691032 0x15b436948f785c2 0x233c170891b11f3)) (q (w 0x12c36548fb99ce 0x10a4129865e91fb 0x15ac38d826302c2 0x3b427c813884a7) (w 0x1a4c5b281a70da6 0x6bc12983550dda 0xb841b28bf112d2 0x1fec2b58ce7119e))) (q (q (w 0xc04679831b11ea 0x12343af48ff874e 0xeac26481ef0086 0x13e438a82f30106) (w 0x6436980ed01ee 0x1a4c0d48b65034e 0x21d447f8a250dda 0x1fec2278ce7119e)) (q (w 0xc0467980a311ea 0x23fe4ad8a55074e 0x15a43e588191219 0x246c36988f50ff6) (w 0x242646782e119ce 0x11f406c8aff0d41 0x116417d85190822 0x6417085ff0786)))))))) (q (q (q (q (q (q (q (w 0x69c07b80ed0352 0x243c2b688fe81b3 0x9e415887d901b2 0x1e243a2893110ea) (w 0x1b4c03b87610dd2 0xe9c1808cf316ca 0x266c37983b3063a 0x1bb434981a9006a)) (q (w 0x339c46786af144a 0x104603c82a081b3 0xc7406c86850da2 0x6a40d383b30642) (w 0x1bb44cd86930de6 0x21d44a68a250d5e 0x1f6206ccce7119e 0x13e402180790272))) (q (q (w 0x69c36980ed0542 0x4e643a81a916ca 0x1fec4b8825312dd 0x1e1c1aa85530afe) (w 0x1a1409c86b10dce 0xc6c1908cf3064a 0xb841808875129a 0xd7c47a87fb19ce)) (q (w 0x25a41d38bf106c2 0x233c2df80d906ca 0x30400b80048273 0x259a00bc049024e) (w 0x19fc34240c18bf2 0x94e21288d4824f 0xe5467c43a7969a 0xd408f85490746)))) (q (q (q (w 0x15246568102823f 0x2e542418302872b 0x23c62143038ace 0x151c42240898112) (w 0xe546668088811f 0x151e0468ca08113 0x3fc181845b0359 0x1ac05b41ad8ace)) (q (w 0x151c5cf81bb1886 0xe542fc808f0596 0x15240448bb1006a 0x23c1658837199a) (w 0x2245d885f9006a 0x47c1cc83950376 0x20ba044cccd0a92 0x23aa08fc8bb039e))) (q (q (w 0x44247fc849039e 0xb2c3b6411189ae 0x44401a808f11fe 0x4fa088c3950bf2) (w 0x310a1cac3470852 0x28dc5f2491780d6 0x28341cd81789243 0x4fc5938427020a)) (q (w 0x2b443b6410581d2 0xec05c413f884e 0x6ec6188549066a 0x4142a3476d858a) (w 0x87c12f876d011a 0x2e7c618803b0c86 0x6ec2a48335058a 0x24941cd838e820b))))) (q (q (q (q (w 0x321210ec21d043e 0x151c5d8821d0222 0x31ec1ce813f012a 0xec32180e9072a) (w 0x30c419a82c5173e 0x1db408285490376 0x43c48b80b0820b 0x13b441481370a8e)) (q (w 0xec32180e9020a 0xcd41628b9f1862 0x7ba082c1bb0a92 0xec32181051372) (w 0xb1419a8c31173e 0x1cd2082c5490376 0x279c2be41118a5a 0x9bc59d413f86a6))) (q (q (w 0x18bc6368ca8843b 0x1e5432a86530b36 0x22d2137c56910d6 0x19e465e438f9442) (w 0x151e2c186268737 0xd940ab845111ad 0x240c2fc89308afb 0x190e0788b368b07)) (q (w 0x1cd64b485f91225 0x344460085ff1815 0x14b44778d108edb 0xca432148298b06) (w 0x27043b0432985c2 0xa841dd4917944a 0x1d5c1e18aed124b 0x14b443e89550d26)))) (q (q (q (w 0x115415081aa9257 0x1d5c65b85570b2a 0x2fdc32849478d26 0x251c37d879f076e) (w 0x14b43df88d29297 0x256e1c48640929f 0x25b646d81571175 0xaf615f82bd0669)) (q (w 0xbde087803905ed 0x25d624881671585 0x1e41280071041 0x2ea4bbc0c11221) (w 0x13e4587412f825e 0x1f1e3e382c892ff 0x2a224c0c3e903dd 0xd228ac515184a))) (q (q (w 0x81c03780b3011a 0xcd401c8c990376 0x2c1f58a70811b 0x2e037806d03de) (w 0x6ec01c802d0165 0xb42b18334805b 0xb66668cad0376 0xb41f5c56319f1)) (q (w 0xb66668cad0376 0x333465681bb07d5 0x4dc074800a87d7 0xcd401c82f7027a) (w 0xb41f5810f0aba 0x2e6668cad0376 0x6ec00585631931 0x24ea005cccd195a)))))) (q (q (q (q (q (w 0x47c462402d9882 0x13cc656808c821f 0x72a005cccd0016 0x47e0de808d975e) (w 0x32b4005813799f2 0x2ebc0de400b999a 0x17e41a8413d99f2 0x59c28f41bd9762)) (q (w 0x1df411242f78922 0x32b464c800b05ee 0x32642488c3287d7 0x23fc4a1455d995a) (w 0x2c416180348ac7 0x39c07481ef007a 0x1ac02a805f0846 0x2c0dd855d044a))) (q (q (w 0x32b419a8c9919f2 0x2345bd805f87d6 0x752046c05f195a 0x333402f808d195a) (w 0x23626782c880bf 0x1a82058c16f0ebd 0x5be65685f9011e 0x2a120eac5f911cd)) (q (w 0x31dc19a42c38112 0x72e65681bb0396 0xd21f5c0950069 0x17dc1a8842380ba) (w 0x3334639802d0396 0x17d41a8455d995a 0xeac05b8c870596 0x1bc0dd8035012a)))) (q (q (q (w 0x72c27b84ed03de 0x32b42ae84f31932 0x32b40e5813d199a 0x32b409b413d999a) (w 0x1c20e5cb7b199a 0xb22aec035073e 0x72c350cbb10bfe 0x4f609e8ccd195a)) (q (w 0x13240f780db1705 0x72e08380e10bb6 0x321a362c4f70d89 0x32b42fe816f0bbe) (w 0x23fe6568bb10efb 0x18e430f81250ac5 0x1ba40b789830596 0xd41cf8071144a))) (q (q (w 0x2ec447f844d0866 0x1d741ae810f18f6 0x13cc27c814101b6 0x72c0c9819b099e) (w 0x6ec36281ef00de 0x34666805f195a 0x38409e85db020e 0xcd42798040801b)) (q (w 0x2c65681bb001a 0x32b465f8107199a 0x17e449f400d999a 0x36e58380348083) (w 0xb246568c730379 0x2ec2083cccd027a 0x5f414b41258bf2 0x5be16886ab0c36))))) (q (q (q (q (w 0x64c0be823d016d 0x39c42e800e82fb 0x6ec083816f02fa 0x2c006822500d6) (w 0x333463983351932 0x3e09e805f195a 0x3411280870069 0x3c27983350016)) (q (w 0x1132043ccad199a 0xcd464c806b00aa 0x4b409885ed0efa 0x21c2b680b31762) (w 0xcd411281ef00d6 0x13cc27684f71932 0x32b40dd800d001e 0x4f4666805f0016))) (q (q (w 0x26c46568ccd026e 0x15246668c868017 0xa4526811c801b 0xb4c01d80ba801f) (w 0x341c1837f14c2 0x2e642b240298376 0x2d202ac521125e 0xb4c1c9800b001e)) (q (w 0x341c1837f14c2 0x3c06b8054801f 0x1bc09a839512c6 0xec014818f0316) (w 0x23344b28a610682 0xddc1c3837f0706 0x2c1ce81bb06ba 0x3e00683931166)))) (q (q (q (w 0xef416382d90f01 0x1b4530833b0053 0x3400781f70376 0x3c0dd80288077) (w 0x4cc67a4029801a 0x32ac02d877680ab 0x6ec61f8055016e 0xcec53082cd0076)) (q (w 0x3400781f70052 0xcec53082cd025e 0x3c0fb81bb0052 0xec067803b001a) (w 0x1fd2007c1bb001e 0x3400787f90392 0x1f5c0e687f4801f 0x3292007c00d001e))) (q (q (w 0x36006800f072e 0x152c23283db176d 0xff400e80c8801f 0x3fc5db86210ab2) (w 0x1ce448d86d90092 0xb845c786e10eae 0x12ec1fe85588053 0xee29d87050e16)) (q (w 0x21ac308801b061d 0x1dda024c0ff12e6 0x1324265849107de 0xd743b04055901e) (w 0x18b437e805b8cee 0x17e2ac898f0eb6 0x1bcc3ca8b131541 0xc04546886b00d7))))))) (q (q (q (q (q (q (w 0x340ba89610c96 0x1aa036ccad11ca 0x1ae3258cad001a 0x21e03689b11199) (w 0x12dc12285850b49 0x332c530837b119a 0x134c077876b0c3a 0x166c201843d12ca)) (q (w 0x29fc2ac862d0c5e 0x260c3ab86530caa 0x1bcc37b86fb10d6 0x340ba89611292) (w 0x1aa059ccad11ca 0x1e1403540b590d6 0x19dc0c3862d0b12 0x12dc12086850d8e))) (q (q (w 0x2d44a4887105c2 0x2394006817512c2 0x1ae1728301195a 0xe8c3fc80f11085) (w 0x1874207813b006a 0x222432082ff14b2 0x258403588cd06f6 0x32b4472800d02ea)) (q (w 0x17c2035c2af01da 0x228c0b68bb31686 0x88c0358b99148e 0xd74043817512c2) (w 0x2a8447287610502 0x3432583010166 0x26c4451406b995a 0x192c0598a6101de)))) (q (q (q (w 0x2394006817512c2 0x1ae0358301195a 0x291c45185bb14a5 0x32b4472800d1732) (w 0x19dc258813a816b 0x2d42f484c1040e 0x3c407f87f9123e 0x97c01a83a31086)) (q (w 0x2ecc2d585b504c2 0x2a8415780ed0c3a 0x1d841ae864b0602 0x1ac65688e5001a) (w 0x2cc043817512c2 0x1ae65688e5001a 0x21e4d38a8b16d5 0x9ea059c2330069))) (q (q (w 0x1d8a05ac8330b0e 0x6d449940b789a6 0x33e18688dc8177 0x5e5b280170c21) (w 0x33ac170845b1609 0x15d452b88c281cf 0x1a245fc8258820f 0x281c29684830c5e)) (q (w 0x47628d874f0f66 0xa3c0d584550ab1 0x23b425c412d9322 0x4be4c1868f1402) (w 0x446461811111a5 0x4c6241852d1901 0xc8c57c81550245 0x231c37e86b90d4a))))) (q (q (q (q (w 0x1cec44f88bb10a6 0x4ce07981b50476 0x1a8c34986f30245 0x2cdc370886b02a6) (w 0x230c19182e1151a 0x218c49488db1152 0x2312091c0f30266 0x17e45c841118222)) (q (w 0xd2099ca83094a 0xbbc3644135934a 0x120c46141378462 0x4ee313862505c2) (w 0x1ed209ec989124d 0x5be546816d8752 0x19fc10b83610491 0x1d340d580fd05de))) (q (q (w 0x54c3ad86fd0d72 0x11bc3bd8559029e 0x213c45684ef0f82 0x4b445d40fd914a) (w 0x5f607f88c1117e 0xedc68480a50105 0x1d4c00e814f02a6 0x4bc5db8b370dee)) (q (w 0x216c488886f1202 0xb8405f80ff025a 0xa3c1448d088317 0x1bcc0248338831f) (w 0xb8418b8c350d5e 0x2304088419386ca 0x213c08e8ce2837b 0x72626b85bf1152)))) (q (q (q (w 0x2ee500812f0175 0x184a0e6ca0111b2 0x120c0ab89510776 0x312426b84d501fe) (w 0x22da0fbc34b1426 0x7f449a41c98392 0x24cc46d86f71a1a 0xd2c07f823b039a)) (q (w 0x1a540b78c34839b 0x1c5a0b7c6fd0dc6 0x265c25b42238f7e 0x22c2112c59b0caa) (w 0x3fc50840938126 0x9341b288568467 0x47626b862f023a 0x211c67681751089))) (q (q (w 0x3fc11d42459062 0x25742fd89628493 0x3fc2fd88b284b3 0xf8a12fc84d1a3e) (w 0x116c25e42618d06 0x1e2c35c87390c22 0x22a140c0ff0f1a 0xa3e1b28289922e)) (q (w 0x184a14bc4cf05f9 0x702163c1470e96 0x22a440a8933064a 0xb3644388208383) (w 0xb464b485f512c9 0x227c50980fd116d 0x1f6a07ec6d31142 0xb4e468884715fa)))))) (q (q (q (q (q (w 0x61a16cc3db0941 0xd8c48b430d96c6 0xcee2ee8678862f 0xd066298ab7146d) (w 0x22dc4b583651449 0x2b64442434b91d2 0xdee56c87f086ef 0x236c0ce8c89038e)) (q (w 0x25043888450838f 0xf0c270894686ff 0x25cc3ab8555060e 0x1a6c37986fb129e) (w 0xd40778d3703fa 0x17f44668853118e 0x138c270894a860f 0x3741b7837302aa))) (q (q (w 0x18bc2968a6d08a2 0x227c672830711a6 0x231c42988bb11a2 0xc1e301857f118a) (w 0x34dc077876f12a5 0x113c4a08ac108a2 0x3bc40d4383806a 0x114429787bf0682)) (q (w 0x2b7c4ad43418bba 0x1fcc51b86d3102e 0xca407781ad06c6 0x34dc1a088ab122e) (w 0x55c01a844f04b6 0x11f403f8cd4835b 0x105c1dd84c90542 0x3ec36984cf09c6)))) (q (q (q (w 0x246c03580ed01ee 0xb841928529166e 0x21c44a4818508a2 0x17f422781ad1936) (w 0x2adc38c406b82ae 0x2a1407785dd1a6e 0xd4227838300d6 0x1ae626830702ae)) (q (w 0xedc25b82410619 0xd7c49586fb0dc2 0xc9448b8b3706c2 0x21f44aa88b905c2) (w 0x6b60ab84510a5a 0x22ac186c365122d 0x6b60ab81ad1286 0x23ac1a0c52d08a1))) (q (q (w 0x1ac1bf81ad11ba 0x15fc626830702ae 0x116422b8cc280d7 0x1c407f888b0a32) (w 0x31ec2418157073e 0x1ac005839d021e 0x2fca035c035033a 0xc1e37987c312e6)) (q (w 0x34dc07787bf146d 0x1d9c562437f84b6 0x260c35d86510ca6 0x1acc16e82b1056a) (w 0x1f45f980971492 0x1f9c4428baf0f86 0x214c463860315b2 0x202c5f6815c85bb))))) (q (q (q (q (w 0xdfc469862f05ba 0x2344466889f19ca 0x17f4227857f1176 0xb76626806b006a) (w 0x1fe21c1c37f1581 0xca4084838795b2 0xe0c1bf8185150e 0x42601a85fd089e)) (q (w 0x26d452284590a2d 0x1ff4349874515b2 0x25ac1a580670dda 0xdfe0ab88e9116e) (w 0x55c192828f1171 0x20240638cb28707 0x245c1d9884f1172 0x2cda063c1570af6))) (q (q (w 0x31c04582e106ee 0x55c2fe86030706 0x2b6440640c786fe 0x23ac19488050fd2) (w 0x4241bf80c71142 0x1ac62682dd02ae 0x1b4a035c06b16a6 0x256a063c8c502fa)) (q (w 0x245411588150816 0x2a3425b80d501da 0x28dc379886b1336 0x96c0778d3703fa) (w 0x426454832505c2 0x5fc19c87050005 0x245c202849d142e 0x2c2453686f501f6)))) (q (q (q (w 0x343467883650256 0xc9408489350c5e 0x24a4431839f1152 0x323a084c9331186) (w 0x4240bec19d038e 0xd403588db191a 0x109c2ad406b889e 0x23436941098666)) (q (w 0x2294686891282ff 0x71e46b88bf1222 0x118216ec7a30f19 0x1acc2098a01163a) (w 0xdde24189b519aa 0xd54133834d024d 0x25cc373868f0de6 0x26d42d186b10d66))) (q (q (w 0x49e59b80fb01ee 0x314433b895b1455 0x1b4c076833b0ad2 0x246c59b835d1796) (w 0x229443782e1122e 0x235c45f88351222 0xe021a6c06b033a 0x230444b837f95b2)) (q (w 0x1bcc37b80bb12e6 0x234444f81fd01fe 0x202205dc6d31176 0x7240a680c518aa) (w 0x9ec17088ab1426 0x34dc36187590452 0x120c2df86030afe 0x2ec08483a1006a))))))))) (q (q (q (q (q (q (q (q (w 0xd3403583a10da6 0x12fc5e940bb989a 0x166c55f83b6829b 0x230409782270dee) (w 0x72636980ff11a2 0x48c359837f0fcd 0x7242ad84cf025e 0x534369848301fe)) (q (w 0x22ec468889f19ca 0x2ec2b48c4d069a 0x89e2b4814c8393 0x26a417080ff0b8d) (w 0x250447488b712c6 0x35221bfc48302ae 0x284c26b82e1064a 0xde01b84648703))) (q (q (w 0x6741c0837700ee 0x9221c1c48302ae 0x228446e839389ae 0x821bfc37f0706) (w 0xdfc2ad84cf0492 0x2ec0e482270da6 0x229205dcc4d069a 0xd41b2839f122e)) (q (w 0x22fc41a89111226 0x2d5a0e4c19d11ae 0x2e741968207086a 0x93414380dd06de) (w 0x133c46286a70a5a 0x214c30182c90782 0x1a22113c5bf11a2 0x214c46288c10a5a)))) (q (q (q (w 0xe1452b424d8da6 0x93456c87e7173a 0x1b4c24189e11016 0x15fc0ce85bf044e) (w 0x6f2113c8d10c5e 0x27843f3880b15b2 0x1b4c2418d2701fe 0x89c3178569029a)) (q (w 0x22ec468889f11a6 0x313403580bb0392 0x6f603b88f8829b 0x1bb434989b5134e) (w 0x89e0ab88b70696 0x1fa2126c7c50ffd 0xca4126830d0f8a 0x93616483ed0042))) (q (q (w 0x22e417083251235 0xa1e0ab8383051e 0xa1c450808711d5 0x9bc4dd40878da6) (w 0x7fc3d0426f864a 0x18bc2b6864f00ee 0x8ac2cd826f11d6 0x15a4170850b18da)) (q (w 0xb2412684cf0042 0x5340ab8227010e 0x1ac05d81c9189a 0x53616285aa8177) (w 0x7260a3857b0789 0x166c61a89850c9d 0x18bc30d8615055e 0x30d4588864e83ff))))) (q (q (q (q (w 0x1ec43d686fd1306 0xd940ff85d50cd6 0xdec0e041ff8c5e 0x7343698c4909be) (w 0x230c03589030742 0x3134454893311b6 0x8ac11241cd8176 0xb242858c6d099e)) (q (w 0x342420185bc844b 0x218c4938c49170e 0x1fc2126c933064a 0xd841268ad91a62) (w 0x1bcc3ca8761076e 0x2e3c370886b0eae 0x15a411286d30382 0x240c301857f039a))) (q (q (w 0x236c499832500d6 0x230c62688a905c2 0x23448a41cd8176 0x24d41b28cf100e6) (w 0x230c0358903039a 0x24cc62688a9064a 0x1b3a046c0bb11b6 0x67462e8bb115b2)) (q (w 0x223c209897c8177 0x31ec09e888b1992 0x5f40dd8561021e 0x1ac05d819d038a) (w 0x2c1ce8c4d00e2 0x330a0e6c08d039e 0x118c230807707b6 0x23a44458cc90826)))) (q (q (q (w 0x120c0e6896d1176 0x3fc03580bb02fa 0x2c1ce8c4d00e2 0xad44f6406b811a) (w 0x1f43bd85a309c6 0x12542558056811b 0x7b42648c4b0396 0x66c17f864680af)) (q (w 0x13b42f1806f0cf6 0x1f640f68057040e 0x1144294852b011a 0xd841af80ed0da6) (w 0x246c3fd835d1356 0x23d448b890904ba 0x67445a8cf3071e 0x17e403580c102ae))) (q (q (w 0x1ac2bf80c1035a 0x1ad403c892480df 0x15c3e482b90b46 0x1b4c26784e301da) (w 0x2cdc3f6835d1796 0xca448b85c302ea 0x2444452886f05c2 0x1bc487890710b6)) (q (w 0x313462f8157033a 0x104482405780d6 0x160c03580570083 0x2b644d5405780d6) (w 0x22d447a89170ff6 0x15c6268c5f02ae 0x1ac06085f900d6 0x1b4c0f88c7680df)))))) (q (q (q (q (q (w 0xca448d8bcb0fda 0x229443782e1122e 0x317c0ab806f1222 0x160c02b806b189a) (w 0xb24460405780d6 0xb24369406f899e 0x1af2046c4cf09ae 0x1f642d186c3056a)) (q (w 0xd7c04a80770b7e 0xd447d890906c2 0x339c4b38cf3122e 0x22d44678875129a) (w 0x15c227806b0afe 0x5d446240bb989a 0x5f603788d119ca 0x1ae44da841112f5))) (q (q (w 0xb8434285530f1a 0x246c0de85a28337 0xd841af819b0642 0x55c2bf82b90d5e) (w 0xebc0fb419b85c2 0x1b4c241824904f6 0x15b445b82e11282 0x198c0cd87db012a)) (q (w 0x254443c88b7044e 0xd42fa844f0afe 0x15c62680bb02fa 0x278c5288cc8835b) (w 0x1ec03c80f90a56 0xddc11d86890e9e 0xb243698a131a12 0x2ce4427802108f2)))) (q (q (q (w 0x113c2bf832512f2 0x5d207cc17d02ae 0x1f3c2e1817f82fe 0x309c45541bd8f82) (w 0x15b4369838101fe 0x1dc4b9875712f6 0xedc2d186f30df6 0x67407c81bd0572)) (q (w 0xda07cc17d02ae 0x15b43698a130906 0x22aa0dec157064a 0x1b4c1c0824902ea) (w 0x3e404a81bd0ada 0xd40be8157035a 0x15c0ce80bb0bea 0xc940bf40f9989a))) (q (q (w 0x24c449388a90b86 0x15c03580f91266 0x17d40cd40f9989a 0x22dc468887912a2) (w 0x5fe4428b3682fb 0x5f43ed87910506 0x89c0ab82e10cc6 0x9820bec8d1116e)) (q (w 0x54425e802309b6 0x3fc49c862102aa 0xf04369848316ca 0x1bcc4b9886b140e) (w 0x15fc15c83b71a5e 0x51a0d6c853089e 0x1b4c2418833175e 0x254232856d07b6))))) (q (q (q (q (w 0x339401a81ad0f86 0x2ec0be806b113e 0x6b602b8c4d01f2 0x5f60be83250115) (w 0x8427982e102fd 0x331c045417f8592 0x55c0be817f0da6 0x313402b80bb035a)) (q (w 0x245454640bb81f2 0x28bc37983c110d6 0x22a449882b9076e 0x1b4c5d781c082fb) (w 0x5f43e680950ada 0x24cc4548325006a 0x313407c80bb1186 0xd4202bc06b00ae))) (q (q (w 0x2ee02b806b033a 0x2ec02b819d0249 0x31743c88c8a81f3 0x2ec07c819d0bf2) (w 0x2545ed40bb80ae 0x1b8401a84130e72 0x3fc4458a8d0a32 0x120c626807112f2)) (q (w 0x31ec6478335027a 0x73c1ce819d021e 0x2ee05d80570016 0x15e05d8b5300ad) (w 0x23941c987c70da5 0x228419487e90bea 0x25b446d88dd1026 0xa5205dca1d1176)))) (q (q (q (w 0x269c48d86b10c9a 0x23941e086d30492 0x204c45082e10bea 0x25b446d8a1d0176) (w 0x15c40940bb9176 0x15844be833481f3 0x222c66480350826 0xe7450e80f900e2)) (q (w 0x239c05d81bb0016 0x236c4b688bb11d2 0x15e035819d00ae 0x1f7a035c68b0e15) (w 0x14ec2ab40bb813a 0x7b435540f988d2 0x5f66858c22824b 0x69c57683390e09))) (q (q (w 0x1d5c2ab87bb0fa2 0x1154040807d12e6 0x30d44e786f30df6 0xd14674417f86ca) (w 0x285c379866b0cda 0x1a6a0d6c6b112e6 0x6f669b80ef0f7e 0x155c22e841302d1)) (q (w 0x132c38f875707b6 0x3b437986fb0792 0x19420e0ca49076e 0x1dcc5fb85570f32) (w 0x72e4c784e306de 0x7362d286c10ed5 0xad40e5812b14da 0x133c27181c10562))))))) (q (q (q (q (q (q (w 0x234c317898f018e 0x214c46380570afe 0x1f4672889f11a2 0x70646288bf08de) (w 0x1f0c0e081bd0069 0x254a0decc4d0c06 0xd7433c41c18f7e 0x256c2d841cb8bba)) (q (w 0x7de237870d1576 0x7dc684817d0da5 0x5f60d48cb90282 0xc9448b81a50615) (w 0xbba0fbc4ef05c2 0x1c1c452822781f6 0x5f4061815310b6 0x1d5c0fb89cf0352))) (q (q (w 0x1bcc37d897310d6 0x16fc2bf81cb076a 0x30e0e085dd0c06 0xb0406187bf0679) (w 0xabc0de8c4d1a6e 0xe9402b85dd0c36 0x1a2061cc4d033a 0x2a407c869904fa)) (q (w 0x1a743ab82a1069e 0x1be437d81531336 0x30d416989cf0de6 0xb842378b3d06ca) (w 0x22dc3ed863712d6 0x155a034c19d10f2 0x1d5c30580a9088a 0x138c27083390d3a)))) (q (q (q (w 0x78407d86f90df6 0xc942d18a49076e 0x21f44aa87dd0b1e 0x1d8c63740a99172) (w 0x134c109872b0876 0x15cc35483cb0c16 0x3e457681530a6e 0x1d5c0d48a6b0cd6)) (q (w 0x1bec4b987b3142e 0x18bc61a86f30dea 0x5fa054c0a906ca 0x13bc63f830d034a) (w 0x1a60ce80690152 0x13c054c14f044d 0x33c41b287071336 0x244c37982e1061a))) (q (q (w 0x24440e388a510de 0x14442bf806910b6 0xa84390404f80ae 0x1bb4342869300d3) (w 0xad4158816d063a 0x9a417786cc82fb 0x27140e0c0fb02ff 0x54c0a7817d19e2)) (q (w 0x25ac17082b105a6 0x21e445b87db0c6e 0x61a0e5c19d12a2 0x786364862914de) (w 0xf24264849113d5 0x10c0a9877b099e 0x3dc07d81e105de 0x1b6458286d301da))))) (q (q (q (q (w 0xb8419282b1056a 0x22e443e89550fba 0x1e6c42841f78afe 0x84e1e484c90922) (w 0x3f4509832b00e5 0x32e407688090426 0xac415a81ad17e6 0x15c42780210f82)) (q (w 0xd9462686030b7e 0x78207ec62f037a 0x101410282790d82 0x1cc53685710496) (w 0xb84192812b138a 0x7dc1b2862f01fa 0x13c0e580570afe 0x31340de80c30c06))) (q (q (w 0x69467840fd8b7e 0x13bc63f8325061a 0x13c0e5819d01fa 0x31340de80c30c06) (w 0x54c05440fd8b7e 0x244c1868cf10e0e 0x3f442d88a510de 0x16fc2bf804f0396)) (q (w 0x30c0de8c4d0c06 0x101450b8002809f 0x4ac001c6f5093a 0x34341b6807314da) (w 0x1f41b2862f05c2 0x1f3c4a188ab12f2 0x13c49b8941120a 0x15c28881bd0186)))) (q (q (q (w 0x110434d404f989a 0x1f607787bf05ae 0x16543b1872918dd 0x3e457684e109a6) (w 0x1ecc4c187570ca6 0x1bcc37b86fb096a 0x14442bf83b7018e 0x231445f88c700ae)) (q (w 0x2152054c8d10c5e 0x10c2908491106e 0x15ec1ba81ed000a 0x50446988530a22) (w 0x138c12581cc800b 0x18bc0398a6d0256 0x30e38285568087 0x6a403f845505f6))) (q (q (w 0x3c457687e7000a 0x1acc3a980f701f6 0x904328898313ea 0x180c01a86d10496) (w 0xabc42988c70146 0x10c469837306de 0x234c31780a9018e 0x227c67288c500fa)) (q (w 0x15fc46388bf11a2 0x313430180570b7e 0x34dc4a94005809e 0xd416586388153) (w 0x11ac1ef845c818f 0x1d8c17786c10102 0x11f4209862b0452 0x3f62df85210a46)))))) (q (q (q (q (q (w 0x127c13f846b0d51 0x27cc33683110aae 0x1d5c1a780f901fa 0x266c38f87b3142e) (w 0x1bec0a08153029e 0x30d435786f30dea 0x6961b282e10b7e 0x1e9c14280fd0cdd)) (q (w 0x266c36887230f12 0x5b418e86eb0dd2 0xd9417085bf048e 0x3f60a781530282) (w 0x271467882790381 0x16fc0a9814f01fa 0x2caa07ec1a505c2 0x1d9439785370452))) (q (q (w 0x115407b82fb0aae 0x69c5b2807f0102 0x1a4c3ab87890352 0x3f41a586ed0dd2) (w 0x21e44a885bf0a22 0x244445b82e112d6 0x1d8c3958c6e81fb 0xa3436083cb09ae)) (q (w 0x29ac07c8aed0a6e 0x1ecc50b89830eae 0x1bcc37a86f70df6 0x30a07cc62f115a) (w 0x30e04084550672 0x1b4c509828d1a0d 0x30c0d580ed0426 0xd4c57681451012)))) (q (q (q (w 0x1ae434a87571306 0x19ac3d887af0f5a 0x91c368828504f2 0x3e41a28c35185e) (w 0x8445c83650c5e 0x14442bf88ad109e 0x67c29140c38b7e 0x149c54d40f98f36)) (q (w 0x102c07c81410b46 0x8ac07686d3104a 0x26ec5468b8f01aa 0xedc379886b1336) (w 0x21fa0cfc32505c2 0x7b403b81250ee2 0x132c1f483be824b 0x1f4c0928b0501da))) (q (q (w 0x2bb42de81e5099e 0x1b8443587570f2a 0x8fc1258241096e 0xd741b0835f0da2) (w 0xb8405186030afe 0x5044aa887d064a 0x782092c145104a 0x7c120827905de)) (q (w 0x266c4dd8a8d069e 0x4943b086f310d6 0x16fc2bf8153029e 0x255443e832505c2) (w 0x2a6c03f817e824b 0x1b7434986e70352 0x1b4412084b70dc2 0xd841af80f701f6))))) (q (q (q (q (w 0x67c0928917166e 0x180c2df887d12aa 0xb8401a82cb0146 0xbec382407f864a) (w 0x3ec271857101ef 0x29b40a9814f040a 0x271467880730256 0x4961b2862f061a)) (q (w 0x30c170832500fe 0x28c00280c701fa 0x15c3018c4d009e 0x14ec064407f8afe) (w 0x54c07d8a8909c6 0x33c43d9807314da 0x1bcc1708365061a 0x229443787b71226))) (q (q (w 0x1fc483885b038e 0x28c301857f01fa 0x31340278005018e 0x514001407f80ae) (w 0x3434039812b14da 0x25e41b2862f061a 0x24dc4a089431156 0x13c00280c700fe)) (q (w 0xe02b8511189a 0x4a42cb400598be 0x1b4c1e483f3099e 0x8e45468b8f01da) (w 0x1d7c01a886b1306 0xedc3cd86f30dee 0x13e048819d0dca 0x1e343718af71375)))) (q (q (q (w 0x1d9436482290c56 0x1d7c00a833905de 0x1ab4290879b08fa 0x6740a08153029e) (w 0x5604888750b7e 0x1d7c1f989d30531 0x26ac3fd86d30f36 0x245c194891b06ba)) (q (w 0x22d4679804f002a 0x30402b8091071e 0xc62685f90afe 0x5ac07c407f800a) (w 0x3b440883c90816 0x12dc54680d50456 0x28e170886b1336 0x1b743c38ab30195))) (q (q (w 0x1b1c3948229030e 0xd741af86850dfe 0xedc3b082b3056e 0x133c27080a30de6) (w 0xb842e181750da6 0xd41cf88a510de 0x243c483885b1222 0x16fc288857f00fe)) (q (w 0x1fe002800300ae 0x25a40d283650085 0x21d44a688b519e6 0x15fc62685f90182) (w 0x1fc002800300ae 0x1bd43028bfe8147 0xd41cf81c702be 0x243c3db891306ca)))))))) (q (q (q (q (q (w 0x14001807f0146 0x15a001c0030082 0x33c2001c003074e 0x1fe4a1800581fe) (w 0x186a051c0ff025d 0xf4442c40c1853e 0x2034131879b1662 0x23ac31780450a12)) (q (w 0xb9c28e848b0346 0x23a446f885700ae 0x11645d88a105c2 0x148c0a087a5162d) (w 0x11436984d701fe 0x67440988a1019e 0x235c46e88e900ae 0x124442c40458006))) (q (q (w 0x81c236802f0992 0x135c07f818e805f 0x2284067802f0da6 0x114210842b1026) (w 0x23744748057033a 0x235c0ea800311ae 0xc409402f8006 0x5045a58a04808b)) (q (w 0x1b6c36984d70a46 0x237447480451142 0x15c01784250006 0x16e40608b308007) (w 0xbe2ad8691054a 0x17645168ad902ed 0x14845a484c903c6 0xbc1e984e90916)))) (q (q (q (w 0x1efc054402f874a 0x2b64411404581de 0x25ac0338abd0ffa 0x3fc1708035008a) (w 0x11636988d1116e 0x136c2a080c919f9 0x50c040845b0de6 0x1d841e2807314da)) (q (w 0x231c2bd880b03f6 0x234c31780ff10a6 0xb7c3598c028103 0x2b6444b87e70146) (w 0xc1a040c8d30102 0x3fc04081fd00fa 0x1b4c45f889f19ca 0x674626802f008a))) (q (q (w 0x209203ec0570006 0x1640487ef000a 0x15ec00281450511 0x244c22d83088103) (w 0xb541708cf10db2 0x20456c808b0506 0x1b4c022807d0212 0x67402b8003005e)) (q (w 0x29ec2ad4045989a 0x2060228c5e80fb 0x15ec0a2891719ad 0x33c44774007800e) (w 0x13242488c2c8153 0x221411a84f307e6 0x1e6c19280a901da 0x15c00180070116))))) (q (q (q (q (w 0x4ac302866a800f 0x244c37a8365142e 0x243c45281c70f6e 0xc040807d000e) (w 0x1e626804512ee 0x246c2fc8015009d 0x317c66b832505c2 0x15fc4bb80070da6)) (q (w 0x5602b8c4d008a 0xedc0f982b90f91 0x204443586f30ac2 0x21bc07f8cc5151a) (w 0x317c00a890f114a 0x313402280070da6 0x1e02b83a70006 0x15c001802f03a9))) (q (q (w 0x203200ac007033a 0x137c073402f957a 0x3fc47487e90506 0xbc47540459142) (w 0x2284170810915b2 0x3fc02281d51176 0x204c45080150da6 0x1c46b88bb0006)) (q (w 0xb9c5a688588007 0x1c0018425101e 0x34dc19e400380ae 0x7d2003c7bf18a6) (w 0x194c13c81e10886 0x92c535834f0cd6 0x7941b2862f0762 0x1bcc3ca80070ac6)))) (q (q (q (w 0x24fc01a86e7142e 0x2e3c2fc86dd10d6 0x3134038897905c2 0xe742df857f1762) (w 0x2c64c8c7b021e 0x6740e7893710ce 0xe451940078006 0x267c46a8619004a)) (q (w 0x15c0038015884a 0xcd467c800b0376 0xa003c19d0006 0x1e003802596a6) (w 0x1efc6298b510e31 0x35c01e8330805f 0x14840898179032a 0xbc161816701c2))) (q (q (w 0xcd467c800b0376 0x1c0ce8d3511ba 0x235c0ea80570006 0x6ec02b8015000e) (w 0xc19a8cf90016 0x2c0a001c025033a 0x15a462883330c2e 0x1b4c26b818a800f)) (q (w 0x21c407b4015833a 0x49465440259292 0xb841928015000e 0x326c3bf8c4d030a) (w 0xc02b890d1582 0x2a14001819d03b2 0x158006 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,9150643533478849101855),(2,41875712355463881227604687157226364956),(3,626472622171603138956888826062),(4,1080984320984899696),(5,1761313),(6,128649974784033),(7,34396654733286895105354314487809105942),(8,1139547611097399374),(9,657604719695413264),(10,74961924220788641759707167),(11,214036185039945394703035726201010019436605648744423446),(16,14564114486),(18,4746393364304425531284703336808454),(19,569517707961641409315949715604),(20,1115169304938956999669916675681044337715839007),(21,100067437764751),(22,8486511185786645037089),(24,120906233110589793607778386),(26,174),(27,62567150450249943745183770),(29,67797768039999964398932169738355474454),(31,1819510327235371014),(32,131956429406304),(33,1393961290185014674948020062935747120706494496),(35,567608602161276519391595796357003050434577),(36,124824800856404757194203143),(40,1139547609419415733),(42,70730241094255822408695914),(43,9150625511933514039327),(45,96723400720616464904020000),(46,132505044115601),(47,5131749240533077792220618607222816),(48,127008761258150),(50,1053968766440915078),(51,4611978784842451247129),(52,7890565455356656166736593024065546),(53,2028481147634597968364542093492258),(54,4746383460784111225717361731887126),(55,74961924220789191112073274),(57,37783396371375504784556064),(63,41875225364686852048356990298574028831),(65,23575307942155871548686342),(66,69823436008529866393845783),(67,2810231490683891908248908517276796042149625887),(68,8671010151720326799393),(69,15100985398),(70,8523328109439380889689),(71,8855301933377975492641),(72,131956093378672),(73,126457663111222),(75,2398324455051618361358),(77,37783396411922746716946464),(80,9335174029561080512725),(81,127243907022870158676254751),(83,517287690242628605853346771535619414253600),(85,131956831862838),(86,123709487775768),(87,15101255884),(88,8855450541172038959159),(89,136904701427881),(90,1182079706979027677883018401644690289404928026),(91,1598832848935682120),(93,8855369496720516964464),(95,14362787926),(98,819754099772031030),(104,72543814282106352920887408),(105,19647221536770239666298902),(106,11584848044704326213661),(108,39881261899388620699379814779800780831),(109,58035080966592741019230241),(110,36574286124867380446691360),(111,41210611604508806885528399841291878432),(113,1121528814138876129),(114,136128068521894905138697534466619531771921),(119,16980517037),(129,123158188392481),(130,596758130411793599123986063393),(131,26127151957942036232364127041536304502712840691734),(132,1139547061341741281),(133,1135044011470029001),(134,1139547610627752038),(135,8265006138415519318049),(136,5111721883151140551355171963404310),(137,8670956120623050604691),(138,3394610784962370650134),(139,37782326473739374294351901),(140,5111707018196975146580953457221654),(141,4422025862299828705672540457263126),(142,31904007499651967028854402751591309344),(143,1013415479879073825),(145,4422040718792915361733747056828441),(147,655982928687447190461191453792585667787646144423154368526),(149,36574286156377732552253472),(150,1967611635298177712997310776205334),(152,309514329630169990502728065046),(153,9187518993483057954984),(154,16712081577),(155,30829084315358019092299782),(156,39881606779602410641065157351595835423),(157,111833681932502644967530551),(158,8265123232001669980187),(159,27808651550404043046469658),(163,981886983817388059),(166,132506654728361),(172,14942272559708702466054),(173,9187500967539676381337),(174,37783396389389902958297117),(175,5030547671036954320631944035401760),(176,1139539912234213546),(178,1121528814138876109),(180,542278794823679445675146977338),(182,777458384895080181466887807025),(183,8782592875431218500006714691289110),(184,37783396371375504717447200),(185,309514329630138468605683499040),(186,36574175444400737622622240),(189,128658297323616),(190,1182075619270065670947624350678892814490804234),(192,1666466558878638135),(193,29318849468124207614500886),(194,128656686366774),(195,93702598165047054264844328),(198,1080990364205138054),(201,4560672553060346798519302003057408087020535839),(203,871582331471090706600543387680),(205,11601353052495474909727657925400703652515201069403055453364241),(208,1121523315976626377),(209,1139547061341741268),(210,1440709695088756688569878332935977468912063044087326179359),(215,1058470171138973835),(216,118761685901447),(217,30908242676918713102727459530913218592),(218,1540281106246066198),(219,37783101264017565484982304),(220,126456051884086),(223,972895731106128019),(225,299616551602849651702133833759),(226,864777999537676319),(227,6490995069909336106780441988153376),(228,41875103907943641952497364479131246614),(232,1008911880117485601),(233,11806749441829015871520),(235,132502963724429),(237,94905288935630121780789279),(238,12214255646),(241,120410617774219),(243,15100797081),(244,1121528813870317743),(245,47688082829932397421023843468236267546),(247,14228750536),(252,1121523315909517519),(253,299607786041985620508739362830),(254,792358098593123057195991621664),(255,72842392862783772949962784),(259,119311441690777),(260,14351832620417824284678),(261,91819019944070),(262,94018043199622),(263,2398324453952576544793),(264,124804368777350),(267,14905419600110310195234),(268,95117554827398),(269,66196658576711426468036742),(270,1062978719373975691),(272,9187564043225642967215),(273,76473450479709305011683358),(274,571996610391686176894152540215),(276,194620672491619),(280,1324114368224616454),(281,11437373171306787553311),(283,27506087995559712257204246),(286,16174686353),(290,5030631850959625915637973905571870),(292,27506309415035393471152159),(295,9335174030106943537182),(297,129207314800774),(298,9150666051479267893455),(299,9335174030110903435433),(300,136355147202680),(301,9335137998015014060238),(302,4868318102952712262531781740453910),(303,8634112154476527411223),(304,252563344724350982228952563718),(310,27506309415035393538449430),(312,1121523315976560841),(313,76473708761182573218447534),(314,1053944578930204810),(317,262472910368757936162890727455),(320,112131079872064285260906527),(321,1116998272919207993),(325,98967926169768),(328,1121528813869981841),(329,136905372786861),(331,103371201334848117103321158),(332,968386083359498375),(333,76473265746556739791331473),(334,106390084321065885076029457),(336,14351814606019314769930),(337,126457662865432),(341,1044962122311000233),(342,9187564045424532250829),(349,224307486441571),(350,8264938578374802260001),(355,37222805907832086584262199461485469718),(356,127008090284239),(358,131957100085276),(359,7896134288641394221145),(360,138554573144188),(364,571996606923162335193107718166),(365,41875550185329618828039415127968317470),(366,1670871199909281824),(369,594258977182804472331392925718),(371,14698496147),(372,10551947455322220896270),(373,112443752373287389384835154),(374,126035128903319903525101618),(375,1823976541990764550),(376,14315123814493300858897),(377,118211392954503),(379,986406529451401363),(382,103371201177208931308200006),(385,68609897962403275251048470),(390,37783396267789414484410394),(393,8670902071378999722038),(394,139104596959389),(395,36572404385814731508916250),(396,1116992771535577142),(399,123617129618052973334986786),(404,36572183006858804033962009),(409,139104865886413),(410,1008911880251637793),(411,12618009843415447429145),(413,139104396075196),(414,1008905284121591904),(416,37782510941178460310331418),(417,711654509138894875),(418,11806479223652350337056),(420,75264192533143952200892568),(421,777502516148304386026660913178),(424,1080969474289303585),(427,103370795438872269179502607),(428,1085496717980852429),(429,118211594076249),(440,75262495293066586417733690),(443,512534682573562469200165068814),(444,14942272545964605792262),(446,8523382166934332694682),(450,7896044219949998620695),(451,1053966018399780888),(456,75264635363109005894017224),(457,299610809315886948305078583327),(460,1008911879848075288),(461,71334888480496226650529822),(462,14362001441),(467,15772377295),(469,1058459725644292241),(470,626472924366164547869358022856),(476,136904298930380),(477,14315123814493904920648),(480,1058472921126330575),(483,29622040279825436851494950),(484,1040450275608019079),(485,1805998431794724936),(486,1139547061341700301),(490,123709622419609),(491,262473514573395310948597170186),(492,1139547610761756872),(494,3579060206902842753046),(498,118211393167499),(501,13892722831),(504,136903762043084),(506,8523413693231168536710),(507,8486475169637500305608),(508,69521130730605173451858054),(509,1121523315305160857),(515,307039356319764441765379637276),(516,1058466323519627468),(517,1040449724912812182),(518,8633940996796946661425),(522,120410886234317),(524,12175328519692063703115),(525,968387732895555719),(529,16174932113),(532,136903761952921),(534,1932061834408574990),(535,8634062632476437233868),(547,130306826485965),(549,76171514195260714266558664),(553,1787984033285242952),(566,7932964726946336424000),(570,126458871267424),(573,616564265231091863081573466134),(575,247614305056154502556540813318),(580,12470404365078758055954),(585,98967590625448),(588,8523382168583599734931),(592,571996609764109550677930729494),(594,9187564043223227007144),(598,1121528813870399654),(599,19647258443765338347929626),(603,1396148323836420134),(609,9002979499001490104468),(610,9335137995266167873751),(614,13651612981694099316791),(617,1824012830304206920),(626,37783211921946417352228890),(637,981902930159517831),(638,1139539913442271385),(639,1860019085455581222),(640,1085496718249287885),(641,9335174025161289031864),(643,11806208973588706598929),(644,8080583695185146691626),(645,1040455773166624934),(646,1058470171944542378),(647,29319845686869884500394006),(650,37783396389404198421544986),(653,12987070831177367224352),(658,13651113082135461191735),(668,15052993577442286829597),(671,27808651527870649867649038),(674,963870386419859479),(675,13651113089833116254247),(678,86441553675610017862246425),(679,1085496717980950733),(680,8080642294766793973914),(681,503638508511075218679651362702857299361826),(686,442401),(689,9298167925029865488417),(690,309521583221999196218746953783),(692,1917155),(693,1884387),(694,127008023109774),(695,203424282624101),(699,61356343022191452939870230),(700,9150670557277851410639),(701,1135012671697158205),(702,34231515423619814515075923824446013471),(705,131956026753114),(714,1747451636638908488),(719,299613227610234533879222730786),(721,19647110820264355939172366),(731,139104932765884),(737,36574175444400187866800160),(741,1121531011081502901),(748,14698078355),(749,118211795427475),(755,1058458625931321514),(759,846849518089030855946956030024),(761,1135039063399170220),(768,129207784546474),(772,75264635322574959376261330),(773,1837523629186318408),(774,1932094823784398922),(776,10551929453568162258958),(777,27808651527870649867649046),(784,12617969311018801094687),(793,8080583733674698309770),(794,1843289),(796,139104396075184),(800,1139543210299195573),(801,16926990841650492131721241),(802,8670956121173276352647),(804,9298280541963484332243),(811,5132066196709777698117437411999896),(812,1035926881885814886),(818,849264650346164774728439889952),(819,16643981342),(824,75264524637605818181296335),(830,1035948325181448397),(831,1751918947952836614),(832,9335174030111171772494),(834,14315123789751604543522),(835,1769969634775760968),(836,17614339990117884059277381986131656736),(837,15089887040847405711394),(838,129207314784410),(839,3449143),(841,3514655),(842,3547451),(843,37782916774058281973399612),(845,837768498281513018),(847,7600896314770914394139),(848,8486511193485508591649),(850,3547417),(851,37783211994024354503131168),(852,33853944816845430664527916),(855,19647258443769187041280026),(858,34155733486830477442940945),(859,1121530462063755417),(860,3547423),(863,14794739135668052885538),(864,14942425704640249831496),(867,3186983),(869,32040223802813787805122570),(872,277328793864097631546246447120),(873,14362820694),(874,1085496717980590253),(875,129207314858189),(876,26296202859679909463449614),(877,1058472920723677391),(879,3579082724898160951313),(881,3547447),(883,3416379),(887,37783211994004011390222378),(888,711649014735487006),(894,3547457),(895,3187043),(896,16175169709),(897,1765472633694765134),(900,63140865388219903370051416335550390344),(905,3219811),(906,1121516168412782793),(907,810742502202261534),(908,864790096045736000),(909,1139539913509036205),(912,963203790936997240536834424849),(914,616566985867709920896671506464),(915,132506654941360),(916,3187027),(918,136355146301553),(920,64470093344386203849759068954793607185),(922,138554572914812),(923,981903480452669641),(924,3514711),(926,136905372786864),(927,626446022704158281875865084041),(929,129207784562827),(930,3514715),(938,13892698187),(939,3514721),(942,1040449725315375251),(943,1080944184179867760),(944,11806461178467179749408),(948,1116972981198831736),(950,9298194960924501876829),(954,1040450275608043655),(955,1053922586415644778),(956,8892141388779454971934),(957,3579064710499651502097),(959,128656686399546),(960,16108044462),(961,11806208973589243494429),(963,3416435),(964,3449203),(968,15100747921),(969,131957100052504),(973,129207314391179),(974,129207314800655),(980,37783211994006760236449824),(981,8043600154838469697559),(985,3383667),(990,623992510224929416717212721184),(991,139104396075189),(997,16108044518),(1009,27506309415035393538449433),(1010,1693481561385541688),(1013,3579060206902305873945),(1025,9335169526511208865992),(1027,262472910368780454161027579935),(1031,14698537099),(1033,1499200),(1036,8855477611153751400601),(1044,9298239996920775581789),(1045,1121528814205984944),(1049,26297162157928485549760538),(1050,8043708259925788049435),(1051,6494042131851751071879),(1055,131956832157786),(1061,9298140884736309698590),(1062,128658296782878),(1064,819735405792378934),(1066,837749804301860922),(1068,864771402066083904),(1071,9298276025712023183453),(1072,8855491097759551512599),(1074,981864992377716826),(1076,1008886590141939808),(1077,3383607),(1081,139104932921525),(1083,1135039612953886923),(1085,1121523315976298665),(1088,76171514199764864320848078),(1089,1121523315238363340),(1090,1013393482733314071),(1094,139104932790453),(1096,1139544862318485692),(1097,9298240006267967209642),(1098,129207314800782),(1100,9150296712870456139806),(1101,131955221004312),(1102,8357145113593232685493246939848736),(1107,74962293200719308108980422),(1111,1121528813870309583),(1118,31905163512812197951481212663652155414),(1120,9150593984536695742522),(1124,63774047033422727061168142),(1130,1058466322848497798),(1136,6862873374452841963543),(1144,6369300603218489616740098515394584),(1145,309504657079788835163043348512),(1146,4868318102952712303064178386788377),(1147,2676407966504769991306994939074283230269267994),(1150,32040223802813787805122575),(1158,16108044494),(1162,8043744286519219970071),(1163,36572404390320531703070746),(1164,792352958149339777467081490464),(1165,26296202859679909463449626),(1166,299610809352780439751368302624),(1168,1058456975187476648),(1169,14020088509750865256508),(1180,11437373169657520111647),(1195,113260301787166),(1206,8043645209524696244251),(1207,16108011726),(1208,16108011694),(1209,3383583),(1210,8670956121173276205203),(1212,9150593972441799458873),(1214,113813010899089),(1215,1139547609352282265),(1216,1040449725651321031),(1217,3449209),(1219,72846488039983529633185824),(1225,8486484160886587252763),(1226,8782716688776668839248514517295126),(1228,8634058125027780444298),(1229,3383611),(1231,129207314825423),(1232,15705358542),(1235,86441553801713007995387935),(1237,8855301932278463569979),(1238,13892116495),(1240,187),(1241,16108011627),(1242,10551947470165694996494),(1243,86441775180659589822799886),(1245,11437526296992653131814),(1246,1053962173465329862),(1250,309514328670813196232205615135),(1251,72846340961487381637677238),(1252,131954281111616),(1254,1121523864993988761),(1257,139103993176252),(1258,1058472920455176397),(1262,309520072249192106574746091552),(1263,1139547611097555175),(1264,37783211917454912755327005),(1265,3383643),(1266,240188176272882659873069162527),(1267,2842939),(1268,2580767),(1269,1134987379708313724),(1271,127008023109834),(1275,129206509478086),(1276,2629943),(1280,3449175),(1282,26599578080272879938953242),(1283,3383639),(1285,2547999),(1291,3416445),(1293,131955221053470),(1294,113262583488576),(1295,131955221332032),(1297,18136064257745605194104854),(1298,1414163272303042586),(1299,3416411),(1302,6715326496793754263686),(1303,131957100593242),(1307,124806650757288),(1308,131957100380224),(1309,2398324453952106733582),(1310,131957100101662),(1311,126457662914590),(1312,128656686170142),(1317,1040445326933483655),(1325,188574029594674),(1326,8671005662968670707912),(1327,16980541613),(1329,47524667728132812164930309793295630367),(1330,29621708116834920073412634),(1331,3039553),(1332,176479401689138),(1333,1711436585998450748),(1334,37783211921949166198521888),(1340,1135044010866049236),(1344,1135043456143368222),(1345,927840490828922958),(1346,128656686448704),(1350,1396148323836420118),(1351,1860019085455581206),(1354,94911671576630870917136428),(1357,1414162722278686746),(1358,131956428595296),(1359,129207784136843),(1360,792356587177400500631468638240),(1361,1139543212648317098),(1362,203426093613106),(1363,86749762019726339124682778),(1365,7084369466306188484638),(1367,139104865689773),(1368,1040455773166362759),(1370,131957100642400),(1371,16980476085),(1372,134704537428114),(1374,37781108803955435071840278),(1376,136355147006072),(1377,1058466323049865370),(1380,127007486189710),(1381,136901546647641),(1383,57491484122092335728539755907505143818),(1385,118211393175753),(1386,1117025214578606280),(1388,15100780697),(1389,15100797085),(1392,128656686120984),(1393,13872496542762007986201),(1394,123617277192009961460531234),(1396,120411087618250),(1397,1058470171944280203),(1399,1058466322848080019),(1402,136905573990569),(1404,10551929440923711389721),(1405,27808651491856696322809878),(1406,309504657042854804172140847118),(1407,1121520016703504534),(1408,1040455772629491847),(1409,1053962723422486732),(1412,36574286084320138514333728),(1413,240186967199484584104573526038),(1415,1139547609419391129),(1418,931027632500050764523907579929),(1419,29319698112917294823981078),(1425,12765709902292852490266),(1428,190773052850258),(1430,1139539913509396685),(1431,1139539913509298381),(1432,1085496717511073962),(1435,16926990841650492131721238),(1439,129207314800787),(1442,309517654397557380915957006361),(1443,1121523315238314134),(1444,118761685926023),(1446,129207314800775),(1449,1843233),(1450,1121530462734844057),(1452,1035945575932575944),(1453,1666395640982552619),(1455,16711950551),(1458,10551929453568162258970),(1459,136904768684089),(1460,1121523315976634537),(1462,8560329705974532849870),(1463,1121528813870317752),(1464,1121530463808970968),(1465,269902967976462551764787347462),(1470,129207314825421),(1471,8043618185727237677083),(1472,12765561280205473407007),(1474,9334867740801054752921),(1476,792721505616273543),(1477,74960116241692341310070841),(1478,8855446079355061403737),(1479,11437373169657520209951),(1483,37783396389387154447810586),(1485,132506990280809),(1486,9150422813657874776121),(1489,35062206468091818094813210),(1491,136905372827879),(1492,1540350382927732823),(1493,1139547611097522381),(1494,10551974491763392094230),(1495,15100780689),(1497,72846488039968136470396960),(1499,26599578080275080573018134),(1500,86749319432977109074837529),(1501,128658297012282),(1502,12765556774406822780959),(1505,4612231004015582208029),(1506,11806353092076122865689),(1507,981883686357368922),(1508,9298140900131283918875),(1511,114860719424487787185266717),(1512,8265123232005697019962),(1516,7896044216647773003834),(1521,130306826453197),(1522,1058470170803470504),(1523,11585046203638290464813),(1524,13873091020661667110968),(1525,103674723629439686550159392),(1531,277330306866150144393750085666),(1534,138554170458236),(1536,138553901826172),(1538,128658296766492),(1540,128658297274458),(1542,97024931028144268918579222),(1543,131956831895610),(1544,14698561563),(1545,131956832206944),(1546,14698496027),(1547,129207314800723),(1552,981871590654828571),(1555,12987016787981636984849),(1556,136355549855864),(1557,139103993151661),(1558,9298240006262598221958),(1559,11806479192865622130720),(1562,11806479192865622065184),(1563,981903480452710598),(1564,16108011703),(1566,5131749237812957813606754799583254),(1568,8486367051903113371681),(1570,128658297061440),(1571,203424885522482),(1573,1040451375187288265),(1574,183),(1575,126457663143994),(1578,139103992914077),(1579,7084401006901038776476),(1580,131957100298294),(1581,1558357077675171922),(1583,131955221282874),(1588,1058470170803429519),(1592,128658296733720),(1593,15101263905),(1598,12765561280206010277919),(1603,8634085138376321482785),(1607,8265123235304366096417),(1608,126457663193152),(1609,126458468614234),(1610,75264524651112766155096154),(1612,1008911880251736097),(1615,27808651550403491478626326),(1617,777474102996887604790609461278),(1620,138554170261628),(1622,193),(1623,1040451924875927757),(1624,96768433111182),(1628,10551803340134145040398),(1629,1012672734756945604285275889698),(1630,9298167939323516395550),(1634,26296313544650700127199261),(1637,16174686377),(1638,159),(1639,27506272395444807218233375),(1640,1414190210337841178),(1641,12885426230),(1642,27506087995559712257204238),(1645,126456051654710),(1648,124528251295934270784405529),(1650,9150449853955188408377),(1651,8855419042361449373723),(1654,9150449851754554531870),(1656,37781330205429911982964758),(1657,9150666030035837517881),(1659,26297162157928485549760526),(1660,1008911880251703329),(1663,63145347823020697107979014712485896223),(1664,309514329630048393312789061646),(1665,113812742463633),(1666,9039958558841371214028),(1667,12987052816778924843040),(1668,12987052816778589241376),(1669,120410953392282),(1670,96718677800160054364004384),(1673,8356976724428044529208138765180960),(1674,136354878570616),(1675,27506272463000450896314394),(1676,131956831944768),(1677,138553901154417),(1678,138554573111420),(1681,131955221250102),(1682,9187564042676491477199),(1684,131951999377438),(1685,131956831666206),(1687,131957100331066),(1689,8043645190834743615543),(1691,9335137998015349252265),(1694,9150296712869919252510),(1700,4543710409148386094868209466605594),(1701,113260167569436)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2404126 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb2401083250449 0x12443ae8520805f 0x203c2858ab10416 0xdf42d489c68073) (w 0x59c290848f03de 0xf45808768807b 0x11640785690666 0x124177803f0465)) (q (w 0x1abc379815310d6 0x1aa01fc2e1076a 0x155c337843f0bae 0x1f6a024c7b10eb6) (w 0x1552027c2b100ba 0x28043a7803b0092 0x1c8435989730d72 0x13c34586850da2))) (q (q (w 0x258c43c89510c06 0xc844b5836501fe 0xfa027c8b7063a 0xc8402786af029e) (w 0x25ac1b288b710f2 0x208c022896b19e2 0xe436980ff0306 0x250445b803505c2)) (q (w 0x31342b4857f11a2 0xe602b8003002a 0xfb410388e10941 0x2fa43b040458592) (w 0x28c4ca86f70f42 0x9d402286d301fe 0x203c2b4833301de 0x32bc022404f80de)))) (q (q (q (w 0x24e465d803a808b 0xedc02286d301fe 0x199437e86e30eae 0x194c06e87a10f3e) (w 0x13c469862f00e6 0x1bc44f8ce5006a 0x15a44638853118a 0x15c0018015189a)) (q (w 0x2c04428404f8072 0x15a41b18809007a 0x32e2035c333101e 0x85c1778bad0032) (w 0x1bcc132826712e6 0x660a283b5095e 0x2e2c0f7821b0c81 0x186c30e85eb0b52))) (q (q (w 0x64157880f029a 0x214405e803d1012 0x22b4195832d101e 0x1ac5808325109e) (w 0xc944598021006a 0xe4626804f12f2 0xccc0018569002a 0x3fc036401980ae)) (q (w 0x1b649e88b309ae 0x35438786230bdd 0x100c21e84070d0e 0x1d5c32a8d071a12) (w 0x18c44cd8a071306 0x2c2437986f70df6 0x15fc456806b0766 0x135c331844f0a22))))) (q (q (q (q (w 0x1ae2b4802f0da6 0x1dc683800f1a11 0x3fc05186d90ea6 0x135c035800f85c2) (w 0x1ae2b4802f0da6 0x14843798ab900b5 0x205c0a0886b007a 0xb846628d49171e)) (q (w 0x16e017819d1156 0x6402d806b0069 0x13c01786d30666 0x5401c8057189a) (w 0x7fa00cc0030ad2 0x25e419288b909ae 0x3134027802f0da6 0xc2b480150072))) (q (q (w 0x3c45c405b8032 0x22aa007c4d702e2 0x6402d800f00fe 0xe4027802f0da6) (w 0xc00a8c4d0ad2 0x258c2fa89668033 0x17d4004875e8073 0x2c0401c832500da)) (q (w 0x95469787810da6 0x15a4626801918b2 0x15c00a880f0006 0xcd421180148033) (w 0x73c54e8019033a 0xc0ce8019190e 0x126423682828033 0x2284474880f044a)))) (q (q (q (w 0xda418f8538809f 0x1b9c3a78a251a0e 0x2c5c358897307fa 0x5146628bad140a) (w 0xf202dc0ff09ae 0xb040eb403d8666 0x6640ca81ed00ea 0x3840b3880f06ba)) (q (w 0x215c46f805b101a 0x74201847e80d7 0x342431084bb02a6 0x14ec3278b650c22) (w 0x1e5c35887510e66 0x135c17082ed0136 0x2322037c62f01fe 0x118c28f83db00ee))) (q (q (w 0xa0a038c41d08c2 0x20340b3807100d6 0x215c46f88e900b6 0x18bc03781c31142) (w 0x16c406803d11d6 0x216402786d309ae 0x228417080351602 0x5440785691026)) (q (w 0x22ec46f885700ae 0x237400188e511d2 0x108c19a405b8032 0x272400a819d00b6) (w 0x56001801911ca 0x3fc34f845b1179 0xb84192891703f6 0xd74560877f030a)))))) (q (q (q (q (q (w 0x1b4c23e84a90cee 0xccc0038b03085e 0x31340018057033a 0x514176881e8033) (w 0x1d8448b862f0dea 0x1dfc0c28ca905c2 0xc00c857b1582 0x30341d94019989a)) (q (w 0x1c682867680b7 0x33c465440078666 0x16c1ae80070efe 0x22c56c8283110a) (w 0xc00a80570032 0x1e001890d189a 0x1e00380031509 0x1bdc4ca87a11629))) (q (q (w 0x23443f380a3006a 0x2edc4d686d88033 0x221400c82e100b7 0xf5436982750506) (w 0x2bc01084cf155e 0x1c40783330ab6 0x313400a800300ae 0x1ae0018d2f0033)) (q (w 0x7cc379840d1541 0x2c4166886b0bea 0xc945808cc5151a 0x316407f80390f02) (w 0x6412a86d300d6 0x1c40785690ac2 0x540018c4d00ae 0x1f9c35280168033)))) (q (q (q (w 0x3fc56c87a10d66 0x15ec1ba86530146 0x114039862f0da6 0x214c4688ce511a6) (w 0x8426785690a22 0x15c00c80030ab6 0x5e6268015000e 0x221418589f90765)) (q (w 0x51450240398506 0x1b4c230800507b6 0xe41ea84f3083a 0x5c17084cf0af6) (w 0x15c00c855b0042 0x166268015000e 0x21ac4b58ce10ffd 0xa0c442830b19e2))) (q (q (w 0x5c170800515b2 0x542ad84cf0042 0x3162002cc4d0032 0xe60028c4d0006) (w 0x11667983250e59 0x5c0228cf105a1 0x954369803901fe 0x1c6268569000a)) (q (w 0x16a002c0030032 0xf543698283110a 0xccc2ad80af099e 0x228445d82e1000e) (w 0x272400a8c4d000a 0x5e002800311ca 0x133c14182d9176d 0x3fc2b4855b15b2))))) (q (q (q (q (w 0x1b4c07f8abd101a 0xd45808859009e 0x15a4170801711d6 0x15c003880f002a) (w 0x228400188e91176 0x545a98c4d000a 0x124c1628638800b 0x15ac1398aa30f7e)) (q (w 0x2684003c0ef000a 0x2f4428b4015800a 0x2b5200bc8c3028e 0x662ee81a3079e) (w 0xe600380051775 0x22ca022c00504b1 0x14626804f8372 0x176c3bb4057800e))) (q (q (w 0x7bc2318099013a 0xca43fc8ad31006 0x117c453405b82ae 0xd5411688fc80d7) (w 0x1be435899b1376 0x16403180e90331 0x166401843103de 0x16602c83e51331)) (q (w 0xca43fc805b00d6 0x16e0ab891706ba 0x164031c07708c5 0x2514436812700ee) (w 0xd402d85fb0fee 0xd7417083250652 0xd8c602836106be 0x1b4c6048157122e)))) (q (q (q (w 0x140228c090726 0xe402b8007002a 0x15e003800502f6 0x1194248809d00c9) (w 0x50468585510a42 0x15202cc035101e 0x2cdc3fc80ed040e 0x1b436980590652)) (q (w 0x16e027832505c2 0x1b9c3c38b5b06a9 0x19442718bf680d7 0x1bd43cb83b70ca6) (w 0xd8433b862d00d6 0xb8448b835d06be 0x1ae2fd886d064a 0x11f407f84d71879))) (q (q (w 0x50402c85210da6 0x13c192805b00d6 0x180c0028035073e 0xe402b80450666) (w 0x1c0bd8015000e 0x146074007800a 0x12340f74015800e 0xbcc39b84c9031a)) (q (w 0x81c01cc97112de 0x2cbc4b881af0ff6 0x3b4194856b12de 0x20fc0ab8325166e) (w 0x133c01c405785c2 0x1b4c076805702ea 0xb841928393166e 0x25c40d7839f0156))))))) (q (q (q (q (q (q (w 0x25bc597883f02ae 0x546148c130ad6 0x22da00ac007000a 0xae435a4039873e) (w 0x2405d889480af 0x1b4c32288d48013 0xe7c05580090b86 0x25bc2128c2912e2)) (q (w 0x1c00280151826 0x565b286d28013 0x1400380090f95 0xe7c66d81c6800f) (w 0x29b43d883250dfa 0x3454317803514d6 0x266278c0106ca 0x22c40d283250085))) (q (q (w 0xd942ff894510da 0x161443589ba8087 0x22940af86f305c2 0x313402181c71216) (w 0x18bc1b280090eda 0x313c6008d1508ea 0x263018007000a 0x76a021c2090d09)) (q (w 0x266c4f18a1719fe 0x16e1b286f30dea 0x1342008437159d 0x2e0428d85571246) (w 0x266c3a287570f4e 0x34041cf834b0dda 0x113c499885f02ae 0x136468896b06ca)))) (q (q (q (w 0x266c035cc1506a5 0x50400a406d8de6 0x1a4c46a85230c8a 0xe7c45b816d0dda) (w 0x98c0368c2f186a 0xd402684250ba6 0x2544468896b06ca 0x562df80050ad6)) (q (w 0x1d4c4c18b9b0ca1 0x19a438485d50aae 0x37427184e10c06 0x11cc368404d8a5a) (w 0x155c32885a10b3e 0x1ebc3d687571306 0x138430182af009a 0x155a026c52d01ba))) (q (q (w 0x1bec50b87570e12 0x138c02683b70dea 0x3741b7837309c2 0x14b41cf8ce514da) (w 0x18bc42988c70c06 0x2152026c8cb006a 0x1c640789750c8a 0x37c3328c170971)) (q (w 0x227c36988c101fe 0x574405407399ca 0x1cc322807102d2 0x230c212839f113e) (w 0x234c3178035009a 0x2400a85bf000a 0x176c0f7404d800e 0x832039c35915a6))))) (q (q (q (q (w 0x6bc2e980730836 0x2a6c12088fc80e7 0x1b8c34a89b51376 0xd841af82e10d72) (w 0x104c039407d922e 0x16fc03e87471702 0x1bc3794073806a 0x1be19285a3076e)) (q (w 0x85c15a805d0fb9 0x167c32a84e309a6 0x1cc3d0852b0a52 0xd843ff806f00fa) (w 0xc9448b832906be 0xe7c04388b905c2 0x2f244aa887d006a 0x142b5893512be))) (q (q (w 0x1c00480150b7e 0xcb4365405d809a 0x22b40258279068a 0xc34272805b14da) (w 0x55c2968d0113ba 0x13fa037c3650c5e 0x343409586f30b0a 0x18bc49688a9064a)) (q (w 0x174626806f06ca 0x2400a85bf000a 0x245a02ec04d000e 0x25d4561857b0282) (w 0x1b4c322820d0922 0x3e4078325001e 0x19ac3d8869500d5 0x3c45c831906ca)))) (q (q (q (w 0x174c2ea839f04c6 0x17401a84250b9a 0x142b58015009a 0x22aa007c009000e) (w 0x4f41868015873e 0x231400389431282 0x25e2026c00f006a 0x98c0368c2f073e)) (q (w 0xd402684250ba6 0x3c462894306ca 0x1c002856b0012 0x3e0028c388013) (w 0x30a4007806f107d 0x203c0c6400f800a 0x3c4b78b3f169a 0x1c0028c0f1a3a))) (q (q (w 0x52007c0090b7e 0x16741b280350256 0x24ec49f89430c5e 0x2400788c51282) (w 0x2ff4004c007000a 0x962003c005000e 0x92007c0050012 0x53c20280fb05da)) (q (w 0x33c453686f502a6 0x3434186812b02e2 0x313402782e1064a 0x1c1b2800f0c5e) (w 0x5ec00280091776 0x962003c0050012 0x25ac00280070212 0x1fda004c0051852)))))) (q (q (q (q (q (w 0x1a007c81d15b2 0x221454640158212 0x1361cf88b8804b 0x2b64469886b004a) (w 0x9431a8d12804b 0x180c56c87ff065e 0x51448b804c804b 0xd4012857b104a)) (q (w 0x1c004801511a6 0x302423e8520802b 0x281c0a081570972 0x33845dc8af901e6) (w 0x1b4c638855b099e 0x156c1e684c507aa 0x2400380051776 0x1400a8bfd002a))) (q (q (w 0x13f40f8855e802b 0x10242ad4025903a 0x1fec47a88b4809b 0x303c4d58ad9073e) (w 0x15ac597804d12e2 0x2aa02ec96f0f96 0x55c194806b9872 0x943fb406d981e)) (q (w 0x303c1b1805d0bee 0x245c03540258f96 0x20fc0ab806d004a 0x25bc2b58b2f009a) (w 0x5468e87cb181e 0x260048007000a 0xd43fe80670071 0x1dc44a8932802b)))) (q (q (q (w 0x266c4b98cb9179e 0x1bd450b86f313c6 0x234400a8008804b 0x177c1ea855a802b) (w 0x9428382af0c36 0x2b643c888230fb6 0x144688d15002a 0x1b4a00ac0070012)) (q (w 0x260c57180258af2 0xe1408340398dee 0x1ae42bc83a70da6 0x18742cd86510f42) (w 0x1f9c01c83b7055e 0xe63178663173a 0x1ea202ec39f19c9 0x1744c3806b8baa))) (q (q (w 0xd401c8ad90af6 0x198c002819d189e 0x2400a862f000e 0x17631a81fe8073) (w 0x225401a842518d1 0x2402e803880db 0x11400ac015000e 0x11627986d28073)) (q (w 0x5401c805d1775 0x560048007000a 0x30a4192839f0155 0x5142a1403992e2) (w 0x114c668874902ae 0x194430284050d52 0x15cc221899b1306 0x1ea424e86f30dee))))) (q (q (q (q (w 0xe40b88c2f14da 0x18bc60783651366 0x152400480151852 0x3112003c005000e) (w 0x1c47580050032 0x5620984668013 0x1400380091a31 0x6621285228013)) (q (w 0x324401cc14112da 0x1760038005188a 0x19a407d804b16e5 0x69c0d483551646) (w 0x1ae434a87450f4e 0x14b43c6878b0f66 0x14c19386ca8097 0xd54591865100a7))) (q (q (w 0x1acc3738a271306 0xd6c353406f8d62 0xd540298b2280e7 0x1b8c34a89e3096e) (w 0xdac1b3875b0e9e 0x14e29682e1172e 0x155421f84010d51 0x3b403980530aae)) (q (w 0x16242c0806f034e 0x121c240804b0c4e 0x14541b3836b08fa 0xe7c45082e1172e) (w 0x215c296811d0da6 0x17ec31788bb11be 0x238c01a85f70bfe 0x228417085088097)))) (q (q (q (w 0x10942e98263073e 0x15ac02e804b11b6 0x23a4004862f1176 0x1c01a8c451922) (w 0x120c012404b800a 0x18bc3c38625004b 0x2ca428c405391d2 0x1dc2318413004a)) (q (w 0x18bc02986b10352 0x237401c88e90012 0x34646488c450096 0x193a029c007000a) (w 0x18bc35989830c6a 0x1944090864e80bb 0x1d0456c89830fd2 0x945e18519101a))) (q (q (w 0x6a403b84630826 0x14c2c0805d034e 0x23a4004862f1176 0x12c46e803911c6) (w 0x1468c8c91188a 0xe9c46d4009800e 0x1c6488c450012 0xbcc01a4007800a)) (q (w 0x9633e804c8013 0xba428380a50aad 0x11c0f586f50ea2 0x1f0440483630a5e) (w 0x186a01cc8ad109e 0x1d5457d40478596 0xfe4681404b8a5a 0xb2c04a80b9106e)))))))) (q (q (q (q (q (q (q (w 0xcd46098475006a 0x6ec002819d19f2 0x2d4c00381cf0016 0x108c0e2404d800e) (w 0x1c0268d191922 0x1dea003c19d000a 0x250c48987dd1792 0x14e31d81ee809b)) (q (w 0x17619082b7076d 0x148c324842107e1 0x42c0f7406f8a42 0x122c27583f680e7) (w 0x1fe27a810a80fb 0xcfc41585eb0189 0x95c5b782210692 0x20aa040c5a70042))) (q (q (w 0xd9418d862d00d6 0x22e45b78b710442 0x18b435b406b8042 0x8ac23e847a810f) (w 0x2d1c2cb84c701da 0x315a04ac5ad07d2 0x12cc2f2865f0312 0x18ec2db8d0b0916)) (q (w 0x68404cc1ef07b2 0x2df41f8409b965a 0x18ac316847d0c12 0x2762b385690c4e) (w 0x26e59683f10135 0x2d242ec81e30421 0x7ba051c48b0992 0x28e0518a790b5a)))) (q (q (q (w 0x4da054c5f510e1 0x2602057c2430406 0x2ee26484cb0916 0x2a340a780af061d) (w 0x26d43f340af85c2 0x15b427c80770f56 0x3fc07886d30592 0x1b843ab8c268183)) (q (w 0x53c0a980af0106 0xffc05b82288107 0x1024324899e816f 0x8ca061c6db055a) (w 0x14d408b40c78dc6 0x32e56c88148193 0x1222006c00d1279 0x33e31586270936))) (q (q (w 0x1bb4349879d0351 0xb842e9826306aa 0x11206ac4250ad6 0x233a022c88501fe) (w 0x230c3e188d3053a 0x37624881be81af 0x148c23e8c47153d 0x374378842b0a3a)) (q (w 0x12442ec84c881bf 0x39e580875e81c3 0x194206fc77501bd 0xb8431784b70a8e) (w 0x1094407863281e7 0x3e6135803481ef 0xd207ec2a70069 0x27c01a41078552))))) (q (q (q (q (w 0x45e15f8034813f 0xd208ec29f0069 0xeac01a412192fa 0x49e3bc8034824b) (w 0xd2094c6d50069 0x265401a412b95d6 0x4de43d8034825f 0xd20a1cab10069)) (q (w 0xaac01a41458e36 0x5363228034828f 0xd20a7cb010069 0x7a401a415d8522) (w 0x5a610e803482bf 0xd20b5c2bd0069 0x34dc01a4105820a 0x5de681803482eb))) (q (q (w 0xd2073c0e70069 0x20401a41799496 0x1ae03580348103 0xd2023c0470069) (w 0x2c1ce403580e2 0x5fe540852480e3 0x14e2d680530cbd 0x133c26c82c9017d)) (q (w 0x6261158a22830b 0x62e65680071a55 0x8b41b08159042d 0xd3c1aa82e5045e) (w 0x21ac4cd8127096e 0xcd40fe86f30c72 0x209c1d380471072 0xb842ee8831107a)))) (q (q (q (w 0x15ac2e78263147e 0x33b44208847105e 0x17741808cad000e 0x175437740478316) (w 0x10942e985cd04c6 0x29b42b28070824f 0x21241b28839197a 0x5640938a3e82b3)) (q (w 0xd94170856b1502 0x11c418882f1092 0x1c423830119da 0x32b468c4047995a) (w 0x11e6668046824f 0x3ca0c5c4d71765 0x1bdc43587b31306 0x34a2079cd0d0de6))) (q (q (w 0x2122084c8410212 0x20bc023810901e6 0x1c67688311082 0x11c5a98301195a) (w 0x2b643f64047999a 0x1c33340f39022 0x298a023c047195a 0x1b438a4109995a)) (q (w 0x2cbc1f880a103de 0x305406a406d8ad6 0x2a9c0d340a1884a 0x3fc0508993125a) (w 0xc04023806d017e 0x28409c825c81ab 0x303c07f80d50bee 0x11c4b7806d017e)))))) (q (q (q (q (q (w 0x2860938d2b0602 0xb601685f706a1 0x2866668cad0142 0x333465681091061) (w 0x426666883081ab 0x10a0c6cccd105d 0x8cc5b2801b0406 0x55c55340438c22)) (q (w 0x94695883f134e 0x2fc4b78c0f0142 0x25bc0368ccd0602 0x141408f4025808e) (w 0x94666806d98e6 0x960508047195a 0x289441f81410031 0x30bc379899b03b6))) (q (q (w 0xb84012895f06ca 0x34ac4b78cad1a32 0x364131850c8033 0x17dc4b48365138a) (w 0x15ac01285bf0032 0x34646098c0f05c2 0x66695896f195a 0x14b4050c1b70d5d)) (q (w 0xd942fb883f1326 0x4e468d8cad1a32 0x25bc6958019074e 0x946568c131a32) (w 0xb200ccccd181e 0x666668019195a 0x1b9c2fb81db12bd 0x69c59b86b10272)))) (q (q (q (w 0x20fc0ab82e1004a 0xe44254844a805b 0x11405f871515fe 0x34ac01680ed01fe) (w 0x640128301074e 0x25bc6078127008e 0x2d4c00c4025999a 0x2cbc3404019804a)) (q (w 0xbd40c84025889e 0x176c10080750cbe 0x2154211863f01d6 0x4a43a181ef0d36) (w 0x118a016ccad06b2 0xd407b40458b92 0x1d61f78298806b 0xb2075c5db10aa))) (q (q (w 0x132419181c9145a 0x4d40d88855091a 0x7bc07587e701e2 0xc041ac874307e2) (w 0xd44178cad1176 0x1fc00c8047004a 0x11c00c856b004a 0x1dc1ed8014805b)) (q (w 0x278c0d584bd0a26 0x1d6c3a786b9140e 0x19fc17887c2802b 0x45401383e102ee) (w 0x7bc0748b590826 0x9e46588c710a6 0x94204810b14b9 0x178438040358ad6))))) (q (q (q (q (w 0x9c09a833f0d36 0x42c0aa81510aae 0x13441638613002a 0x14b424184cf17b2) (w 0x3fc01a88c30222 0x20bc280802d017e 0x9418088c511a6 0x5602380190ad6)) (q (w 0x174c1068aef0991 0x203c212814d0916 0x176c03a89ea804f 0x3a61918642805b) (w 0x21240168bc90ffe 0x2162016ccad11d6 0x2944f240eb8012 0xd940ab8d010d5e))) (q (q (w 0x174c20986f10a5a 0x834009886510d2 0x4e2ed80eb00ea 0x2bec08384130ba5) (w 0x1fa429680f10096 0x227203ac8dd11b6 0x1fc44cd852d0de6 0x1d403387f311e2)) (q (w 0x266c5f3407585c2 0x11dc23980eb8d52 0x2f140b98b450de6 0x1ee43f083650646) (w 0x20c441d884b1072 0x16fc211801300ea 0x9c24b82e10c06 0xfc4012807f03de)))) (q (q (q (w 0xfc40f78027005a 0xb840128cad00fe 0x11c00c8501002a 0x2d2009c56b0e86) (w 0x257c49a8bc90906 0x236a016c2e11092 0x76a03ac8dd0262 0x1a5a03fc9a713d2)) (q (w 0x174c2e784130baa 0x20c407f8074816b 0x198431f8c9480eb 0x1cc3f884290cbe) (w 0xc6c03f87f10852 0xb8407f806719e2 0x1bcc3d380a680e7 0x29e376899b0eae))) (q (q (w 0xd3c08ac2630169 0x32f441c8483014e 0xd9409480731076 0x2fc01a802d00ea) (w 0xc0465685010026 0x15ac012844f0b7e 0x5417080470032 0x2f6407a81108027)) (q (w 0x231418080bf0fce 0x4e6668012802b 0x6400984230205 0x3fc64f4013995a) (w 0x156a012c83111b6 0x446280802d8772 0x4e02380190026 0x47e1ae863d1121))))))) (q (q (q (q (q (q (w 0x18e41a78ccb0516 0x7ba093caa304c6 0x1f61f8810b00fa 0x4c6551811d0c71) (w 0x7bc2d9863f1505 0x10a432f810b0cc2 0x18fc32c41358fda 0x42c33081ef0b66)) (q (w 0x17fc09684cf0cbe 0x3fc678831b026a 0x1f460080bf00ce 0x11d46488a3f0262) (w 0x4c0238cad189e 0x15ac2a783010252 0x4c65686a10032 0x4a66568c9080fb))) (q (q (w 0x1db460080a703b5 0x4a423a8a3f1926 0x96c0238c4f05c2 0x4c00c856b00fa) (w 0x1f60098cad0d42 0x332c145811f0769 0x266c31c86f3055e 0x33c2053caa3024e)) (q (w 0x1f207ac32301ea 0x27e45c7407d999a 0x4c648411f8766 0x17fc0794127995a) (w 0x3fc55e400f801e 0x3c0f38a3f01e7 0x2d7c05f80f50546 0x313c17080a71802)))) (q (q (q (w 0x640238301024e 0x2d4c2b5807d0026 0x35405f400f80fa 0xc04007842513de) (w 0x20ec26b82448027 0x6605f8ccd108e 0x133c66682451075 0xc00c40478592)) (q (w 0x11c6568301001e 0x32b400780030602 0x11e0018a1a8033 0x646668cad001e) (w 0xf0465680468033 0x11e00c8ccd001e 0x1f6212817904a5 0x2b6469e85451879))) (q (q (w 0x3432053c847017e 0x29c424817f14ce 0x2fc03e88390906 0x2002053c8470602) (w 0x29c07b8c21062e 0x2aac41788311436 0x32b40078003108e 0x333418080470032)) (q (w 0x211c54081588033 0x1cfc06d80b8808f 0x11c01b8141170a 0xfac59f88390906) (w 0x20ec26b8a1b0112 0x6ec19a8cf91932 0x211c555801900e2 0xc418882f0602))))) (q (q (q (q (w 0x645a98cad001e 0xe2438b4019999a 0xde07781750676 0x133c44c87b301bd) (w 0x11c68681710de6 0x211c55580371092 0x20ec17088310602 0x21242ee818a806f)) (q (w 0x7ba053c4d702e2 0x98c2058b311a16 0x266c4dd834f0456 0x3b40a08c2110d6) (w 0x1e0c06989170de6 0x2fc01b880106c6 0xc044238aab014e 0xde41d82e11062))) (q (q (w 0x44a053c0ef0445 0x29c02381670e4e 0x3264082823d0112 0x20ec01b800b066a) (w 0x20c418088471556 0x3bc0ba8222806f 0x139c22180ea808f 0x1ea453686f3093a)) (q (w 0x2a04686836502e2 0x2b643f080471092 0xb8442386030b7e 0x61c10a8a94808f) (w 0x7c17786c90d9a 0x524435899b1376 0x34c48b86f30296 0x11c40083630f06)))) (q (q (q (w 0x209c423857f0b7e 0x20c401b8b5305c2 0xc044238aab105e 0x64656800f0006) (w 0xc544064003999a 0xc0404d80bf198a 0x18f465688bb001e 0x25fc3f440198006)) (q (w 0x246c59b80bf01e2 0xc180801912da 0x6665688bb05c2 0x102405f81230fd1) (w 0x235c59788830852 0xc6c02884cf0bf2 0x4dc0a287190032 0x3c0018301195a))) (q (q (w 0x1ae40098a1c8033 0x246a009ccad0f1a 0x27423e80bf1822 0xc18080130c56) (w 0x32b445d82e1001e 0xb2450e401f8ace 0x2fc07887e909f2 0x7c4b6891b166e)) (q (w 0xb84001800f0602 0x287200fccad1176 0x18b436b865f0812 0xc0098627013a) (w 0x32b445d82e1001e 0x162c61b40138ace 0x13e435b89cd0c76 0x220c0928196806f)))))) (q (q (q (q (q (w 0x25cc46b874f030a 0xdc3f4854d0bf2 0x11e46d88e70602 0x120c266828104f5) (w 0x4c46d8047017e 0x642b3801f0636 0x22ec41888e705c2 0x32b4001800f0b7e)) (q (w 0x109449040138602 0x10a458740198266 0x25c00e8082803f 0x1fb41708bb701d2) (w 0x2c2c62f80d110b6 0x223400ec4cf0812 0x15fc07f8019003e 0x2cb40a281370026))) (q (q (w 0xc007809b017e 0x2232023c301195a 0x11c38b8a1b0812 0x3c0a28137165a) (w 0x2cbc44140478006 0xb84074889a8107 0x160c62f897f02ae 0x3c00180830266)) (q (w 0x1a6c6678bc68113 0x160c1248c5e813b 0x7c5878b2f099e 0x48c3f340a78006) (w 0x2e605f8cad17b2 0x218c06ac05d0aa5 0x55c3c386f31252 0x246c36e886b06c2)))) (q (q (q (w 0x2e41708a8d023e 0x97404e82e5014e 0xc0404480bf01fe 0x198c325857f0b7e) (w 0x5140078003026e 0x151426c826c813b 0x20c00f80bf0fc2 0x1c5c41c8a1b165e)) (q (w 0x4c023809d105e 0xc0078145026e 0x2c2c3f640478602 0x14400f84cf0812) (w 0x3c00180ff0032 0x1c5c00f87e08107 0x26c59680bf0106 0xc0078145026e))) (q (q (w 0x15da04dc301195a 0x1a6c5e389210906 0x34cc12480b8813b 0x27402880a7099e) (w 0x32b404480bf01fe 0x3c00181370602 0x255a044c31b028a 0x1c5c3f0801f165e)) (q (w 0xc8c04d8089108a 0x4dc0a280470636 0x11e0098003001e 0x32b41f880950131) (w 0x2ca044c00f0006 0x30ac1088a3707e6 0x5a455b863305ee 0x3c04485e30842))))) (q (q (q (q (w 0x317a044c5670006 0x10943c6865b0302 0xf642e8812f0b5a 0x10a400c85e501f2) (w 0x2560078003003e 0x3fc007857f0039 0xf6200ec301017e 0xd2400c85ad0bca)) (q (w 0x159c04a801d111a 0x22405f80ff0dae 0xc0078013008e 0x2eda00cc301195a) (w 0xf9c62f80d1059e 0x7457a863b03de 0x2cc1ed8503068e 0x3fc36b80190b5e))) (q (q (w 0x4c0238089017e 0x661808003001e 0x133c214812d0fd9 0x17442d684250cc2) (w 0x3fc2f280f907b2 0x16bc28180b2803b 0xc6c191801d0106 0x4c001800f0032)) (q (w 0x22436b8301017e 0x1f450d4019808e 0x223200cc00f0032 0x178c55b401d87e2) (w 0xc00ec01d0107 0x7bc31d8a5e812b 0x29a204cc3f11896 0x297c48c82e10c5a)))) (q (q (q (w 0x2640b0844918be 0xc2f280f90ba2 0xfea04dc567001e 0xb84074889b09f2) (w 0xfb42c18c5f02ae 0x276001800f0166 0xc6c19180371135 0x3e404c809b02c2)) (q (w 0xc04a809d146e 0x11433a4037801e 0x1b641ae883500ee 0xb1a022c11f1236) (w 0x2fc4618483062a 0x17e402240958c7a 0x2052022c0ff04ba 0x1442678249062a))) (q (q (w 0xb840c180450636 0x2fc07f863d012a 0x4c0238019006e 0x5a028c3010006) (w 0x2a94022401798aa 0x1d1c3c6801705c2 0x2fc07f8567025e 0x3e42f285d10826)) (q (w 0x4c00c8047006e 0x127c31240458602 0x28043c482eb036a 0x1afc24187410f1e) (w 0x214c46388c3002e 0x198200bc2770cc6 0x2042029c42900a6 0x8da04ac16118aa))))))))) (q (q (q (q (q (q (q (q (w 0x2540298d330906 0x17e400b82e10306 0xc6c190831d0272 0x3e42e88413008a) (w 0x3fc2b3864b0bca 0x11c00c8037017e 0x32b4001800f0026 0x107c03140178602)) (q (w 0x120c1a3805319ee 0xc4618c5f0172 0x11618080bf001e 0xd841af87870aa5) (w 0x47c36e892910c6 0x1141708a8d0606 0x198c325857f0b7e 0xc0401b80bf01fe))) (q (q (w 0xc05983db047e 0xb8452d4063801e 0x18b4267804505fa 0x18c18d865d0cc2) (w 0x28dc2d780b307b6 0xdc05f8051002e 0x4c1808003001e 0x5e00c80470ace)) (q (w 0xde05983ed1435 0x3e404c81611435 0x7600e8037146e 0xe2400f85e30ce9) (w 0x2ea41fd40378c7a 0x316c2e840458166 0x179407c838b0736 0x1f8401b8045146e)))) (q (q (q (w 0x1ce43a28ca3066e 0x120c3c6878b0d2a 0xb8400e80bf099a 0x6400b882f1072) (w 0xc0078013008e 0x1f448240138602 0x4c49f800f0bf2 0x25fc05380be802f)) (q (w 0xc0409b8145067a 0x3a43f9800f0006 0xb8465688dd027a 0xb240204019918a) (w 0x1fcc001800f09f2 0x32b446e813d01d2 0x9ea00ec8c505c2 0x7405f84830bf2))) (q (q (w 0x5c49380190ace 0x231441d893f05c2 0x277c18085bf0026 0x2da2009c00f0006) (w 0x140a00bc5af16da 0x16bc2c9859104a2 0x4e66680128033 0xdc38c81cf0e2d)) (q (w 0x4dc0a28cf91932 0x3c0018cad199a 0x31540ad401d8026 0xdc00586d700a6) (w 0x179407c829a808f 0x1e2c39c8045146e 0x36c0238c8f099a 0xcd467c8c99006e))))) (q (q (q (q (w 0xc6568ccd021e 0xde0098071001e 0x18f400f831503a1 0x7601b801c803f) (w 0x7a01bc1450679 0x2cbc00c401f8106 0xc00f8037002e 0x32b4009800b001e)) (q (w 0x11c64c4017803a 0x3c0018ccd19f2 0x6600b8cad0026 0x17e4666827b1075) (w 0x159c00c89270906 0x231449f82e1002e 0x4c03885bf003a 0x4e007800313be))) (q (q (w 0x180455b81370925 0x5e0a2802d0bc6 0x223455b85e30771 0x2240b1838c8033) (w 0xb436b868d13a6 0x4c00c8017195a 0xb200ec003001e 0x4c00e8c2b0842)) (q (w 0x6451b401d8006 0xc01680128033 0xc5af8012803f 0xf6c14b855a806f) (w 0x4ec3c587390166 0x178c339862d017e 0x5c2b3801d003e 0xc180800f0026)))) (q (q (q (w 0x87c4e9838d15b6 0xc00b8019003e 0xdc0098cad001e 0x33341a18ba2802f) (w 0x2d7c05f858318be 0x30ac1ae862d083e 0x7c4e98c5514be 0x4c00e801701de)) (q (w 0xd3a009c0030602 0x2e241fa401786ca 0x6ec005833519f2 0x30b406684c28017) (w 0x4ac1f881430176 0x136444d401983de 0x7618d833f176e 0x133c2538c111409))) (q (q (w 0x2fc07f801d0cbe 0x10462f8a1b0032 0xf6c0f7863f0016 0x474249859900c2) (w 0x224c666813701fa 0xc1808cad074e 0x82a005c00f0026 0xfc403780e1153e)) (q (w 0x30c2c888810066 0xc00585a7095a 0x832005c00f0026 0x148c1738a9f0286) (w 0x2c21086010dae 0x1dd4108400b801e 0xfc4051401981ba 0x28dc2d685ca803b)))))) (q (q (q (q (q (w 0x10a41fd86610cbe 0x19c08f889b0636 0x286c1708365039e 0x10439a8c5f143e) (w 0x2fc6568ccd00fa 0xc009800b003a 0x28da00fc301001e 0xfec5b78b7105f2)) (q (w 0x3fc09687e7099e 0x22fc417810f0fd6 0x3c65688bb118a 0x192428e40338006) (w 0x745d385c915d2 0x3c0098003003e 0x41c231401f8016 0xde00f84210ba2))) (q (q (w 0x19c44d84f90031 0x1cd462f8a1f1436 0x3c0018cad199a 0x352c17140198026) (w 0x1b5a023c0ff01e6 0x2c0b480370032 0xd945324019803e 0x1cd462f8a1f05c2)) (q (w 0x32bc23e85230282 0x32b400c844717c6 0x2c2b38013001e 0x7c0b2801f0842) (w 0xed2005c00f0006 0x11c4307860b15ca 0x1a242ab84d509a2 0x43a00cc52d00ba)))) (q (q (q (w 0x1d3c00c801f999a 0x144c3a389e30dfa 0x234c461852d0906 0x231c45d88cf118a) (w 0x15fc2df8cad10a6 0x23aa01bc013001e 0x2f2468b405180ea 0x6202ec849126a)) (q (w 0x664228839104e 0x2d9467382b30085 0x10c00c883a8087 0x15bc6178c350642) (w 0x1d5c34787890de6 0x1bb4374899b0d26 0x14402e8365069e 0x3c2bf85bf195a))) (q (q (w 0x2fc01b82e10026 0x124c1728ccd0602 0xc449813704c6 0x2c227800f0026) (w 0x212440389348033 0x12140db803e8087 0x1e340c9862b0076 0xc74190873b0eb6)) (q (w 0x218c48a811f02de 0x2fc49889291072 0x1761b282e10602 0x133442281b705b9) (w 0x16fc02e807f0a5a 0xb8418080bf0afe 0x249a030c3650ace 0x10c030883b00fe))))) (q (q (q (q (w 0xc0405f85bf00a2 0x3334030c56705c2 0x3c0098cad0032 0xc0405f8413006e) (w 0xd3a031c00b089e 0x32f41b2851313ce 0xb8468b81571062 0x32f4306406f8906)) (q (w 0x159c266827b0f16 0x120c03782630b9e 0xb842df8c8f0ac6 0x104c01b8063199a) (w 0x113c0058013195a 0x1842031c301017e 0x1d3c35c8a0706ae 0xf5c23885570eb6))) (q (q (w 0x113c07f861302aa 0x1354268818d00df 0x113c2bf85bf0d12 0x14b446788c710a6) (w 0x120c00988d3118a 0x3c44180bf1186 0xdc00f83010006 0x220c05f844f195a)) (q (w 0x1d61808003001e 0x1e344188695002d 0x323c24184cd04f6 0xb84666804300c2) (w 0x17442b3826300ea 0x220c05f80630b9a 0xc2df8301195a 0x4c2f9800b001e)))) (q (q (q (w 0x120c08c4017889e 0x18e424893501fe 0x15f406c81570141 0x1cd450f8a1b1052) (w 0x16fc65685830082 0x1d6666801318be 0x286a041c0170016 0x2560e78089999a)) (q (w 0x5c0418041143e 0x1ec1bc4017995a 0x20bc060850f0356 0xed41b98ccd042e) (w 0xc7419086fd0d72 0x11e402b82b90eb6 0x230c3e1852d01ae 0x22ec46788c511a6))) (q (q (w 0xc046568853118e 0x1c7202bc003001e 0x20e443184190326 0x1ee4988929126a) (w 0x20e65682db1075 0x1ec1ed848319ed 0x118c17289f700ee 0x14409b801917ca)) (q (w 0x32b44ea80bf00c2 0xc00785bf0602 0x15c20f844f086a 0x2c00b81250106) (w 0x27bc00740198026 0x1740c982ba80f7 0x24a449a892710c6 0x17618080bf1262))))))) (q (q (q (q (q (q (w 0x4940818ccd0031 0x287a00bc017195a 0x73c50d4019995a 0x1d466680190082) (w 0x5e00580170107 0x10a45b783fb06e1 0xab40058013002a 0x3c0018017115e)) (q (w 0x1cc65e8724802b 0x1c0c38982290086 0x15fc2df8cad00a2 0x113c301800b0026) (w 0xc45780bf055a 0xb84180800f002e 0x5740818ccd002a 0xc00b800f195a))) (q (q (w 0x1ce1f8815e802b 0xabc26784f90365 0x1cc1e9873d14f2 0xcc44040738b4e) (w 0x3c1808073017e 0x32b445d80170006 0x4c46988c5002a 0xce666800b1186)) (q (w 0x236c46b896d0681 0x32b441888dd11d6 0x133c0ae804c80e7 0x3c00b884902be) (w 0xc009800b002a 0x2fc48a812c809b 0x1fc40af84cf09f2 0x20e4493890300ce)))) (q (q (q (w 0x14b439240998602 0x1bcc0e989cc8137 0x1fc4cd87f3017e 0x26c41d81db00ce) (w 0xc04039804d0132 0x5c2d3800b0026 0xb8400a8003001e 0xcd2005cccd0066)) (q (w 0x32b40058ccd02ba 0x2e001800f002e 0x2dbc1fd833f0949 0x1f400740158852) (w 0x220c20f807a802f 0x142019c003001e 0x22ec01980bf199a 0x5c0098301195a))) (q (q (w 0x1344209806e809b 0x120c344803709aa 0x3334441882f017e 0x230c02b852d024a) (w 0x231c46788c511a6 0x15fc2df830110a6 0x113c0098003001e 0x13541dd4037802e)) (q (w 0x92407f86ff0c26 0x2124241822902ae 0xb844aa89350086 0x47c18e805c8087) (w 0xc0405f82e100fe 0x120c05a405186ca 0xd940288839197a 0x2c07c857f0086))))) (q (q (q (q (w 0x1340308301017e 0xcc22780370b7e 0x32b40078013002e 0x250c028883a8087) (w 0x3c2bf85bf0086 0xdc02680170026 0xc1498ccd0066 0x7200bc00b001e)) (q (w 0x864095842b0bce 0x226c27c80dd0eea 0x3e46668a1b00ce 0x5c62f8735143e) (w 0x3c00180130016 0x181c337401d995a 0x1d6c3d8803b0aae 0x216c0b781930e76))) (q (q (w 0xc7407f85f9120e 0xce1708365023e 0xf7436886c10dbd 0x253448781a5042e) (w 0xc74190803310ea 0xb842df80ff023e 0x2fc13b808906ca 0x10439a8301003a)) (q (w 0x5c2bf8c5f143e 0x32b400780130016 0xc149801700ea 0x86200bc00b001e) (w 0x10944078179167e 0x6400ec00b001e 0xcc04a80408067 0xc149801d002e)))) (q (q (q (w 0x31a00ec00b001e 0x31f465887470456 0xcd40b5883107d6 0x236c666852d0906) (w 0x32b445d88dd11d6 0x7400b80710026 0x7a019c00b01f2 0x2d9c1e3401f995a)) (q (w 0x8ac05a85670b1a 0xfac1b284291962 0x5ac65e8483024a 0x1c464783350ac6) (w 0x77c1cc81cf01f2 0x6246584037999a 0x20ec1f580ff027a 0x1c4656833502d6))) (q (q (w 0xd94666801f01f2 0x7c17080371286 0xc0078cad0066 0x7400b800b0026) (w 0x5c00e8082802f 0x3c001800b0526 0x18b44f0880a8017 0xc8c3f38b5515b2)) (q (w 0x32b445d80030636 0x12f40a88260802f 0x1bcc4b98a07034e 0x28ec1db801b00f2) (w 0xae4072820f09ba 0x2ebc56c87c30fce 0x15fc07f80170392 0x22ec4638853089e)))))) (q (q (q (q (q (w 0x120c00988d3195a 0x7e405f83a71186 0xc0400780030016 0x20ca00bc8cf031a) (w 0x9ec2988533016e 0x94241824912da 0x237c47588db1062 0x4c2bf85bf195a)) (q (w 0xe9c0fc80bf089e 0xc0400780030016 0x4843ee401d85c2 0x2124031819b0826) (w 0x21f44aa8969126a 0x2fc009864b0b7e 0xc00583a703f2 0x5c00e8301001e))) (q (q (w 0x3cc06587f0803f 0x324400402580fe 0x20e43f0848315b2 0x7400f80f5004a) (w 0x2c1d381f9017e 0xb84180800f0006 0x2c5a98ccd002e 0x2c001800f01c6)) (q (w 0x1cd200cc019002f 0xc8c1e480ed19e2 0x13c407080ad185a 0x762b081f10f36) (w 0x7600e86d70059 0x286c5af8047017d 0x317c170801d0e6a 0x4c001800f0602)))) (q (q (q (w 0x7600c80170016 0x1f2200fc01718bd 0x226c35782b90f22 0x36403381570bf2) (w 0x160c39a8a1b06ca 0x2c00985bf003e 0x333400e8019002e 0xc071800e8027)) (q (w 0x2a001c00b0026 0x192001c00316a6 0x1f2a005c0030922 0x6c057400f8006) (w 0x3fc3088b6502a6 0x32b451c40138466 0x104c09040178006 0x766668cec8033))) (q (q (w 0x32b40028ccd1479 0x1e4a002c003001e 0x1dc04f8a3d012e 0x15a448688190ada) (w 0x1e1c37980d4803f 0x1b74435835f06c2 0x961708b8f023e 0x66c11b80190fad)) (q (w 0x198c20a8a2f0906 0x218451e864b121a 0xb84002801f017e 0xc0400780171a5e) (w 0xc2fa88711292 0xc8c02987f88033 0x21c4012831b0032 0x198c2bf85f51292))))) (q (q (q (q (w 0x1400f80bf0c96 0x3c00b8d2f05c2 0x660018a3d0602 0x339c12488f71719) (w 0x28f400c83ad145e 0x2fc2b4890d04e2 0x34bc1708005003e 0xc04001800f002e)) (q (w 0x9619187e2800b 0x922002cccd0009 0x2c44078a2f0c6a 0x24340a78a3d0032) (w 0xb8400f80bf0ad2 0xc00780171a5e 0x1666680050602 0x1c0e7806d1569))) (q (q (w 0x146668cad147a 0x1ef2002c003002e 0x1cec3ad803f0076 0x1ddc0b78193017a) (w 0x2a42fa8949127a 0xd9408f8321063a 0x244073401785c2 0xe1c00b4019901e)) (q (w 0x28bc40780190bea 0x2184079807f059a 0x53c00f8067017e 0x15fc2b48301147a) (w 0x14168890d001e 0xc51c8d2f05c2 0x23a002cccd195a 0x342fa893f199a)))) (q (q (q (w 0xc0028cad16a6 0x32b40038108800b 0x32b4003818c801f 0x19542018594802f) (w 0x52c4c1805f0cfe 0x1bdc080853d0946 0x34c48e89171612 0xf440083630f06)) (q (w 0x203c0a786f1017a 0x20f44138ced000a 0x15a401780bf011a 0x1c423800f0006) (w 0x661808017195a 0xccc17e83db1379 0x234676800517d6 0xc2b4802f017e))) (q (q (w 0x32b40038847001e 0x213400c8301002e 0x32b400380031482 0x20ec5208423066a) (w 0xc0028cad000e 0x2a3c6704019999a 0x17a41ea87e10a8a 0xbc2ad84cf1766)) (q (w 0x140078a41109a 0x6400b80030ad2 0x1c423830119da 0x333400c8b53195a) (w 0x7e666824e8033 0x3c405f84f90ff1 0xb841808a8d171e 0x2fc02c8c08805b)))))))) (q (q (q (w 0x29401481a9136e 0x15542ac83b7087a 0x21ac34987570de6 0x32b4622802d0dc2) (w 0x1f5c43889491776 0x4426789a10846 0xc08685fb0bfe 0x7c18080050032)) (q (w 0xa6002801901de 0x10544978249003d 0x1fe427c8429017e 0x4426780290646) (w 0x2eec4d085ff0bf6 0x32b4622810d02f6 0x1407780030602 0x21cc252401f8032))) (q (w 0x3bc0018569028e 0xa600280190b4e 0x943fc401f803e 0x13c42828c09017e) (w 0x17ec2ad84cf0ce2 0x31140868bbb1342 0x140018301195a 0x12c01f0032)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,15772106807),(2,16107651127),(3,136352328269855),(4,14430101639),(5,569518614692949140881238179895),(6,128657893703713),(7,16644522048),(8,1139547611097399374),(9,767609266316565853067062542367),(10,9187564043224837619865),(11,16644522042),(12,139104865435703),(14,1116998272918429726),(15,1139533863509745696),(16,14564114486),(18,1139537162044629024),(19,71032730817087860811407567),(20,139103724585015),(21,100067437764751),(24,120906233110589793607778386),(26,616566986015756821276210618572),(28,16626320778784763668195720066206530534864043892762),(29,67797768039999964398932169738355474454),(34,103372345096023934717616215),(36,39461938150166757315176349699717342854711643226144),(37,4198810400709563766922617561538582),(39,128658296979510),(42,70730241094255822408695914),(45,794795287732159825144460042271),(51,4611978784842451247129),(52,7890565455356656166736593024065546),(53,5111783787106088913445938946031648),(62,129208120205519),(63,2535526531840143661293822783258655),(64,76473745654668519332560950),(66,69823436008529866393845783),(67,1121514517064523893),(69,15100985398),(73,126457663111222),(85,131956831862838),(95,14362787926),(98,819754099772031030),(103,111838108754749273594544146),(119,16980517037),(124,15772000427),(131,1400975),(133,1135044011470029001),(134,1139547610627752038),(136,9187564045425606140111),(138,581900127385037355377347756075),(139,11879686289),(141,4422025862299828705672540457263126),(146,129206509478033),(155,136904701657257),(159,27808651550404043046469658),(162,139103993348269),(175,136905372786904),(182,777458384895080181466887807025),(189,128658297323616),(190,1182075619270065670947624350678892814490804234),(219,37783101264017565484982304),(237,94905288935630121780789279),(238,12214255646),(247,14228750536),(260,14351832620417824284678),(280,1324114368224616454),(281,11437373171306787553311),(303,8634112154476527411223),(336,14351814606019314769930),(342,9187564045424532250829),(356,127008090284239),(393,8670902071378999722038),(410,1008911880251637793),(443,512534682573562469200165068814),(476,136904298930380),(485,1805998431794724936),(529,16174932113),(534,1932061834408574990),(598,1121528813870399654),(603,1396148323836420134),(637,981902930159517831),(640,1085496718249287885),(671,27808651527870649867649038),(686,442401),(692,1917155),(693,1884387),(811,5132066196709777698117437411999896),(819,16643981342),(832,9335174030111171772494),(834,14315123789751604543522),(837,15089887040847405711394),(839,3449143),(841,3514655),(855,19647258443769187041280026),(860,3547423),(867,3186983),(873,14362820694),(912,963203790936997240536834424849),(916,3187027),(920,64470093344386203849759068954793607185),(926,136905372786864),(929,129207784562827),(938,13892698187),(959,128656686399546),(963,3416435),(985,3383667),(1010,1693481561385541688),(1031,14698537099),(1062,128658296782878),(1064,819735405792378934),(1077,3383607),(1083,1135039612953886923),(1088,76171514199764864320848078),(1094,139104932790453),(1111,1121528813870309583),(1145,309504657079788835163043348512),(1209,3383583),(1217,3449209),(1229,3383611),(1232,15705358542),(1240,187),(1243,86441775180659589822799886),(1280,3449175),(1285,2547999),(1298,1414163272303042586),(1312,128656686170142),(1346,128656686448704),(1380,127007486189710),(1381,136901546647641),(1392,128656686120984),(1402,136905573990569),(1406,309504657042854804172140847118),(1449,1843233),(1455,16711950551),(1471,8043618185727237677083),(1493,1139547611097522381),(1501,128658297012282),(1502,12765556774406822780959),(1534,138554170458236),(1540,128658297274458),(1559,11806479192865622130720),(1562,11806479192865622065184),(1568,8486367051903113371681),(1570,128658297061440),(1574,183),(1578,139103992914077),(1580,131957100298294),(1620,138554170261628),(1622,193),(1624,96768433111182),(1638,159),(1641,12885426230),(1642,27506087995559712257204238),(1656,37781330205429911982964758),(1664,309514329630048393312789061646),(1681,131955221250102),(1682,9187564042676491477199)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2404126 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x2eac1dc80150cad 0x32b400f80250b4e 0x6400280ef0602 0x342fd810c802b) (w 0x158400a80190006 0x5601480150376 0x1c00ccccd1099 0x148200fc003195a)) (q (w 0x240a0880f0016 0x76c05f8a251812 0x1bcc426825f1336 0xc046178cf1199a) (w 0x545fe83651342 0x2eec1708cad188a 0x133c02a40098006 0xc3c39880bf01da))) (q (q (w 0x21ac0348c090466 0x1bcc0a9815712e6 0x26841808c350d5e 0x21c44a482e106ca) (w 0x54c03c842c8017 0x960b6817d0dda 0x1a43138acb0e61 0x54c2c489730f66)) (q (w 0x30d4357800b0de6 0x21c44ac87d7004a 0xc6c17083651292 0x19ac04380be8017) (w 0x1a4c34787a70026 0xd3c37686e91336 0xb8418085c10b8a 0x12425d40138bf6)))) (q (q (q (w 0x1d3c68080cf0076 0x6c01187871402 0x1acc4b986b90002 0x1ca439082310d62) (w 0x6342868b0d8e 0xd9413282b111e5 0xb8418280008037 0x82403c8afc8003)) (q (w 0x1c82011c0fb0542 0x4011830f1416 0x1f54009801b0d0a 0x17ec43689450fee) (w 0xc6c17083650016 0x641908323063a 0x7c00284230012 0x2ff46568c451776))) (q (q (w 0x5ec00189a1002a 0x333462040018006 0x4006817b0bf6 0x2fa000c003195a) (w 0x64180807f16be 0x2ff400f8d251812 0xb846568c45002a 0x400189a11776)) (q (w 0x60008b53000a 0x164a004cccd1091 0x12dc11586670fca 0x1bcc37b886b1306) (w 0x32b40038001185e 0xc0400e80030ad2 0x540048cad000e 0x5c0078cad000e))))) (q (q (q (q (w 0xcd42118a408013 0x140018009199a 0x245a98cad000e 0x21dc01584628013) (w 0x15a425685a70e7a 0x140048003002a 0x57a005c3010002 0x19c4408ae109f2)) (q (w 0x1400080090ad2 0x2a1452080151952 0x2c001877f195a 0x31344164001999a) (w 0xe65680070002 0x40554005999a 0x1f462c4009989a 0x45c2c68cb08017))) (q (q (w 0x223406280f9028a 0x7bc31d865b15ea 0x312006c1251592 0x3e09b8145111a) (w 0x280462a80450189 0x2ef408d8741010a 0x22a4241882d113e 0x401082c9017e)) (q (w 0x2dfc00680390eaa 0x316445a85f51156 0x20b4005844f1152 0x8465688a1113e) (w 0x3600080050012 0x1e1c1e585670061 0x13542688439001e 0xddc29f8cd50d62)))) (q (q (q (w 0x22340068077136e 0x22ac456864b0cc6 0x316405f848316fe 0x2c01082c91152) (w 0x32b4450889f105a 0x160008009000a 0x14b40db805b1869 0x22a400288b906ca)) (q (w 0x22d4455882d0016 0x465688a1113e 0x15746668c4d0012 0x42ae40058002) (w 0x404580048013 0x140401a4005989a 0x132424688508017 0x22a402580ed09f6))) (q (q (w 0x4fa006c021004e 0x2dfc241852d022a 0x34369800b1152 0x228444f88b906ca) (w 0x42c0f7856b0e86 0x422786810042 0x1465680070a02 0x340418985d28017)) (q (w 0x15ac0058077020e 0x140434088b906ca 0x144168007089e 0x22ac65688a1113e) (w 0x444003400b8002 0x2c0028cad105a 0x1aa005cccd0002 0x113c45782ad0d02)))))) (q (q (q (w 0x227c65688a1000a 0x772005c00b0002 0x32b40058007800e 0x4027400b8002) (w 0x44035400b8016 0x1422780070042 0x444f8cad1142 0x42ae8c4d0016)) (q (w 0x140008d22800b 0x32b46694007989a 0x4049400b8002 0x227a002cc4d000a) (w 0x202006c001189a 0x1c0008cad189a 0x3c626806a801f 0x1c000800d0016))) (w 0x333400480050006 0x1362 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z886 := (m.upC 17 0 [16, 21] (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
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
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1873 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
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
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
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
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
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
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h23 h55 h57 h59 h61 h95 h97 h104 h110
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u119 := (R u55 Z2806 55)
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2404126 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3940,(R u1 Z9 1),(R u1 Z9 1)⟩,Z828,(R u34 Z1810 34),(R u55 (R Z2829 u23 23) 55)⟩,⟨⟨Z318,(R Z4017 u23 23),Z318,Z318⟩,(R u18 Z1087 18),(R u57 Z2070 57),Z3318⟩,⟨⟨Z532,Z4103,Z532,Z532⟩,Z1341,Z2266,Z3632⟩,⟨Z694,Z1539,(R u55 Z2595 55),Z3829⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3957,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z909 82),Z1886,(R u57 Z2921 57)⟩,⟨⟨Z347,Z4035,Z347,Z347⟩,(R u95 Z1160 95),(R u34 Z2132 34),Z3434⟩,⟨⟨Z575,Z4120,Z575,Z575⟩,Z1399,(R (R (R Z2325 u110 110) u111 111) u125 125),Z3683⟩,⟨Z726,(R u127 (R u95 Z1598 95) 127),Z2656,Z3864⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3975,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u18 Z971 18),(R u34 Z1918 34),Z3010⟩,⟨⟨(R u1 Z411 1),Z4054,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1212,Z2200,Z3493⟩,⟨⟨Z618,Z4139,Z618,Z618⟩,Z1437,Z2349,Z3737⟩,⟨Z780,(R u34 (R u1 Z1666 1) 34),(R u55 Z2701 55),Z3901⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3996,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1012 82),(R (R (R Z2005 u104 104) u111 111) u119 119),(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z486,Z4072,Z486,Z486⟩,(R u57 Z1248 57),Z2235,Z3578⟩,⟨⟨Z646,Z4158,Z646,Z646⟩,Z1502,(R (R (R (R Z2485 u104 104) u110 110) u111 111) u128 128),Z3769⟩,⟨Z797,Z1766,Z2783,Z3919⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3944,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 (R u1 Z840 1) 18),(R u98 Z1827 98),(R u55 Z2863 55)⟩,⟨⟨Z330,(R Z4022 u23 23),Z330,Z330⟩,(R u18 Z1095 18),Z2086,Z3327⟩,⟨⟨Z543,Z4107,Z543,Z543⟩,(R (R Z1363 u31 31) u59 59),Z2270,Z3639⟩,⟨Z703,Z1545,(R u55 Z2607 55),Z3837⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3962,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 (R Z916 u66 66) 82),Z1894,(R (R (R u57 Z2935 57) u59 59) u61 61)⟩,⟨⟨Z377,Z4040,Z377,Z377⟩,(R u95 Z1169 95),(R u98 Z2151 98),Z3452⟩,⟨⟨Z593,Z4125,Z593,Z593⟩,Z1404,Z2330,Z3697⟩,⟨(R (R Z748 u31 31) u47 47),Z1617,Z2679,Z3874⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3980,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u18 Z982 18),(R u98 Z1938 98),(R Z3016 u121 121)⟩,⟨⟨(R u1 Z424 1),Z4058,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1217,(R (R Z2219 u111 111) u123 123),Z3505⟩,⟨⟨Z624,Z4143,Z624,Z624⟩,Z1441,Z2435,Z3745⟩,⟨Z784,(R u34 Z1723 34),Z2732,Z3906⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4000,(R Z272 u2 2),(R Z272 u2 2)⟩,(R Z1046 u23 23),Z2013,(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z498,Z4077,Z498,Z498⟩,(R u18 Z1293 18),Z2250,Z3593⟩,⟨⟨Z652,Z4164,Z652,Z652⟩,Z1508,Z2511,Z3795⟩,⟨Z810,Z1780,Z2793,Z3925⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3949,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 (R u65 Z866 65) 82),(R Z1850 u104 104),(R Z2885 u64 64)⟩,⟨⟨Z334,(R Z4026 u23 23),Z334,Z334⟩,(R u82 Z1113 82),Z2103,Z3335⟩,⟨⟨Z548,Z4112,Z548,Z548⟩,(R u95 Z1372 95),Z2276,Z3651⟩,⟨Z718,(R u127 (R u95 Z1583 95) 127),(R (R Z2641 u119 119) u123 123),Z3849⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3966,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z940 u23 23),(R Z1903 u97 97),(R u57 Z2968 57)⟩,⟨⟨Z400,Z4044,Z400,Z400⟩,Z1196,(R u98 Z2163 98),Z3462⟩,⟨⟨Z606,Z4129,Z606,Z606⟩,Z1414,Z2335,Z3716⟩,⟨(R u95 Z756 95),(R (R Z1628 u31 31) u64 64),Z2690,Z3879⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3984,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z998 82),(R u55 Z1961 55),(R (R Z3093 u59 59) u64 64)⟩,⟨⟨(R u65 Z441 65),Z4063,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1224,Z2224,Z3546⟩,⟨⟨Z631,Z4149,Z631,Z631⟩,(R (R Z1470 u31 31) u61 61),Z2453,Z3759⟩,⟨Z789,(R u98 Z1737 98),(R (R Z2750 u119 119) u125 125),Z3910⟩⟩,⟨⟨⟨Z293,Z4007,Z293,Z293⟩,Z1069,Z2025,Z3221⟩,⟨⟨Z518,Z4083,Z518,Z518⟩,(R u18 Z1305 18),Z2255,Z3613⟩,⟨Z659,Z1514,(R u34 (R u18 Z2557 18) 34),Z3813⟩,⟨Z816,Z1791,Z2804,Z3930⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3953,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z902 82),Z1873,(R (R Z2908 u104 104) u119 119)⟩,⟨⟨Z342,(R Z4030 u23 23),Z342,Z342⟩,(R u82 Z1121 82),(R u34 Z2122 34),Z3372⟩,⟨⟨Z558,Z4116,Z558,Z558⟩,(R Z1391 u123 123),(R (R Z2302 u47 47) u61 61),Z3665⟩,⟨(R Z722 u110 110),(R u127 (R u95 Z1592 95) 127),(R (R Z2646 u119 119) u123 123),Z3860⟩⟩,⟨⟨⟨Z172,Z3971,Z172,Z172⟩,Z962,(R u34 Z1910 34),Z2991⟩,⟨⟨(R Z404 u104 104),Z4049,(R Z404 u104 104),(R Z404 u104 104)⟩,Z1202,(R (R Z2193 u47 47) u59 59),Z3467⟩,⟨⟨Z614,Z4134,Z614,Z614⟩,Z1430,Z2342,Z3722⟩,⟨(R Z772 u111 111),(R u95 Z1634 95),Z2696,Z3897⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3988,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z1008 82),(R u55 Z1974 55),Z3112⟩,⟨⟨(R u65 Z449 65),Z4068,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1228,Z2230,Z3561⟩,⟨⟨Z637,Z4153,Z637,Z637⟩,(R u95 Z1487 95),(R (R Z2460 u47 47) u64 64),Z3763⟩,⟨Z793,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2767,Z3914⟩⟩,⟨⟨⟨Z302,Z4013,Z302,Z302⟩,(R u18 Z1077 18),Z2031,(R (R (R Z3227 u110 110) u125 125) u128 128)⟩,⟨⟨Z525,Z4093,Z525,Z525⟩,(R u82 Z1329 82),Z2259,Z3617⟩,⟨Z667,Z1530,(R u98 (R u82 Z2583 82) 98),Z3820⟩,⟨Z821,(R Z1796 u97 97),(R u63 (R u55 Z2814 55) 63),Z3935⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3941,(R u1 Z14 1),(R u1 Z14 1)⟩,(R u18 (R u1 Z833 1) 18),(R u34 Z1811 34),Z2859⟩,⟨⟨(R Z323 u23 23),(R Z4018 u23 23),(R Z323 u23 23),(R Z323 u23 23)⟩,(R u18 Z1088 18),(R u57 Z2076 57),Z3319⟩,⟨⟨Z539,Z4104,Z539,Z539⟩,Z1344,Z2267,Z3633⟩,⟨Z695,Z1540,Z2598,Z3830⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3959,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z910 82),Z1887,(R u57 Z2922 57)⟩,⟨⟨Z353,Z4036,Z353,Z353⟩,Z1161,(R u34 Z2134 34),Z3437⟩,⟨⟨Z588,Z4122,Z588,Z588⟩,Z1400,(R (R (R Z2326 u110 110) u111 111) u125 125),Z3684⟩,⟨Z729,(R u127 (R u95 Z1599 95) 127),Z2664,Z3866⟩⟩,⟨⟨⟨Z194,Z3976,Z194,Z194⟩,(R u18 Z972 18),(R u34 Z1922 34),(R Z3012 u121 121)⟩,⟨⟨(R u1 Z417 1),Z4055,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1214,Z2205,Z3495⟩,⟨⟨Z620,Z4140,Z620,Z620⟩,Z1438,Z2351,Z3738⟩,⟨Z781,(R u34 (R u1 Z1668 1) 34),(R u55 Z2704 55),Z3902⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3997,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1023,(R (R (R Z2008 u104 104) u111 111) u119 119),Z3177⟩,⟨⟨Z488,Z4073,Z488,Z488⟩,Z1256,Z2240,Z3579⟩,⟨⟨Z648,Z4160,Z648,Z648⟩,Z1503,(R (R (R Z2486 u104 104) u111 111) u128 128),Z3773⟩,⟨Z805,Z1769,Z2787,(R Z3922 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3945,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 (R u65 Z859 65) 82),(R u98 Z1828 98),(R u55 Z2865 55)⟩,⟨⟨Z331,(R Z4023 u23 23),Z331,Z331⟩,(R u82 Z1103 82),Z2091,Z3328⟩,⟨⟨Z544,Z4108,Z544,Z544⟩,(R (R Z1364 u31 31) u59 59),Z2271,Z3641⟩,⟨Z705,Z1546,Z2623,Z3840⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3963 u23 23),(R u65 Z126 65),(R u65 Z126 65)⟩,Z917,Z1898,(R (R (R u57 Z2938 57) u59 59) u61 61)⟩,⟨⟨Z380,Z4041,Z380,Z380⟩,(R u95 Z1172 95),(R u98 Z2152 98),Z3456⟩,⟨⟨Z594,Z4126,Z594,Z594⟩,Z1407,Z2331,Z3703⟩,⟨(R (R Z749 u31 31) u47 47),Z1618,Z2680,Z3875⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z3981 u23 23),(R u1 Z206 1),(R u1 Z206 1)⟩,(R u18 Z983 18),(R u98 Z1950 98),Z3071⟩,⟨⟨(R u1 Z426 1),Z4059,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1218,(R (R Z2221 u111 111) u123 123),Z3521⟩,⟨⟨Z626,Z4144,Z626,Z626⟩,Z1447,Z2446,Z3746⟩,⟨Z785,(R u34 (R Z1729 u2 2) 34),Z2736,Z3907⟩⟩,⟨⟨⟨Z275,Z4004,Z275,Z275⟩,Z1053,Z2016,(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z504,Z4078,Z504,Z504⟩,(R u18 Z1297 18),Z2252,Z3594⟩,⟨⟨Z653,Z4167,Z653,Z653⟩,Z1509,(R (R Z2538 u97 97) u121 121),Z3799⟩,⟨Z813,Z1781,Z2794,Z3926⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3950,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u18 Z886 18),Z1852,Z2898⟩,⟨⟨Z335,(R Z4027 u23 23),Z335,Z335⟩,(R u82 Z1115 82),(R (R Z2114 u97 97) u121 121),Z3337⟩,⟨⟨Z551,Z4113,Z551,Z551⟩,Z1375,(R (R Z2297 u47 47) u61 61),Z3656⟩,⟨(R Z719 u110 110),(R u127 (R u95 Z1586 95) 127),(R (R Z2642 u119 119) u123 123),Z3854⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3967,(R u65 Z130 65),(R u65 Z130 65)⟩,Z950,(R Z1904 u97 97),(R u57 Z2969 57)⟩,⟨⟨(R Z401 u104 104),Z4045,(R Z401 u104 104),(R Z401 u104 104)⟩,Z1197,(R Z2166 u110 110),Z3463⟩,⟨⟨Z611,Z4131,Z611,Z611⟩,Z1424,Z2337,Z3718⟩,⟨(R u95 Z758 95),(R (R Z1629 u31 31) u64 64),Z2691,Z3881⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3985,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 Z999 82),(R u55 Z1964 55),(R (R Z3094 u59 59) u64 64)⟩,⟨⟨(R u65 Z443 65),Z4064,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1225,Z2226,Z3547⟩,⟨⟨Z632,Z4150,Z632,Z632⟩,(R (R Z1471 u31 31) u61 61),(R (R Z2456 u47 47) u64 64),Z3760⟩,⟨Z790,(R u98 Z1739 98),(R (R Z2752 u119 119) u125 125),Z3911⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4008,(R Z294 u66 66),(R Z294 u66 66)⟩,Z1070,Z2026,(R (R (R Z3224 u110 110) u125 125) u128 128)⟩,⟨⟨Z519,Z4085,Z519,Z519⟩,(R u82 Z1319 82),Z2256,Z3614⟩,⟨Z663,Z1515,(R u34 (R u18 Z2560 18) 34),Z3816⟩,⟨Z818,Z1792,Z2805,Z3931⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3954,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z903 82),Z1875,(R (R (R Z2909 u104 104) u119 119) u128 128)⟩,⟨⟨Z344,(R Z4032 u23 23),Z344,Z344⟩,Z1126,(R u34 Z2125 34),Z3385⟩,⟨⟨Z559,Z4117,Z559,Z559⟩,Z1394,Z2320,Z3666⟩,⟨(R Z723 u110 110),(R u127 (R u95 Z1594 95) 127),Z2647,Z3861⟩⟩,⟨⟨⟨Z184,Z3972,Z184,Z184⟩,Z964,(R u34 Z1911 34),Z3003⟩,⟨⟨(R Z405 u104 104),Z4050,(R Z405 u104 104),(R Z405 u104 104)⟩,(R Z1205 u23 23),(R (R Z2195 u47 47) u59 59),Z3488⟩,⟨⟨Z615,Z4135,Z615,Z615⟩,Z1432,Z2343,Z3724⟩,⟨Z777,(R u95 Z1640 95),Z2697,Z3898⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3993,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z1009 82),(R u55 Z1977 55),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨(R u65 Z450 65),Z4069,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1229,Z2231,Z3572⟩,⟨⟨Z638,Z4154,Z638,Z638⟩,(R Z1498 u125 125),(R (R (R (R Z2482 u104 104) u110 110) u111 111) u128 128),Z3764⟩,⟨Z794,Z1746,Z2776,Z3916⟩⟩,⟨⟨⟨Z305,Z4014,Z305,Z305⟩,(R u18 Z1081 18),Z2034,(R (R Z3228 u110 110) u125 125)⟩,⟨⟨Z529,Z4095,Z529,Z529⟩,(R u82 Z1331 82),Z2261,Z3618⟩,⟨Z668,Z1533,(R u98 (R u82 Z2586 82) 98),Z3821⟩,⟨Z822,Z1799,(R u63 (R u55 Z2817 55) 63),Z3936⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3942,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 (R u1 Z836 1) 18),(R u34 Z1813 34),(R u55 Z2860 55)⟩,⟨⟨Z328,(R Z4019 u23 23),Z328,Z328⟩,(R u18 Z1089 18),(R u57 Z2080 57),Z3321⟩,⟨⟨Z541,Z4105,Z541,Z541⟩,Z1349,Z2268,Z3635⟩,⟨Z699,Z1541,(R u55 Z2601 55),Z3833⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3960,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u82 Z912 82),Z1892,(R (R (R u57 Z2933 57) u59 59) u61 61)⟩,⟨⟨Z363,Z4038,Z363,Z363⟩,(R u95 Z1163 95),(R u34 Z2137 34),Z3439⟩,⟨⟨Z589,Z4123,Z589,Z589⟩,Z1401,(R (R Z2327 u110 110) u125 125),Z3686⟩,⟨Z735,(R u95 Z1600 95),Z2670,Z3868⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3977,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u18 Z974 18),(R u34 Z1923 34),(R Z3013 u121 121)⟩,⟨⟨(R u1 Z420 1),Z4056,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1215,Z2211,Z3496⟩,⟨⟨Z621,Z4141,Z621,Z621⟩,Z1439,Z2354,Z3739⟩,⟨Z782,(R u34 (R u1 Z1669 1) 34),(R u55 Z2713 55),Z3903⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3998,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1032,(R (R (R Z2009 u104 104) u111 111) u119 119),Z3196⟩,⟨⟨Z489,Z4074,Z489,Z489⟩,Z1288,Z2242,Z3589⟩,⟨⟨Z650,Z4161,Z650,Z650⟩,Z1504,(R (R (R Z2487 u104 104) u110 110) u128 128),Z3774⟩,⟨Z807,Z1777,Z2788,Z3923⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3946,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 (R u65 Z862 65) 82),(R u98 Z1839 98),(R u55 Z2866 55)⟩,⟨⟨Z332,(R Z4024 u23 23),Z332,Z332⟩,(R u82 Z1107 82),Z2094,Z3331⟩,⟨⟨Z545,Z4109,Z545,Z545⟩,(R (R Z1366 u31 31) u59 59),Z2273,Z3642⟩,⟨Z711,Z1547,Z2624,Z3841⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3964,(R u65 Z127 65),(R u65 Z127 65)⟩,Z926,(R Z1900 u97 97),Z2965⟩,⟨⟨Z387,Z4042,Z387,Z387⟩,(R Z1178 u119 119),(R u98 Z2157 98),Z3458⟩,⟨⟨Z600,Z4127,Z600,Z600⟩,Z1412,Z2332,Z3704⟩,⟨(R (R Z750 u31 31) u47 47),Z1620,Z2681,Z3876⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z3982 u23 23),(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 Z985 18),(R (R Z1955 u104 104) u110 110),Z3087⟩,⟨⟨(R u65 Z434 65),Z4060,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1222,(R (R Z2222 u111 111) u123 123),Z3524⟩,⟨⟨Z628,Z4145,Z628,Z628⟩,Z1452,Z2448,Z3756⟩,⟨Z786,(R u98 Z1735 98),(R (R Z2747 u119 119) u125 125),Z3908⟩⟩,⟨⟨⟨Z287,Z4005,Z287,Z287⟩,Z1064,Z2019,(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z512,Z4079,Z512,Z512⟩,(R u18 Z1299 18),Z2253,Z3595⟩,⟨Z654,Z1510,(R (R Z2539 u97 97) u121 121),Z3800⟩,⟨Z814,Z1789,Z2795,Z3928⟩⟩⟩,⟨⟨⟨⟨Z88,Z3951,Z88,Z88⟩,(R u18 Z890 18),Z1854,(R (R (R Z2906 u104 104) u119 119) u128 128)⟩,⟨⟨Z336,(R Z4028 u23 23),Z336,Z336⟩,(R u82 Z1119 82),(R (R Z2115 u97 97) u121 121),Z3339⟩,⟨⟨Z554,Z4114,Z554,Z554⟩,(R u95 Z1378 95),(R (R Z2299 u47 47) u61 61),Z3661⟩,⟨(R Z720 u110 110),(R u127 (R u95 Z1588 95) 127),(R Z2643 u119 119),Z3858⟩⟩,⟨⟨⟨Z141,Z3969,Z141,Z141⟩,Z952,Z1905,(R u57 Z2971 57)⟩,⟨⟨(R Z402 u104 104),Z4046,(R Z402 u104 104),(R Z402 u104 104)⟩,Z1199,Z2170,Z3464⟩,⟨⟨Z612,Z4132,Z612,Z612⟩,Z1426,Z2339,Z3719⟩,⟨(R u95 Z764 95),(R (R Z1630 u31 31) u64 64),Z2692,Z3895⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3986,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u82 Z1000 82),(R u55 Z1968 55),(R (R Z3096 u59 59) u64 64)⟩,⟨⟨(R u65 Z446 65),Z4065,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1226,Z2228,Z3553⟩,⟨⟨Z633,Z4151,Z633,Z633⟩,(R (R Z1473 u31 31) u61 61),(R (R Z2458 u47 47) u64 64),Z3761⟩,⟨Z791,(R u98 Z1740 98),Z2753,Z3912⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4009,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1074,Z2028,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z522,Z4087,Z522,Z522⟩,(R u82 Z1325 82),Z2257,Z3615⟩,⟨Z664,Z1516,(R u34 (R u18 Z2561 18) 34),Z3817⟩,⟨Z819,(R Z1794 u97 97),(R u63 (R u55 Z2808 55) 63),Z3933⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3955,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z906 82),Z1880,(R (R (R Z2910 u104 104) u119 119) u128 128)⟩,⟨⟨Z345,(R Z4033 u23 23),Z345,Z345⟩,Z1156,(R u34 Z2128 34),Z3395⟩,⟨⟨Z564,Z4118,Z564,Z564⟩,Z1395,(R (R (R Z2323 u110 110) u111 111) u125 125),Z3670⟩,⟨Z724,(R u127 (R u95 Z1595 95) 127),Z2652,Z3862⟩⟩,⟨⟨⟨Z185,Z3973,Z185,Z185⟩,Z967,(R u34 Z1916 34),Z3004⟩,⟨⟨Z406,Z4051,Z406,Z406⟩,Z1210,(R (R Z2196 u47 47) u59 59),Z3489⟩,⟨⟨Z616,Z4136,Z616,Z616⟩,Z1433,Z2344,Z3733⟩,⟨Z778,(R Z1658 u128 128),Z2699,Z3899⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3994,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1010 82),(R Z1980 u47 47),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z455,Z4070,Z455,Z455⟩,(R u57 Z1239 57),Z2232,Z3574⟩,⟨⟨Z643,Z4156,Z643,Z643⟩,Z1500,(R (R (R Z2483 u104 104) u110 110) u111 111),Z3765⟩,⟨Z795,Z1751,Z2781,Z3917⟩⟩,⟨⟨⟨Z309,Z4015,Z309,Z309⟩,(R u18 Z1082 18),Z2064,(R (R Z3229 u110 110) u128 128)⟩,⟨⟨Z530,Z4099,Z530,Z530⟩,(R u82 Z1332 82),Z2262,Z3619⟩,⟨Z670,Z1536,(R u98 (R u82 Z2587 82) 98),Z3823⟩,⟨Z823,(R u34 Z1800 34),(R u63 (R u55 Z2820 55) 63),Z3938⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z3943 u23 23),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 (R u1 Z838 1) 18),Z1824,(R u55 Z2862 55)⟩,⟨⟨Z329,(R Z4020 u23 23),Z329,Z329⟩,(R u18 Z1094 18),(R u57 Z2083 57),Z3325⟩,⟨⟨Z542,Z4106,Z542,Z542⟩,(R Z1362 u31 31),Z2269,Z3637⟩,⟨Z702,Z1542,(R u55 Z2606 55),Z3835⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3961,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z914 82),Z1893,(R (R (R u57 Z2934 57) u59 59) u61 61)⟩,⟨⟨Z372,Z4039,Z372,Z372⟩,(R u95 Z1166 95),(R u98 Z2145 98),Z3445⟩,⟨⟨Z590,Z4124,Z590,Z590⟩,Z1403,(R (R Z2328 u111 111) u125 125),Z3690⟩,⟨(R (R Z747 u31 31) u47 47),Z1606,Z2678,Z3873⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3979,(R u1 Z200 1),(R u1 Z200 1)⟩,(R u18 Z981 18),(R u98 Z1937 98),(R Z3015 u121 121)⟩,⟨⟨(R u1 Z421 1),Z4057,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1216,(R (R Z2217 u111 111) u123 123),Z3498⟩,⟨⟨Z622,Z4142,Z622,Z622⟩,Z1440,Z2355,Z3741⟩,⟨Z783,(R u34 Z1719 34),(R u55 Z2716 55),Z3904⟩⟩,⟨⟨⟨Z262,Z3999,Z262,Z262⟩,Z1043,(R (R Z2010 u111 111) u119 119),Z3197⟩,⟨⟨Z497,Z4075,Z497,Z497⟩,(R u18 Z1290 18),Z2243,Z3591⟩,⟨⟨Z651,Z4163,Z651,Z651⟩,Z1507,Z2488,Z3794⟩,⟨Z808,Z1778,Z2789,Z3924⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3947,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 (R u65 Z864 65) 82),(R u98 Z1841 98),(R u55 Z2869 55)⟩,⟨⟨Z333,(R Z4025 u23 23),Z333,Z333⟩,(R u82 Z1109 82),Z2097,Z3333⟩,⟨⟨Z547,Z4110,Z547,Z547⟩,(R (R Z1367 u31 31) u59 59),Z2275,Z3644⟩,⟨Z714,Z1548,Z2630,Z3847⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3965,(R u65 Z128 65),(R u65 Z128 65)⟩,Z937,(R Z1901 u97 97),(R u57 Z2966 57)⟩,⟨⟨Z393,Z4043,Z393,Z393⟩,Z1182,(R u98 Z2158 98),Z3460⟩,⟨⟨Z605,Z4128,Z605,Z605⟩,Z1413,Z2333,Z3706⟩,⟨Z755,(R Z1627 u31 31),Z2682,Z3878⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3983,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z997 82),Z1958,(R (R Z3092 u59 59) u64 64)⟩,⟨⟨(R u65 Z437 65),Z4061,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1223,Z2223,Z3525⟩,⟨⟨Z630,Z4146,Z630,Z630⟩,(R (R Z1469 u31 31) u61 61),Z2450,Z3758⟩,⟨Z787,(R u98 Z1736 98),(R (R Z2748 u119 119) u125 125),Z3909⟩⟩,⟨⟨⟨Z288,Z4006,Z288,Z288⟩,Z1065,Z2020,(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z513,Z4081,Z513,Z513⟩,(R u18 Z1302 18),Z2254,Z3596⟩,⟨Z657,Z1513,(R u34 (R u18 Z2551 18) 34),Z3810⟩,⟨Z815,Z1790,Z2802,Z3929⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3952,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u18 (R Z900 u2 2) 18),Z1867,(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z341,(R Z4029 u23 23),Z341,Z341⟩,(R u82 Z1120 82),Z2117,Z3341⟩,⟨⟨Z556,Z4115,Z556,Z556⟩,(R u95 Z1384 95),(R (R Z2300 u47 47) u61 61),Z3663⟩,⟨(R Z721 u110 110),(R u127 (R u95 Z1589 95) 127),(R (R Z2645 u119 119) u123 123),Z3859⟩⟩,⟨⟨⟨Z161,Z3970,Z161,Z161⟩,Z961,(R u34 Z1906 34),(R u57 Z2972 57)⟩,⟨⟨(R Z403 u104 104),Z4048,(R Z403 u104 104),(R Z403 u104 104)⟩,Z1200,(R (R Z2191 u47 47) u59 59),Z3465⟩,⟨⟨Z613,Z4133,Z613,Z613⟩,Z1427,Z2341,Z3721⟩,⟨(R u95 Z767 95),(R (R Z1631 u31 31) u64 64),Z2693,Z3896⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3987,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 Z1007 82),(R u55 Z1970 55),Z3111⟩,⟨⟨(R u65 Z447 65),Z4067,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1227,Z2229,Z3560⟩,⟨⟨Z634,Z4152,Z634,Z634⟩,(R u95 Z1475 95),(R (R Z2459 u47 47) u64 64),Z3762⟩,⟨Z792,(R u98 Z1742 98),Z2762,Z3913⟩⟩,⟨⟨⟨Z300,Z4010,Z300,Z300⟩,Z1076,Z2029,(R (R (R Z3226 u110 110) u125 125) u128 128)⟩,⟨⟨Z524,Z4091,Z524,Z524⟩,(R u82 Z1328 82),Z2258,Z3616⟩,⟨Z665,Z1529,(R u98 (R u82 Z2577 82) 98),Z3818⟩,⟨Z820,(R Z1795 u97 97),(R u63 (R u55 Z2811 55) 63),Z3934⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3956,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z907 82),Z1881,(R (R Z2911 u104 104) u128 128)⟩,⟨⟨Z346,Z4034,Z346,Z346⟩,(R u95 Z1157 95),(R u34 Z2131 34),Z3415⟩,⟨⟨Z565,Z4119,Z565,Z565⟩,Z1398,(R (R Z2324 u110 110) u111 111),Z3680⟩,⟨Z725,(R u127 (R u95 Z1597 95) 127),Z2655,Z3863⟩⟩,⟨⟨⟨Z187,Z3974,Z187,Z187⟩,Z970,(R u34 Z1917 34),Z3007⟩,⟨⟨(R u1 Z408 1),Z4053,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1211,Z2198,Z3491⟩,⟨⟨Z617,Z4137,Z617,Z617⟩,Z1436,Z2345,Z3735⟩,⟨Z779,(R u34 (R u1 Z1663 1) 34),Z2700,(R Z3900 u23 23)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3995,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1011 82),Z1997,(R (R Z3120 u123 123) u128 128)⟩,⟨⟨(R Z484 u2 2),Z4071,(R Z484 u2 2),(R Z484 u2 2)⟩,(R u57 Z1242 57),Z2233,Z3575⟩,⟨⟨Z645,Z4157,Z645,Z645⟩,Z1501,(R (R (R Z2484 u110 110) u111 111) u128 128),Z3767⟩,⟨Z796,Z1753,Z2782,Z3918⟩⟩,⟨⟨⟨Z315,Z4016,Z315,Z315⟩,(R u18 Z1083 18),(R u57 Z2067 57),Z3317⟩,⟨⟨Z531,Z4101,Z531,Z531⟩,(R u82 Z1334 82),Z2265,Z3620⟩,⟨Z671,Z1538,Z2594,Z3824⟩,⟨Z827,(R u34 Z1801 34),(R u63 (R u55 Z2823 55) 63),Z3939⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
