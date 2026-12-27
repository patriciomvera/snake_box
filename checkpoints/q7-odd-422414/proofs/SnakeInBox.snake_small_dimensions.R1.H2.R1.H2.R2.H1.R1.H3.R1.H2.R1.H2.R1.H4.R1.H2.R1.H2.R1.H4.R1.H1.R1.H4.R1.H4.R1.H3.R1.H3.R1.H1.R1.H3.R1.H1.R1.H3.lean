import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s2573322 : Store4 := (node (node (node (node (node (lf 1161964990027087878) (lf 61026049777679) (lf 1777753) (lf 128653061865496)) (node (lf 1728691) (lf 828762948696850582) (lf 106994141352965631956762658) (lf 119858981978166)) (node (lf 3394471143134332141580) (lf 680003) (lf 1990771) (lf 15704342624)) (node (lf 1876137) (lf 4058707078566841499662) (lf 3326211) (lf 1876137))) (node (node (lf 112710479126669) (lf 62125695688721) (lf 1794139) (lf 128653330300956)) (node (lf 12282175639) (lf 12416622745) (lf 4353927054535982596166) (lf 126456320278586)) (node (lf 8117414157133615890572) (lf 127008023109831) (lf 112434528969722038816768052) (lf 15435956326)) (node (lf 126455515512999) (lf 53331750363153) (lf 3178821) (lf 126455515512999))) (node (node (lf 96217938927759) (lf 12550840499) (lf 53332555817037) (lf 128653464518686)) (node (lf 101715094462601) (lf 103366643826858) (lf 128108407095464) (lf 119860592590926)) (node (lf 87971601760398) (lf 15638012041) (lf 545000433883349048) (lf 87971601760398)) (node (lf 15637749897) (lf 14698602707) (lf 3187075) (lf 15637749897))) (node (node (lf 114910844690577) (lf 12685090997) (lf 6510338079) (lf 11677491246)) (node (lf 50031738724379) (lf 4228341807) (lf 68726792233005) (lf 14362214486)) (node (lf 88521357598865) (lf 14832738507) (lf 563017030879117372) (lf 88521357598865)) (node (lf 128655344124075) (lf 9003002018649834406036) (lf 9664593936) (lf 128655344124075)))) (node (node (node (lf 92919001391241) (lf 4058562945234340462606) (lf 66526963769431) (lf 10201563160)) (node (lf 10537345173) (lf 101167352037526) (lf 133056343867619) (lf 128655075131446)) (node (lf 103914386186381) (lf 1745097) (lf 4501537042520552914994) (lf 1015904)) (node (lf 125356406571176) (lf 114363102478534) (lf 3195173) (lf 125356406571176))) (node (node (lf 1171471) (lf 97318524493969) (lf 4501428942933745811482) (lf 10469998620)) (node (lf 118209782161559) (lf 33539064422427) (lf 128108608643271) (lf 12483231802)) (node (lf 3468267126628559306774) (lf 5436416071) (lf 134705476960436) (lf 15704391786)) (node (lf 3825541159) (lf 114912858284177) (lf 3342661) (lf 3825541159))) (node (node (lf 95668115996815) (lf 133603213631667) (lf 68725987057749) (lf 10604216350)) (node (lf 119309428007061) (lf 1548349) (lf 4501501009324950700074) (lf 126457662455886)) (node (lf 18144022470673) (lf 120410416455883) (lf 8389615723) (lf 18144022470673)) (node (lf 32438747488267) (lf 7852466261) (lf 86871082516496) (lf 32438747488267))) (node (node (lf 7674638256168252850316) (lf 16443154581) (lf 6376054863) (lf 11677728814)) (node (lf 10671595675) (lf 4228243487) (lf 7584211051) (lf 14630518874)) (node (lf 10805813401) (lf 15906513101) (lf 1007679) (lf 10805813401)) (node (lf 11879686315) (lf 52232641470487) (lf 85772107743256) (lf 11879686315)))) (node (node (node (lf 109962438312073) (lf 96218744414351) (lf 66526963769429) (lf 102265050841116)) (node (lf 954862087519273109) (lf 66524279136297) (lf 958565) (lf 12214829110)) (node (lf 103914386137229) (lf 1876181) (lf 134156727894194) (lf 917605)) (node (lf 56628540203047) (lf 1712209) (lf 3309867) (lf 56628540203047))) (node (node (lf 25840603766799) (lf 797232803100295312) (lf 120410684874907) (lf 10603749406)) (node (lf 118209782210711) (lf 4501284810151336230938) (lf 1044962122311188646) (lf 14630469699)) (node (lf 88521357615255) (lf 14564270279) (lf 8121147447) (lf 16241279088)) (node (lf 12416524455) (lf 63227757764691) (lf 3244369) (lf 12416524455))) (node (node (lf 1187857) (lf 1482805) (lf 121510733389981) (lf 14630469667)) (node (lf 7969714099905612644488) (lf 12685107373) (lf 130307900137643) (lf 13825409102)) (node (lf 53328528793617) (lf 119860593524939) (lf 8255332443) (lf 53328528793617)) (node (lf 90068884532266470469812234) (lf 16443416787) (lf 9664225296) (lf 90068884532266470469812234))) (node (node (lf 1269909) (lf 4353710855362368127014) (lf 436900847076180048) (lf 11677859886)) (node (lf 14698127515) (lf 1548449) (lf 7449960551) (lf 128657491050586)) (node (lf 319523) (lf 15906480269) (lf 909407) (lf 319523)) (node (lf 12685025453) (lf 4353854987594686316566) (lf 102264782405656) (lf 12685025453)))) (node (node (node (lf 2885902347) (lf 96218677297294) (lf 119311441666201) (lf 119857237147676)) (node (lf 47832447000599) (lf 101717107974297) (lf 2007269) (lf 119859250413626)) (node (lf 8117288054694580748428) (lf 98531217785703672605851654) (lf 2007157) (lf 1876088)) (node (lf 127005338443943) (lf 53331750412305) (lf 3211577) (lf 127005338443943))) (node (node (lf 43432789794827) (lf 11289920815357093109794) (lf 120960977551514) (lf 10603986974)) (node (lf 3246879176145877778452) (lf 103916399648923) (lf 1908841) (lf 917571)) (node (lf 720663361889681550) (lf 15638077641) (lf 7986798679) (lf 16241361010)) (node (lf 11879653513) (lf 133605361361107) (lf 3342691) (lf 11879653513))) (node (node (lf 97316511015049) (lf 7852236853) (lf 121510263619740) (lf 983075)) (node (lf 7969822190145161560200) (lf 12685058205) (lf 129758144315562) (lf 14362124374)) (node (lf 53328528744465) (lf 1679437) (lf 8255135803) (lf 53328528744465)) (node (lf 129205167055019) (lf 14564368533) (lf 9664462864) (lf 129205167055019))) (node (node (lf 1466519) (lf 101717107957927) (lf 436899747296051232) (lf 102266795671606)) (node (lf 120409073901723) (lf 1450145) (lf 7449927727) (lf 14630748250)) (node (lf 434221) (lf 61028331806791) (lf 3162371) (lf 434221)) (node (lf 15906349229) (lf 972895731106496662) (lf 119856968712216) (lf 15906349229))))) (node (node (node (node (lf 1006706695) (lf 4058562945784431853606) (lf 53332287348821) (lf 10201464856)) (node (lf 945853788618670228) (lf 101167352135846) (lf 106994141370980030466244642) (lf 12214599734)) (node (lf 121506840682651) (lf 811075) (lf 64329148555347) (lf 917600)) (node (lf 1482925) (lf 4058707078566841466894) (lf 3350935) (lf 1482925))) (node (node (lf 112711552966797) (lf 11879702701) (lf 51133398212635) (lf 10469900316)) (node (lf 14429659287) (lf 12416524441) (lf 4353927054535982596134) (lf 128655343566906)) (node (lf 1302559) (lf 117661570236615) (lf 134706483601589) (lf 133056342933606)) (node (lf 126456052383911) (lf 62128917192721) (lf 3227973) (lf 126456052383911))) (node (node (lf 113810124972175) (lf 133603213615283) (lf 68725987057755) (lf 10604118046)) (node (lf 119309428007063) (lf 103366643826842) (lf 1925227) (lf 13825212494)) (node (lf 87421510402190) (lf 1663051) (lf 545000433883217976) (lf 87421510402190)) (node (lf 8560118009301034123400) (lf 16309215443) (lf 3219847) (lf 8560118009301034123400))) (node (node (lf 6493974569610265067656) (lf 16443187381) (lf 6376087639) (lf 113261375242286)) (node (lf 32437673615371) (lf 4228341791) (lf 130307900154029) (lf 133055269191766)) (node (lf 10805829785) (lf 15906480331) (lf 1007735) (lf 10805829785)) (node (lf 1417261) (lf 1761367) (lf 133050571571216) (lf 1417261)))) (node (node (node (lf 110511187435657) (lf 97318524510375) (lf 53332287348761) (lf 86871887822876)) (node (lf 12147990677) (lf 100617260679318) (lf 133056612303075) (lf 12214730806)) (node (lf 121506572230797) (lf 1876169) (lf 4501537041969656250418) (lf 15436914790)) (node (lf 1368103) (lf 114363102478478) (lf 3326245) (lf 1368103))) (node (node (lf 17043571204107) (lf 11879702673) (lf 4501428942383386017818) (lf 95668115193886)) (node (lf 12282224791) (lf 32439015923739) (lf 127008828350631) (lf 12483264570)) (node (lf 3468267126628559306766) (lf 5973286983) (lf 8121147507) (lf 133056611369066)) (node (lf 3825606697) (lf 114912791199944) (lf 3211591) (lf 3825606697))) (node (node (lf 113260302041231) (lf 16308953267) (lf 68725987057741) (lf 12482723875)) (node (lf 119309428072601) (lf 68723570860077) (lf 4501501009324950503466) (lf 128656685744206)) (node (lf 53328528793629) (lf 129206509478091) (lf 8389615707) (lf 53328528793629)) (node (lf 58827831894059) (lf 6241820693) (lf 95667175669776) (lf 58827831894059))) (node (node (lf 7674638256168252850312) (lf 9002857885867424759956) (lf 6376054815) (lf 15369355310)) (node (lf 102815008792731) (lf 1548473) (lf 7584211047) (lf 14630559834)) (node (lf 10805813393) (lf 14027432077) (lf 974959) (lf 10805813393)) (node (lf 12684992683) (lf 4353854988144777773126) (lf 86871619387416) (lf 12684992683)))) (node (node (node (lf 2885787659) (lf 96768768688294) (lf 66526963769417) (lf 10469531676)) (node (lf 1237015) (lf 66524279136281) (lf 1876195) (lf 12482797626)) (node (lf 121506572181645) (lf 125358554317000) (lf 134156727763122) (lf 1876080)) (node (lf 88859811084653856798556166) (lf 53331750412365) (lf 3326251) (lf 88859811084653856798556166))) (node (node (lf 43432789811215) (lf 1466419) (lf 120960977617098) (lf 113260301500446)) (node (lf 1253401) (lf 4501284810151336165402) (lf 1044962122311188646) (lf 786499)) (node (lf 88521357615247) (lf 15638012103) (lf 7986896999) (lf 983152)) (node (lf 11342766217) (lf 63228026216531) (lf 3318163) (lf 11342766217))) (node (node (lf 2951623176328392572936) (lf 3825639475) (lf 121510666338508) (lf 786467)) (node (lf 7969822190145161576596) (lf 12685107357) (lf 129207851638955) (lf 13825441870)) (node (lf 18143888220177) (lf 128656686547147) (lf 8255332411) (lf 18143888220177)) (node (lf 102816082665643) (lf 14295916693) (lf 113259361976336) (lf 102816082665643))) (node (node (lf 1466517) (lf 4353710855362368126998) (lf 436900847076180000) (lf 133052584837166)) (node (lf 120409073885339) (lf 12416589985) (lf 7449960527) (lf 14630649946)) (node (lf 352291) (lf 1695823) (lf 909375) (lf 352291)) (node (lf 11879686285) (lf 119311441748167) (lf 10201096216) (lf 11879686285)))) (node (node (node (lf 5033385995) (lf 1450033) (lf 119311374647496) (lf 10469769244)) (node (lf 30238650327047) (lf 12416639145) (lf 1892455) (lf 12483035194)) (node (lf 8117414157133615939732) (lf 118211393167559) (lf 68727597867123) (lf 1015909)) (node (lf 127005875314855) (lf 62127843434513) (lf 3277113) (lf 127005875314855))) (node (node (lf 25840603750407) (lf 102816619602099) (lf 120410617757850) (lf 10604027934)) (node (lf 3246879176145877778440) (lf 103916399583387) (lf 66528037642343) (lf 983107)) (node (lf 720663361889681550) (lf 14027399305) (lf 7986798647) (lf 1015928)) (node (lf 15637815465) (lf 14698586323) (lf 3285391) (lf 15637815465))) (node (node (lf 97316510998665) (lf 12416622771) (lf 6510338139) (lf 1015843)) (node (lf 1269787) (lf 12684992669) (lf 129207784521898) (lf 15369683030)) (node (lf 88521357631641) (lf 5436448843) (lf 563017031416119388) (lf 88521357631641)) (node (lf 102266259734699) (lf 16443482325) (lf 15369109520) (lf 102266259734699))) (node (node (lf 1728663) (lf 101717107957911) (lf 1859683) (lf 12214362166)) (node (lf 14698373275) (lf 103366442483872) (lf 7449731119) (lf 827488)) (node (lf 10773348927599370633250) (lf 44535523106831) (lf 3187075) (lf 10773348927599370633250)) (node (lf 15906218125) (lf 118761685926038) (lf 10201333784) (lf 15906218125))))) (node (node (node (node (lf 2617368583) (lf 4058562945784431853582) (lf 48934106603545) (lf 133051108442136)) (node (lf 1220629) (lf 101167352135830) (lf 133606435250403) (lf 15369420854)) (node (lf 86322065875085) (lf 11953940565911115726914) (lf 4501537042520553046098) (lf 16241279072)) (node (lf 1876141) (lf 4058707078016750108686) (lf 3178773) (lf 1876141))) (node (node (lf 112161729937549) (lf 97318524526737) (lf 4501428942933745877066) (lf 133051376877596)) (node (lf 100615985504407) (lf 833265998702641304) (lf 4353927054535982366758) (lf 12483166266)) (node (lf 18144022454287) (lf 126457663258823) (lf 134706416615636) (lf 15436021862)) (node (lf 126456052433063) (lf 101553901283135817486237712) (lf 3260741) (lf 126456052433063))) (node (node (lf 113811198713999) (lf 16308936883) (lf 53332555816989) (lf 133051511095326)) (node (lf 119307817394325) (lf 103366643761306) (lf 58830516477995) (lf 13825253454)) (node (lf 1318945) (lf 58829979639883) (lf 545000433077911608) (lf 1318945)) (node (lf 1400875) (lf 16309248211) (lf 83572547584016) (lf 1400875))) (node (node (lf 7674566190327676371080) (lf 12685058197) (lf 6376087631) (lf 117659421818926)) (node (lf 50029859659787) (lf 4228309039) (lf 130307833233612) (lf 14362280022)) (node (lf 10805829777) (lf 13758980237) (lf 1007727) (lf 10805829777)) (node (lf 4094009387) (lf 48934106587207) (lf 9664659472) (lf 4094009387)))) (node (node (node (lf 110512261243017) (lf 97318524510351) (lf 48934106505241) (lf 95667980976156)) (node (lf 99516339658901) (lf 1515577) (lf 827491) (lf 133053121708086)) (node (lf 121508719730843) (lf 1745101) (lf 133605898215603) (lf 15704342629)) (node (lf 30239724216359) (lf 114363102445710) (lf 3309863) (lf 30239724216359))) (node (node (lf 43431850270731) (lf 11879686289) (lf 121510733439179) (lf 100066161770526)) (node (lf 14429708439) (lf 67623924949019) (lf 127558852821190) (lf 13825065027)) (node (lf 3468267126628559273998) (lf 5436416009) (lf 8121147495) (lf 15704457322)) (node (lf 7046897705) (lf 114912656949392) (lf 3162443) (lf 7046897705))) (node (node (lf 113261375783055) (lf 16308986035) (lf 68725987057693) (lf 13825064995)) (node (lf 119309428007049) (lf 68723570860061) (lf 4501501008774590709802) (lf 13825343566)) (node (lf 18144022437905) (lf 129207314784459) (lf 8389615675) (lf 18144022437905)) (node (lf 90067113590792198824411146) (lf 14564368595) (lf 100065222246416) (lf 90067113590792198824411146))) (node (node (lf 7674638256168252833928) (lf 1499191) (lf 6375989279) (lf 126455514972206)) (node (lf 120407194837147) (lf 12685025441) (lf 7584211023) (lf 15369715802)) (node (lf 10805780625) (lf 15906611405) (lf 974943) (lf 10805780625)) (node (lf 11611234445) (lf 4353854988144777773078) (lf 95667712540696) (lf 11611234445)))) (node (node (node (lf 1812062219) (lf 96768768688270) (lf 66526963769369) (lf 113260167282716)) (node (lf 30238650343447) (lf 11511308765289616048152) (lf 1908965) (lf 113262180548666)) (node (lf 121508719730829) (lf 1630279) (lf 1099011914909499570) (lf 16241279077)) (node (lf 88859811120682653817520134) (lf 53331750412361) (lf 3309875) (lf 88859811120682653817520134))) (node (node (lf 43433863553039) (lf 32439284441139) (lf 990912328639266970) (lf 117658348077086)) (node (lf 31338296188951) (lf 4501284809600976371738) (lf 127558852591782) (lf 15435874371)) (node (lf 88521357582479) (lf 13490512009) (lf 7986896983) (lf 1015920)) (node (lf 15637749927) (lf 133605092925651) (lf 3162467) (lf 15637749927))) (node (node (lf 79724190736521) (lf 4094107701) (lf 121510666338460) (lf 15704342563)) (node (lf 7969822186296669536392) (lf 103916399665309) (lf 129758144512202) (lf 119861129461846)) (node (lf 53328528777241) (lf 128657491853515) (lf 8255266907) (lf 53328528777241)) (node (lf 129204361732267) (lf 14832836821) (lf 117657408552976) (lf 129204361732267))) (node (node (lf 1728661) (lf 4353710855362368028694) (lf 436900847076114464) (lf 11677925422)) (node (lf 12550660251) (lf 1515697) (lf 7449960495) (lf 133055537627226)) (node (lf 417827) (lf 61028331806795) (lf 778303) (lf 417827)) (node (lf 15906250925) (lf 119311441649815) (lf 113259898847256) (lf 15906250925)))) (node (node (node (lf 42333143965709) (lf 62125695688749) (lf 119311374549144) (lf 15369207836)) (node (lf 47832447049751) (lf 12416639129) (lf 61029808365639) (lf 12483076154)) (node (lf 8117414157133615939724) (lf 127007486189767) (lf 68727597867093) (lf 1876092)) (node (lf 127005875364007) (lf 62128917192781) (lf 3309881) (lf 127005875364007))) (node (node (lf 43432789794823) (lf 12282405043) (lf 1810525) (lf 15369224222)) (node (lf 84122774184073) (lf 102816351084699) (lf 66528037642313) (lf 1015875)) (node (lf 87971601793174) (lf 15638143177) (lf 7986667575) (lf 87971601793174)) (node (lf 12416524425) (lf 16309199059) (lf 3309941) (lf 12416524425))) (node (node (lf 114910844559501) (lf 12685058227) (lf 6510338135) (lf 100067235512366)) (node (lf 32437673631771) (lf 851282596235411612) (lf 1941613) (lf 126458199326806)) (node (lf 88521357631633) (lf 6241787981) (lf 563017031416119356) (lf 88521357631633)) (node (lf 128654538801323) (lf 14832803989) (lf 126453501706256) (lf 128654538801323))) (node (node (lf 1466523) (lf 101717107859607) (lf 63229100089443) (lf 113261912113206)) (node (lf 1286173) (lf 581699) (lf 62129856946257) (lf 1876064)) (node (lf 1417385) (lf 61028331806735) (lf 3195139) (lf 1417385)) (node (lf 8707709976289488486540) (lf 118761685827734) (lf 15369175064) (lf 8707709976289488486540))))) (node (node (node (node (lf 4764852231) (lf 4058562945784431820814) (lf 53332287348809) (lf 10201530392)) (node (lf 1243039680132513813) (lf 828762948696850582) (lf 128658297356515) (lf 126456051843126)) (node (lf 103914386186389) (lf 1679561) (lf 4501537042520553046066) (lf 983136)) (node (lf 1876149) (lf 113813078204559) (lf 3178789) (lf 1876149))) (node (node (lf 112161730035853) (lf 11879702697) (lf 4501428942933745877018) (lf 10469965852)) (node (lf 118208171548823) (lf 1531963) (lf 4353927053985891008550) (lf 133053390143546)) (node (lf 17044242358287) (lf 126458200129735) (lf 134706416615604) (lf 15436054630)) (node (lf 1384489) (lf 114912858316945) (lf 3293509) (lf 1384489))) (node (node (lf 113811198828687) (lf 12550856883) (lf 68725718605853) (lf 10604183582)) (node (lf 101715094446217) (lf 102816283967642) (lf 4501501009324950700106) (lf 15369617486)) (node (lf 18144022470681) (lf 99740291179273090748661770) (lf 8389615731) (lf 18144022470681)) (node (lf 32438747504683) (lf 6241820755) (lf 85771570872336) (lf 32438747504683))) (node (node (lf 7674638247921714299016) (lf 16443220149) (lf 6376087583) (lf 119858445107246)) (node (lf 50031738740763) (lf 4228309023) (lf 130307430383788) (lf 14362312790)) (node (lf 88521223381137) (lf 14832771277) (lf 1007711) (lf 88521223381137)) (node (lf 3020251149) (lf 48934106587159) (lf 9664692240) (lf 3020251149)))) (node (node (node (lf 109962438246537) (lf 97318524477583) (lf 66526426882073) (lf 100066027552796)) (node (lf 117108525703317) (lf 66524279136309) (lf 893029) (lf 12214796342)) (node (lf 103914654638229) (lf 1876173) (lf 134156727894226) (lf 15705350250)) (node (lf 30239724199943) (lf 113813011087502) (lf 3326247) (lf 30239724199943))) (node (node (lf 43431850270727) (lf 11879653521) (lf 121510733373595) (lf 102265185058846)) (node (lf 14429905047) (lf 4501284810151336230954) (lf 127558852821158) (lf 14362001475)) (node (lf 3468267126078467915790) (lf 14027399367) (lf 8121147479) (lf 15704490090)) (node (lf 11879653543) (lf 1728595) (lf 3342667) (lf 11879653543))) (node (node (lf 113261375897743) (lf 1089973376620331187) (lf 121510733455517) (lf 14362001443)) (node (lf 6789122479188201341064) (lf 12685107381) (lf 130307900334283) (lf 133054732320846)) (node (lf 53328528793625) (lf 129207314800843) (lf 8255332459) (lf 53328528793625)) (node (lf 90068884478223274941366282) (lf 14832804051) (lf 102264245534736) (lf 90068884478223274941366282))) (node (node (lf 1237141) (lf 34638441930775) (lf 53332555800609) (lf 128654538260526)) (node (lf 12550643867) (lf 1548465) (lf 7584210991) (lf 126458467762266)) (node (lf 725166411895472272) (lf 14832738445) (lf 974911) (lf 725166411895472272)) (node (lf 15906218155) (lf 4353854988144777674774) (lf 100065759117336) (lf 15906218155)))) (node (node (node (lf 2885804043) (lf 96768768655502) (lf 119311441764505) (lf 117658213859356)) (node (lf 47830836387863) (lf 12416639157) (lf 1941733) (lf 117660227125306)) (node (lf 6936696433977169445004) (lf 56630687948871) (lf 133605831098546) (lf 16242221170)) (node (lf 100617059377319) (lf 62128917192783) (lf 3326259) (lf 100617059377319))) (node (node (lf 25840603750411) (lf 63225878470707) (lf 120960977617050) (lf 119857371365406)) (node (lf 48932092846089) (lf 103916399648939) (lf 127008761233574) (lf 15704342595)) (node (lf 87421577519247) (lf 14564335817) (lf 7986896951) (lf 16241328242)) (node (lf 12416589993) (lf 14430150867) (lf 3309923) (lf 12416589993))) (node (node (lf 97316511015053) (lf 7852204085) (lf 121510666272924) (lf 917539)) (node (lf 7969822190145161576584) (lf 103916399599773) (lf 129758144512170) (lf 14362083414)) (node (lf 53328528777233) (lf 128657491869899) (lf 8255266875) (lf 53328528777233)) (node (lf 129205167038635) (lf 16443449557) (lf 119856431841296) (lf 129205167038635))) (node (node (lf 1269911) (lf 4353710854812276670486) (lf 436900846807679008) (lf 11677958190)) (node (lf 14698143899) (lf 1515681) (lf 7449927759) (lf 14630715482)) (node (lf 811043) (lf 44535523139599) (lf 549504033107984446) (lf 811043)) (node (lf 12684992653) (lf 118761685926086) (lf 117657945423896) (lf 12684992653)))) (node (node (node (lf 95118293082253) (lf 62125695688745) (lf 119311240331416) (lf 126454307012636)) (node (lf 10671562903) (lf 101717107875993) (lf 61029808136231) (lf 15369453626)) (node (lf 8117414155484147122316) (lf 127008023060679) (lf 68727597867061) (lf 128658296356966)) (node (lf 100067236446375) (lf 62128917192777) (lf 3350935) (lf 100067236446375))) (node (node (lf 43433863667727) (lf 133602945179827) (lf 53332555817045) (lf 126454441230366)) (node (lf 101715094462613) (lf 846779546229620890) (lf 128108541542600) (lf 117661569302606)) (node (lf 87971601793166) (lf 14564270217) (lf 545000433883349080) (lf 87971601793166)) (node (lf 15637881001) (lf 133605361377491) (lf 3252619) (lf 15637881001))) (node (node (lf 114910844559497) (lf 16443154611) (lf 6510338127) (lf 102266258800686)) (node (lf 50029859676187) (lf 4228341815) (lf 68727060930667) (lf 128657222615126)) (node (lf 10805829789) (lf 14027432139) (lf 563017031415988284) (lf 10805829789)) (node (lf 128655344107691) (lf 16443416725) (lf 128652524994576) (lf 128655344107691))) (node (node (lf 1728667) (lf 100617327796375) (lf 106993846205060452603936802) (lf 117659958689846)) (node (lf 3394471143134332141588) (lf 614467) (lf 62129722695761) (lf 15435874400)) (node (lf 1482921) (lf 4058707078566841499718) (lf 3293443) (lf 1482921)) (node (lf 1433647) (lf 118211594469526) (lf 126454038577176) (lf 1433647))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19a239ec3bf07ed 0xdfa39fc5d90442 0x1d061cb84ed08be 0x1d0e27584ed0d91) (w 0x13bc33680450bb9 0xcdc189474589d6 0xe3c197838a8e8f 0x1d2e29684a08e93)) (q (w 0x1d3639084ef0cd9 0x1d3427584f90ce1 0x1d3e01882048e9b 0x1d4637f84bb0e0d) (w 0x180a3a9c4150bfd 0x1d563998703082a 0xe2a3abc0770585 0x1d6e0228759874e))) (q (q (w 0x1d4e39287530dfd 0x1a6a3aec0db0585 0xcdc20f475f81ce 0x1d8e24284ac8ec3) (w 0x14fa3b2c4190625 0x1a823b3c4bb0a5a 0x15da3b4c6ef01ce 0xe8c2ee476b8ab2)) (q (w 0xe8c2e4476d8e42 0x6c4142476f8c86 0x1dce125819e8ee3 0x14b43bac4eb0aed) (w 0x1de60c584a28eef 0xd3c219477b8506 0x1dfe0da84c08efb 0x1d1a3c0c3bf0865)))) (q (q (q (w 0x1e161c6878386be 0x1e1e1d383a90625 0x2843c4c24b0509 0x145c255828a8f17) (w 0x1f428b478d8496 0x1e460c882028f1f 0xb023c9c2490509 0x111431147958492)) (q (w 0x3a409f47978de6 0x1e6e18a838c8f33 0x1e760a08077027d 0x9343cfc0f50585) (w 0x18ac0ec862e8f43 0x1e9614685428f47 0xa2a3d3c0930509 0x11da3d4c4a70316))) (q (q (w 0x1eb61d187ab82b2 0x1ebe2aa85570d31 0x1ec6296852f0db9 0x1ece27484f10e41) (w 0x1ed622d845d0da9 0x1ec439285390dc9 0x1ede07b84368f63 0x1ed436b84630dd1)) (q (w 0x1ee6073812a8f6b 0x1eee33a852f0cc9 0x1ef6297853d0d1d 0x1ef437285310cfd) (w 0x1e163c2838e8f7f 0x1f0629685310d0d 0x1f04347853b0e49 0x116c23086368f83))))) (q (q (q (q (w 0x1ba423386388f87 0x72c10247c38f86 0xfec1eb850e8f8b 0x98c29447c7876a) (w 0xcbc19b83fc8f93 0x1f3625d84a48f97 0x14b43e7c4bb0a89 0x1f4e04a812c8fa3)) (q (w 0x5023eac2e7029e 0xd3c31047d785ee 0x12ba3ecc6190c2a 0x29c0a047db833a) (w 0x1994053813c8fbb 0x11c09f47df8c56 0x1974023867c8fc3 0x1f9623186368fc7))) (q (q (w 0x1aaa3f3c2df0c5d 0x1a623f4c6990a96 0xe223f5c0ef01e2 0x105c3b247ed8642) (w 0x117c23486d68ecb 0x1b0c02386688fdf 0x1afc02386648fe3 0x19a23f8c7f108ba)) (q (w 0x1be23f9c66508ba 0xac23fac70908b6 0x14bc39d47f78466 0x19f23fdc6e70ff3) (w 0xa2a3fec6d10a62 0x102434747ff833a 0x1622400c6830cfe 0x16260bd85990b86)))) (q (q (q (w 0x166636b852f0e0d 0x1c7433b82230311 0x201602382149007 0x19da403c5470abd) (w 0x622401c803044e 0x168418248098db6 0x203638e81889017 0x203e34b852f0d51)) (q (w 0x204631a852f0c8d 0x204e31685310c8d 0x205632184ed0c65 0x160e0bd85830b15) (w 0x162e162807d0581 0x27c09e481783a6 0x18e240dc0f51033 0x19e240ec46b08ba))) (q (q (w 0x117434b481f9036 0xf041fd48218d36 0x20960ec84d89047 0x1c1a413c0470285) (w 0x4f2414c6830a62 0x121426b482b815a 0x17b402385f4905b 0x20c607b813c905f)) (q (w 0x109a419c4850a2d 0x156437848358766 0x197a3d7c7af0d46 0x18ba41bc62b05c6) (w 0x20de41b82e905c2 0x1b523f2c7e50c69 0x1f963f2846b08ce 0x20e632184e90c81)))))) (q (q (q (q (q (w 0x18ca41dc19d0431 0x190241ec63f09ee 0x15da41fc63309e6 0x118431a48418a8e) (w 0x18fa40ec81d0dae 0x1902421c6ff08c2 0x1c02422c64508fa 0x1184382884788fa)) (q (w 0x118437e4845908a 0x37c37448498c7a 0x1264287484b8c36 0xba4103484d8926) (w 0x105c1db83fa909f 0x13c4275872890a3 0x65c113821690a7 0x18fc06e861e90ab))) (q (q (w 0x8ec16048578d42 0x91c1424859859e 0x19c242ec0a110b7 0x19ba42fc72909ea) (w 0x217e42f84ef09d2 0x218633284090ce9 0x218e33484f50e01 0x186c38484470dd1)) (q (w 0x7ac0fc84d890cb 0xc2418683ac90cf 0x21ae28d854290d3 0x21b616681cb0565) (w 0x3e4076869b0c36 0x21be2ba856701b6 0x21c60be81830549 0xac2439c40f0a85)))) (q (q (q (w 0x3741668875846e 0x137c26448778d36 0x21ee20a854290f3 0x141a43ec4df0ab5) (w 0x3a409e487f846e 0x220e26f84ca9103 0xb0a442c3910719 0x9da443c25b04c2)) (q (w 0x7141044889846e 0x1b0c23286e89117 0x223e2e08578911b 0x22460bd80010b0e) (w 0x191a449c4b90a81 0xfa413948958a36 0xfa62ba85670a12 0x192244bc33f001d))) (q (q (w 0xb344034895912a 0x15ec2bc80009133 0x15ee19783268af3 0x21ea44dc41508f1) (w 0x137c2b0487b8526 0x1c1411b82ae913b 0x22861498274913f 0x15ee1c7857b0715)) (q (w 0x854451c1c50565 0x229e0f481de914b 0x9ca454c3cf08b1 0x62c13a48ab8466) (w 0x1aa40e58674915b 0x1a0c22f867c915f 0x22ce07c84369163 0x223422d845f0d81))))) (q (q (q (q (w 0x22d61498542911b 0x15d42b382370569 0x22e60c88208916f 0x186a244c4930911) (w 0x1a6c07488651132 0x22ee3e1870901ea 0x1c1c14981630bf5 0x22fe1a7838e917b)) (q (w 0x1afa1f4c51b07d1 0xd3c460c6c308ba 0x81a461c7ef0f6a 0x118431948c58322) (w 0x11b431c48c788be 0xd3c463c8c70d86 0x76410a48c98f86 0x233611b82709197))) (q (q (w 0x233e2f584610bf5 0x234634184610c59 0x812469c2370a15 0x10ea46ac7030e7e) (w 0x1fbc46048d781ee 0x3ec1e0843a9183 0x15d42b888b891b3 0x237603d813c91b7)) (q (w 0x25413948df8876 0xfe2471c29311c3 0x18aa472c7650146 0x10da473c66908c2) (w 0x118432048e981f6 0x72c45b48eb8e02 0x852476c7050d36 0x852477c1eb03e2)))) (q (q (q (w 0x15c425348f1835e 0x23d61d7850a91e7 0x23de14981630bed 0x11e2258c1b30961) (w 0x8cc13844798746 0x15d42b8820491f3 0x1a6422d869a91f7 0x1bba47ec0f701ea)) (q (w 0x16b247fc6ff08b6 0x146c36945ad8b82 0x240e1a7843a9203 0x1502482c56d0f9d) (w 0x1fc21c49078a32 0x80a485c4331213 0xcc4192490d8396 0x10ea487c3ff07f6))) (q (q (w 0x1dc40d04911877e 0x244e190838e8ee3 0xc4a48ac4bb0a81 0x11c1c5491787aa) (w 0x246e03b83fa9233 0x3dc0a1491d886e 0xfea490c0ad123f 0xd843db49238662)) (q (w 0x249e03b8436924b 0x24a61eb833f0625 0x10da495c07f07f5 0xf3c189492d86c2) (w 0x24c628d8540925f 0x1582499c1910945 0x1ec21d49358ace 0x24e60cf84ae926f))))))) (q (q (q (q (q (q (w 0x24ee2ba85710f89 0xa2a49ec047071d 0x4f403e87718ee2 0x250628c8542927f) (w 0x223c2d049438a26 0x22422d0c3050002 0x99c294488f846a 0x2516124828a9123)) (q (w 0x157a4a3c249058d 0x11a433249498a32 0x2524289494b8cc6 0x1b540708616929b) (w 0x19942318666929f 0x254e223856092a3 0x19a2243c493090d 0x115a4aac66308be))) (q (q (w 0x11da22ac455061a 0xefc1fd49578746 0x256e1ed850e92b3 0xe224aec3b9086e) (w 0x248c1ff495f869e 0xfec1eb85289247 0x24b421d49618a26 0x21ee298887a925b)) (q (w 0x258e23580970251 0x12224b2c2490a2d 0x8f414249678956 0x25ae295857692d3) (w 0x10ca4b6c5591069 0x3e4161496f86a6 0x10ec26982c692e3 0xe5c1c0497381f2)))) (q (q (q (w 0x131a4bbc4ed12eb 0x131e2a484e909be 0x6f44bcc3350021 0x25f6171812892f7) (w 0x39c214497f81ce 0xd1406f84289303 0xd1426649838aaa 0x97c13382c0930b)) (q (w 0x2626019812a930f 0x262e17180dd0251 0x12ec4c6c4150a89 0x26460ae879c931f) (w 0xffa4c9c01100d9 0x110c21449958642 0x23c410c49978a96 0x2666296857691e3))) (q (q (w 0x5024cdc74d0cda 0x924288499d82c2 0x2686075813e933f 0xfba4d1c0ed027d) (w 0x24c1f749a58132 0x22ae4558512934f 0xe024d4c0df0251 0xfba4d5c0330732)) (q (w 0x111423949ad813a 0x26c6333860d135f 0x26ce173809d0251 0x11da4dac54b0ced) (w 0x105423949b7872a 0x26ee22184729373 0x11ca4dec39908ed 0xe642e549bf887a))))) (q (q (q (q (w 0x270e0a5860c9383 0x18324e2c14f0bd9 0x157422382c9023e 0x110c2ad49c78ab6) (w 0x272e22684729393 0x183431589cd8296 0x27461738576939f 0x274e315897f0cbd)) (q (w 0x26d428c89c90ced 0x16a62d4830493ab 0x2d40a280d30bd9 0x275e2a68576816b) (w 0x18aa4e1c9c308e5 0xb9c32e49d9935a 0x119c0a789d293b7 0x2bc1fd49d38c56))) (q (q (w 0x277e25d874a93bb 0x144a4f0c6710e9a 0x1e41fd49e38496 0x27224f3c51313cb) (w 0x19dc2a5851909ba 0x19b24f4c6691393 0xb9c47049e193c2 0xffc18a89e091c3)) (q (w 0x143c23d851300f2 0x27a6333867513d2 0x19dc4f5c44308e1 0xc9c1c488610722) (w 0x199c4f489510cd2 0xa4c3e8867092a3 0x274a4f4c5ed0cba 0x19d44f482490162)))) (q (q (q (w 0x105c33485130bda 0xfdc049840107ae 0x15da4e9c66d07fe 0x51409e49e98a96) (w 0x13dc25d84a093db 0x143c23d867113df 0x137429c831713aa 0x274c33486750cca)) (q (w 0x199c4a88663064a 0x1f428949518cda 0x254421d843307b6 0x133c4e4850e92a3) (w 0x271a4e4c6670cd2 0x218433449c78a96 0x275603e843693a7 0x143c28b83db1392))) (q (q (w 0x9ca267c951099e 0x38415849518526 0xe4423849c9859a 0x27ce4ef867493e3) (w 0x27ba3a5c3150e95 0x275c32f49f5862e 0x27e620788b493ef 0x12ba4e8c9d10c55)) (q (w 0x1dce0be84c10ee6 0x19ac18684e7090a 0x133e26784850a2e 0x156a4fdc32507ed) (w 0x19dc28789fd8a32 0xe2418a89f293ff 0x27ce336874d0ce2 0x11c418a840107ed)))))) (q (q (q (q (q (w 0x198c1cb867513de 0x197429d867113e6 0xc9c1c449f38cda 0xc5c4f786749403) (w 0x27cc3328a010cc6 0x19b4338865d0a76 0x11ec221845b0496 0x27bc4fe851293df)) (q (w 0xda41b184dd13fe 0xc4c33b84430a96 0x76a4f7c66b099e 0x68414149f3849a) (w 0x27be4f7866893fb 0x20dc17382490cb9 0xa0c0bf81a093ff 0x27bc21986669407))) (q (q (w 0x133c189836d06c6 0xe5c23849ef8cd6 0x110c503c861140b 0x145c4f984da9413) (w 0xd8c27189ef090a 0x133e33584cf0626 0xda44f7c3c31401 0x5143ef49f3899e)) (q (w 0x109c23a82e701b6 0xf8c20a85ed0aee 0x198c1cb8a0908e2 0x116c26783af13e6) (w 0x152c33686750a5a 0xff23efc6770886 0x10542f680a9064a 0xe5c50484710802)))) (q (q (q (w 0x1f7c32e89ef0cc6 0x133c1b486770886 0x19a433a874d08b6 0xc5c1f543258ce2) (w 0xa3404980b48fbf 0xe442a283ed08ee 0x21843ef86631402 0xed41e983cd0cca)) (q (w 0x14b425d83250626 0xebc33586710cea 0x19a422d866d099e 0xd8c1de8312816b) (w 0x2d605a84cf0cd6 0x2d4192c3c50ccd 0x119c2bb40b5899e 0x151614d828287a7))) (q (q (w 0x12b22d1c5a30609 0x51423b47df8646 0x12b43bf84b693df 0x144428c89c68eff) (w 0x1fc04080750cee 0x19ac189836d06e2 0x2d424284cf09ba 0x271e07382b2816b)) (q (w 0xc9426783bd0169 0x116c4f540b5899e 0x116c3a689e8864b 0x28c4e2862a899f) (w 0x116c4f449c5815a 0x282604a812893e7 0x2742505c74d0aed 0x9a404149d18a5a))))) (q (q (q (q (w 0x3d4056851312c2 0x19ac16f865f049a 0x19d429689d10aee 0xffc054841e92c3) (w 0x258432e874b07ee 0x19d425d845b0a96 0xd2c26a847b0cd2 0x1d2e05a866b0626)) (q (w 0x76c28981830a51 0x199c49680fb00fa 0x2d41a584d90e96 0xc123a5c66b0626) (w 0xd3421945a78b4e 0x281421e84430cce 0x198c4aa89fb0802 0xc4c33686690e96))) (q (q (w 0x1d2e3a686710cd6 0x14a21e9c54b07a5 0x2586287851704be 0x198c1a589f11401) (w 0x118c4308443140a 0x19c418986690cca 0x281a4e8c74b0cd6 0x280433486631296)) (q (w 0xd34219843d06ce 0xc4c3a589d10cce 0x1d2e33b86710cd6 0xfec4a5c0a30bd9) (w 0xe024e8c401082a 0x110c23a4a078066 0x10ec15e89f6941b 0xc5c3a049f789b2)))) (q (q (q (w 0x26062ac8980941f 0x28462ac80e10851 0x18aa509c54b1335 0xb7c32f49ff93fe) (w 0x285e03c813c942b 0x10c1d64a1981d6 0x1972500ca01071e 0x286432f82df0496)) (q (w 0x27fc186845702be 0x115c03983e088af 0x144c210874b1426 0x13521f0c6770cea) (w 0x1d9c338445786a2 0xf8428c866910c2 0x4f21f0c66d0cea 0x58c50cc09f00fa))) (q (q (w 0x19d420e8a1313fe 0xf841eb85130cee 0x2b41ff43e18e96 0x26ea20ec9e1062a) (w 0x19d420e862b029e 0x10043b285ed0cd2 0x19ac287847b13ce 0x10761f0874b061a)) (q (w 0x27824edc9db0c55 0xfdc28b831508f6 0x1d2c20e83d713ca 0xf8633b83e10cea) (w 0x280220ec52d13e9 0x27dc4ff89e1062a 0x2d420e8663069e 0x144c336852d061a)))))))) (q (q (q (q (q (q (q (w 0x199c332850f08f6 0x19c43a5867507c2 0x19c220ec6770e9a 0x198c18b86690e82) (w 0xf6c219877d0686 0x199c336874b083a 0x27ea20ec66507c2 0xf544ea49e18efa)) (q (w 0xf544f349f593f6 0x107428989f50efa 0x279e3a583e10cce 0x279c1eb83db13c1) (w 0x1d2c1f08667083a 0x199c1a788d687c3 0x255433488e708b6 0xb4c16143e187c2))) (q (q (w 0x76a3a5c0eb083b 0x1dce335824d0ee6 0x20b24aac32107ed 0x2d424285170ee6) (w 0xc541c143e187c2 0x27860d980108ee7 0x149a292c4990a49 0x12643e445278932)) (q (w 0x14a624c85288f93 0x12fa3a2c7450e85 0x125426044bf892a 0x139e24b84e68983) (w 0x24a2272c49709c9 0xf6c44849298932 0x73e0b981ce9123 0x7421a3c2ff068d)))) (q (q (q (w 0x124429041d182e6 0x8e60ba82388a43 0x6520e6c1730399 0x5c40c9419582e2) (w 0xc6617e83188327 0x11fa240c1770901 0x5dc241447f82ee 0x1f5623087d48907)) (q (w 0x21423f8c7f11039 0x119c4bf48518146 0x265e22d899692ff 0xfa247bc8f70dc9) (w 0x14ec47943e98a5e 0x21b62a6886c91e7 0x238a4f3c2df04ed 0xb9c13948e385ce))) (q (q (w 0x27de22e83ee93eb 0x26224ffc45f08ed 0x116c4dd498988da 0x280623081289377) (w 0x109a50dc4eb0941 0x14f44d64a1d88b6 0x269620589a4935b 0x25fa50fc53d0aed)) (q (w 0x15fc0004a21829a 0x16062c080008aff 0x5ea000c57d0001 0x1694182417b8b0e) (w 0x15f62e085b4860b 0x168a000c5c30001 0x16ec18245878b7e 0x15fe2d9857e860b))))) (q (q (q (q (w 0x163a2d1c5b30b4d 0x167c2c9458f8b3e 0x165e2cf85968b27 0x12022c0c59f0b01) (w 0xc0c23f44818606 0x120e181848288ff 0x11fa240c48d0901 0x1234241447f891a)) (q (w 0x122e249848a8907 0x1fc22cfc4991121 0x11ac4d945a58fde 0x16ce170886c8b4f) (w 0x26022dac45f12ed 0x5444c445bb88ce 0x170623589ac8b7f 0x263a2e1c46312d9))) (q (q (w 0x14f44d247ef8a5a 0x21b618a83888fe3 0x15da448c4f10aed 0x1ec3b8496d8aaa) (w 0xb0c0f581dc92ef 0x263e03f8981858e 0x1652154c2a90995 0x37c2d345958afe)) (q (w 0x26b62a48576934b 0x145a4adc3cf12b5 0x27d2511c51107a2 0x13cc4b64a25813a) (w 0x28a642f8576944f 0x25b642f896d0cdd 0x254a515c47b098d 0x111c4c14953859a)))) (q (q (q (w 0x281e1cd8a069307 0x28b616382d103b9 0x15da517c3af0a25 0x2ac1424a318a62) (w 0x2740964a338496 0x28de2a48a28946b 0xfb406d83af086d 0x28ee04b89631473)) (q (w 0x2b451ec3c307fd 0x14dc2bb4a3f8642 0x290e2a885769483 0x2916207809707d9) (w 0x4a2523c0ab0279 0x7bc2734a498126 0x1354526c4db1497 0x29462768576949f))) (q (q (w 0x14123d3c2330f4d 0x1d9a24ec3eb093a 0xebc1f54a538a36 0xfbc014879a94ab) (w 0x295e2a785768f37 0x15da52cc54712d5 0x154c2bb4a5b89d2 0x297e26f855c94bb)) (q (w 0x50244cc4471131 0x11f450d4a618126 0x298e52886709437 0x4b2532c3b30a09) (w 0xd3c5274a67812e 0x25de0408976949f 0x29a609080710239 0x19c2535c66b0311)))))) (q (q (q (q (q (w 0x29c1fd4a6d940a 0x29c623d850a94df 0x298a539c3af0849 0xebc1fb4a758a96) (w 0x29de3a08425062a 0x29e61fe807b07ed 0x19da53dc48b0959 0x2041424a7d8886)) (q (w 0x2a414e8a7f87f6 0x19dc53a85310cba 0x10542f688610802 0x258253aca050cea) (w 0x29d43384a81890a 0x2a0e24284d494eb 0xff253aca7d14e9 0x3c421b4a7d8152))) (q (q (w 0x2a1e3dd8a62950b 0x192544c5b708fd 0xa1c1b280cb019a 0x172c3c1896f083e) (w 0xf5c24283310956 0x144c28b83ff0b7e 0x1f4057862b009e 0x10dc06d891b01ee)) (q (w 0x197433983bf0866 0x14b4298852b0cda 0x19d41b9866b14c6 0x29d43338a87087a) (w 0xa1e1df891c8197 0x19ac540830907c1 0x32e0658a6c8b7f 0xc7c3b1833d07ed)))) (q (q (q (w 0xf044e8491d87c2 0x32c53a88610cce 0x146c43e40cb8cea 0x19cc2a3867693a3) (w 0x240e14a638196 0x7bc18384e68387 0x121454184db016a 0x29b61268516816b)) (q (w 0xf1424289d50a2d 0x10b405a4a7594c6 0xccc2574a878b7e 0x2a1c53a4a8b896e) (w 0xe5c23b4a7594c6 0x19bc2a48676950f 0x29d60658a75151b 0x197c547c54d0ced))) (q (q (w 0xf8418485289523 0x144c24384d3130e 0x1972549c24912ca 0x18ac0a58a931366) (w 0x36c07980f90c1a 0x29d454884370866 0x26ce065866514c6 0x11642cf80f30585)) (q (w 0x92418383090a26 0x1534337865f07c2 0x4f2548c6770a92 0x27fa4d3c563134e) (w 0x269c0a2815d1382 0x2a4432e831713b2 0x19944308a750cda 0xc2422c80f30ac6))))) (q (q (q (q (w 0x152433783e1060e 0x153432f89b314c6 0x14a24d3c0cb0cee 0x3e44e749b384ce) (w 0x29544d349c181e6 0x158c53a866d062e 0x269e43086650196 0x269c4dac9b50ccd)) (q (w 0xd8422b49a78196 0x23a24e7c4851506 0x154c32f89d98782 0x27fe4d380cb0ce6) (w 0xf84198807707fd 0xffa53ac5570cde 0xa1c1f083311492 0x3cc306814b01b6))) (q (q (w 0xefc21b80f90c56 0x10dc53a865f151a 0x32c4ff83bf050e 0x93416349ff934e) (w 0x2444546c4d314eb 0xc244b0845901e6 0x152433783e1060e 0x2a461df866b0cee)) (q (w 0x298a549c2930fdd 0x27fc547865f1522 0x32c4da89a70196 0x269e12185108197) (w 0xa124dac0890105 0xd0c53949ff80fa 0x263a531c0b50b7e 0x75c162498f8102)))) (q (q (q (w 0x32c3344a7385a2 0x2a3e049812c8197 0x19bc42f854f12d5 0x2a5612482829523) (w 0x11d254bc3450701 0x113c1894a99889a 0xdb45254a9b88a2 0x11d2525c4d509b6)) (q (w 0x100423b4a9d872e 0x1e0e1e68782953f 0x135426d84e303b5 0x12b419887de89c7) (w 0xf541b387469543 0x2a8e1e08a848e8f 0xa2a507c343141d 0xf1428b4aa5848e))) (q (q (w 0x265e0738996954f 0x2aa61b683630865 0xa12555c3670625 0x26b43374aad80ee) (w 0x2a365468516935b 0x2abe28780810a21 0x5ea558c24913f9 0x21b20bdc4830afa)) (q (w 0x57409f457d8686 0x15f4212486d8086 0x292c485457d87d6 0x2ad619084ac9567) (w 0x172c02189c50281 0x5140a781590c56 0x2ae61d983ea956f 0x11ca55dc3cd0ef9))))))) (q (q (q (q (q (q (w 0x76a55bc5ed156e 0x16b41a34abd83de 0x7c08b45ad9016 0xf6c1e8877c957f) (w 0x2b0e0ab84749583 0x153c4484ac58746 0x2b1e1908a789123 0x10e2559c34f1565)) (q (w 0x1d9455b4ac99536 0x198c33587ed0696 0x15f255bc4010196 0x146c24e457d8766) (w 0x2aee1ea8aba893b 0x32c3318ab7158d 0x10544a583fc956f 0x2adc1c884710802))) (q (q (w 0x19a406586630642 0x14ac505894b8cea 0x19cc33385510cea 0x7bc46c81da9417) (w 0x12241a784d509b6 0x32c3318a0b1296 0x14ac2a8857c9297 0x18aa2bec0cb0cc6)) (q (w 0x242c0218a9b1386 0x19ac23883a30b96 0x270e06586630716 0x24261a789090ef9) (w 0xe2418e89c30ce1 0x19cc2be8667069e 0x27c433280cb0cc6 0x290c24e86768afb)))) (q (q (q (w 0x19b429585510766 0x3ec52a843a893b 0x14ac1c481db062a 0x136c0f786650ce6) (w 0x199c4f8834f09aa 0x21842be8489093a 0x32c331894b0cca 0x127633a86730cd2)) (q (w 0x201a2bec0af1329 0x2a4433a48078a36 0xffa24ec673093a 0xd0c21289c5075e) (w 0x13f42ad494b8712 0x128227ec51b08e2 0x16f429044a1862a 0xd8448b45218b46))) (q (q (w 0x11c41c8894a8b7b 0x32c331832108e6 0x252e33486770a96 0x15240578a310cb9) (w 0x16fc4ca866f10be 0x12744a58667077e 0x32c33186770cea 0x19dc2a58a628b7f)) (q (w 0x2d24a5c7bb12da 0x28dc33740b5869e 0x1eec4a58667016a 0x19dc06586630b7e) (w 0x3c422c40b5893a 0x1df421d83070612 0xf861df834f07c2 0x197c4e083c50875))))) (q (q (q (q (w 0x198c1a7899b0a9a 0x284c4d686670196 0x2d4336874d0a5a 0x19d424e86690cee) (w 0x16fe1e1891c816b 0x96612c83c90a41 0x156a1e4c3c313b9 0x199a12cc56104b2)) (q (w 0x198c33283e113e6 0x19dc24e86690196 0xf1407d843a87c3 0x29f248ec34f0a43) (w 0x14c4336865d0642 0x16fc4b6494b8a5a 0x252c190873d0cce 0x100443084150bda))) (q (q (w 0xf822dfc0cb0cc6 0x10542f6894b0812 0x32c331840110c2 0x2d433a85bf0e9a) (w 0x19dc4d68669093a 0x218420a85ed1296 0x1d3406586630802 0x19a424e80b50b7e)) (q (w 0xd2c3ac40b58cea 0x12761a5838887c3 0x16fe183830d0835 0x144a3acc09d12fd) (w 0x1e6c09648618a32 0x24be1b0892e8f37 0x2a8a271c4e3149d 0x199c226860d087a)))) (q (q (q (w 0x19a405a86770886 0x14d44848a289297 0x32c331894b0cca 0x2d42218667087a) (w 0x19dc33985470cd2 0x252e28d853e8197 0x25b607883c5086d 0x1134306899b887a)) (q (w 0x2d433b84430cce 0x255205ac0cb0cd2 0x1dc4ca40cb80f6 0xcf43bf49ad80fe) (w 0xda418949c1895a 0x27164ab85ca9387 0x4ea4eec3b307d9 0x1cc08d413b81d2))) (q (q (w 0x1ec42bb49f18586 0x284e12682c29417 0x45a514c51b1169 0x11142144a3785b2) (w 0x279e11b89e69487 0x2a6252ac1470b4d 0x272c3064a638746 0x2a46226855e94fb)) (q (w 0x29f40a2816b1389 0x29f61d18470938b 0x21aa55bc47b0945 0x10c0a0486b8ade) (w 0x2b360e284c89597 0x11d2567c3650049 0x12143bf4ad18746 0x14a40c184e68eff)))))) (q (q (q (q (q (w 0x2b5622e847295a7 0x1a4256bc9730a2d 0x26fc21c4ad98886 0x1efc19087c0937f) (w 0x56c074881895b7 0x19e407c868095bb 0x81256fc54d0a96 0x272c3074ae1838a)) (q (w 0x1a32572c15d15c7 0x2ba628c8ae78a26 0x1a34575c1d914e9 0x151c56f86790d12) (w 0x1a0a576c54d0a92 0x11744ab4aef92ae 0x56440f85ee95e3 0x20043418af1028a))) (q (q (w 0x2bc6153868b07c6 0x1d2c23b81550c1d 0x4f440f80790bde 0x3d457885cd02ca) (w 0xe5c22e83e31002 0x207e15386830d16 0x4f404f87ab0bdd 0xecc57447ab88ba)) (q (w 0x11341668a1d1522 0x1f403f860f0d02 0x2ba606d80e901ee 0x1eac578c14512ad) (w 0x197402085cd15d2 0x15a440f867905c2 0x11741f188010d22 0x1eae341868b072e)))) (q (q (q (w 0x1440268aed0aed 0x1a0c22e87bd0d22 0x19e240fc7ab06e6 0x4f403c874b13ae) (w 0x11743de869101d2 0x17340b287ab0d06 0x113423847ab903e 0x200434887ab0c1e)) (q (w 0x1a2c1cb845d07c6 0x200457847ab8d06 0x1a0c22e868b07c6 0x1eac33e80430b9a) (w 0x27c3d685ee8f7b 0x1a2c22e83e31002 0x2ba433c481f8d06 0x4f256fc0f515be))) (q (q (w 0x17343de8adf103e 0x1a443d5867d0086 0x13bc3f147ab8d06 0x1eae34587ab09da) (w 0x183a3dec9570d15 0x5140ab813d01d2 0xffc1c3843a903f 0x1a0407b8adf8782)) (q (w 0x13440f87bd08b6 0x19fc05681ff00a2 0x3a457147bd8f56 0x2812571cae5027a) (w 0x3a4307868b089a 0x22c45718145027a 0x1ef42e680430cfa 0x1a443d5867f015a))))) (q (q (q (q (w 0x1a3c20a85ee8f7b 0xfec03f813d02c6 0x19fc05687bd0802 0x11d23dec6830f56) (w 0x2a7c1fd48b1888a 0x7641634a0588be 0x1a0456c8474953f 0xe6440f8a050782)) (q (w 0x1042e687e308be 0x19fc3de865d015a 0xff23d5c6830f56 0x105423b47738ee6) (w 0x3b434047bd8d1e 0x121426d47e38c1e 0x2b661158216903f 0x1eac03b81650281))) (q (q (w 0x3dc3404ae38b9a 0x10544ab4ae588b6 0x2b562058ad495d3 0x1f8e22684430fc5) (w 0x1f8c5718ad10d15 0x1f8e3418ae50d22 0x3a430781570d05 0x2b9a3f1cae30fc6)) (q (w 0x19fa571c5190a36 0x11da572c45d015a 0x1a02573c40b08ba 0x1a0c21e84430f6e) (w 0x1eac3f1814300f6 0x19fa576c69108e6 0x27c05685ef0816 0x2bce2a6867895e3)))) (q (q (q (w 0x1eac3f18ae50285 0x152444e4ae58d06 0x50c5788aec913b 0x1eac3f1813f028a) (w 0x16023f1cae50d06 0x95c2af4ae581c6 0x2bb6022821484af 0x2972578c0e50afd)) (q (w 0xd2c3ad4a5d8a66 0xb1412e82c695eb 0x2be6342818895ef 0x29ea57dc4ed0d15) (w 0x1a24278868712da 0x1a043078389069e 0xcc419e8443089a 0x10f457d867d066e))) (q (q (w 0x2bf60a8895694f7 0x173253dca7b0d21 0x13bc32e804514fa 0xe3433e868b0ae2) (w 0x2bec33e83370802 0x29ee341833114f6 0x1a2a53ec3c31329 0x143a57fc68909d2)) (q (w 0x2bba580c3d7079a 0x2bbe34585710802 0x18b457781510d05 0x13bc3454aef8fc6) (w 0x2bbc2e680450cba 0x2bec33e4aef871a 0x27aa577caef1607 0x10044f54b058ae2))))))))) (q (q (q (q (q (q (q (q (w 0x76416249eb8ae2 0x2c262428b00960f 0xe4434189eb0d21 0x1d1c48449eb95de) (w 0x2bec33e868515de 0x2bee4bf867895df 0x2bfc57789eb0d01 0x2bbe55c868c93d7)) (q (w 0x2c2e47881a30431 0x2c3626d84ab0431 0x29ec5778b090835 0x1a1c190867f0802) (w 0x27ac18a868b09d6 0x106a577c5710ad6 0x29ec57786811576 0x2c46525877c961f))) (q (q (w 0x2c3c19083f30912 0x2bbc340834f13d6 0xb3428c8a9093d7 0x1a4430786790a26) (w 0x244407880fb00fa 0x106c1a78565077e 0x2bbc3408abb13d6 0x8624f5c68314f6)) (q (w 0x2bfa453c217114e 0x1f8c31649eb93d6 0x27ae4f58b0294f7 0xd52577c0470719) (w 0x90c1604b0f86be 0x135c1b183509627 0xb6457c4b1589b6 0xd044c94b1785b6)))) (q (q (q (w 0x11c24c9c06d0382 0x12145264b198ace 0xcf41894a4d9506 0x2a862428b091542) (w 0x11c258dc24d154d 0x150a58ec39708be 0x6641094b1f8ade 0xb441678af89643)) (q (w 0x2b8657082c69647 0x16ca4eec53513b9 0xd142144b2581c2 0xa841518af8964f) (w 0x37c233812a9653 0x2cb618e83129657 0xac2597c0770875 0x1c12598c5670aea))) (q (q (w 0xb345988237129a 0xd24485843d0e12 0xf0403e80db0ace 0x3c430d881d118e) (w 0x25363e180fb0d36 0x714473818b0431 0x211445b88ed11e6 0x23ac28983870e0a)) (q (w 0xf5455d83d71216 0x212434d894d0626 0xfec03e80fb01b6 0xc6c18a89ad1086) (w 0x1f0c1e0807707fe 0x23b6468881d118e 0x62c0c888a711cd 0xffc18a838711e6))))) (q (q (q (q (w 0x10c4463881d00ee 0x2324475847d0f86 0x23a431748e7854e 0x1f0c218842f11ce) (w 0x146443d48e788c2 0x239c322850f11e7 0x10c4464849b090e 0xd243b288cf0c8e)) (q (w 0x212440e87c3118e 0x26b431f443188c2 0x1184463881d0862 0x231c4d6881c8863) (w 0x25360ab860a91cf 0x286a598c0770869 0x286e32384bb0ada 0x1322599c4330f85))) (q (q (w 0x228c26c4b358396 0x2cde1ea84369147 0x62c1034b398626 0x2cf6057881c9677) (w 0xfdc1ff843111a2 0x286c3224431903a 0x286e1e0807d0a2e 0x1f0a59fc2c30c5d)) (q (w 0x24143214b319662 0x100459e88d10526 0x1d94467864707fe 0x2d06424881d07ee) (w 0xe24598c7471661 0xfdc1ff8b410692 0x1f0c463881d1092 0xb3444e86429683)))) (q (q (q (w 0x192407d862f1687 0x2a6c305843d11d6 0x20744638b410636 0x2ccc21d88490f86) (w 0x2cbc1fd4b338f86 0xb241668b3e965f 0x192432184df126a 0xf5430583fb00f2)) (q (w 0x23ac21e842f1536 0x212418d83490626 0x20745a087c31666 0x286c321442f918e) (w 0x121c475842f086e 0x2d043e183150936 0xf043e1442f903a 0x10be2178935903a))) (q (q (w 0x1df44af874707ed 0xc4c55488a29437 0xfec31783d5059a 0x2a6c305807701f6) (w 0x10ec06d8a1b0636 0x10bc46489350efa 0x21242b385750c92 0x10be3e188c7103a)) (q (w 0x14fa451c1c50999 0x29e42008647112a 0x191424584ad0972 0x10bc31f83210ada) (w 0x2aa646388c9103a 0xa4c19e88ad0969 0x233c1ea88d10626 0x10dc0498b3d0c8e)))))) (q (q (q (q (q (w 0x1cf44ca84310eca 0x15d41a48aa9077e 0x18e43e188490ada 0x231c217863f0642) (w 0xf0421a4431903a 0x1f0c4248a790e8e 0x231c40e83210fda 0x10bc31f843111ce)) (q (w 0x10c645684b6885f 0xa4c21888ab0915 0x105c1eb88cf0e0e 0x24c50d856d0aea) (w 0xc844aa8b3d11a2 0x21243e1842f08c2 0x10d6463881d132a 0x144c28c88b50e0d))) (q (q (w 0x2cf446884010ada 0x255405188cf00f2 0x20744ca842f08c2 0x2cc43f648ab918e) (w 0x12b419e83130692 0x286c21a88ab0916 0x2124190899512aa 0x10d63e188c7103a)) (q (w 0x1c143848a530e05 0x1c1c20084351086 0x10bc230881d07ee 0x22ac03c85169157) (w 0x212450d83ff090e 0x10d43e188c7103a 0x144c16689489157 0x186c07d807d0d36)))) (q (q (q (w 0x10cc384843d1536 0x21242b38349125a 0x22ac18d842f08c2 0x10ce3e1881d118e) (w 0x232455d891b1221 0xc6c21983130f86 0x212440e88c71156 0x2c044f28a22915b)) (q (w 0xc4c4568487119f 0xc6c21a88490866 0x10ce40e88c71156 0x1e403e8b3707f5) (w 0x159c2ba8876915b 0x10bc23087090e0a 0xd0c45182c711a2 0x186c03b8b3d0876))) (q (q (w 0x15c41ea844f07f6 0x23ac21784610ace 0x10d44218433108a 0x21de40e87c3115a) (w 0x1ea62b685710f51 0x23b2266c1cb0999 0x21dc21b80770f52 0x118418a87c3115a)) (q (w 0x210c2198845085e 0x21de40e88ab086a 0x21dc4648abb165d 0x21de463881d0f86) (w 0x1ea2456c3491621 0x22b442287a9862a 0x10d442184330912 0x10ec03b88ed00fa))))) (q (q (q (q (w 0xc6c43b83130692 0x10bc23088491156 0x10be40e87c3118e 0x10ce2b88575040d) (w 0x235a217c935085d 0x1694023888d0782 0x2ce221ac42f03fe 0xfec1ff8331124a)) (q (w 0x16941e080f7015a 0x10bc023888d03fe 0x230221ac4350dfa 0x85a230c88d1242) (w 0x10d423045a585f2 0x23f40a14461885e 0x1e416147c3885e 0x10bc47e813e903b))) (q (q (w 0x2116056842e9087 0x1f0e21a87c30f6a 0x21260a182f11039 0x1a6c42187c301f2) (w 0x2aaa3e1c435085e 0x210e21d8439079e 0x1844344877865e 0x222438248ab871a)) (q (w 0x144c166889e9113 0x10dc54d83db0c36 0x1c244558215038a 0x1bf42b385750612) (w 0x1dc09f807b00f2 0x11843e180ab0d06 0x77a44fc42f086a 0x229c58581a302fa)))) (q (q (q (w 0x22b60af84589157 0x1ec44f842f086e 0x11841a48077027e 0x222244fc42f086a) (w 0xc74255831312ba 0x229c0c588ab113e 0x15b42ba88c30692 0x1a0c05680930dfa)) (q (w 0x1f0c15380770156 0x10ec21a842f08c2 0x10bc48f807700f6 0xf0c3c74889886a) (w 0x1ed42178143090e 0xffa3c7c4351112 0x11f403e807f0f52 0x23fc455878f0e0a))) (q (q (w 0x50c3e182a7135a 0x22243da8701085e 0xe323c7c43508c2 0x1f0e49e87a9961e) (w 0x1f458582f30509 0x22243da8461135a 0x10bc10a81410286 0x1e0c1fe489f886a)) (q (w 0x5942174783871a 0x58c20f48c790d2 0x504463842f1193 0x1fc1ff831b07f6) (w 0x118421a842f0286 0x22ea18dc8890f6a 0x1c1c38287f50a36 0xc6c1c584d30a2e))))))) (q (q (q (q (q (q (w 0x50c44f807d00fe 0x10d423088890f1e 0xb34384431b885e 0x1ed4056831a886b) (w 0x10ba18dc42f1112 0x20c2230c88d1242 0x2234217878f815a 0xf0448748899182)) (q (w 0x22ee1df8516913f 0xefc287825f0a2d 0x24b41988b38918f 0xf04468c3ff07f6) (w 0x2b5c1a948e7815a 0x23ae07c892d049a 0x23b644680f7085d 0x10ba48dc92d1671))) (q (q (w 0x117c35f86c711ce 0x23b4446831b08ba 0x11e620a847891cf 0x50a476c19d0511) (w 0x10bc47380470156 0x249628d887a923f 0x62c13b49358dca 0x24d649a86e69293)) (q (w 0x17dc48f867f0dc6 0x239c0238143013e 0x247e18d845d085e 0x10dc49683db1159) (w 0x1e403d891f0a26 0x239c023813f0286 0x239c0238921085e 0x22b621780f7085e)))) (q (q (q (w 0x11c0a082f90429 0xa1248fc42f11ce 0x22dc37a4a1b8fae 0x22ac2698517116f) (w 0x247c0e28a1b0d02 0x1f407a869901b6 0x11c0a1807f135a 0x22b436a842f11ce)) (q (w 0x22ae18d845d08b6 0x3d434c80db116d 0x29e61eb8528916f 0x68c0bf88b70a26) (w 0x1f449e83210d02 0x247c0e28a1b00fe 0x1f403f83fb0b4a 0x1b5402381430282))) (q (q (w 0x22b422e842f1156 0x1696473831b08b6 0x1bdc14984151209 0x1b5405685a49157) (w 0xc6c22e845b115a 0x26b409e431b885e 0x1ed4446842f015a 0x12dc0da819e8b4b)) (q (w 0x2b40a048ad895a 0x10bc058893e916f 0x239e2d287b50636 0x64437982210865) (w 0xa402185d70cce 0x23fc18d888d085e 0x10ce47386810b4a 0x29c2fc88ab0de5))))) (q (q (q (q (w 0x239c34084330282 0x10bc37485a511fe 0x1cfc10344338f6a 0x15d43ce80290086) (w 0x19a40c8888d0ae2 0x239c34187030636 0x1694219845b11fe 0xc542524433885e)) (q (w 0x136c55e84d48b4b 0x10bc07b88de9157 0x237e4448433069e 0x10cc09f886f0e11) (w 0x1c04217831b0cd2 0x72c46a486f91be 0x15c42ba89810d36 0x237c380831b0cd2))) (q (q (w 0x4f403c80430052 0x10cc444886f01ee 0xcf425a486f885e 0x117405689349113) (w 0x23cc28948d58fc6 0x2b403d86e50dc6 0x21bc46a87e308ba 0x17da46ac079085e)) (q (w 0x4dc52348df815a 0xc8425b4137885e 0x4de09b88d491cf 0x117409b809f11bd) (w 0x10ca09bc42f10de 0x4de09b842f1062 0x20c61c788770715 0x4fa437c31f0625)))) (q (q (q (w 0x10cc217813701ee 0x10ce19088ac826f 0x4dc21781650e7d 0x8dc4e448778636) (w 0x11ec25348d58e0a 0x2354479c51711bf 0x159c2b685710aea 0x10bc09883ff062a)) (q (w 0x19a40c886e9026e 0x186c34187090636 0x4c418d877111fe 0x1bd246ac137085e) (w 0x1fd416688f310ea 0x159c2b685710aea 0x116c333819101b6 0x116c30c86810636))) (q (q (w 0x1dc41ff831511aa 0x3a403e807f11fe 0xc6c07b89ad11fa 0x15b609b842f0262) (w 0xeb23fac7511261 0x116c2eb48d586ce 0x116c33348f38bb2 0x21140a148fd8cd2)) (q (w 0x1c2a2b6c56d085e 0x21162498495156a 0x265247ec31b11f9 0x1e0e19089130f06) (w 0x247e381845b0de5 0x128a498c1910949 0xc8425a493588fa 0x1b1c22f86fc927f)))))) (q (q (q (q (q (w 0xcf419983fc9437 0x11862b684609553 0x227a2b6c1cb055d 0x118409b842f026a) (w 0xc7c48d489f911a 0xf04555c3ff07f6 0x223450d889f157b 0x10bc23081350266)) (q (w 0x2aa425f488d826e 0x227e1e1848a897f 0x4dc09a813315bd 0x286e2178461111a) (w 0x247e47e8221123d 0xa42b885751189 0x10c479891f11fa 0x286c2178461111a))) (q (q (w 0xffc1c388aa95af 0x91c12580810912 0x23fc56b87ab0ee2 0x223409b81350636) (w 0x2c062308a1b085e 0x12d41e68aa91191 0x2c041908995158e 0x223409b842f026a)) (q (w 0x227c25b44b588c2 0xa2244fc321132a 0x23fc56b87ab05ee 0x4d450d84b5113e) (w 0x10bc230888d026e 0xedc1ea83fa896b 0x10c48f88f28f57 0x81c446842f08c2)))) (q (q (q (w 0x62c01485710aea 0x2b7c23088fd096a 0x11840998135111a 0x1fca230c137085e) (w 0x1b9225ac4610636 0x185c2fb844d1136 0x514217815f02c6 0xe8c22e8461026e)) (q (w 0x223603d81428fe7 0x1fcc373489b81ee 0xa123f9c45d08c2 0x227e21d808105ee) (w 0x20c2464c387096d 0x1752479c8c11186 0x4dc21787f302ca 0xb0a3f9c45d08c2))) (q (q (w 0x23cc3da48fd85e2 0x62c10148f388c2 0x247e07b883091ff 0x11843da88c1085e) (w 0xa449d4a1b8dfa 0x1fcc43b84b51436 0x24ec1a184ca9277 0x159c2b881cb09be)) (q (w 0x8dc1f4493b896a 0x121448286fe87d3 0x4dc21788bd0e0e 0xfa438284e30fe6) (w 0x103c49d87011186 0x17ec3848707117a 0x4dc18d842f02c6 0x1fcc36b87b51182))))) (q (q (q (q (w 0x1fcc34182a708c2 0x4cc09a889e87d3 0x10bc23087b5026e 0x1d2443489c2826b) (w 0x1bf423088c10716 0x230c26c81350fe6 0x11840e281cb0e02 0x10bc0b283e9096a)) (q (w 0x12d209ac7f3026e 0x4d43f9887711f6 0x1ed448f88c0826f 0x10bc3f986fd08c2) (w 0x1c2209bc1370052 0x4d42b385711106 0x4dc1a787010686 0x1fcc23088c10f6a))) (q (q (w 0x4de03c8282826b 0x23cc0ee43e98512 0x7140f582050052 0x15d412382c3058e) (w 0x1bf425a831b0ae2 0x10bc07c87f310ee 0x11843da81351042 0x236c45686fe89c7)) (q (w 0x10ec1a783870916 0xb141268081038a 0x3e425a831b0586 0x1a0c3da81351042) (w 0x10bc460802909c6 0x1c22271c7f308c2 0x10f43808567913a 0x20421d8437069e)))) (q (q (q (w 0x1ed409a882101f2 0x1fcc230842f1182 0xa457084e30592 0x21dc25a85710aea) (w 0x208421780f90fe6 0x12d623087b5026a 0xc6c03c80f91459 0x50c3f986fd11e6)) (q (w 0x4d441080f9096a 0x207423087b5085e 0x208407c84b50286 0x11843da842f026a) (w 0x1b8422e8702826b 0x1bfa09ac13508c2 0x1ec289431b8322 0x11861b0838a885f))) (q (q (w 0x222225ac0991141 0x11f428344e3863a 0x135c1b184da8f6b 0xd401f85c88fe7) (w 0x18cc01885d29043 0xb9431648219042 0xfc096486985d2 0xc6e18d868290ef)) (q (w 0x220e04e853d07d9 0x1a5431980dd0c29 0x190c06e8622913f 0x15a452148a18d4a) (w 0x15fc2c848c18aea 0x8ac2f141cd839a 0x230e07c82c68b23 0x236e34c82df0d01)))))))) (q (q (q (q (q (q (q (w 0x20623f3c7e70c59 0xb9450a481981ee 0x226628d889891e7 0x287247dc3450b69) (w 0xb8c33c49058766 0x21a44ed491f85ce 0x18441cb8ac290d3 0x3a434a85cf0886)) (q (w 0x4f4023804111b6 0x1aac04f879d1032 0x206c34d86a511e6 0x24ee2ba87e305be) (w 0x6224e1c91f0fcd 0x2ca24edc63d102e 0x270c4ed82e7102e 0xbac17b893b10d2))) (q (q (w 0x205e14e82a10546 0x100420483fb0c69 0x28561d985089277 0x62250dc39b152d) (w 0x15bc48a4a2d8c7a 0x290e223855a922b 0x286e2ba85731435 0x2aa62888a230f91)) (q (w 0x84a561c44d100d 0x3d40a14ad78346 0x682570c09f15bf 0x2c3e0a08b01808e) (w 0x2a5a588c39908e9 0x2cbe2ba85730732 0x291a598ca8b0645 0x12ba599c28b00fa)))) (q (q (q (w 0x9841604b37890a 0x6dc0d882129673 0x24b40238352836f 0x146c48a4b3d8876) (w 0x2ce612d8b38922b 0x2cfe1cc83a30d99 0x11143144b4188ea 0x3d434d4b458886)) (q (w 0x15d42b98382968f 0x1a7c0c44b49862e 0x1f5e05887d69697 0x2d3633482e1168d) (w 0x1a62580c9951601 0x26be2ba8611135e 0x15d44d782e11361 0x18340aa85ec935f))) (q (q (w 0x17c40aa86109363 0x10044d789b105c2 0xfec07b80e9169a 0x2c04487819d102e) (w 0x1f414587d70362 0x17a23ebc0b100fe 0x17e24d7c627082a 0x4f24d8c6f7082a)) (q (w 0x1f5e3eb80b105ee 0x26f2580c39b0705 0x1eb435249bd8aea 0x2d3e3f786a4969b) (w 0x2d4634d84450c21 0x1f8a5a9c4150f59 0x2d325aac2df0fae 0x17c42ba8b4d882a))))) (q (q (q (q (w 0x2d5e5aa86a9102e 0x1a6a5acc0e91055 0x243a5abcb5516ae 0x10445b4b5b8786) (w 0x23cc5ab85cf02ca 0x1f5e3eb8b550cf2 0x1f5c45bc0f51055 0x10ec49683528faf)) (q (w 0x1f5e17b87d696ab 0x3e41e08b3d1241 0x2b40a1492183b2 0x1e40268142967b) (w 0x199c172868096af 0x19a4172868296bb 0x2d8622689b896bf 0x2d1430c844d0df1))) (q (q (w 0x240648086ce968b 0x2d8e2f3851b0bc5 0x19c2435c41510d5 0x19925b2c68b05ca) (w 0x1f8a5b3c67f05ca 0x102c4ee4b6985ca 0x2dae2ba85ed0ce6 0x18c035836b004d)) (q (w 0x10f4403867496db 0x4f4339807b11d2 0x23aa5b7c2c910d2 0x9342908981069e) (w 0x21a45b7813d00f6 0x4f440e8b690cee 0x218458f481d90d2 0xa4c2078b6b10c3)))) (q (q (q (w 0xb942f686750cd2 0x2d9c40e8b5d0fc6 0x1ec03c8093116e 0x21a409e8869013e) (w 0x172c17285cc903b 0x2d760aa89b891d7 0x207643480f51039 0x2da61158ad10b99)) (q (w 0x192431c844d1589 0x2dae11586430b92 0x1e8c5b7c89d0c81 0xb240ff82a70426) (w 0x2dba5b8c649089a 0x1dc03c8b73953e 0x190c3248639089a 0x1cc0388b7296eb))) (q (q (w 0x2dc40d98b75019e 0x192431c8a2d089a 0xb2416882cf0c86 0x205c305881d05f6) (w 0x15d430585eb16d6 0x15d45b44b6b903a 0x1dc03880ce96d3 0x137426b848914ea)) (q (w 0x84c59081b30ac2 0x2074348856903b2 0x2c8e17d8b230592 0xb24591889d0d11) (w 0x52c2268b6905f6 0x205c34586910d06 0x2dac173860f0bde 0x22743004b23903a)))))) (q (q (q (q (q (w 0x17ec03c844d153e 0xb2409e86030c12 0x6225b5c0f505f6 0x834111822715ee) (w 0x2dac17582c296e3 0x285c2fe80f516e2 0x206c2f4881d01ea 0x2c8e591879d1646)) (q (w 0xb4c5b5ca170585 0x17bc17385eb01d6 0xb9c57c4b739646 0x8342c54b75945a) (w 0x2c8c40e82d305f6 0x28325bbcb73102e 0xdbc0124a0d8746 0x2dd25bcc1170236))) (q (q (w 0xbec11182270482 0x2dcc40e881705a6 0x3bc1614b739646 0x2c8c1698b7316f7) (w 0x26865918b771342 0x28ba58ac1d91629 0xd142654a2f8a32 0x2c8e2b985690997)) (q (w 0x27da5b9c09913ed 0x3d409f4b778816 0x2dfe46e8b5496fb 0x21925c0c0f516d5) (w 0x159c3814865968a 0x5645a045678e02 0x23ec2f04b418aea 0x1b4a47dcb410bbe)))) (q (q (q (w 0x23ec36686cb113a 0x159e43280290ace 0x1bc437c889d0de5 0x1044d088650ace) (w 0x2dfc5c082d30592 0x20745be804703b2 0x285c163456781ea 0x1a0a2b3c0f50ace)) (q (w 0x25d247dc63905ce 0xb0a4bac5750ae6 0x3ec21d8b418102 0xd0c1a286371703) (w 0x1ef24bac64112ea 0xe5c4ba82e7029e 0x162c0ec89a10aea 0xa42b388fb103a))) (q (q (w 0x1a2c173864292eb 0x10543d685cc9707 0xb9c33e868f008a 0x1eb42e44b858aea) (w 0x191c3198415008a 0x26842ba8975170a 0x159c5c188fb103a 0x105444a8b1e92eb)) (q (w 0x1a325c2c6470c8a 0xb9c348868f10d6 0x98c03f8513170a 0x6c45ba888704b6) (w 0x21c447d8975042e 0x2cc40e82fb051a 0x26e2443c5671342 0x11344d081470aea))))) (q (q (q (q (w 0xb4c173860f0d22 0xb9c3478683110e 0x23ec2268b5c92eb 0x25d432386490c16) (w 0x26842ba888705a6 0x1fc28948878ace 0x2d4c47d49759426 0x2e0c4d085750c8e)) (q (w 0x2074443822b0b92 0x2d145b449b98ace 0xb0c47d80ef01f6 0x26e417385cd029a) (w 0x2e0c5ba82cf0482 0x221c1158223044e 0x159e2b389a1103a 0x34240ec57516c1))) (q (q (w 0x119454b48878016 0x26e61d9850a9343 0x130254bc0f3086d 0x2d860df8b5d867a) (w 0x18fa5b4c4430c6d 0x190c40a84eb132a 0xcf41988762970f 0x152c521860a867b)) (q (w 0xf1403f8637023e 0x2abc28c852904ce 0xdc4324896100ea 0xd2c54184dd06da) (w 0x290e242863d061a 0x182a5c4c4ef0aed 0x254c0fd81f9023e 0x19242a584dd09ce)))) (q (q (q (w 0x754260893892a7 0x6ec10b4b8b82fa 0x28b40ed8199095e 0x18bc4a9882d1716) (w 0xe1c126824b00fa 0x148c1ef8637149a 0x288c1de850f0efa 0xc74521831312b6)) (q (w 0x1daa1dec4850c7a 0xf7e1de863308ca 0x2e1c1ef8aab0c6d 0x76c0cc8a8b0646) (w 0xef4242863d145a 0xc344b043df8c5e 0xccc1918aab06a2 0xf7c0be81d51272))) (q (q (w 0x1f403c88130fce 0x18f404082450496 0xcce12683bd090a 0xc8c18383c508ad) (w 0x134419985170786 0xd42199c3bd090a 0x18f41848961078a 0x121419987f3077a)) (q (w 0x1e4555832287bf 0x288c1de83b900fa 0xccc3f983df0626 0x1fcc1a884850c7a) (w 0xcce1de84850666 0xa121a8c30d1499 0xd444b043b99552 0xccc242863d0786))))))) (q (q (q (q (q (q (w 0x18b2199c3bd0646 0x17ac20788b5050a 0x20403d807501aa 0x2abc28c89610f92) (w 0xc7c19a86351022 0x191c19983090662 0x2932199c4850c7a 0x6d426884c1060e)) (q (w 0xccc3b18485096e 0x1ec14288ac86a3 0x98c31e852312c2 0x12141998aaf04be) (w 0x10942218638877b 0xf0c31b87e50a9a 0xef40ff87a3078a 0x148c4b08649075e))) (q (q (w 0xd0c242863d155e 0x14a21a8c3511506 0x14441a883bd87a2 0x22b21e8c4850102) (w 0xf4428b43df8496 0xd4451681d507be 0x1d8c24284b7036a 0x7fc45643518666)) (q (w 0x2584184877e87a3 0x1214199863d0102 0x14445118ad28667 0xd4426b87f30666) (w 0xd3c1c54333890a 0x18bc2a6864886a3 0x19c0b5802687bf 0x19e183833500d6)))) (q (q (q (w 0x270a268c81701a5 0x1dae16f82a70fc6 0x1dfe204840f0bf5 0x1dfc303840b0e0d) (w 0x1b5c20a85f68fcb 0x290e20a85ea92a7 0x1292569c0ab1665 0x254c37244a5862e)) (q (w 0xd143974b338fca 0x17d420586be9717 0x18142058704971b 0x2e463eb8b32971f) (w 0x18e253fc0b114fd 0x2e4e2f58647082a 0x10045c88a7f1665 0x29fe3b582e31726))) (q (q (w 0xa140b1807309a1 0x205c20087e3014a 0x182a052c2df14fe 0x5b40b485c914c6) (w 0x1f3431f42df828a 0xa2418a818b033a 0x102431a80a907fa 0x20dc31c86470c86)) (q (w 0x29fc40b80a50fce 0x10042b7857305c6 0xb6451640a5854e 0xf0449d44d185b6) (w 0x1f9e20486350146 0x18fc49dc3330c89 0x6ec0da821694c7 0xc1c1aa8748836b))))) (q (q (q (q (w 0xd560a38a088377 0x622504c31713ed 0x29fe24984870332 0x2e4621e843710c9) (w 0x3a2d7c5930b5d 0xff406b8b95866a 0x25841f9841a972f 0x121419e8b091382)) (q (w 0x261e0ec89869733 0x19f25cdc4ef13ad 0x4aa5cec68b072e 0x8bc57c4b9f82a2) (w 0x3742d94af9845a 0xb3406e82b09743 0x2e9604680d89747 0x9aa5d3c03f0cf9))) (q (q (w 0x157c04282330a32 0x153416680ff0562 0x3fe27a87c4810b 0x2ca23e2c567123d) (w 0x1dfc4a9491f853a 0x220e23588828eff 0x27224a9c46313b9 0x11944c149c98a96)) (q (w 0x119e23387b89307 0x28d23dcc5351571 0x117c5434a3588d6 0x2cd62ab8b349653) (w 0x1fc24b0c84d12c1 0x153c4e847f188ba 0x16b617f85ac93a3 0x73223cc15908f1)))) (q (q (q (w 0x14f44fc417382e6 0x27e607b8b7e839b 0x2912503c46d140d 0x118c2154a4588d6) (w 0x11ae2358a6696ff 0x13f21f5c46907d5 0x14c421844fd8ae2 0x15c622d84728863)) (q (w 0x1ee2233c2e308cd 0xb9c51a47b988c6 0x2a7622f8a9c94cf 0x2cd24bac24d12e9) (w 0x13cc4c24b3589ea 0x294622f8a50930b 0x281a513c465144d 0x14bc5224a0789da))) (q (q (w 0x118e2318ab8948b 0x296a3e1c0470f85 0x14cc4484ab98a92 0xb7e0b182de9123) (w 0x295a5cdc45d1735 0x52c3144a578a6a 0x14a42884ba98e12 0x13ac4ef4bab9446)) (q (w 0x22c0748b7893bf 0x10f421b408b85b2 0x2ebe1338188975b 0x24162b480e11209) (w 0x272a5d8c34f1061 0xe642f34bb38aea 0xe6430a4bb58da6 0x2945d94bb78b8e)))))) (q (q (q (q (q (w 0x2eee14b81889773 0xb344034bbd8536 0x2f060558968977f 0x115a5e1c57508e1) (w 0x115e249830f092e 0x2f161428081121d 0xc5c1f54bc78fae 0x1b4c18b872687d7)) (q (w 0x2f2e12e82849793 0x291a548c5691521 0xc5c5804bcd81d2 0x2ac125828a9603) (w 0xebc23d8514979f 0x2f4e0a289bc97a3 0xc9a5e3c0b1178d 0x2eba5eac7c30376))) (q (q (w 0x11144824baf91de 0x2f5e3eb89fe920b 0x2f662578a8b0981 0x2ef40ea824b0915) (w 0xa2c14d8bd90926 0x2f6e109876b0512 0xb8c32380a510c1 0x28b45ec81d50916)) (q (w 0x1ec146829b052e 0x2f6c03c82830156 0x2f6e3b582e30426 0x18fa5eecbbd07d1) (w 0x15bc32186470f9e 0x2f7e14680a505c6 0x2943e7c56f0f9d 0x1bfa5f1c28d17c3)))) (q (q (q (w 0xa2c03e813d13de 0x177436480ab0736 0x1dac052857517c6 0x1b9458085e493df) (w 0x15cc4f786d10e4a 0x27be3eb80290aea 0x1f409e8bd30e05 0x178436680ab0516)) (q (w 0x2f7c020804713de 0x85c5ed876b014a 0xe0a4f7c76b07d2 0x2944de4b01872e) (w 0x2f843234bd3828a 0x27bc0ce863f0c86 0x9a5edc2e30ed6 0x23bc1c5806906ca))) (q (q (w 0xe8c31985c9008a 0x11c431c8391072e 0x18e4324860b089a 0x2f6c14682fb09a2) (w 0x29417185750c86 0xd963b589ef032e 0x2f6e39384bb0e75 0x2f7e05589ff148d)) (q (w 0x1b0a5f0c3650ed6 0x1d4437f86d7094a 0x1b5c5a486c2894b 0x2c3c0a080290dfe) (w 0xd945f0827d0fae 0x27bc3b58197033a 0x3a443284709693 0x9f45a4813d01ee))))) (q (q (q (w 0x27bc052857517c2 0x1c1a5a4c3650ed6 0x2f8639986d1072e 0x17845f1c0410f39) (w 0x1b34381839917cb 0xa3405287cf17cf 0x6740cb8b0f17c2 0x1dac4f78bdf04fa)) (q (w 0x1bfa3e7c3651692 0x1f3c5f386c9072e 0x2d245ef827d161e 0x27bc0ce819706ca) (w 0x169457743658ed6 0x17641cd86c30b4b 0x15cc2b787510dfe 0x1dac4f7819d0316))) (q (q (w 0x1f3e1c8836502ca 0x17942e984bb0b49 0x1f3c3b683970746 0x6740c585730ade) (w 0xd940b2876b13de 0x2ef451945a58722 0x6ec48281d50e62 0x3dc19386e10de6)) (q (w 0x854055882717ae 0x178459f804715de 0x169438986230e06 0x1dac4f7819d0722) (w 0x16961b2816502be 0x51405284770e05 0x1f3e2d2857506ca 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1769950939722104838),(51,62871559107391442738356366),(66,31240590312484671468248254063212470298),(69,6678496061790367228048),(82,5973205051),(90,95663820357678),(101,1040450275608486039),(127,3947882487389555646478),(154,95),(155,101167352037527),(157,720663362091008142),(185,19949416053143706691256326),(189,282282369181081190045405478946),(201,10847144907794660253702),(202,10847144912192706764806),(218,128104850071694),(219,101716571013289),(221,1053962173465305230),(225,70124486732194071539032209),(230,544999332425162777),(231,10994736874783114616842),(232,10994736881380184383498),(284,1378164162030895155),(299,4612235508163488981045),(300,170161456621576387110593497139729249402946),(323,1094495670428696791),(340,302090619030650835145106874395),(367,48664909506187461743329310),(386,14794739153262386675778),(396,12027736546106405347334),(397,1035927976296177703),(402,563003285842886736),(409,1094503917570736158),(414,1094503917571219657),(419,12175328513094859710474),(424,1058466322915647630),(426,28412044404923949471973401),(434,792729752422572091),(476,1094498966547349654),(478,16443400372),(484,133605160050871),(488,1040455772025569327),(489,4612217503662664564767),(495,102265185591326),(496,1058459725644046478),(500,12349530278),(501,4353895520541424107599),(526,102816283861146),(535,134156727500951),(536,571996609764109536384279568406),(537,8523413693780991590574),(538,52780652257309),(554,14832844956),(555,129207985979598),(560,995409880751382670),(561,4353949565386287145030),(563,409860003831472142),(565,3210012709596625575950),(572,4464621025928092524561),(575,194620672491619),(576,194621209362531),(577,194621209395299),(579,15705358563),(580,16242229475),(581,16242262243),(590,1058460275534569670),(592,7342335626572550955106),(594,569517103203214354368598638630),(600,8560329705973257412745),(602,36574359866791184122036249),(607,128108541436054),(608,15638003880),(611,563012083009732682),(613,36876296268389995665547306),(614,36876296263881447094837295),(615,69519654657793659587223614),(616,851272699154243614),(625,1040450824827379878),(626,15906717900),(627,15906472108),(638,2535603294400293739227754827317336),(656,133605361270971),(658,16443654356),(659,16443654324),(660,16443408564),(674,100617260703910),(691,102816552321087),(694,36876185380734129878220847),(696,436899747497443360),(700,1751936541212622854),(701,1035945575932575886),(702,1040449725517127863),(703,1823994135250550790),(704,1842008533760032774),(705,15089887040847405711394),(707,14647165200672710262850),(708,11548112178695171801122),(709,12617998506),(711,3350823),(712,1089968428347703312),(713,3350827),(714,1382641371768242182),(715,3350835),(716,14362271840),(719,16443482301),(720,247613398103517356855681695750),(721,14942313105852063088706),(722,6494042131297162747963),(723,391843406298734618),(724,15052993570294320398402),(726,262473514573395310948597170186),(727,2711851),(729,4612167936026263920666),(730,508960089509019662),(733,414381198463688735),(734,1026942225639629000),(735,14564376781),(736,396364600662482975),(737,4243165518152532975642),(926,1094495120471548102),(927,783705507583754289),(928,508960089509019718),(929,126457662546031),(930,1035906536960811024),(931,125359158403281),(932,113813011112078),(933,102816283877533),(934,15436464239),(935,33247747651866065744683025),(936,126451421356128),(937,126454038577241),(938,10201464921),(939,103366643826839),(940,3357699267022003896351),(941,932357836364963985),(942,103366643826715),(943,837722313356206107),(944,119311240405144),(945,1094503917638443206),(946,1026940026482163865),(947,544999334170386520),(948,8486484160886587252763),(949,12214329403),(950,1035907085978312785),(951,711647912471961630),(952,1035928531555958934),(953,534855082268607234828854222862),(954,4501537040870480265278),(955,4501550551669362376766),(956,6161744005855139651682),(957,455617249380839685924370309218),(958,1058466873409683663),(959,117657945710681),(960,1094495670428688586),(961,8523422700980246069390),(962,8412692695292820635790),(963,1026937277300465809),(964,133603012305046),(965,133603012305049),(966,8966158066798841749654),(967,120410952958111),(968,33249260347934903160397866),(969,1094477526137757846),(970,1094478076094898346),(971,981870488190722141),(972,87971601817742),(973,34564126641378030866406233537574592534),(974,10738720910),(975,103366643826847),(976,133603280773279),(977,8670739917045080899614),(978,833232459436818520),(979,101167351095319),(980,8634058125027915120782),(981,121510465020054),(982,4169401061505165893649),(983,128657491705979),(984,15436791927),(985,15435948139),(986,36876591452328371157786674),(987,120960977617055),(988,517963990832963654),(989,117659422089262),(990,55009703884198276164223001),(991,14362787959),(992,15436529783),(993,8634058125027579388063),(994,100066296061983),(995,1094498968695120022),(996,16443408569),(997,118211527385238),(998,36574359983911165934223398),(999,6494042131299243122747),(1000,544997684231733304),(1001,28412044404924499361996814),(1002,436879402505281550),(1003,118209916428351),(1004,7490080713748104462364),(1005,1044962122311065775),(1006,968361891486441614),(1007,8560329705974331457736),(1008,932341340871843994),(1009,12215115830),(1010,10201276503),(1011,66194518484145509484929054),(1012,119859250683962),(1013,86322065391674),(1014,1040449725382910154),(1015,4464621029226963206169),(1016,436896997308817433),(1017,129207784546474),(1018,569490201467781437438550605880),(1019,6604483851631446155290),(1020,8322474071),(1021,14362312823),(1022,113261912449102),(1023,1040432131183337622),(1024,117659958714422),(1025,98967925784622),(1026,932341891634380959),(1027,563016481593065532),(1028,963869287847886934),(1029,14315123807345938333762),(1030,98967590600828),(1031,117660227395642),(1032,117658348347422),(1033,100066162303006),(1034,113260301770782),(1035,12416393279),(1036,120407261962393),(1037,102815075917977),(1038,37783396411906800039993369),(1039,1094503917571096746),(1040,927828394320977935),(1041,120411020517526),(1042,1062978718233223343),(1043,932341340804694166),(1044,12214788192),(1045,118208238706842),(1046,1094504467595583658),(1047,5866749241203313983512),(1048,8412701699742960402574),(1049,1094503917571162290),(1050,36876480672772091640733722),(1051,102266259619903),(1052,128653464559646),(1053,1040432130981970062),(1054,1035941174596984862),(1055,1053955573106466846),(1056,4612217506412718964798),(1057,8412701700842472407194),(1058,125908511481958),(1059,1053905541636317280),(1060,842261651675889806),(1061,981870487116439579),(1062,16309330130),(1063,4058499894839288782862),(1064,14430150809),(1065,15704383591),(1066,100617059377294),(1067,8486340030308973068315),(1068,102816619602090),(1069,102816686727318),(1070,102816686727321),(1071,15704899695),(1072,73449991975806940406603832),(1073,128654538301536),(1074,14631010397),(1075,129206173802669),(1076,100067236364351),(1077,37783396492990287110930457),(1078,932332544577454225),(1079,8523422700980582056135),(1080,101717040799896),(1081,4464643554371254550553),(1082,36876480528639309231087642),(1083,28412671625756449282711574),(1084,37783433377478385054007338),(1085,544999333096251417),(1086,4612235521361185693788),(1087,36876591452328370553446455),(1088,87971601817750),(1089,396364601467789343),(1090,113812742193233),(1091,65289410570967669760229521),(1092,1040450824424702118),(1093,6309281903255692296206),(1094,116009148301454),(1095,16616688732438838669006218255830958086),(1096,517972787932676158),(1097,1049405241550602296),(1098,86869271273502),(1099,119308287082633),(1100,4612231017210325721117),(1101,120410684514446),(1102,563012083009683516),(1103,7600896314770914394139),(1104,837756402579406875),(1105,6309335972843526832202),(1106,435807789572486786967824457754),(1107,1053944579131490446),(1108,121510196510876),(1109,1058470170803519662),(1110,1040455772025569454),(1111,837765196256469035),(1112,3579091738697773875229),(1113,990912328639144095),(1114,4464643554371321651225),(1115,118210050654367),(1116,33249260347934903093248014),(1117,1094498968963571890),(1118,725166957623975991),(1119,1058466322848465038),(1120,3579078218551902052378),(1121,986391134678106271),(1122,33249260347934903160397838),(1123,1094498968963571893),(1124,8523413689382676512911),(1125,1058448728581857422),(1126,35667554709024130099240998),(1127,1094498968695120082),(1128,8412701704141543784598),(1129,36876591447815424003498039),(1130,121510062260368),(1131,120410617757855),(1132,120410953302203),(1133,981886985562701887),(1134,116009215451290),(1135,8375353294700218466342),(1136,4353683833214512390169),(1137,4464643520833666670617),(1138,8412683686993852940441),(1139,1040455773166624934),(1140,120960977617083),(1141,819750799357239312),(1142,1040432681274695830),(1143,103915594293390),(1144,96218677321870),(1145,102266258841655),(1146,7785075503138874343474),(1147,7895931630504640978999),(1148,6604465837232668205094),(1149,100066162114623),(1150,102816283893914),(1151,6161707950666083065898),(1152,1089984367642452046),(1153,1058466323049865370),(1155,1103448437078949944),(1156,129207382008015),(1157,14765744330),(1158,33249407921889691860066342),(1159,1035946125889749142),(1160,1094495120404332698),(1161,1040449725315760270),(1162,37783396492999085888364600),(1163,1026942225639637192),(1164,936862535503962271),(1165,8412701705241055789210),(1166,1094503916765831355),(1167,101716369547318),(1168,8080642281020750913695),(1169,118211594494102),(1170,4612231017210728341529),(1171,120960977617047),(1172,134704738697353),(1173,118761685475478),(1174,120410617782426),(1175,1026942225236975816),(1176,35667370430758767548620847),(1177,35667370430758769427669039),(1178,35667554925223303713710118),(1179,120410080493719),(1180,8560329705972183711912),(1181,1058472916629209118),(1182,932356186829086879),(1183,1044962121573064870),(1184,1103448437078818872),(1185,73449991975806942420074552),(1186,1094477526070509718),(1187,1094477526070542490),(1188,6161743979463571816470),(1189,4612231018861204144216),(1190,5829873742162616893457),(1191,8043744272225300602907),(1192,36574359754197344811425814),(1193,517963990832963606),(1194,1040450275608510671),(1195,4169401061505165950993),(1196,1094495120471548054),(1197,133605831188693),(1198,1094498968963555482),(1199,1058466322915647686),(1200,133605831114962),(1201,3210012709596625584153),(1202,1094498968359362743),(1203,133056142303399),(1204,101167352160406),(1205,4501550552769343766590),(1206,133605428519069),(1207,8634067138824709456076),(1208,986391685037965471),(1209,71032767710572707816292511),(1210,134156727582907),(1211,126457998663854),(1212,109412682498185),(1213,109413823348873),(1214,3468253615829677195286),(1215,409860003831472150),(1216,1053945129088696474),(1217,4612167953620597465117),(1218,4501487493027436552234),(1219,1103511113872875695),(1220,2914864804417272758289),(1221,3468253615829677219862),(1222,4464643547774855872537),(1223,128657021952174),(1224,87421711687822),(1225,70427603630808318149271692),(1226,1040449725517127830),(1227,4612122917623988445215),(1228,4501550550020094935102),(1229,133605360902237),(1230,716156463458951310),(1231,1099011914909311159),(1232,4058765631409378418702),(1233,986376289995956366),(1234,3357699264821437128733),(1235,1099011914909311157),(1236,28413114347605971907616790),(1237,33249039131134402605867025),(1238,127008023109787),(1239,702645111263797276),(1240,981868288160776281),(1241,16443408573),(1242,7748434238013682426006),(1243,3579091737048439660576),(1244,36876591447815424607707186),(1245,563003285842886688),(1246,3579064710501799034897),(1247,66196141802114401211973664),(1248,1040456873416532166),(1249,102266796490815),(1250,3529537925511141810234006117400608),(1251,36875595084923771172503583),(1252,4612095880082298912797),(1253,4612122919274195189789),(1254,4612122919274195181597),(1255,73450951463264434129682638),(1256,4612231017211802509404),(1257,117659421843502),(1258,120960977617075),(1259,4612217503662865891387),(1260,120960977658043),(1261,56826413414915290053197854),(1262,4243174525351855054870),(1263,544997684231815238),(1264,109962371203209),(1265,134156727763127),(1266,118761685926067),(1267,4353949547791886106646),(1268,4612217503662866128958),(1269,119309226336310),(1270,87421510402081),(1271,792729752825225275),(1272,8117414171977224265882),(1273,4612217503663067455550),(1274,4353683833214512390166),(1275,4353868498943659786262),(1276,1053962723153674399),(1277,8486475169637500305608),(1278,8486331036855090659496),(1279,101167351947414),(1280,3578947591070816616470),(1281,8486331036855292018862),(1282,64987511112390551941013536),(1283,508950193568473105),(1284,35667112144808293027143702),(1285,8486466111304243068990),(1286,37783101264018667076845585),(1287,7489887057315329925199),(1288,3468402267055859392541),(1289,133603280773274),(1290,36876591452328370083913778),(1291,98417029406874),(1292,98417029406873),(1293,34156102417216049057505294),(1294,4501442453732627988506),(1295,4501501001627026833463),(1296,3357573150837261385745),(1297,133605831123122),(1298,4353823445353052389407),(1299,531483586009358398),(1300,37783396506510983275405337),(1301,1022385842474016842),(1302,810742502202261534),(1303,133602609111123),(1304,4501550550019490693175),(1305,133603012305055),(1306,3210012722241076453390),(1307,6678442016945235722380),(1308,544759810328046210047707144214),(1309,36558212023970648495807031495010541593),(1310,133605092802710),(1311,1094501717474140319),(1312,4501523528421726470199),(1313,5829855740962542395422),(1314,544983389170819097),(1315,100616052662426),(1316,5571340082712265613338),(1317,129207784677578),(1318,1094503917571113162),(1319,1058470171944542412),(1320,4501537040870077489214),(1321,4612231017211802476632),(1322,3209981183849343959065),(1323,4243246591742388658238),(1324,4612231017211601076286),(1325,4501537040870748700734),(1326,4243246589543365197883),(1327,4612235521361185693756),(1328,87971601694743),(1329,1058432781501906974),(1330,36876591452328370553708631),(1331,391843406298734606),(1332,990895282853224588),(1333,810743601982406702),(1334,133605831098555),(1335,972895731106177177),(1336,8375371313497579864114),(1337,129205167038618),(1338,133603213525146),(1339,35893516906349038996672578884435828810),(1340,16443449524),(1341,12214255646),(1342,1094501717474140310),(1343,8634098642579275219111),(1344,8966176092744169717970),(1345,1094504467595583690),(1346,120960977617053),(1347,4169401061505166336032),(1348,222108463186019),(1349,127008761258150),(1350,73450914457170900581499034),(1351,5571340082712265613326),(1352,4612208489314705178653),(1353,4464621029226963197977),(1354,1094477526137757862),(1355,990912328639144093),(1356,4612122919273658318877),(1357,1026942225773822109),(1358,508960090381475872),(1359,1058448728716075162),(1360,601709892008019875145216278732),(1361,120960977658013),(1362,102816619479190),(1363,133605831172274),(1364,133605830893746),(1365,69823878784448976383066262),(1366,101167352135835),(1367,16376553698),(1368,73450729886136926427529384),(1369,129207784661199),(1370,1044962122311327951),(1371,8375353294700285845542),(1372,4612217505313006010430),(1373,1058466323519676623),(1374,8523422703179806228630),(1375,56825896815999337094086801),(1376,1103511116020621519),(1377,4612231017210728382493),(1378,4169401061505434361873),(1379,127008090284239),(1380,8412701696994047139994),(1381,932333094467453073),(1382,6309335972843594014818),(1383,111611974123661),(1384,4169401061505434386449),(1385,100616455323807),(1386,436899747228549145),(1387,8486322025807343861928),(1388,96218408689806),(1389,113812809629815),(1390,10671595673),(1391,102815008735374),(1392,102815008759950),(1393,63475320946320323218677814),(1394,123615100291544634567647238),(1395,436896997979717657),(1396,36574175444404033942659089),(1397,1094503914618085530),(1398,932341891634380945),(1399,936862535235526815),(1400,122407096840658888262115334),(1401,837769594638655542),(1402,1058459725644292241),(1403,102816485294234),(1404,819754100107386934),(1405,56221765636780341953028118),(1406,4169401061505165942801),(1407,128655075172406),(1408,34156213124710336490422286),(1409,113261912383542),(1410,4612185971318447603792),(1411,1058449279075868826),(1412,1094503917571219669),(1413,1035927981598785678),(1414,71032915207958055708082318),(1416,3579091739247462580241),(1417,1094478076094881962),(1418,8670987648019868377263),(1419,851280396406726710),(1420,553996086655254608),(1421,133605831172283),(1422,508960090381549647),(1423,544999332492337208),(1424,1040428282691272873),(1425,3984978655114472972330),(1426,4612167953619255418909),(1427,36876185524866912287842330),(1428,508960090113040416),(1429,3357586662186302021646),(1430,8523422699330979070151),(1431,32342344752912631104413710),(1432,8523413693231168807078),(1433,14362542169),(1434,486447590205251631),(1435,1094503917638443174),(1436,102816753819818),(1437,6161707950666083065870),(1438,118208171557006),(1439,113256207884305),(1440,116011094728858),(1441,47757182042732021411987485),(1442,119857237205085),(1443,87421577068602),(1445,837768498281513018),(1446,56219515161046939129290769),(1447,56219515188070186161209369),(1448,837755298839748666),(1449,4464621025928226742289),(1450,1053962723422486682),(1451,7600864798369817772176),(1452,118208238706845),(1453,1094501167718318230),(1454,15638143144),(1455,100067235856447),(1456,15638143161),(1457,1089950282781990928),(1458,100067235987519),(1459,963870387493060671),(1460,8043492053604476100638),(1461,846779545021571226),(1462,53199082463666751791022216),(1463,70727990181595180941410334),(1464,8412557568060398190735),(1465,35666890743346460969328665),(1466,6715425585332479049791),(1467,4353868498392762753046),(1468,56825859922511189674983568),(1469,103366643826845),(1470,102815075917966),(1471,4501415429385480650778),(1472,120410080772283),(1473,100066162245695),(1474,73145841694696159517589529),(1475,7933045794488340832286),(1476,4501537040869876023343),(1477,1053910488633172043),(1478,7896134288640320413774),(1479,1089954680358510679),(1480,115459191160925),(1481,86871619870750),(1482,109412682432649),(1483,534855083523247076908274466960),(1484,1094503917571309785),(1485,309520677302424757940565532719),(1486,927841585306673206),(1487,29319919392780835954499598),(1488,4612167936026263937053),(1489,37783433147766762685849629),(1490,65288783476248604570755208),(1491,7600878243190485016591),(1492,85770228736031),(1493,133605830852786),(1494,120410617364573),(1495,9039931520748315017358),(1496,8670996655768945770638),(1497,4612122915973982584861),(1498,927820696397815889),(1499,7600761199081552486428),(1500,4612122902229818802205),(1501,1026922432148373672),(1502,125356742205612),(1503,4612231017210392829981),(1504,101167352160415),(1505,436899747296051263),(1506,8486470661088325591190),(1507,8486470661088258285631),(1508,1035941172315086919),(1509,851281496925184150),(1510,100616052662429),(1511,133602945056927),(1512,1099011911687364691),(1513,5940288484333268197393),(1514,579425459663930110099156361358),(1515,7932924197848493506623),(1516,127008760987814),(1517,126452159619177),(1518,125356607897766),(1519,101167351988383),(1521,96218006151313),(1522,788217906391285776)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2573322,get4 s2573322 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2573322 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b5c37484630e09 0x7545de8a3308ee 0xc54193830b0376 0x51405285750ade) (w 0x2f5c07b85a506ca 0x11c10a80ab0286 0x6ee3b589ef033a 0xc2c0c48bbd1781)) (q (w 0x1f0c1af83ad03aa 0x3dc2bd81bb15de 0x854055814317ae 0x27bc0ce8197008e) (w 0x6ee1b281650ed6 0x11dc2b9856f0949 0x62c0528575178e 0x5143b589ef033a))) (q (q (w 0x6ec3e785a506ca 0xd7e0a28bb88377 0x1724252c7ad0bd5 0xd7c305816b02d2) (w 0x2942ba86390c92 0xb8c0dd864306ca 0x10c05581408377 0xe5c1d186630b96)) (q (w 0x15d42398471028a 0xa9c41b876b014a 0xd7e17081bb0ce2 0x57c1b2c0ed148d) (w 0x1134221860d0cce 0x20dc334835f0b4b 0xb843b581bb054e 0x6ee17081bb0cee)))) (q (q (q (w 0x1e72170c1db09ad 0x172c021835f82ca 0x19a41cb83a30cc6 0xbd417c8bde8cc7) (w 0x6ec3b582a7106e 0x17641cd86c28f9f 0x241614b8280906f 0xa0a4f7c3b316fd)) (q (w 0x2a42524b0f847a 0x8ac2e480a50aea 0x1dac17181bb0f9e 0x28b414b8968894b) (w 0x6ec3e782270446 0x128a5a4c76b05c6 0x129431a83ed17a2 0x62c0ce863f0976))) (q (q (w 0x8fc14282830126 0x2942ba85730ade 0x89c1118a2d052e 0x191c3b581bb0f9e) (w 0x14fa5bfc2e30c72 0x18d41f684a30a06 0x67431f84bb094a 0x15d42b9856f0316)) (q (w 0x191c3e7876b014a 0xa5c587809305c6 0x89c3b58223145a 0x19143e781bb0c72) (w 0x18fa252cb4905c6 0x14640ce85038ece 0x129411f8b7f0506 0x28b414b80a50c8e))))) (q (q (q (q (w 0x6ec3e782270446 0x139a252c76b05c6 0x6223f9c4d70fe6 0x622587c223044e) (w 0x2cc425b4b498e32 0x209c05589fe9663 0x254c36b49ff8156 0x5025bfc7050dd2)) (q (w 0xbd417c8289041e 0x12943e781bb0ed6 0x1b8c28d86e69773 0x12940558bb89783) (w 0x2eec1f444a58ed6 0x67411182270e26 0x12943e781bb0ed6 0x2c3c14b89fe9773))) (q (q (w 0x6ec3e784a50e26 0x2f4c3814bd18ed6 0x1b3411585e1027e 0x12940dd87cf17a2) (w 0x62411e890497a7 0x1dac5e9820f0156 0x1f3c38982270446 0x118a482c4a50376)) (q (w 0x1b843798731062e 0x15bc5e380f71466 0x1b345dc8721014a 0x2414587829717a2) (w 0x6ec3e784a50e26 0xb8c25286430ed6 0xb441678188814b 0x60c0ee88588377)))) (q (q (q (w 0x118e054828485c7 0x121a252c2491551 0x2a543b5cbab0336 0x1d1c21b47cf8492) (w 0x2ac40d78a94920b 0x2ac62498bbc835f 0x1c6438b851b0e39 0x24d25dcc1890e3b)) (q (w 0x124c0c449358976 0x2f4611d8188978f 0x2f4e2f1839b0d9d 0x2f5e39a851b0e61) (w 0x2f8631284470de9 0x1ed62b785690f69 0x2f9e30582e70c1d 0x15d42e48b9312ad))) (q (q (w 0x5a40b58b83028a 0x2fa64e1856711f6 0x1a040798b41152d 0x15d423a843d0886) (w 0xe8c1648567028a 0x23ec0b58b830b9a 0x2d064e1856717ce 0x2fae5678073023d)) (q (w 0x2f9c5a082e717d1 0x18dc17386809683 0x2fb622688fa97d3 0x146c3474b419682) (w 0x22543224bef8d1a 0x2fbe5f782e717e3 0x270a5f9c1d90b15 0xb2428c8bef12ea)))))) (q (q (q (q (q (w 0x25d65a085690ab6 0x2d0632082e70d11 0xb244ba84df17e6 0x25d65c188691386) (w 0x162c5f7c2f10acd 0x22745c14bf59386 0x2a725fbcb4112ea 0x7645fb4bf9889a)) (q (w 0x2fde43489c317ea 0x17342f783a30f79 0x11345f3816b02d2 0x159c0a2857517ee) (w 0x1ef647d89c31706 0x3cc21c8beb0585 0xb4c47d844317d2 0x270c4348bf503a6))) (q (q (w 0x2fb45f34be9887a 0x25d45c1889d17d2 0x270c5fa81d91682 0x22725f4c05110d2) (w 0x5ac47d8be7089a 0x2e0c2b38be90b92 0x2fd40ec8b4112ea 0x1ef417388691386)) (q (w 0x23ee2ba8ac48f7b 0x18bc40b885d0f79 0x2f424bac5eb014a 0x2eca562c22d045e) (w 0xa1405786350816 0x182c51681550536 0x91c16982cf05a2 0x2d06052862f0f7a)))) (q (q (q (w 0x191c5c2841510c1 0x1dc3de8285051a 0x25d431c82c300fe 0x29431787bd048e) (w 0x19244ba86391682 0xffc198891690c3 0x1dc145497587f6 0x224c2574b41833a)) (q (w 0x2e0e3de86489127 0xb1a5c2c1551765 0x7d426b4bb380ee 0x8842e44be98fe6) (w 0x274622389d097d7 0xa125f6c2470585 0xebc5d64bf5815e 0xa240cd8bd0975b))) (q (q (w 0x148431b4bf7850a 0x5545d589bb09a6 0x201c3bf85eb0c8a 0x7742268bf50142) (w 0x182c16486470c72 0xa140cb864905a6 0xb441678a2d0536 0x109c517855e97f7)) (q (w 0x28b414d8aac945f 0x2fec16382d1059e 0xb3c516829b0506 0x2c843154bfb85a2) (w 0x201c3234bfd8c7e 0x191431c844d17ff 0x182c1648bfb0492 0x2ff25fdc64905a6))))) (q (q (q (q (w 0x20e427584ef0f46 0x2c825fec2ef0c86 0x13ac31f4c01844e 0x28b41538bfc9807) (w 0x18ca5fec2d1059e 0x247431b4c05862e 0x15dc2a4854b0c82 0x218440386450a76)) (q (w 0x1134323862d0c7e 0xb2432482d30c16 0x18dc3f38b92923b 0xe5c2bb854b1632) (w 0x14ec323891d0c66 0x2fec31688610c7e 0x192431c844d026a 0x190c5fe82d30c16))) (q (q (w 0x191419986408fcf 0x301e2a38549123b 0x2dbe226833316dd 0x301c5b78a410c89) (w 0x18e45fe86430fce 0x182c1648861026a 0x2fec316864905a6 0x29060ec8c008fcf)) (q (w 0x2ce659c81b7178d 0x12bc0df813717ed 0x159c2f84b6f8336 0xb244034bfb814a) (w 0x13bc276882e97fb 0x30262fe8188905f 0x2eaa605c70f0311 0x303e14d8c0d978e)))) (q (q (q (w 0x19f2608c6c70311 0xaca609c6c90322 0x13d438f4c15814a 0x29432f4c1789f2) (w 0x37430c4c19816a 0x3076052856c9837 0x307e36183450dd1 0x308605282e50cf1)) (q (w 0x306a43ac55310e9 0xd142dd4c1b81ce 0x26420589529847 0x309e01a86ce984b) (w 0x30a62a9854f0d45 0x30ae04e80950bed 0x30b611b853704e5 0x30be0ab81550b89))) (q (q (w 0x30c605285371199 0x182a466c0a51199 0x1842619c0e101ce 0x25c33f4c3581be) (w 0x1762615cc2b0bde 0x8120a6c14d029e 0x1bf40c44c37814a 0x30ee01a83809873)) (q (w 0x30da61ec70b0311 0xc45cf4c378062 0x72c61b4b9f81ce 0xefc4684c3789ea) (w 0x30fe03c851291a3 0x275a620c46d0709 0x29415849d7814a 0x31162a687089887))))))) (q (q (q (q (q (q (w 0x303c623c1d70f29 0x1f22624c2eb052e 0x64425a4c4b87ae 0x14841e28a8c989b) (w 0x1c14380824d01f6 0x152c2a385490dd2 0x2a36622869b0e12 0xabc1588019039d)) (q (w 0x10bc1424019814a 0x1e421742b18496 0x31161b884e6885f 0x213a627c03f0d85) (w 0x1492427c4fb007e 0x842294c5187ae 0x1c12629c11b022e 0x218262ac7091082))) (q (q (w 0x2942bb4c5785d2 0x316e09a857698b3 0x317627d84f50d95 0x84a62fc4df1669) (w 0x1a52630c2c104f2 0x144a631c0a50ace 0x2044f24c658492 0xc5c27b838293cb)) (q (w 0x31a62ac842898cf 0x21e2c280870171 0x39c2c2c0310255 0x31b6014846698d7) (w 0x280e5548a031755 0x71426284db0dbd 0x80a262c34308f6 0x6440ff8b6709f2)))) (q (q (q (w 0x23e45d54c6f8cfe 0x8742c18251051e 0x193c36c8c6f043e 0x14ec0c881ff16ce) (w 0x280a47cc6e50cfe 0x153437186970492 0x269a501c6e70a8e 0x15343718697130e)) (q (w 0x147c0bd49878a8e 0x2fcc34b417b8a36 0x31be1268baa934f 0x15344c386e30d2e) (w 0x168a4c3c6e70a8e 0x126c50545a38892 0x31c609a86e109d6 0x1afc0e880170b69))) (q (q (w 0x136c3f9834f03c6 0x280c47c81c5098a 0x16e42c989870cca 0x153437184830daa) (w 0x1b9c63885470a96 0x1b7c24d847b0dae 0x7e42c544c58dc2 0x23e60ec84d70fe6)) (q (w 0x31c628c899f1781 0x1d9c146885d1665 0x12ec24d87b10a82 0xd9430b4c738dca) (w 0xd96221844d0daa 0x23e45b38c7118e5 0x131405286970dca 0x131623d86df0dc2))))) (q (q (q (q (w 0x31ce3c9807b12c9 0x2ae263ac1ed03bd 0x31e63738c77826a 0x1b84262849b0f62) (w 0x1ef40b1856698f7 0x15043e88c711666 0x29434b849b0f62 0x1b8437386e50976)) (q (w 0x1ef447b85668fa3 0x1a5c1468c730cfe 0x31ec3e886e7014a 0x11ec262847d0dc6) (w 0x5e00b81d0898b 0x16a20e8c4eb18b5 0x1fca224c44b0892 0xabc3e8c1e3038a))) (q (q (w 0x4dc47640198032 0x81a47bc19d026f 0xa0a00bc203002e 0x12946394c7b9552) (w 0x26de20989b698e7 0x20222d1c44b0b45 0x31cc3714c7d847e 0x31fe37287bf0a56)) (q (w 0x11ec0ce824b18f5 0x2dba63dc4c50dba 0x32060ce8bd902fa 0x80c10280050329) (w 0x3bc12082c2832b 0x17540a886349907 0x2f62642c045008e 0x30aa0dac4af036a)))) (q (q (q (w 0x2aa431a826901a6 0x2e640a085111756 0x9c437180930466 0x67433f88cd04ea) (w 0x51464281b50316 0x131436e847b0db6 0x199427486df0dae 0x15dc27686bf09de)) (q (w 0x1b8409a86e70a9a 0x242c23386d49733 0x11c1c386351496 0x1b7425b81b50052) (w 0x2bc2643c47b098a 0x110c31a84270136 0xf1403f86d5104e 0x24c1198517075e))) (q (q (w 0x233413a82710dc6 0x321c0c5819d0cfe 0x1b5c32786af1732 0x13a423f85b70dbe) (w 0x13bc33284ed0d7e 0x4d4373854d0aee 0x11ec26286dd0dc2 0x1b8c1338aae919b)) (q (w 0x64105823705f6 0x78c16587f31012 0x19fc148828f0b06 0x32140da8199033a) (w 0x1b5c32786d9028a 0x1b7c373854d0dca 0x164c23d86dd0cca 0xa34262847f0b72)))))) (q (q (q (q (q (w 0xbec0b4894e95e3 0x2abc28b8267078a 0x8cc11b82b30dc6 0x202400c81c50416) (w 0x17dc0f182cb0fe6 0xa4414782930b06 0x321c0cc819d0cfe 0x164c466828d15e2)) (q (w 0x11fc33286bf0b72 0x13a427784ed0dbe 0x11ec32786d90aee 0x1b8409a84c50dba) (w 0x66373854d0dca 0x78e148828f0b05 0x31ba147c5a30ab5 0x131436e8bd902fe))) (q (q (w 0x5e411c429188f6 0xa440c5801704e2 0x151c3718c730cfe 0x164c37381350aee) (w 0x131423f85b90b2e 0x1b7c47c866509de 0x1b8423d80190d2e 0x5e663c86e0802f)) (q (w 0x62c0f187d10405 0x1b8c63982910cfe 0x193c36c85770a8e 0x5c37286e7026a) (w 0x13bc262847f0b72 0x5e436f88f90cca 0x1b8423d80190d2e 0x7140ca8664802f)))) (q (q (q (w 0x5f40d387f318f6 0x15ac36e847b17b2 0x163c37185310f7e 0x5c29584810b72) (w 0x2eaa0bcc4c50dca 0xace0c182918496 0x199410181c50fe6 0x11ec0bc818b033a)) (q (w 0x1efc2b584c50dba 0x1b9400b852b0dc6 0x19940e5819482f3 0x6fc3e78c7b0d2e) (w 0x12bc5ec817f034e 0x1efc2b586dd08f6 0x16e42c786e30a62 0x1b9400b852b0902))) (q (q (w 0xef20cac6df098a 0x1a5c4cf896510b2 0x199410181c50396 0x11ec0ca818b033a) (w 0x1efc2b584c50dba 0x1b9400b852b0dc6 0x1a5a00bc1790dbe 0x1b7c33288f90032)) (q (w 0x11ec2b584e909de 0x62c44941798dc2 0x9445d5823304e2 0x87c10e858302f6) (w 0x16e463986650cfe 0x1b7c23f86e311f2 0x642a485470d2e 0x11ec32786d90aee))))) (q (q (q (q (w 0x1b9c09a84c50dba 0x5e400b86e50dc2 0x160c128829082f7 0x16e4332821f043a) (w 0x14ac371848118f6 0x11ec32786d90f7e 0x5c37286e1098a 0x19fc10e81e2832b)) (q (w 0x23e463985b90cca 0x1a5c36f847f0dc6 0x640bd85490a8e 0x193c36c81950aee) (w 0x1b9c09a84c508f6 0x5e400b86e50dc2 0x168c209853e802f 0x202414b8bf68033))) (q (q (w 0x135c0eb8b6f0156 0x131436e847b0db6 0x315c5b380a50d2e 0xa3a0bcc0170cca) (w 0xd942ad417b897a 0x156a0cac5d502ca 0x15a436c86af0032 0x11fc2db86e70ade)) (q (w 0x1b5c0bc84dd098a 0x23e45b386e518e2 0x5c05286970dbe 0x1b64357817b08f6) (w 0x11fc2db86e70ad2 0x1b5c0bc84dd098a 0x23e45b386e518e2 0x5c05286970dbe)))) (q (q (q (w 0x2d4c2ea401988f6 0x58c0b281798bee 0x1a5c2ba87bd0ace 0x205c42e417b814a) (w 0x6520d3c0a50d2e 0x315c0d385f716a6 0x5ec6408c710cca 0x131436e847b0db6)) (q (w 0x29434b85750ad2 0x6426f86e5002e 0x5e37086d70dce 0x6745ec81bf026d) (w 0x2f042ae40198fb6 0x5ee5c48664826f 0x21fa0cac077153d 0x1b9c2a686e31782))) (q (q (w 0x14ac24286e283c7 0x23a210ec6e50f62 0x23dc332421f878a 0x94627584ef0dba) (w 0x4fa147c1e30cfd 0x11419142918082 0xd9610b8a8b096e 0x113436a896d0c2d)) (q (w 0x11d41dec43d0886 0x12f658d86d488ff 0x78a262c4e913ad 0x137637281e3802e) (w 0x253c073886d0c69 0xd0c36a8c6901b6 0x4d457a8a4d149e 0xef636b86e7077a)))))))) (q (q (q (q (q (q (q (w 0x15341de8a510d7d 0x19fc26e86d70dce 0x131436f43bd8032 0xef63738135077a) (w 0x152426ec4df1599 0x6ec36f858b09d2 0x6641de869711f2 0x1b9c00b86db06ca)) (q (w 0x15244c386de86cb 0x1e7431a43bd8dce 0x15760a28c8502a2 0x1afc2ae847f03c5) (w 0x1b94373813509da 0x17541d180190cfe 0xef40e886dd06ca 0xef409a85770dae))) (q (q (w 0x296c36f88f90d2e 0x1b7a0f1c3bd026a 0x2f641058be914b6 0x74436e81e3044e) (w 0x162a0f1c135077a 0xd960ec8a410376 0x84c0ea8bdd051d 0x1a5c37280170db6)) (q (w 0xef40ce828e877b 0x1a5c24286e5002e 0xef60f186db06ca 0xef423fcab90dbd) (w 0xa3a1dec6e7026a 0xbd4372801704a2 0x15dc17789a7090a 0x4d424286e30a8e)))) (q (q (q (w 0x11fc1de81e30dce 0x2022128c6e7026a 0x89c11182c10486 0x128c0c5821305de) (w 0x12ec4eb869703b2 0x1b74243848909d6 0x4d400b81e304a2 0x84a0f1c6e50dce)) (q (w 0x94626f8017159a 0x89c1118c7d0505 0x87436f825105ea 0x14ac0ce80190dc6) (w 0x15ac2b187bf0f62 0x78e37286e703c6 0x5ea128c5810891 0x2cc20bdc13503c6))) (q (q (w 0x152c25e428f890a 0x151c3718697090a 0xef6373817b0a9a 0x5ec50189330cfd) (w 0x78c33284ef002e 0x11fe37286dd0976 0x19fc1248c491529 0x1a5c251818b0322)) (q (w 0x11fc244817b0a9a 0x5c1de86dd0976 0x199427786e50dce 0x113430b417b83c6) (w 0xb2416983bd913a 0x31e40bd86de88ff 0x12f60ed87f282f7 0x1b8c3df81e30566))))) (q (q (q (q (w 0x87463f86e50a56 0x11fc3ca421d82f6 0x317c2648697038a 0x137c27786d7002e) (w 0x1b8c10e86df0dce 0x5ec2b187bf0a56 0x5ee37281e30cca 0x1b820f1c0fb14e9)) (q (w 0xbc42c5417b82f6 0x2a7c03b8792843b 0x1222159c2491892 0x8742b382b306ca) (w 0x1e4a10ec1d911f2 0xace1248c490156 0xb4c075815f16d5 0x2a4423fc61706cb))) (q (q (w 0x2d9c62b82b31782 0x1a5c36d821d0cca 0x1b9436b817b014a 0x159c0af83bc843b) (w 0x1b5c05286970f7a 0xb4453f82128567 0x21643ca8bab05de 0x15a400b8acd0492)) (q (w 0x137c05286970ae6 0x1b8410e86df0566 0x137c2b4813702f6 0x1b84372821d0dbe) (w 0x2e1423f413782f6 0x315c0d385f70efe 0x1b7c15981370cca 0x1b5c37086e5043a)))) (q (q (q (w 0x4de0bd80a50d2e 0x1b5c37081790dc9 0x1ef42b3816502c6 0x5ec05286970aea) (w 0x2ef455641798dce 0x1b6c16082c303a6 0xb240bd80a50d2e 0x69e0bc86e7026e)) (q (w 0x9243718bc10a0d 0x1b940d3821d8466 0x1a5c2b78569002e 0x69e0bc817b014a) (w 0xb24052879f0d2d 0x199462b86e7026e 0x1b9410e817b034e 0x15a42b7869702f2))) (q (q (w 0x5e00b817b014a 0x15e209bc0a5138d 0x13ac4eb417981c6 0x87606e8616834f) (w 0x4ea159c43d0abd 0x294452413b813e 0x26e04d8578877b 0x153423fc0a51745)) (q (w 0x15760f981168993 0x21d22c1c4eb0db9 0x23541c5458f814a 0x11ec59a45938e92) (w 0xabe05282ae8b2f 0x3742c745b7846e 0x193e2a68c148bef 0x7240c7818d111d)))))) (q (q (q (q (q (w 0x13bc4eb418d838e 0x71e01f8208831f 0x72601d80370afd 0x28ba332cc2b0c69) (w 0x1b6e2a6844301ce 0x1b6a3a4c52b13ad 0x153405280e70fee 0x7a40fa84d88db7)) (q (w 0x1dfe0528a5c83eb 0x1b8a3cfc7a70251 0x2943ba47a78a56 0x1afc01f84668fa3) (w 0x1f6e0cb83e88d7f 0x62c3fbc0930511 0x342104c209025a 0x29463548598676))) (q (q (w 0x189428d862890eb 0x1ecc429871e90ff 0x1cac27986ce8f67 0x15242a586f0911f) (w 0x22962a386f49127 0x233629785350e6d 0x1bda11cc5950471 0x1bda2cac73b0886)) (q (w 0x1a0246ac73b1376 0x2194239494f9376 0x1a3c2d3864692cb 0x267e27a8a56930f) (w 0x150a4d3c54b145d 0xc041f849c790fe 0x5d411c4a0385fa 0x190c1998c028473)))) (q (q (q (w 0xe8c39a4a2f9072 0x110c2a5855e949b 0x22962a588a48abf 0x29762a485470e55) (w 0x20f2578c5a70d21 0x289241ec83f0666 0x2694374483f8a7a 0x2cd627486f2944b)) (q (w 0x1b325b3c02914cd 0x19125b7c4f309d2 0x2e663218a2f09fa 0x17825d1c341001d) (w 0x2cfe59f85d3072e 0x1ef45c182e70d21 0x1be42a887389707 0x13e436448a5914a))) (q (q (w 0x26a437b4bbd89f6 0x10243994bdd8c4e 0x300e23a84730746 0x1c0247dc44d11f5) (w 0x15243484c6b8a92 0x31c64ab86f298df 0x31e629e85390d0d 0x110c63dc3990d81)) (q (w 0x85263ec47308ee 0x2e9c3164c7f844a 0x30ac04c85ea974f 0x253c3484c8187c6) (w 0x321604b8876929f 0x23121f3c3e7084d 0xf9c09448c589f2 0x213438b43e788e6))))) (q (q (q (q (w 0x322638b8188990f 0x1c02645ca870c85 0x13bc3664c8d944e 0x289c3204c8f89f6) (w 0x179c22185d69923 0x2da65b486489927 0x325631180df0de5 0xf4a59dcb3b0511)) (q (w 0x15641f34c978a56 0xc5c4984c9981ce 0x326e3ac86e89263 0x2cee09680931675) (w 0x32762b585651429 0xfa264fc54d0df1 0x14c43134ca18336 0x2743404ca38c1e))) (q (q (w 0x240314ca58daa 0x6843fb8128994f 0x1d34242885e8fef 0x32ae4dd86909953) (w 0x32b639a854d0d49 0x46a657c0e70cf1 0x23c08c4cb187b6 0x156464f4cb3889e)) (q (w 0x1cec2218c98993f 0x22bc3964c998dee 0x32d629586ce915f 0x32de14c823f08c5) (w 0x33a65cc4ab090d 0x1e40674cbb8012 0x32fe03980d2997b 0x1b92660ca590c89)))) (q (q (q (w 0x298a3d3c8cd0f4e 0x1cba466c53b0a6e 0x224e44986f90aaa 0x298e1ea83dd01a1) (w 0x330e39485550de5 0x1bca662c2430585 0x19fa663c7350a96 0x19fe63c86dd0a76)) (q (w 0x1bc263cc4451539 0x2692664c72f0886 0x162414a49a58296 0x332e27c89988b13) (w 0x333629b85330d0d 0x1caa667c14b0c21 0x30a661486a70aae 0x27da2a7c54f0e5d))) (q (q (w 0x1a02668c3170812 0x171a669c6f70a62 0x1bda66ac14b02a2 0x2f6266bc72d0aaa) (w 0x2fac3214cd9833e 0x189c59286f697d7 0x336e354872d0e76 0x173a66ec54d0d45)) (q (w 0x15243554cdf82a2 0x2ea43244ce18aae 0x1a940e5872899c7 0x1a44298873a99cb) (w 0x19042a4864899cf 0x176401a80fe99d3 0x25342e44ceb8d86 0xfc317494d99aa))))))) (q (q (q (q (q (q (w 0x3fc3174cd58d2a 0x159c6108c1899db 0x1912677c86902c6 0x327c3f44cf18aa6) (w 0x327e24b81888fd3 0x18da466c8cd0c59 0x2032679c62f0ab2 0x1ce267acb4b0a9a)) (q (w 0x1a9a67bc5530a9a 0x33e667b86ab0a8e 0x1bba67dc1510bb5 0x52430d4cfd8a96) (w 0x81e01f820699ff 0x324a10ec21d0d2d 0x21d25cfc5bb173e 0x1564353487582a2))) (q (q (w 0x154c37a4d018aa2 0x17c2680cd010d32 0x1cca681c5f90ab2 0x341e3458d058a62) (w 0x34262f7853b0bfd 0x342e34085590cf1 0x14bc30b89a90da9 0x52c2f449a997ba)) (q (w 0x5543054bdd829e 0x622686cbdd0bd6 0x227c0944d0f8e26 0x344e01f846a9a23) (w 0x1b4268ac7a70aed 0x2c9a68bc5f5082a 0x39c3544b278aaa 0x1bb40c44d198dee)))) (q (q (q (w 0x347620a86a89a37 0xe642f284150b89 0x347e23984751a2e 0x171a2edc5db0311) (w 0x30be61785e902b2 0x2a0e40f81ef1505 0xf8c2978c99101d 0x182420a873a9a43)) (q (w 0x347668e85f09a47 0x1fec692c44d0c4d 0x1b4a693c3e30a5e 0x2ed2694c615089a) (w 0x34ae23b84730886 0x34b639a844d0c45 0x34be68f84431a45 0x34c6304840b0dcd))) (q (q (w 0x1cea699c22d1a1d 0x34bc6954d259a4a 0x17542c286349a57 0x345c1cb87548b0b) (w 0x17aa697c47308ea 0x171269ac15102b2 0x34de69a85c9029e 0x1b5269cc40b0bfd)) (q (w 0x185a69dc6f70a5e 0x1b7a69ec6270a5e 0x336c2978617164a 0x203e69d87fb101e) (w 0x185213cc27917b1 0x203a592c5f502aa 0x188a407c7b1105a 0x21266dc60302aa))))) (q (q (q (q (w 0xec1284d3b81ba 0x1b34096839f006e 0x25c356864d0d8a 0x190a128cc570c66) (w 0x9441cb8c57190a 0x8b417d425188ee 0x3222642c16b0d8b 0x25b43d34d3f85b2)) (q (w 0x349e21e8d2707c6 0x337251cca390251 0x28ec3054cdd99c2 0x349c21e8c571336) (w 0xd3c455499b889a 0x350604b879a9157 0x191a6a1c90910bd 0x350c6a0864514b2))) (q (q (w 0x7fc1c88d271336 0x11dc128843d18ae 0x11dc1c88d4084a3 0xf8c40889d69337) (w 0x351627786429a87 0x9440a7862f1a86 0x19026a1c47304a3 0xa0c199818b121a)) (q (w 0x315c0ff823f13fa 0x156c27f853e921b 0x191c5cc89d689ff 0x53c317854d1022) (w 0x9461f182511a86 0x25c0a788770da5 0x11dc1c8879a9733 0x2e640a7899a8f37)))) (q (q (q (w 0x315c12886490ff2 0xb6c16c8d1a84a3 0x53c1288d208ff3 0x25fc360425198ae) (w 0x102c128499b8d2a 0x110c6388c9284a3 0x53c693847298e3 0x1d741f34d218816)) (q (w 0x1bdc4d4844305a6 0x1e9c3fd82491a42 0x25c1f1814f18ae 0x946128852f0ac6) (w 0x34421f3c8771335 0x28ea3fdcc5710ee 0x102c0a78473087a 0x28ee43b86c09353))) (q (q (w 0x34461288c571351 0x311a690c48518e5 0x26ec51d4d2785a2 0x25c205814f1732) (w 0x53c62b8d110f36 0x94612880970816 0x153e52e854f0e71 0x1bbc51dc9bb0e4d)) (q (w 0x1bcc4ee873094bb 0x337666e872e9733 0x32842444d1199c2 0x1f1c13f88ba9a87) (w 0x21342428bd91502 0x92c5fa427f877e 0xc241eb89fa9a8f 0x315c6a3817a9a93)))))) (q (q (q (q (q (w 0x35243e44d4b84a2 0x144c13d890e9a93 0x35361df8d499a92 0x1f2418683db12dd) (w 0xefc6a6827f13c6 0x94462b8d4b02f6 0x352e128801692df 0x32826a6c0af121d)) (q (w 0x352c1df8d4d0536 0x88407f496f92de 0x36c3fb40ff8062 0x278c56087c88fef) (w 0xd3c488827f0fee 0x1e445d47f7877e 0x1f1e24389610f8e 0x1fde1df87f70afa))) (q (q (w 0x1f1c1588ac10a51 0x1fdc0bf829b0afa 0x7fc4b78017077e 0x15f6128814f18ae) (w 0x1afe36a86bf0d2d 0x2d2a36ac4431539 0x1f1e68d880d132e 0x1f1a3fbc8651a5d)) (q (w 0x346c6088c0b068a 0x1be44d88c7c8f8f 0x25be68f8d2b1926 0x110c4cbc0e71439) (w 0x346c4068b4b13c7 0xb643e34a1d8fd2 0x213c10d82fb05b6 0x62c4b7816b1336)))) (q (q (q (w 0x1f1e14282830126 0x15f412883c30d7d 0x1f1c3fb484f829e 0x32123e3c517090a) (w 0x12ac1ff499b85b6 0x25ba608c2891583 0x6243fbc7f71336 0x21343e3823f18fb)) (q (w 0x1f241eb83c88f8f 0x213c3e3824b0a26 0x9442be86bf0166 0x1fdc50e47c7829e) (w 0x31f23fbc14f0166 0x8fc3fb83af109a 0x15f405981ff13fa 0x35223fbc7c7029e))) (q (q (w 0x1afc3e387f7109e 0x1afe0a782510afa 0xf9e62b809307cd 0x1e223e3c3d70a29) (w 0x53c35f829b07ce 0x53c4bf43e78afa 0x324c6388a4c8afb 0x1be235fc47708e6)) (q (w 0x17923c4c6ab01ce 0x10544d88755141a 0x5a3fbc0b31a46 0xff2427c251015e) (w 0x211428689fd9382 0x143624d89950642 0x1aa235fc7f70d7d 0xff250ec6a10a5a))))) (q (q (q (q (w 0x25ee008897b067e 0x29361dc84850ee1 0xee45268a7d090d 0x7fc0bd80af0496) (w 0xf9e1f3825118ae 0x15b435584430d31 0x5ea526c7e91992 0xc3420f4a7d815e)) (q (w 0x5fc3b5854498e3 0x1dae14b8c0e8a8b 0x349c3b58bf502f5 0x12ac51e4c0f8492) (w 0x121c4a2c0af128a 0x303c171817b1756 0x7fc1f38a3d8492 0x1c8a1f3c25118ae))) (q (q (w 0x1cda607c52b0a5a 0x14cc2624c7d8a66 0x1cec2648626990b 0x119c3794d1b8d52) (w 0x324c1d180310d4a 0x1d9a649c47308ee 0x2ccc37086dd1782 0x296439846dd8dca)) (q (w 0x29643694bc18e6a 0x21144fe4d278d9e 0x3fc39949fd8642 0x352635485e50e5a) (w 0x1cba6a5cc0f0aed 0x32a6a6c6ab0396 0x126c19088451382 0x1cb464287328197)))) (q (q (q (w 0x1aa439d87370e4a 0x353e0a78b28990b 0x1d844af89e30ded 0xc841d783fd079a) (w 0x2cc6a786d1132a 0x345c01f8b009a9f 0x10041fe83150642 0x1cec3998cf71a9e)) (q (w 0x1aa580c0b30d52 0x33de17b82f512f6 0x266c0328c4505c1 0xffc5c8897902d6) (w 0xa14040807d1822 0x11dc1c88b3f19ee 0x2cc0ff804f08e6 0x213c5808415029e))) (q (q (w 0x315c12883e702f6 0xbac08d89649823 0x20403a828505ee 0x257c24e8453135a) (w 0xc841fe83cd0ec2 0x2c0420a8c11132a 0x5ec1f3814f0166 0x1276427825118ae)) (q (w 0x1d844af89e30de5 0xc841d783fd079a 0x323c39a86a5132a 0x2cc24e856509de) (w 0x213c1288c5702f6 0x46c177806a893b 0xffc5c8897902d6 0xa14040807d00e6))))))))) (q (q (q (q (q (q (q (q (w 0x10f41c88b3f19ee 0x2cc027847308ee 0x315c0bd884f029e 0x27f24f1c1ff04a2) (w 0x22bc0e349fd8936 0x27f44f184151a2e 0x122c42f8bd90316 0xf9c05981ff093a)) (q (w 0x213c1288c5702f6 0x1ccc54386d0838f 0xa24175811a893b 0x1dc40d0807d00e6) (w 0x10f4649886502d6 0x1dc24f1c1ff08e6 0x10f44f1897713aa 0x71c427814f08e6))) (q (q (w 0x25dc1fd49d583fe 0x213c0e389d50802 0x94462b81ff02f6 0x5ac164811a838f) (w 0x2e443f986bf149a 0x1cc4bb81db086e 0x2bc142823300fa 0x315c0bd8473087a)) (q (w 0x350c0be8251029e 0xf9c0e3829b1942 0x12f464246bf83fe 0x350c65086bf082a) (w 0x7fc0e3817d0536 0x31f439241c787ce 0x349c36846bf981e 0x12b624a84ac909f)))) (q (q (q (w 0x2a1c4bbcbc10e65 0xf9c62b8c8f109e 0x134c2c549d5829e 0x216c3b082eb0712) (w 0x26541fe848b079a 0x29f40bd832113fa 0x9440598c5713aa 0x1d9a4eac1c707ce)) (q (w 0x17943b685e116c6 0x293635f857693c7 0x2f445dc87670e15 0x2a1e11d8d0f1692) (w 0x1dc605782470ee1 0x315c0ff89d502f6 0x25da0bdc1c704a2 0x1cca0e3c84f072e))) (q (q (w 0x1b42427c7310a56 0x5ac17d4977996a 0x2bc42d49d585a6 0x21dc04987729603) (w 0x1ccc68b803f072e 0x2cc62b8c8f1666 0x5ec20a8401029e 0x2f0619083fc8ee7)) (q (w 0x315c3b98b3314fa 0x9440bd84010166 0x1cdc35f884084a3 0x7fc128874d1a46) (w 0x10541f380b318ae 0xcc420f417b82f6 0x1a82128c3fb07fe 0x1a621f3c6a9169e))))) (q (q (q (q (w 0x5ac08d477396a2 0x2d3e164856c94fb 0x2d460bd8c8b0c65 0x28b417d821b1219) (w 0x8cc5a7490d89a2 0x2434117854505f6 0x153462b83330c82 0x24364cd84fb0c92)) (q (w 0x18fa5a7c52d14a1 0x190c3238b4f121a 0x315c324862f0a9a 0x9e4554490d82f6) (w 0x243414d859704f3 0x18fc199864109be 0x15343218647169e 0x5ec62b86490c5e))) (q (q (w 0x34d42e486471982 0x315c5a881451a1a 0x18cc27d86490166 0x1054323459782f6) (w 0x18fa2cbc17b0b2e 0x2bc4fe490d9332 0x19244088c5f08f6 0x15dc19986410c86)) (q (w 0x13bc324854d18ae 0x13fc2384b4f8c86 0x315c5a78cc096a3 0x190c27786470c92) (w 0x24340bd862f0b2e 0x1534323864309de 0x5ec3178c570c92 0x1f9c55682c28b2f)))) (q (q (q (w 0x13bc52c490d8492 0x315c3218647155b 0x165c4868645169f 0x1902607c17b0c92) (w 0x34843ca847b09ba 0x13bc52c8645094a 0x28b41688c570c86 0x191c2cb829b052e)) (q (w 0x5ec3248c07181e 0x311c24384a489bb 0x13e452c86451823 0x191c16884dd0c7e) (w 0x303c14b829b145a 0x165c0bd8c570c92 0x302416c8d0c82f7 0x165e0e588fe89bb))) (q (q (w 0x132247fc4850979 0x2eac2f48c0f8466 0x171447f81831336 0x17c40ff848512ae) (w 0x17e2623c6030c12 0x17a421e844312da 0x311c3008ba108e6 0x311e0bd86090be2)) (q (w 0x180410d85970505 0x302447f82fb047e 0x17c462b81ff09ba 0x5140bd860309de) (w 0x18022cbcd0d1336 0x8cc16488ff0ada 0x66c117828305f6 0x34342e2899b0b2e)))))) (q (q (q (q (q (w 0x1534623814502a2 0x315c0ff85f10c12 0x1324311456d82f6 0x255c2cbc7350d4a) (w 0xc454782850466 0x1cb45d08626988f 0x315c3cd87fa98fb 0x1fee16e82fa8f37)) (q (w 0x16122b6c78b0ad9 0x2d4210ecc57043a 0x25ac30345858a56 0x349469d8626990b) (w 0x322e39d86a91692 0x118c3538c0f0c49 0x11ca607c7a70a56 0x2ab43034c939a4a))) (q (q (w 0x32d630486030c0a 0x330639989570bc9 0x14ac42789570bc5 0x213e67c85771982) (w 0x2d243d3823d08c5 0x8f46444cc19942 0x33de3d3852b08c6 0x16c06d8a49019d)) (q (w 0x10f404481210236 0x5a417d884f08e6 0x2f1c64f82e0909f 0x1bca170c2d905b6) (w 0x17840fa8875069e 0xd4243ac1ff0462 0x484379805700ba 0x234239843d0886)))) (q (q (q (w 0x1cd435288751a66 0xbec42784ef191e 0x5a40ff8ca105c2 0x315c0bd856d196a) (w 0x179c3a485ce909f 0x15da43ac5e30bca 0x29264cd8cf91982 0x15da4b4c0a112d1)) (q (w 0x266c67c8a4919ee 0x32d4427815110ea 0x15b46508c5702f6 0x17844b48d3290eb) (w 0x213c0a8887509de 0x7fc0b482e105f6 0x5ec2b68cb51942 0x11342c2484f98ae))) (q (q (w 0x17842f185e716c6 0x324c67c8c470b8e 0x1ce22c2cc57129a 0x15da43ac52b181e) (w 0x21d462b8a4999f2 0xbec1168ca11916 0x32d4427858502da 0x2d8e2b68c5702f6)) (q (w 0x52c313896b0c49 0x213c67c8b63181f 0x1e6a5b1cc570ada 0x118c04980170f4e) (w 0x346a3cdc25d1796 0x1e9c43a84630466 0xd3c027806890eb 0x11cc23b88650722))))) (q (q (q (q (w 0x1e6c16e886703ee 0xbbc2c2816d03fe 0x32d467c8b63181e 0x213c62b817b0ada) (w 0x1cd44e68622809f 0x13e427804f09de 0x2a44fe820712ed 0xbec10d85770f4e)) (q (w 0x62c0ff885f19f2 0x5a4650848b17b2 0x32244b58b48840f 0x33e410382d905b6) (w 0x5ec2b68cb51942 0x7fc027885f18ae 0x18842628610840f 0x80c6728d4d089a))) (q (q (w 0x2e42427c1ff10be 0x4ac14280db0102 0x7dc0348029151e 0x86c17d879b05ba) (w 0x11cc23b8391109e 0x122c5ec818b10ea 0x81c2c2816d1942 0x5ec2b68cb5009e)) (q (w 0x14ac26241f798ae 0x188431286110f37 0x52c67186230c4e 0x15b4027820703ee) (w 0x7de0548b96809f 0x81e0a880310411 0x2a0c2fc8343173d 0x7fc65088ff04fe)))) (q (q (q (w 0x2ccc0bd85f118ae 0x266c47f4209809e 0x1812104c1ff0412 0x153462b8209190a) (w 0x180c27785f10c12 0x1e7c264420982f6 0x8245ee85e901ba 0x5ec62b85f10c12)) (q (w 0x9fe4f284628413 0x5c2048b890e65 0x1e2c67c827f0f4e 0x2b442f2456d8802) (w 0x8223cfc7331a4a 0x82662b804f0ada 0x15b60548cbf08c5 0x1712427c0ff0d2d))) (q (q (w 0x17c4301860101fe 0x175442786e081ff 0x351c599484f8dbe 0x31f43544867809e) (w 0x2e8434b48758e76 0x102436f86170dce 0x219a43ac56d10ea 0x9fc42748678f16)) (q (w 0x10046a480ff0812 0x181c3cd860481ff 0x17c430486030c02 0xb6410d82fa8f37) (w 0x62c4578b490406 0x9fc00b8bd90812 0x7fc42f84011336 0x21d40b6848b1942))))))) (q (q (q (q (q (q (w 0x219c07f879b02da 0x315c02784010412 0x1534665404f82f6 0x17c430486070bfe) (w 0x1e2c07fc17b18ae 0x7a45f44209809e 0x8c617082fb0462 0x5a4118817d0979)) (q (w 0x82424480ff0b0a 0x1e7a170c1ff009e 0x8764a6821d0812 0x1fcc2f281c5040d) (w 0x8c400b817d0812 0x100413f821d02d2 0x1d34104848905c2 0x13c07f8c5703fe))) (q (q (w 0x87662b8576840f 0x1fea07fc04f01fd 0x9fe0bf817d045e 0x12f2170c1a107d1) (w 0xb8225ec4891336 0x5b410484bd04fe 0x81c02781ff01fe 0x1c9c264861e81ff)) (q (w 0x315c52642078d42 0x13c07f8c171a22 0x2a43c1404f8412 0x296c01488211022) (w 0x18f462b8beb19da 0x190c31786490a9a 0xa240cd818881ff 0x2ae2104c0a9196e)))) (q (q (q (w 0x3fc4cd82091022 0x17ac31e8c570c86 0xccc320864902f6 0x11345a140ff809e) (w 0xccc32080ff0c16 0x3fe027862f0c92 0x1914323852b031d 0x3fc31786490c86)) (q (w 0x266432340ff809e 0x18bc324854d18ae 0x13c07f863f09f2 0x121462f8600809f) (w 0x182414d827908f6 0x13c14e86030be2 0x26642ff40ff82f6 0x315c30184ef01fe))) (q (q (w 0x17c4304854d0c0e 0x3fe0bd804f053a 0x3fc3028aad0c05 0xa74304860718ae) (w 0x1862027c17b009e 0x181a07fc98b12fe 0xa7442e418f82f6 0x2cea0c7c04f031e)) (q (w 0x9245bd42098062 0xb86420860484ff 0x315c02782d304fe 0x14ac0bd860309de) (w 0x13c169827f0c0a 0x28f4302433382f6 0x11ca25ec52b0a5e 0x315c0ff8a3d0fca))))) (q (q (q (q (w 0x113425e82e1009e 0x180c27783330bd2 0x63c0278c5703fe 0x1812170c17b0c12) (w 0xb4c13f433394b2 0x1d5c5fb427f97ba 0xb4c17d899b158a 0x182413f8332897b)) (q (w 0x315c170860309de 0x63e0c7804f02f6 0x63c14e885d009d 0x9fe2a3880c831f) (w 0x1b9a170c61d0311 0x5a417d43338a8e 0xb44362458585a6 0x19145a786488c3b))) (q (q (w 0x5ec2f5829d121a 0x2eda027c18f009e 0x1aa20bdcbb5089a 0x63e2f885cf169a) (w 0x102c370463d814a 0xe8c31146c58c06 0xe3459f479b8b8e 0x102c34b479f8722)) (q (w 0x272c3cd47fb8be2 0x255c39a481188ee 0x185a427c8110bce 0x213a433c5e90816) (w 0x28cc02748759666 0x23fe617884e915f 0x2436027815f1799 0xff41908b3f1531)))) (q (q (q (w 0x348c4d78b330162 0x30bc027884f0802 0x1d34526484f921a 0x22bc67c81ff109e) (w 0x203c528463d8c7a 0x1fa42398cdb164a 0x2f32407cb3310ca 0x2944592484f82ca)) (q (w 0x2f7a457c47319b6 0x18f631e804f02ca 0x13c31e816317bd 0x9e624282788c7b) (w 0x2941f3c3e70be1 0x2ccc48688fe92d7 0x1f1a47fc63d053a 0x1f1e1ff82510956))) (q (q (w 0x18f2486cd110aed 0x26b4026497785ee 0x23fc058813d0282 0x23fe4bb804f03fe) (w 0x23fc0d0c1a115a5 0xa6c02781ff12ee 0x3dc52348ff8c7a 0x2c7c354497782ca)) (q (w 0xc34272880f014a 0x144c02185190f92 0x92c523807f0282 0xa340ff81e10156) (w 0x23fc427897702ca 0x2ccc14d8279009e 0x42407c63d053a 0x4603180690676)))))) (q (q (q (q (q (w 0xf0c1e487c715a5 0xa7440780b10496 0x13c47f81650c7a 0x7fc47f81650342) (w 0x1f1e31e829b009e 0x1aac353886b0d51 0x22ba407c0a50be2 0x3dc0a088650086)) (q (w 0x59467c80ab148e 0x13c47f884f101e 0x1e9c14e8b33051a 0x11c2435c7c70c7a) (w 0xfec6478401038e 0x21940d0807f135a 0x21ac058813d0f1e 0x23fc0b2884f101e))) (q (q (w 0xa3414e829b0f8e 0x68602781ff0c7a 0x31120e3cc270bc5 0xb5464141fb83f6) (w 0x18f61368c8085ab 0xad23e3c22f1a65 0x2944e442b5814a 0x21ae3858b0e909f)) (q (w 0x4ea234c46918cd 0x15544c2413b82b6 0x155603c875682b7 0x22a1aac2e706a9) (w 0x14bc439408b8306 0x117e22f89b690e7 0x19a47fc45b1419 0x14c425a4067865e)))) (q (q (q (w 0x12d61248c48865f 0x6324bbc5571839 0xb94462418d82ea 0x24c627b8930918b) (w 0x300a236c46d10ed 0x116c4ee445d88ba 0x2616172827690ef 0x33aa3e7c17f0f9d)) (q (w 0x29404249b7814a 0x27260528b9a810b 0x143a22dc45b0db5 0x58c3ee46db890a) (w 0x28360af89a293bb 0x22a2bac57519dd 0x294616408b82be 0x11962328b26947b))) (q (q (w 0x24c252dc2e91a25 0x159427e49318a72 0x11b6174846c89fb 0x23f2541c14b1655) (w 0xbdc12482850262 0x278e1d189e291fb 0x58c0b2814510e9 0x291a547c04f02be)) (q (w 0x6840278aad81ea 0x2c442d4a8f951e 0x2a3c0d0804f05ee 0x13c54781a1116e) (w 0x175c22285c6809f 0x7be0f781888343 0x1c02547cc591695 0xbdc42d4ab989be))))) (q (q (q (q (w 0x1c143a4869b0156 0x13c383870909de 0x1a6a562c04f0e06 0x2b1447e8ad193ae) (w 0x1c242cc870309de 0x316434d48fd809e 0xd601a8468958b 0x1c1438185471711)) (q (w 0x23f462b87a70e12 0x13bc3814b1f809e 0x31942cf82c2964b 0x28e434d83af0492) (w 0x36c42580dd07da 0x176251cc61b0252 0x4b451c803102d6 0x51459985fb012e))) (q (q (w 0x18e42cc86d718ae 0x28e60278b1f11fa 0x4ac12480dd0d35 0xc40968093050a) (w 0x5b40b485d90c36 0x13c31c8a39053a 0x2c7c47e8c57028a 0x28e6602863e91fb)) (q (w 0x2c7e35083170d29 0x21ca593c5490bbd 0x92c28b4873851a 0x2d0e277821c9677) (w 0x23f42fd887317bd 0x1b5c38387090a36 0xa745ef46d7809e 0x13c47e87050dae)))) (q (q (q (w 0x33e43d38a8e8daf 0x1c24432880690e7 0x21ca547c7070e0a 0xb6c5a448738536) (w 0x190c0a38622969b 0xb441678b48969f 0xb441678c8896c7 0x1e9c0278c5496f7)) (q (w 0x13c59286d718ae 0x2e2616c82fa8daf 0x11a25cbc9d71695 0x34840ee439b8736) (w 0x6be17a81e9035e 0x11ec380854910f1 0x6bc17d84a5096a 0x1c240ff8795038a))) (q (q (w 0x2c94568804f164a 0x13c2cc87090e06 0x1aba0d7c6d711fa 0x1f3c61c44a59406) (w 0x2b1417582d1059e 0x13c38487010a92 0x1bfc3a88ab68f9f 0x3484639818b11fb)) (q (w 0x280e0278b25152a 0x1a6c2cc89d70e11 0x1c0c59287cf1406 0x166436b81af05d6) (w 0x21dc31c41af809e 0x1b5e09686450c6e 0x1c1c372845d0bc9 0x1c0c52986fe8f9f)))))))) (q (q (q (q (q (q (q (w 0x1c1a501c7090e0a 0x5a43f248d591aa 0x17943e78d2512ae 0x2f623e7c6e50e66) (w 0x255c34d47e5833a 0x294e05286a50b9e 0x2e6252ec4eb14b9 0x29743218603012e)) (q (w 0x5144b2815f1a2a 0x1b7636e8b3319f2 0x1a5e34b84090d35 0x1b82562c0a514a6) (w 0x352c4b284090b06 0x226430d458399f2 0x1c2438286e90d36 0x13dc36645838b06))) (q (q (w 0x15dc3a1c7430e42 0x1e9c36e8ab312cb 0x254a36eccf90912 0x23ec3084ad18812) (w 0x1aac352869b0b9e 0x10245a84b99814a 0x2ee44068d0f089a 0xb4461c82e11012)) (q (w 0x2d463d382d3059e 0x1a9c34d8ac30c21 0x2942b48b510d56 0x7643f94b518592) (w 0x297c6874b9b85a2 0xb446058bb9101a 0x297e2a782c9059e 0x29aa5cfcab30e85)))) (q (q (q (w 0x29ae60c82cf05a2 0x2f2e052880f0d35 0x2f7639584f10e45 0x2fae37f84f70d85) (w 0x30bc6a58b9f0b05 0x122467c8b991406 0x176467f86389407 0x13ac61e4bf7929a)) (q (w 0xa6c4398c039a1e 0x1c2420486e690e7 0x2e5e5cb88028dcf 0x11f43da82330ef5) (w 0x180a3bdc4bb0a36 0x151c39a47b5969e 0x1cdc2a3873a980b 0x30760a3861a981f))) (q (q (w 0x1c2210ecbdf0439 0x1c1438187070fea 0xb8c5d547f58d7e 0x1b4a613c249090e) (w 0x1fbc3044c2d9652 0x30f2622c7350e4e 0x343c5dc85410976 0x1ecc5cb45418d7e)) (q (w 0x2e5e111822703fe 0x1a94351877b0d41 0x1ecc05286ab0d4e 0x1a9448a86a08ef7) (w 0x245605286ab0d4e 0x311e20a83a30b89 0x312639d89d70d51 0x255c5a488c70fed))))) (q (q (q (q (w 0x1ccc2f28223044e 0x23fe47f85ce8fef 0x1bfa62ac4eb0efd 0x2ba42e747778eee) (w 0x13f2574c5f10d36 0x14b44eb4c5f8886 0x32e06589fc98cf 0x1a6c31c8ba10e01)) (q (w 0x8843a749fd8c36 0x27f64fe87088e9f 0xffc2558c4b0a29 0xf0c56983c90496) (w 0x30dc38040b18162 0x2c60588bde8957 0x145633b804f0e11 0x2cea233c4670dd1))) (q (q (w 0x13cc3644ad3877e 0x2e8614d87da9677 0x140e32185030c8d 0x2b160528ac50d51) (w 0x30de35284eb0d41 0x312e38184eb0dfd 0x171263ec1df0425 0x2cfc2ea85c91a82)) (q (w 0x172623b89570722 0x20245a484091871 0x3206678862e8bab 0x320e34d85530e09) (w 0x1bfc642c7ad0bb9 0x2ec2645c4eb0bfe 0x4b406d86f30052 0x25c38989631442)))) (q (q (q (w 0x1a924b1c6030bc2 0x10243814a218aa6 0x1a52649c7330dc2 0x1aa264fc69b1412) (w 0xebc52246978d2e 0x1a6c2ab8700948b 0x32d60c588a69943 0x252a660c0e108c9)) (q (w 0x19b433886730976 0x14540d789d30cea 0x20742f6494b8d7e 0x19c44e28668903b) (w 0x51428a81af13a6 0x271417b8b00938b 0x16943318470938b 0x169633486710a2a))) (q (q (w 0x2bf42e587a50979 0x2734306851b0cd6 0x18ac33a86710ce6 0x274c334894b0b4a) (w 0x271428a81af0f4e 0x87414687f48b4b 0x87635f804f151a 0x14fa331c7d717bd)) (q (w 0x12ec339851b0d7e 0x14fe33a86710cda 0x10542f6829d0ad9 0x19a429f856d8802) (w 0x14543a6821d0cea 0x1c0a10ec5a5138a 0x1c1429585471686 0x22dc28a804f0e0e)))))) (q (q (q (q (q (w 0x172a29fc5a5138a 0x19c433584bd15fa 0x2d4331862b0cd2 0x19a44e6860d0f4a) (w 0x1454339851b0ade 0x15b405a86630c56 0x87429f86750cd2 0x1de210ec9c50b4a)) (q (w 0x31cc25d8a9508f6 0x19d4613866d096a 0x2b3225ec5730ce2 0x2eac26f879508f6) (w 0x1514171866f14d6 0x15a42b984bd1a42 0x6bc3dd80b50ce2 0x12f610e82490a2a))) (q (q (w 0x309c25a80af0f25 0x2eaa25ac4bd043a 0x12d469082e3128a 0x87610e8249097a) (w 0x13bc38387490e09 0x3064027869b0e06 0xbea171c515043a 0x319c37f44b5845e)) (q (w 0x1a6c38184ef0e0e 0x145410e8c19009e 0x14fe17b8a32897b 0x11fa2a2c09301fd) (w 0x11fe2a282850466 0x27f430d848515a6 0x51428a869b0a9a 0x12f429f863905ee)))) (q (q (q (w 0x306402781af05c6 0x12ac34d4545843a 0x1cfc10444ab8bb2 0x18e42a2816b0bb2) (w 0x13bc0a282f70a7e 0x13c34d80a50e06 0x826171821d1832 0x2b4c2fd814708fd)) (q (w 0x27f430d84850f16 0x18e428a869b0a9a 0x12f417182090162 0x87460c804f035e) (w 0x1c0c39f84aa828f 0x266c39f89b688ff 0x66c286823f0312 0x1c040578289050a))) (q (q (w 0x1a6c37e87031832 0x6244cd82308957 0xa24142819b047e 0x51c2558485015e) (w 0x12f417182090dfa 0x87460c804f035e 0x7f41b484e4828f 0x2bc4bd806d03c2)) (q (w 0xbac4fe847f003e 0xa7414d8bbb04f2 0x2c431c814705ea 0x1bf417184bd0412) (w 0x87460c804f035e 0x225420485028163 0x216a0a3c6470c8a 0xbc417b819b8aaa))))) (q (q (q (q (w 0xbea0f0caad035f 0x8265cd81d917d2 0x78442e8bf710e9 0xfa40cb8a5e83c3) (w 0x8240f0822b05f6 0x7860588489035e 0x826141820b0581 0x82411d85d5150d)) (q (w 0xb4c17d8223044e 0x6be05881af03c2 0x31840e985411691 0xa5c17a829b05d6) (w 0x2c40d781e1851a 0xb3c1688c0c835f 0x1e4c54a81970eae 0x30443b542098492))) (q (q (w 0x826124820905d6 0x2c41048b01035d 0x78610481e0835f 0x1bf40cd87db0375) (w 0x6be05881e1035e 0xbac55881d318c1 0x6bc00c88f705ea 0x1dec35440198162)) (q (w 0x1ecc2bb86bf014a 0xa240d7c20b0fe6 0x6467c80b10446 0x78603c86bf0912) (w 0x88c0f081af0505 0x122400c8cf90162 0x2fc428141af8d7e 0x10241f641e19726)))) (q (q (q (w 0x145c04983af1892 0x1ec45cb823f0772 0x6bc0588019002e 0x2e5a104c7b3090e) (w 0x88c4358b490a5a 0x1ecc486421d844e 0x17745a985fe8463 0x8ac118852d0e42)) (q (w 0x181c69a87f68463 0x63c05282310bca 0x8245ef821d196e 0x8ac17c8019090e) (w 0x343a0c7c1af0162 0x2d2c401886b034e 0x89c11181ff047e 0x2fdc03b811a8413))) (q (q (w 0x11dc238843d0156 0xc54289879f04d2 0x24c1f683ef075e 0x83c142822b05f2) (w 0xa0c10587f3178e 0x640d787b10412 0x2c41138223031e 0x1aa20c7c0170812)) (q (w 0x1cec3998725034e 0x63e00c87b1031e 0x824435852d1691 0x2fd41138223047e) (w 0x6405881af031e 0x2ba40b48b98831f 0x51405286a90d4a 0x1b740b48582834f))))))) (q (q (q (q (w 0x1c920d7c1a7028a 0x6bc104c73309d6 0x29343d987431566 0x69e2448cf9034e) (w 0xe8c23b840113c9 0x11da0d7c6a50b9e 0x31640d7420b93c6 0x63c17d8145034e)) (q (w 0x83e00c8cf90d7e 0x47c0ea81fb09ad 0x94418887ab0312 0x13ac2cb411f82de) (w 0x2e1c08f8169040e 0x204039807d047a 0x1ecc3a189ff00f2 0x63c17d81a7041e))) (q (q (w 0x122405880191742 0x2734308411f8466 0x29468e80a50d56 0x81c2cb84eb0aee) (w 0x5ac0b2816d03c2 0x63c17d8233023e 0x47e35f801919f2 0x5be3548ae90d49)) (q (w 0x63c17d8bf5034d 0x11ca0d3c11f0032 0x2ccc03d80771722 0x5ac0b68bf5040f) (w 0x51408f8285034e 0x92c08fc18f05f6 0x1fac1a78936834f 0x1aac3508811193e)))) (q (w 0x10843d880170126 0x15344ab85e6841f 0x1fa46888409041e 0x1ec40a28ac50aee) (w 0xbec0d38285002e 0x15dc6568019031e 0xbec0a28019158a 0x107c7b1031e))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1769950939722104838),(8,53198934889711963091353740),(11,1753174),(12,12550856798),(26,3800421136337515962385),(39,100611824271407),(51,7416487430725653635214),(66,3813548622129476497587247121670170),(67,7869792829053270832868158572011542),(69,99516473909392),(77,117570471175457090184601610),(82,516155),(88,12282347614),(90,95663820357678),(101,127008761372879),(127,65892212976519090115174422),(143,73148498435736868760592478),(154,95),(155,4501415414540529909791),(157,87421711753358),(163,8929260046457647063070),(166,79167052046361),(173,481939042305957930),(183,6862873421734459424800),(185,19949416053143706691256326),(188,117570471193471488694116358),(189,7600761199081552584785),(198,247607957310063223079140941863),(199,69520171432375840966189150),(201,10847144907794660253702),(202,1058448728716075159),(205,103366643876023),(208,8043483056850581823504),(211,69520171432375841100406878),(215,532370438547908548530230738976),(218,1040455770481934478),(219,101716571013289),(221,125357010673832),(225,70124486732194071539032209),(227,8929151952371149299727),(228,14942159963120948469775),(230,544999332425162777),(231,10994736874783114616842),(232,549504033309384766),(240,1089997564265299998),(241,133605361148074),(247,1067478468093370536),(250,129206173704365),(251,534855083523314635301201322128),(253,1941645),(259,64683287418163821225426976),(260,15436021871),(261,599232497561923147547588362272),(263,38219645779992584914617349850815799390),(271,133605428519099),(284,34456821090472030252384262),(296,968390482211307670),(299,4612235508163488981045),(300,170161456621576387110593497139729249402946),(319,810742502201974899),(323,1094495670428696791),(327,8966176092743230144678),(328,788217906391629969),(340,302090619030650835145106874395),(343,549472143847866410),(344,134156727550135),(345,995364245313847356),(346,549471593488007194),(362,12550840477),(367,48664909506187461743329310),(368,810742502202245148),(386,14794739153262386675778),(396,12027736546106405347334),(397,1035927976296177703),(402,563003285842886736),(407,4464503913093844484121),(409,117655999504470),(414,1094503917571219657),(419,12175328513094859710474),(424,1058466322915647630),(426,3468235600881277681689),(431,10671497358),(434,12550660253),(461,4169428079254035374094),(478,53199193063047703353057306),(484,133605160050871),(488,1040455772025569327),(489,4612217503662664564767),(495,102265185591326),(496,1058459725644046478),(499,8486340027006478401592),(500,12349530278),(501,4353895520541424107599),(526,102816283861146),(535,16376553623),(536,571996609764109536384279568406),(537,8523413693780991590574),(538,52780652257309),(548,123315045737123898500644930),(554,14832844956),(555,129207985979598),(557,73446855664506345412321311),(558,436899747228549137),(559,544988886527975456),(560,995409880751382670),(561,968375087236792473),(562,481935743771074586),(563,8043212794139332829198),(564,463918595744325646),(565,3210012709596625575950),(566,355810211233259542),(572,4464621025928092524561),(576,194621209362531),(577,194621209395299),(579,15705358563),(580,16242229475),(581,16242262243),(590,7600599043656242626592),(592,7342335626572550955106),(594,963835197752107030),(598,127008962789574),(600,8560329705973257412745),(602,846777896358117521),(607,128108541436054),(608,15638003880),(610,4612217505313006010427),(611,563012083009732682),(612,562982392370028573),(613,36876296268389995665547306),(614,36876296263881447094837295),(615,69519654657793659587223614),(616,851272699154243614),(622,467993324858934834043308744728),(625,1040450824827379878),(627,15906472108),(638,309521584070648515997811310680),(639,2535603294400404433204095142789201),(656,133605361270971),(658,16443654356),(659,16443654324),(660,16443408564),(679,16242262139),(682,12617998487),(686,56826044448500371395133588),(687,563013731606028348),(691,102816552321087),(696,436899747497443360),(698,100067236323391),(700,1751936541212622854),(701,1035945575932575886),(702,3579078210303417327638),(703,1823994135250550790),(704,1842008533760032774),(705,40213812366509086562204277446726369312),(706,842274297200484505),(707,14647165200672710262850),(708,297135834677144667480610062360),(709,12617998506),(711,517946946456313882),(712,1089968428347703312),(713,995409330659524750),(714,119854821285981),(715,837755300114481183),(716,14362271840),(719,16443482301),(720,247613398103517356855681695750),(721,122408351372412926619615298),(723,391843406298734618),(724,15052993570294320398402),(726,262473514573395310948597170186),(727,2711851),(729,4612167936026263920666),(730,508960089509019662),(731,4501523500931586908202),(733,414381198463688735),(734,1026942225639629000),(735,14564376781),(736,396364600662482975),(737,4243165518152532975642),(740,291307961420522898966987687803253089091616),(746,963869287847886937),(749,810742502202146832),(763,4243021385370123362333),(782,842274296999182481),(798,711652309847171095),(807,562982942729912346),(818,7896026205551489368087),(831,126458199982199),(843,117660227149882),(863,16242229367),(866,963853890657984601),(874,4612194978517702271008),(875,40213568829004766637452498955460067342),(877,1099011915513651410),(883,117656066662489),(910,16242221173),(926,1094495120471548102),(928,508960089509019718),(929,15436726383),(930,1035906536960811024),(931,125359158403281),(933,102816283877533),(934,15436464239),(935,34156212967058508525854737),(936,126451421356128),(937,126454038577241),(938,10201464921),(940,3357699267022003896351),(941,932357836364963985),(942,103366643826715),(943,837722313356206107),(944,119311240405144),(945,1094503917638443206),(946,1026940026482163865),(947,544999334170386520),(948,8486484160886587252763),(949,1094476426558980268),(950,1035907085978312785),(951,711647912471961630),(952,1035946124346056878),(953,981886983817895994),(954,4501537040870480265278),(955,69517736178392846438219838),(958,1058466873409683663),(959,517974437200117819),(960,1094495670428688586),(961,8523422700980246069390),(962,8412692695292820635790),(963,1026937277300465809),(964,981886981669904411),(965,133603012305049),(966,8966158066798841749654),(967,120410952958111),(968,33249260347934903160397866),(971,981870488190722141),(972,87971601817742),(973,702640713217220636),(974,10738720910),(976,133603280773279),(977,8670739917045080899614),(979,16242098295),(980,8634058125027915120782),(982,4169401061505165893649),(983,128657491705979),(984,15436791927),(985,15705358447),(986,711654513232969761),(987,120960977617055),(988,517963990832963654),(990,100066162352191),(991,14362787959),(992,15436529783),(993,8634058125027579388063),(994,100066296061983),(995,98967925956720),(996,16443408569),(997,118211527385238),(998,36574359983911165934223398),(999,64683471849558718871748640),(1000,4501537040870480265275),(1001,28412044404924499361996814),(1002,436879402505281550),(1004,7490080713748104462364),(1006,968361891486441614),(1007,8560329705974331457736),(1008,932341340871843994),(1009,12215115830),(1010,1040455771018879144),(1011,103916399476766),(1012,14631256187),(1013,86322065391674),(1014,1040449725382910154),(1015,4464621029226963206169),(1016,436896997308817433),(1017,129207784276138),(1020,981888633891168346),(1021,7896044216647773003834),(1022,113261912449102),(1023,1040432131183337622),(1024,117659958714422),(1025,98967925784622),(1026,932341891634380959),(1027,563016481593065532),(1028,963869287847886934),(1029,14315123807345938333762),(1030,98967590600828),(1031,8929061884775507681336),(1032,47153420190267052208619552),(1033,100066162303006),(1034,113260301770782),(1035,12416393279),(1036,120407261962393),(1037,102815075917977),(1038,3529515642590729821277192037072925),(1039,1094503917571096746),(1040,927828394320977935),(1041,120411020517526),(1042,1062978718233223343),(1043,932341340804694166),(1044,12214788192),(1045,118208238706842),(1046,1094504467595583658),(1047,5866749241205663326232),(1048,8412701699742960402574),(1049,1094503917571162290),(1050,36876480672772091640733722),(1051,927820695659610193),(1052,128653464559646),(1053,1040432130981970062),(1054,1094487969752801310),(1055,391843957598208031),(1056,4612217506412718964798),(1057,8412701700842472407194),(1058,125908511481958),(1059,1053905541636317280),(1060,842261651675889806),(1061,981870487116439579),(1062,16309330130),(1063,562999985160208413),(1064,14430150809),(1065,15704383591),(1066,100617059377294),(1067,8486340030308973068315),(1068,65289705903524282327285908),(1069,102816686727318),(1071,15704899695),(1072,10603716638),(1073,128654538301536),(1074,14631010397),(1075,7895909108658951888924),(1076,100067236364351),(1078,932332544577454225),(1079,8523422700980582056135),(1080,101717040799896),(1081,4908912641186169888966317666828382),(1083,4243188036150737166358),(1084,37783433377478385054007338),(1085,544999333096251417),(1086,4612235521361185693788),(1087,1089956879851757596),(1088,87971601817750),(1089,396364601467789343),(1090,113812742193233),(1091,65289410570967669760229521),(1092,1040450824424702118),(1093,6309281903255692296206),(1094,116009148301454),(1095,1089999766509469807),(1096,517972787932676158),(1097,15705260155),(1098,86869271273502),(1099,119308287082633),(1100,4612231017210325721117),(1101,120410684514446),(1102,563012083009683516),(1103,7600896314770914394139),(1104,837756402579406875),(1105,6309335972843526832202),(1106,16242131067),(1107,1053944579131490446),(1108,121510196510876),(1109,8670987648569691291822),(1110,1040455772025569454),(1111,34230785323730401921981519575112155198),(1112,3579091738697773875229),(1113,990912328639144095),(1114,4464643554371321651225),(1115,118210050654367),(1116,33249260347934903093248014),(1117,1094498968963571890),(1118,725166957623975991),(1119,1058466322848465038),(1120,3579078218551902052378),(1121,986391134678106271),(1122,463901001410535438),(1123,1094498968963571893),(1124,8523413689382676512911),(1125,1058448728581857422),(1126,1058445978594369566),(1127,1094498968695120082),(1128,8966144560948835467414),(1129,36876591447815424003498039),(1130,119854821212192),(1131,120410617757855),(1132,120410953302203),(1133,981886985562701887),(1134,116009215451290),(1135,8375353294700218466342),(1136,4353683833214512390169),(1137,4464643520833666670617),(1138,8412683686993852940441),(1139,1040455773166624934),(1140,120960977617083),(1141,819750799357239312),(1142,1040432681274695830),(1143,103915594293390),(1144,96218677321870),(1145,102266258841655),(1146,7785075503138874343474),(1147,127005942538415),(1148,129207784399023),(1149,4612194978515822813201),(1150,69521609981137527501488166),(1151,460557220555862567430465732640),(1152,1089984367642452046),(1153,1058466323049865370),(1154,8412701705241055862938),(1155,1103448437078949944),(1156,129207382008015),(1157,14765744330),(1159,1035946125889749142),(1160,1094495120404332698),(1161,1040449725315760270),(1162,8929260061852420268088),(1163,1026942225639637192),(1164,936862535503962271),(1165,8412701705241055789210),(1166,1040418382992457758),(1167,101716369547318),(1168,8080642281020750913695),(1169,118211594494102),(1170,4612231017210728341529),(1171,120960977617047),(1172,134704738697353),(1173,118761685475478),(1174,120410617782426),(1175,1026942225236975816),(1176,3837386685927263756335),(1177,35667370430758769427669039),(1178,299617157062000762277652652070),(1180,8560329705972183711912),(1181,1058472916629209118),(1182,932356186829086879),(1183,1044962121573064870),(1184,1103448437078818872),(1185,73449991975806942420074552),(1187,1094477526070542490),(1188,6161743979463571816470),(1190,711654512695975969),(1191,8043600124601765904416),(1192,36574359754197344811425814),(1193,517963990832963606),(1194,1040450275608510671),(1195,4169401061505165950993),(1196,1094495120471548054),(1197,133605831188693),(1198,1094498968963555482),(1199,1058466322915647686),(1200,133605831114962),(1201,319899821763355910693542939895430704791583),(1202,8486430082507760975934),(1203,133056142303399),(1204,101167352160409),(1205,8486340027006478442552),(1206,133605428519069),(1207,65894057912181973064597536),(1208,986391685037965471),(1209,71032767710572707816292511),(1210,8412710711340798935190),(1211,481918149437308975),(1212,109412682498185),(1214,3468253615829677195286),(1215,409860003831472150),(1216,1053945129088696474),(1217,4612167953620597465117),(1218,4353679326865904680982),(1219,6715326477547937726490),(1220,2914864804417272758289),(1221,3468253615829677219862),(1222,4464643547774855872537),(1223,128657021952174),(1224,87421711687822),(1225,70427603630808318149271692),(1226,1040449725517127830),(1227,36875816580977688482111519),(1228,4501550550020094935102),(1229,101166680875153),(1230,716156463458951310),(1231,4243233073796210999343),(1232,4058765631409378418702),(1233,986376289995956366),(1234,3579078225698190778397),(1235,601692660903777071975251804186),(1236,542253404097766928464012894233),(1237,33249039131134402605867025),(1238,127008023109787),(1239,702645111263797276),(1240,981868288160776281),(1241,16443408573),(1242,7748434238013682426006),(1244,36876591447815424607707186),(1245,563003285842886688),(1246,3579064710501799034897),(1247,66196141802114401211973664),(1248,1040456873416532166),(1249,102266796490815),(1251,73145768015836494453735452),(1252,37783285803518647209517103),(1253,4612122919274195189789),(1255,73450951463264434129682638),(1256,37783396492999086157029405),(1258,842274297200484497),(1259,563014831990095931),(1260,120960977658043),(1261,56826413414915290053197854),(1262,118208171548814),(1263,544997684231815238),(1264,109962371203209),(1266,14497276083),(1267,4353949547791886106646),(1268,4612217503662866128958),(1269,119309226336310),(1270,87421510402081),(1271,4501523517975896342554),(1272,8117414171977224265882),(1273,4612217503663067455550),(1274,4353683833214512390166),(1275,4353868498943659786262),(1276,1053962723153674399),(1277,8486475169637500305608),(1279,932346290217803935),(1280,3578947591070816616470),(1281,329432381917328717933818190449442307162200),(1282,64987511112390551941013536),(1283,508950193568473105),(1284,35667112144808293027143702),(1285,8486466111304243068990),(1286,120407194837134),(1287,7489887057315329925199),(1288,3468402267055859392541),(1289,133603280773274),(1290,36876591452328370083913778),(1291,98417029406874),(1292,98417029406873),(1293,34156102417216049057505294),(1294,126456320417850),(1295,4501501001627026833463),(1296,102262836715632),(1297,133605831123122),(1298,65889999335702848554131485),(1299,531483586009358398),(1300,37783396506510983275405337),(1301,1022385842474016842),(1302,810742502202261534),(1303,133601266884638),(1304,4501550550019490693175),(1306,3210012722241076453390),(1307,6678442016945235722380),(1308,8486430102296889712670),(1309,8485961694400807108640),(1310,517946396499173398),(1311,1094501717474140319),(1312,1058472918575866025),(1313,5829855740962542395422),(1314,950326047667380249),(1315,100616052662426),(1316,8929061866084682678334),(1317,129207784677578),(1318,8929260026667310235710),(1319,1058470171944542412),(1320,4501537040870077489214),(1321,6862837365449247154208),(1322,3209981183849343959065),(1323,4243246591742388658238),(1324,4612231017211601076286),(1325,3210089279036695240729),(1326,69521277917225102208598048),(1328,87971601694743),(1329,8154420235271450837128),(1330,36876591452328370553708631),(1331,391843406298734606),(1332,990895282853224588),(1334,133605831098555),(1335,972895731106177177),(1336,8375371313497579864114),(1337,129205167038618),(1338,133603213525146),(1339,35893516906349038996672578884435828810),(1340,16443449524),(1341,12214255646),(1342,8117414155484147122321),(1343,8634098642579275219111),(1344,8966176092744169717970),(1345,3579078211952684802062),(1346,120960977617053),(1348,222108463186019),(1349,127008761258150),(1350,1007712),(1351,1089990967060856892),(1352,4612208489314705178653),(1353,4464621029226963197977),(1355,990912328639144093),(1356,4612122919273658318877),(1357,1026942225773822109),(1358,508960090381475872),(1359,1058448728716075162),(1360,601709892008019875145216278732),(1361,120960977658013),(1362,102816619479190),(1363,133605831172274),(1364,133605830893746),(1365,69823878784448976383066262),(1367,16376553698),(1368,124806986391724),(1369,129207784661199),(1370,1044962122311327951),(1371,8375353294700285845542),(1372,1053911039865626720),(1373,1058466323519676623),(1374,8523422703179806228630),(1375,56825896815999337094086801),(1376,8523418197380820164758),(1377,4612231017210728382493),(1379,127008090284239),(1380,8412701696994047139994),(1381,932333094467453073),(1383,111611974123661),(1384,4464630033127280664598),(1386,436899747228549145),(1387,8486322025807343861928),(1388,96218408689806),(1389,113812809629815),(1390,10671595673),(1391,102815008735374),(1392,102815008759950),(1393,63475320946320323218677814),(1394,123615100291544634567647238),(1395,436896997979717657),(1397,1094503914618085530),(1398,932341891634380945),(1399,936862535235526815),(1400,6715173337014974275610),(1401,837769594638655542),(1402,1058459725644292241),(1403,102816485294234),(1404,819754100107386934),(1405,56221765636780341953028118),(1406,4169401061505165942801),(1407,128655075172406),(1409,113261912383542),(1410,4612185971318447603792),(1411,1058449279075868826),(1412,1094503917571219669),(1413,1035927981598785678),(1414,71032915207958055708082318),(1415,125356406612143),(1416,3579091739247462580241),(1417,1094478076094881962),(1418,8670987648019868377263),(1419,851280396406726710),(1420,553996086655254608),(1421,133605831172283),(1422,508960090381549647),(1423,8486430117690052501562),(1424,1040428282691272873),(1425,3984978655114472972330),(1426,7449870383),(1427,1053921486031511568),(1428,508960090113040416),(1429,3357586662186302021646),(1430,8523422699330979070151),(1431,32342344752912631104413710),(1432,1040455773099507878),(1433,14362542169),(1434,119854217388122),(1435,1094503917638443174),(1436,8375664084311025746090),(1437,1035941171442835558),(1438,118208171557006),(1439,113259362132049),(1440,1040432131183337627),(1442,119857237205085),(1443,87421577068602),(1444,98967590600824),(1445,837768498281513018),(1446,851279296895099000),(1447,711654510547968025),(1448,599227663519099386081659568191),(1450,1053962723422486682),(1451,7600864798369817772176),(1452,118208238706845),(1453,1094501167718318230),(1454,15638143144),(1455,100067235856447),(1456,15638143161),(1457,103916399558776),(1458,100067235987519),(1459,644062579161038879),(1460,981871586695684126),(1461,846779545021571226),(1462,53199082463666751791022216),(1463,13825335403),(1464,8412557568060398190735),(1465,35666890743346460969328665),(1466,6715425585332479049791),(1467,4353868498392762753046),(1468,56825859922511189674983568),(1469,1089975026223218802),(1470,102815075917966),(1471,8929206034048377094166),(1472,120410080772283),(1473,12215107647),(1474,4612122915973982560281),(1476,828761849050955933),(1477,1053910488633172043),(1478,7896134288640320413774),(1479,1089954680358510679),(1480,115459191160925),(1482,109412682432649),(1486,927841585306673206),(1487,1058472371437658223),(1488,12282355881),(1489,128104380104841),(1490,65288783476248604570755208),(1491,7600878300365559554063),(1492,85770228736031),(1493,133605830852786),(1494,120406858768467),(1495,9039931520748315017358),(1496,8670996655768945770638),(1497,102816283967639),(1498,927820696397815889),(1499,7600761199081552486428),(1500,1089970077414260853),(1502,126457662529583),(1503,4612231017210392829981),(1504,1040450275608486038),(1505,436899747296051263),(1506,8486470661088325591190),(1507,124806650757288),(1508,1035941172315086919),(1509,1089973374606106680),(1510,100616052662429),(1511,133602945056927),(1512,8412557571359201657000),(1513,8929151952371149840465),(1514,579425459663930110099156361358),(1515,133049028092016),(1516,127008760987814),(1517,126452159619177),(1518,1089999768120082543),(1519,101167351988383),(1520,8929206002164486258781),(1521,96218006151313),(1522,788217906391285776),(1523,819742004069523484),(1524,129207784317098),(1525,126457662529632),(1526,103366643867802),(1527,103916399673407),(1529,129205234262191),(1530,118209849516210),(1531,86871888756769),(1532,4612194978516896579613),(1533,819743103312715800),(1534,851249057170874460),(1535,5829734140473732726814),(1536,127005338452137),(1537,1035926881885814895),(1538,8255332464),(1539,1040418383730794526),(1540,810742502202212376),(1541,1053941280395296874),(1543,16241352824),(1545,8486430115490425069607),(1546,549472143847800858),(1547,128658296397871),(1548,102266259095598),(1549,981870484633411611),(1550,702614320642777113),(1551,981897975645864011),(1552,102266795712559),(1553,3948017612972643278879),(1554,4243188036150669795353),(1556,133056611958907),(1557,963870386016215063),(1558,7600617066851046457376),(1559,702645114417979425),(1560,517946396499173414),(1561,711654509138894875),(1562,6862891406993494630427),(1563,126456320352314),(1564,98967590600800),(1565,33248928387619565565501457),(1566,1035926881885814886),(1567,134156727763095),(1568,4058639521273291726862),(1569,549472143847866394),(1570,8486186889227595948088),(1571,45944494352646820818788433),(1573,15435948128),(1574,299617156619161784526542594073),(1575,927794302950825999),(1576,16443654361),(1577,539805937133561809179447034001),(1578,517976086467559483),(1579,10603716655),(1580,549504033107984443),(1581,67078129041470),(1582,128656685785135),(1583,309521584070648515997811302488),(1585,927841589534507071),(1586,1099011913835569335),(1588,3468402267055859392538),(1589,128651250065504),(1590,644064778452729887),(1591,100063813394486),(1592,119310770569368),(1594,128655344099469),(1595,563014832191529022),(1596,4169401059855294529565),(1597,8043708210992957235217),(1598,8633913992795529773222),(1599,788225053955334286),(1600,1089973375009251358),(1601,133053390217312),(1602,569495943570204634256859922457),(1603,15369650290),(1604,1089970077414260850),(1605,69518843086620061447471192),(1606,8633607704034765561918),(1607,13825335343),(1608,70727990150057888049512478),(1609,14362214489),(1610,981870488190181403),(1611,37783396492997435815608351),(1612,4421862428525412149074347853873183),(1613,65889999335705049120899103),(1614,4280162600086766542898),(1616,128655343706208),(1617,100066028085276),(1618,8043744286519219970071),(1619,53198971783200660266270860),(1620,133605897912431),(1621,6715051742027816812576),(1622,12483256432),(1623,6863008500583537827867),(1624,74054565611136138632970388),(1625,66196547657538609962229900),(1626,1053944579131293735),(1628,128658095792295),(1629,55616823422429918951276689),(1630,6789208051429613404296),(1631,7969822200590991827094),(1632,3948017612972643278877),(1633,128657491189872),(1634,1094478076094881946),(1635,14630740080),(1636,1053962166686457949),(1638,126456051982451),(1639,6862891410292029530143),(1640,36574359938868021761269782),(1641,119858982215770),(1642,7600896314764337471503),(1643,128657491189880),(1644,1040455770951762088),(1645,702645112270495777),(1646,128655343706218),(1647,6862837367096501084191),(1648,12483256427),(1649,86871888592929),(1651,12214829175),(1652,128653464657950),(1657,981886983952359454),(1658,837768498281513083),(1660,16241868923),(1661,1031403486014873631),(1662,1035947769452257382),(1664,133055538217083),(1665,981886983549706264),(1666,7986872375),(1667,12214788208),(1668,1035927980054863896),(1669,981886985562972214),(1670,711654513232846881),(1671,98967590600816),(1672,15704998011),(1675,927825092632322126),(1676,981886981401468955),(1677,837755300651352095),(1678,837753100084912186),(1679,62265288168923489165344800),(1681,83571206004825),(1682,85769960824925),(1684,927827291655610446),(1685,62265288168923489165336608),(1686,85769423954013),(1687,7600743158844318515232),(1688,963853891463290969),(1691,711652313672720417),(1692,8486186877131357364311),(1694,117658214129692),(1695,8929075406574271570034),(1698,86868868063262),(1699,133605092688055),(1701,73148498138464653838893118)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2573322 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8765178c8b12c5 0x1d0c61b89ff0f16 0x102410785730f66 0xbec0a280b10032) (w 0x1f3c00b811f031e 0x2fd40c782fb028a 0x5b410341a7834e 0x69c0b5824b050a)) (q (w 0x63c17d8145023e 0x47e08f824b17ea 0x63e16d82d90311 0x69e0528b510d3e) (w 0x265a103c20b0d49 0x1cd439884430766 0x51c52e85830ff2 0x1ecc3a18bdf1566))) (q (q (w 0x10240d382071a96 0x2e8467c801705e2 0x315435442078912 0x83e39987250e6e) (w 0xb642ed4207840e 0x51c5fb815105b6 0x645d0820717be 0x5c058811f05e2)) (q (w 0x8c63c585c8840f 0x26ec21e896d0de5 0x8c439a881108e6 0x5c204801914a6) (w 0x1ec410382f117be 0x1e2c599423b823e 0x1ccc35480a50462 0x2f7c3d880190476)))) (q (q (q (w 0x8c608f82f1040e 0x65c2688cfb0311 0x8c43c58d368477 0x47c178820717be) (w 0x5bc0d78462840f 0x26c455185e882df 0x11d41e9843d089a 0x18242ff8c4709d6)) (q (w 0x100420a81f70bd6 0x2e841788bdf0416 0x81c0b780a50d7e 0x5be0588019023e) (w 0x165c0d7c2db0311 0x190c5fa823304ba 0x81c5ef816f0e26 0x645d0811f05e2))) (q (q (w 0x63c692416f8162 0x1ccc2f283a308ea 0x2c45d0816f0e32 0x5be1038d47023e) (w 0xb64054823b0511 0x5bc5fb8d3705b6 0xbc4058820717be 0x19c19340a9823e)) (q (w 0x19e02288ef071a 0x1cd45eb855f0de5 0x1ecc3a18ab314ba 0xb2420481a71492) (w 0x19a0b7c4890f62 0x19e24e84770722 0x10040508cbf0509 0x32644d4860700ce))))) (q (q (q (q (w 0x1aa45ef80a5028e 0xbc400c8ba102de 0x2a4058811f05de 0x1842033c7b1002e) (w 0x99c5488b4b05b6 0x29435582b10a32 0x5be1f481970592 0xf142cf89270509)) (q (w 0x69e3f482b10496 0xac40228499175d 0x1ec40b785770e86 0x19c0d383e9032e) (w 0x2c400c811f0152 0x30f43b38d0e80cf 0x114477816f9772 0x9744f28bc50802))) (q (q (w 0xfa40cb80af17ea 0x2c408f80a900ce 0x2d2416d8d1a834f 0x191c5fa823304ba) (w 0xbc45ef8019034e 0x47c03383e9032e 0x19e0338d470162 0x5be26e896902dd)) (q (w 0x21fc30f87670c45 0x53c0a5816f05b6 0x47c1788bdf028e 0x10240588ba100ce) (w 0x25a45a6416f802e 0x53c0a586070c4e 0x2e840b78bdf028e 0x19c058811f05e2)))) (q (q (q (w 0x6bc6864147802e 0xac43c5849904ce 0x51c5ef83e9032e 0x19c058811f05e2) (w 0x343c3b38b4880cf 0x1144778bb9187a 0x9744f28bc50802 0xfa40cb80af17ea)) (q (w 0x47c05480671a8e 0x1f4438140678162 0x153438386ff0a5a 0x19c38480190d36) (w 0x19c47b80b080cf 0x1b5c04b860280cf 0xa469b81e11916 0x7545018215179a))) (q (q (w 0x15dc3d987431566 0xbdc14683e7014a 0xa7459987b1002e 0xa5c439848919f2) (w 0x19c00c80b105ea 0xa3400c89148153 0x754576411f80ce 0x47c2bb87b30e86)) (q (w 0x2c467c88730152 0x1ec417a82970032 0x34dc10e40a980ce 0x311208fc743008e) (w 0xf9c08f85770a9a 0x75410a896b0f62 0x92c3b58aa9090e 0xa7400b8b3305ea)))))) (q (q (q (q (q (w 0x2c400c8067051a 0x1fa41e28942823f 0x47c02287431416 0x121c0ea821512d6) (w 0x2a41258aa90ed6 0x6405887b11666 0x19c14e82f5051a 0x1dd464285fe8153)) (q (w 0x2f5c2a1411f8d7e 0x1d5208fc6bf023e 0x300a0a3c75309d6 0x47c022821503aa) (w 0x29343d98743028e 0x640588cf91796 0xa7417a8297051a 0x94208fc0670536))) (q (q (w 0x92c057851307ae 0x47c0a3c3c30792 0x2a6033829d0152 0x47e10a81ed0021) (w 0x5be0548019041d 0x282a0d3c39708d1 0x5bc0a3872509d6 0x1ccc35480a50a9a)) (q (w 0xa7400c80a90e76 0x14bc4a040a980ce 0xa2c00b8b33085e 0xa74146824b028e) (w 0x84c55881d50916 0x2a43f282f5033a 0x5be033829b0162 0x1ccc39684e910f1)))) (q (q (q (w 0x754688816f0e76 0x84c23d8ab1038a 0x2c4054819d0fca 0x19c14d82f50032) (w 0x1c1c3bb87028153 0x1a6c05287090a9a 0x16620b7c0190152 0x122c38084c5028e)) (q (w 0x6743f2821303aa 0x1c0c34d8c3902de 0xa7414d80a90e12 0x64033829705ea) (w 0x58440d40198162 0x2a6020899c80cf 0x51e0448167019d 0x100420483fb002d))) (q (q (w 0x5be0578aa482c3 0x33a0d7c167022d 0x1bca0f0c0d3112e 0x1cea0fbc6a50ab2) (w 0x15ea103c6f70a96 0x152439d420b869e 0x5dc285420f8e5a 0x102400b417582ea)) (q (w 0x8c659d871e843b 0x8ee5e4854d163d 0x8c427884f70d95 0x8f663d85d68463) (w 0x8fe03e807f0a2d 0xfc124c54d0da5 0x114a134c3df19aa 0x210c4af427992b6))))) (q (q (q (q (w 0xd8c4854289869e 0xac625689c08517 0x1992171c34d1215 0xf0c4b042f78c7a) (w 0x24bc525432792b6 0x2daa1b1c95b12c2 0xf0c54043b981f2 0xf9e05380a88793)) (q (w 0x1cf21f4c3c313f5 0x1c4c189446390de 0x1276298868888ff 0x12ae5b784ed0e51) (w 0x18ca07fc13501fd 0x179a256c6371922 0x28c438344bd8066 0x16ec31c44dd8d06))) (q (q (w 0x17ec0a6863889cb 0x36c232414d9a6e 0x143609a8a108a07 0x4d40528cd30aed) (w 0x14fe09a89d68a2b 0x1cb2239c13508e5 0xaa4232449d893a 0x29c44042a9868a)) (q (w 0x10c614984308a83 0x151609a80a513d1 0x157e183830908a5 0x179a2b6c1351621) (w 0x4d43698bb51876 0x12141b682788b07 0x14b42a24279939e 0x1b0c23287008b2f)))) (q (q (q (w 0x1c1c2cb86fe88cb 0x166611988e08b2f 0x1b2a2d2c53b0d01 0x12722ddcb6f0956) (w 0x12722e4cd07113a 0x14fa2e5c8131846 0x643fe462b8b76 0x137c154463d826a)) (q (w 0x642e48d07093a 0x10f4315863d026a 0xaa62dd82a70fd2 0xaa409a80190a29) (w 0xaa615387e90b76 0x259228ac13518b1 0xa9c3f482a904f2 0x1f022e4c135014a))) (q (q (w 0xaa413c85c90032 0x14ec33e42a9826a 0x2542be45c98d92 0x18ae0a78a9c8afb) (w 0x11d231eca9d0c71 0x4d453b4663826a 0x1c2413c872f068a 0x1be415387e9087a)) (q (w 0xaa615486d30e6a 0xaa6154855f07d1 0x14fa1f4cab90e05 0x140c09e46658a5a) (w 0x1b0c0af841f014e 0x6441445038e02 0x140c272466d826a 0x1c041a283d5087a))))))) (q (q (q (q (q (q (w 0x157c22a86e90d86 0x140e0b4854089cb 0x4d400c87fd0a89 0x15042e5853e8a83) (w 0xf5420f85030032 0x10f415484550abe 0x2944379441f826a 0x107c3608cd30a07)) (q (w 0x13943f480a50032 0x4d415385bb0552 0x1ba45f585968553 0x1b041cb86f2883f) (w 0x15063e0854489cb 0x1d0c2a085030d81 0x29400c87c1083e 0x9e409a82a70fd2))) (q (q (w 0x169437742a98552 0x339c5288734883f 0xa9c3f480a50032 0x4d415487090da6) (w 0x140e29d86908553 0x186a213c135084d 0x4d469745419982 0x4a609a81288b2f)) (q (w 0x169604480a301a1 0x172e31983970c85 0x1b0a337c13512f9 0x150638086e90a82) (w 0x25d2338c53b0d05 0x1f044b246d7987e 0x1bf609a89aa8dbb 0x137239fc13512dd)))) (q (q (q (w 0x4d409544dd826a 0x1d2604481168257 0x7723abc24d1301 0x4d4212476b803e) (w 0x19c633886fe884b 0x1ca23bac0ef1425 0xe141c18345072e 0x11ec1934777826a)) (q (w 0x1aac3528345098e 0x1dd2193c6950d46 0xaa4193877985a6 0x1de434c432788aa) (w 0xc9e22a82a9064e 0x16123bcc0db0255 0x4d400c477b8546 0x11e456e85f08f17))) (q (q (w 0x1a940af8be30b9e 0x1ef41e944798d36 0x13b435584790c5e 0x9e450e80190d4a) (w 0x1a541938455087a 0x6609a82a90d52 0x28740278c210aed 0x306427d82790d36)) (q (w 0xaa434a87e90032 0x29d200cc135064e 0x76422a8775021a 0xd84412404f864e) (w 0xf544fd410d86da 0x13c00c43d3879e 0xd9443486dc809f 0x222c1604479826a))))) (q (q (q (q (w 0x19240c8824d007e 0x152c36987270d22 0xc9c13c874308f2 0xd9443480b505a6) (w 0x4d402784550032 0xc9c13c877088ab 0xf3c1ed8c6488f3 0x13c23c8454879f)) (q (w 0x24cc33340198032 0x12ec23d8453021a 0x1bcc1b186ef07a6 0x334c2af82790e86) (w 0x1a6437683270dee 0x13e00c86810552 0xf3c229810d08f1 0xc9c1548699009e))) (q (q (w 0x4d41aa40198032 0x43605f8116809f 0x1f4a13cc03f0255 0x29c48742a9826a) (w 0xd5648086d0864f 0xd8e29885370e6d 0xd8c346852b0d1d 0x1b44279872c879f)) (q (w 0x4d41ba847487a7 0x4b21bac1350852 0x4d423b412d826a 0x4be09a812e88a7) (w 0x10a222ac1350f59 0x4d42384429826a 0xfbe09a83ee88e3 0xfb21f8c13507e1)))) (q (q (q (w 0x4d421543ed826a 0xe0609a83808857 0xdfa1c1c1350705 0x4d41c2437f826a) (w 0x11d609a8840870b 0x296223bc13512ad 0x4d44c54479826a 0x15de09a8a1e89e7)) (q (w 0x1dfa36ec1351531 0x4d405a4771826a 0x1dfe09a8890816b 0xb7a3c9c13514ad) (w 0x4d460c42df826a 0x1e7e09a8c688f2b 0x13123d2c13513d1 0x4d44d344c5826a))) (q (q (w 0x1eb609a88b08f57 0x347a3ddc135133d 0x4d469547bd826a 0x1f4609a89988f9f) (w 0x272a3e9c1351069 0x4d445747d7826a 0x129609a84a48fb7 0x26fa058c1350161)) (q (w 0x4d457e47e5826a 0x13c62788c5a826b 0x18b23fac0dd0255 0xfb217bcc2b05ee) (w 0x111c28647f78132 0x209604c83ee9023 0x261241ac31507dd 0xd1440848418322)))))) (q (q (q (q (q (w 0x21761a183809023 0x30d218bc31707dd 0xe0a435c12912fe 0x37c0274383862a) (w 0x21ce06d812890df 0x1a3243ac0290259 0x114a1b1c3630f16 0xf1c2d048798722)) (q (w 0xf2e1e585a0878f 0x316a2d0c3c11329 0x2204312487f89de 0x222e1b18c5a9103) (w 0x33e2448c40908e1 0xd8c3988a510586 0x316a44bc86d0d9e 0xd8c44b82d319f2))) (q (q (w 0x10433984fb05ca 0x1a3409f886d0d9e 0x178c03c80ab00ee 0x51404f860502b2) (w 0xe444488736912f 0x55404f8604915f 0x322244bc8970c4a 0x234031899b045e)) (q (w 0x3222458c0bd017e 0x294436748e18542 0x238615188e091df 0x100421b83250de9) (w 0x1ac06c807b0722 0x45464487390012 0x238417d82d90222 0x1e41354325803e)))) (q (q (q (w 0x2e9453e83d50a4a 0x16c644808d05b2 0x7c4708325045e 0x8bc65343258c4a) (w 0x45c16d82d91912 0xc9631283251162 0x22c608c874701b1 0x23de38b806d00de)) (q (w 0x10dc37a80e7025d 0x2447b811500f6 0x1a9c16c80a51912 0xa404989d505f6) (w 0x23451b48f791c2 0x23dc02b822f1912 0xb6c086899a91ef 0x1dc19288f7003e))) (q (q (w 0x52c30285e30c4a 0x225c322814f02a2 0x2244371410d828a 0xe441b383130f96) (w 0xf74063873700da 0x266c08e8117087a 0x1c5c116801f05b6 0x1cc41d388ee864b)) (q (w 0x29419b8cf90626 0x2435380d700da 0x234644822f0ef6 0x23841b18717011e) (w 0x2469f408f864a 0x238404780cf022e 0x12d4644408f864a 0x23840468111074f))))) (q (q (q (q (w 0x16c5c48c88896b 0x23c25a80cf0012 0x178c312832511c2 0x4f432281510296) (w 0x33a047c10d028a 0x42408282fb00b6 0x1b3c3e28a50820b 0x16f41c580b1114a)) (q (w 0x8ac02c805f1536 0x322416c82fb0242 0x33c06980090016 0x238439883630e2e) (w 0x41c04683a68163 0x2c647081050162 0x416068874700d9 0x22bc0348029025d))) (q (q (w 0x3341fd86e3013a 0x48421e807f020a 0x205c14e868d0112 0x8b400f82db1336) (w 0x2c606d87170162 0x1892083ccbb1911 0x5440a585e30162 0x2c6047810d028a)) (q (w 0x34040528a510e61 0x1b3c07a80f70d4e 0x18940ab85e30086 0x2c4322814101d2) (w 0x4340a28363011e 0x5544408644811f 0x4340478605029e 0x42c032408f828a)))) (q (q (q (w 0x42e02e81208163 0x436174803f025d 0x50214ec0e70de9 0x224068432580ee) (w 0x12d62768c5a874f 0x3222047c08f0e09 0xe0c1fc47c58532 0xfe60c887cc8707)) (q (w 0x257a3e5c1630279 0x1d3a3e6c3370662 0x1d3e0918c5709de 0xe3a40bc2471765) (w 0x1ec5aa438f8f52 0x111c3d547a981f6 0x22062058b848f57 0x12da0adc47b02b5))) (q (q (w 0x1e40a144b7833a 0x15462a88c5a912f 0xe12457c34313dd 0xc40954385862a) (w 0x21d643a821691df 0x3fe07f886b0d31 0x1e7e07083430f3d 0x21ae052855318b5)) (q (w 0x73a47bccfd0e4d 0x1d0a0e7c3470b5e 0x31fa1a3c5bb090a 0x1efc62d45af83aa) (w 0x243621e84729203 0x1a2248ac0290255 0xb12493c6df0a7a 0xb442c5492f85a6)))))))) (q (q (q (q (q (q (q (w 0xd24596493383a6 0x24de3c3838b071a 0x316a4a1c4e918b5 0x774160494589ea) (w 0x252e2a4894483bb 0x19e23c8c4f90f21 0x2a7a4abc0a50ace 0x1114286495b80f2)) (q (w 0xe3419885bc8a1b 0x98414249638716 0x65c3898bd11a1e 0x1f45f6828585a2) (w 0xa1614281d30582 0xa14687829710b5 0x7c46874285832e 0x9861308213036e))) (q (q (w 0x343a142c2851549 0xb0214bc2970536 0x9ec14b81d304c2 0xa12130c28504fa) (w 0x1ecc62d427b902e 0xb3c42a818884fb 0xa1613d81d30e26 0xadc14282110505)) (q (w 0x9840cd827b04c2 0xfbc65286368337 0x23c53342618f72 0x1a9213dc68d0c8a) (w 0x2fba141c6f301ce 0xa5e16182858f16 0x316a14dc07900ee 0xa6e34d829b151a)))) (q (q (q (w 0x20923dcc5370a29 0xcdc1d64817881e 0x14ce2998362875b 0x11ca412c34d1591) (w 0x1e0c37148558812 0x2596049802910b7 0x1c5c049809d10b5 0xfc604e83f090b7)) (q (w 0x250a173c2e710c1 0x2941b1872b1852 0x263c5aa49698d4e 0x59c443496b81f6) (w 0x25be42d8722910f 0x245a4bdcb210911 0x245e06780d3067e 0x2c24bec0ef022d))) (q (q (w 0x18408540b18206 0x42e20484528207 0x261638485b50da5 0x55467188190c11) (w 0x262e3848629028a 0x22a621c88a90875 0x316a174c2e90259 0x53c2ff49978e9a)) (q (w 0x1bfa4ccc63f0dfe 0x102c2e24847908e 0x11cc5d683ec8b8b 0x18242a38604933b) (w 0x269e3628702933f 0x2da4321863d0c65 0x18e24d4c6390c7b 0x20dc38149ab96d2))))) (q (q (q (q (w 0x76426b49b1967e 0x1bca4dfc70f136f 0x14b40e8487790ee 0x199627586649383) (w 0x2716350854d0e4d 0x1a624e5c74318b5 0x23fe35286ab11fe 0x1a6a4e6c55918b5)) (q (w 0x45a2a0c8650a82 0x1b5433e49cf80ee 0xb9c09749d38d06 0x2b441349d78246) (w 0x2dca4f2c0f513c7 0x17e44f280170816 0x1a642b381630dd2 0xc54136856f014a))) (q (q (w 0x226c46b49e5927a 0xc943f049e9808e 0x198c34d4325808e 0xc940a2815f0ee6) (w 0x27a448c8391014a 0x1eb4433477390c2 0x24c056801713ee 0x57c0a283150ade)) (q (w 0x2184136856702c6 0xe4449e804715be 0x21844f489e51232 0x27960528b468f5b) (w 0x1eb44f2829b104d 0x15cc2b780a50ee6 0xbc42aa429b90c2 0x11c56f826d0ace)))) (q (q (q (w 0x3dc46086988ee7 0x114a3d6c0a501b6 0x1eb441380ad0ff6 0x1eb41d186a48f5b) (w 0x57c0b185cf0c22 0xc9434d814502ca 0x29414d83430ee6 0x4c456f429b90c2)) (q (w 0x345c22941318266 0x1b0c0b28145167e 0xa6c1368c6302c6 0x15d440e429b90c2) (w 0x19a40af860d028a 0x9b4052865f0ace 0xb9433a82e50cee 0x1e2c3f188610536))) (q (q (w 0x3d4413429b90c2 0x197e43284728c1b 0x48c3b9c78b1705 0x594565429b8536) (w 0x1fee08580168f5b 0x121a0f7c49703dd 0x207645d83bf1582 0x230611782a305f5)) (q (w 0x200c11385491815 0x52c380480383fe 0x33a467185490c42 0x51416183b901e6) (w 0x33a21dccd111126 0x5540a586011032 0x224c0a286210e02 0x27942a4898a93cb)))))) (q (q (q (q (q (w 0x224c68883b905a6 0x12ae1b984aa8773 0x1e42460c16d1181 0x2943fa479185ca) (w 0x2796597829a8feb 0xa2a4dec9bd0535 0x2c8c14d428b86da 0x27be50d829a93d3)) (q (w 0x1dda45cc4f91171 0x14d42a847778956 0x27ee29a83ee8aa3 0xc5a420c53b1081) (w 0x11c5ea43178a72 0x12b643084ac8a73 0x9821e3c301078d 0x5f408f426187c6))) (q (q (w 0x22e617288b8823f 0x47a130c53504c1 0x169c00b411f844a 0x224c07d8d10844b) (w 0x27fe637868893fb 0x280e161859f086d 0x224c688854f0a26 0xf8c37388829417)) (q (w 0x27f439d8a0b075e 0x2602505c78b13fe 0x2ca2508cd1113fa 0x7fc5084a1b9a62) (w 0x224c553854e9423 0x66443a4a1d890e 0xb3c0c48803143a 0x2d416182c703d6)))) (q (q (q (w 0x282c2a4870f1422 0xee42b489fd013a 0xee63c589ff1a22 0xefc28980fb1405) (w 0x5c688854f1126 0x31ac38443b98772 0x22cc2cf85129007 0x33a468889710a9e)) (q (w 0x224c1e288930772 0x155c34943b98a9e 0x169c34748758d6e 0x1a2c59486829167) (w 0x27f607b88d092e3 0x1922505c0e10c35 0x151437444bd897a 0x219a508c7090d36))) (q (q (w 0x28762298d310dba 0x287e384854d0d35 0x1c1429988470945 0x5ec23945338dfe) (w 0x114c5bf417b88a6 0x34c422185f8908f 0xf8c22986630816 0x343460e85fa9463)) (q (w 0x28de5f482149467 0x29262fc80950d01 0x354069816d001d 0x294e2988c5a949b) (w 0x29b252bc1d515ad 0x2e2c37c4a598786 0x26163698735130a 0x1c9a52ec09508d9))))) (q (q (q (q (w 0x25fc37b45038a06 0xee462d4a5f8d52 0x17ac549864294d7 0x18e431f862d0c8e) (w 0x29de3aa854294db 0x1b443838b290e65 0x2a463c589c2950f 0x2a5633c853b0d41)) (q (w 0x16d61c085b5106d 0x169241bc0a3028d 0x313c31c45a58eca 0x2a8e22186d29533) (w 0x2a9e321803f0d99 0x2ab6374854b0e11 0x2ac631b854b0c91 0x1c92551caa30d81))) (q (q (w 0x136a55cc6d109ee 0x1c9a0f7c4d503de 0x1ce2560c73509d6 0x154c3464ac597c2) (w 0x53c52d4acb8cf2 0x2b36579869094b7 0x2b4e304854d0be1 0x240a124c2490d29)) (q (w 0xe5c3524ae981e2 0x173c2a685e695db 0x18442a6862895e7 0x114c1ca844895fb) (w 0x6dc067444988e6 0x2c0603c8073056e 0x1912588c7e71181 0x191c41c84790eea)))) (q (q (q (w 0x21845f986391a1a 0x343258fcb110c92 0x2cc2591c63905a6 0x218462d4b2d94b2) (w 0xbec16a82a490c3 0x2c8c58f81450f16 0x2c8e2a78c5a963f 0x18e258fc22b163d)) (q (w 0x2c7e58f8b2f9a1a 0x2cee17d82a113b5 0x2cec16782d11459 0x51458f822b1622) (w 0x218667488609623 0x213a4bec08912f9 0x13ac3854b1f846e 0x2cee15082fa8e17))) (q (q (w 0x2d0e35284e90d45 0x18425a3c0e10851 0x306c34c80df1866 0x2d3665786809697) (w 0x2d46149878b0c1d 0x2d4e35f8b5b0f61 0x114c5db84450479 0x2d442f4423d88e6)) (q (w 0x113454e85e096a3 0x17925b9c1450bb2 0x2dcc2b38a270a62 0x173a5b9c78b0b9a) (w 0x128a408cb731022 0x2d020d6c1ad0352 0x121411f4b418496 0xed420b83fa96e7))))))) (q (q (q (q (q (q (w 0xed61da88ce970b 0x233e55d87cd0625 0x11e2196c32d0795 0x25744b043cb89f6) (w 0x64427c84a69577 0x237e27c88de894f 0x2c4a5c3c2cf1989 0x63460a4b13859e)) (q (w 0x7045d1418d9886 0x146c11b8c9c9713 0x2c2419e83129717 0x2c262218890867b) (w 0x23725c9c41508a5 0x9342a748dd81d2 0x299436c4b978772 0x124424686eb0e2a))) (q (q (w 0x7fc4cb448d914a 0x1c5609486448db3 0x29962fc854b0c11 0x2e6603d80771205) (w 0x1fc25cdcc770c41 0x1f642904ba1862a 0x151c2a586250c32 0x171e2b685c68fb3)) (q (w 0x2aee11f83c51575 0x17a43e588830c15 0x183c30d81cd0812 0xebc11f86270f16) (w 0x14641e1861700f6 0x2c225d1c0810a22 0x186c432840909fe 0x188c31486190c4e)))) (q (q (q (w 0x15641258ca30a32 0x2aec30c824d0c22 0x143c29483b50c2e 0x92e5d18517048a) (w 0x12be25781bf17b1 0x7061a081c10981 0xd060d9878b0345 0x2192260c7d915f9)) (q (w 0x74227fc43d1216 0x1884242861f0982 0x2bf2260c24b18ee 0x185e2a586190a42) (w 0x186430b84d303c5 0x316c1258afd0a96 0x18a45cd84c109da 0x159c0b18be683c7))) (q (q (w 0x92e05286110f16 0x1e2c14287a117cd 0xffa142c0a50c22 0x187c05783c30f1a) (w 0x78c2968ca31a7a 0x78e3118627050a 0x13b430f8ac70c29 0x18a43058c9709d6)) (q (w 0x1864311824b0f96 0x189431383c100fe 0x28c0b080a303c6 0x189c20489af002e) (w 0x271a142c61b0802 0x78c312852b16a2 0x92e12582850c4e 0x1306432834f09fd))))) (q (q (q (q (w 0x13a427e86150c42 0x189c30d862309da 0x78c3128629050a 0x1894125862908f2) (w 0x27f20f1c62703c6 0x14dc1b18719015a 0x92e298853d002e 0x1c64142c3b50791)) (q (w 0x121429e80170a62 0x9b43e0853706c6 0x1cb41a2850c8793 0x92c66985310792) (w 0x3a4651882904da 0x1b440a180f50d52 0x1f0429e80170f06 0x2b413685310e32))) (q (q (w 0x1f2a30bc53d002e 0xe141ff478d814e 0xa42b580ad0786 0x185c51f86d1068a) (w 0x5c29b83630f82 0x14c41e4872d0a7a 0x92e136824b19a6 0xad21c2c5310c8e)) (q (w 0x2e6424343c9838a 0x1e8613687c08c2f 0x3dc42680ad1555 0x1e41ff47d9877e) (w 0x12a628785130952 0x1dca287cd390dfd 0x23cc4ab484d8fc6 0x15b447548f38ace)))) (q (q (q (w 0x57c0b28b5f10ca 0x1dcc21088f3028a 0x2b524d7c78b0536 0x286428b49c782aa) (w 0x1ec09c49fd890a 0xd0c06d84db0422 0x27f41d78425084e 0x17c40b18b31090a)) (q (w 0xdcc24283e3014a 0xdcc58a41398536 0x4e24fec4850536 0x152c21089fd138e) (w 0x4e622189af0ee6 0x2a42e7815708e5 0x17c44d789530126 0x1dcc0528443138e))) (q (q (w 0xf8c05286a70d2e 0x6ec09882c49433 0x159c0ec8a4108ae 0x1dcc21081391432) (w 0x26bc3c5829b06e6 0x58c4e385fe8263 0x29409886a10ace 0x4c6221878b0ee6)) (q (w 0x5140b281630f9d 0x1e2c14d83730ace 0x21ec2f841398ee6 0x1f3e3c5867902c6) (w 0x19e45fd8293101d 0x2812407c0a50d52 0x1f2c2e7807f02ae 0x1f3c40780a707ce)))))) (q (q (q (q (q (w 0x1aa4352851b072e 0x1a9c3b9878b0536 0xa121f3c9af014a 0x1a7c35083e7090a) (w 0x29409880170272 0x27f461286248263 0x58c30f860f0bd2 0x1dcc210856702be)) (q (w 0x9bc4a942858f16 0x1aa434b851b0a86 0x1e2c33c80170ade 0x9be05286a7014a) (w 0x237409e80791065 0x1a840af826f01d2 0x29400b82850c22 0x9be09889af0ee6))) (q (q (w 0x1844142c15f16b1 0x4c4137813907cf 0x243a098c773014a 0xa6c1b9814300fe) (w 0x15b209cc773015a 0xf9c14d844302ae 0x29409c80410b9e 0x4c424d89af0ee6)) (q (w 0x50e020835e8273 0x173c1cc86971785 0x110c4d787730286 0x4e614d8139014a) (w 0x2c3c51b8b130911 0x2baa137c1d91196 0x9bc58a84890266 0x126c09c856708ae)))) (q (q (q (w 0xdcc3b984210262 0x4c64d7878b0536 0x29d45b8897b0375 0x7640998b15160e) (w 0xbb42c5413988ae 0x159c0ec81391196 0x1e2c14d83730ee6 0x29421081310d36)) (q (w 0x2b41fe4131935e 0x1d042008697062a 0x1dcc34d8443163a 0x4c4351829b068a) (w 0x4e605286a5014a 0x794017802d02e5 0x1acc44e89ef13d2 0x29438083e90bb2))) (q (q (w 0x219409889af03fe 0xa6c0b2842102be 0x1dcc3c581390ace 0x57c4328145153a) (w 0x4e42b3829b0842 0x177a016c7730f16 0x594098829b1022 0x1dcc3c581390ace)) (q (w 0x21940a2829b0ada 0x1e2c09c856702be 0xa6c2e384210ee6 0x57c4328165028a) (w 0x1dcc3c581390ace 0xbe01687030842 0x1a0c2fd832f0e0d 0x5ce14985988263))))) (q (q (q (q (w 0x162a0f2c4b50e61 0x12240ec8a4116f6 0xa5c353435f91f2 0x2045aa4297814a) (w 0x1a34172867306be 0x1ce401686f50f16 0x1a9c14d8373052e 0xbc39c402d814a)) (q (w 0x1a3417380f90dea 0x294353802d0f16 0xa5e445802d8e62 0xf9e2a789031149) (w 0xfa645280f9142d 0x59445280f916ad 0x2041f343e987d2 0x229407c83e908af))) (q (q (w 0x10c0b2813e87d3 0x13bc1f48c5a8adb 0x19cc01683630e62 0x4b4462896e87d3) (w 0xc43c5868d005a 0xd0c37e42218442 0x189454186f50876 0x11b404a860502d2)) (q (w 0xc43c5868d005a 0x1b3c38284ef028a 0x1f432286730442 0xfa402485e30102) (w 0x1cc22ccc731028a 0x1a32110c08f0442 0x1c122e3c78b14ba 0x6e42c2891b047a)))) (q (q (q (w 0x34c19f8401001e 0x1bd211ec717019e 0x1cac4b58bd31342 0x8f44708a730e62) (w 0x13ec04785c70c0a 0xc42cc82210d9e 0x191433985e30092 0x20403c807d07d2)) (q (w 0x217c62d403180e6 0x2384539854f0443 0x41a11ec02d06c6 0x41e0b6823d0c3a) (w 0x254016836304e5 0x8f41498736847b 0x1cc01881070c0a 0x1a3403e80790482))) (q (q (w 0xfa432282330f16 0x41e20487d68063 0x70a0a4c14911dd 0x70e5bd82eb05de) (w 0xb0c07d88a50fa1 0x1c8c25f81a50386 0x1b8c04986cf0f06 0x4a42778029007e)) (q (w 0x23c398812b0b4e 0xb438b81490bc6 0xc43c5868d0ce6 0x3bc20e41498e6e) (w 0x52601881490c4a 0x35c3b283c11259 0x9ec09686e30126 0x23c091802d0e2e))))))))) (q (q (q (q (q (q (q (q (w 0x1bd40048b6d0052 0x7143a780df0bc6 0x2dec17882eb05de 0xb1c398862505a2) (w 0x52406d841d0586 0x37e018878b0ce6 0x37c32281631035 0x1a3401682a881bf)) (q (w 0x1ce20a4c6050f16 0x10543a586250fae 0x181401887370e0a 0x23c06f81490c8a) (w 0x2ec40b281c68293 0x153c45280f9027e 0x13bc14b80290e2e 0x6960a486730e62))) (q (q (w 0x1894169875d0251 0x254018802d10de 0x1914047878b0d1a 0x1bd406f8605034a) (w 0x71e01688728387 0x70c0e38bb11301 0x25401480310e2e 0x23c367878b0d1a)) (q (w 0x5240d28645007e 0xc606f86050ce6 0x14fa06fc0f30839 0x1cc439c814989de) (w 0x19cc1b180310d4e 0x69648486f48063 0x70e3bc885d0875 0x1cc20e3c1d10e61)))) (q (q (q (w 0x316c0e8c72b09d2 0x8f62a7802d06c6 0xc411e80790329 0xb341de8030832b) (w 0x33e4312864501ba 0x1c12154c6a70e72 0xbcc1768085089a 0x3740188717161e)) (q (w 0x191439c82a9028a 0x1fd2042c6a70c4a 0x51432280850052 0x2d1a042c6a70c4a) (w 0xd0c1a886f5158a 0x1cac01880470716 0xaa6312829709d2 0x36c0708bb10de9))) (q (q (w 0x740e742ed8e2e 0x305421481e70026 0x3dc5d840138202 0x7fc38b80130dea) (w 0x1cac1768373028a 0x1df2009c031008e 0x4c21e8ac51136 0x1cac15480610bc6)) (q (w 0x1894166829709d2 0x4e01880470e72 0x71460a82ed12d1 0x11c3988013042a) (w 0x18941668cf90062 0x4e04287390d4e 0xa4023812b0c89 0x792030c031005a))))) (q (q (q (q (w 0x1534367802d06c6 0x10f422181a4810b 0x69642d81288203 0x198a0e7c061005a) (w 0xe8c63b872b0202 0xb41b185910e62 0x40604287050062 0x7b40de88e112f1)) (q (w 0x1ac17d8215071a 0x178c0b5804500d2 0x198c01883910746 0x193c16482cd0c4a) (w 0x40604281010e0a 0xb450681a50c89 0x1bd4030878b0d1a 0x40422684430c4a))) (q (q (w 0x21639880850e0a 0xd8c04281c70e45 0x21639c854d005a 0x3222080c29f0f89) (w 0x76454f8b2104ba 0x40447641a58062 0x25c04e86050d1a 0x1a9a080c0310126)) (q (w 0x75441d41c7810a 0x27408080290d1a 0xc401687150256 0xd7c01841018246) (w 0x79614b854f19f2 0x32220f3c3970e61 0x259c26d41ed844e 0x143437a4297927a)))) (q (q (q (w 0x86414b8343069e 0x1cc214bc031008e 0xa5c154c6cf09da 0xa5e0f281d103ca) (w 0x1c5c115808b161d 0x71414b86250062 0x1b3a045c08f010a 0x79439884ed0c1a)) (q (w 0x189214bc031032a 0x11c3f082ed02be 0x1a9c04580db0062 0x114a176c23d052e) (w 0x2e3c17686cf03ce 0x23c04f80ad0dc6 0x79c41382a883cf 0x22c06d81e50062))) (q (q (w 0x1f82045c2970d4e 0x4c3f041e782be 0x23c153808501b6 0x4e0188805038a) (w 0x65601881950c19 0x21400980db03cd 0x20140e281950d4e 0xaa4045808f0062)) (q (w 0x2ec4154401383ca 0x232c35380e70dea 0x1c5c2d3827b0052 0x19140f2808f0062) (w 0x216346823d0026 0x22e0f28ac70551 0x85446581c5038d 0x21404586e2832b)))))) (q (q (q (q (q (w 0x2fcc49981a48117 0x1bd20d2c23d0062 0x3740738625104a 0x1d9420c81a50d4e) (w 0x1c5c09587d50c0a 0x4c322808f005a 0x214371868d047a 0xdf422940858116)) (q (w 0x73a0d2c1e5011e 0x23c38b8bb1053a 0x71c0d286ce838f 0x21401488cb0d4e) (w 0x1914018808b0802 0x1e2c346823d0026 0x1c8c2758730810b 0xc2042c1e5010a))) (q (q (w 0x184045c08f032a 0x1c8c5ee84f70d9e 0x79404280db011e 0x1ffc0e7868c80c3) (w 0x1914047807700fa 0xc404280db0026 0x2454045406180c2 0x21406d8061111e)) (q (w 0x19140f2808f005a 0x4044b240618026 0xb438b812b0e2a 0x1b3c0098645011e) (w 0x1cc4275872309da 0xd3c0fa402d83ca 0x2c1c35380e70dea 0x4c322803103e2)))) (q (q (q (w 0x21601680db00c2 0x2c1c163825d03d9 0x36c030803103b2 0x1362045c085005a) (w 0x10e4106845109ce 0x189437a834f1762 0x22c35380dd01ce 0x19140188717010a)) (q (w 0xb406d80610026 0x7940e881e50552 0x11c59840138e0a 0xc6276886a805b) (w 0x316a030c52b18ed 0x2b4c62d40858a6e 0x23e074886c8117 0x40621f84411015))) (q (q (w 0x316a0cac4f50a7d 0x22ec00941a597f6 0x8ac0a485ec838f 0x98c06f82fb0be2) (w 0x526301860904be 0x5240e7c96d0a4d 0x1e2c2f786070a62 0xb640e74149828a)) (q (w 0x32a404541498292 0xbec46380df0456 0x1f24292853104be 0x113c2cf86070a52) (w 0x1e2c5fd85ef0292 0xefc36b4149828a 0x12d42fa41cf8bfa 0x14c407883c11206))))) (q (q (q (q (w 0x21f430085ef0c0e 0x73c009899f0a36 0x181c301860917f6 0x73e228843d0f16) (w 0x17bc29881450349 0x244a0d2c99f0f16 0x17fc2fa8045069e 0x13ac27685ed0c02)) (q (w 0x22a0e8c4ef09d2 0x73c0d283bf152e 0x2fec2f786070a62 0x180c0e881490f16) (w 0x1e3c0a6408b828a 0x3432045c1450116 0x17ec0a2808b0f1e 0x1f6c20083828117))) (q (q (w 0x13ec30183970496 0x10c03f85ed0bea 0x50409e80290082 0x111445b80ad1a06) (w 0x2fec2f785e91a1a 0x17e42fd81450f16 0x116c00941498116 0x17e45fd89cc834b)) (q (w 0x51430385310116 0x1c1a0e7c78b0bde 0x74632385e502a2 0x1b0a0f2c90316ad) (w 0x19a437f85d9006a 0xc6c09840359362 0x180c04c868a8263 0x11dc0d0847283cf)))) (q (q (q (w 0x17ec04c8b7e8343 0x1c0c0f3887683db 0x836264873483eb 0x1fda11ec5170025) (w 0x1a0212fcb33075e 0x245213dc62d15f6 0xa5e32383730536 0x126c14b878b1615)) (q (w 0x1c1a14bc0f501b6 0xaa6313829d8296 0x3bc07a8647052e 0x1ffc45986e4852f) (w 0xaa414b8725135a 0x1f407a80ef0c8e 0x191a14bc0db00ee 0xa6c0148047025a))) (q (q (w 0x91c15f42ed86e6 0x862179cb63052e 0xdcc14d82ed1292 0xafc11982f30d1e) (w 0x84a10cc29716c6 0x23c438c829716e2 0x1d9449688d4857f 0x2c0406a81450802)) (q (w 0x27404a86e50c0e 0x9dc03980810e32 0x162c163823300f2 0x191c0db83730536) (w 0xa5c0d9818b008e 0xafc0cb868f11e2 0x86404e86e481ab 0x191c56b82a9132a))))))) (q (q (q (q (q (q (w 0x1a3c41381f105ae 0x91c03c80811692 0xa5c2c582c715ee 0x29d41e740d581aa) (w 0x5ba0dbc0d5032f 0x251c3d386bf033a 0x35614b80d5036e 0x1f043d880af16a5)) (q (w 0x7c60b787a6836f 0x3540db819d1682 0xa5e1eb89b28433 0x1f42c583fb0a26) (w 0xf3c3df83c300ee 0x65e0cb82198432 0x65c4a3819d03e1 0x65e10c80d5036e))) (q (q (w 0x303c06a8ab918b6 0x34943de41f194ea 0x59416981630e0e 0x7c42b382e7028a) (w 0x354123868f0b16 0x2d8c16241f1858e 0x29040f8421983b2 0x4aa10cc1d90432)) (q (w 0x3bc14ec627053a 0x3d432380db0052 0x86407a87730432 0xb9c3c5868e8433) (w 0x1b9469289c6857f 0x279437b8b550782 0x58c38386270c0e 0xa43c5856702be)))) (q (q (q (w 0xafc14d83730e5a 0x7c41088aa485db 0x7c612380ab0ffe 0x10407a82ed0bc9) (w 0x7c215fc219057e 0x284c59141f181ea 0xadc53542ed87a6 0xf4c07a82bf05da)) (q (w 0x1a3c1c28219008e 0x230a176c12303e2 0x1bda179cb550102 0xe1417682f3144e) (w 0xafc39681f10d1e 0x11c36880f50246 0x1e4c00941f18432 0x2d541e083c50dca))) (q (q (w 0xf4c15f872d01f6 0x29d400942ed8432 0x1e9c0b783ce867f 0x5bc0ad8b2c82df) (w 0x65c0db81c50422 0x1cb417686f70da2 0xf4c15f8c5b0432 0x56e10c82ed19ae)) (q (w 0x15520cbcb5b0025 0xfdc1ff8513052e 0x1efa0dbc24d0786 0x8440b781b70f16) (w 0x2b6a0b7c15b01aa 0x5be0ad816f0f16 0x144451189b31425 0xaa214bc24d047e))))) (q (q (q (q (w 0x35415d8a67083a 0xbb6372878b0d1e 0x284c3ba80db0539 0xa76126864705da) (w 0xa74190848714b1 0x7c415f82190052 0x36c20e429d82b6 0x27409689d70552)) (q (w 0x934323878b0d1e 0xa414e81b70dca 0x6220dbc1f1057e 0x91c140829f0532) (w 0x27404b868f0c0e 0x1c92140c0930e32 0xa0437288e709e2 0x7c432382bf0e5a))) (q (q (w 0x2e5c06a821103a6 0x6dc245816f02b6 0x744096416f8432 0x56c022816f0c8e) (w 0x56e01482bf03e2 0x2d20b7c16108e5 0x152430441b7953e 0x152436541f18c02)) (q (w 0x4e435542198da6 0x23da09cc0a511b6 0x148c36d428188d2 0x52c36e42999502) (w 0xa7e4168012853b 0x150a15fc54b0da5 0x290c32342ed86aa 0xd8e1df801286bf)))) (q (q (q (w 0x4a121c2430025 0x148c0094245848a 0xe0e288801286fb 0x4a1dec5130025) (w 0x140429243bf890a 0x936126801287a7 0x4a1f4c5010915 0xf0c00943c5878a)) (q (w 0x93e280824e8787 0x1222228c9110025 0x2574009445b8a02 0x12164b0801288d3) (w 0x4a244ca810025 0x1cf4009448b8ec6 0x13c65578012897f 0x4a286c5210025))) (q (q (w 0x2c6c009451192da 0x145e55080128a27 0x4a290ca130025 0x2eac00945239552) (w 0x149e280871c8a4b 0x4a2aac50117ad 0x2344009459192b2 0x10be21780128b33)) (q (w 0x4a2e3c81f0025 0x20f4009421f843e 0x17f651780128bc7 0x2a3a302cca90025) (w 0x140467c460d8a02 0x18962808c828c3b 0x4a322c5011901 0x14041e7423f847e)))))) (q (q (q (q (q (w 0x6600c8012879f 0x4a327c7750025 0x118c00946698f02 0x19ce3ab801288c7) (w 0x4a1aac50106a9 0x2cdc009468d9066 0x1afe2808c508d4f 0x14ca367c7ab0025)) (q (w 0x207400945338a02 0x1b6e28088a48daf 0x4a2a7c5010a9d 0x14045654287850e) (w 0x1b9652c80128dc7 0x4a37acb870025 0x1f6400946fd9626 0x1c565b980128e0b))) (q (q (w 0x4a254c4a90025 0x1404246433d867a 0x1c5e61f8012891b 0x4a38ecaeb0025) (w 0x2e1400943b5876a 0xf9e28083e68e47 0x4a395c501108d 0x2f3c00947319576)) (q (w 0x115e28084568e6f 0x7b2147c28f0025 0xa5c00941ed8a02 0xd1e1a38012852f) (w 0xbb2009c2990025 0x323c62d42998a02 0x11fc385831285db 0x1ecc3a181ef0696)))) (q (q (q (w 0xbc64686c283df 0x284223fc7090dd2 0x1c22280c70309da 0x1cfc385c6e9005e) (w 0x119623286e88e73 0x2f1c520845b0e39 0x76407a8af71266 0x1a423a5c8f90e7b)) (q (w 0x14823a7c681005e 0x153c62d475785e2 0xbca3aec3cf0f66 0x1d723b1c74b1242) (w 0x1e2c4f187630e72 0x58c0b281450e96 0x198c23f47398eae 0x32c4d8876310ca))) (q (q (w 0x1d5c1f483cf0e72 0x1e2c0a2815f02ca 0x1ce607a88b70e96 0x2423abc36316a9) (w 0x3141ec810f04ca 0x14841e183fb0106 0x14dc05688b7049a 0x3163c587e28123)) (q (w 0x2d62087c0f71579 0xf3c62d4265828a 0x1d7636d8c5a87b3 0x1d8e37484090ded) (w 0x15ce2b984f50169 0x19dc05a802f0ccd 0x1dd659a86f08ccf 0x22123bcc52b1269))))) (q (q (q (q (w 0x52c32047818052 0x5543eb47938c42 0x1eae23986828f4f 0x1a3c42689eb08f1) (w 0xe7e1cf84528f7b 0x31c23dec7bd0d21 0x11345df47c5860e 0x1d7629a875c8f9f)) (q (w 0x1a444f584790d1d 0x53c53d47d192ae 0x8a402082168fb3 0x54453d42298332) (w 0x52c31647f78d06 0x201630787e30d06 0x203e18683dd122d 0x1bd432e89c90cf1))) (q (q (w 0x1efc57c822b0d16 0x3643b287d1002e 0x1ac34880b10226 0x201403280210d06) (w 0x29f2032c685028a 0x33c1178b1700ee 0x2be2058c805028a 0x1940588113811a)) (q (w 0x196402814500d6 0x2412058c0891009 0xf3434082fb0212 0x5c34783131612) (w 0x2c406c8765066e 0x1a440a286850d06 0x174402836b0722 0xcde16c8af880bb)))) (q (q (q (w 0x1a1406c87470206 0x18c0898805028a 0x20140a2806500ba 0x22c403b80ce80c7) (w 0x514342805d0162 0xcdc0d7405d900a 0x196402814500da 0x1a440a287d10349)) (q (w 0x19e421b86810c5a 0xbec4ea82c9022a 0x1dc341806500ae 0x174402809f00f6) (w 0x18c0a280cf01b2 0x48202bc8050112 0xa8c57c8b17020a 0x20140a286850542))) (q (q (w 0xef202ec0c90186 0x7c02e406380fa 0x17602b8805123e 0x15c402801f123d) (w 0xa8c58b89ce80cb 0x19405f8805028a 0x51402e83a700ae 0x5143a44057900a)) (q (w 0x1764028b17100a 0x2b8c40087bf0a85 0xbec14680cd07f6 0x1dc03f807d162e) (w 0x1a440a2868f00ba 0x15402c8009100a 0x2c5c402405580ae 0x273a02ec0570012)))))))) (q (q (q (q (q (q (q (w 0x30405e82fb00b6 0x15c402805d028a 0xe44400847080cb 0x247c116806907f6) (w 0x1543e8807f01a6 0x45c032843d0d06 0x2c60a2805d100a 0xd9c18983db00c5)) (q (w 0x1a1448f822d00d2 0x203c20d4069828a 0x1a1403f8069149a 0x1a60a28805022e) (w 0x1c8c189878708c1 0x2405880690032 0x201454d805d00aa 0x19402b800b0d0a))) (q (q (w 0x7c48f891680ab 0x51434280550042 0xbea02ac065100a 0x51404680c715f2) (w 0x247c17d4065900a 0x154090801f00b6 0x51402b805d00ca 0x1fdc2e64055900a)) (q (w 0x1f64341405580aa 0x5a02ac0550bde 0x2f0417b4057948a 0xefc47c405d8126) (w 0x1a6533801680cb 0x18ba058c47303d9 0x184434c869b134a 0x282c37440bd802e)))) (q (q (q (w 0x3061728c5a817f 0x622063c4e10ac1 0x32648b82a10546 0x1ee2081c3311111) (w 0x54c30d411389de 0x7b661785d90bf6 0xcde30c814b0dd1 0x1662089c5530225)) (q (w 0x8fe0e3823f00f2 0x229c32e43a78d0a 0x1b5c6208029174e 0xc4c1a4834d0cfa) (w 0xc5419889eb07ae 0x18b41ff8591077a 0x87c07b807700fa 0x1a1433484370686))) (q (q (w 0x1543d5433186c6 0xf36198843d0802 0xe9c1b189550c2d 0x164220dc3cd0b22) (w 0x316a230c3cd00ee 0x1c745488acd0f82 0x24c02a846d0cba 0xefc33e868709ee)) (q (w 0xe9c056862d0836 0x11861e6859108c2 0x183c16689ff0565 0x121c18f86911536) (w 0x1a141e684bf074e 0x146438b42b38662 0x16441b186790566 0x11843d48461079a))))) (q (q (q (q (w 0xace20d83cd0b22 0x1a92198c25d049d 0x140436143a789da 0xc2c24a87de879b) (w 0x1186172874e8837 0x1b4225fc51b0399 0x25c433e44e18532 0x11e437b44f780aa)) (q (w 0x140604c89530df2 0x17d430483cb0c0d 0x1b441aa81cc8797 0x1a0a1aac50109f6) (w 0x200427b45019956 0x1586249841a89ef 0x17622e6cb8d0d85 0xc1c4f045c58b8a))) (q (q (w 0x47c0088b6d004e 0x16543834011842e 0xb601681b4860f 0x11c19280f51091) (w 0xbe617c8b7c836b 0x4fc23f81451461 0x14d44d880f50f52 0x1656465801715be)) (q (w 0x16540b289910021 0x6d410b8ae10332 0xfa401642f985f2 0x106a016ca410332) (w 0x6d40168189178e 0x1cf41f4402d859e 0x2cc4108858a8837 0x2ca414d42118836)))) (q (q (q (w 0xbe401682108837 0x58c40c41b5836a 0x8a407480108423 0x13c2008c22b0082) (w 0x163a17cc4990926 0xd3c26a449981ce 0x30f2278c4970926 0x13e461e43eb87d6)) (q (w 0x124c0c380b51272 0x1e2c24a81850302 0x165427489be8b2b 0x1c4c62d84970926) (w 0x1b1c2b083ea8b2b 0xf0427888090baa 0x321c376870f075e 0x165413f854b0a92))) (q (q (w 0x61c0c28181101a 0x3e41a988a887d7 0x19ac376815f136e 0xb94017856706e6) (w 0xc3c249829b16ea 0x20343c58685092e 0xbe0c381850302 0x1e2c34285310e31)) (q (w 0xd4c01783ea86a7 0x1a7c29f880c805f 0xbc389835309d2 0xfae0c08187030a) (w 0x2ad442281ef0ee1 0x1a7c24a83110616 0x604249802f05f2 0x285440441ef830e)))))) (q (q (q (q (q (w 0x124c52786ed03de 0x61467a8353061e 0x1a1411b8181030e 0x149c1f5870f0d3e) (w 0x6063c5802f05f2 0xbe40c080310d8d 0x1c4c1a9802f0d3e 0xc6373873a805f)) (q (w 0x60637984eb0ddd 0x109a0c2c1690231 0x17c20c3c8651696 0x17e20f7c62f029e) (w 0x316a17cc637029e 0x25fc340430b8c0a 0xfd420b8784861f 0x337c34d4311805e))) (q (q (w 0xfae30e8c5a86a7 0xd5402a894f0d05 0x15c21aac4610796 0xc4a1e5c6f11992) (w 0xbc3b24313805e 0x105e01788e487eb 0x622244c02f0911 0xbc3a34189805e)) (q (w 0x12560178a9a8927 0x210a24bc02f0f05 0xbc41844f1805e 0x15260178aaa8a4f) (w 0x16f228bc02f0a2d 0xbc0dd4561805e 0x165601789748377 0x2b222ccc02f0b31)))) (q (q (q (w 0xbc14445bd805e 0x118e01784628513 0x22c2082c02f0209 0xbc4b145d5805e) (w 0x185e01789168c23 0x24da32ec02f0f0d 0xbc5d84669805e 0xcf6017833c8cd7)) (q (w 0x9ba0c7c02f031d 0xbc467426f805e 0x4e01780128d0b 0x1692087c02f021d) (w 0xbc06445a5805e 0xbe017823e8193 0x316a11fc25b0a45 0x32843c586830496))) (q (q (w 0x294380870309d2 0x27e460f469f8d36 0x13a401480410b6a 0x9d22dac6c30e02) (w 0x294453818b14c2 0x1b1e3c586830d36 0x1b1c38180470b69 0x16d438146c781ea)) (q (w 0x1b1c09f86c70fc2 0x19b44018c5a8b6b 0x1c0c27483730536 0x22345aa46c78e02) (w 0x3e423f46e788fe 0x1a7c363866d0dce 0x1bb663b87008dcf 0x74c0da839b0dfd))))) (q (q (q (q (w 0x1c2c5aa82f3078a 0x1a7c39c80170dda 0x1b0c0b285d90e06 0x4cc01487090d8e) (w 0x4ce373866d0b6a 0x4cc3c588bd0d05 0x2942b3869a8267 0x4cc38184e918b6)) (q (w 0x1e2c380866d1006 0x1a0c17384dc8267 0x13a409988030f16 0x2ea179c7010e06) (w 0x2e61ae80b9065a 0x46c1b7822b0049 0xb24044811705f6 0x75415a82af01b6))) (q (q (w 0x2de2012c169038a 0x88c51684d1011a 0xabe0b482270456 0xad617d8b2109a1) (w 0x28b4046807703c1 0x8ac11182af855e 0xad60b482b5044e 0x242c21e8bf710a9)) (q (w 0x18e43238045002e 0x11c1a78b990b42 0xc7419d895e865b 0x5a4044849501a2) (w 0xa2c342890b065a 0xcb61a78b9909b2 0xcb42f5805d12a1 0xdcc14d862f046e)))) (q (q (q (w 0x136414586850f7e 0xd3c2e38b990b42 0x11c323878b0c5a 0x29040dd8b8080bb) (w 0x22fa02ec34f00ba 0x1761a7805d161a 0xa2e357809d0949 0xbfc3ca85730999)) (q (w 0x1a4c26188750606 0xcee2cf83bc865b 0x12541cdc0f10235 0xc0c2a988d28b3f) (w 0x153435e45b58602 0x12e625c89068b8f 0x129a34fc4a70cc1 0x14ec253c30305fa))) (q (q (w 0xbf434f46c78d6a 0x2204309469f8606 0x1acc35786bd0be6 0xb9c39c816302be) (w 0xc0c17f84c685cf 0x302263c6bd0d72 0x151c35e40c189de 0x13bc1728c5b0c27)) (q (w 0x1b9e33085370d72 0x1a7a253c4a70d69 0x144c358469f8ac6 0x1ad41df86bd0a96) (w 0x131c35b86e70d3e 0x1ae406086608a27 0x14f437286ae8183 0x1b1c35b83bf0182))))))) (q (q (q (q (q (w 0x198426386e70a26 0x144e3a086b2898f 0x1ac234fc5310d75 0x129a35ec4ef139a) (w 0xb9435e802f077e 0x1adc34986b90cc2 0x16d4263869f065a 0xcb626386930d3e)) (q (w 0xcb4357853d0181 0x30626386930b8e 0x10ca196c3bf1155 0x277c35d44a7877e) (w 0x1ae435a830305fa 0x9b417385668607 0x171c34942e78182 0xee2263c0c100ca))) (q (q (w 0x184c2638875049a 0xb9c34944c78606 0x1e434642e7814a 0x171e41385b580f6) (w 0x1ac2309c9430d6d 0x209c06d80f70856 0xa2c25286310126 0x131c060830105fe)) (q (w 0x1a4c2be86308517 0x2b42f986b10d66 0x125c18888bf12b6 0x26b41908ac70182) (w 0x1aca180c3030516 0x11431885d1026a 0x30435c8301008e 0xc0c1458ac70802)))) (q (q (q (w 0x30428986ac8183 0x184c35c82ff05fa 0x30617386b9098e 0x30209ac3bf005d) (w 0x1e2c33d40c18d3e 0x124c3f640c18182 0x394095428b958e 0x16544ec40398072)) (q (w 0x187416380790102 0x3ec2a786db069a 0x187446c86db0c3a 0x13c32442e78db6) (w 0x36c07980f90c52 0x13e30e85470db6 0xbf630e88d90db5 0x11b417fc14f0e11))) (q (q (w 0x28c2ca4301812a 0xf0418086090607 0x2d43c5869113b2 0xd342b4861d03b2) (w 0xbf41a786d305ce 0xb9e2a3854f0db6 0xd3c1e0810f121d 0x192436d854f05fa)) (q (w 0x1924056854705ce 0x1142173c54705ce 0xf5412842fd869e 0x5f452b425187f6) (w 0xf561e383ec8603 0xc5419085c1002d 0x18a40aa87088857 0x514075882a894b))))) (q (q (q (w 0xbfc32440eb8fd2 0x3ae25280eb05ff 0xe0a252cb971a21 0xee41df86a70972) (w 0x9cc13a82330316 0x111427242738a62 0x1222222c47308a6 0xed61df83c3076a)) (q (w 0x125a1e6c8290799 0x199a25cc0170126 0xb942f7446188c2 0x1a3a263c5750bda) (w 0x23ec33b451385ca 0x2d7c0f187e305ca 0x23cc0b2815f11d6 0xb963c5886916ca))) (q (q (w 0xb9617287390ee5 0x15a63c582111385 0x1a6c3548d1d1451 0x19e435585690be2) (w 0x1e2c2b780a505ca 0xb943c5813885cb 0x1dcc39c84608ad3 0xb963c582e50ad2)) (q (w 0x17c435584bf0d51 0x29433c82e5002e 0x1e2c09c82110f16 0x2fe443344618ee6) (w 0x20dc29b0836 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1769950939722104838),(8,69821923163833995139154065),(9,1058472920119418994),(11,1753174),(12,995415378846400626),(18,4766821871689413671331264314433586),(22,571992982654906598875582423155),(23,124259512541298),(24,14362312793),(26,8486430111096808144983),(28,3357663239872708861963),(39,698125569925505049),(42,12214255649),(43,963886326854443033),(46,71032915284523647419891742),(48,4612231017211802509374),(49,134154512719986),(50,1058472918575865970),(51,102815008759953),(52,963800558974787598),(66,549502383840280631),(67,7869792829053270832868158572011542),(69,986406526094942232),(71,113810125070481),(72,7932942212246935625783),(77,117570471175457090184601610),(82,516155),(84,788217356233130129),(88,4422095177876302606050569509855264),(90,11677450286),(92,1115163859590176738422176077900127124339113990),(94,65894353213217240288542775),(95,981870487116668955),(96,67),(98,1302582),(99,4612235508164629856301),(100,66800678579997442506408084),(101,127008761372879),(106,932347938948333688),(111,120409074057373),(117,8043748758235224743961),(127,65893320060388338852683798),(128,117269494288334069109948482),(129,127008157278374),(130,4482848325663525781442146834940040),(131,4612231007314452414493),(133,544988887064903712),(134,355810211166109718),(135,1040451924875534486),(137,517976083514449967),(143,6457139636505010118798),(148,279240771163602966),(149,279240771163602958),(150,279240771163570190),(151,279240221072211982),(152,69519949927283933579821103),(153,128654605803616),(154,1058472920723677298),(155,4501415414540529909791),(156,119859251167295),(157,87421711753358),(161,11745353873),(163,6789108968389319205000),(164,7932802596809591758872),(166,86871620321313),(173,102816082419832),(176,945838393240854617),(183,7748308117429081047072),(185,6604479378817808588825),(186,549504033443430435),(188,117570471193471488694116358),(189,7600761199081552543776),(192,126458467835994),(194,8117274542246364086412),(195,539798078008911636023046979615),(196,12081004712),(198,2474701579602850766449388749643802),(199,12684951709),(201,10847144907794660253702),(202,563014831788482607),(203,1035946125620854898),(205,102816619552880),(208,65892213201728762660192288),(210,37783138157505163148353567),(211,4169428084752130891790),(214,4353927053985890902057),(215,56825306493165181198278796),(218,69823362131477731657113715),(219,8670811985640677687342),(221,12685107368),(224,1908873),(225,4442367671264627556832459066957838),(227,1017933926738837618),(228,14942159963120948469775),(230,544999332425162777),(231,7932784559315566731288),(232,86871083253793),(238,8633923006042299809964),(240,55616786528941771532173456),(241,1277980),(242,581898014901191381109397733520),(243,819738702582046743),(246,85772108693537),(247,6862900447730471485473),(248,128653062004760),(250,65893172468450493094101079),(251,119859250684016),(253,1941645),(259,14630740088),(260,15436021871),(261,8671005662968670707854),(262,504435597214212125),(263,15704481912),(264,14698143897),(268,128656685883470),(270,117655865139289),(271,120960977428594),(272,1053937978504560702),(274,963800558974787610),(276,1040427732532715665),(280,128658297176175),(284,34456821090472030252384262),(285,8486430117692468551751),(286,124258908258418),(287,124257230561394),(289,102816485367922),(290,12148170866),(292,113262180917326),(293,10671284279),(294,12550824050),(295,837769598330101875),(296,995413729242972310),(299,4612235508163488981045),(300,170161456621576387110593497139729249402946),(303,64685316559993786662838297),(304,65893172495472089247703110),(306,118208171581473),(308,7600896314768699547663),(311,1058472368820052110),(313,571965477083424347134368342038),(316,2914864812663677116442),(317,65893320177534707198853142),(318,1053968764830138430),(319,810742502201974899),(320,69521277962247903201845262),(321,981886980864598043),(322,14429708445),(323,990912329042026610),(324,8670956116774760267930),(325,1040453024387555530),(327,8671010163818981802098),(328,788217906391629969),(331,15168135282),(332,62264144353707224063393848),(333,639039),(334,563003285104222237),(335,1062978720179241074),(340,85769960300575),(343,250477234773065033166076296379399830372382),(344,127008761389254),(345,986406528108871734),(346,571983915194674084552383864862),(351,113257952796750),(362,12550840477),(367,5940540711204524138526),(368,810742502202245148),(369,129207382008013),(370,14429347903),(371,14429413491),(372,211686776753012750),(374,927808601366970415),(377,15704907872),(379,963870386419859479),(380,8043492068447883051041),(382,8670956121173276180594),(383,86869740363801),(384,8671005642625155195053),(385,995413729243398297),(386,14794739153262386675778),(387,14630715485),(389,8375605502877427974206),(391,65893172049582187274821654),(392,8006855315719552426126),(393,14228750536),(395,463919145969901590),(396,12027736546106405347334),(397,1035927976296177703),(402,113811198836895),(403,8486470663288825045145),(406,71032915284523648158122098),(407,4464503913093844484121),(408,851282596369686643),(409,117655999504470),(411,981870486713802783),(413,995410979054829682),(414,1058472920589369458),(415,102815746965618),(416,15436406921),(419,124808395112559),(424,1058466322915647630),(425,837748699420696607),(426,539804123523435406459977523247),(431,711652310518538270),(433,120410953375858),(434,12550660253),(442,302090920856209824533436432410),(446,134704470073458),(447,495439944778072134),(448,495439944778072078),(449,134155586650226),(450,7986405406),(455,1053962173465280654),(461,8117553784115428565140),(463,508960090112991264),(467,102262031114298),(470,119311039037584),(474,129208120172658),(476,15704932475),(478,134154512908402),(479,129208120270962),(481,14430134386),(482,14698569842),(483,247616118444883924500302872582),(484,770182610449481754),(485,8634058069495463477280),(486,981897980948168800),(487,12214788211),(488,1040455772025569327),(489,16443408499),(490,160629894423112263086584494646779462107142),(492,819722210109145150),(495,102265185591326),(496,1058459725644046478),(499,945869731537051763),(500,15705333875),(501,837734409595371582),(502,531473140380483606),(503,531473140380385302),(504,4353823459647710224415),(506,119311441690777),(508,299617156988200271333158215727),(523,968389382297403545),(525,529885490529480938684680757280),(526,102816283861146),(527,1035947773277429850),(530,549489738181656650),(531,549489738181656602),(532,549489738181591066),(533,8523328116583991533599),(535,16375799922),(536,571996609764109536384212213782),(537,8523413693780991590574),(538,52780652257309),(546,8043708210992822616093),(548,1010196854678518973768973959200),(552,986406529451376754),(553,53332220182560),(554,508960090112598033),(555,932343539492151411),(557,15436898419),(558,436899747228549137),(559,544988886527975456),(560,12483190847),(561,69823546729544850863652978),(562,8634058124470977789978),(563,8043212794139332829198),(564,1017933926604423282),(565,3210012709596625575950),(566,355810211233259542),(568,53332488683600),(569,53332488683552),(570,563014832325771326),(571,508960090112655377),(572,563016481593212990),(575,1053962173397516384),(576,194621209362531),(577,194621209395299),(578,124259042738290),(579,15705358563),(580,1058472920253874290),(581,1058473471284658290),(582,981902374430728293),(585,14832836817),(586,121510733349021),(587,1040449725315334286),(588,4243160997508596293663),(590,128655075237994),(592,7342335626572550955106),(594,1917051),(595,71032915266509249380204658),(596,9003060573691461648498),(597,15704383567),(598,8634058124475138752542),(599,127008761127078),(600,8560329705973257412745),(602,549504033309188158),(603,1040455772025577647),(604,1040445322906222615),(606,711647914283884559),(608,129206509076573),(610,563014832191529019),(611,100067235586072),(612,562982392370028573),(613,36876296268389995665547306),(614,36876296263881447094837295),(615,69519654657793659587223614),(616,851272699154243614),(622,819722209773486142),(624,7600590046352189800504),(625,1040450824827379878),(626,981897974974726225),(627,15906472108),(632,986403230916870298),(633,265729972281516054),(635,117661570089014),(638,309521584070648515997811310680),(639,13557268573),(640,819705165866516512),(641,126456052023415),(646,120410080764018),(647,1035911484024758359),(648,120960977182834),(649,100063611707439),(650,67078129041467),(651,71032915275520298536501362),(656,103366643630194),(657,124257230536818),(658,124256894992498),(659,986402131404865678),(660,16443408564),(665,70730646467704150381297702),(668,70730646931632093517963423),(671,68727396483131),(672,8634058124477018112096),(674,563014831990071355),(676,8523382168583801094294),(679,15704481907),(680,517974436394754110),(682,66528306159728),(686,56826044448500371395133588),(687,14832845001),(688,121510599155912),(691,102816552321087),(694,113810125045905),(696,436899747497443360),(697,11677851755),(699,549499633517707319),(700,1751936541212622854),(701,1035945575932575886),(703,1823994135250550790),(704,1842008533760032774),(705,62264992930953464291868719),(706,842274297200484505),(707,14647165200672710262850),(708,297135834677144667480610062360),(709,12617998506),(711,517946946456313882),(712,986407080079573106),(713,995409330659524750),(714,995413729243398294),(715,927825092632346656),(716,986406526230118514),(719,8080574727575089422484),(720,1040451924875927702),(721,122408351372412926619615298),(722,7933018773990558343304),(723,391843406298734618),(724,15052993570294320398402),(726,262473514573395310948597170186),(727,1058442131310518414),(729,4612167936026263920666),(730,129208119648370),(731,4501523500931586908202),(733,15705161839),(734,986399382491603098),(735,14564376781),(737,4243165518152532975642),(738,684626314170916880),(739,71032915230462858631528562),(740,1035941176207663182),(741,927828391167139870),(742,963883580156223566),(746,4239479217460481894408915371786376),(749,810742502202146832),(753,927828392308236318),(763,4243021385370123362333),(766,86869069914142),(770,124806247628911),(774,981870488392040508),(776,995414828620832910),(779,66800678634040638034854036),(782,12483256435),(786,102262836715616),(789,4169401060405050335257),(798,8043708244528531243038),(802,837756400364838942),(807,103366643654770),(814,116562259992721),(815,981870487184015392),(817,53332488618016),(818,563016481458937915),(820,8523382166934332252302),(821,1058466322848104590),(822,974944),(823,265729972281491478),(824,126456051982432),(825,1053945128820097138),(831,126458199982199),(834,1058466323519627468),(838,1058472920119394418),(843,117660227149882),(851,1058473471284396146),(863,16443449459),(866,963853890657984601),(871,53801811172329814988398618),(874,4612194978517702271008),(875,70730241089731879131857010),(876,1035894992423862319),(877,14630740083),(878,563003285104230429),(881,837769594504372278),(890,102816485163122),(894,102816485294194),(898,1040451924875534450),(901,14630518847),(906,129208119681138),(910,1058448728514576498),(913,968391028141899890),(917,65894352893423178737778710),(920,15168397426),(923,100616455315570),(924,118210050777247),(927,8043708241233151008800),(929,15436726383),(930,1035906536960811024),(933,129205167055007),(934,15436464239),(936,126451421356128),(937,126454038577241),(938,10201464921),(939,8634062633025789968498),(940,3357699267022003896351),(941,932357836364963985),(942,981847948068053054),(943,837722313356206107),(944,119311240405144),(945,119852807954519),(947,544999334170386520),(948,8486484160886587252763),(949,8633859946850014077069),(950,1035907085978312785),(951,711647912471961630),(952,63229301415995),(953,1294399),(954,128657491091546),(955,8633513125693006331918),(956,36574249303446723945619494),(957,842269898684211353),(958,1058466873409683663),(959,63229100089406),(960,113812741693455),(964,981886981669904411),(965,183),(966,118208171557017),(967,120410952958111),(968,463901001410535466),(969,8633787881006215995425),(971,981870488190722141),(972,87971601817742),(973,702640713217220636),(974,10738720910),(975,914281307998478365),(976,15436013623),(977,8670739917045080899614),(978,563014831990071358),(979,563003285641076761),(982,113810125013137),(983,128657491705979),(984,15436791927),(985,15705358447),(986,711654513232969761),(987,120960977617055),(988,549502383840256055),(989,517972786858672175),(990,119309226369078),(991,14362787959),(992,15436529783),(993,8634058125027579388063),(994,14564303000),(995,98967925956720),(996,16443408569),(997,87421510426774),(998,1058466323519627465),(999,4612231017210728374301),(1001,4501523518525920698394),(1002,436879402505281550),(1003,563003285641101341),(1005,4178562661588183828366884579508286),(1006,968361891486441614),(1010,8080583716078418067488),(1011,103916399476766),(1012,14631256187),(1013,86322065391674),(1014,1040449725382910154),(1015,4464621029226963206169),(1016,436896997308817433),(1017,129207784276138),(1018,265729972281516046),(1020,981888633891168346),(1021,963836847220981792),(1022,113261912449102),(1023,1040432131183337622),(1024,117659958714422),(1025,15704481888),(1027,563016481593065532),(1029,14315123807345938333762),(1030,98967590600828),(1033,100066162303006),(1034,113260301770782),(1035,4464643538427195088921),(1036,120407261962393),(1037,102815075917977),(1040,927828394320977935),(1041,120411020517526),(1043,932341340804694166),(1047,5866749241205663326232),(1050,896281202939060246),(1051,7932928700348474990728),(1052,128653464559646),(1055,391843957598208031),(1056,463901001544753174),(1061,981870487116439579),(1063,562999985160208413),(1064,14430150809),(1065,15704383591),(1066,544988887400505376),(1067,8486340030308973068315),(1068,65289705903524282327285908),(1071,15704899695),(1072,1053929182143037470),(1073,128654538301536),(1074,14631010397),(1076,100067236364351),(1077,64878904459323),(1080,101717040799896),(1083,65890700424590733704093718),(1084,114905475383328),(1085,544999333096251417),(1086,4612235521361185693788),(1087,549504033309048879),(1089,396364601467789343),(1091,65289410557456870878118033),(1096,544988887400505424),(1097,15705260155),(1098,86869271273502),(1099,98416962257038),(1100,4612231017210325721117),(1101,120410684514446),(1102,563012083009683516),(1103,7600896314770914394139),(1104,837756402579406875),(1105,6309335972843526832202),(1107,1053944579131490446),(1109,8670987648569691291822),(1110,1040455772025569454),(1111,7489927596308643373082),(1114,4464643554371321651225),(1115,118210050654367),(1116,463901001343385614),(1119,1058466322848465038),(1120,103365435662481),(1121,986391134678106271),(1124,8523413689382676512911),(1125,1058448728581857422),(1126,1058445978594369566),(1131,120410617757855),(1132,120410953302203),(1134,116009215451293),(1135,8375353290849712988198),(1137,4464643520833666670617),(1140,120960977617083),(1141,819750799357239312),(1142,1040432681274695830),(1144,96218677321870),(1146,7785075503138874343474),(1147,126458467934310),(1148,129207784399023),(1150,69521609981137527501488166),(1151,8043618164839402651680),(1152,963870384003596350),(1153,1058466323049865370),(1156,129207382008015),(1157,14765744330),(1158,121502545149984),(1161,1040449725315760270),(1164,936862535503962271),(1166,1040418382992457758),(1169,118211594494102),(1170,4612231017210728341529),(1171,1053959972763656298),(1172,134704738697353),(1173,118761685475478),(1174,120410617782426),(1175,102815746990234),(1176,3837386685927263756335),(1177,12550791341),(1181,1058472916629209118),(1183,1044962121573064870),(1184,1103448437078818872),(1186,549504032906395695),(1188,6161743979463571816470),(1189,563014831788507183),(1190,711654512695975969),(1191,8043600124601765904416),(1192,36574359754197344811425814),(1193,517963990832963606),(1199,1058466322915647686),(1205,1053962723153895598),(1209,71032767710572707816292511),(1211,481918149437308975),(1214,6936818032816577257612),(1215,409860003831472150),(1216,1053945129088696474),(1217,4612167953620597465117),(1218,1053962173397565454),(1219,6715326477547937726490),(1220,2914864804417272758289),(1221,120406993240097),(1222,4464643547774855872537),(1223,128657021952174),(1225,70427603630808318149271692),(1226,1040449725517127830),(1227,1035923579995078718),(1228,1035914785915191329),(1229,101166680875153),(1230,542264285204920222572702072854),(1233,986376289995956366),(1234,3579078225698190778397),(1235,117657945636953),(1236,981897979067891742),(1237,119857371389982),(1238,127008023109787),(1240,13825605713),(1241,16443408573),(1242,7748434238013682426006),(1244,36876591447815424607707186),(1245,563003285842886688),(1246,436897546594680849),(1248,549505682576826430),(1249,102266796490815),(1250,126456320450662),(1253,1035941172181123134),(1254,531485235276660795),(1256,37783396492999086157029405),(1257,62266394888008314709786656),(1258,842274297200484497),(1259,247715023680618510),(1261,56826413414915290053197854),(1262,118208171548814),(1267,4353949547791886106646),(1269,119309226336310),(1270,87421510402081),(1272,8117414171977224265882),(1273,4612217503663067455550),(1274,4353683833214512390166),(1275,4353868498943659786262),(1276,1053962723153674399),(1277,517962341498273814),(1279,128655075270710),(1280,3578947591070816616470),(1281,9039890999897346162842),(1283,508950193568473105),(1284,35667112144808293027143702),(1287,7489887057315329925199),(1293,64683139718089551261589536),(1294,7895909108658951815200),(1295,12483256416),(1296,102262836715632),(1298,65889999335702848554131485),(1300,37783396506510983275405337),(1301,1022385842474016842),(1302,810742502202261534),(1304,8043465016612877893664),(1305,711654513232322591),(1306,3210012722241076453390),(1308,8486430102296889712670),(1309,8485961694400807108640),(1310,517946396499173398),(1312,1058472918575866025),(1315,100616052662426),(1316,8043600154838469697559),(1317,129207784677578),(1319,1058470171944542412),(1320,4501537040870077489214),(1321,549505682375163959),(1322,3209981183849343959065),(1325,3579060206901097914393),(1326,2914833287466285522969),(1327,8043618151640900821014),(1329,8154420235271450837128),(1330,119856968982552),(1331,391843406298734606),(1332,990895282853224588),(1334,1035927980457787422),(1335,972895731106177177),(1336,8375371313497579864114),(1337,129205167038618),(1339,5608355198841587105848),(1340,16443449524),(1341,12214255646),(1342,8117414155484147122321),(1343,8634098642579275219111),(1346,120960977617053),(1347,113257751445536),(1348,222108463186019),(1349,127008761258150),(1350,1007712),(1353,4464621029226963197977),(1354,1035930181091385402),(1356,927828391099752463),(1358,508960090381475872),(1359,1058448728716075162),(1361,981897974974750798),(1363,927828392173494287),(1366,14630740064),(1368,119857371635742),(1369,129207784661199),(1371,8375353294700285845542),(1375,56825896815999337094086801),(1376,15436054639),(1377,4612231017210728382493),(1379,127008090284239),(1382,102266796204086),(1383,111611974123661),(1384,4464630033127280664598),(1385,102264782938136),(1388,96218408689806),(1390,10671595673),(1392,102815008759950),(1394,123615100291544634567647238),(1395,436896997979717657),(1396,1058466323049865373),(1398,837722862441324602),(1399,936862535235526815),(1400,6715173337014974275610),(1401,102264246067216),(1402,1058459725644292241),(1403,102816485294234),(1406,102265051373596),(1407,128655075172406),(1409,113261912383542),(1410,4612185971318447603792),(1411,1058449279075868826),(1412,4612231007314721300560),(1413,1035927981598785678),(1416,6899870500373311791134),(1418,8670987648019868377263),(1420,553996086655254608),(1423,4612203982416274448413),(1424,1040428282691272873),(1426,7449870383),(1427,1053921486031511568),(1428,508960090113040416),(1429,3357586662186302021646),(1431,711654513232322590),(1433,14362542169),(1436,8375664084311025746090),(1437,846776247560437913),(1438,118208171557006),(1439,113259362132049),(1441,128655343607866),(1442,119857237205085),(1446,8043618185727237677083),(1447,711654510547968025),(1448,702645112874147868),(1450,1053962723422486682),(1452,118208238706845),(1454,15638143144),(1455,100067235856447),(1456,15638143161),(1458,100067235987519),(1459,644062579161038879),(1460,981871586695684126),(1461,846779545021571226),(1462,53199082463666751791022216),(1463,13825335403),(1467,4353868498392762753046),(1472,120410080772283),(1473,12215107647),(1476,15637545097),(1477,309521584070639497802768932919),(1480,115459191160925),(1481,544988886594748441),(1482,109412682432649),(1484,129207314800791),(1486,927841585306673206),(1487,1058472371437658223),(1488,896269657999597593),(1490,65288783476248604570755208),(1491,7600878300365559554063),(1492,85770228736031),(1502,126457662529583),(1507,124806650757288),(1517,126452159619177),(1522,788217906391285776),(1524,129207784317098),(1529,129205234262191),(1531,86871888756769),(1532,4612194978516896579613),(1534,851249057170874460),(1535,5829734140473732726814),(1536,127005338452137),(1538,8255332464),(1539,1040418383730794526),(1540,810742502202212376),(1541,1053941280395296874),(1545,8486430115490425069607),(1546,549472143847800858),(1547,128658296397871),(1558,7600617066851046457376),(1559,702645114417979425),(1560,517946396499173414),(1563,126456320352314),(1564,98967590600800),(1566,1035926881885814886),(1573,15435948128),(1574,299617156619161784526542594073),(1577,539805937133561809179447034001),(1581,67078129041470),(1582,128656685785135),(1583,309521584070648515997811302488),(1590,644064778452729887),(1594,128655344099469),(1595,563014832191529022),(1596,4169401059855294529565),(1598,8633913992795529773222),(1607,13825335343),(1609,14362214489),(1610,981870488190181403),(1613,65889999335705049120899103),(1616,128655343706208),(1617,100066028085276),(1622,12483256432),(1624,74054565611136138632970388),(1625,66196547657538609962229900),(1626,1053944579131293735),(1628,128658095792295),(1630,6789208051429613404296),(1633,128657491189872),(1635,14630740080),(1636,1053962166686457949),(1638,126456051982451),(1639,6862891410292029530143),(1640,36574359938868021761269782),(1641,119858982215770),(1644,1040455770951762088),(1645,702645112270495777),(1646,128655343706218),(1648,12483256427),(1649,86871888592929),(1651,12214829175),(1652,128653464657950),(1657,981886983952359454),(1666,7986872375),(1667,12214788208),(1668,1035927980054863896),(1669,981886985562972214),(1670,711654513232846881),(1671,98967590600816),(1672,15704998011),(1675,927825092632322126),(1676,981886981401468955),(1681,83571206004825),(1684,927827291655610446),(1686,85769423954013),(1688,963853891463290969),(1698,86868868063262)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2573322 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12fe2f089a71379 0x4cc25f841b1435 0x58c0b281450536 0x1e2c230856702be) (w 0x116a20dc2e50ee6 0x23e45838a73005a 0xb943b980f90836 0x102c22a402d88c2)) (q (w 0x2d9426388eb16be 0x159c0b28017005a 0xb943b9878b08c2 0xb4518870a805b) (w 0x5140b281631362 0x1dcc00b84610ace 0x1e2c14d837305ca 0x58c0a28a1c805b))) (q (q (w 0xa6c1b989b102be 0x1e2c39c856702ca 0x1e2c5c1874b0266 0x2e4c28986748267) (w 0x131c0b289b116be 0x159c0a2813310d2 0x4ce3c5829b06e6 0xb4172c3bf0e61)) (q (w 0x11561e28b548837 0x3dc016829b06e6 0x1e2c09989c30836 0xa4c3f7869a805b) (w 0x19e435282110be2 0x270c354802d0d42 0x294099878b0272 0x1e92052cc5b005b)))) (q (q (q (w 0xe642e24133805a 0x40209cca1d02f6 0x11cc1ca80390136 0x84601680c108a6) (w 0x14842c5847d1145 0xf8c4d387e48537 0xb459543958e06 0x331c07d82fc8733)) (q (w 0x1ed4174441b980a 0x2a7c05a8aa7083a 0x2b403b80a30c86 0xefc20d81970126) (w 0xb460283c3047a 0xba666186db049a 0xac220dc79708e5 0x75c2c542b18642))) (q (q (w 0xd3446c42d785ae 0x11f63ff80b488c3 0x12fe2dd85a10f65 0x190c5a780950cdd) (w 0x169c37044c78d4a 0x188c10686428a27 0x3ec07886a5046e 0x316a106c68b01ee)) (q (w 0x136a2b3c02d1442 0x1d0c1a783c98792 0x8dc51080db0f66 0x1e2c34580fb0d4a) (w 0x1a9451087b908b6 0x136e3c5868b01f6 0x1a143be836706a1 0x71c2c88197090e))))) (q (q (q (q (w 0x71e03f807d00ee 0x190c06d80290a26 0x136c3c5868b01ee 0x3dc32180db0256) (w 0x52c3814351805a 0xd441b3c6230c86 0x8321a8c0f701e2 0xd4403e80770ffe)) (q (w 0x1b844d686cc841b 0x4a404e898909b7 0xd9c1a8864301b6 0x1e2c34580f701e2) (w 0x2b6405a4569805a 0xa44d686d7154e 0x4a404e87f50dc2 0x1a94321807701b6))) (q (q (w 0x3c41b3862301f6 0x17843c5868b01ee 0x1f41a887150ad2 0x9e426d4569805a) (w 0x83409480b5013a 0x36c3c5868b0ad2 0x3c41b383510c86 0x1a2a106c02d01ee)) (q (w 0x136e68283518f16 0x1cca0cdc19b1301 0x1cca2b4c401116a 0x180c399829314ee) (w 0x190c0a787028adf 0xef428c856e8aeb 0x136c2cc80a300f2 0xef22b7c3c5041a)))) (q (q (q (w 0x221c06c80790f92 0x15f6005808902d6 0x1f1c687801f0209 0x5ac15082a30186) (w 0x170653c83bc8187 0xbec242822b0615 0x185c03c85c105b2 0x224005857d0186)) (q (w 0x2672061c02d02d6 0x5ae321809d0aea 0x30c2f0815108b9 0x1254656816b0c06) (w 0x10f449684db089e 0x190c1e2820d086e 0x15bc64987030dc2 0x188c1b384f28187))) (q (q (w 0x27435280c30617 0x30e2b786e10c86 0x83421b843d10a9 0x1c0c39986e1078a) (w 0x1c8222ec68b0ade 0x1b345aa83170d1a 0xc9442f89008aeb 0xf1410685751206)) (q (w 0x1b8440c8603081e 0x1e4656802d0e66 0x9b4106813d0126 0x30e0a280c30ade) (w 0x1172176c2ed0169 0x1e2c345826d0186 0x93450183bc8187 0x30e10683c50186)))))) (q (q (q (q (q (w 0x9b64fd837b08a5 0x26c4207c6dd0e69 0x5a431181450e06 0x13cc311445d83c2) (w 0xc2a0b3c14502ce 0x59c067800b0b3e 0x274321807900e6 0x1cc22e80a90c86)) (q (w 0xcc434586a500f2 0x30c127825b02fe 0x288426d878b05da 0x59e01686e10186) (w 0xb430189510e65 0x8cc26d868b03ce 0x59e3c581670dc2 0x20403c85490e85))) (q (q (w 0x8340b38c5b0663 0xb40618a2109b6 0x136c25f8c5a82cf 0x240c0618a2100f2) (w 0xb4040820d02ce 0x23b40ce84ae88bb 0x1a940ca8734897f 0x5a430b41958e52)) (q (w 0x1c0c649816b0c06 0xc2c321416b8dc2 0x10dc49686a502d6 0x1e2c3458643013a) (w 0x65405a88270dc2 0x136c3c5824f04b6 0x59c481807900e6 0x11740618081041a)))) (q (q (q (w 0xb41104167805a 0x83448184db02d7 0x6644648216832b 0x1ecc14d424f844e) (w 0x1ca41a1824f0e42 0xadc590827c849f 0x24cc6878227049e 0x115c21d84db032a)) (q (w 0x240c1f481670482 0xb40618081041a 0x23a403c8594832b 0x59c1068081125a) (w 0x7940b2813c849f 0xbb20f2c08100f2 0x2045aa84db03b2 0x28d213ec02d041a))) (q (q (w 0x7943218aa706ce 0x796016820d016a 0x79426b8a4108b5 0x343c273827d125e) (w 0x24b412080c314e6 0x2045aa82470d16 0x65412786e1041a 0x7960618c0502ce)) (q (w 0xb425584fb036d 0x299c06f8366836f 0xebc6498882849f 0x209c4c7427d8dc2) (w 0x29c4455429b80f6 0xebc0618a2109b6 0x66e123819a85db 0xf9c26d89030441))))) (q (q (q (q (w 0x91e01680c3041a 0xf9c110c4db0441 0x1dc2185c9030186 0x83448187210f66) (w 0x229a22bc6a50186 0x91c25b819d070e 0xfa421d819b08ae 0x66e061820d1206)) (q (w 0xb40618a210441 0x88417689028443 0x30c3528237041a 0x299c0a887028443) (w 0x209c32183c10dc2 0x91e2f0807b041a 0x11433586690f65 0x91e10683bb048e))) (q (q (w 0x229a176c42d0a4d 0x62c259442d9292 0xc741c682770672 0xbb421c83490626) (w 0xa433583e90f66 0xeec06184db048e 0x8344138643013a 0xb41e086e100f6)) (q (w 0x12fc3bf8720848f 0x19ac1f4872900f6 0xb401480c3041a 0xbb413e868a85db) (w 0x1ec41386430782 0x1554399427d841a 0x8dc12380a485db 0x30c26d86a51442)))) (q (q (q (w 0x1a2c127878b0d16 0x209c321827d0f16 0x1b84040807b041a 0x19ac4c742478782) (w 0x93e123820d0092 0xa6c1a787cb0729 0x1b8403d820d049e 0x2d9c321427d8782)) (q (w 0x263c3d683670cd6 0x1b843c580df0d16 0xce65b3866a8537 0x20403d820d0535) (w 0x9f214dc2470782 0x83414d824f13da 0x91c110424f80f6 0x8863c5868b049e))) (q (q (w 0x91e016820d0616 0x209c02380930859 0x834110890309b6 0x30c3528237048e) (w 0x28f4061424f805a 0x22430180950d4a 0x83411081670106 0x1cca13ec24f0c86)) (q (w 0x180c13e829b8526 0x88410680830112 0xa6c301408382ce 0x7cc1158ace84fb) (w 0x10f45fe811705f6 0x5a421d84370e66 0x91c061828d04fa 0x1bc10682210e6a))))))) (q (q (q (q (q (q (w 0x20c0498a3d0106 0x292037c6a50186 0x228426340838f66 0x91e3d9851483e7) (w 0xf9c12380cb0a25 0x2284352890307d2 0x93c321806f06ce 0x30c106822109b6)) (q (w 0x1a2c110819a80df 0x65406f406f80de 0x2b0c399419b80de 0xb0c16487350e06) (w 0x30c0cd8623032a 0x30a037c06f041a 0x8340db8c5b180a 0xb403786cd09b6))) (q (q (w 0x136c2b3419583ca 0x11f20cdc0c3032a 0x272a0dbc743191e 0xb42bb4221805a) (w 0x1a2c13687d4848f 0x269c04b814f0f16 0x1b8432186cd0c06 0xeec18940978e06)) (q (w 0x93e24a843705c6 0x274229837907dd 0xa8c1508d0e84db 0x2c08180d884fb) (w 0xd9c044824f02d2 0x8ac10981d504fa 0x324c13681510bc2 0x190c366820d0316)))) (q (q (q (w 0x30c04b87030dc2 0x2d42dd874309b6 0xb4037819b191e 0x1a9411b809d04ee) (w 0x30c0ca86e10c86 0x6da081c02d09b6 0x2842b381b7805a 0x136c04b81030d16)) (q (w 0x794061819500de 0xfdc1768568812f 0x1a2c0f98495063e 0x152418180af0c06) (w 0x66c3a18437125a 0x136c10680970782 0x25e0ca806f0186 0x24c0f3810f0dc1))) (q (q (w 0x1bc0cd8743012e 0x2ac0b381b68143 0x25c037819b032a 0x2841498a3c8157) (w 0x65435280c30c06 0x28605587330d16 0x284055c09f0f95 0x1cd2057c20d012e)) (q (w 0x111c39a40c3909e 0x3a431180af0de6 0x7dc62d41038156 0x59e016853d015e) (w 0x1d3442f8b1f0e29 0x1a9405786f302ce 0x55c3d685e082cf 0x265a0cac7030c46))))) (q (q (q (q (w 0x7dc01689dd008e 0x2ac4d680af01ea 0x1e2c34586e10496 0xe443cf89188337) (w 0x1bcc39a81670cc6 0x188c05780f50d4a 0x3a40ca819b0d16 0x1e2c0818703013e)) (q (w 0x1c542dd41678156 0x14f43e98c5b0e86 0xb40fb80db0de6 0x1c5418a8776832b) (w 0x1fc379819707fe 0x1cca0cdc6cd015e 0x1b840cd87350f9e 0x58c0a08029032a))) (q (q (w 0x2bc07a86a5013e 0x1a2c05580e90c46 0x59c38181030f16 0x5060ce87368207) (w 0x1c0c37086c513ed 0xc5419086e103ce 0x40c05785bb0f86 0x180a0b3c1410ad6)) (q (w 0x2f920cac6e115ce 0x1c0c0ca814502b2 0x40c3018167076a 0x6563f886e082cf) (w 0x1b342dd8379076a 0x50434581030c06 0xc840ca419b82ce 0x180c0cd8aef062a)))) (q (q (q (w 0xe440a0868b0206 0x11ca0a0c70302ce 0x1c0c0a281678eaa 0x8f20cac7030f2e) (w 0x1e4056857b09a6 0x654074882700f6 0xc94023878b1616 0x2bc0a087430f66)) (q (w 0x57c20d40e98206 0x40c1da86c5028a 0x3a43a6885f0e06 0x336c2394141815e) (w 0x2e8445641958f2e 0x1b840a08a470d16 0x181438a83b50e06 0x180c074874d10be))) (q (q (w 0x57414840e98206 0x269c3c581f48283 0x3a408180af0dc2 0x125c1a587b282bb) (w 0xb3439a419b8716 0x1bcc31180e10b1e 0x2d439c82850d4a 0x57407480af191e)) (q (w 0x386016878b0d16 0x8dc14280c30c45 0x57407480af0de6 0x1fb2061c78b0d16) (w 0x20416384d30ec2 0x2b1c4ca8433076e 0x3d439c874d10be 0x1e2c0ae80ad0206)))))) (q (q (q (q (q (w 0x30c35240e181c2 0x269c0ca40c381c2 0x273437940e18e06 0x1e2c345824b005a) (w 0x2420aec0c3015e 0xba40618c5b01ea 0xb40ae86a5015e 0x1074070409186a2)) (q (w 0x1e2c0f38953049a 0x1bcc04886e1134e 0x1a9407a8103015e 0xb4626409182ba) (w 0x190c55389d68187 0x16ec15887b281c3 0x1ec03c85c082bb 0x224004814701b2))) (q (q (w 0x169a0cec17f02d2 0x24a20dbc5e102a2 0x1dc0a380d30b7e 0x914135837d18a6) (w 0x6dc0ce818f1a1e 0x269431181690112 0x1a2c05786f30e06 0x24432186e10f16)) (q (w 0xbec03b855c836f 0x5f44cd82db03c2 0x188c0b48089036e 0x2bc3798703134a) (w 0x190c370878b0d16 0xf6c29441b78122 0x1f403f81e5877a 0x178400f8121022e)))) (q (q (q (w 0x9f40c785a702a2 0x5a40db82a30542 0x1c0c4d286230112 0x1e2c34580af0de6) (w 0x6de04886430dc2 0x6dc301814f0b4d 0x1c0c04886430dc2 0x4a20dbc78b0d16)) (q (w 0xac1d24129805a 0x161c04d85b10072 0x304016843f0202 0xf846618c5a8057) (w 0xe8436685e10336 0x114c1c8802b08be 0x24c37987110cae 0x4ac016802906b2))) (q (q (w 0xf0c04983fb07ea 0x341c09480950c06 0x190c05787030e66 0x6dc3c5868b0122) (w 0x11cc381402b805a 0x1d6c267402b8056 0x29a400c8561132a 0x1bcc491878b1a0e)) (q (w 0x17840108735015e 0x28c1fd83f502a2 0x53c30181b70786 0x244321814b0c46) (w 0xb401581450e06 0x63c13e819c8337 0x1784311819b05b6 0x53c0a8814b0c06))))) (q (q (q (q (w 0x1c0c04886430056 0x66e05183fa8057 0xf0c01584010eaa 0xb4102402b836e) (w 0x6de0168202833b 0x4aa096c02d0259 0xb4097412b805a 0x79e0168274825f)) (q (w 0x9da0f9c02d04e1 0xb423a41f5805a 0x80e01689f283ef 0x2802102c02d08f1) (w 0xb4528420d805a 0x9d6060857e84e3 0xc1213bc0c10b01 0x304405427d8182))) (q (q (w 0xa4606085a8850b 0x214dc0c10af1 0x30412c40018182 0x2d601680b484b3) (w 0x11aa158c0c115c9 0xb463b42e3805a 0xbb6016832e85d3 0x722181c0c10b45)) (q (w 0x30404d41c98182 0x5e606081788137 0x8e2182c02d0f75 0xb44e042398182) (w 0xc7e01687da8617 0x3fa197c02d0861 0xb42a840ff805a 0xd2e016894a8693)))) (q (q (q (w 0x13721a8c02d14a5 0x3042244359805a 0x636060818c86f3 0x70a1bec02d10fd) (w 0xb44a241c3805a 0xe8601684b4872b 0x40213cc02d04f1 0xb409841018182)) (q (w 0x18601680608263 0xfaa1d2c02d07b1 0xb43ae43b7805a 0xf6601689008777) (w 0xe205cc0c10171 0xb40424039805a 0x3060168272810b 0x4a2016c02d0db1))) (q (q (w 0x11b405a427381b6 0xf8620e8c9487b7 0x93403b80af0056 0x16621f3c0910c86) (w 0x36c1f043eb81f6 0xf9c1f5824d0056 0xf84048864287c3 0xf9e1e1899487c3)) (q (w 0x1963a180650b75 0xfde59781231465 0x334220dc52f102d 0x13a43bc442d8a5a) (w 0x30e29680c28863 0x6d221dc52b0149 0xf8c05841b58e72 0xf8e2b980a48163)))))))) (q (q (q (q (q (q (q (w 0x279a21fcc170149 0x27457f4447813a 0x153c05244499072 0x117668880a488af) (w 0x2bcc1ef8151143d 0x182c36e864888d7 0xdec1f744758c72 0x2ca439a437b825a)) (q (w 0x11f61b1843688f3 0x12ae2cc80f119c5 0x4840c289b300c5 0x237c24244b38112) (w 0x1d6c39380b50322 0x339c00c8361132a 0x843c584b30d22 0x1c2467181510bce))) (q (q (w 0x248c1ff8313062a 0x1c8c32481450786 0x29218ac2ff0c12 0x12ac18a436189f6) (w 0xb9c1d08734862b 0x1b4c18a873b0a56 0x48402c8610862b 0xa8404680d3019e)) (q (w 0x8bc116880d05b2 0x33449543a1828a 0x63c17d8117019b 0xe8403680090112) (w 0x8418681450cba 0x179c0a7860919c6 0xc54324870902a2 0x221c4288312861b)))) (q (q (q (w 0xfd467183fb00ea 0xc3617f8609061a 0xc342f381510e11 0x1fa4052430d8c92) (w 0xe8606d812a862b 0x1cd2255c0db0419 0xa409544b389da 0x12de3d880a4896b)) (q (w 0x29225fc8150149 0x1b6c05244c798ba 0x12e62d384b8899f 0x2e226bc5bb0149) (w 0x11cc229800301ca 0x53c05d81290faa 0x17d2001c415012a 0x148a05cc6d10526))) (q (q (w 0x96c61880bb877e 0x17c416c82fb051a 0x232c1fb818b0346 0x1e2c02a879d042e) (w 0x532072c14502fe 0x17d40728047008a 0x179c008814081cb 0x191a008c6290c92)) (q (w 0x24942f286d1011e 0x68c05d801103c6 0xa84276878b02fe 0x4627780b504b6) (w 0x23e02080470ba5 0x17820a0c3250ba5 0x5640a2814109da 0x51402087988347))))) (q (q (q (q (w 0x68e0aa81e30346 0x8ac10b80451029 0x20e4008864289b7 0x47c0c484d105f6) (w 0x205402280b30332 0x13ac32140118456 0x15426d80111332 0x68c0a683f70f16)) (q (w 0x5640aa80b3028a 0x351405a4011829e 0x2d42778090823f 0x53c008811f0347) (w 0x2b7427786030023 0x47e0a28325016a 0x17d426dc4ed0c05 0x20bc301413b8276))) (q (q (w 0x4408f813b15ba 0x178427685d2823f 0x4ee08f881502a2 0x13762f081510c85) (w 0x9ac03b8cb107a5 0x78403d80790026 0x51416c808d0542 0x7ec08b44f3829a)) (q (w 0x2246188715053e 0x173c109828d0316 0x88c49981d505f6 0x177c3c5805505b6) (w 0x54427585dd09d2 0x53426e84ef016a 0x176a0fdc11f028a 0x176a289c2a10546)))) (q (q (q (w 0x70465e44f389e6 0x16dc35383bf0a4a 0x7142e782c90112 0x6645908a4105f6) (w 0x144c279817f044e 0x5442ef85dd03f6 0x1e2c02a8565028a 0x2d427484eb029a)) (q (w 0x7ee08f84dd09de 0xa8c3d182370049 0x20e42b282271642 0xaba012c0b50bfa) (w 0x134415a82fb03d2 0x1024563863483d3 0x1745b484fd0802 0x7a41508a2d03aa))) (q (q (w 0x18fc3238649004a 0x2d40fd88390bfa 0x4ec26e84ef09d6 0x1540a2811f029a) (w 0x50405a40258f16 0x5142f084ef09da 0x78a02ec025129a 0x96012805d02ae)) (q (w 0x62202ec3250345 0x47e122807d157e 0xfc09dc3970385 0x68e04e8ad08283) (w 0x180c14985550a85 0xa620e1c68b0e66 0x2bdc13f41e989da 0x13c53981d91482)))))) (q (q (q (q (q (w 0x1922027c54f0c3a 0x78c52a863909fa 0x28407b80f109fe 0x28606d80b3069e) (w 0x205452a80f103c5 0x3dc06d804f06a2 0x28602783510142 0xd4414984ed09c1)) (q (w 0x70a0fdc537009e 0x14dc0f485370166 0x4b444a41c38526 0x11402381cd029a) (w 0x2840e1866b0052 0xd4404c80b30f16 0x20d419740a1809e 0x14dc04c80a107d2))) (q (q (w 0xc8429b84d68143 0x28400b804f065e 0x16842dd41c387d2 0x13c0e18093010a) (w 0x1a12027c0a1002e 0x43a0e1cac70f8a 0x13b4379410f815a 0x12cc55141cd8d82)) (q (w 0x238a0f4c1cd0886 0x26c0804299846e 0x196c38d803908be 0xa6c08042af8886) (w 0xdfc1c080070656 0xa12080c0390846 0xe404d82110822 0x26e13c80b48073)))) (q (q (q (w 0x191a108cccf0c5d 0x17c213cc607029e 0xa1616482d30932 0xbfa14dc0110149) (w 0xa6a15ac011040a 0xa6e0a78055070a 0xf7c558824d01bd 0x9e415a8d0d0536)) (q (w 0x29213cc78b029e 0x1e2c14d42b587be 0xbfe0a2878e8537 0x1fa42a583650c31) (w 0x55417f829b01d6 0xf0457440eb84f2 0xa6e29b83b684f3 0x14dc1be42ff854e))) (q (q (w 0x1e2c089805486ff 0x17c40d286088227 0x21c44cd41a58592 0x129c2ff44238f16) (w 0x2d42b984f90c02 0x27540d282fa8933 0x2d20d2c5f9045e 0xbec11584a786fa)) (q (w 0x69460482d90c06 0x1e2c02a86070a62 0x108c0a2808b0bd6 0x29940758d0d029a) (w 0x29920d2c0eb0116 0x17d2259c0eb0116 0x2943c584db0932 0x1e2c02a86070a62))))) (q (q (q (q (w 0xe3a24cc0eb0966 0x96c07283831972 0x85c0d882a504c6 0xdcc24c822b008a) (w 0x534075808b0f16 0x136c05241a5834a 0x181c29881a50bea 0x3ac259878b00aa)) (q (w 0x98e26d82fe834b 0x180c2ff84eb039d 0x17d2152c0eb127e 0x1540d282a504c6) (w 0x30240d881bf0f16 0x3ac0a68d0d0846 0x18040ec84a684c7 0x1824221851b10fa))) (q (q (w 0x98c0f7858b0c06 0x69414286db0a62 0x22c2fc85eb0c0e 0x3ac686878b00aa) (w 0x514604822f05f6 0x694142814d0846 0x22c2fc8d0d0bd6 0x22e3c5805501d6)) (q (w 0x136c27480e50c01 0x44c05a822b039e 0x3ac04581a5029a 0x22a072c0eb0c06) (w 0x343407281ef05aa 0x3960a48c2e8117 0x154089c537099d 0x22c5ac80e48293)))) (q (q (q (w 0x1502045c14501d6 0x163a072c197076a 0x2b43d680e5086a 0x1e3c45b869b017e) (w 0x99430d81530bb2 0x17ec3c58055028a 0x81435540bf8116 0xe1405240e58d52)) (q (w 0x54e44c81e281d7 0x1c0c37f8a8d0615 0x2fca0d2c707076a 0x28f40d241cf85a6) (w 0x1a6c2fd87070526 0x18e404a82f3039e 0x17ec3c5805507ee 0x79a0e7c0bf0116))) (q (q (w 0x81405d82638636 0x15438382930e12 0x13bc05f8639012a 0x19b40e780b50e06) (w 0x96c3c580550bf6 0x99604584231872 0x99438083b90729 0x30e416c82fb04b6)) (q (w 0x2d40a2866d0846 0xd6212dc08b039e 0x287c592808b0f16 0x73c05a808b13aa) (w 0x1b0c49f86fe84cb 0xd62142c4fb09f2 0x6fc0d88285151a 0x22c3c5825b04ca))))))) (q (q (q (q (q (q (w 0x30e20d8c1cf016a 0x6fe116822f05aa 0x19b405a878b04c5 0x1c04650839484b7) (w 0x154149870684c7 0x99604585fb0f16 0x19b412d83b504c5 0x6fc34d826505fe)) (q (w 0x18e4381809509de 0x17ec3c580550362 0x73c05a80bf0116 0x6c644980a48117) (w 0x22e05f808b07ed 0x292000c0010b55 0x22c0a641bf991e 0x6fc05a408b817e))) (q (q (w 0x241518836817f 0x33408241bf8116 0x62400f8a69035e 0xbec15080a30112) (w 0x6fc0a2808b019b 0x62082c1bf031e 0x1f413586bf0c22 0x17c2cf8a69022e)) (q (w 0x34c005805900b6 0xa8404680a3106e 0x6fc0a2808b0312 0x6fc0c78105045a) (w 0x28b40a58c3880bf 0xb9c052410585c2 0x73e02285ae837f 0x13a405a86c30e02)))) (q (q (q (w 0x1c0212dc4ef09da 0x69417984a507c6 0x1c0c671825b040a 0x4140a5866d0e0e) (w 0x696045805f1182 0x61e1b18187066d 0x6960d2805f03c5 0x20e427781cf0169)) (q (w 0xc020e7c643102a 0x1f3c44e8641123a 0x11344ed8211059a 0x8cc0f9425b8c16) (w 0x199431781d70582 0xe1449d863f0322 0xd2c3c941d78c8e 0x96c05a81bf03ae))) (q (q (w 0x18e4146864319c6 0x191c3c58055070a 0x6940e7822d05f6 0x22c4608105028a) (w 0xf0c24241a580be 0x17f407541cf90a2 0x338c1ef844d17fe 0xb243c5805505a2)) (q (w 0x17c3058639034a 0x75c3f382dc83af 0x35a0ebc1a500be 0x118430641f38146) (w 0x18438081f307ea 0x78c0a587070e06 0x241648ce305ba 0x41404582a3028a))))) (q (q (q (q (w 0x7ce02f81a503ae 0x7d212dc7930e01 0x17dc34d42638316 0x52c0f142658c36) (w 0x9940eb805f054b 0x1e2c02a81f305a2 0x75c0d282c900be 0xb741da830083e7)) (q (w 0x9963c5822b05e6 0x1c0414f88fd039d 0x287c3368395031a 0x1e2c02a81eb03f2) (w 0x1a6c06e86fb0592 0x2d427781d70c36 0x17c0d281f304ca 0x69402f82dd0116))) (q (q (w 0x16cc12d41cf8e06 0x73a0fccce30c36 0x73e0eb805f054a 0x4ca132c0a307d5) (w 0x1445b683b50e8a 0x8bc1f08265066e 0x78c0a5866d0012 0x96a028c1450116)) (q (w 0x52c336805105d2 0xf84671810503c6 0x69402f81cf05a2 0x1ba2028c1f303ae) (w 0x163c36783bd06c6 0xa9430d869b01ba 0xb243c5805501d6 0xebc0c3410599c6)))) (q (q (q (w 0x6963e78646830f 0xe140d285fd0149 0x1e2c02a86390c5e 0x69602f8ce303c6) (w 0x61c3f9801311f9 0x7e40c68c15038a 0x1bec1b3818309de 0x13ac08240138d36)) (q (w 0xed4133825d0dfe 0x2d411582f305f6 0x1e2c02a81450026 0xd9c04580510542) (w 0x1a6c16680dd0cda 0x338c0f181a50296 0x374166858f00be 0x338c0d2814b0d36))) (q (q (w 0x17c3c5805503c6 0x287c0a583de8027 0x4e02f801315fa 0xb9c55880fb0de9) (w 0x1e2c02a8385014a 0xbec11580b509de 0x4c1b38145059e 0x17c04580510542)) (q (w 0xa424b8a9881bb 0xb0405181c5033a 0x141c23d8cd8820b 0x2d40bf81050466) (w 0x14cc0e28be8820b 0x1bfc3a8831b0f22 0xb9c28d810508b6 0x1c1c05a84ef0436)))))) (q (q (q (q (q (w 0xed418d81b6820b 0x90c37e81dd038a 0x3740a5866d020a 0x8ac0f180b509de) (w 0x338c17d83670436 0x60c1508013059e 0x1540a2805f00a2 0x2b1a009c08b0f16)) (q (w 0x782028c4970622 0xa8402fc17f0146 0x2fdc0458145011a 0x5141cd40dd8026) (w 0x2424025410597ee 0x89c0d9821718fa 0x5fe0a281e1019e 0x5fa0c3c0a30115))) (q (q (w 0xb6c0c382eb05a6 0x4c5fb808b020a 0x173c09b85d6820b 0x4dc374417f82a2) (w 0x11c209bc17f0d36 0x4dc31c876f1356 0x84c3f482c9038a 0x6cc200877b05f6)) (q (w 0x78406780d3044e 0x4c5fb808b028a 0xfd41fd4137830e 0x4840c4807f0046) (w 0x4dc15182eb0236 0x2fdc0458145030e 0x41608280dd0026 0xa8c06781b905f5)))) (q (q (q (w 0x16945ca841682ff 0x1fc0bf81890046 0x51408d8121030e 0x3740098bf70116) (w 0x13641c584c68047 0x486567836b06e2 0x201c2c783531355 0x6760128284831b)) (q (w 0x1fc03e818d0779 0x14c4090811901b6 0x34c1fa8a7903a2 0xc340ed80490546) (w 0x2d43c58055031e 0xb4c3f482c9020a 0x2fdc01182db030e 0x51404580dd0026))) (q (q (w 0x4160ce80a48047 0x2fda08cc1d10a62 0x2b3c2de412181e2 0x33c0068121030a) (w 0xb6c0c382eb03c2 0x4c5fb808b028a 0x514011839b0046 0xff2006c01317ee)) (q (w 0x10640c380d1066a 0x2fdc0458145092a 0x462011c00d0026 0x4dc2c280b50fd2) (w 0x3c15181b30372 0x1e2c02a8b890abe 0x340098bf70116 0x1242c941198046))))) (q (q (q (q (w 0xef43d9843a8093 0x62403e83010fd2 0xe2402483f301de 0xa8c011878b0516) (w 0x1f240e885610926 0xdbc08b8a630832 0x2fdc00680d107ea 0x61c08c80cf05d6)) (q (w 0x514045801301ba 0x7542dd82048093 0x3740c481fd061a 0x2d40cf810481bb) (w 0x6436d80dd020b 0xdb415180230092 0x1e2c02a81d10a62 0x3406883f506de))) (q (q (w 0x61c08c80cf05d6 0x2d740458013028a 0x46406880cf0546 0x360458187028a) (w 0x32011c2710da5 0x61c08c80cf05ea 0x1922006c08b028a 0x12638485e702a2)) (q (w 0x2fdc04580890019 0xf0c031400d8026 0x1c8c3c685290027 0x18e045800d014e) (w 0x17c133805905f5 0xa840388013019e 0x1e340a287dd00c6 0x4e045800d014e)))) (q (q (q (w 0x15429b82e70209 0x22c15180130f16 0x55c047405996c2 0x40c1e681e304e2) (w 0x1ce4023878f15ba 0x14dc17387dd00b2 0x34009878b00aa 0x2fa02cc08b028a)) (q (w 0xfec02c80a90086 0xb9c3c687dd00fe 0x1e2c02a8537014e 0x514045800d0026) (w 0x9c42c7869480b3 0xbec031c3cd0592 0x40c0f0822d0086 0x1e2c3c780710312))) (q (q (w 0x1e3406d80a70fba 0x23e45b853705ce 0x2b7403882dd02fd 0x1e34053817d116e) (w 0x1e2c02a8059011e 0x514045800d0026 0x10c031826a80b3 0x2144081805f07a6)) (q (w 0x22dc3c7807100fa 0x5143ee80590542 0x22c006878d01b6 0xb9c3c580550a6e) (w 0x1e84052400d8026 0x10e66684568027 0x2d202cc1a903e9 0x28c0cb405f808a))))))))) (q (q (q (q (q (q (q (q (w 0x51c03b85d480c7 0x8bc004806d0112 0xb6c16c8c0b0546 0x254c3784071828a) (w 0x1e403d8437077a 0x33c200809314f2 0x454088810901b2 0x302c151800900e2)) (q (w 0x5c0a282d905b6 0x138c3654009801a 0x1d9c18982710e3e 0x67c135851907ae) (w 0x1e2c49384a500f2 0x33c394822b001a 0x1cb45d28401011a 0x51415082fb00b6))) (q (q (w 0x24460801f1816 0x170c0f2401f8042 0x36c03f843d0542 0x16fc0694021835e) (w 0x1dc37880210c2e 0x6bc35180f100fa 0x7c044897d14d2 0x3400b81450012)) (q (w 0x1e2c49380a48013 0x180400684a50022 0x9405240098012 0x1e2c49384a50012) (w 0x31741234009801a 0x27c3d680a9016a 0x1e2c34484a5002e 0x177c0aa8601001a)))) (q (q (q (w 0x24310879302ae 0x11cc40c8cc88013 0x2d200fc1630012 0x1fc3c64021864a) (w 0x1024396405b94de 0x16c03ec6df00e3 0x127200fc01f0802 0x153c052805b8f16)) (q (w 0x16ea046c7b30117 0x22e045808d158e 0x32c046cb290d95 0x10041f480090e52) (w 0xc2c394408b8116 0x1cb4045808f8e3e 0xbc0d8408b8a9e 0x16c243871f10a6))) (q (q (w 0x1004046409f8116 0xd8c0518591132a 0x27c04587290012 0x40401c81288117) (w 0xe5c20986630882 0x195436585bb1652 0xe639480090e1a 0xe456384010795)) (q (w 0x1cb404f808b0de2 0x19043c586890012 0x26ec3974039803e 0x1c4378808b8012) (w 0x169a038c0390dbe 0x190401c86df0012 0x2363c58689003e 0x166c16580c704f9))))) (q (q (q (q (w 0x95a04fc2950b12 0xfb204fc09f04aa 0x11ca053c3b10806 0xe436f8009080e) (w 0x2a402c809e8153 0x8dc39780a70166 0x1b7c04e854f0d46 0x7c320805b0072)) (q (w 0x1954386878b0d12 0x2401c86df10aa 0x1a243518237107e 0x1b7c00f86410f16) (w 0x1c1e340598072 0x1f204fc4530652 0x27c1f7407d8072 0x1f42d380e31106))) (q (q (w 0x1b7c04e805b0012 0x195400f86410072 0x1e2c34486a30e1a 0x299c39780590896) (w 0x1a2401c86df0012 0x7e00f86410f16 0x11ca002c00503e9 0x11ca01cc00900fa)) (q (w 0xb4c4f840598012 0x10f4226862102d2 0x1cbc04680db0072 0x10f4288401f803e) (w 0x7c01cc44d0c42 0x36c4ce401f80e2 0x16400f872e80b7 0x32d40fa401f80fa)))) (q (q (q (w 0x1cb202cc12d0052 0x1c600f8601082a 0x13c2d08941085d 0x2ca418586cb0e3e) (w 0x127403880090e52 0x7c300872d0526 0x11ca027c78b0d12 0x24050872f0072)) (q (w 0x13c36f872d00e2 0x1e2c344801f0c02 0x3324252872d011e 0xe6038800908e6) (w 0x180439684150115 0x254106404f803e 0x1a2443d872c80e3 0x1f600f86010f16))) (q (q (w 0x195401d8179010d 0xa4c01c80b50012 0x1a2404a872d082a 0x147400f86010f16) (w 0x4b4397807d0a3e 0x190404a872d00e2 0x7c300878b0d12 0x5cc06f40718012)) (q (w 0x127432080710d46 0x1804396878b0d12 0x13c3788621003e 0xd94688816a809f) (w 0x1e2c24e8039009e 0x113439740398c42 0x1cb420a84730072 0x7e004801f0c02)))))) (q (q (q (q (q (w 0xe60d581a9036d 0x2d2027c9330169 0x2ac4052407183a6 0x21e149883e80fb) (w 0x18ba045c7af0149 0x19e4325869d0006 0x2365d0832e8007 0xa4c13d408f877e)) (q (w 0x106c24f82ec813f 0xc4bf893b0c7e 0xe00b827b013e 0xf5204fc37b08a5) (w 0xca4003801506ba 0x27ec094812d08e6 0x1944375872b0dd2 0x4cc384400792a6))) (q (q (w 0x88c18040a18dd2 0x1bfc4dd86ee814f 0x29e3c580a68153 0x2ce0c982750b19) (w 0xe8205fc75f0dd1 0x13a439640c78052 0x1dd2067cc930812 0x191405240d98eb2)) (q (w 0x40661b80a481bb 0x40e3648b290e41 0x297a082c2710d91 0x13ac3434109813a) (w 0x2f433c41118d16 0x2a7442a86d0817b 0x45e65080a4822b 0x46624182770b71)))) (q (q (q (w 0x5a090c2bf0d81 0xddc2144133848e 0xabc34841378cc6 0x4a409b83070886) (w 0x110c1ba41378256 0x55e2b286830d22 0x5ae04e83b5002d 0x5ce07386db026d)) (q (w 0x5e62008ac70d2d 0xfc20becac7002d 0x13bc1a4417f8766 0x14625a8050830b) (w 0xf9a0c3c2830055 0x341ec418d8126 0xe4c22586628327 0x67642a8016832f))) (q (q (w 0x67e204890d1211 0x12ac3f241a5802e 0x6be27680ae8357 0x6ce1df871508d1) (w 0x6de18e83a90711 0x1cca0dcc53f0e75 0xde20e7c855022a 0x65c22f82910822)) (q (w 0x74e274806e832f 0x4a421e80db08f9 0x265404981d588e6 0x75e56383630802) (w 0xaca02dc05b0251 0x16a0edc7bf0a62 0x77604e805b8812 0x5a0f0c2ab03e9))))) (q (q (q (q (w 0x19a20eec1d703ba 0x21ac34d41e5808a 0x4de073813683e7 0x2920fccb9d0215) (w 0x10f414341fd8f82 0x84e5948a9d0802 0x240a10dc0a31369 0x12d40e34223878a)) (q (w 0x36c014866a838f 0x5a116c5a714ce 0x1cea085c10b0426 0x1a52121c6a90a9a) (w 0x292c21c425795da 0x6a40b880b284b7 0x114c4dd84e48167 0x77c0f580cc82e3))) (q (q (w 0x8ac10b82150332 0xa401f8169016a 0x281c1c08ca30bca 0x1cb4303834518f2) (w 0xe5c094816b012a 0x1efc6698d071a32 0x1e2c33685310ffa 0xbcc05a40cd862a)) (q (w 0x19f409b86788353 0x33468586830d02 0x4de08980cd8f16 0x19f434081730d05) (w 0x33409b878b0cf2 0x1e2c3128358819b 0x10f42888d2c826f 0x100417984731652)))) (q (q (q (w 0x5ac04d80930b22 0xa6c066859901b6 0x26e049809d002e 0x1b0c0788d2908e5) (w 0x16642c884010136 0xa6c049809d002e 0xb94179409b819a 0xd8c09a8b5482e7)) (q (w 0x27c20481b883bf 0x4a406d81df002e 0x1d5a04fc0cd02e6 0xe5c14e8ca301e2) (w 0x1efc6838ce7026a 0x3340b9878b013e 0x10f423e8696813f 0x4a4331845301b6))) (q (q (w 0x3340b9809f04ae 0x27e04d829b07b6 0x118a09ac2e51a21 0x11f44968401089e) (w 0x16c00b836303aa 0x48c09480db113e 0x27c36886c30ffa 0x3343c5829b0136)) (q (w 0x28f405981f48137 0xe9204fc537046e 0x2ce3c5809b0dc6 0x26c05982b309ed) (w 0x44a04dc78b019a 0x24c04e80170b42 0x21e405f40b38136 0x2b1c1908401071a))))))) (q (q (q (q (q (q (w 0x346436d8350817f 0x32a066c0b30252 0xc8401488bf07d2 0x1e042294113825a) (w 0x44c04d41b9825a 0x36c33582f28227 0x75609681290052 0x5e40dcc42b0371)) (q (w 0x36c3358059046e 0x14dc09681290052 0x2cc066809b03aa 0x9542ce829480b3) (w 0x19644bb80390392 0x102c11b8a3d0396 0x6e400b86970812 0xa406d866b003e))) (q (q (w 0x44c04d812d0252 0x16405a80b3019a 0x21ac33c4039826e 0x1ef456380170a6a) (w 0xe601c878b0136 0x1663c581351a15 0xe402c878b07b1 0x125c636868080b3)) (q (w 0x26c04980590566 0x1663c586790072 0x4a45a6805b0d05 0x16e34780170f7e) (w 0x16402d82b3061d 0x1663c586790072 0x1cc41a18a2b003d 0xa406d85270446)))) (q (q (q (w 0x4a40dc8c930e76 0xe404d81dd025a 0x5c04e878b0f7e 0x1204266405b80b2) (w 0xd0c2dc8ca10e02 0x36c29382b10cd6 0x299c2d380290076 0x126c0b980b50ca6)) (q (w 0x5c01c80590136 0x16e02d869b00b6 0xbc1df81d7022d 0x19b402d809b0072) (w 0xe404d805b03ae 0x26c20481b880b7 0x1ba402c80b3813a 0x27402d897f0dee))) (q (q (w 0x5a066c059002e 0x33435480590166 0x6e2059c0cd0d36 0x100402c8039031a) (w 0xe604d80b3158e 0x24c24b802908cd 0x4a401480be80b3 0x2cc01c8059025a)) (q (w 0x1a6a02cc09b00b6 0x2bfc01cc0590072 0x1a3c00b819f0f16 0x16e03480598f16) (w 0x15cc453818b088d 0x26e01c856b003e 0xa404d84ab0cd5 0x5c02c809d00b6))))) (q (q (q (q (w 0x16e3c5868280b3 0xe404dc2f310c5 0x16402d822d00b2 0x7c3804059802e) (w 0x16417281d30167 0x67c34d40598072 0x16435481d30d46 0x57202cc039002e)) (q (w 0xe402c8ac707d2 0x257c06384f0817f 0x2fc1a787cd117e 0x2fe02c8ac70642) (w 0xbc1df81d70135 0x16601c8059017e 0x8dc533820103e9 0x1e2c27d867d013a))) (q (q (w 0x1e2c27b40bf8ad6 0x27e071809e818f 0x33653380050b4e 0x15ac04e82370936) (w 0x31c01c8059017e 0x9b205fc01700b2 0x2fc34a86790d2e 0x16401c856b0f16)) (q (w 0x1e2c58140bf802e 0x1b0c2768702818f 0x8dc002809e81c7 0x299c2d3856b013a) (w 0x1a6c00b80c7191e 0x16401c849b017e 0x27e1a38730800b 0xf0407883310435)))) (q (q (q (w 0x1f3c063c1e3017f 0x27c00286d30bea 0x1645818095150e 0xe40d7878b0072) (w 0x27d405f80b88227 0x1b4c3e781e30ad6 0x1e2c5818237000a 0xe402c8a87013e)) (q (w 0xac410640b98226 0x1cd40cb812d007a 0x2e427686570e22 0xe402c8a870226) (w 0x345c26480c6807b 0x1e2c58182370da6 0x27c002803d035e 0x1a52002c03900b2))) (q (q (w 0xe4002803d874e 0xe402c80e300b2 0x1e2c400894e800b 0x1bcc0d1873280b3) (w 0x8dc04e80cc8173 0x5c02c80b909de 0x14430140b98ad6 0x14614187330532)) (q (w 0x15ac2b288f51329 0x1fb402283ac817f 0x24fa063cac71226 0x134c6008b5d04c6) (w 0x24c05187c5018e 0x14427780b5017e 0x27ac23d83e9046e 0x1e2c05c8ac70196)))))) (q (q (q (q (q (w 0x1401c856b0936 0x2e662f86aa80a3 0x1aa434c81790d4a 0x146002803900a2) (w 0x3a02cc00500b1 0xbac245811f063a 0x34c0e081bd0176 0x3e044816901a2)) (q (w 0x8f205dc5bf0679 0x17e205fc07b00f2 0x27468c80e7011a 0x27407f800f0b4e) (w 0x3641df80bf0176 0xe4002801700b2 0x13a4015405980a2 0x1dd400f808d81ce))) (q (q (w 0xe402c80cb077e 0x3a00fc051000a 0xc05d85f1017e 0xefc0b580cb017a) (w 0x1aa434c86791686 0x48c3c58051003e 0x55a001c0050072 0x1e2c33e8681169a)) (q (w 0x13f4369401f8072 0x2a1c0f483750d9a 0xc0e680e70aca 0x422028c0050072) (w 0xebc0cd40598812 0x7a41ba8d17084e 0x1442008059002e 0x73400f856501ce)))) (q (q (q (w 0xf400280390006 0x5a00fc0030072 0x7a41da8051839e 0xe4001801f0b76) (w 0x13bc3818003800a 0x265200fc039016a 0xa641d785fb0146 0x32c23d87070a16)) (q (w 0x159411b8c9b002e 0x14001805b0ad6 0x166001869b0072 0xc3418c9b002d) (w 0xbca002c78b000a 0x7c00280cb077e 0xc34d80590006 0x1400180e2800b))) (q (q (w 0x13bc03740038072 0x7e0068132800b 0xe63c581930005 0x21aa02cc85f0a9e) (w 0x1fac144405b8a7a 0x5442e7842b036e 0x48c0bc869b0422 0x1be1a7842100aa)) (q (w 0x154006801700b6 0x2d4001878b000a 0x524001400580b2 0x324c4a940598f16) (w 0x1402c84ef0de6 0x5c3c58055013a 0x1605a8003001a 0x154006805b002d))))) (q (q (q (q (w 0x15205ec78b0006 0x3400b878b00b6 0x32cc63a821480b7 0x1fac0f2822b008a) (w 0x7bc10881510b9e 0x1e2c05e869b00de 0x1400181450246 0x74c004406f8842)) (q (w 0x216205ecab305e6 0x240c4af814d00ea 0x3c418e87cd036e 0x2e641a78145092a) (w 0x7941ee80c8818f 0x2fdc0228af50b5e 0x242c5cc80c707ee 0x3260a283e9069e))) (q (q (w 0x48c06480bd00dd 0x254a037c0050006 0x2743ba82f3019e 0x1e2c02a800d002e) (w 0x6243fc8b3a817b 0x1142d782170332 0x1ba401282f90456 0x22bc26a40cd828a)) (q (w 0x11457a85af09ce 0x122068c00d002e 0x48c06881d11716 0x5c36d80bd01ce) (w 0x3343c58055001a 0x338a068c0bd0246 0x34419b82a902a6 0x2e434d40d18246)))) (q (q (q (w 0x1aa434c81790d4a 0x48c06683368173 0x2f4068847b1372 0x14f402c80b9046e) (w 0xc02a800d002e 0x1bc36d80050f16 0x16629e8270800b 0x16e001805b01c9)) (q (w 0x46c03d82eb028d 0x1b4c27e843d086e 0x102412780890016 0x1b4430a80f10bea) (w 0x52c0a7809709da 0x16c07185bb004a 0x3400b81450246 0x254a037c0050006))) (q (q (w 0x3400b85c308de 0x1e2c02a809d01ce 0x38c0e6800d002e 0xc037805b007a) (w 0x244314005800a 0x24380403d8ae6 0x1be2ab8cdc80b7 0x4d401c40898072)) (q (w 0xcb442f4097800a 0x240d981e48173 0x74c05c8173004a 0x260028003012e) (w 0x64a04bc3871159 0x2e6001878b0fd2 0x99c1c140bd8012 0x62411f824505f6)))))))) (q (q (q (q (q (q (w 0x8ac10b85af0332 0x2fda066c3bf008a 0x2ec066814d001e 0x13bc0c3400f817e) (w 0x16a05fc005016a 0x3a046c775011a 0x2f405f808d077e 0x340a281230012)) (q (w 0x16a004c0050006 0x1ec06b400f872a 0x79c119828d047a 0x2a2c005818b03ea) (w 0xefc1a685170626 0x220c0698b328017 0x1a341d7807b00ea 0x7d40f38233051a))) (q (q (w 0x22405d828f0316 0x15404e853d028a 0xc00680170f16 0x47a03ac009000a) (w 0x63c17d852300e6 0x8ac0f1828f0332 0x323c0a58025016a 0x1d41a380e30b76)) (q (w 0xc00681450012 0x28ac04b4009800a 0x19a435581b70686 0x1e2c288844f092a) (w 0x16400b40758d46 0x1a6c3c58055001a 0x1a5468880030012 0x48c108800500ea)))) (q (q (q (w 0x2434d81510b9e 0x1ebc01c40758006 0xf400486a500ea 0x2c12d40398006) (w 0x1c541df809d0a7a 0x5c0a2832d0366 0x173c3c58055001a 0x48c34d81ef02a2)) (q (w 0x2400280390006 0x1a9427780b88017 0x2e004800b016a 0x5c29e82e90d45) (w 0x1aac352878b00aa 0xe6001800d0012 0x33434c82571611 0x1aa401c83bf0e62))) (q (q (w 0x5442e7800b0d56 0x5c0a280090d36 0xe0028003001a 0xc002c7b303f9) (w 0x12da004c78b00de 0x4c343400b801a 0x5a01cc0030f16 0xe43a182790672)) (q (w 0x1e2c34388570ed2 0x36c00480030246 0xc3c581fc8073 0x13ac057818080df) (w 0xc073803900de 0x116c11b83c88073 0x71c2284075869e 0x8240d28743069e))))) (q (q (q (q (w 0xc088874300ea 0xebc0b040758f16 0x1c9c22184fd084e 0x824625809309d6) (w 0xebc0b740898252 0x1cd42aa84430a12 0x604049856b046e 0x4a43c581110412)) (q (w 0x1d40c08c4b0112 0x1bc00480391896 0x13ac51d40898006 0x24c1e1802b02c2) (w 0x22411282090252 0x312c08880750302 0xc3c5803900de 0x18c569402b8012))) (q (q (w 0x271465682431526 0x30b201cc00305fa 0x5c0188243033e 0x1fa406d80390e6a) (w 0xac2a685530012 0xac3c58a8d159a 0x24c25083fe8073 0x1be1b185630aca)) (q (w 0x27146568bdb0252 0x894001802f08f6 0x67c0fc40758fd2 0x1a04159868f002e) (w 0x153401c80750d06 0x1e2c01585530ab2 0x5dc08c402b8012 0x1d6209839e8073)))) (q (q (q (w 0x15422d8b9f0f71 0x16436440898f16 0x2c01540598e42 0x114105408d8006) (w 0x2340128743012f 0xac00680090006 0x6440f088b88173 0x15402c80168177)) (q (w 0x88c001878b001a 0x27406d81250176 0x240448055002e 0x3433f80b9016a) (w 0x166001878b0056 0x128c0d684bb0529 0x8d40e480390b3a 0x193460981f503ce))) (q (q (w 0x48c3c580e10d92 0x275c01b803b021a 0x275c014820b013a 0x2e405a874d00b2) (w 0x24261814f0112 0x5c04e80030cfe 0x1e2c0158055001a 0x2e625800a8073)) (q (w 0xe601580030072 0x1ac1c88b051581 0x85c10484090682 0x1d340c0822b008a) (w 0x51404680250e86 0xac00680170006 0xac001800b0072 0xe600187268017)))))) (q (q (q (w 0x3400b81a70491 0x19ac3c44059824a 0x11ac6568059008a 0x153400481230072) (w 0xe601580db0016 0xe405a88411389 0x3400b809d0006 0xab4015878b00aa)) (q (w 0xe60058a8d0016 0x25c204823b07dd 0x48c23582430df2 0x3400b809d0cfe) (w 0x2a34001878b00aa 0x1ae10587e880b3 0x48c097802904d2 0x3400b809d0006))) (w 0x2d401c878b00aa 0x2c2ac854d00b2 0x4c0090056 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,179772432924678),(1,15503671327),(2,128658296979578),(3,4422095167600433121311269568372758),(4,12482732063),(6,1761313),(7,1053909390933221409),(8,61029405171737),(9,126452025376823),(11,1753174),(12,995415378846400626),(15,67077591719969),(16,113810192195630),(17,7600617071800258273377),(18,79172287078433),(22,126452025442351),(23,124259512541298),(24,14362312793),(26,8486430111096808144983),(30,128654538301473),(33,1053968768856645742),(36,86871083286561),(39,12550774830),(40,963883576465260576),(42,12214255649),(43,963886326854443033),(45,15704342561),(46,113810192195695),(47,113809185431598),(48,563016481593237611),(49,1035946125620879474),(50,927844339320504431),(51,102815008759953),(52,963800558974787598),(53,71032878368517502601904251),(55,542282721508213356395544461335),(56,102815948431406),(58,544997683828957216),(62,981871588105109534),(65,128658296488054),(66,67077927714871),(67,4464503909245218185241),(69,1053962172055339118),(71,4766938221730504733202942062174230),(72,1302640),(77,15704383584),(79,120410348601455),(80,119854687174752),(82,8188248174),(83,129208052736173),(84,8486484127351483072544),(85,10671571097),(87,1794160),(88,539787800552736672267922497568),(89,1917034),(90,1425454),(96,69820004526785198222139414),(97,4464575984431777832985),(98,1302582),(99,581901642084658756745501581345),(100,571996912770715062834580840481),(101,127008761372879),(103,8634040057845733072983),(106,932347938948333688),(110,6862900429039982198814),(111,120409074057373),(113,13825335392),(116,87418825736303),(117,67077591719966),(128,1035930177064845370),(129,8486430071511235362848),(130,69520835235903579190247521),(131,4612231007314452414493),(133,542254311419406511833705209888),(135,127008291610783),(138,7600567518458716807200),(139,1053944575305826400),(144,119860592861262),(148,17594266632214),(149,17594266632206),(150,17594266599438),(152,8486322012607902048303),(156,4340945733631358471138594226036768),(157,4442367672172428807261992662589454),(160,4442367672172428807261993669230623),(161,11745353873),(169,5755947167478973161531),(173,102816082419832),(179,684608722521784352),(184,8043708226386589843488),(186,549504033443430435),(189,7600761199081552543776),(190,127008090218582),(191,35667554839643913395298335),(194,517976085662195759),(196,12081004712),(201,100063746310177),(202,8043483061249635000408),(205,118761685926041),(206,963836847221080096),(207,71032472508575398627041312),(208,65892213201728762660192288),(211,4169428084752130891790),(212,15704260654),(213,66196141545404270488313878),(216,128657491148910),(217,1058472920723660914),(218,8523238031402942586995),(220,571990863640075441368765554710),(221,12685107368),(223,118205419774062),(225,8671010166568365187224),(231,927794855726997536),(233,120410415685739),(235,571994494771501847447356047391),(237,986388382073413746),(241,1277980),(243,531455546046595094),(244,981897975914307677),(246,85772108693537),(248,128653062004760),(249,837734409595371616),(250,531454995955236886),(251,68727396524142),(253,4685746702634690682787023051743257),(254,126456052007022),(257,563014831990120539),(258,68727597850734),(259,14630740088),(263,15704481912),(265,66196621237325128859770912),(268,128656685883470),(270,117655865139289),(271,120960977428594),(272,126457662619766),(276,1040427732532715665),(280,128658297176175),(284,4206118886174890213382),(286,124258908258418),(289,12483256440),(291,67077591982135),(292,113262180917326),(293,10671284279),(294,12550824050),(296,995413729242972310),(300,20771662185251023817211120256314605640),(301,1058470171944501402),(303,64685316559993786662838297),(304,65893172495472089247703110),(311,1058472368820052110),(312,549504033309335631),(313,85214298890262),(319,810742502201974899),(320,69521277962247903201845262),(325,1040453024387555530),(331,15168135282),(333,102262299803703),(345,986406528108871734),(346,837756400029253662),(362,12550840477),(363,129205167038621),(367,5940540711204524138526),(369,391830761847857166),(370,129208120205426),(371,14429413491),(372,68727396507755),(374,544983387358937113),(379,963870386419859479),(382,8670956121173276180594),(385,14942425704640249831496),(386,63229099958319),(387,14630715485),(389,67078330392679),(394,119859250643054),(395,463919145969901590),(396,12027736546106405347334),(397,1035927976296177703),(399,510078449900901346236191965272),(402,113811198836895),(403,8486470663288825045145),(409,117655999504470),(411,981870486713802783),(413,995410979054829682),(415,102815746965618),(420,63229301317719),(421,68727396458543),(426,539804123523435406459977523247),(431,711652310518538270),(432,67078128787503),(433,120410953375858),(434,12550660253),(435,86871888494625),(446,67078129066031),(447,549502384041549871),(450,7986405406),(460,409845160357371918),(466,100063746351214),(474,129208120172658),(475,102262501171310),(476,15704932475),(477,119854485848151),(479,129208120270962),(481,14430134386),(482,14698569842),(486,981897980948168800),(487,12214788211),(488,1040455772025569327),(492,117659958984814),(495,102265185591326),(496,118210050277488),(499,1040449725315334258),(500,15705333875),(507,86871888822305),(508,299617156988200271333158215727),(519,504456489948413981),(526,102816283861146),(527,1035947773277429850),(530,549489738181656650),(534,4464575989931483717654),(536,4464630041924447559718),(537,8523413693780991590574),(543,1053968764830138415),(546,8043708210992822616093),(548,8633895968497119977495),(553,53332220182560),(554,1053962723153625202),(555,128650780237934),(557,15436898419),(558,128655343665262),(562,8634058124470977789978),(566,355810211233259542),(569,53332488683552),(570,711654508400476190),(571,508960090112655377),(572,558499686014115872),(575,1053962173397516384),(579,15705358563),(580,1058472920253874290),(582,981902374430728293),(586,121510733349021),(590,128655075237994),(594,1917051),(596,9003060573691461648498),(598,8634058124475138752542),(599,127008761127078),(600,8560329705973257412745),(602,78617229123610),(603,126458199490670),(604,571990865300133776570471104535),(606,711647914283884559),(607,927828392845164574),(608,129206509076573),(610,563014832191529019),(613,36876296268389995665547306),(615,119854687215726),(619,128656685875318),(635,117661570089014),(638,309521584070648515997811310680),(639,13557268573),(640,819705165866516512),(641,126456052023415),(646,120410080764018),(647,1035911484024758359),(656,103366643630194),(658,124256894992498),(668,70730646931632093517963423),(674,563014831990071355),(679,15704481907),(694,113810125045905),(696,436899747497443360),(701,1035945575932575886),(705,62264992930953464291868719),(713,995409330659524750),(715,927825092632346656),(716,986406526230118514),(723,391843406298734618),(726,262473514573395310948597170186),(730,129208119648370),(733,15705161839),(738,684626314170916880),(739,71032915230462858631528562),(740,1035941176207663182),(741,927828391167139870),(742,963883580156223566),(753,927828392308236318),(766,86869069914142),(782,12483256435),(789,4169401060405050335257),(798,8043708244528531243038),(802,837756400364838942),(807,103366643654770),(815,981870487184015392),(817,53332488618016),(821,1058466322848104590),(822,974944),(824,126456051982432),(825,1053945128820097138),(831,126458199982199),(838,1058472920119394418),(843,117660227149882),(874,4612194978517702271008),(877,14630740083),(878,563003285104230429),(890,102816485163122),(894,102816485294194),(898,1040451924875534450),(906,129208119681138),(910,1058448728514576498),(920,15168397426),(924,118210050777247),(927,8043708241233151008800),(929,15436726383),(934,15436464239),(936,126451421356128),(937,126454038577241),(938,10201464921),(939,8634062633025789968498),(945,119852807954519),(949,8633859946850014077069),(950,1035907085978312785),(957,842269898684211353),(965,183),(966,118208171557017),(973,702640713217220636),(974,10738720910),(979,563003285641076761),(985,15705358447),(987,120960977617055),(990,119309226369078),(991,14362787959),(992,15436529783),(1001,4501523518525920698394),(1003,563003285641101341),(1010,8080583716078418067488),(1011,103916399476766),(1012,14631256187),(1015,4464621029226963206169),(1021,963836847220981792),(1022,113261912449102),(1024,117659958714422),(1025,15704481888),(1027,563016481593065532),(1033,100066162303006),(1036,120407261962393),(1037,102815075917977),(1040,927828394320977935),(1041,120411020517526),(1047,5866749241205663326232),(1052,128653464559646),(1061,981870487116439579),(1063,562999985160208413),(1066,544988887400505376),(1071,15704899695),(1072,1053929182143037470),(1074,14631010397),(1083,65890700424590733704093718),(1096,544988887400505424),(1097,15705260155),(1098,86869271273502),(1099,98416962257038),(1101,120410684514446),(1109,8670987648569691291822),(1115,118210050654367),(1120,103365435662481),(1121,986391134678106271),(1126,1058445978594369566),(1131,120410617757855),(1132,120410953302203),(1134,116009215451293),(1144,96218677321870),(1147,126458467934310),(1148,129207784399023),(1151,8043618164839402651680),(1156,129207382008015),(1157,14765744330),(1161,1040449725315760270),(1164,936862535503962271),(1166,1040418382992457758),(1173,118761685475478),(1174,120410617782426),(1175,102815746990234),(1176,3837386685927263756335),(1181,1058472916629209118),(1183,1044962121573064870),(1190,711654512695975969),(1205,1053962723153895598),(1209,71032767710572707816292511),(1217,4612167953620597465117),(1218,1053962173397565454),(1219,6715326477547937726490),(1221,120406993240097),(1222,4464643547774855872537),(1225,70427603630808318149271692),(1226,1040449725517127830),(1230,542264285204920222572702072854),(1233,986376289995956366),(1236,981897979067891742),(1237,119857371389982),(1238,127008023109787),(1240,13825605713),(1245,563003285842886688),(1250,126456320450662),(1256,37783396492999086157029405),(1257,62266394888008314709786656),(1259,247715023680618510),(1272,8117414171977224265882),(1276,1053962723153674399),(1279,128655075270710),(1284,35667112144808293027143702),(1287,7489887057315329925199),(1295,12483256416),(1298,65889999335702848554131485),(1300,37783396506510983275405337),(1308,8486430102296889712670),(1316,8043600154838469697559),(1319,1058470171944542412),(1325,3579060206901097914393),(1326,2914833287466285522969),(1330,119856968982552),(1331,391843406298734606),(1334,1035927980457787422),(1337,129205167038618),(1340,16443449524),(1341,12214255646),(1342,8117414155484147122321),(1343,8634098642579275219111),(1346,120960977617053),(1347,113257751445536),(1348,222108463186019),(1350,1007712),(1353,4464621029226963197977),(1354,1035930181091385402),(1356,927828391099752463),(1359,1058448728716075162),(1361,981897974974750798),(1366,14630740064),(1368,119857371635742),(1369,129207784661199),(1371,8375353294700285845542),(1379,127008090284239),(1385,102264782938136),(1392,102815008759950),(1400,6715173337014974275610),(1401,102264246067216),(1403,102816485294234),(1407,128655075172406),(1416,6899870500373311791134),(1418,8670987648019868377263),(1420,553996086655254608),(1427,1053921486031511568),(1433,14362542169),(1436,8375664084311025746090),(1438,118208171557006),(1439,113259362132049),(1442,119857237205085),(1448,702645112874147868),(1450,1053962723422486682),(1452,118208238706845),(1460,981871586695684126),(1461,846779545021571226),(1463,13825335403),(1467,4353868498392762753046),(1472,120410080772283),(1480,115459191160925),(1484,129207314800791),(1491,7600878300365559554063),(1492,85770228736031),(1502,126457662529583),(1507,124806650757288),(1529,129205234262191),(1531,86871888756769),(1532,4612194978516896579613),(1536,127005338452137),(1538,8255332464),(1539,1040418383730794526),(1566,1035926881885814886),(1573,15435948128),(1582,128656685785135),(1607,13825335343),(1609,14362214489),(1622,12483256432),(1635,14630740080),(1638,126456051982451),(1641,119858982215770),(1648,12483256427),(1649,86871888592929),(1651,12214829175),(1652,128653464657950),(1657,981886983952359454),(1667,12214788208),(1668,1035927980054863896),(1671,98967590600816),(1672,15704998011),(1681,83571206004825),(1684,927827291655610446),(1686,85769423954013),(1688,963853891463290969)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2573322 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x7d40f382530471 0x2e00a81910076 0x1e2c0018a950201 0x11ec03740158012) (w 0x5c30e87e9005e 0xc350802b813a 0x54004878b0cf2 0x5c13982fc8073)) (q (w 0xe430e87e9033e 0x2400a86a90d36 0x16630e80148073 0x12ec3c5802b0cf1) (w 0x1aa400186a10d4a 0x1fa2015c009002a 0xe434a869b0426 0x1aa400186a10976))) (q (q (w 0x2822037c009002a 0x16403780170d2e 0x2a5401c86950056 0x1a9425d869b0f16) (w 0x2435480030d42 0x22aa015c0151a22 0x2c0964039956e 0x114035400b8252)) (q (w 0x5442e7800d0006 0x11600a80090d36 0x2d40c880390fd1 0x12ec2b28a95008a) (w 0x1aa400186a10d4a 0x24015878b0cf2 0x10b434a4039802a 0x1aa400186a10072)))) (q (q (q (w 0x19e40068017013a 0x2434d802b0f16 0x4f2001c0151a22 0x1cd2004c0f71732) (w 0x562f3803108ee 0xf7c3f480091a21 0xc1c2402b8006 0x116192885e8073)) (q (w 0x10f4145821d09f9 0x13ac31f80599216 0x191c41c8643069e 0xc31c86490bfa) (w 0x1ae0158039014a 0x29403580090089 0x18fa035c02b0072 0x13ac200840902fa))) (q (q (w 0x190c32489ab09fa 0xc31c85fd0c8e 0x1ac0158039014a 0xe402e80a480d7) (w 0x176035802b8056 0x1ae3c5800314f5 0xc3c5805d14f5 0x14dc00180dc80bb)) (q (w 0x1743a183b680df 0x2d645a240898a6e 0xc0c5448506811b 0x1d43318649112a) (w 0x191c32185cb046e 0xc31d862f0c8a 0x4fa03ac49b0a6e 0x206407b80af105e))))) (q (q (q (q (w 0x2ccc0fd8a86812f 0x2d440c80af012e 0x1d414d810f191e 0x1d604484c300ba) (w 0x226071853703e5 0x1e3203ac05d00ea 0x165c05684011256 0x17431e808d08e6)) (q (w 0x11e2046c0750006 0x2a8c183840902e2 0x23404bc017039e 0x1c1a03ac05d00ea) (w 0x1d40718709040a 0x14dc25f407580ba 0x135a046c0030c8a 0x1d42a7853700ba))) (q (q (w 0x2940858cf280eb 0x18cc3c588cd0bc6 0x191c00185cb0c86 0xc03a805d0c72) (w 0x1fec1b183268173 0x27141cb8a9315a6 0x9243f48243195a 0x4c05c807500ba)) (q (w 0x4f2009c013151a 0x1d400987150b6a 0x45400b40138172 0x27c0f483b501d2) (w 0x2e402e874301c6 0x3aa009c0750026 0x1742dd80758006 0x1a02009c0131a22)))) (q (q (q (w 0x4c53d405d8daa 0x191a009c0030f16 0x1bc275863f00b2 0x190c31c834f0c92) (w 0x5a41af40598006 0x2da4323815309fa 0x16431b806f0c92 0xc31786390c86)) (q (w 0x1f5c00a40598026 0xda448c40159666 0xd3c45584d5149e 0x70c00a81e280df) (w 0x5940b1806f08b6 0x27e009805902be 0xd3c02385931215 0x2ee0d081948173))) (q (q (w 0x2f62f3884f0bad 0xe8c39a884f0de5 0x1e6c47f8237017a 0x1d4a05ecb450cc6) (w 0x2f205fc401158e 0x1640af8165013e 0x13bc102409f8026 0x2e438380b5017b)) (q (w 0x2e638181650e12 0x2e4374884f0e11 0x27c34d861b046e 0x166009805902be) (w 0x14dc00188390149 0x24204fc0590a9e 0x2cc29b80a509d2 0x16604f80590a9e)))))) (q (q (q (q (q (w 0x2fe4691408d811a 0x198c6948d2d03c6 0x26c40af816302f6 0x164009808d02ca) (w 0x29b202cc0590112 0x1fba044c78b1276 0x17a430f862716a2 0x192416f8088811b)) (q (w 0xc02c80130c86 0x114c36e8d228113 0xe8c57980a48123 0x1e9a04fc08d0122) (w 0x180c31187350eaa 0x58c0b2815f013e 0xc1c280130112 0x24406589b08113))) (q (q (w 0x5940af81e3002a 0x22449d83bf02c6 0x5600180590026 0x13ac04686dd0e4d) (w 0x1cd43aa87d68113 0x1db4044408d8c46 0x1cfa044c08d09d6 0x2d438a87310b8e)) (q (w 0x78c20783bf09de 0x1bc59980ba811b 0xefc04689b10196 0x58c0b2815f0112) (w 0x4c00180150bfa 0x287c185401580b2 0x1be38387030dfe 0x1c14244825f002d)))) (q (q (q (w 0x1c242a286e90366 0x58c2fd869b00de 0x171a037c0030c72 0x38c27780b50e2a) (w 0x1c0c01c806f1896 0x4c00180150c72 0xe1422e801580b2 0x2d140b340398006)) (q (w 0x17f40e9816302be 0xc01c84e90b76 0x5405980590026 0x26c12581168027) (w 0xc00a80130c72 0x5626084728027 0xe60bd81390b99 0x2d202cc0bf1665))) (q (q (w 0x76405a406f8456 0x1360ff804c8113 0x1d32046c2170169 0x89c05a409183fe) (w 0x10602080b48137 0x2d2023c0470169 0x7fc42f409f8332 0x2ee47880b48173)) (q (w 0x2d205fc1ff0865 0x14e405a40cd962a 0x34e53f80b481a3 0x19ca06bcb390169) (w 0x7fc3b540d983fe 0x3865f980b481bb 0x25aa072ca9f0169 0x2c4405a40e783fe))))) (q (q (q (q (w 0x3ae0a180b481d3 0x2d2078c71d0169 0x9bc05a40f791f2 0xd60ff803481ff) (w 0x2d2080c15b0169 0x8a405a40d581aa 0x42e39c80b48213 0x2d2086c1b50169)) (q (w 0x300405a406580ca 0x29e05380b4821f 0xf205ac0c90169 0x3400b403d83fe) (w 0x32429e82b48193 0xc31f864309d6 0x51401041118026 0xc52089c1110026))) (q (q (w 0x51408980910012 0x44400980c90a7a 0x4563a182468227 0x2b4a08bc1451031) (w 0x45c08a824305da 0x4c06480eb0322 0x7a075c1130222 0x56457941158e86)) (q (w 0x206408a8a1f15a6 0x4143904115828a 0x7a082c6ff138a 0x3ac08a41178fd2) (w 0x41408981110026 0x44c00980c90a7a 0x4c0898743022e 0x3ac01089f881d7)))) (q (q (q (w 0x22c00981450222 0x14f40a280210462 0x3ac08880130192 0x13d467080a48043) (w 0x14f407580b30042 0x18ca010c0130192 0x2f405a408b84e2 0x190c059891d1566)) (q (w 0x190c29e84c50c92 0x2d606486470c92 0x324321853d0115 0x247427e82048117) (w 0x22c05a89ab098a 0x191c32483df0812 0xc31786390c86 0x8400980c90a7a))) (q (q (w 0x344402280a48007 0x32429e81450012 0x1cd2022c0030026 0x81436840238046) (w 0x1e446e82710d1a 0x14f4076813d0046 0x8c008882e8047 0x5144d18819015e)) (q (w 0x2ccc18f40238192 0x78c4c5844d1032 0x14f400681450046 0x38c12340238192) (w 0x8e05980c90046 0x2cc011861d05c9 0x11400180210026 0x1145b780a48043))))))) (q (q (q (q (q (q (w 0x338400980c90a7a 0x1fa403a40218042 0x51401540238042 0x1e72015c0030026) (w 0x8c64780250082 0xac0018013028a 0xac010878b079a 0xd24340400380d6)) (q (w 0x863a889308027 0x4f2011c0ad0b31 0x31c484402b8126 0x11605c80a48083) (w 0x4ea035c53506f9 0xa9c001407586c6 0xc22d80f68117 0xc1a7850c816b))) (q (q (w 0x31e0788002817b 0x2d600180b501f6 0x3a2021c7b30085 0x38e001894d0296) (w 0xa074c2410005 0x22400140eb859e 0x3b612680028113 0xa078c0fb0005)) (q (w 0x3e400140f381e6 0x3ee15e800281f3 0xa082c2b90005 0xb4c00140f581ea) (w 0x3be07780028223 0xa089c2c10005 0xb0c0014115858a 0x4661638002822f)))) (q (q (q (w 0xa038c0710005 0xaec001411b856e 0x49640d8002823f 0xa097c9730005) (w 0xcfc001413394e6 0x4de5b58002826b 0xa09ccae10005 0x334001413b8a42)) (q (w 0x4fe45b8002819b 0xa0a1c1bb0005 0x1f9c00141479702 0x35e06b80028293) (w 0xa0a6c2d50005 0x19c0014153843e 0x55e327800280cf 0xa0acc77b0005))) (q (q (w 0x364001415b86ca 0x386070800281b3 0xa072c0e50005 0x1074001415d925e) (w 0x39e073800282bf 0xa027c04f0005 0x1bf400141618dea 0x3de07b800282cf)) (q (w 0xa07fc0ff0005 0xa5c00140df81be 0x5ae57b800282d3 0xa080c1010005) (w 0x230c00140d581aa 0x5c64f8800282df 0xa085c10b0005 0x2364001410d821a))))) (q (q (q (q (w 0x5de16b800282e7 0xa0bcc3e10005 0x22c005400380ca 0x19605d81888017) (w 0x183a021c0b50085 0x22e3478691020e 0x19fc05280ed0771 0x2d424387b3005e)) (q (w 0x3f407140438086 0x2ee3c58042816b 0x20a07ec7c10441 0x1b6c0bdc45b01ee) (w 0x6063e080bb02fb 0x2ec04488930009 0x4d60c08135000b 0x56604d815903c5))) (q (q (w 0x5ea0c3c3b90149 0x4ac0a4417b8f82 0x29c032802901c2 0x1409a80db02ce) (w 0x3b4089406582f6 0x1f0403280828227 0x3fc25a8ab080cb 0x4d403280db1126)) (q (w 0x1f040be40658176 0x5ee0778bf68107 0x149202fc0ff00be 0x121c089810502ce) (w 0x14032808300be 0x2f1a002c1350176 0x53c0b38a6502b2 0x2ac404480cd014e)))) (q (q (q (w 0x2d407e86db1126 0x1605d800500ca 0x146258a8d03f9 0x17e1a48636800b) (w 0x196248848f0ab5 0x342002c78b0009 0x3d406340838216 0x20c053c181000a)) (q (w 0x12da041c0050086 0x29c04182310216 0x29c0218893000a 0x2c9c25e40058f16) (w 0x8644ff8a670066 0xe64524403399d2 0x1843454043825a 0x18634786890d22))) (q (q (w 0x27c04d80290119 0x524030818914ce 0x61a030c07101d6 0x18408b4083879e) (w 0x3941f480cb002e 0x1d8c0bf880080c3 0x29e1e7801704c2 0x6a405a815f03c5)) (q (w 0x1403080e5016b 0x54c1e2833a80c3 0xf0c53c84a88177 0x21940ce8ac7127e) (w 0x34c04681010176 0x6a40b0815f05de 0x2d40b4811701ca 0x1c4030800501ca)))))) (q (q (q (q (q (w 0x1842dd808280c3 0x16ec0c3408381ca 0x132c66940b581ca 0x12743fe875709be) (w 0x2d43df8d0719ce 0x20c07285bb0772 0x18608c81c500c2 0x20e044854f0749)) (q (w 0x33c27480af10ed 0x20c22481a90166 0xfa400280cb002e 0x29f40f140838112) (w 0x230417b804304a2 0x234014804b025a 0x624256809f0136 0x1cc074807916aa))) (q (q (w 0x2241e780830102 0x14030811b00e2 0xbea021c06101da 0x62404f809b095e) (w 0x46c038800501d2 0x12c1f480ec8097 0x1840448043028a 0x153c1e784d68087)) (q (w 0x18602781888097 0x1ce002810f02d6 0x43c0a140438086 0x22e04586828107) (w 0x2be0d4886510a9 0x4a02fc83900bd 0x3c402f85a715fe 0x36c00280cb002e)))) (q (q (q (w 0x135c04483e90086 0x10c07d83b9079e 0x2240d440138112 0x4c07781e301c6) (w 0x3c402140138086 0x5c0578986816b 0x36c0ab80f1135a 0x4c0448043023e)) (q (w 0x260c66940af800a 0x6a2063cce70ffa 0x78c1fd8401088a 0x3c40ab807700fe) (w 0x2bc0448043023e 0x2bc00183d90026 0x10c07d83b90026 0x38c0d440038112))) (q (q (w 0xc0ab807783c6 0x10c044811f0026 0x1404180e08007 0x3ac5e340138006) (w 0x2744340407f809e 0x169c34586890d22 0x5c07781e300be 0x36c00280d50196)) (q (w 0x4c1f480030086 0x4e009804b016a 0x5ea025c0ef00ed 0x35c03f82fb00de) (w 0x14087804f01ee 0x4c0018043028a 0x13c0258012809f 0x59c03040138086))))) (q (q (q (q (w 0x4c0018005021e 0x274c34040038f16 0x1192009c68b0d22 0x56c00140439096) (w 0xd5c27f88908097 0x11c0808b3f08aa 0x27c04d808d0352 0x1c408681890212)) (q (w 0x42c00b80050112 0x11e039804b0006 0x11c0c1810d02c1 0xc07a8003000a) (w 0x16666802d0007 0x11e1738a670665 0xa401f866b0da5 0x153c36d8003008e))) (q (q (w 0x151c32480050a8e 0x142a38691000a 0x1c9c50786d28097 0x30145468ab304b6) (w 0x116c01686db0a8e 0xc02580c9199a 0x3334001809108ae 0xccc5788648805b)) (q (w 0x36c002854705ce 0x12e40944005805a 0x13e05f80028097 0x21202fc0450005) (w 0x1ac3454061991e 0x14dc0df406f802e 0x1c60348003191e 0x1ce3248c070149)))) (q (q (q (w 0x14dc0018c8f00e2 0x151c0304071800a 0x1c4001803f0da6 0x18cc603836080c3) (w 0x1400180610c92 0x3c433540618a6e 0x1b6c2a780470052 0xc1bf8734808f)) (q (w 0x13c0344071808e 0xdfc001407787d2 0x57c00a870680ff 0x142c28282330a36) (w 0x265423d8401075e 0x5c06d804f158e 0x4b4049809d0256 0x1dc03880470a6e))) (q (q (w 0x6e40ae884a80e3 0x2b1c489840109a6 0x12c06d866b009e 0xc640ba8000809f) (w 0x1c053832b07ca 0x49c335804f002e 0x14dc24d804b01b6 0xdc014804706e6)) (q (w 0xc03080710076 0x1840238045000a 0x1c22000c0030a6e 0x5c04e80310372) (w 0x1924603807e800f 0x43218001000a 0x1ef441184f68003 0x19f423680130126)))))))) (q (q (q (q (q (q (q (w 0xde000862d0006 0x151c3de8ac700dd 0x1401b80030d22 0x322000c78b0002) (w 0x3a413f40058776 0x37c08888c102ee 0x5440f185e70c12 0x4384814f0296)) (q (w 0x32429a80a50a8e 0x133c0018c8f0002 0x323c00080c90a6a 0xc64784570006) (w 0xde00080c90a6a 0xd9c5d484ef03ed 0x406485350006 0x10602080008077))) (q (q (w 0xc7402083e907a1 0x3cc0888171092a 0x40a280030076 0x1bfa01dc0370f16) (w 0x52c18d87070862 0xd9c3c5805b03c6 0x116c0168ab301e6 0x4001878b0076)) (q (w 0x6141b3402d806e 0x1201bc0c9066e 0x343a002c001005a 0x9430188c1029a) (w 0xf438181770022 0xdc088800509de 0x1601680010006 0x324324854700d5)))) (q (q (q (w 0xc00080050c86 0xc02688968003 0xc0268b3c800b 0xba44c240118002) (w 0x19c0268138804b 0x5c5998354805b 0xee07a8000806f 0x40088165027d)) (q (w 0x264c258806c8023 0x8bc18483230756 0x4bc0c4802708b2 0x1e4075892d0f6e) (w 0x59409e813700f6 0xc016815b0266 0x1062c18708804f 0xd0c0208807150d))) (q (q (w 0x226c1648b9111ae 0x9c002804d022e 0x2ccc01b815b191e 0x43c5802d0022) (w 0x165c09840058006 0x59409e807b1722 0x9e001815b0f16 0x56c01380390069)) (q (w 0x1400180170002 0x4001802d0022 0x463c583a4800b 0x140018c5d0a9e) (w 0x45a002c00101ea 0x9e4ca82f10102 0x4201ac34f02e5 0x28a42ff401185ce))))) (q (q (q (q (w 0x31439387250ea6 0xf3c013801109f2 0x1e2c00180ad027e 0xec00080050f1a) (w 0x2417881468023 0x2c43414009869e 0x164013c865002a 0x243c580170936)) (q (w 0x2ac008815b000a 0x80c2fc403b8002 0x10629a8d310816 0x741ad802900a5) (w 0xd0c2d680b70af6 0x1014212801b03ce 0xecc3e98099081a 0x186c18d86e90bf6))) (q (q (w 0x171424680410d06 0x5c29a8373004e 0x6e43286db0986 0x1bbc37f850f0ae1) (w 0x2ac01d801b09f2 0x5c001800910ca 0x142b6878b0022 0x2ca002c00102b6)) (q (w 0x5c0028003060a 0x1600080f50022 0x1c1c31387a70c0d 0xdc599898b100e) (w 0xb403d82c91722 0x1e2c001815b026e 0x514000813d001a 0x2ac0f64009800a)))) (q (q (q (w 0x242b6800502b6 0x600080f50002 0x292002c3bf02d1 0x2c364400994ca) (w 0x6e10c80a48023 0x8a00ec0950015 0x4172402381f2 0x160008004804f)) (q (w 0x17ec38380c30dfd 0x2f2016c0030053 0x25400440378002 0x76c0eb87068077) (w 0x106000878b0f7e 0x5e2022c00b11ed 0x3e406c404786fa 0x81a025c0010006))) (q (q (w 0x13647b8a650186 0x18fc36481410dfd 0x11b4368404f8006 0x16e23685f480a7) (w 0xc0478a9905c5 0x19f2030c0011276 0x14c02d806108da 0x24ec1da801705ee)) (q (w 0x14e3c580010006 0xc29d80010039 0x18cc1098638803b 0x17d202dc00102f2) (w 0x16c00e85fb0282 0x14c5de8363009e 0x7600081790006 0xc000846d0021)))))) (q (q (q (q (q (w 0x13e04a80530023 0x107c33884430c55 0x1e2c02785c90a06 0x74000817900a6) (w 0x22027c01d1352 0x1e2c00e804f1a12 0x760018053177a 0x1e2c00e82b30025)) (q (w 0x19fc008401d8002 0x2ddc31c404f8f16 0x17ba02dc5eb1472 0x16c0278ba705c6) (w 0x19fc17b80170006 0x76029878b003a 0x436a80750bf1 0x172027c003007e))) (q (q (w 0xc52d80170566 0x13c2fd40538002 0x31740bc8a5d0c12 0xfc03480030002) (w 0x6a027c01d0006 0x31743c5804f0ffa 0x1a0a00dc003003a 0x17bc348868b00a6)) (q (w 0x6e3c5801b0cfa 0x1e2c00d881310c1 0x6e001801d18ba 0x7c414980950181) (w 0x4002805f041e 0x1044dd8cd2803b 0x743368ce70083 0x6c24d80590f16)))) (q (q (q (w 0x744098072803b 0xc00280b90f16 0x5c17b899c803b 0x1a0430782b301e6) (w 0x1a442f785010f4e 0x1a4434180410d06 0x126c02c801d0c5a 0x7600d878b0002)) (q (w 0x23dc1038a9314c9 0x5e400e8a8d006a 0x224a020c0010036 0x40208487005e) (w 0xd3c0d5402f803a 0x7400d80030262 0x2ccc3c582f7002e 0x400180450083))) (q (q (w 0x1e2c17b801d0f82 0x8cc0434045805e 0x11410783b903e2 0x2ac2017c02f002e) (w 0x40178ce9017a 0x164054402f8036 0xec00540458e4e 0xc0488035008a)) (q (w 0x743e0801b0002 0x2c02240358f16 0x1f0400d80010006 0x1043c582f7003a) (w 0x1f04001843f006a 0x6e017878b003a 0x2e000800b0005 0x30c31a830b02f1))))) (q (q (q (q (w 0x6c2f5863f0c8e 0x740008003005e 0x2a1415980568037 0x26ec21e860f0d02) (w 0x1a0c20a84730fae 0x18b42f7868f0d22 0x6e3c580010036 0x2ab425d82931319)) (q (w 0x331c47b820714ca 0x142b180010046 0x8cc0fa401d8036 0x5ba011c0990a4a) (w 0x58401184d301da 0x40c0c8800101f2 0x6c07c87e50006 0x2ccc00b80050ac6))) (q (q (w 0x41c2f44023803a 0x56c01186090c0e 0xb400d801d002e 0xdc00e8017000a) (w 0x1400e8017009a 0xa00ec4a50006 0xe1400e8001008e 0xaa011c01b0246)) (q (w 0x56c01c899d02ca 0xdc00d80f9002e 0x2ccc00280290cbe 0xc1c28023002e) (w 0x8e00d815b0246 0x6c091838500bd 0x6c0628023003a 0x7607680de8037)))) (q (q (q (w 0x33a4401814f03e1 0x53c5324023814a 0x24409880a51562 0x40018005003a) (w 0x1e2c02a80c90a7a 0x8a00ec01b07ee 0x14f4001801d007a 0x1e2c00d80550192)) (q (w 0x1ec097823c803b 0x51407c813d01da 0x4c40aa80088047 0x14f400181e30122) (w 0x8c0ad80550192 0x43c5801b003a 0x12c00e4009800a 0x3c001401d8012))) (q (q (w 0x6c02a80c90a7a 0x2400e88930f16 0x3e04e80108013 0x40314011802e) (w 0x29200ec0090037 0x27400540238242 0xa634186ff0017 0x400483c30335)) (q (w 0x405183e68057 0x9c073402d8012 0xcc05240278006 0x1efc00b8003191e) (w 0xd2c024402f8f16 0x24013801a8067 0x3b405d813a8037 0x28e41fc40358002))))))) (q (q (q (q (q (w 0x18b431f86470c86 0x9c3e08003177a 0x3c27b40398f16 0x5c01387c10072) (w 0x2c62007c78b0036 0x172c22686470812 0x78c0528a8d0296 0x1f040018bbd0073)) (q (w 0xd40798ce30f16 0x3c00d8017004e 0x44002801c801f 0x3c3e089a90026) (w 0x338a008c78b000a 0x1f040018bbd0072 0x30f2009c78b0192 0x36c0d3813302c2))) (q (q (w 0x6e04e800113ae 0xc5a00ec121003d 0x1bfa00fc7211926 0xfc00f801b0042) (w 0x3240068003013a 0x7403e878b00aa 0x15400981111182 0xc5de80090022)) (q (w 0x1e2c002800f0f82 0x7414080a48027 0x1f0400880c900aa 0x1e2c64789b1000a) (w 0xc0098821001e 0x26145fc80228023 0x1ff40114013818e 0x1e2c0218013007e)))) (q (q (q (w 0x44059800318ba 0x40bc800f10ca 0x219402181e300a2 0x4e00780111352) (w 0xc08a80dd0239 0x3bc088800902da 0x4404b80010032 0x11fa009c013001e)) (q (w 0x3c00880130cda 0xc62e878b0326 0x4e00780111126 0x339c3fe86d519a5) (w 0xbc0bc80250cda 0x2cc007878b0002 0x4c00188210022 0x2cc0098032801f))) (q (q (w 0x3c3c5800d0f7e 0x492007c0110006 0x3c004801182c6 0x11d436e8006801f) (w 0x1e2c00b800f0116 0x4e01b800e800f 0x400180f101b1 0x19412c40138026)) (q (w 0x1024203839d09be 0x1c2398c930062 0x78c00280170166 0x289431c40078002) (w 0x78c43280070116 0x224c3c5802d002e 0x1e009800f000a 0x1400380ef01b1))))) (q (q (q (w 0xaa002c0010006 0x28400780150802 0x143e080030122 0x2440d880130f16) (w 0x4c00287c10006 0x3bc0af40078f16 0x1c000c00101da 0x191c0058724800f)) (q (w 0x1f0423984091002 0x1e2c0038017000a 0x1e2c01486388017 0x3c432800a801f) (w 0x1e2c3e08007002e 0x160008013000a 0x1efc050814b00f9 0xc277878b001a))) (w 0x4c002836703c6 0x480110002 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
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
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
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
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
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
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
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
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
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
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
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
  intro h67 h69 h73 h95 h96 h126 h128 h184
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u9 := (R u73 Z406 73)
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u124 := (R u128 (R u127 (R u96 Z3297 96) 127) 128)
  have u120 := (R u128 (R u127 (R u96 Z3299 96) 127) 128)
  have u112 := (R u128 (R u127 (R u96 Z3300 96) 127) 128)
  have u206 := (R u184 Z3826 184)
  have u208 := (R u184 Z3827 184)
  have u210 := (R u184 Z3828 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u214 := (R u184 Z3831 184)
  have u185 := (R Z3839 u212 212)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3862 u212 212)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3397 u213 213)
  have u140 := (R Z3434 u209 209)
  have u142 := (R Z3452 u207 207)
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
  have good : Claims4 f s2573322 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u9 9),Z1148,Z2223,Z3935⟩,⟨(R u73 (R u65 Z452 65) 73),(R Z1388 u95 95),Z2512,Z4040⟩,⟨(R Z695 u142 142),(R u34 (R u1 Z1668 1) 34),Z2912,(R Z4136 u112 112)⟩,⟨(R u82 Z909 82),(R Z1982 u167 167),Z3327,(R u82 Z909 82)⟩⟩,⟨⟨Z288,Z1192,Z2276,Z3956⟩,⟨(R u73 Z541 73),(R u96 Z1432 96),(R Z2615 u179 179),Z4059⟩,⟨Z723,Z1789,Z2989,(R Z4154 u120 120)⟩,⟨(R (R Z966 u67 67) u81 81),Z2029,Z3632,(R (R Z966 u67 67) u81 81)⟩⟩,⟨⟨Z334,(R u73 Z1267 73),Z2331,Z3976⟩,⟨Z599,(R (R Z1495 u95 95) u125 125),(R (R Z2699 u120 120) u124 124),Z4104⟩,⟨(R (R Z775 u95 95) u111 111),(R u98 Z1841 98),(R (R Z3093 u64 64) u188 188),(R (R Z775 u95 95) u111 111)⟩,⟨(R u82 Z1012 82),(R u73 Z2103 73),Z3866,(R u82 Z1012 82)⟩⟩,⟨⟨Z399,(R u82 Z1325 82),(R u63 Z2392 63),Z4020⟩,⟨Z628,(R u63 Z1568 63),Z2773,(R Z4120 u120 120)⟩,⟨Z808,(R u98 Z1936 98),(R (R Z3201 u64 64) u190 190),Z808⟩,⟨(R (R Z1075 u69 69) u81 81),Z2166,(R Z3914 u120 120),(R (R Z1075 u69 69) u81 81)⟩⟩⟩,⟨⟨⟨Z184,(R Z1155 u151 151),Z2229,(R Z3939 u126 126)⟩,⟨(R u73 Z486 73),(R (R Z1392 u95 95) u123 123),(R (R Z2538 u81 81) u97 97),Z4045⟩,⟨Z705,(R u98 Z1736 98),(R Z2935 u185 185),(R (R Z4140 u112 112) u126 126)⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R (R Z2005 u111 111) u119 119),Z3489,(R u82 (R (R Z916 u66 66) u81 81) 82)⟩⟩,⟨⟨Z300,Z1214,(R Z2300 u173 173),(R Z3960 u126 126)⟩,⟨Z548,Z1455,Z2623,(R Z4063 u124 124)⟩,⟨(R Z747 u143 143),(R u34 Z1800 34),(R (R Z3017 u124 124) u126 126),(R Z4158 u120 120)⟩,⟨(R u18 Z972 18),Z2044,Z3641,(R u18 Z972 18)⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z1274,Z2341,(R Z3980 u126 126)⟩,⟨Z607,Z1500,(R Z2722 u181 181),Z4108⟩,⟨Z779,Z1880,(R u63 Z3126 63),Z779⟩,⟨Z1037,(R u34 Z2131 34),Z3897,Z1037⟩⟩,⟨⟨Z403,(R u82 Z1334 82),(R u63 Z2399 63),(R Z4025 u112 112)⟩,⟨(R u73 Z645 73),(R u63 Z1573 63),(R u63 Z2808 63),(R Z4124 u112 112)⟩,⟨(R u96 Z815 96),(R u98 Z1943 98),(R u63 Z3240 63),(R u96 Z815 96)⟩,⟨(R u82 Z1103 82),Z2183,Z3918,(R u82 Z1103 82)⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z1167,Z2235,Z3945⟩,⟨(R Z511 u66 66),Z1403,(R u34 (R u18 Z2561 18) 34),(R Z4049 u126 126)⟩,⟨Z714,(R u98 Z1742 98),(R (R Z2960 u123 123) u125 125),(R Z4145 u120 120)⟩,⟨Z935,Z2011,Z3524,Z935⟩⟩,⟨⟨Z308,(R Z1231 u120 120),Z2320,Z3967⟩,⟨Z557,(R Z1470 u157 157),(R Z2643 u119 119),Z4083⟩,⟨Z751,(R u98 Z1827 98),(R u63 Z3025 63),(R Z4162 u120 120)⟩,⟨(R u82 Z998 82),Z2067,Z3691,(R u82 Z998 82)⟩⟩,⟨⟨Z353,Z1288,Z2364,Z3997⟩,⟨Z613,(R u96 Z1528 96),Z2736,(R Z4112 u124 124)⟩,⟨Z786,(R (R Z1900 u69 69) u97 97),(R u63 Z3136 63),Z786⟩,⟨Z1048,(R u98 Z2151 98),Z3904,Z1048⟩⟩,⟨⟨(R u73 (R u65 Z437 65) 73),(R Z1363 u155 155),(R (R Z2456 u64 64) u176 176),(R Z4030 u120 120)⟩,⟨(R u73 Z651 73),(R u128 (R u96 Z1648 96) 128),(R u63 Z2817 63),Z4128⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1950 98),(R u63 Z3244 63),(R u18 (R u1 Z833 1) 18)⟩,⟨(R u82 Z1113 82),(R Z2196 u171 171),Z3924,(R u82 Z1113 82)⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R Z1181 u95 95) u119 119),Z2258,Z3951⟩,⟨Z522,Z1423,(R u98 (R u82 Z2587 82) 98),Z4055⟩,⟨Z719,Z1769,Z2965,(R Z4150 u124 124)⟩,⟨Z950,Z2020,Z3582,Z950⟩⟩,⟨⟨Z315,(R Z1260 u9 9),(R (R Z2326 u111 111) u125 125),(R Z3972 u112 112)⟩,⟨(R Z588 u140 140),Z1479,Z2647,(R Z4095 u120 120)⟩,⟨(R Z771 u95 95),(R u98 Z1837 98),(R u63 Z3035 63),(R Z4166 u126 126)⟩,⟨(R u82 Z1008 82),Z2096,Z3774,(R u82 Z1008 82)⟩⟩,⟨⟨Z385,(R u18 Z1306 18),(R (R Z2381 u112 112) u126 126),(R Z4013 u124 124)⟩,⟨Z617,(R u96 Z1538 96),(R (R Z2750 u119 119) u125 125),Z4116⟩,⟨Z795,Z1905,(R u63 Z3140 63),Z795⟩,⟨Z1064,(R u98 Z2158 98),(R Z3909 u112 112),Z1064⟩⟩,⟨⟨(R u73 (R u65 Z446 65) 73),Z1369,(R (R Z2461 u64 64) u176 176),Z4034⟩,⟨Z660,(R u128 (R u96 Z1652 96) 128),(R u63 Z2824 63),(R Z4132 u126 126)⟩,⟨(R u18 Z894 18),Z1964,Z3317,(R u18 Z894 18)⟩,⟨(R u82 Z1120 82),(R Z2218 u111 111),Z3930,(R u82 Z1120 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R Z1151 u151 151),Z2224,(R Z3936 u120 120)⟩,⟨(R u73 Z455 73),(R (R Z1389 u95 95) u123 123),Z2513,(R Z4041 u112 112)⟩,⟨Z701,(R u34 (R u1 Z1669 1) 34),Z2920,(R (R Z4137 u112 112) u120 120)⟩,⟨(R u82 Z910 82),(R Z1983 u167 167),Z3328,(R u82 Z910 82)⟩⟩,⟨⟨Z293,(R u96 Z1210 96),Z2285,(R Z3957 u120 120)⟩,⟨(R u73 Z542 73),(R u96 Z1437 96),(R Z2616 u179 179),Z4060⟩,⟨Z724,(R (R Z1794 u67 67) u97 97),Z3001,Z4155⟩,⟨(R (R Z967 u67 67) u81 81),Z2031,Z3635,(R (R Z967 u67 67) u81 81)⟩⟩,⟨⟨Z335,Z1268,Z2332,(R Z3977 u120 120)⟩,⟨Z601,(R (R Z1496 u95 95) u125 125),Z2700,(R Z4105 u112 112)⟩,⟨(R (R Z776 u95 95) u111 111),Z1852,(R (R Z3094 u64 64) u188 188),(R (R Z776 u95 95) u111 111)⟩,⟨Z1021,(R u73 Z2106 73),Z3868,Z1021⟩⟩,⟨⟨Z400,(R u82 Z1329 82),(R u63 Z2394 63),Z4022⟩,⟨Z632,(R u63 Z1569 63),Z2789,Z4121⟩,⟨(R u96 Z809 96),(R u98 Z1937 98),(R u63 Z3237 63),(R u96 Z809 96)⟩,⟨Z1076,Z2170,Z3915,Z1076⟩⟩⟩,⟨⟨⟨Z185,Z1156,Z2230,Z3940⟩,⟨(R u73 Z491 73),(R (R Z1393 u95 95) u123 123),(R (R Z2539 u81 81) u97 97),(R Z4046 u120 120)⟩,⟨Z706,(R u98 Z1737 98),(R Z2938 u185 185),Z4142⟩,⟨Z917,(R (R Z2008 u111 111) u119 119),Z3496,Z917⟩⟩,⟨⟨Z302,(R u96 Z1216 96),(R Z2302 u173 173),Z3963⟩,⟨(R u73 Z550 73),Z1464,Z2636,(R Z4064 u126 126)⟩,⟨(R Z748 u143 143),(R u34 Z1801 34),(R u63 Z3019 63),Z4159⟩,⟨(R u18 Z981 18),(R (R Z2058 u112 112) u120 120),Z3644,(R u18 Z981 18)⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),(R u73 Z1277 73),Z2343,Z3985⟩,⟨Z610,Z1509,(R Z2724 u181 181),Z4109⟩,⟨Z781,Z1881,(R u63 Z3127 63),Z781⟩,⟨Z1038,(R u34 Z2135 34),Z3900,Z1038⟩⟩,⟨⟨Z404,Z1337,(R u63 Z2401 63),Z4027⟩,⟨Z647,(R u128 (R u96 Z1645 96) 128),(R u63 Z2811 63),Z4125⟩,⟨(R u96 Z817 96),(R u98 Z1944 98),(R u63 Z3241 63),(R u96 Z817 96)⟩,⟨(R u82 Z1107 82),(R Z2191 u171 171),Z3919,(R u82 Z1107 82)⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z1177 u95 95) u119 119),Z2240,Z3947⟩,⟨Z512,Z1404,(R u98 (R u82 Z2577 82) 98),Z4051⟩,⟨Z715,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2961 u123 123) u125 125),(R Z4146 u120 120)⟩,⟨Z940,Z2013,Z3525,Z940⟩⟩,⟨⟨Z309,Z1235,(R (R Z2323 u111 111) u125 125),Z3969⟩,⟨Z565,(R Z1471 u157 157),(R Z2644 u123 123),(R Z4085 u112 112)⟩,⟨Z752,(R u98 Z1828 98),(R u63 Z3029 63),(R (R Z4163 u120 120) u124 124)⟩,⟨(R u82 Z999 82),Z2076,Z3756,(R u82 Z999 82)⟩⟩,⟨⟨(R Z375 u136 136),(R u18 Z1290 18),(R (R Z2376 u112 112) u126 126),(R Z3999 u112 112)⟩,⟨Z614,(R u96 Z1529 96),Z2745,(R Z4113 u126 126)⟩,⟨Z788,(R (R Z1901 u69 69) u97 97),(R u63 Z3137 63),Z788⟩,⟨Z1051,(R u98 Z2152 98),Z3906,Z1051⟩⟩,⟨⟨(R u73 (R u65 Z440 65) 73),(R Z1364 u155 155),(R (R Z2458 u64 64) u176 176),Z4031⟩,⟨Z654,(R u96 Z1649 96),(R u63 Z2820 63),(R Z4129 u120 120)⟩,⟨(R u18 (R u1 Z836 1) 18),Z1958,(R u63 Z3245 63),(R u18 (R u1 Z836 1) 18)⟩,⟨(R u82 Z1114 82),Z2198,Z3926,(R u82 Z1114 82)⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z1182,(R (R Z2270 u112 112) u124 124),(R Z3952 u112 112)⟩,⟨Z529,(R u96 Z1425 96),Z2594,(R Z4056 u112 112)⟩,⟨Z720,Z1777,Z2966,(R Z4151 u126 126)⟩,⟨Z952,Z2021,Z3585,Z952⟩⟩,⟨⟨Z317,Z1262,(R (R Z2328 u111 111) u125 125),Z3973⟩,⟨(R Z590 u140 140),Z1481,Z2652,(R Z4099 u124 124)⟩,⟨(R Z772 u111 111),(R u98 Z1838 98),(R u63 Z3036 63),(R (R Z4167 u124 124) u126 126)⟩,⟨(R u82 Z1009 82),(R u73 Z2097 73),Z3823,(R u82 Z1009 82)⟩⟩,⟨⟨Z391,(R u82 Z1316 82),(R u63 Z2385 63),(R Z4015 u126 126)⟩,⟨Z618,(R u96 Z1540 96),(R (R Z2752 u119 119) u125 125),Z4117⟩,⟨Z804,(R u34 Z1906 34),(R (R Z3198 u64 64) u190 190),Z804⟩,⟨(R (R Z1070 u69 69) u81 81),(R u98 Z2160 98),Z3911,(R (R Z1070 u69 69) u81 81)⟩⟩,⟨⟨(R u73 (R u65 Z447 65) 73),Z1370,Z2488,Z4036⟩,⟨(R u73 Z663 73),(R u96 (R Z1653 u95 95) 96),(R u63 Z2826 63),(R Z4133 u112 112)⟩,⟨(R u18 (R Z900 u2 2) 18),Z1965,Z3318,(R u18 (R Z900 u2 2) 18)⟩,⟨(R u82 Z1121 82),(R (R Z2219 u111 111) u123 123),(R Z3931 u112 112),(R u82 Z1121 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z1153 u151 151),Z2227,Z3937⟩,⟨Z459,(R (R Z1390 u95 95) u123 123),Z2525,Z4043⟩,⟨Z702,(R u34 (R Z1729 u2 2) 34),(R Z2933 u185 185),(R Z4138 u112 112)⟩,⟨(R u82 Z912 82),(R Z1984 u167 167),Z3412,(R u82 Z912 82)⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),Z1211,(R Z2297 u173 173),Z3958⟩,⟨Z544,(R Z1444 u124 124),(R Z2619 u179 179),(R Z4061 u120 120)⟩,⟨Z726,(R (R Z1795 u67 67) u97 97),(R (R Z3012 u124 124) u126 126),(R Z4156 u124 124)⟩,⟨(R (R Z969 u67 67) u81 81),Z2034,Z3637,(R (R Z969 u67 67) u81 81)⟩⟩,⟨⟨Z336,(R u73 Z1271 73),Z2333,Z3978⟩,⟨Z604,(R (R Z1497 u95 95) u125 125),Z2719,Z4106⟩,⟨Z777,Z1866,(R (R Z3096 u64 64) u188 188),Z777⟩,⟨Z1023,(R u73 Z2109 73),Z3895,Z1023⟩⟩,⟨⟨Z401,(R u82 Z1331 82),(R u63 Z2396 63),Z4023⟩,⟨Z633,(R u63 Z1571 63),(R (R Z2800 u120 120) u126 126),(R Z4122 u124 124)⟩,⟨(R u96 Z811 96),(R u98 Z1938 98),(R u63 Z3238 63),(R u96 Z811 96)⟩,⟨(R u18 Z1081 18),Z2172,(R Z3916 u124 124),(R u18 Z1081 18)⟩⟩⟩,⟨⟨⟨Z187,Z1158,Z2232,Z3943⟩,⟨Z497,Z1394,(R u34 (R u18 Z2551 18) 34),Z4047⟩,⟨Z707,(R u98 Z1739 98),Z2958,Z4143⟩,⟨Z922,(R (R Z2009 u111 111) u119 119),Z3505,Z922⟩⟩,⟨⟨Z304,(R u96 Z1222 96),Z2307,Z3964⟩,⟨(R u73 Z551 73),Z1466,(R (R Z2641 u119 119) u123 123),Z4079⟩,⟨(R Z749 u143 143),(R u34 Z1812 34),(R u63 Z3023 63),(R Z4160 u124 124)⟩,⟨(R u18 Z985 18),(R (R Z2063 u112 112) u120 120),Z3661,(R u18 Z985 18)⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),(R u73 Z1280 73),Z2345,Z3993⟩,⟨Z611,Z1510,(R Z2726 u181 181),(R Z4110 u120 120)⟩,⟨Z782,Z1886,(R u63 Z3128 63),Z782⟩,⟨Z1044,(R u98 Z2145 98),Z3901,Z1044⟩⟩,⟨⟨Z405,Z1341,(R u63 Z2402 63),Z4028⟩,⟨Z648,(R u96 Z1646 96),(R u63 Z2814 63),Z4126⟩,⟨(R u96 Z820 96),(R u98 Z1948 98),(R u63 Z3242 63),(R u96 Z820 96)⟩,⟨(R u82 Z1108 82),(R Z2193 u171 171),Z3922,(R u82 Z1108 82)⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),(R (R Z1179 u95 95) u119 119),Z2242,Z3949⟩,⟨Z518,(R Z1420 u32 32),(R u98 (R u82 Z2583 82) 98),Z4053⟩,⟨Z717,Z1746,(R Z2962 u123 123),Z4147⟩,⟨Z941,Z2016,Z3560,Z941⟩⟩,⟨⟨Z310,Z1236,(R Z2324 u111 111),Z3970⟩,⟨Z571,(R Z1473 u157 157),(R (R Z2645 u119 119) u123 123),Z4091⟩,⟨Z755,(R u98 Z1829 98),(R u63 Z3030 63),(R (R Z4164 u120 120) u126 126)⟩,⟨(R u82 Z1000 82),Z2093,Z3765,(R u82 Z1000 82)⟩⟩,⟨⟨Z380,(R u18 Z1299 18),(R (R Z2378 u112 112) u126 126),Z4007⟩,⟨Z615,Z1532,(R (R Z2747 u119 119) u125 125),Z4114⟩,⟨Z790,(R (R Z1903 u69 69) u97 97),(R u63 Z3138 63),Z790⟩,⟨Z1053,(R u98 Z2154 98),Z3907,Z1053⟩⟩,⟨⟨(R u73 (R u65 Z441 65) 73),(R Z1366 u155 155),(R (R Z2459 u64 64) u176 176),(R Z4032 u124 124)⟩,⟨(R u73 Z656 73),(R u128 (R u96 Z1650 96) 128),(R u63 Z2821 63),Z4130⟩,⟨(R u18 (R u1 Z838 1) 18),Z1961,(R u63 Z3246 63),(R u18 (R u1 Z838 1) 18)⟩,⟨(R u82 Z1115 82),Z2205,Z3928,(R u82 Z1115 82)⟩⟩⟩,⟨⟨⟨Z262,Z1186,(R (R Z2274 u112 112) u124 124),Z3954⟩,⟨Z531,(R u96 Z1426 96),Z2606,Z4057⟩,⟨Z721,Z1778,Z2977,(R Z4152 u126 126)⟩,⟨Z961,Z2025,Z3586,Z961⟩⟩,⟨⟨Z318,(R u73 Z1264 73),Z2329,Z3974⟩,⟨Z593,Z1490,Z2664,(R Z4101 u126 126)⟩,⟨(R (R Z773 u95 95) u111 111),(R u98 Z1839 98),(R u63 Z3037 63),(R (R Z773 u95 95) u111 111)⟩,⟨(R u82 Z1010 82),(R u73 Z2100 73),Z3848,(R u82 Z1010 82)⟩⟩,⟨⟨Z395,(R u82 Z1319 82),(R u63 Z2388 63),Z4017⟩,⟨Z621,(R Z1551 u126 126),Z2753,Z4118⟩,⟨Z805,(R u34 Z1916 34),(R (R Z3199 u64 64) u190 190),Z805⟩,⟨(R (R Z1072 u69 69) u81 81),(R u98 Z2161 98),Z3912,(R (R Z1072 u69 69) u81 81)⟩⟩,⟨⟨(R u73 (R u65 Z449 65) 73),Z1375,Z2499,Z4038⟩,⟨Z671,(R u34 (R u1 Z1663 1) 34),Z2862,(R Z4134 u112 112)⟩,⟨(R u82 Z906 82),Z1968,Z3319,(R u82 Z906 82)⟩,⟨Z1126,(R (R Z2221 u111 111) u123 123),Z3933,Z1126⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z1154 u151 151),Z2228,(R Z3938 u124 124)⟩,⟨(R (R Z484 u2 2) u9 9),(R Z1391 u123 123),(R (R Z2537 u81 81) u97 97),Z4044⟩,⟨Z703,(R u98 Z1735 98),(R Z2934 u185 185),(R (R Z4139 u112 112) u124 124)⟩,⟨(R u82 Z914 82),Z1997,Z3488,(R u82 Z914 82)⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),(R u96 Z1213 96),(R Z2299 u173 173),(R Z3959 u124 124)⟩,⟨Z545,Z1447,(R Z2620 u179 179),Z4062⟩,⟨Z735,(R (R Z1796 u67 67) u97 97),(R (R Z3013 u124 124) u126 126),(R Z4157 u126 126)⟩,⟨Z970,Z2041,Z3639,Z970⟩⟩,⟨⟨Z346,(R u73 Z1273 73),Z2339,(R Z3979 u124 124)⟩,⟨Z605,(R (R Z1499 u95 95) u125 125),(R Z2721 u181 181),Z4107⟩,⟨Z778,Z1875,(R u63 Z3125 63),Z778⟩,⟨Z1025,(R u34 Z2122 34),Z3896,Z1025⟩⟩,⟨⟨Z402,(R u82 Z1332 82),(R u63 Z2398 63),Z4024⟩,⟨Z634,(R u63 Z1572 63),(R (R Z2805 u120 120) u126 126),(R Z4123 u126 126)⟩,⟨Z814,(R u98 Z1942 98),(R u63 Z3239 63),Z814⟩,⟨(R u18 Z1082 18),Z2174,(R Z3917 u126 126),(R u18 Z1082 18)⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z1161,Z2233,Z3944⟩,⟨Z498,Z1398,(R u34 (R u18 Z2560 18) 34),(R Z4048 u124 124)⟩,⟨Z709,(R u98 Z1740 98),(R (R Z2959 u123 123) u125 125),Z4144⟩,⟨Z934,(R (R Z2010 u111 111) u119 119),Z3506,Z934⟩⟩,⟨⟨Z307,(R u96 Z1225 96),Z2311,Z3965⟩,⟨(R u73 Z554 73),(R Z1469 u157 157),(R (R Z2642 u119 119) u123 123),Z4081⟩,⟨(R Z750 u143 143),(R u98 Z1826 98),(R u63 Z3024 63),(R Z4161 u126 126)⟩,⟨(R u82 Z997 82),Z2064,Z3670,(R u82 Z997 82)⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),(R Z1283 u81 81),Z2362,Z3995⟩,⟨Z612,(R u96 Z1527 96),Z2732,Z4111⟩,⟨Z784,Z1892,(R u63 Z3135 63),Z784⟩,⟨Z1046,(R u98 Z2148 98),Z3902,Z1046⟩⟩,⟨⟨(R u73 (R u65 Z434 65) 73),Z1347,Z2448,Z4029⟩,⟨(R u73 Z650 73),(R u128 (R u96 Z1647 96) 128),(R u63 Z2815 63),Z4127⟩,⟨(R Z825 u112 112),(R u98 Z1949 98),(R u63 Z3243 63),(R Z825 u112 112)⟩,⟨(R u82 Z1109 82),(R Z2195 u171 171),Z3923,(R u82 Z1109 82)⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z1180 u95 95) u119 119),Z2253,Z3950⟩,⟨Z519,(R u96 Z1421 96),(R u98 (R u82 Z2586 82) 98),Z4054⟩,⟨Z718,Z1763,(R (R Z2964 u123 123) u125 125),Z4148⟩,⟨Z948,Z2019,Z3561,Z948⟩⟩,⟨⟨Z314,Z1248,(R (R Z2325 u111 111) u125 125),Z3971⟩,⟨Z585,Z1478,(R (R Z2646 u119 119) u123 123),Z4093⟩,⟨Z761,(R u98 Z1836 98),(R u63 Z3031 63),(R Z4165 u124 124)⟩,⟨(R u82 Z1007 82),(R u73 Z2094 73),Z3773,(R u82 Z1007 82)⟩⟩,⟨⟨Z382,(R u18 Z1303 18),(R (R Z2379 u112 112) u126 126),(R Z4009 u120 120)⟩,⟨Z616,Z1534,(R (R Z2748 u119 119) u125 125),(R Z4115 u112 112)⟩,⟨Z792,(R (R Z1904 u69 69) u97 97),(R u63 Z3139 63),Z792⟩,⟨Z1058,(R u98 Z2157 98),Z3908,Z1058⟩⟩,⟨⟨(R u73 (R u65 Z443 65) 73),(R Z1367 u155 155),(R (R Z2460 u64 64) u176 176),(R Z4033 u126 126)⟩,⟨(R u73 Z657 73),(R u128 (R u96 Z1651 96) 128),(R u63 Z2823 63),(R Z4131 u124 124)⟩,⟨(R u18 (R u1 Z840 1) 18),Z1962,(R (R (R u63 Z3247 63) u64 64) u191 191),(R u18 (R u1 Z840 1) 18)⟩,⟨(R u82 Z1119 82),(R (R Z2217 u111 111) u123 123),Z3929,(R u82 Z1119 82)⟩⟩⟩,⟨⟨⟨Z287,Z1189,(R (R Z2275 u112 112) u124 124),Z3955⟩,⟨(R u73 Z539 73),Z1428,Z2613,Z4058⟩,⟨Z722,Z1780,Z2978,Z4153⟩,⟨(R (R Z964 u67 67) u81 81),Z2028,Z3613,(R (R Z964 u67 67) u81 81)⟩⟩,⟨⟨Z320,Z1265,Z2330,Z3975⟩,⟨Z594,(R Z1494 u95 95),(R (R Z2694 u120 120) u124 124),Z4103⟩,⟨(R (R Z774 u95 95) u111 111),(R u98 Z1840 98),(R (R Z3092 u64 64) u188 188),(R (R Z774 u95 95) u111 111)⟩,⟨(R u82 Z1011 82),Z2102,Z3854,(R u82 Z1011 82)⟩⟩,⟨⟨Z398,(R u82 Z1323 82),(R u63 Z2390 63),Z4018⟩,⟨Z622,(R u63 Z1566 63),Z2755,Z4119⟩,⟨(R u96 Z806 96),(R u98 Z1932 98),(R (R Z3200 u64 64) u190 190),(R u96 Z806 96)⟩,⟨(R (R Z1074 u69 69) u81 81),(R u98 Z2163 98),Z3913,(R (R Z1074 u69 69) u81 81)⟩⟩,⟨⟨(R u73 (R u65 Z450 65) 73),Z1381,Z2511,Z4039⟩,⟨(R Z694 u142 142),(R u34 (R u1 Z1666 1) 34),Z2871,(R Z4135 u112 112)⟩,⟨(R u82 Z907 82),(R Z1979 u167 167),Z3325,(R u82 Z907 82)⟩,⟨Z1129,(R (R Z2222 u111 111) u123 123),Z3934,Z1129⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
