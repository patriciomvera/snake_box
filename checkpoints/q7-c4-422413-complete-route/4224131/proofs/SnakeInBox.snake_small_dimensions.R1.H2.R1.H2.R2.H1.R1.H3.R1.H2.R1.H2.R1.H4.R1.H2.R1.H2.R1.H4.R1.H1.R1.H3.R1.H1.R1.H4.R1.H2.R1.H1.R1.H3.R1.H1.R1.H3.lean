import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s2568945 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 15704342624) (lf 90119) (lf 90119)) (lf 1450125) (lf 5973401623) (lf 3195173)) (node (lf 43433863536647) (lf 3825655831) (lf 16980353181) (lf 3514795)) (node (lf 1253401) (lf 106115489988768) (lf 13429788191944845590604) (lf 10200834072)) (node (lf 35736342749209) (lf 7315496973) (lf 8121131097) (lf 11677728814))) (node (node (node (lf 4765048839) (lf 138554572243056) (lf 4765048839) (lf 4765048839)) (lf 8781442908838841073806) (lf 48934106603545) (lf 3162419)) (node (lf 7674566190327676371080) (lf 66524279136281) (lf 827491) (lf 3342701)) (node (lf 972865490711134356) (lf 1745101) (lf 1958063) (lf 10469269532)) (node (lf 88521156264080) (lf 53331750412365) (lf 1711436585662906428) (lf 133053121708086))) (node (node (lf 109960827576454) (lf 106114751783057) (lf 136903762043033) (lf 3473729)) (node (lf 12013756563) (lf 103366643826858) (lf 127558517047462) (lf 3342711)) (node (lf 12550643867) (lf 5973352521) (lf 7718330419) (lf 11677319198)) (node (lf 11745419399) (lf 131955422757064) (lf 3227907) (lf 117660629778496))) (node (node (lf 7453250302387237781643) (lf 133602945163411) (lf 122060556353690) (lf 3342667)) (node (lf 30238650327059) (lf 12953559227) (lf 1630362445917274154) (lf 95667175669776)) (node (lf 8117288054694580748428) (lf 58829174317131) (lf 136905641320661) (lf 12482723875)) (node (lf 10994520702000933650442) (lf 5973385237) (lf 3522833) (lf 14362001486)))) (node (node (node (node (lf 1138823) (lf 16912449632) (lf 1138823) (lf 1138823)) (lf 1941645) (lf 119311441748119) (lf 3326245)) (node (lf 79174434898054) (lf 11437233557518980268054) (lf 1827031) (lf 3342691)) (node (lf 84628054144109948558278664) (lf 12953452704) (lf 139104127639757) (lf 105563317338136)) (node (lf 53330676293663) (lf 13758980237) (lf 8120901689) (lf 133052584837166))) (node (node (lf 10134610055) (lf 1450033) (lf 48934106505241) (lf 3522871)) (node (lf 7674638256168252833928) (lf 66524816023593) (lf 16040927459) (lf 3457393)) (node (lf 1269787) (lf 47834057990151) (lf 13577312604388730732592) (lf 105563585773596)) (node (lf 319523) (lf 62127843434569) (lf 139104664395965) (lf 12482797626))) (node (node (lf 5033271307) (lf 16174817457) (lf 977398781112287384) (lf 3178821)) (node (lf 29138736029715) (lf 1548349) (lf 13282160193960214593576) (lf 3219847)) (node (lf 1286173) (lf 7047028745) (lf 134706483585203) (lf 548894)) (node (lf 7046766631) (lf 1728595) (lf 3350935) (lf 131954281152576))) (node (node (lf 112710479126669) (lf 133053390676114) (lf 1810525) (lf 3490127)) (node (lf 47832447049751) (lf 16980091067) (lf 130307900137643) (lf 9664225296)) (node (lf 8117414157133615890572) (lf 15772262603) (lf 136355885498580) (lf 786467)) (node (lf 15772016811) (lf 14564368595) (lf 3522841) (lf 16107044942)))) (node (node (node (node (lf 1105927) (lf 16643981413) (lf 1105927) (lf 1105927)) (lf 1360113478899417126) (lf 999917878962176198) (lf 3326247)) (node (lf 44533509398541) (lf 12282380438) (lf 1585320401323098144) (lf 3342697)) (node (lf 88520954929301) (lf 598083) (lf 16980517101) (lf 10201333784)) (node (lf 53330676293661) (lf 15906611405) (lf 136905574121688) (lf 105565330604086))) (node (node (lf 13355901063) (lf 62126769446959) (lf 66526963769417) (lf 3473723)) (node (lf 1812127763) (lf 33539064422427) (lf 16040927399) (lf 3539315)) (node (lf 32437539397651) (lf 13490512007) (lf 1085498367919587504) (lf 10469769244)) (node (lf 434217) (lf 62127843434513) (lf 139104597278908) (lf 12483076154))) (node (node (lf 5033385995) (lf 32439284441139) (lf 14967087259) (lf 3293509)) (node (lf 116558434312338) (lf 33539064504349) (lf 16712016073) (lf 3473789)) (node (lf 51131384569877) (lf 13490512009) (lf 134156727763122) (lf 827422)) (node (lf 3825541129) (lf 16309215443) (lf 3383707) (lf 639043))) (node (node (lf 25840603766799) (lf 3825639445) (lf 53332555702301) (lf 3211609)) (node (lf 100615582834823) (lf 139101174472861) (lf 1071986469458493610) (lf 9664503824)) (node (lf 1288047087694561294) (lf 1679437) (lf 991319) (lf 16643981347)) (node (lf 102816082649227) (lf 14832836821) (lf 3490077) (lf 14362083414)))) (node (node (node (node (lf 2617368583) (lf 136355146301546) (lf 2617368583) (lf 2617368583)) (lf 97318524510351) (lf 999917878962077846) (lf 3408175)) (node (lf 82209907429036952849072136) (lf 35737953558581) (lf 1859683) (lf 3506539)) (node (lf 119307817394325) (lf 696393) (lf 1974511) (lf 133051108442136)) (node (lf 88521223381137) (lf 1504246261309063182) (lf 16712007896) (lf 12214599734))) (node (node (lf 9740205152083657170950) (lf 62126769446929) (lf 136903762043093) (lf 3350935)) (node (lf 14161191059) (lf 1414162721943142426) (lf 15235342503) (lf 3162487)) (node (lf 10404224881745549475850) (lf 5436416071) (lf 1990771) (lf 133051376877596)) (node (lf 30239724199943) (lf 53331750363153) (lf 1949918) (lf 136351925076026))) (node (node (lf 13624270987) (lf 63225878437907) (lf 14967005387) (lf 3293511)) (node (lf 17044108140551) (lf 68723839311925) (lf 59930565173323) (lf 83572547584016)) (node (lf 121506840682651) (lf 15638143177) (lf 68727597867061) (lf 16643981342)) (node (lf 32438747488267) (lf 1089988771796639890) (lf 3195149) (lf 16107044931))) (node (node (lf 43432789794827) (lf 1499191) (lf 16980353237) (lf 3375457)) (node (lf 118209782145159) (lf 1441187618913452080) (lf 68727060930667) (lf 136349106503696)) (node (lf 18144022470673) (lf 7315529805) (lf 712759) (lf 105564793733166)) (node (lf 1548459) (lf 16443416725) (lf 3473695) (lf 133055269191766))))) (node (node (node (node (node (lf 155655) (lf 16107044960) (lf 155655) (lf 155655)) (lf 1941681) (lf 5839052823) (lf 3227941)) (node (lf 43433863667727) (lf 3691405351) (lf 139103053717661) (lf 3539297)) (node (lf 48932092846103) (lf 12953551024) (lf 139104396091627) (lf 95667712540696)) (node (lf 53328528793625) (lf 14027432139) (lf 8121131065) (lf 11677769774))) (node (node (node (lf 9597689991) (lf 136355683172466) (lf 9597689991) (lf 9597689991)) (lf 1071953480082866318) (lf 53332287348809) (lf 3309875)) (node (lf 7674638247921714299016) (lf 35737953542169) (lf 860261) (lf 3285391)) (node (lf 972861642219094152) (lf 14228750536) (lf 1974385) (lf 95667980976156)) (node (lf 105563922071704) (lf 62127843434573) (lf 1711436585126035516) (lf 136351656640566))) (node (node (lf 109961364447366) (lf 132504104607919) (lf 136903762026649) (lf 3506497)) (node (lf 14161240211) (lf 103366643826842) (lf 130857454583974) (lf 3424633)) (node (lf 12550627475) (lf 7047094345) (lf 13651113095330339110962) (lf 12214255646)) (node (lf 12282290311) (lf 114912656949392) (lf 3260675) (lf 12885688384))) (node (node (lf 1207006483456303114) (lf 133603213598867) (lf 122060556288154) (lf 3359055)) (node (lf 47830836371475) (lf 106115557187741) (lf 1630361895557480490) (lf 100065222246416)) (node (lf 8117414157133615939732) (lf 58829174300683) (lf 139104664576213) (lf 12885426211)) (node (lf 10994736874783047434250) (lf 7852499029) (lf 3162391) (lf 786510)))) (node (node (node (node (lf 1204359) (lf 15704342629) (lf 1204359) (lf 1204359)) (lf 1062952877965000844) (lf 122610110881943) (lf 3162407)) (node (lf 95667109314694) (lf 100617327796375) (lf 53332555800657) (lf 3178857)) (node (lf 84628054252200188107210772) (lf 581699) (lf 16980484331) (lf 10201096216)) (node (lf 53328528777241) (lf 14832771277) (lf 66527500640313) (lf 136351119769646))) (node (node (lf 11208351879) (lf 35737416622121) (lf 66526426882073) (lf 3211577)) (node (lf 1204243) (lf 66524816023577) (lf 15638225095) (lf 3482023)) (node (lf 17044376608787) (lf 12027664485213765386246) (lf 1657386792527724592) (lf 10469531676)) (node (lf 352291) (lf 44535523123217) (lf 139104127525053) (lf 12482887738))) (node (node (lf 1812062219) (lf 16174686353) (lf 1117012018828214424) (lf 3195205)) (node (lf 46731190542357) (lf 35738222026805) (lf 13282196222757233557544) (lf 3375485)) (node (lf 33537051025429) (lf 14027399367) (lf 133605898215603) (lf 639006)) (node (lf 3825606697) (lf 14430150867) (lf 3482023) (lf 133053792796736))) (node (node (lf 13758505101) (lf 3825639475) (lf 68725987057749) (lf 3539279)) (node (lf 84023517546404981246148614) (lf 139100906021021) (lf 131407411765419) (lf 9664315408)) (node (lf 17044242358287) (lf 13758980235) (lf 138554908754132) (lf 15704342563)) (node (lf 12550758539) (lf 14832804051) (lf 3244315) (lf 16241279054)))) (node (node (node (node (lf 1006706695) (lf 16912449637) (lf 1006706695) (lf 1006706695)) (lf 1360113478899417102) (lf 8191327264458147414166) (lf 3162411)) (node (lf 82208726765350394861289480) (lf 100617260679318) (lf 1585320401323032608) (lf 3359083)) (node (lf 119307280507029) (lf 630851) (lf 16175177933) (lf 10201374744)) (node (lf 53328528744465) (lf 14832738445) (lf 16712106216) (lf 12214362166))) (node (node (lf 13356032135) (lf 62125695688721) (lf 53332287234073) (lf 3506491)) (node (lf 3422773267) (lf 1414163272303001642) (lf 15637995687) (lf 3277173)) (node (lf 32437539397643) (lf 14430036103) (lf 1085498367919390896) (lf 10469810204)) (node (lf 1315106070263562274) (lf 62128917192781) (lf 139104060407996) (lf 128655343566906))) (node (node (lf 10403029131) (lf 63225878454323) (lf 14832787659) (lf 3342661)) (node (lf 116558702747794) (lf 68723570860085) (lf 136905372803273) (lf 3506557)) (node (lf 85835946946058649289785356) (lf 14564335817) (lf 133605831098546) (lf 15704342558)) (node (lf 7046897705) (lf 14430134419) (lf 3178761) (lf 14362001475))) (node (node (lf 43432789811215) (lf 7852204085) (lf 68725987057693) (lf 3277145)) (node (lf 118207768879239) (lf 16980091037) (lf 1062978719843958954) (lf 128652524994576)) (node (lf 1288046537603203086) (lf 5436448843) (lf 991287) (lf 16912449571)) (node (lf 129204361715851) (lf 16443449557) (lf 3359007) (lf 14362124374)))) (node (node (node (node (lf 4764852231) (lf 138554169589866) (lf 4764852231) (lf 4764852231)) (lf 97318524477583) (lf 999917328870719638) (lf 3457327)) (node (lf 114908697059465) (lf 35737953558569) (lf 13060808269526108487714) (lf 3539307)) (node (lf 119307280490633) (lf 11953940565911115726914) (lf 16175194287) (lf 136349643374616)) (node (lf 106113677893785) (lf 1504246261309030414) (lf 2072701) (lf 12214640694))) (node (node (lf 84122371432583) (lf 12953460911) (lf 119311441764505) (lf 3375425)) (node (lf 10403111059) (lf 103916399648939) (lf 16040648871) (lf 3252619)) (node (lf 10537361555) (lf 5973286983) (lf 7852679267) (lf 136349911810076)) (node (lf 10846928731713944436742) (lf 62128917192721) (lf 3162371) (lf 138550948364346))) (node (node (lf 11476885643) (lf 92487031301390908245950482) (lf 14967005339) (lf 3342663)) (node (lf 30238650343447) (lf 68723839311901) (lf 59930564976683) (lf 85771570872336)) (node (lf 86322065875085) (lf 14564270217) (lf 68727329169461) (lf 16912449566)) (node (lf 58827831894059) (lf 1744981) (lf 3326221) (lf 16241279043))) (node (node (lf 43433863536651) (lf 3825655859) (lf 14832803997) (lf 3408225)) (node (lf 819738705199775878) (lf 1441187618913452064) (lf 62129722712141) (lf 138548129792016)) (node (lf 35736342749213) (lf 5436448781) (lf 1684412238985347126) (lf 11677491246)) (node (lf 1400973) (lf 1761367) (lf 3490079) (lf 136353804124246))))) (node (node (node (node (node (lf 548871) (lf 16241279072) (lf 548871) (lf 548871)) (lf 1548429) (lf 12617969311018801217558) (lf 3260709)) (node (lf 96216999387275) (lf 3691405335) (lf 139103053652125) (lf 3162467)) (node (lf 48932092846089) (lf 12953551008) (lf 132507057873101) (lf 100065759117336)) (node (lf 35736342749201) (lf 14832738507) (lf 8121032793) (lf 128654538260526))) (node (node (node (lf 11208302727) (lf 138554706460786) (lf 11208302727) (lf 11208302727)) (lf 1071953480082833550) (lf 66526963769431) (lf 3326259)) (node (lf 7674638256168252850316) (lf 66524816023605) (lf 893029) (lf 3375473)) (node (lf 972865490711134344) (lf 1630279) (lf 1657386792527921232) (lf 100066027552796)) (node (lf 105563922071696) (lf 44535523155985) (lf 139104664527069) (lf 138550679928886))) (node (node (lf 1138699) (lf 132503030849681) (lf 136903761928345) (lf 3522881)) (node (lf 14161436819) (lf 103366643761306) (lf 130857051930790) (lf 3449251)) (node (lf 12550627467) (lf 7047159881) (lf 134706483716307) (lf 12482723870)) (node (lf 100067236438150) (lf 131955422757008) (lf 3293443) (lf 12885729344))) (node (node (lf 86321394720907) (lf 102266796662930) (lf 120960373571738) (lf 3408207)) (node (lf 30238650327047) (lf 139101174472891) (lf 131407546245323) (lf 102264245534736)) (node (lf 8117414157133615939724) (lf 12175202411205714526218) (lf 139104933028053) (lf 639011)) (node (lf 10994736881380117200906) (lf 6241820693) (lf 3277079) (lf 827470)))) (node (node (node (node (lf 1204363) (lf 16107044965) (lf 1204363) (lf 1204363)) (lf 1433647) (lf 119311441649815) (lf 3211559)) (node (lf 1187857) (lf 100617260679318) (lf 53332555735073) (lf 3211625)) (node (lf 84628054252200188107210760) (lf 614467) (lf 15906726093) (lf 10201186328)) (node (lf 35736342732817) (lf 15906513101) (lf 13872496542763149099064) (lf 138550143057966))) (node (node (lf 13355835527) (lf 62125695688745) (lf 66526963769429) (lf 3359035)) (node (lf 1543675923) (lf 94300641405253634983526424) (lf 15638225063) (lf 3506545)) (node (lf 17044376608779) (lf 14430052551) (lf 1657386792259289136) (lf 10469621788)) (node (lf 417827) (lf 62128917192783) (lf 139104597410012) (lf 117660227125306))) (node (node (lf 2885804043) (lf 132504104607889) (lf 14967087315) (lf 3227973)) (node (lf 86321931657363) (lf 35738222026781) (lf 16712081641) (lf 3391869)) (node (lf 33537051025421) (lf 14564270279) (lf 134156727894226) (lf 14362001438)) (node (lf 3288670217) (lf 133605092925651) (lf 3514795) (lf 136352327729216))) (node (node (lf 13758603405) (lf 7852171315) (lf 53332555767837) (lf 3359063)) (node (lf 100615582834835) (lf 12953559197) (lf 1071986469458690250) (lf 117657408552976)) (node (lf 1288047087694594070) (lf 15772246155) (lf 138555110105300) (lf 16107044899)) (node (lf 15772115115) (lf 16443416787) (lf 3293467) (lf 16643981390)))) (node (node (node (node (lf 4764803079) (lf 131957099724906) (lf 4764803079) (lf 4764803079)) (lf 1360113478899384334) (lf 999917878962176150) (lf 3244331)) (node (lf 82209907356971112272592904) (lf 12282282134) (lf 1585320401054597152) (lf 3391851)) (node (lf 88520954929289) (lf 696387) (lf 16980484301) (lf 128653061865496)) (node (lf 53330676293657) (lf 8707854109071898132620) (lf 16712106200) (lf 12214452278))) (node (node (lf 22541666230281) (lf 35737416572945) (lf 66526963769369) (lf 3522875)) (node (lf 10403094675) (lf 1414163272303001626) (lf 16040878279) (lf 3309941)) (node (lf 32437673615379) (lf 117661167575174) (lf 1085498367650955440) (lf 128653330300956)) (node (lf 1368103) (lf 53331750395921) (lf 1139544861982818492) (lf 131953878499386))) (node (node (lf 10403045515) (lf 32439284424723) (lf 14832787611) (lf 3162439)) (node (lf 1237015) (lf 68723570860061) (lf 136355549880520) (lf 3539325)) (node (lf 85837127663781805736280084) (lf 15638077641) (lf 2007157) (lf 16107044894)) (node (lf 7046766601) (lf 133605092909203) (lf 3211529) (lf 786499))) (node (node (lf 43433863553039) (lf 4094074901) (lf 68725718556701) (lf 3244381)) (node (lf 118209782161559) (lf 1581121) (lf 1071985919098699946) (lf 131951059927056)) (node (lf 1318945) (lf 6241755211) (lf 942167) (lf 100067235512366)) (node (lf 129205167022219) (lf 14564368533) (lf 3408159) (lf 128657222615126)))) (node (node (node (node (lf 2617434119) (lf 133057014022256) (lf 2617434119) (lf 2617434119)) (lf 792729753094504590) (lf 1777753) (lf 3506479)) (node (lf 114909770817679) (lf 35737953558553) (lf 16309379299) (lf 3244397)) (node (lf 720660063086346376) (lf 1679561) (lf 1958123) (lf 138548666662936)) (node (lf 106113677893777) (lf 1504245711217672206) (lf 1711436585663037532) (lf 128655075131446))) (node (node (lf 110511187370119) (lf 11879702673) (lf 136903762043081) (lf 3408193)) (node (lf 12013723795) (lf 103916399648923) (lf 130857454813382) (lf 3277175)) (node (lf 102814874558603) (lf 7047028807) (lf 7852679219) (lf 138548935098396)) (node (lf 100617059360903) (lf 132505178579089) (lf 3187075) (lf 12885450816))) (node (node (lf 13624369291) (lf 102816619585683) (lf 14966939803) (lf 3162443)) (node (lf 47830836387863) (lf 68723570810909) (lf 1630362445917470794) (lf 9663922192)) (node (lf 121508719763613) (lf 15638012041) (lf 112434528969722038816768052) (lf 11677319203)) (node (lf 58827026554891) (lf 6241853525) (lf 3457297) (lf 16643981379))) (node (node (lf 25840603750407) (lf 31339772698647) (lf 16980353229) (lf 3473761)) (node (lf 963853893275631750) (lf 1441187618913386528) (lf 68727060930637) (lf 85772107743256)) (node (lf 53328528793629) (lf 7315628109) (lf 2039929) (lf 11677581358)) (node (lf 1941675) (lf 5973401671) (lf 3522847) (lf 138552827412566))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 16643981408) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1941693) (lf 119311441748167) (lf 3309861)) (node (lf 96216999387271) (lf 3691307031) (lf 1135028616360984732) (lf 3309923)) (node (lf 84626873552489231146975240) (lf 106115489988768) (lf 16175177963) (lf 102264782405656)) (node (lf 53328528793617) (lf 15906480331) (lf 8121032761) (lf 131953073193006))) (node (node (node (lf 13355786375) (lf 138555109113976) (lf 13355786375) (lf 13355786375)) (lf 1071952929991475342) (lf 53332287348761) (lf 3359031)) (node (lf 7674638256168252850312) (lf 35737953443865) (lf 958565) (lf 3408241)) (node (lf 972865490711117960) (lf 47834058006599) (lf 1657386792527921200) (lf 102265050841116)) (node (lf 105563922038928) (lf 53331750412361) (lf 139104664527037) (lf 105565599039546))) (node (node (lf 1006739467) (lf 12953460881) (lf 1117012018962530504) (lf 3547567)) (node (lf 1220629) (lf 102816283967642) (lf 1908841) (lf 3187075)) (node (lf 837755303000948874) (lf 5973286921) (lf 134706483716275) (lf 12885426206)) (node (lf 3825541159) (lf 131955422724240) (lf 3326211) (lf 128655746220096))) (node (node (lf 10537279629) (lf 133053122240658) (lf 122059885199514) (lf 3457359)) (node (lf 47830836371463) (lf 12685107357) (lf 130307900334283) (lf 105562780467216)) (node (lf 8117414155484147122316) (lf 12175328511995280900106) (lf 138555110105330) (lf 14362001443)) (node (lf 12550791339) (lf 7852433429) (lf 3424537) (lf 15704342606)))) (node (node (node (node (lf 9799024774) (lf 16241279077) (lf 9799024774) (lf 9799024774)) (lf 11142049619144025096206) (lf 118211661586583) (lf 3309863)) (node (lf 44532435656719) (lf 12282380454) (lf 1585320401323098192) (lf 3309929)) (node (lf 84628054252200188107194376) (lf 811075) (lf 139104396091597) (lf 117657945423896)) (node (lf 53328528777233) (lf 14027432077) (lf 136905641238745) (lf 102266795671606))) (node (node (lf 11208417415) (lf 35737416622097) (lf 53332287332377) (lf 3391803)) (node (lf 1812111379) (lf 1531963) (lf 16040927431) (lf 3539313)) (node (lf 32437673631771) (lf 118210990497927) (lf 1085498367919587536) (lf 117658213859356)) (node (lf 811043) (lf 53331750412305) (lf 139104597409980) (lf 12483035194))) (node (node (lf 2885902347) (lf 1466419) (lf 14967087307) (lf 3260741)) (node (lf 117108525703317) (lf 68723839311931) (lf 16175145161) (lf 3416479)) (node (lf 51131384569883) (lf 15638012103) (lf 134156727894194) (lf 786462)) (node (lf 7046832169) (lf 16309199059) (lf 3547567) (lf 138551351017536))) (node (node (lf 1171471) (lf 4094107701) (lf 68725987057741) (lf 3178841)) (node (lf 118207768879251) (lf 16980123837) (lf 1071986469458690218) (lf 9664462864)) (node (lf 1288047087694594062) (lf 128656552321162) (lf 991347) (lf 16241279011)) (node (lf 15771984011) (lf 14295916693) (lf 3391773) (lf 16912449614)))) (node (node (node (node (lf 1543626759) (lf 133056611369066) (lf 1543626759) (lf 1543626759)) (lf 1360112928808026126) (lf 972895731106496662) (lf 3359023)) (node (lf 82209907429036952849072140) (lf 100617260679318) (lf 12986944727638820388896) (lf 3457387)) (node (lf 119307817394327) (lf 630857) (lf 16175194347) (lf 131951596797976)) (node (lf 53330676293649) (lf 1504246261309063238) (lf 136905574121688) (lf 117659958689846))) (node (node (lf 9740205152083120300038) (lf 62126769446953) (lf 103972048106303450790821912) (lf 3277117)) (node (lf 12013707411) (lf 1414163272302936090) (lf 16040878247) (lf 3342709)) (node (lf 32437673615371) (lf 1646665) (lf 1085497268139327664) (lf 131951865233436)) (node (lf 30239724216359) (lf 62128917192777) (lf 1958111) (lf 133053390143546))) (node (node (lf 11476787339) (lf 63225878470707) (lf 14832722075) (lf 3211591)) (node (lf 17044108140563) (lf 35738221977629) (lf 1925227) (lf 3383707)) (node (lf 85837127663781805736280076) (lf 14027399305) (lf 68727329415221) (lf 16241279006)) (node (lf 1400875) (lf 16309182611) (lf 3326217) (lf 15704342595))) (node (node (lf 25840603750411) (lf 7852236853) (lf 12839366271999003951132) (lf 3318163)) (node (lf 118209782145171) (lf 35738222010417) (lf 1941613) (lf 133050571571216)) (node (lf 18144022470681) (lf 7315497035) (lf 942135) (lf 102266258800686)) (node (lf 1450155) (lf 16443482325) (lf 3440927) (lf 131955757547606)))) (node (node (node (node (lf 4764917767) (lf 136355548954736) (lf 4764917767) (lf 4764917767)) (lf 1071953480082866342) (lf 53332287348821) (lf 3522863)) (node (lf 6493974569610265067656) (lf 66524816023607) (lf 16242262243) (lf 3309933)) (node (lf 7969714099905612644488) (lf 1745097) (lf 16040943791) (lf 10469228572)) (node (lf 106113677861009) (lf 1712209) (lf 1711436585663037500) (lf 131953610063926))) (node (node (lf 110511187435657) (lf 16174686383) (lf 119311441666201) (lf 3440961)) (node (lf 14161207443) (lf 102816351084699) (lf 130857454813350) (lf 3309943)) (node (lf 10537361547) (lf 4899528713) (lf 64329148555315) (lf 286750)) (node (lf 12282355879) (lf 132505178546321) (lf 3195139) (lf 12885540928))) (node (node (lf 13624500363) (lf 133603213631667) (lf 122060556353738) (lf 3244363)) (node (lf 47832447000599) (lf 11658900736126696718364) (lf 1630362445917470762) (lf 9663963152)) (node (lf 6936696433977169445004) (lf 1663051) (lf 139104933028083) (lf 12214255651)) (node (lf 58827831861259) (lf 7852466261) (lf 3490065) (lf 16912449603))) (node (node (lf 43432789794823) (lf 3825655847) (lf 14832738461) (lf 3490145)) (node (lf 963870385950048390) (lf 1441187618644951072) (lf 13429734148749317144652) (lf 10200793112)) (node (lf 18144022437905) (lf 6241755149) (lf 8121131113) (lf 117659421818926)) (node (lf 1548465) (lf 48934106488855) (lf 3178789) (lf 827488))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20a637782330f01 0x1de2280c4a50a01 0x1b9a415c2330472 0x20ae41586e10462) (w 0xc8a416c3ad072d 0x1c4109482f86a6 0x20ce36b85f29063 0x20de0b688358c76)) (q (w 0x1c5a41cc6d70c75 0x20ee40f8803086a 0x190a322c5cf0c89 0x20f62fd82ff0b9a) (w 0x112a361c6c50d85 0x127425e483f86a6 0x210e21f83229083 0x1252422c6d70c2d))) (q (q (w 0x20cc33c48478312 0x18b2425c1711093 0x20e430b462d8dae 0x21361c1882e9073) (w 0xc8a427c6d70d49 0x173c2fe4851872a 0x177e34085de90a7 0x84c09481d70589)) (q (w 0x17442f9861702de 0x215e0de829490ab 0x2114352485981e2 0x217611882fe90b7) (w 0x217e30d86ab0bf1 0xa42430c2cd0e6d 0x15c43bf486381aa 0x15e43d148658f16)))) (q (q (q (w 0x15cc3cb48678ae2 0x84a434c8670ff6 0x1d043a2886b83b6 0x6240c286ee90db) (w 0x12542c5852c90df 0x18ec33c86a505fe 0x21c6131800e8b17 0x96c2ff86c70c41)) (q (w 0xb3c17c46218366 0x21d6012804290e7 0x21de111805909e1 0x16e443cc4bb0831) (w 0x21f642f816e90f7 0x21fe0c180db02e1 0x22060fc81fd0b5d 0xacc441c62d0c75))) (q (q (w 0x22160c482cf05f6 0x1932443c5030a5d 0x11dc18d86750d76 0x19d60df84be88ef) (w 0x1de43c88519099a 0x1662444c7cd0f92 0x157c2a8488b8882 0xbf441a8170911b)) (q (w 0x1b34367867a911f 0x224e26985909123 0x19fa44ac5d10d95 0x226632188978d02) (w 0x19a2333c6ab0ccd 0x226e30e86698d02 0x124a2f9c8950be5 0x1b3c31e48959092))))) (q (q (q (q (w 0x4fc007489d8d9a 0x18ba450c13b113f 0x22962fa88a38d9e 0x229e18281ff0611) (w 0x182418d85c90ca5 0x16cc10183069153 0x10ec42148ab85de 0x210e0df821e8877)) (q (w 0xbf2456c3d10821 0x172c30d48af9132 0x22c632082150c37 0x17462e886170429) (w 0xad230bc6d70c4d 0x1b5c3364627849e 0x1ff42b888268cdb 0x14b42e786ae9167))) (q (q (w 0x1fb42b98794916b 0x22e62bc8790916f 0x15e43a648bb8f82 0x173c30f48bd8e86) (w 0x230611d8306917f 0x1f043cb829f0ff5 0x23162bc87a49187 0xc8a463c1bf052d)) (q (w 0x19b433c48c988fa 0x1b3636786cc8cdb 0x18022e6c5cd0bf5 0x17ee0d9862b0d92) (w 0x232e3f88571100d 0x1ee2466c6490635 0x1d62467c7ad0ae2 0x1d62468c74d0ae2)))) (q (q (q (w 0x23563a188d38ae6 0x17260d985c90c11 0x9c618d82710ca6 0x1652304c055044d) (w 0x51416248d78abe 0xc0c0fb82c091b3 0x16c16048db85c2 0x211433c48dd8586)) (q (w 0x124c470c21511bf 0x23960f8800e91c7 0xf4c20a48e78f02 0x1f342b787ca91d3) (w 0x1e442b987cc91d7 0x1e642b9880691db 0x1f042ba87ca91df 0x23ce060800e91e3))) (q (q (w 0x153a47ac2430605 0x14b438b48f78abe 0x23ee24e84ee91f3 0x198a47ec8b105f9) (w 0x240633c88ff8dae 0x133441049038736 0x241e2af8590920b 0xe6c484c6670bf1)) (q (w 0x243626687f69217 0x5c2487c50f0a65 0x148426149119216 0x6fc1134913837e) (w 0xb3c166873c922b 0x1ce416687b6922f 0x20f641e81709233 0x20442fdc5fb0559)))))) (q (q (q (q (q (w 0x7c430482c49237 0x11fc0b046098b6e 0x247e0f88222923b 0x248610a885f02e1) (w 0x248e076825d0521 0x24961a983590a69 0x14b4493c5cb0d51 0x1dfc212878a9253)) (q (w 0x7e410384f09257 0x1a4e36b8692925b 0x1b5e16a81db056d 0x149a497c22f05fd) (w 0xf2c209493190b6 0x24ce44e82fa8827 0x207249ac3cb0645 0xad249bc39f0a66))) (q (q (w 0x1b1c2dd49399106 0x6cc00385ff1277 0x85a49fc1dd127b 0x20e417e494183b6) (w 0x93c14649438426 0x16f42dd8006851b 0x16f636686a68b77 0x18be31786cf0c31)) (q (w 0x251614e829f0e35 0x1e2a441c883056d 0x18d24a3c7b903b6 0x18b436545cf8b9e) (w 0x2526239859c8c6b 0x252e02d805d09e9 0x14c429983550785 0x15c02c84f4929b)))) (q (q (q (w 0x198e4278662929f 0x172e35485cb0c81 0x117c354c4791191 0x25460a18460909f) (w 0x18c434bc6ab0d2d 0x7e40ff822292a7 0x13844a982b692ab 0x1a56367869492a7)) (q (w 0x16ca4abc3ed07b1 0x133c297495989ee 0x216e42d821292b7 0x19724aec3f70b65) (w 0xd94324865d8d8e 0x8bc37a495f8636 0x83411889618f0e 0x2586415896092c7))) (q (q (w 0x1f324b2c4f90b45 0xf4423342a18542 0x25a627c852a92cf 0x1ca2498c9310429) (w 0xcc20d496b85aa 0xfc4191496d805e 0xfcc1ad832292df 0x25c61c3836e86b7)) (q (w 0x1e9a4b9c05d06dd 0x15542c8497583b6 0x131c2cc4977898e 0x187e45a861e92f3) (w 0xc6c003893b0c91 0x94412a893c916b 0x24ee2d4856c84ab 0xb1a4bdc4c70b25))))) (q (q (q (q (w 0xb84162497d84be 0x22a645481b292ff 0x12424c0c2c90b65 0xeec24a48af915e) (w 0x261634086ac9307 0x15324c3c3d10829 0xf3c230898987ee 0x106c1a684149317)) (q (w 0x23ee28e88fa931b 0x5b44c7c8490921 0x259c22f812908d2 0x11824c8c3d10912) (w 0x5b24c9c467070a 0x97c2a9499581ba 0xad4452816e932f 0x130a4ccc2cf030a))) (q (q (w 0xada4cdc3550696 0x4bc4ca899d914a 0x11844b9845e933f 0x268616d82fa92e7) (w 0x13724d1c5490ad1 0xd4402149a589f2 0x133429a49a7804e 0x12424d5c5b71353)) (q (w 0x66c18249ad8802 0x14d4101852e935f 0x14c428983229363 0x212424a49b3924a) (w 0xebc4dbc16f136b 0x4bc0b649b980e6 0x29401180429377 0x142427640238152)))) (q (q (q (w 0x19fe4c2867e937b 0x26162b0850709a9 0x16dc4dfc36d09e9 0x24041cb49c1893a) (w 0xb2416249c3892a 0x271e4da816c938b 0x27024e4c3ad0a49 0xe9c24a49c183de)) (q (w 0x27360fe84f49397 0x1dd24e7c49d0b6e 0x1e2c00782610ae6 0x139c2a685530ac2) (w 0x26ba273c9c1139e 0x194c18d49c185c6 0x26ba4e7c3a10ca7 0xcc25f49d185e2))) (q (q (w 0x12742a68985097a 0x139e2db84e7130b 0x124a4e9c89d0b45 0x21240b649d5873e) (w 0x1a0c32289a093af 0x276e0cf830893b3 0x1052314c6470c51 0x12424eec4110062)) (q (w 0x19fc24749d993b2 0xb043bb49df8a4a 0x278e331852493c3 0x23ca4f2c3ad105a) (w 0xfdc4c5845f00ba 0x14744c2854d0aa6 0x1662273c4e7093a 0x21240b74985883a))))))) (q (q (q (q (q (q (w 0x27a61d6852a93cf 0x139c286c50d0645 0xb2416789e089cf 0x27ae074816c93c3) (w 0xc6c34286c70c91 0x1a1605f82908c93 0x139e27383cf0a19 0x1672286c64d0635)) (q (w 0xcd2326c5250b7a 0x12f44f6c4bf0066 0x27c626a84bc93df 0x16b24f9c4cd0b21) (w 0xd7c27849f58abe 0x3e414a49f783ae 0x27ee35489f493f3 0x104420d80f50895))) (q (q (w 0x1946328831a93fb 0x5c24ffc56d0a99 0x17f632380d50bfa 0xe64500c9010925) (w 0x1252502c0731407 0x9343704a079206 0x1b860c481870ef2 0x119a504c4430b29)) (q (w 0x11e42d64a0b828a 0x283e05e800e941b 0x2194244841513ba 0x15341f9856100be) (w 0x127427688fb0aa6 0x1682508c51d09ce 0xda41914a138c6a 0x14742768a11142b)))) (q (q (q (w 0x14ba508c4e7093a 0x1cc0b74a17899a 0x286e14e82fe9433 0x2876148802f051d) (w 0x242e039890b02dd 0x259a50fc0b701a5 0xbd44b049678912 0x24ee1fb893a92c3)) (q (w 0x13220f1c1ab03c5 0xc2c19544c98946 0xd9e18683668657 0x7921b2c30d06c9) (w 0x128c26541e58356 0x1576253855c8997 0x13fa12dc1ad04b5 0x6ac0f044ff894a))) (q (q (w 0x6ee0d481ba83c3 0x18820d7c1af0935 0x1dc448d449b835a 0x246e0d5893e8c43) (w 0x1a2e2c5c5000d 0x16fc00345c78b8e 0x17062e080068b7f 0x6ca003c5c3000d)) (q (w 0x18040d945c38bfe 0x180630181b28bff 0x6ca301c6050365 0x192c18d41b38c0e) (w 0xc6e327831a8c0b 0x15ea303c6bd0af5 0x1b042bd464b8d7e 0x15ee35c857a8c9f))))) (q (q (q (q (w 0x179a2f7c6cf0bdd 0x1aac2ee45e78d8a 0x17c634085f08bbb 0x17a22f0c6470bc1) (w 0x1b1c32a45e98c8e 0x178e36385e28c8f 0x184a305c6c70c15 0x1b1c2bd46138d8e)) (q (w 0x176636485d88af7 0x17fa2dfc6c90b7d 0x1b2430245ff8d92 0x170635d85c08c0b) (w 0x1432300c6bb0c01 0x1a8c003450d8d76 0x180e3518602800f 0x17b218dc6a30635))) (q (q (w 0x19dc32c45ed8cee 0x171633b85c48cab 0x175a328c6770ca1 0x18e42ed45d78c72) (w 0x184631c86108bb7 0x171a312c6390c49 0xc3c0d745c78c72 0xfb44d141af8942)) (q (w 0x18e60bb899e8943 0x99232cc1871371 0x18d42cf46778386 0x1a8e16682fa8d03) (w 0x1aae16381f90585 0x172c29546b98186 0x1af60da82948d77 0x154a35fc3eb1311)))) (q (q (q (w 0x5ba360c54f07da 0x1b1e1ce86c59212 0x16c2364c5190b71 0x38c2e346cf840e) (w 0x27ca49fc17101ce 0xc9c45a49898ac2 0x172c17e43298652 0x249c295499f859e)) (q (w 0x26e64e982fc9347 0x167a35dc6bb05f9 0x8a417e49d38b7a 0x1b1636283989443) (w 0x26c2511c0730762 0x8a44dc4a25899a 0x1334297853509ee 0x289e0e1800e9373))) (q (q (w 0xb942d94a29851e 0x28b6199841a9457 0xe5a517c325072d 0x1062518c5250cc6) (w 0x13dc2924a3381aa 0xac0074a358b5a 0x28e6328868e946f 0x28ee27f86510d3d)) (q (w 0x277451ec0bb001d 0x1740074a3f882a 0x277422f84610176 0x290e1e58a41882a) (w 0x16b2522c4f90a49 0x29262b28a478d9e 0xd7c525c12908c5 0x293e1af845e949b)))))) (q (q (q (q (q (w 0x1932528c5550b29 0x172c2964a538aaa 0x3143424a5585fe 0x59405a80d094af) (w 0xc9420d40b582d2 0x296e016841a94b3 0x22ba52ec5690b59 0x6c1954a5f8322)) (q (w 0x298603f88b48037 0x120e24184850645 0x1672531c19505f5 0x1a7427f4a6589f2) (w 0x1a7626784bc89ff 0x12f2533c32d0a32 0xd2c2974a69865a 0xd542984a6b869e))) (q (q (w 0x6c1cb4a6d8a66 0x1474420401b8732 0x21061268534872f 0x13b2537c49d13fd) (w 0x29ce28e8a71893a 0x29d62b183cd0a99 0x29de19183cf1421 0x5d40c888ab0ef1)) (q (w 0x14141b484ec9157 0x118c1e9889e94f3 0xc2244fc48908be 0x29f60ce8a7b849a) (w 0x221a53fc3890141 0x3e451648878a2e 0x106c25c82929503 0x3c06080f70aa6)))) (q (q (q (w 0x117c230805d1502 0x15bc3ba878907a2 0x1224234878b0ae6 0xf4c007429390ca) (w 0x2a16000832a9507 0x290624483d11481 0x29da543c5c90d21 0x145c2dc4a7786d2)) (q (w 0x168444884909513 0x2a3624486c89517 0x2a3e17d88990921 0x29be537831f1421) (w 0x13e4292857f0b39 0x249c3668a6f0f0a 0xeb4247867d0cf6 0xa4c2cd8a8d0f0e))) (q (q (w 0x1e2c2b7878907a2 0xd64208457f90ca 0x29be508832d072e 0xc841af8a2f13f9) (w 0x12244b9845f063a 0x1ddc02f897c93fb 0x5b44dd89910252 0x1c0c3a0800f0306)) (q (w 0x106c21d80d501ee 0x120419687230822 0x29bc4fe86a908fa 0x1a0c33c885311fe) (w 0x2a343c383ad091e 0xf44540857f0f1a 0x15cc2b787750f12 0xa4c3c588650912))))) (q (q (q (q (w 0x1e2407a89868527 0x1c0c2b9856f0eea 0x107449584350912 0x1192149c78b0526) (w 0x48a2bfc14506da 0xd7c1cc478b943e 0x29c2495c06f10cb 0x27f624e8991939a)) (q (w 0x15542a74a2f8a3a 0x2a4628e85b894df 0x2a4e262834f097d 0xb0a54ac2e50589) (w 0xccc20c4a978282 0x2a6e44a816c9533 0x2a761a98359110d 0xf6254fc13d0589))) (q (q (w 0x12f2550c4630186 0x189a551c4c7064a 0x2a9623085510252 0xb1235cc0c50d71) (w 0x1492553c2e103da 0x133c4d84aa989fa 0xd7c2314aab8a32 0x2abe1b78462955b)) (q (w 0x25cc1ec800d0186 0x2ace12f828e9563 0x1e02537c49914dd 0x11cc24942938526) (w 0x11fc23d8322956b 0x13b64e684ec956f 0x16844e6c5550b25 0xe7c249867b0d9a)))) (q (q (q (w 0x18540f149b99372 0x13344dc4ab98c02 0x2aee19784189373 0x168a51cca390995) (w 0xb542498abd9122 0xcc0e24abf88e6 0x2b0e28785ac9583 0x2b0625f8ac10979)) (q (w 0x1e1c512c5191449 0x2b1e1cf83ad158b 0xcdc55f8ab70e45 0x18541b184cb03c2) (w 0x18044d284df0d22 0x73c2ab853b0b92 0x13e4292852b0b3a 0x19e4349875d0f06))) (q (q (w 0x19ec366867d124e 0x10620f0c4690926 0x165230ac32d087a 0x134c1914ac9883a) (w 0x10f421c83229597 0x29a62688a68959b 0x123a567c0f91531 0x27ba568c46b083e)) (q (w 0xc8a569c4bd069a 0x271a56ac4450886 0x1c0c094818301ba 0x10741f4844308ca) (w 0x2b662ba877e95af 0x2b6e3c48a910912 0x1662530c07914c1 0xe2c4174add899a)))))))) (q (q (q (q (q (q (q (w 0x134c2cc482f87e2 0x2b86268859895bf 0x2b8e0be8723156e 0x1042550caa108bd) (w 0xc8c192836b1506 0xd7c26384d113ca 0x1224521889f0b32 0x2b9616782fa93cb)) (q (w 0x124c23989e50e45 0x12242bb8775159e 0x1e341d685750efe 0xa524f2c7890526) (w 0x3d42cc84190966 0x2ba60c1870315cf 0x19f449389790a49 0x15dc3ba8ae913ca))) (q (q (w 0xeb42ba877f0912 0x1e241498add0f0e 0x2bae09d846093cb 0x227c1b5800f07a6) (w 0x13e44f24aed8912 0xa4c3c68add0f0e 0x2bbe16782fc93cb 0x14642668a8d15a5)) (q (w 0x1e1424f89e50526 0x101c52789c2951b 0x293e244841d064a 0x11cc578c9cd0b39) (w 0x13040e18aed0e46 0x149456684c7149e 0x249c366877f0eea 0x19f433d85750aee)))) (q (q (q (w 0x1074149878d092a 0x110456c4af3875a 0x2b6614981830e06 0x2a343c384f915e6) (w 0x1e1424f878913ca 0x2b6c3a087810f1a 0x11841b58a3e93cb 0x24f2546c48908be)) (q (w 0x9ac03f825984b2 0x173c17d816f056a 0x962579c64510a6 0x136403f854304a6) (w 0x9661d6882d0736 0x3d40d18043013d 0x1ac412c83250832 0x8dc0978af30cd6))) (q (q (w 0xba43bc882b0eee 0x155416482ef040a 0x13dc11485ad0b66 0x1dec3c185250a5a) (w 0x1c8c3c083ad0eba 0x106425785b884b3 0x1ddc42989bb01aa 0x15412c81450d5e)) (q (w 0x3c022836b08c6 0x1c8c54683c907a6 0x131c268832315da 0x12245748acf1486) (w 0x1e1c2cc82930f02 0x1dfc3ba84890d92 0x1d043c485750aee 0x27941498adb0f0a))))) (q (q (q (q (w 0x143c426852e84b3 0x1224566843908be 0x133425e8ad3080e 0x2b6424a44d98a32) (w 0x28d22a1c3ad083a 0x2bca358c4c70b1e 0xadc17e823703be 0xba43bc8777025e)) (q (w 0x14542d982c905de 0x13040e18aed0e46 0x1c0c0c18a4f0d62 0x1dfc3ba8acd0882) (w 0x173c49385750aee 0x150c341867d0c8a 0x1e0c26c8787075a 0x964149875d0ef6))) (q (q (w 0x1d043c0878913ca 0x96656d8785093e 0x2b7457181e10f0d 0x1e24149857d158e) (w 0x2b1226cc78d0f0a 0x1104381818303c2 0x15f456385750efe 0x20bc3c687850526)) (q (w 0x2b820f0c78909b2 0x11f42ba877f159a 0x2b6c12c81e10d52 0x1d043c087890526) (w 0x9661b489bc83c3 0x136628582e90b65 0x150e16280c104cd 0x12cc20b47778582)))) (q (q (q (w 0x165414a83ed082f 0x14924dec0f50b32 0x19f4493859d12ee 0x16ca4bbc67b0d9a) (w 0x28d628589e585e6 0xa524cfc99f0a59 0xda45394a43895a 0x284427383e90646)) (q (w 0x101c50844e786b2 0x127428e834d15a6 0x101e0f084e7072e 0x1682273c39f0a65) (w 0x29dc51749339266 0xf5c2a94a1189a2 0x101c508859894ef 0xe5a203c1e10526))) (q (q (w 0x277a508c34d06b2 0x14da546c3ad09f2 0x26e229bc5130496 0x13343c34ac5859e) (w 0x132a56cc4c7151a 0x1acc346855d0632 0x73c13b86030bfe 0x1b34295859d0b46)) (q (w 0x123c33e867b124e 0x14e41d684f9151a 0x1ace06d816c839f 0x2a361c8838708bd) (w 0x73c56dc6c90f0d 0x1e142be875d0f06 0x7842448293083a 0x1d7623e89f4839f)))))) (q (q (q (q (q (w 0x2b3454681cf0f1a 0x78414983d10912 0x19ec3668af0839f 0x10741d684f9091e) (w 0x1de44f088ae95c7 0x8a412481f70dc2 0x15842a387411366 0x1e1c28c8ad30b26)) (q (w 0x1e3456c81e115c6 0x101c3c2841d039e 0x277a0e7c2930f02 0x1e1c4fa83ad09ee) (w 0x131c1ac84cd0d52 0x73c2af8593083a 0x73e0f087810526 0x271c370c0d50835))) (q (q (w 0x1184094841d149e 0xeb456d49e18912 0x1c0c3a0818313c2 0x1c0e1e884890882) (w 0x3c56b80f10891 0x119409f8a430e82 0x98424c89a506be 0x1dfc3c085510a9a)) (q (w 0x6ba4f0c58f06b2 0x269419386498c92 0xa52518c4f91462 0x293e0788a438386) (w 0xbb44d74ad7801e 0x1d04423877915b3 0x225c4f083e90892 0x149435286ad0d26)))) (q (q (q (w 0x1dd420e84c706b2 0x1c8c381877f0af2 0x7840e7846908e6 0x13e43c083ad0526) (w 0xa4a4f0c4070f0a 0x2b5c2244adb8b26 0x118418e813f0276 0x1192571c56112e6)) (q (w 0xc74006813b06de 0x582574c44901fa 0xc8c007806d027e 0x11140768113022e) (w 0xa4414781c315d2 0x2b8c2db8ad30a8e 0x15e43ba8adb0ac2 0x11cc39187030efe))) (q (q (w 0x78420381cf08d2 0x2b8e4f087810526 0xdac191844501f9 0x70c007813f08c6) (w 0x2b4c2db8291051e 0xf5c2c985450a92 0x15e43ba8ae307d2 0x11cc39187030efe)) (q (w 0xa4c0f081cf08d2 0x5a24f0c9e10f02 0x44c08b81ff0402 0xa3c0e18ae91366) (w 0x2b6c2b085470522 0x146456985790eea 0x1dfc4f08787099a 0x11a423987230e06))))) (q (q (q (q (w 0x7843c08407039e 0x164a089c78d0526 0x146456981130a8a 0x1c0c4f08787099a) (w 0x1e0414981e10f1a 0x2b32089c1cf08d2 0x1c0e1e88489151a 0x1ab445588970929)) (q (w 0xbcc1d686b10e46 0x164c20e84cd0f0e 0x11a4089855f0b62 0x7843c08293039e) (w 0x153427c8a528227 0x2b1c26684ab0f0e 0x11a43c68785098e 0xf4424485990822))) (q (q (w 0x294432641cf9482 0x1e1c27c83ad098e 0x151c262464d899a 0x165414a828f0062) (w 0x4fc09d800f0386 0x11a422f84650b6e 0x11bc3918a3106be 0x1dec3c1864d08e6)) (q (w 0x1a9434981e10a72 0x1494356889715a2 0x1e1c1d684c709f2 0x28a2358c293099a) (w 0x4441484783827e 0x1e0c0b3816501a2 0x15542a4859f0592 0x11cc391806d0b2a)))) (q (q (q (w 0x1a9c366864d08d2 0x13441e7832307ae 0xeb426384f90a4a 0x292a326c4cd0f0e) (w 0x1934358472388d2 0xb0a326c1e10526 0x19342cc46b184be 0x73c3bf85790eea)) (q (w 0x1e143c6829303c2 0x784203811311ae 0x2912089c7810526 0x1c0c3ae41cf875a) (w 0xb8418141e1959a 0x101e00480fa8527 0x1652326c50f15a9 0x292419147038aca))) (q (q (w 0x5bc096893e8ebb 0x1e0e33f852a8f03 0x5c23c2cab708c5 0x12842da478781aa) (w 0x16d611b85c88943 0x5c23c6c12902dd 0x9ac24d48ab81d2 0x131c114852693c3)) (q (w 0xc12518c5930606 0x1ad42ae4a41833a 0xe144b74a498ca2 0x9dc1ef8a4894a7) (w 0xf5407b841484ef 0xf7e2b0854c87ab 0x9dc2ce4ac7879a 0x50c23342778b46))))))) (q (q (q (q (q (q (w 0xf3c2a64adb87ae 0x2ba633f849495c7 0x109424a4aed8a4a 0x2bce1b284dc95e3) (w 0x2baa57ac1df09c5 0x143c52e4aeb87ae 0x77c49e4af78642 0x2be633f852c83bf)) (q (w 0xa3a57dc3bb1306 0x44c3be4afd849e 0x16b441785908227 0x16b42c7852e8efb) (w 0x80c2d74aff8a1e 0x2c0e11483029603 0x15aa55ecabd0921 0x2c1e2c98b0587e6))) (q (q (w 0x1e0e1dd87831305 0x2c26239818f1515 0x14b2585caf90929 0x12744f84b0d898e) (w 0x2c3e0f882c493e3 0x72c1bd83e104e1 0x1d0a138c15702aa 0x11cc4ec4b118312)) (q (w 0xb6c23988ae93b3 0x2c5615587a29627 0xc9431d88ff0735 0x2c6602d800e962f) (w 0x168a58dc49d09e9 0x75c1114b1d85aa 0x2c862e58968963f 0x1632591c0830f29)))) (q (q (q (w 0x20e410944c98992 0x4d409b85c68b1b 0x2c9616c82fa9073 0x9cc2d04b27854a) (w 0x170a594c2d905f6 0x220c5774b2b8456 0xa8c17d4b2d859e 0xef44874b2f8596)) (q (w 0x2cc611581b2921f 0xb12599c2a90b91 0x86c0e24b358282 0xfa42a6421b8056) (w 0x21c1124b3787e6 0x2cee24e8b369673 0x211a59ec23f0445 0x7dc1134b3f8cf2))) (q (q (w 0x30c22f4b41844a 0x22442cf4b4388c6 0x11a42484b45892a 0x2d264808398968f) (w 0x8a5a5c9a70141 0x1e525a6c0a906ba 0xd641914b4f875a 0x3c4388a7696a3)) (q (w 0xb1406082c096a7 0x2d5e0c7871e96ab 0xb5436b863512c9 0x2d6635484608c6b) (w 0x2d6e45f81b50429 0x216a30fc61f0429 0xf0a42dc96903b6 0xfc42304b5d8706))))) (q (q (q (q (w 0x220c17e4b5f8646 0x2d8614582c69107 0x154a5b1c2650aa5 0xf445b14b6587a2) (w 0x2d7e4c98b5e96cf 0x2c8611c8b2115dd 0x1eb25b4c1bf0529 0x2dae16482cf0586)) (q (w 0x13125b6c1fd0a61 0x63417e41c5838a 0x18bc159418d859a 0x2dc6240872e96df) (w 0xcb41914b73859a 0x25a433f849696eb 0x2dde2398634892f 0x149a5bcc2330dc9))) (q (q (w 0x1654263855513a6 0x10742c849d38b32 0x286a5bec55516f7 0x9241494a1b8462) (w 0x2e0603a821496ff 0x85a5c1c5a90ad5 0xb42624b6f96de 0xcb45af402d8056)) (q (w 0x10625afc41b082a 0xba41614b85865a 0xf641f58462970f 0x6d457e4b899416) (w 0x173c10882b315fb 0x133425f4b8b917e 0x94416982b2971b 0x2e460da828c971f)))) (q (q (q (w 0x9925a8cb510b25 0x16bc1c284f30576 0x3145a885090b5a 0x2cdc2af854f0a9a) (w 0x13d215dc55f0b2a 0x1b72279c4ef070e 0x1baa5a8c0750106 0x2e4e5a8874b00e2)) (q (w 0x2bb25cac3b10a59 0x2d2424a4aed875a 0x61c3734b49875a 0x1d325cbc7c30e8e) (w 0x4bc3964b998106 0x1cda5cdc7ab0e96 0x2e763da8755025e 0x27f25cfc4730921))) (q (q (w 0x1534548851d08b2 0x145c28384ee93fb 0x2e8e1e8854c9743 0x1efa5d2c3ad0731) (w 0x64438f4ba78462 0x13bc10382c49753 0x1efc04187469757 0x1bdc12087ca975b)) (q (w 0x87c02a8a36975f 0xb145aa8a378446 0x28da5d8c1e716ab 0x12243a64bb38286) (w 0x6f40788296976b 0x2ee65498334976f 0x12fa5ddc49d0989 0xba43bb4bbd893a)))))) (q (q (q (q (q (w 0x25764ae8568977f 0x16ca5e0c03d023d 0x22041fb8bc383fa 0x2f1e28584ee978b) (w 0x159a5e4c51f03d2 0xeec3f4456792ba 0x1464492495d875e 0x2f3628185309797)) (q (w 0x2f3e233899306dd 0x130a5e8c3af0929 0x157c2d74bd38a3a 0x2f5e02c896697ab) (w 0x3ea5ecc4f90ea5 0x8925edc41513ba 0x1d5a5eec02d0382 0x1d34468857513ea))) (q (q (w 0xa4017822497bf 0xa3c50785b717c3 0x1aa42d94be3852a 0x80c28f8bb097cb) (w 0x4fc2314be7840e 0xc841e14be986da 0xc741e34beb863e 0x80c10f43c5878a)) (q (w 0x124a1e3c5b703fa 0xfc08f4bed875a 0x2cd61758b3497df 0x14ba5f8c2e50605) (w 0x924536452f8a22 0x2fce0cb87470a22 0x1d5a5fac5710e99 0x1d642af8bf78aea)))) (q (q (q (w 0x170a5fac74d17ea 0x54195826f0c8e 0xe6c17f82fd03a2 0x177c334863b0132) (w 0x2e4c10a861d108a 0x14bc1fd839f0e96 0x1cfc19b84cf17ea 0x146436e81b50ea2)) (q (w 0x14be28c895a802b 0x543a346478a22 0x7fc12487410b5e 0x29b45f98229047e) (w 0xefc36e85190986 0x144432383550696 0x117c1c18322802b 0x191e24483d10ac6))) (q (q (w 0x256e26685190a61 0x2f7a5f9c56f0eb2 0x191e5f285a90c8e 0x1d5c32386a90b59) (w 0x14445f281ff17e6 0x7fc28c85328c8f 0x14445f286470a22 0x191c00a874e8c8f)) (q (w 0x191e02e8146802b 0x2f7e3ab85770e85 0x1d0a5f9c22f0db9 0xefc1914bf58af2) (w 0x2fee26688d097f3 0x96a5fec14108c1 0x183c31181bb0362 0xadc00c80b30b8a))))) (q (q (q (q (w 0x18b410882130566 0x76c17c863b108a 0x84c02582b68363 0x18ec307c8450c5a) (w 0x6c60ed82f90362 0x137a307c1db0c1d 0x12245af462383b6 0xd3c600c33517ff)) (q (w 0x30405e81e91582 0x147400580c504c2 0xccc4684c03893a 0x300e02f8c03001e) (w 0x285419883d7001d 0x17c60185530d82 0xdb40074c03893a 0x226c10a4c0587ae))) (q (q (w 0x301428589fe9137 0x300c277831f0662 0x3002603c49d0a3a 0x300600580c1017a) (w 0xccc4f78ba109a9 0xdb41e78c01001e 0x13cc60383230d82 0x28bc24e851d1806)) (q (w 0xcc460289909803 0x29ca4c8c49d0a3a 0xc8c50a84f303fa 0x127428e89911807) (w 0x300a4c8cc010ac2 0x127460085610a3a 0x3c1308bf49803 0x300419683310e9a)))) (q (q (q (w 0x264624e89910aa6 0x26464c8849d13f9 0x26440f7851d137d 0x19dc0074991893a) (w 0x2852600c0c50cef 0x153c360856d09a2 0x7f453881ef1802 0x1474262859b03da)) (q (w 0x29c64c88397093a 0x19dc00582610389 0x11a42d94677898a 0x7a433b8a769803) (w 0x127428e81ed03de 0x2e543a54a779322 0x8cc10888450d4a 0x3c01680a30dba))) (q (q (w 0x135453b835506ba 0x1d6c2af80150eaa 0x19dc2a7855314e2 0x7ec0f481ed0e82) (w 0x131c0eb81ef03ee 0x127428e84c5036a 0x2f1c538c991072e 0x99253bc51d093a)) (q (w 0x24c25e3c1bf17ce 0x28c36e8b930466 0xe5c2638677129e 0x13dc4c884c5036a) (w 0x147424e8a7109de 0x97c46a46778e82 0x15b42a78bc70cee 0x135418f835506ba))))))))) (q (q (q (q (q (q (q (q (w 0x1d544c88397098a 0x13bc53b82090406 0x19de28e849d14e2 0x1344191856115c5) (w 0x13cc4c883970cee 0x2e8424e851d14e2 0x2e8233bc49d14e2 0x27c2498c49d14e2)) (q (w 0x253e28e831f0ac2 0x253c4ff84d10645 0xe5c062854d0a16 0x29c427984ef1322) (w 0x24c433b849d0a3a 0x1344285856c8cef 0x19dc2a786c10646 0xe5c53884ef09e6))) (q (q (w 0x19de28e849d1322 0x107421285990eb1 0x109421587109263 0x1c6c21388068857) (w 0x10d4387442b8856 0x314134494f8fe2 0x1fea2a4c5491323 0x1f82215c42b129e)) (q (w 0x28a4a7c70d084e 0x109c40249f186ba 0xbbc1814a718e32 0x87a571c23b14ef) (w 0x2f4134405780ae 0x2f1e14a828f1743 0x2ad25f3c4890831 0x66c36e871f0776)))) (q (q (q (w 0x21da55ac175033e 0x15c112487783e6 0xe644fb875280af 0x2e4c1d7886d0426) (w 0x27de3a086dd0e96 0x1aca601c6770ead 0x166421546b382ee 0x7c45074c05883a)) (q (w 0x16e2603c2c3058a 0xc9c51c4c098a42 0x6ea193c4a30616 0x1a343058605000a) (w 0x128c0e484cb0d16 0x302e1718304800b 0x49401983510081 0x65c3a740338832))) (q (q (w 0x1e520cbc86f0dba 0x2d3c3cf486f875e 0x30360c38798969f 0x1d0a607c3ad0929) (w 0xc842244c0d981a 0x2e0e1fb8b829823 0x29e2456c4891159 0x146450b4a798a2e)) (q (w 0x2e5e0cb8b96942f 0x14da506c5631419 0x145c5e64537877a 0x21de28f8876979b) (w 0x2c4a253c4a71491 0x10e44de4a498322 0x26e628c89b88873 0x26f6360856d0a9d))))) (q (q (q (q (w 0x170a52dc02914b5 0x2452589c5bb054e 0x12744f64c138a42 0xe341e149ed872e) (w 0x305e44b8490982b 0xebc37d4c1988e6 0xebc3964c1b8fde 0x7f410f4c1d8db6)) (q (w 0x304660883c2983f 0x1cbc3f88abf0ff9 0x308e01482949843 0x309633d86cd12c9) (w 0x1352613c4f909bd 0x1d2a26ac4bf1526 0x7dc47d4c29875a 0x30b606588a89857))) (q (q (w 0x1f8a543ca870995 0xa3a617c6ef0762 0x2ee42624c31837e 0x30ce24085b09773) (w 0x112261ac6a90b61 0x2ec161440b8816 0x30e607a8290986f 0x16e261dc5110b65)) (q (w 0x7f41604c3d8912 0x310611d8292987f 0x1faa621c3ed0ad5 0x1e52622c6f70762) (w 0xf444ee4c4780e6 0x4b409585c693bb 0x312e6128bec9893 0x171a626c4890f2d)))) (q (q (q (w 0x5042314c4f81b2 0x314e0a282c698a3 0x31564918859001d 0x16f64b285bd12d1) (w 0x315e28d82450445 0x13c262cc2e70589 0x97c1604c5b8a3a 0x2acc017829098bb)) (q (w 0x16d43294c5f84be 0x159e2b385ae98c3 0x105420d834d12dd 0x318e1a6844a92df) (w 0x118a632c2c90581 0xccc2614c67870e 0xfc42ca4c698a42 0x3c40914c6b8aca))) (q (q (w 0xae0158c2298db 0xd4e1aa83530b31 0x89a1aac25f0ad5 0x7fc02b4c23837a) (w 0x159e101856698df 0x1b72638c20309dd 0x3dc1484c738466 0x31de352896898eb)) (q (w 0x1d62583cb070b31 0x19dc3a94c798ade 0x122419a4c7b8eae 0x16c02f896698fb) (w 0x3206201817098ff 0x22a25eec5b717b9 0xbfc249837f03a2 0x18ec33c80970132)))))) (q (q (q (q (q (w 0x20cc211841f0bba 0xebc50c86590bf2 0x107c4544c8380e6 0x124c1bf81d1068e) (w 0x25c04c82ff108e 0x20cc2ee863b0cf2 0x143c1e143478bf2 0x6821bfc5310a6a)) (q (w 0xc0a454c29501e2 0x131c4e64c858492 0x321e1778c84939b 0x254a644c55f0b25) (w 0xef4191495383b6 0x323628c8ac09917 0x3232647c2e50581 0x36c3874c8d899a))) (q (q (w 0x76c3ce4c9181d2 0x3743d64c938f1e 0x1e5a64ac7070e8a 0x3246648870501ba) (w 0x325e0bf81830ddd 0x2d7a46fc8df0425 0x22b25afc48907a2 0x22b21a7c34f06b2)) (q (w 0xc8c52986bf0956 0x11844c98967069e 0x212a64cc3d10912 0x32765f68c9b8106) (w 0x24f264fc0830739 0x328610a8211009a 0x1f8a651c17b0e9d 0x329e3a78ca58106)))) (q (q (q (w 0xbea654c23105f9 0x78a655c29d0302 0x78e15982b5009e 0x24820e4c1c90995) (w 0x13dc47d4cad8106 0x32c624487f0995f 0x32ce11780711079 0x96c2ae86250d6d)) (q (w 0x30cc397425b84da 0x15e43fc46258ffa 0x15545644c338aee 0x1f22564c5a10922) (w 0x188a415c9631056 0x904183496389f2 0x32de0f58c5c996b 0x91c1834cb985c2))) (q (q (w 0x32f60df83c69977 0xe7c04780a50dd9 0xeb43f0408f82ea 0x33060c4874c997f) (w 0x1942661c7c10fe2 0xaac5314cc588d6 0x332616c85c8998f 0x1ada554c3b31551)) (q (w 0x1340f24ccb8b6a 0x11ac13984a6809b 0x167c17d846f03cb 0x194a666c4f912ca) (w 0x1572667c46f08d6 0x167c23582731996 0x1a9c44b86cd0926 0x852139c5250d5a))))) (q (q (q (q (w 0x272a026c211009a 0x11bc66249cb8862 0x332e29c8bc6998b 0x1a22668c98b0645) (w 0x74c5434cd38b6a 0x84c00c81ba99ab 0xedc3244cd78422 0x25a4237846b0a76)) (q (w 0x1b3449389650b3e 0x192617e863d0c82 0xedc29283450929 0x192627c864899b3) (w 0xbf442e82cb1665 0x2e943f04b338462 0x33760378cdb86be 0x337e26280311771))) (q (q (w 0x11bc23583ad12bd 0x225c4b2896919b2 0x190432186cd124e 0x257e27c82fd0c7a) (w 0x23a670c0830fc1 0x182c66b408f80de 0x3540b64ce38b86 0x339e20e884699cb)) (q (w 0x1252674c49d1865 0x249c44b852d0b0a 0x482675c6410c86 0x1a142a94ced81e2) (w 0x4a44f3468584c2 0x21448f4cef8926 0x33c60c3874c923f 0x33ce2e3865b0655)))) (q (q (q (w 0x2e9267acb990425 0x11cc3974cf786be 0x33d60eb8cf499f3 0x305a67dc08302dd) (w 0x168449986d30b12 0x160c2c08a8e982f 0x29342714581982e 0x160e3168693056e)) (q (w 0x164a526c1370b75 0x2bb43f04a8f899a 0x33f60f487f4982f 0x1cba27fc60109fd) (w 0x7f44ad4601825e 0x1fda680c7f719ff 0x33646664d03951e 0x191444b86a50d96))) (q (q (w 0x137c34d86990d26 0x1f4c0c48d0309f2 0x21a42b987f103ae 0xb3c3cb854f0932) (w 0x1eb467e874d0f82 0x8fc6804ccd8a72 0x334c4394d018fee 0x2e3c26f827b035e)) (q (w 0x19142e786930566 0x13e42cf86d50d96 0x33342aa88691a02 0xb3c3cb87670fe6) (w 0x1eb467e81d70f82 0x21ce3cb8c330a72 0x1b041918a1115c1 0x1e5c4348ce909e6))))))) (q (q (q (q (q (q (w 0x1e5a360c7f50a3e 0x1b063608b8f9866 0x15541d78ce713e5 0x13dc122859f0dda) (w 0x13342908a170a6a 0x13dc11f895a999b 0x10744f985550b3e 0x3336666839f108e)) (q (w 0x167c2638b7d108d 0x1fdc27c81cf075a 0x225c3f08b7d999a 0x190432186cd124e) (w 0x62417d88690c7a 0x33363a682cf0fe2 0x285a35bc6b70ab9 0x4a42324cd38a26))) (q (q (w 0x334c1cf884d138e 0x107456a8ad30a8a 0x2a3c2cc84690ac2 0x62429084cd1372) (w 0x131c20e8c1699a7 0x305e0c485930b2a 0x2aa40d783651349 0x2a1c34486611392)) (q (w 0x5b466c85b50096 0x249c44b82fd02e2 0x1b4c32288530d26 0x167c36a86cb0da2) (w 0x1fdc27c8c170aaa 0x1fc40c4828119a6 0x14e416787670fe6 0x1c3c14c829b053e)))) (q (q (q (w 0x1e5c66688c3053a 0x30cc360874d0f82 0xa7e3d6879710e6 0x2c7a330c1890fe1) (w 0x1b060b782b700de 0xc22369c51b0b71 0x67418448738336 0x2aa603986ed1187)) (q (w 0x8ec58fc2ed0605 0x1eb40978c178e5e 0x276c3764ccd853e 0x276e0b68a191922) (w 0xde41a083e7094d 0x168c24981550b42 0x2c7c39784730922 0x19e415a857304a2))) (q (q (w 0x20cc2f788a30d9a 0x333411d89db0bea 0x1e5c3e987f10fc2 0x1eb414f85390e9a) (w 0x254024806284a3 0x11bc0d985db006a 0x124c1cc8cc5199e 0x19e432c83af0866)) (q (w 0x20cc37685dd0cce 0x5bc0ce870f0bf2 0x8ec554830710e6 0x1f4c3f887e1199a) (w 0x1cbc14f87670fe6 0x1eb416a82d30592 0x16f201ac74d04a2 0x8ec43940958776))))) (q (q (q (q (w 0xd601a8b8e84a3 0x60c39782510e1d 0x22940b9425182fa 0x1fc2439c2b70bb7) (w 0xa7c3a6803504a2 0x1fd46748c70806b 0x21a43f0852116fa 0x16442a384bc853f)) (q (w 0xe341e18ad50696 0xf0e4d5895b099a 0xbf42638b17072d 0x2c8411c899f0fea) (w 0x1cc1d783c30fee 0xb3c43485b90fc2 0x8821e1c6ed0fe2 0xacc03781b503ae))) (q (q (w 0x18b429081710512 0x32ac31d88330c2e 0x1e5c3878c91053a 0xa7c3cb4617859e) (w 0x1904493863d0d9a 0xacc0eb8643112e 0x8a417e863b0c5a 0x1eb401a824f059e)) (q (w 0x2624191429f8fe2 0x26ac1de83bf15aa 0x75c65787f493b7 0x225c1598b7d0a56) (w 0x190c31686cd124e 0xbf431d863d0c82 0x13d2554c3ad059e 0x88c674806f19ee)))) (q (q (q (w 0xacc5be81d70fea 0x23fc3668927112e 0x18f432086430c5a 0x78a27ac2cf0c76) (w 0x1b34493867916fa 0x17d42fc88331146 0x16ea0f1c2cf041a 0x5c409a813700fe)) (q (w 0x170c30981e302da 0x13d417d82990502 0x276c3fb8aa9046e 0xf0c43485b90fc2) (w 0x1e5c3b387f30fa6 0x14843a682cf049e 0x1d343d6829f006a 0x1f0433087f10f82))) (q (q (w 0xa7c30b41e38e9a 0x1eb40f1870f0302 0x1d343e08035049e 0x22d20f1c7971866) (w 0xf9c05680170682 0x124c2d0837b008e 0x5540b7816d0922 0x173444b86cb02ae)) (q (w 0xad4319862d0be2 0x5e16a812f08e6 0x1fcc3b38251182e 0x93c0f1874d0fa6) (w 0xd63f887ad006a 0x14442d98a6d0905 0x124c27b8c00815b 0x190c49388970a56)))))) (q (q (q (q (q (w 0x157c43441e38c82 0x1f821bdc5b1053f 0xdec3fe43c39432 0x16ca1bdc481006a) (w 0xbcc3fe43e78406 0xecc63044f5806a 0x2aa621686528c2f 0xd43fe84f506f5)) (q (w 0xedc1f088b486f7 0x22bc07080e5008e 0x26ec0b781e30766 0x1d9c3f987d30fe2) (w 0x5540ab863b1066 0xbf431e85ef025e 0x1fdc1f38469059a 0x1e5c11481ff047e))) (q (q (w 0x1cbc3e080350ffa 0x5563d6874d06f6 0x16ac1bdca6d0d51 0x32242568c1e87c3) (w 0x14842d6886911ee 0x1ff227ac0350ffa 0x154214fc035053e 0x1334644444d889a)) (q (w 0x13d42268c088b57 0x256a0aac155053e 0x4bc15a429f8a06 0x157c36789f489eb) (w 0x1ff45c788690d9f 0x5543fc4b17806a 0x1e5c3d6824f04ae 0x95e097893882ab)))) (q (q (q (w 0x165449cc47d15a9 0x11c2dd4b7d8abe 0x26ec0b780e101ca 0x17340ab85c3025e) (w 0xa6415a86330be2 0x1fcc3e982fb0536 0x11a43e087970ece 0x12043978257025e)) (q (w 0x2c5c3e08b730e9a 0xd43fe87ad02aa 0x11e3e0874d0cc2 0x16c20aac059001d) (w 0x4bc1e142578abe 0x1a0c42984810e5e 0x275429943c38926 0x198654283668be3))) (q (q (w 0x11c01a82ef0ff9 0x1bb41dd83c2950b 0x321c3fb84690482 0x9463a687f104a2) (w 0x1eb41288a850605 0xd43fe8b17008e 0xb3c3248962806b 0xe7c50b40478462)) (q (w 0x10742cf884709ee 0x243454785990aaa 0xa0c15942518fee 0x75c324c2110787) (w 0x1fd428e8ce918e2 0x1b3444b8251008e 0x190c422862d0d26 0x8a4577863b0c7a))))) (q (q (q (q (w 0x1dfc3cb87f30fa6 0x1d340c487fd059e 0xfcc4d94a858f82 0x243454785190b32) (w 0x20c4a14b178fee 0x13dc47d81d70fc2 0x33a44fe85550b3e 0x1a4c36680470fea)) (q (w 0x2bbc31d863d1866 0x21a45428b170462 0x1fcc3e987f10312 0x1f04167877f0f2e) (w 0xd43d6874d0ffa 0x21143168648808f 0x2a1613e81708c93 0x12341af83990fc1))) (q (q (w 0xa1427b817114e6 0x19a4159859f0b42 0x187445186cd0b9a 0x6740b24a738c32) (w 0x1bb41768067156e 0x4a409782330e5e 0x2a4c25f8873121a 0x84c10b81b5050e)) (q (w 0x338428e8ce914e6 0x1eb467489fd0aaa 0x11c3fe80350efe 0x29bc2cf4a738f2e) (w 0x93458b4a6f8c46 0x1bb453784f90fee 0x93c1428171030e 0x1a5436685cd0566)))) (q (q (q (w 0x1ff430c861d1146 0x6bc4b18b16850b 0x20e431886890d2e 0xa1c14188730566) (w 0x84c10b82290372 0x1ff43b387d3050a 0x29cc3fa8ce10a72 0x11c3d680350efe)) (q (w 0x4d452642858f2e 0x21cc2ed82b890e7 0xa1c14181b70b86 0x13e42934a4d8372) (w 0x21fc4d7870e94df 0x293410b861d0b9a 0x1dfc3b387f30fa6 0x1cbc16982c90f2e))) (q (q (w 0x1dfc1428ce105aa 0x11c3d687fd006a 0xc8c2688ac0808f 0x14742b084f3050b) (w 0x76c3fa8ce913fa 0x1e5c3d6804703ae 0x11e3f880350efe 0x30ca526c8730b85)) (q (w 0x1d343cb8869008e 0x6e40db8254808f 0x8cc2de41d983b2 0x8c44ad87f684ab) (w 0x137c10884f70452 0x126424e87f503b6 0x192431d82f88b7b 0x1926287832285f3)))))))) (q (q (q (q (q (q (q (w 0x27cc4ad892507d2 0x8a411887f70a32 0x33a43fa81db05f2 0x93c13d88f70aa2) (w 0x33a415d43e98abe 0x2b4c4f94a738f2e 0x8c43fb890d0a32 0x186c34b82110b7a)) (q (w 0x1fd40ed82b30c62 0x157c3cb83e914e6 0x256c326870e8b7b 0x18ec3fb8a6313e6) (w 0xbe431682290462 0x9fc3fa81db0566 0x157c2de83e914e6 0xd43bf87970f5a))) (q (q (w 0x1e5c61987f1008e 0xaee24e82ba85f3 0xbe63e082f910d1 0x30cc1f4c48104ad) (w 0x21a4166872f0592 0x1e5c3d687c105f2 0x5ac3a642f9808e 0x14644cd852e8b7b)) (q (w 0x266e5068c8a8c9b 0x123a5c7c2290429 0x107410b8491011e 0x1a642c888bf112e) (w 0x80c10484d10d36 0xfac27b83230c46 0x16c45ea84690722 0x23dc2a8849905de)))) (q (q (q (w 0x23e3fa81db0abe 0xbbc31184f717a9 0x314132448f8932 0x123c60bc54d1803) (w 0x93c15986310d2e 0xaec3fa81db0abe 0xd43bf87ad008e 0x1a6c2e783c28d2f)) (q (w 0x1a5c47b808f091e 0x1e5c15d87f503b6 0x1dfc02387f105f2 0x30cc43487ad006a) (w 0x1dc2e243c38f2e 0x8b40d9874d00fa 0x1fcc3e982170422 0x1de64387f70ece))) (q (q (w 0x1fd42478c1711ed 0x1dfc3d682bb0abe 0x21a417c8047006a 0x32440cf830080fb) (w 0x8a411986ed0e9a 0x23a180c5bd0426 0x123e619824f0506 0x99413780ab00ed)) (q (w 0xc04314808f0512 0x173c3f8848f0572 0x22fc53987f503b6 0x1e5c619807d0d36) (w 0x21a40238c870fee 0x1dfc17c83c30592 0x171203bc7ad006a 0x18dc16f81330262))))) (q (q (q (q (w 0x1892047c1b30c06 0x6e40db808f05a2 0x173c24782b900ee 0x1f43fa869b03b6) (w 0x21a46198a730abe 0x1eb43b387f30fa6 0x166c01a877f0f2e 0xbe417a87f1008e)) (q (w 0x14ca01ac3c30592 0x1d32023c5030a2e 0x127c26040779922 0x217c109407d97a6) (w 0x8a40eb8b2c811f 0x445ee8c1310e6 0x1d9c3e98bb9005a 0x148401a81bf0f5a))) (q (q (w 0x5c403f8838836f 0x55423241b982da 0x20e4609801108d2 0x221415a81d70252) (w 0xa5c12782610a96 0x23340db81b901aa 0x30243f089cb199e 0x16040df846f08d6)) (q (w 0x190c419862d112e 0x1f4c0c482fb0c76 0xb3c3f887670fe6 0x1d3401a87fb0f5a) (w 0xe740ed836682ab 0x197400e801f042e 0x333c46681371072 0x20c4e5816f02e2)))) (q (q (q (w 0x1604237846b0fc2 0x20cc42288ff112e 0x62417d863b0c86 0x1fc43b387f30fa6) (w 0x1dfc3fd87ad059e 0x5563a687fd02aa 0x5540dbc56f0ff1 0x16460941558ff6)) (q (w 0x4fc2a5846500be 0x30c40788a0f1772 0x11cc39781bf16d2 0x30242db858108d2) (w 0xaac38787ad059e 0x1d340c480350ff6 0x331459842898fe2 0x19e457789cb05bf))) (q (q (w 0x141c47d42f98c76 0x76c11887f50fee 0x6d4159821503ae 0x3541488295049e) (w 0x20cc422862d02e2 0x16043f0808305f2 0x1d340c482890efe 0x1fc43b387f30fa6)) (q (w 0xa943d687fd059e 0x55601a87fb02aa 0xa263fc856f0ff5 0x131c5bd415582aa) (w 0x167c4e484950aaa 0x190c3668927112e 0xbe61d6863d0c82 0x13dc37682450a65)))))) (q (q (q (q (q (w 0x168c3fb839f075e 0x18f43668bed0926 0x24aa180c643112e 0x14cc11184f1073e) (w 0x23fc11f850703d2 0x337427843c38c76 0x123e2db81e90446 0xd1428bc31b0c0d)) (q (w 0x13dc24782290a5a 0x1fdc1d682f9092a 0x9e43f987d30786 0x18ec47f85390afa) (w 0x190c44b8641124e 0x16dc180846b08de 0x3640cc870e8787 0x81c0dc883902ca))) (q (q (w 0x14cc66786ed00ce 0x1f4c1cf83a7075e 0x1cbc23487670fe6 0xa420dcc12908e6) (w 0x1bb42a480730f0e 0x14cc1c183bd08ca 0x134c2cf832309ee 0x16542cc85550ac2)) (q (w 0x4a40dc8495083a 0x20cc01a823f0d82 0x18f4366863b0c5a 0xc042348643112e) (w 0x13e417c41b98f5a 0xf0c3fa81b90fee 0x1ff416782fb0373 0x62401a81550f5a)))) (q (q (q (w 0x30242db87e10fe2 0x16dc0dc80348603 0xf0e2918b168373 0x30240dc8aef0452) (w 0x1ff416781550fc2 0x16f63d687f10312 0x180e3028671086d 0x13dc43b81bf17c5)) (q (w 0x10742cc84c704e6 0x15f43b387f3092a 0x8a418080350a72 0x55460481b915de) (w 0x1eb40c487fd059e 0x1fc42de87f7075a 0x27342cf46078fc2 0x123c27b89c90c4b))) (q (q (w 0x19ec47f89270d9a 0x8a430386790cfa 0x1f8460481b915de 0x1fc40c487fd059e) (w 0x5542de87f70f5a 0x10742aa8b44891f 0x9cc26385990b26 0xeb424787f509f2)) (q (w 0x6e457785bd0fee 0x1fcc3f08c090602 0x1eb43fe82cf0ece 0x62429c81550afa) (w 0x13c20dcc7f10e9a 0x1382139c1f70406 0x76c27c860f12be 0x8c417e863b0d26))))) (q (q (q (q (w 0x144c5654301859e 0x2fe2247c5330a6a 0x123e24785bd877a 0x5bc66d872317d9) (w 0x190c41988ff112e 0x1fdc11882fd0c76 0x1dfc3f080830d92 0xb3c3a681890372)) (q (w 0x181e3d687f10ffa 0x2114314c6bd0429 0xbf4447863b01aa 0x1f8404182290c6f) (w 0x1d340c481b90efe 0xd43f887fd059e 0xf0c0aa46718f5a 0x336c27843c38ce2))) (q (q (w 0x75c3fa88ff09ee 0x250c42d863b05f2 0x1fdc11883ad05fa 0x20c30385b70786) (w 0x6240dc877f0fc2 0x1ff416787f10e9a 0xaca0dcc1550f5a 0x92c37642f983b6)) (q (w 0xf0e114894300ea 0xadc15980b313c1 0x1b3444b82508c0f 0x8a417e863d0c86) (w 0x1eb43fe82cf0fe2 0x6fc5e3425182aa 0x6e601a877f0372 0xa3c02b8be1141d)))) (q (q (q (w 0x1f02338c1bf16d2 0x55458b874d04a2 0x338466d41558f82 0xb3c670863684a3) (w 0x8c401a87ad0ffa 0x1d343e081b902aa 0x6e61148b1682ab 0x1fc43e08cc102a9)) (q (w 0x1a5e02b8be282ab 0x1fdc01a823f0ce1 0x1c8e5368be48d83 0xbfc2c3858915f5) (w 0x8f437683bb19d6 0xd43fd86710452 0x1dfc36087f10f82 0x13c422789f490e7))) (q (q (w 0x78a43bc50b03d2 0x22163f082ff075a 0x6fc5e388770b71 0x10744bc4877806a) (w 0x131c57d86ec9257 0x235c644823d083a 0x127c66f495f8452 0x6fc5b4867112be)) (q (w 0x1dfc360887310ee 0x1b060aa87f1006a 0x23ec53681f917c9 0x1fec0db85031856) (w 0xedc554487382aa 0x162c2488b330766 0x211423488970c76 0x7e410885b30c3a))))))) (q (q (q (q (q (q (w 0x135447d81b503ae 0x1fcc3e9849d0a16 0x8c43fd87ad0ece 0x1fc443981b70fee) (w 0x1fec36081550f82 0xaa4316860690e7 0x76c17e81b10c76 0xb345b885b28363)) (q (w 0x14e428881b10592 0x9e43b387f30fa6 0x6dc3d687fb006a 0xefc29a48778ff6) (w 0x266c299495f899e 0x1bb40db895f0a22 0x1fec43b8229045e 0x15bc0d848778fea))) (q (q (w 0x2d1c2d941b18462 0x188c17f84f70b12 0x211434a88970c76 0x6bc66b86190c3a) (w 0x17242ff86890c1a 0x78a344c53903b6 0xaa4442499b997e 0xb2c16482310d12)) (q (w 0x9e43fd87f70362 0x1fcc3b387ad006a 0x1fd443b81b70fa6 0x1fc43e087fb10e6) (w 0x13c20d8c6c102aa 0xf0c0eb8599109a 0x2f921e1c7e10592 0x1df42b283c306a6)))) (q (q (q (w 0x13342818887179a 0x127c29c864e8787 0x6405984bf0b8e 0x84415b82b3036a) (w 0x18ec422862d0c1e 0x12fe0ed82fd1286 0x8a4327c51112b5 0x1eb43b387d3097e)) (q (w 0xd4266857d04f2 0x29ac4f746898fea 0xfa424f84bd0a22 0x1a2416482cd0e5e) (w 0xf0e3d684cd0786 0x23fc49682510e99 0x1fc416482fd0c76 0x6c41e187f70462))) (q (q (w 0x9460aa86c10f82 0x2dcc118899b05f9 0x1eb4128850b0b66 0x6c41e187f70fe2) (w 0x94636087c102aa 0x138c27d83ad06c9 0x131c2a085270a5a 0x170432f84bf0c96)) (q (w 0xacc00c80b30b8a 0x183c4938211056e 0x1904422862d0d26 0x6617e89430c76) (w 0x9e43b387d30592 0x76c11880350afa 0x621b2c7ad0fea 0x166200cc1db0462))))) (q (q (q (q (w 0x120c2d944bf95a6 0x3352307c4bf09a2 0x1a9417f852719b2 0x187442288970c76) (w 0x8440da8bc68d13 0x1a2627b86890efb 0x1cbc1f4849f0c1e 0xd9400c82cd0596)) (q (w 0x8c412887f503b6 0x6c42be83c30fee 0x1d9c3f987d30d82 0x1fc401a82790f5a) (w 0x166200cc1550f82 0x620d8c4d1088a 0x663e087f11982 0x21aa128c5210efd))) (q (q (w 0x162c42287ad1732 0x1fdc3f08231075a 0x1fd43fd82510a32 0x62128c7f10a3a) (w 0xf7445a43658a42 0x1254059834509f6 0xadc296852b17da 0x18b449388970566)) (q (w 0x1904321807b0102 0xeb417e89430c76 0x14643fb87e10462 0x1d9c3f987d30592) (w 0x1eb41b2877f03b6 0x1fc400c851d0fea 0x1a242d9407b8f82 0x1df2040c2310afa)))) (q (q (q (w 0x11a45f68683117e 0xb2c39783e90102 0xeb40f182fd059a 0x14643fb87e10462) (w 0xd943bf81db00f6 0x1fcc28e87f504a2 0x1fc401a87ad0ece 0x330400c81550f82)) (q (w 0xa5200cc7c10fe2 0x1ee0b881b501aa 0x18cc30d85cd042e 0x139455040818c62) (w 0x18bc15b40b38aca 0xc12128c1db10d6 0xf0e00c836585da 0x162e2b885751045))) (q (q (w 0x1252307c3af0fd9 0x1cc3f6462f9096 0x75c0da820e8d13 0x4a406a82c5052a) (w 0xbf40b781710592 0x83e32288bf10a6 0x1a5c0de88e518b1 0x83a360c1411246)) (q (w 0x1a0c089877d845e 0xebc03984950d82 0x15c43e687590fda 0x6f60de86968d83) (w 0x7fc62a81f1153d 0x21ce09e8c588eff 0x7dc62c487783e2 0x221e2b887ec910b)))))) (q (q (q (q (w 0x83c3418495075e 0x2344089822900e2 0x1b06360877f07f6 0x1b043bfc5710f99) (w 0x6f443b800e8d83 0x22d61fe839a90ef 0x83c33587ed075e 0x21dc089822f00e2)) (q (w 0x130a43bc4250eb2 0x50444248e5864a 0x1b0421287cd10ee 0x5d40d288671246) (w 0x21de2b886f88d83 0x50462c46c18d82 0x31640fd8166910b 0x1094307499b85ce))) (q (q (w 0x3a307c4910926 0x17ac09c49cd810a 0x20c3f645c18b82 0x278611e82228bd7) (w 0x3c539c1f1010a 0x2b2e02b800e953f 0x2a7e42c8923153d 0x217e0b8885f042d)) (q (w 0xb1c0da80d503ae 0xb12596c28f0522 0x2d161038b3383fa 0x162c12f85eb1659) (w 0x15c43ac8a9f0226 0x28840514a9f82ea 0xe7c02a80530c76 0x5b454d800f1066)))) (q (w 0x5d406a811501e2 0x289a08ac1290eb2 0x2a7c08a8295028a 0x209c39d847305b6) (w 0x1dfc49181990ae2 0x248208ac6c110ce 0xb9c16146c180e2 0x20d641a816e953f)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,36271648783038509220282407),(3,14794586003383372562438),(10,16980516894),(11,20771215915279992755492794126762762269),(12,117660630597718),(13,100957333602311148436799560),(17,62871522110311706454532236),(21,12282093703),(22,130857051480199),(25,549710667369820172834722463888),(26,117660227911766),(35,1139543212648169648),(38,91284894117785883143168038),(43,1071953480082833547),(59,963870386016665623),(61,10552361790336296804366),(62,133056477839526),(64,95209660014675299582337038),(71,1292559484488859662),(74,309519165923789313518227292177),(86,9335137999661731020957),(89,42041886293353041827052630464945422550),(90,66498742345056558871937164),(137,1425454),(138,41875712494133419009411573701363376215),(170,1135024766727962710),(198,11806208973588706598929),(203,9664208929),(215,23757471843),(216,16711753881),(217,1819509228529057826),(219,133055269249110),(220,1121513962476322865),(221,1324087979945549830),(222,8781654582419776725127),(226,8781668101465398689926),(228,1621361843598065703),(231,111225787599529900205940815),(236,2028404386284037923464322595741730),(239,17780452848009533727295386665674227718),(240,1139547611231625431),(241,794833976715789493584905240608),(242,20771621613004175872298087096181604409),(263,8782746403266620566089461848596494),(269,100067437764751),(296,32340979549718945017839630),(298,309519165923766788923020664849),(299,1139547611231649980),(300,1139541563380875469),(301,36272091640008663909163026),(312,212523165492200682788326650029407069528578917757329434),(313,130857655943345),(315,517249969341432039186687935647780430217282),(322,75264413939119829582004398),(324,136355683942486),(326,100616455241779),(329,12953542832),(335,1139547611097555120),(336,9150449786876590481433),(349,1139547611231772854),(367,170157800778040553344717729201773397532706),(380,11585037196439035723823),(384,20771479611373918284407259527203119136),(397,14794739153262386675778),(403,297137346941367964621597106216),(404,16617114724944771795730637837180223498),(405,1468220762355195910),(419,214768032062890090241803503869556212477074084810858510),(423,133606300901577),(425,16711819465),(426,9298262511619103187123),(429,134704738697353),(434,12953321629),(435,1486246156249423882),(445,9335137999664952615088),(447,76473450493253091390259344),(459,133606435258566),(481,963872585577373782),(482,16107839632),(483,130307094601894),(490,8966117537701804040339),(495,1121529913046376658),(496,9335137999663945719984),(499,139102986404017),(500,1139547611231387805),(515,819738705199775883),(517,8228225254555254980759),(521,8191327264458348740758),(523,8597155634079757295766),(533,136353804386393),(540,1121514519010926745),(541,119311441690777),(550,1099011914708263090),(571,247617025508219547944967749660),(577,139103053611165),(583,9187564047073665220753),(587,2535581007247682056356713288040480),(589,34458075451054643992657938),(592,76473708738656327737770163),(595,297140974714950986839901093940),(607,1121527164670066902),(612,7627077364375599745621268613234728),(613,1621361843598065704),(618,1117024664956977318),(620,139103993299131),(627,1085498367919128657),(630,130857656139978),(633,1071985919098724522),(634,11584825526706189361181),(639,277331515939669825596508405794),(640,1639378441399517260),(646,14647165200672710262850),(651,2434171432993476226266909538533430),(663,132506990543049),(667,132506722082961),(673,8929070911221921112234),(676,134704335896755),(686,13724918087124272185396),(691,1139547061408465073),(701,1751966233395904566),(703,1058466872805515403),(704,37783396411922745173442592),(705,1022605575949762050458300932138),(709,16644980823),(710,1445681871819456526),(725,139104933011697),(730,123616834470152191827386402),(733,14351864145614343323654),(734,132505379938449),(735,14499438098204019736582),(736,163425615864559321056148537350),(737,1747451634491129890),(738,14942159955973048975366),(739,15089733908562725388294),(740,1842027226665910306),(741,3023169),(742,3514655),(743,3547451),(744,1860013037537509390),(747,3350793),(748,3219725),(749,1418650926796947470),(750,3481873),(751,3514641),(752,3547409),(753,3186967),(755,3449113),(756,3547417),(757,1116958681439920143),(758,3318043),(759,3416349),(760,871582634219252620298099064864),(761,3121439),(765,297135834677153679077911314456),(766,1950141653927059470),(767,1769969632627982370),(768,7895909072372517560347),(769,2434136767347830231678982132613144),(770,14499591248083033849922),(771,6368958896100940945220406138454056),(772,8228094636420488282251),(773,3186983),(775,106394622148047674540294161),(776,3350823),(777,3186987),(778,1121518367435989142),(779,153824247165813226898073070772647151149090),(781,3481903),(783,34155991687194967395319822),(784,74957828291419568188227608),(785,13355929156955920621615),(786,14020646961053199835196),(787,1414228693312036890),(788,11142657661718971670542),(790,3383611),(791,29319698112917294823948302),(794,309519165923766777377276010522),(795,453105701636843405805099409422),(796,26296350451642499535708185),(802,3547457),(803,914332989407846546),(804,1139543212782420168),(805,1819520227806462006),(806,132506990485670),(807,139104932995248),(808,14942313105852063088706),(809,15052993570294320398402),(810,3318087),(812,3579064710499651502097),(814,3187019),(816,817138957293746668692014956615),(817,3023183),(819,3481935),(820,3514703),(822,2892119),(824,130854166069423),(826,1071984269831102639),(827,16309379102),(831,3023201),(832,1418702609883955260),(834,133605830877331),(836,1116958680366063631),(841,3383659),(842,3416427),(843,8781654582419776725158),(846,1085498367248244934),(849,11806208973589243494429),(852,16980353224),(853,12550815898),(856,1094478076094898330),(857,10551785325185745502233),(859,15053083660431359901748),(860,14161502355),(861,34156139261156903793066016),(862,12282150951),(863,133605831188693),(864,14508844000472858901004305),(865,3449209),(866,24181431311140196295327758),(867,23879015370781403396653070),(868,1974494),(870,3416445),(871,139104933011676),(873,16175055023),(875,94905289007684416478355482),(880,999917328870719511),(897,139104932790485),(913,9335137999664952344752),(942,1139547609688015048),(955,1089974476467519658),(958,8782746403266620561577615816794126),(959,136352327458880),(960,8296213655892576140887563882962958),(961,34156139337730741036646417),(962,999910181373714586),(963,1288112508703596558),(965,65289816484907333759189128),(966,1288114707726852110),(1044,783705507583754289),(1045,8855301942176215605295),(1046,12322934001327489499206),(1047,14832836817),(1048,11142049619144025038865),(1049,3383583),(1050,1445673074652561422),(1051,1445673074652561430),(1052,123615100291544634567647238),(1053,1117024659184681049),(1054,19647110820264355939139598),(1055,1117012018828288152),(1056,8892402627796627103889),(1057,1071957328440713386),(1058,3383599),(1059,12986944725439260139551),(1060,2892063),(1061,1589788262728384526),(1062,119311240405195),(1063,1139532765609935048),(1064,71334740879533037279838348),(1065,3547423),(1066,1022595298862544476828044877838),(1067,100617059221639),(1068,100617059246215),(1069,309519165923712734181814820878),(1070,11806425149669892284448),(1071,14206428078128464511811598),(1072,8855139778499468304443),(1073,12282380311),(1074,1504313881341321230),(1075,16644489303),(1076,16644751542),(1077,11142315338119512449038),(1078,91280762353385084899541006),(1079,819708463931637777),(1080,1094477525801844870),(1081,102815746990219),(1082,109962371203209),(1083,136349106233360),(1084,8818543585112127496342),(1085,999917878961823894),(1086,1364608281359892494),(1087,10551974489564368805902),(1088,16980541611),(1089,19647258443765338347929626),(1090,12550750365),(1091,16643711054),(1092,68311392898444385069744174),(1093,136904768675993),(1094,1139547611231568050),(1095,19647258394216945615552526),(1096,3121505),(1097,1121530463808848073),(1098,1292586425543950368),(1099,3514721),(1100,2892097),(1101,1508732266602610702),(1102,3121473),(1103,990910129078771846),(1104,10537361542),(1105,3416379),(1106,2580767),(1107,1581216),(1108,6752256017036995592327),(1109,10551929453568162258958),(1110,133605160050886),(1111,29319845722916825407553568),(1112,1445681871819423758),(1113,138555109851260),(1114,12322825909438941618190),(1115,16644489294),(1116,105565330792512),(1117,117660630564928),(1118,14362787870),(1119,3547439),(1120,106115489980576),(1121,106114684526737),(1122,138550679928919),(1123,100617260753046),(1124,139103053709512),(1125,16644751456),(1126,14315123807345938333762),(1127,136353804664890),(1128,16644751390),(1129,16643448862),(1130,16644489246),(1131,139104933011672),(1132,103366643761291),(1133,12953542834),(1134,103366643826827),(1135,1589797059895312398),(1136,1589797059895279630),(1137,240188175866910160218164035598),(1138,130857454321735),(1139,6899852479376994861102),(1140,999917878961684627),(1141,136355683762240),(1142,136352328237120),(1143,16644489312),(1144,133055269830720),(1145,98416693690502),(1146,132504104698031),(1147,1139547611231699122),(1148,111230030526305587991805976),(1149,133606502391978),(1150,19647258394225192422604814),(1151,3383631),(1152,2892111),(1153,1589814654229069838),(1154,1135044010932404336),(1155,1139547611231748312),(1156,2744607),(1157,24181431293125797785845777),(1158,1121524414682103894),(1159,9335137999662871871633),(1160,24181431293125797785813006),(1161,127556637876399),(1162,1071957328373563534),(1163,1134992872366907451),(1164,8929061886975671803965),(1165,2170465435547780508135207559380998),(1166,7563885732483294199948),(1167,8781492448984833335435),(1168,14508844000472858901004302),(1169,102816619372691),(1170,1085498366644265136),(1171,3481969),(1172,1914091971019407408),(1173,16710967385),(1174,130857655943357),(1175,11806208971939372072977),(1176,1044888445837303838),(1177,37783211921949166198521888),(1178,118211661627592),(1179,73148793799810427550302289),(1180,1139547609755230361),(1181,136355885326525),(1182,247607957051741242705001398278),(1183,8296213655892576140887563882840074),(1184,11142315338119445266446),(1185,19647258394225192691040270),(1186,1116976274834137143),(1187,9150422825756194070571),(1188,14020088509751603503133),(1189,1071985919098314891),(1190,8892402629995381784720),(1191,963853889651286094),(1192,999920077649698963),(1193,32644945066126123295170586),(1194,130854568714382),(1195,1103514963975757970),(1196,139102986403949),(1197,136905372827824),(1198,131947905556497),(1199,1085498365570318481),(1200,1080959577744744497),(1201,109412398870107956040917039),(1202,14020088508102268911676),(1203,133605092835482),(1204,13577366650333239574576),(1205,7084252354570109820987),(1206,999917328870465671),(1207,8191349782456284315798),(1208,130307833028746),(1209,1053964373361049804),(1210,7084387452663326171179),(1211,874060931337305936670510252112),(1212,16711876713),(1213,16712106089),(1214,1094477526070542490),(1215,106115422830746),(1216,139104060407869),(1217,12987016787981636993041),(1218,16712007769),(1219,1094496769738989718),(1220,1121529914053034197),(1221,1094498969164882074),(1222,999917328870744214),(1223,1292586425544015904),(1224,133055068455091),(1225,122059885224090),(1226,10551929440923711389721),(1227,1094498968359362743),(1228,309504657042854804172140847118),(1229,990894732896059540),(1230,1292566082363932698),(1231,309519165813032273038830600224),(1232,11806479192865420607517),(1233,1914091971287842864),(1234,13356005721448725102666),(1235,13355909257),(1236,1121528814340014256),(1237,1121528813333381296),(1238,12986944727638752886807),(1239,106115489833113),(1240,132507124957392),(1241,8892402627797231239344),(1242,1292586425275514912),(1243,29319698112917294823981070),(1244,616566981956874076480680198176),(1245,10551803340134145040406),(1246,1135043461848514738),(1247,1071985919098437771),(1248,106115422724249),(1249,29319698112943136233275424),(1250,102815746965565),(1251,29319698112917294823981078),(1252,13577312604388730871887),(1253,12987052816778052313120),(1254,788210208870621318),(1255,1010189298781407367250928271426),(1256,139101174210713),(1257,75263601827462591728287792),(1258,1585381974309830688),(1259,1589788262728417302),(1260,37782510927659966457446429),(1261,75264598474120606522744977),(1262,1094496769738989703),(1263,34156139369260889183813712),(1264,1071952929991303310),(1265,1508768004824694864),(1266,139104060407965),(1267,1589788262728417294),(1268,13577312604388260962352),(1269,10551929453568162258970),(1270,8966189605742343536840),(1271,1071984269831356616),(1272,70427603743407104456769676),(1273,136905574195416),(1274,1139547611231781084),(1275,55501394701051332684372751736346378270),(1276,118209782268039),(1277,1139547611231781064),(1278,134156727967970),(1279,9298276039463033012434),(1280,1508759207657734176),(1281,29319845686895725909377038),(1282,240188175867049786649616834577),(1283,29319698112943135964528654),(1284,136905573965977),(1285,999914579554689163),(1286,139104530301141),(1287,98416425255046),(1288,133606435135689),(1289,1418702609883824188),(1290,129206845006024),(1291,136905372827856),(1292,10551893412126692425745),(1293,96718234826095207838384153),(1294,12282380423),(1295,116560246309013),(1296,1441249191900184608),(1297,34155069322960886986653713),(1298,16712081616),(1299,100616522317962),(1300,100617260515466),(1301,1139540462862344379),(1302,999917328870326407),(1303,16309379274),(1304,111230362982079015997546604),(1305,999917878962077719),(1306,139103993299101),(1307,8781442908838840983698),(1308,297137347420983308888509530152),(1309,277331515939669829996165791810),(1310,85222285721734),(1311,8191327264458147061898),(1312,106115489833105),(1313,12282151047),(1314,13577366650333239771216),(1315,16980541660),(1316,4612122915974116933661),(1317,122060556288027),(1318,2028404386283927193453136806371334),(1319,12282175623),(1320,16711876725),(1321,121510599155912),(1322,34155991687204313848217632),(1323,14161469587),(1324,999917328870326343),(1325,999917328870269063),(1326,9335169527061367455956),(1327,29319845722916825407553565),(1328,16617053865335653605904364094353457167),(1329,11806353092076122865689),(1330,14020088509751939129436),(1331,132506319511753),(1332,1121527164267323593),(1333,1085498367919333575),(1334,1085498367919333552),(1335,13577366650333239771184),(1336,1089954680358510679),(1337,1071959527396614283),(1338,1139544311555875029),(1339,16980123824),(1340,132506923581645),(1341,132504104468625),(1342,132504104444049),(1343,62871706699349633019265160),(1344,999917328870596743),(1345,118211661086854),(1346,86440299278989811010232334),(1347,36271648855093902892662818),(1348,16175161566),(1349,37783211944482009621430304),(1350,130307027779789),(1351,16712106225),(1352,1925342),(1353,130857051955366),(1354,1139516821147566234),(1355,103366643826845),(1356,999917878961684615),(1357,29319845686869884500394006),(1358,1139543212648243401),(1359,102816283861146),(1360,8929224051753341321418),(1361,130857051168839),(1362,777500098112332844916797833275),(1363,129205569806490),(1364,1010195645752699359689353789506),(1365,16174940361),(1366,122060555894859),(1367,8634076146573316931722),(1368,73148646162831639058219212),(1369,133603213631654),(1370,871568124268244830591187165214),(1371,14832697501),(1372,262473513392659556898819031050),(1373,8191327264457543041159),(1374,37782916796576830268604448),(1375,37782916796570231252451357),(1376,1071984269831094446),(1377,1139544862318362829),(1378,5050916750343899878843975983390752),(1379,1121529913046393045),(1380,940940824516056648283975024672),(1381,8781442908838572474502),(1382,136903762043084),(1383,999917878961954951),(1384,12987070831177098764368),(1385,1071984269831381206),(1386,136903761952921),(1387,100615582793866),(1388,12953297049),(1389,1094496768799236243),(1390,16712081624),(1391,136905372664009),(1392,16711876809),(1393,16980123823),(1394,11806479192865622130720),(1395,9187478466586318659737),(1396,1661881594719895584),(1397,1094496770006950035),(1398,34156139369260888915304480),(1399,11806479192865622065184),(1400,12987052816778589241376),(1401,896368328807712184896575864842),(1402,13355924648406880313355),(1403,9335169527061703000269),(1404,1589832797848731696),(1405,34155991763778151360233489),(1406,12281339943),(1407,626472924403076050965243756749),(1408,139104597016753),(1409,12953550897),(1410,138554908754137),(1411,138555177189608),(1412,37783211944479808718872593),(1413,34155991763778153507848224),(1414,1657452763560935472),(1415,846779546028163211),(1416,819708462857895969),(1417,16616688747294723640189032772942249990),(1418,9150404751430072582169),(1419,1121513966771503190),(1420,94018647244934),(1421,1094505567106973866),(1422,14020088505352482938909),(1423,12953452701),(1424,309519165923712737481087778833),(1425,819684822149750799),(1426,11806479192865420779552),(1427,11806479223652350337056),(1428,114859759342597481028821024),(1429,117269494144196338226946082),(1430,463044889616714062520901689358),(1431,11806208973589042167833),(1432,122105197422654854925770786),(1433,130304745889946),(1434,139100771664029),(1435,133605831155925),(1436,8781442908838572466311),(1437,133606435135701),(1438,1085498363825438862),(1439,15200554014284406333471),(1440,130853629116558),(1441,122060556288147),(1442,15906332826),(1444,34155733468823776722681870),(1445,62871485144761566481203340),(1446,70427603630808318149271692),(1447,1080963972637270070),(1448,79170139185167),(1449,1094498966815457414),(1450,8781496958631842013354),(1451,702614870398582801),(1452,1139532765609918618),(1453,1950150451093954574),(1454,114912589840528),(1455,133605092442262),(1456,6899906535768877908119),(1457,8966135548799832473746),(1458,133605831139506),(1459,8966135551548611543186),(1460,12282355862),(1461,64684099083895969310842941),(1462,1085498367650693291),(1463,18136064235225958058344462),(1466,118211728736455),(1467,309519165923789295375412863002),(1468,6862837375892594237487),(1470,1139547611231658137),(1471,16174817467),(1472,11142189231282564939793),(1473,134706416558269),(1474,999917878962102422),(1475,139100771729562),(1476,599230082293228958457462407307),(1477,130872971751863002314694698),(1478,1121528814340161702),(1479,1360184397399375886),(1480,100615380688935),(1481,9664061455),(1482,13577312602188029493265),(1483,12886081569),(1485,102265051004955),(1486,1080966175620202523),(1487,12987070831177165439005),(1488,133053390676119),(1489,134156727894231),(1490,12322934001327489499150),(1491,864753256096997423),(1492,702614872546091038),(1493,8781708649255543324826),(1494,105557411618831),(1495,8929021365024385925136),(1496,1071960077957988527),(1497,8781492448984833540251),(1498,14965981214),(1499,824256600088977543),(1500,1071980970490773638),(1501,1094505567106941094),(1502,1094505567107219622),(1503,1139543759182545066),(1504,65289410570967669760229511),(1505,139102986404011),(1506,139102516641963),(1507,133053390708902),(1508,139103993348271),(1509,132505715417264),(1511,1053964372689502346),(1512,12986944725439192760337),(1513,129208187142310),(1514,1139547611231781052),(1515,1094492917286953099),(1516,1053911039865626654),(1517,67103352950441142543122578),(1519,16241836062),(1523,118761685827734),(1524,1058467972987986059),(1525,14295900304),(1526,12987016787981905813536),(1527,65289410570967669760229521),(1528,139101174456496),(1529,648554083757973534),(1530,12214525982),(1531,16241057822),(1533,132506789265438),(1534,999920077649698973),(1535,118211594109078),(1536,116010960470195),(1537,15771516958),(1538,127557711364185),(1539,6936818041062713122950),(1540,1818799),(1541,106115422748829),(1542,100059182276625),(1543,12987016787981637378080),(1544,8006850813222590808208),(1545,100617059385486),(1546,130306155282576),(1548,15827869418528436387869),(1549,1134986279256858705),(1550,702640713217220636),(1552,623986463087051628251510693920),(1553,8781474434036232470663),(1554,13023964328121953124412),(1555,13356005721448725102634),(1556,62128917192734),(1557,133606502391985),(1558,16616891588724640790009755555990806549),(1559,79172421288017),(1560,12282380463),(1561,16242098231),(1562,139104597115068),(1563,846779546229465235),(1564,118209782366361),(1565,139104395952316),(1566,1949911),(1567,130304745889970),(1568,12953542831),(1569,138554908754131),(1570,1089950282312196177),(1571,819684821075894287),(1572,123615100178952994481725446),(1573,309519165923789313519502458912),(1574,122607761014838),(1575,1012654900665982928595003260938),(1576,999920077112828061),(1577,102816283967627),(1579,1085463728873414798),(1580,102815746990234),(1581,129758144315562),(1582,1094478076094898346),(1583,133603213631623),(1585,1117012018828206232),(1586,102816283967549),(1587,1067475172243120282),(1588,1044953322795352199),(1589,139104932831445),(1590,7969817682696907849863),(1591,1071960626908414091),(1593,648580472037040158),(1594,118209782366355),(1595,15200680128819680116784),(1596,16643940382),(1597,7651278878),(1598,122608969900166),(1599,133605092581515),(1600,10551929462364255281166),(1601,9135466937891663127740337780236323776850680823825),(1602,16174817468),(1603,16980517057),(1604,139104933011688),(1606,1121528813534494894),(1607,1139516821147631786),(1608,963870386016215063),(1609,8633913996085943459883),(1610,963872585039691799),(1611,79167052046361),(1612,133606300901530),(1613,13023757126250176700438),(1614,279803768724178316658479456278),(1615,12322780866295170981919),(1616,411077715929208769426107760378294489464838),(1617,52780920479773),(1618,52779712503823),(1619,6442835983),(1620,11806425149670160719904),(1621,11806208974138932191257),(1622,23878056036510077672480790),(1624,14966063190),(1625,19647110815760756311769105),(1626,869298093920878737),(1627,1094478076094898315),(1628,1094480824873967755),(1629,106115489857681),(1630,130307094667439),(1633,117660629778465),(1634,122408351372412926619615298),(1635,11806461196059701379097),(1636,123617277192009961460531234),(1637,102266863665267),(1639,123315045737123898500644930),(1640,8966135555398110347418),(1644,111234162421339913628229664),(1649,6125535304633078786466832821059618),(1650,1288112508703596570),(1651,12987485162342346924063),(1654,7969817686545534189703),(1655,46849454592792328503812110),(1656,963823652342865937),(1657,212947450041573385342862573574),(1658,91281795357530870960750639),(1660,7895909093815544946774),(1661,10551893420373096783898),(1663,136905372336299)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568945,get4 s2568945 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568945 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3c44738ca51659 0x2d1e49182c70522 0x2dc60788145001d 0x232a5b9c9230522) (w 0x1b8a08ac3fb022a 0x1b34564486f90de 0x2b2641986790bea 0x214c47f8c810735)) (q (w 0x24425bdc6830cf2 0x2dec24a840107fa 0x21bc3ca80731223 0x2e662bc886f8dc6) (w 0x6640ba85790e86 0x165408c899a979b 0xd54067899a8233 0x50454f81198232))) (q (q (w 0x2fda5e6cbcd022a 0x1c44474bdd84be 0x2f8e24e84f297c3 0x2f962bc85750f41) (w 0x16625fcc2db0e59 0x12445f6841d120a 0x1e403f85c0982f 0x2ca40e585fa983f)) (q (w 0x191436689a105fa 0x1e7c5f686830cf6 0x1e6c2be87951372 0x1c9416d84730ebe) (w 0x5d4630c57918ab 0x31c65e681150202 0x2c262aa841d1611 0x256a645c4730e3d)))) (q (q (q (w 0x2312652c20703fe 0x248c56b4c7198e2 0x97c3554caf828a 0x33064dc881c997f) (w 0xfe4007803b18d9 0x31b6491859506aa 0xb6c666c5750e71 0x2140f8891499a7)) (q (w 0x44c0418b7a922b 0x330448a83ad17da 0x15d456b87570fd6 0x85a48ac92302ea) (w 0x3332660c1b5009e 0x69448a8cd588e6 0x24566578cbf19a6 0x32fc669c5751049))) (q (q (w 0x2f346388915195e 0x22e645c8bcd822a 0x3c4007813d1335 0x44649182910222) (w 0x4444cdc25f11e1 0x2f3445c81a507f6 0x266e1fd899a8223 0x5b402d8c651591)) (q (w 0x3540788129001e 0x5d44cd82910d56 0x1ca423987471246 0x4444cdc7cf0332) (w 0x44608a8bcd1172 0x1e6208ac22f17c1 0x2f3608888b98af2 0x201204ec09d18ad))))) (q (q (q (q (w 0x319612f8be18aea 0x31941488b710d55 0x4465e681111246 0x67c5b8c1751731) (w 0x109437c4bcd97ea 0x2bc2638c60f0922 0x2bc265fc73b183a 0x32fc23988271836)) (q (w 0x13343cf4c7198e2 0xd761ae8040997f 0x257437583ad0de9 0xa4c0fb897e92bb) (w 0x124c5bf895c99af 0x337611d811299b7 0xaf40b783031726 0x1a0c4298cd70252))) (q (q (w 0x33540cf817519b6 0x97c669825f0336 0x33560888bcd11b6 0x336e0388c410225) (w 0x2c6266fc25f0b15 0xa4416182c101e2 0x248c66a82e117ba 0x22e458cc111179a)) (q (w 0xb1c59688e6979b 0xa440788b7319b6 0x1d3c5e68c651246 0x4440cf8b190dde) (w 0x31543c8411182ea 0x66408081750af2 0x2fd443388c516e2 0x9740f58ad691cf)))) (q (q (q (w 0x5640ae82c511ce 0x24544cd415d8222 0x97c66981a511ce 0x239a0aec15d11ce) (w 0x1aaa0aec15d19be 0x576088815d08a2 0x4440ae845119ad 0x15e4632879882bb)) (q (w 0x2d1c45c48e782ba 0x1d3c0ba88e708a2 0x1652088c11102ba 0x344133856107ea) (w 0x2de0fd8167016e 0x164c1f883590891 0x79c4f0415d8b2a 0x239e1a989f084cf))) (q (q (w 0xa1248ac5790e09 0x11fc23d856b0a8e 0x50416280b702ba 0x1d0a05bc11107f6) (w 0xb9c05b42859646 0x5040f382c4816f 0x2de05b82e71337 0x27864a28b150e09)) (q (w 0xa864a282a10e11 0x1bfa472c1b511c9 0x37e1fd8c9101be 0x4440d180b710cd) (w 0x16641f98354816f 0x2cc24f8c4cd151e 0x3f45b44b158546 0x2c6612e8267010e)))))) (q (q (q (q (q (w 0x2072591c2a70365 0x19e424a83ad13e2 0x20c0b84b4784be 0x1d5c5b9c0dd16e3) (w 0x44c3f58b471066 0x2d1e12f857502ea 0x1c645a38b19034d 0x2dc12f857514e2)) (q (w 0x1c6258cc3fb0222 0x162a5a3c71b0ade 0x2de05b825f1632 0xb1258cc2310f3d) (w 0x2b5c09e8bcd83d6 0x14442994bdd9246 0xc8c28785b299a7 0x16642b284d30906))) (q (q (w 0xba461f44d38b2a 0x12041758bc2987f 0x33560d28bc3966a 0x1aa417e82c904ad) (w 0x111429386af0c8a 0x13dc2c988d7098e 0x11441624cdb8abe 0x338617481fd148e)) (q (w 0x338266dc23119b5 0x7f42a14ce98abe 0x16dc0888ce905d2 0x33a61748bd48a87) (w 0x16dc088854317ca 0x16dc61f81108a87 0x11441614ceb8a86 0x11344fa4cf78b66)))) (q (q (q (w 0x33ac5f2844d8abe 0x150e2db81110a86 0x124a599c2e91665 0x11a40eb8ceb91be) (w 0x250a67ec5b3058a 0x1c8a680c22f00ea 0xba459982c503ee 0xba461d47238b6e)) (q (w 0x1c8e39184511a07 0x21724d1c9a30bf1 0x341611883ad03c6 0x25c22a1c54310cd) (w 0x1194274c05f09d2 0x16c412b85b312ae 0x2cd424082eb0282 0x341e2ba87ea92e3))) (q (q (w 0x1aba4f4c23113d1 0x20c11889e9041e 0x3c40f58a0e9a13 0x2b54191803f0246) (w 0x11f41fb82c501a6 0x16cc2d78cf708a2 0xfde1b684f08247 0x225c296892b0929)) (q (w 0xbf43208643124e 0xfda685c231075a 0xac47343f78b6e 0x2b543ae800f0b32) (w 0x14541018451028a 0x48c4918b330412 0x25c40d282e91246 0x4441fd85431246))))) (q (q (q (q (w 0xac05141238b6e 0xc7c1e0800f0076 0x14541018c5d0ad2 0x248c0fe8d030412) (w 0x11440a285b30b62 0x15a466f82c28ad3 0x51415e8a288ad3 0x2cb60418b2c9667)) (q (w 0x5d412f888711a2 0x15a4599858b07f6 0x248c2db81110226 0x4440918bc3034a) (w 0x2fb2091c5430b6e 0x2eb22a1c9e90cfe 0x2be45f645698462 0x2b240b74af9875a))) (q (q (w 0x34361188af89667 0x44c4ae882b19d5 0x1cdc16d882099d7 0x24bc54282149a1f) (w 0x8bc32288bf10a6 0x11ac19d8602925f 0xe6c249849506ea 0x24bc33586830732)) (q (w 0x1d34376892f875e 0x1f043f087970ffa 0x40424487d30fe6 0x2e4c2be812302ea) (w 0x2a160918cb10226 0x16642638d0d1219 0x8c458b4d1188e6 0x344420e8a490452)))) (q (q (q (w 0x1f843978b178ffa 0x32c4688c4890f82 0x48c0ba8a850332 0x214c3c64a858226) (w 0x124c0eb8683058a 0x21a23c6c95d19d6 0x2a165428ceb8912 0x12243e04d1399aa)) (q (w 0x215642a863a9a2b 0x39413e88bf1941 0x124c64e868301c2 0x13dc4d140e1875a) (w 0x11a40a785b302de 0xa6414d82fd01c2 0xeb40418d0503c6 0x131c26140e18462))) (q (q (w 0xe6c29681b5064a 0x211447f8927042a 0xb2417e863b0c82 0x1fdc1d6823101c2) (w 0x1d3439780830e46 0x1d9c3e087e10f2e 0x3862db87d30fe6 0x32c40cc81750912)) (q (w 0x92c1bd8d0281cb 0xbfa0f1c5b70a22 0xe84554427d90aa 0x124c2488c490533) (w 0x20cc44b816f1396 0x194a1bdc63b0c86 0x124242ac47108da 0x344a14cc4930532))))))) (q (q (q (q (q (q (w 0x48c0898a8501ca 0x257429687e881cb 0xb9c21c835509a6 0x1654263820f0d5e) (w 0x8bc0d28b930e96 0x1bac61c84411116 0x5d43f087e30f7e 0x134e08980e50246)) (q (w 0x1a0c4d1c4690925 0x5043be8b2d0232 0x1fc41d781750e9a 0x1f0437681a500ea) (w 0x165421c83548233 0x4641aacc390882 0x134c08980e50246 0x134e0da88e28233))) (q (q (w 0x122449189710349 0x2b7208cc0e50232 0x5d458b48e3883a 0x44c0cc872f0f82) (w 0x16cc2288cfc950b 0x342411882c909ee 0x1c8c3fb83ad1a16 0x1f843a68083150a)) (q (w 0x44c0ba87f10f82 0x122408c80e50246 0x75c6648d008233 0x1d413e82c50552) (w 0x124c66782e7045e 0x5043be86831396 0x1fcc3e981750e9a 0x1d43f883af0ece)))) (q (q (q (w 0x1bb43e081a50fc2 0x2a165ad82948e47 0x33543fe4aa98d06 0x4643fd80e50e46) (w 0x1602391c1230226 0x1fec3fe82db08e6 0x1a0c4e58298962f 0x9f4154820f0b92)) (q (w 0x83e04182c905ae 0xdec422801d0429 0x83c17e888f0c76 0x97c0db420f8106) (w 0x8c40f187f6836f 0x1f4c0ba820f03c7 0x66439787670fe6 0x2152107c1130e9a))) (q (q (w 0x20cc2e486791396 0x53c13e816f0552 0xa6604182c905ae 0x4b400e85c710a9) (w 0x5bc10a89cb0162 0x190c4198845112e 0xa6417e888f0c76 0x2c5c10781e30106)) (q (w 0x1c8c0cc872f0e9a 0x1fc43e087e10ff6 0x5d43e987f30ece 0x464091811301ca) (w 0x3a408a40e58912 0x1e6437787af059e 0xb6c4dc41199012 0x48e3dd87270f6a))))) (q (q (q (q (w 0x46600c8b990231 0x640ba8b991171 0x78e072801917ea 0x1e92107c5790f1d) (w 0x205a14cc57918aa 0x20721bdc81513b6 0xaee1bd82bb053e 0x8c4391c0150ea9)) (q (w 0x15d40ed82ba9397 0xbf41148231056e 0x17d441988a30c76 0x20c166812f02de) (w 0x15e43ca87430e4a 0x5d40808299041e 0x78c45c81990226 0x6443380e50032))) (q (q (w 0x211a0f1c8bb01ca 0xaee20e81171552 0x4540b882d9068d 0x211c46b84010f76) (w 0xaec2ba8b7b0f6e 0x1eac1d780750e8a 0x44c0ba86e5045e 0x1ea43b081e30032)) (q (w 0x273a554c0e50f62 0x1734334839b0f02 0x854656861d07fe 0xffe20f84230106) (w 0x8a4118848f0f69 0x15945e381b507fe 0x16dc20e859511ae 0x1ec43d487610226)))) (q (q (q (w 0x12441d3885487ff 0x173444b8781108e 0x2d6e31582ac939f 0x85416b81c70bf5) (w 0x187432182fd05fe 0xb6c685812297eb 0x48e39387bb08e6 0x2a3c5fa82310f69)) (q (w 0x48c1ff855f139e 0x1eac04185750f6e 0x2aa40cc87270e8a 0x4043b087a90f62) (w 0x39400c811302ea 0x48e0f1857d04f2 0x131c2008afb1209 0xaec1a3859902e2))) (q (q (w 0x204c3b986fb1836 0x18dc16782cb0fbe 0x256a15dcb9302ea 0x25840d889ab182a) (w 0x26ea15dc2bb0452 0x20cc44b8473135a 0x18ec32187ef0e5a 0x245c31b82fd0106)) (q (w 0x1fa42398ac4935b 0x2aa62db87ef0e5a 0x2e74599c4731665 0x305a60ac7371042) (w 0x305e41986791592 0xdea624c9db0e71 0x20940ed81b113da 0x4bc23982b7120a)))))) (q (q (q (q (q (w 0x17d44518c171892 0x211a4f6c9170b6e 0x26ac1cf8b7b96f6 0x30544f681710802) (w 0x20c11489170aea 0x26b64d682311552 0x44c0ba82bb0332 0x5c42008b7a8577)) (q (w 0x203c4f6c3af068e 0x1fac37b876f0fb6 0x15d416482cb04ae 0x291a554cb930c6e) (w 0x2b74222837f0b1e 0x1204554822912c2 0x44c0ba85b7034a 0x640f181230576))) (q (q (w 0x189c148437f81ca 0x20cc31689bb01aa 0x2e6c16682fd0c76 0x2df412b46278e5a) (w 0x18dc2ba82c91232 0x1faa313c6270106 0x20c3f4857513b6 0x23da523c2310452)) (q (w 0x93c40e8815093a 0xadc15a857503b6 0xb340b785f51146 0x246247bc737173a) (w 0xa7c1bd49198b56 0x312409782b703b6 0x1ce214fc5f51146 0xa7c0b7812f0b56)))) (q (q (q (w 0x44c47b85751232 0x189c1148231148e 0xaec1bf819906f7 0x39400c811302ea) (w 0x2bea15dc12303c6 0x235c644841d098e 0x76c63d437f97ee 0x2e4c16789430aea)) (q (w 0x16ae5f981750eb6 0x11cc6858ac50ea9 0x245c38f874b0eb6 0x5d42db85ab0332) (w 0x1d541798c3a8b57 0x1b744e5848106fe 0xaec2d58175034a 0x39408980190246))) (q (q (w 0xb34685872286ff 0xdfc0cc871f0e96 0x5d409182bb0b56 0x48e07280190226) (w 0xad417d826b0bf5 0x17d441988a30c76 0x664398812f02de 0x18dc117822b0dde)) (q (w 0x9e40ba8101059e 0x201215dc7690ffe 0x18dc2ba82c907d2 0x5d437781a5045e) (w 0x200c2ba829e834b 0x18dc0b782290462 0x66439882cd025e 0x20c15d8809034a))))) (q (q (q (q (w 0x6408981750fc6 0x48c3d781e30afa 0x48e091874f01ca 0x215406a884b0921) (w 0xaa40da85c9052a 0xbf417f821505ae 0x1be44f687ec834b 0xb2c3ee88110ee2)) (q (w 0x5d431b8b930ae2 0x8bc43b429f9726 0x48c4678019053e 0xa7e072811303c6) (w 0xb34154c5710e75 0x5bc09782a88577 0xaa617e863b1066 0xaa41bfc083110d))) (q (q (w 0x9ac15a42a98576 0x18ec17d862104d7 0x5bc2fa88331146 0xdfc2b8873b025e) (w 0x664154822b0576 0x5d408088cf053e 0x9e407280190226 0x48c465812303c6)) (q (w 0x1f3a091c12311a2 0xebc488429f802e 0xaee3e181750dce 0x45c12788d7053d) (w 0x1f2c0da8295051e 0x1d8c3e28575042a 0x5bc2fc861b0f7a 0x1f2214fc175025e)))) (q (q (q (w 0x23c448883ad13b6 0x664394829f0452 0x5d43df8bad0576 0x1f0c0f180190226) (w 0x1dfc07281230f4e 0x1d1c07281230032 0x29b45ae40e58246 0x16dc28184f1008e)) (q (w 0x48e1278c38808f 0x78e2fc861b0c51 0x18da072c48901c9 0x1c4117829f8312) (w 0xdfe0c48b988577 0x44c15d82c917b9 0xfa63f086eb06fe 0x2154328841f0921))) (q (q (w 0x17240d983b50772 0x19e416b829b068e 0x3a441981151966 0x1cb43ca88ab045e) (w 0x1d943f28b930dd6 0x44c0c487e10fa2 0x74401c429b87d2 0x25c04985d50772)) (q (w 0x53409680e70b7e 0x5bc0b8827d0256 0xaec2ef85cd0592 0x9e4080857d17ea) (w 0x1f943b287d10fc2 0xe60c48113045e 0x20cc30d863b0349 0xee442a87810bf2)))))))) (q (q (q (q (q (q (q (w 0x1fb43078425108e 0x8bc3be86830072 0x1f945c986eb0e5a 0xa6c3f087d10eca) (w 0xe60c4811307d2 0x24e2ce83791475 0x10742458b0d0b31 0x6962bc879481cf)) (q (w 0xba45e6427d8fc2 0xd1e03381648537 0xde617d885d1a1d 0x16dc5a281ed09dd) (w 0x4741fa8a1e87d3 0x3c450e811d824a 0x7dc04f43f58076 0xec0158c5900ce))) (q (q (w 0x341c12f8a9e8b57 0x3a2eac1410fc2 0x341a307c1450286 0x183c3f086ab04be) (w 0xe413e85d507ea 0x24bc3fe403981ca 0x1f4c3f986ed0f2e 0x57a13ec0830312)) (q (w 0x175617382c503f6 0x44c2be837f04f9 0xb9c5e6427d8202 0x9f613e80388c53) (w 0x11a455b8a6d0f19 0xb140fd81f702ca 0x5042db82e7168a 0x2f0c13e88688e47)))) (q (q (q (w 0x2adc1a980a884fb 0x19c162816503ee 0x1df60a0803b05ce 0x175431480cd001d) (w 0x9f443481410efa 0x20c391427d81ca 0x27a391c1890226 0x7dc636808b0236)) (q (w 0x316403385d50c52 0x20c14f45d58b56 0x25c42ea8722853f 0x44c0c48923165a) (w 0x337c59645d58282 0x504391c1130312 0x1e066648cce8efb 0x6de0c481b71659))) (q (q (w 0x9f42ea877d0ff6 0xe408980e50282 0x17564468be484fb 0x31823bec4730e71) (w 0x32fa3c6c1010312 0x24443d28c89075a 0x1e34425c57917ca 0xe408980830312)) (q (w 0x384688478d84fa 0x9f408981890f1a 0x9408e40e190d2 0x960788a1d052a) (w 0x14ca08ec2db0575 0x24da3c6ca6d16ba 0x81c0ff89110aea 0x7ac16282c91a16))))) (q (q (q (q (w 0x97c49185b7001e 0x20c0128caf165a 0xe408980e50312 0x1c8a47bc0e104fa) (w 0xe407088f7195e 0xa7c68581b88e47 0xa6c0c487fd05b6 0x248c012800f028a)) (q (w 0x340c3fb40258e5e 0x3c07881e30462 0x11440a2814302de 0x4920dcc1890252) (w 0x6e40db48f7883a 0x2c5c01287fb0106 0x384391872f004a 0x44c072803904fa))) (q (q (w 0x69400c40258312 0xa407f4039804a 0xd1a070c1250142 0xe5456a41b785e6) (w 0x2a40148203024a 0x24420dcc03b0142 0x20c0c481b9073e 0xc8a0dcc067001e)) (q (w 0x6e213ecad515be 0x4fc09d845108ba 0x6401c81890232 0x6e60728113004a) (w 0x214c17e88ab1631 0x211a1cac1890c8a 0x27c1cf802911ee 0x2142391c03b0152)))) (q (q (q (w 0x2a4052803f00b2 0x18404d812490a3 0xf044238383083a 0x3c428839f06a6) (w 0xe54341872301fe 0x81c0ff81f9019e 0x19c0b281610592 0xfc1a980e080c3)) (q (w 0x26e23f8ab715aa 0x1840ff80cf091d 0x16dc04d816502c2 0x239c2cc406180ce) (w 0x58456a81ff156e 0x334045891d02be 0x19c030800b001a 0x4640dc81130106))) (q (q (w 0xe4089818901ca 0x175201cc0250032 0x18609d845b04ca 0x18404dc481036d) (w 0x64072803906fe 0x1040934039804a 0x2b5413e831f019e 0x1840678cec80c3)) (q (w 0x1baa030cad504fa 0x1eac16781130576 0x4ec56b40e18fde 0x30ac05240ff827e) (w 0x13dc1cf806f0fd6 0x267c31b85750fce 0x1fa4118830113a6 0x1f943e881890226)))))) (q (q (q (q (q (w 0x166426387ab059e 0x11ec06781608233 0x2b5413e8118819f 0x18dc037809e824f) (w 0x1fa408c82310236 0x24740b281ff091e 0x3fc067812708fe 0x62408985b700ce)) (q (w 0x1fbc07087ab059e 0xe4012801901ca 0x15940d8832281c3 0x16ca08ccad50b2a) (w 0xbcc242811b8a2a 0x38408cc119024f 0x3c07881e281c3 0x4a409f813b02de))) (q (q (w 0x2574488415f8312 0x44c041818900c2 0xa7c4ad896080c3 0x44c164820703fe) (w 0x11fc0368164836f 0x1860db806101fe 0x8a401d802b013d 0x4fc09d815f001e)) (q (w 0x21ac40a40ff80ce 0x17e4686861b0f6a 0x13c40b2817108d2 0xac045805901aa) (w 0x8a410181f703fe 0xd4c05480a1024a 0x131c13e8323007e 0x6242db8ad50b32)))) (q (q (q (w 0x57e03381130106 0xe7c5278851001d 0x59410381ff1222 0x57c48e847f019a) (w 0x20c0c480ff019e 0x18603080670226 0x38207fc13b001d 0x64072803900c2)) (q (w 0x62414c4039804a 0x20c42540618032 0x404030859b034a 0x9400c81890226) (w 0x47439340618072 0x2cca070c7bb0dca 0xaec36d86fb025e 0x44c5c980e1122e))) (q (q (w 0x26b43d540e18312 0x110c56e411d8312 0x8a40afc5b7091e 0xb6c685829f0f6a) (w 0x44c0c487bb0e4e 0x44c070811d135a 0x53c24940e18312 0x2fd416b88971906)) (q (w 0x1c9c11783af0576 0x1ea43d887ab0dca 0x2e4c13c81890ec2 0x8a43278960823b) (w 0x44c080811d0c4e 0x1ed208ec57d0312 0x2fd411482310c9e 0x1c9c04183ff139e))))) (q (q (q (q (w 0x1d843d487b10f56 0x9e42be81890202 0x4741bd8113023a 0x44c01c806101c2) (w 0xe601280190312 0x1712030c9471031 0x1882070c2951982 0x223c41e81c70596)) (q (w 0x4760418189195a 0xa7c167809b104d 0x3540f1816f0252 0x24441d786f9023a) (w 0x9e40c481010552 0x26e08987ed0106 0xb3c08ec511104d 0x9da0dbc231103e))) (q (q (w 0x100424581710be6 0x79417d41b98aea 0x1b3431d85a30b3e 0x2af20f1c5f51066) (w 0x5bc09b893f199e 0x15d40c481b903c6 0x14cc27b81b7023a 0x24441cf83a1074e)) (q (w 0x26c1148231103e 0x20443b887ed0106 0x233c0c485b70fba 0xe443485710226) (w 0x9607280250032 0xe613f82811959 0x26e31d82870ba1 0x2f4a08ec56f0fd5)))) (q (q (q (w 0x152420b41b78666 0x222c61c8595052a 0x1b1a0dcc0f50882 0x243a0f1c30b061a) (w 0x122401241e58b6e 0x97c46e800e804b 0x248c2ba8805149e 0x9416485790f32)) (q (w 0x1fc2132c0250fe2 0x218a13bc0251172 0x2cb208ac11518ca 0x1fc40a0827d98ca) (w 0x9f213fc1130fc6 0x9fc1fa800f028a 0x248c3f881150dde 0x39413b81130fc6))) (q (q (w 0x2d1208ac265004a 0x18a400742658252 0x9dc49181410b56 0x4540bd81970e62) (w 0x28a208ac02501ca 0x276c377427791ba 0x8a4118822f1006 0x1cc408c880884fb)) (q (w 0x9f431b82cd059e 0x20c4658575100a 0x4543d787e31172 0x9fe08980250fe2) (w 0xa661598afd042d 0x19c49680cf1429 0xe7c428429f8b6e 0x200c400800f10b6))))))) (q (q (q (q (q (q (w 0x81c0af829f019a 0x594067816103fe 0x9f455b88a100ce 0x201440481b1149e) (w 0x1cc446585750232 0x22e413f817b032e 0x44c07287e30106 0x9408a87af0fe2)) (q (w 0x2b4c56e40258912 0x65e01288bc822b 0x1d5a13ec3930141 0x1d342ba827704be) (w 0x162c144427f9246 0xaa6076800e8513 0x65c3a2802504fd 0x15dc6014197804a))) (q (q (w 0x65e244819684ff 0xaee3f384f90fd1 0x274a1bdc8c50ff9 0x8c427c88af083a) (w 0x322c0c889b90eaa 0x19dc3a982e70e3e 0x1d6c46885750eae 0x1cba1bfc2c90e9a)) (q (w 0x12241bf4395999a 0x65c01282e90e82 0x16ca0cbc0250e8a 0x8140b0437f8902) (w 0x16dc0fc84ee87eb 0x1534600854e87ff 0x1d540af86dc882f 0x8a4118822f11a2)))) (q (q (q (w 0x336a0afc0250e82 0x1d5408c89fb1752 0x23440d8855f151e 0xef45cb84948233) (w 0x167c27b8a17073e 0x24c42cc855515aa 0x110e4688bfb151e 0x2594180848d12d1)) (q (w 0x1abc36a84430eaa 0x1d6c1678b8b0d06 0x19dc3a981db0232 0x1d243a888bd0eae) (w 0x1d0400c857502be 0x12240cb82af004a 0x13342db81148233 0x57e10384ee822b))) (q (q (w 0x9601281190e9d 0xebc299824b0dcd 0x22ea08cc5b7073e 0x11920cbc0250912) (w 0x12fa221c35f08d2 0x110456e445b8b6e 0x151c2c94115822a 0x12fe0be8728891b)) (q (w 0x484491812701a5 0x110407a81b90646 0x1b3a069c1b10872 0x8a465644398d52) (w 0x14dc4d980d5172e 0x151c56a81b50522 0x4542cc84c30ac2 0x1de42db84cd151e))))) (q (q (q (q (w 0x943a387bf032e 0x228462c87a6822b 0x85c39481d703b6 0x1abc48888bf02fa) (w 0x2ee426381b5039e 0x1f0452785b708b6 0x1de45d687470912 0xc9a22dc7bf075a)) (q (w 0xe6c56881cf06c2 0x19a444b86a5174a 0x258c11686990d26 0xb1a193c3ad10b6) (w 0x248c007814503d6 0x126419387a704be 0x1f3c08a87c908b6 0x1f045d688f10872))) (q (q (w 0x1de43e1848918fa 0x65c52781b10afa 0xc9e01287c70f7e 0x34e0dc80d306a9) (w 0x2adc450829f068d 0x24440be8b970e52 0x23c408a87c9075a 0x1de43e18747175a)) (q (w 0xcd419387bf0f82 0x6c4072802501a6 0x2332069c197149e 0x15c43e040e58bc6) (w 0x9601280d30f9a 0xeb43e485110231 0x96244802481a7 0x5ba08ac4890fed)))) (q (q (q (w 0x6e60be8197825e 0xa7e5f285771899 0xa7c3d084891865 0x1cd404181b8853f) (w 0x6e63d987e70ea6 0xc12193cc870049 0x229c012434785de 0xd45cc88bc86ab)) (q (w 0x33ac46b844106c3 0x941aa8175033e 0x61c36d429f853e 0xb94182445b82fa) (w 0x80c2288a2a8a6f 0x153e5f8845199ae 0x33da14fc025053e 0x31cc3aa45ab987e))) (q (q (w 0x214c10a816f0ba3 0x4bc36b45d5917e 0x1ee4413873b0eb2 0x92465283028c43) (w 0x18de67580250c4f 0x193e3d5886b0fcd 0x1c8e3da81db1029 0x5cc0c382870dc5)) (q (w 0x22fc429821502de 0x1bec42d86f482e7 0xd823a0c6e50de6 0xd540ba819f0912) (w 0x15cc4134361804a 0xb84182484b8f4a 0x2316012836110a3 0x1bb43fa847304a9)))))) (q (q (q (q (q (w 0x12241bd87f70e5e 0x9564ae83030592 0x1fd40b986af12d1 0x12241bd87f70e9a) (w 0x9541148cd70252 0x67c088895d1726 0xd8431b88c50336 0x44c01285b7053e)) (q (w 0x30bc03a885a82e7 0x32c212ac7e30dde 0x5cc3cc829f8af2 0x18de0888cb082e7) (w 0x1cd4212812f0cb1 0x20643a986f30fea 0x231624487b30fce 0x1e2e07a878b1871))) (q (q (w 0x249c33c80e717d9 0x4bc2fc88330cb2 0x1cd40dc88c50466 0x1f9c40a87530de6) (w 0xbbc01248dd8f66 0x11a42698bc691cf 0x44c10185b317aa 0x100439744d38452)) (q (w 0x5bc0b88495025e 0x21ac30e85cd112e 0x23de08988cf11a2 0x134c11489d111ba) (w 0xc9c4ae88e70606 0xd1c0ba819f1726 0x134e0898173004a 0x225c46ec9a30b65)))) (q (q (q (w 0x6d410a861d0406 0x5d426980f5052a 0x67c193895d1726 0xc0c1148113068e) (w 0xc9e012817311ce 0x2b221a3c19f14f5 0x1cd40dc88c508e6 0x2045fd44d39036)) (q (w 0x1d12040c1db0566 0x2043d587ad1222 0x133429840818226 0x9418185b7040e) (w 0xa3c25689bc918b 0x239c127808091cf 0x81c2998531073e 0xb240ba85b70512))) (q (q (w 0xc9c26988c50912 0xc0c164819b02ea 0x5cc1a383091726 0x1b72040c113004a) (w 0x134a22dc45b16ae 0x1ecc40d873505aa 0x94124808089a7 0x1eac04187448103)) (q (w 0x2e741d68968918b 0x67c45348e79736 0x1d5248cc025121f 0x24763a2875b10b6) (w 0x17d445181db0531 0x1eb214cc5f90c36 0x5c414c87ab1222 0x2dba497c0d501ea))))) (q (q (q (q (w 0x2de43da493183b6 0xa5412781b51262 0x25742e8892f0522 0x31dc3da49379726) (w 0x85449888450f76 0xa4414a824f036a 0x257449b891d125e 0x2e543da492f9726)) (q (w 0x186c263886b0c9e 0x23dc2fc8599124e 0x35407a811702e2 0x8a448e8741060a) (w 0x2e4c49782c90606 0x5cc56c845b09a6 0x20448c895d004a 0x1cf208bc113064e))) (q (q (w 0x25c0b788e7029a 0x21142ef85cd0d4a 0xa540da82150c3a 0x8a43a0891d022e) (w 0x134c49782c90606 0x257456c8b9308b6 0x44c19380811232 0x92040c02502e6)) (q (w 0xa6a08bc08116fe 0x3c4507814d828a 0x9de49182e504ee 0x11a43a58bed0ea9) (w 0x225c0948a2b02de 0x187466b82030b9a 0x9dc14a81b5042a 0x8a40ba819f1726)))) (q (q (q (w 0x44c1728bf1060a 0x45c040802502e6 0xc9e0cf885084ef 0x1f84269c4731939) (w 0x3d43fb87fd0e5e 0x122437645df81aa 0x1fa411986ea8c9f 0x9417080808e83)) (q (w 0x3d42ef874c91cf 0x5bc645875a8bbf 0x173444b81290926 0x6d410a861d19ae) (w 0xc1408885df052a 0x116c149822911ce 0x9dc193895d1726 0x16dc04089c1022e))) (q (q (w 0x20601281730226 0x45e1648b0310d5 0x9de2fc82990c36 0x1cc43a7812f1431) (w 0x229c193c1750336 0xd1c377807504ee 0x239c5bf87ae91cf 0x239e40080250226)) (q (w 0x1bbc5c98299064d 0xc24181819f0592 0x1ebc12382998fc6 0xb2415b48f79002) (w 0x1cc418288a3025e 0x21ac4e883270c32 0x1d43a7880904ee 0x8a447b86ef04aa))))))))) (q (q (q (q (q (q (q (q (w 0x943d781db0532 0x1f8c47388031002 0x5ce040811302e6 0x16dc5f886370611) (w 0x11440884299804a 0xa6424487f106aa 0x942db808102e6 0x4460be89ba8103)) (q (w 0x92402381f90605 0x141c3c6892c808f 0x9fc3a141738b6e 0xa661198b9484ff) (w 0x85411481730605 0xb5415b82b503b2 0x1da43ff80471012 0x1cc43d787990faa))) (q (q (w 0x2f4c2638528808f 0x6d419284f109ee 0x854485835f03ae 0x20a46178a230426) (w 0x249c30d80471006 0x4bc2fa85f91146 0x1cc4377874f064e 0x2e4c1b087e30f5e)) (q (w 0xd540ba819b033e 0x9408980810b6e 0x2a9c22e8272808f 0x16dc0ecc2e10606) (w 0x11e02380250102 0x5ca1aac47317d9 0x5e4398417383fe 0x2041a3817282f3)))) (q (q (q (w 0x240455a4173804a 0x1d2c3ad87550732 0xaa21a3c19f12ba 0x283a154c291143a) (w 0x1b6a1b0c2951152 0x2e7411986e5025e 0xe6415a87aa88a3 0x17542fa866b1146)) (q (w 0xe62278cb9302de 0x13c45cd84511136 0xaa41278361036a 0x24b41fb835f068e) (w 0x16dc4ae820703f2 0x66c0ba81730592 0x7fc184819f1726 0x20402382ef0226))) (q (q (w 0x6d45e944f1804a 0xc942968215098e 0x17e448589270c36 0x20a46178327025e) (w 0x1d3c40186ef0e62 0x5cc27887e30f5e 0x67c5c9819b02ea 0x9404081ff0612)) (q (w 0x18043d641738226 0x225c0b78c7109e3 0x5cc64245298b9a 0x39c3f445d5804a) (w 0x124c24a83990a52 0x2e4c0ba895d068e 0xd1e44b8669033e 0x1f8c3d783270ddd))))) (q (q (q (q (w 0x21142e686a5068e 0x16cc0da82150c3a 0xd7c22782a906c2 0x7dc101827307ee) (w 0x8a45c984890baa 0xc144d78303033e 0x2042db811302e6 0x16dc0ec8025008e)) (q (w 0x32ea012c0250102 0x354088404785c2 0x6240c187088103 0x6240ca86fe82e7) (w 0x7662b9881e832b 0x57412b42a98f3e 0x23442ba87570abe 0x91c0d043278e9a))) (q (q (w 0xbbc1818305068f 0xc9e177832686c3 0x14a60c1817d0df9 0x14a437f818b0e3d) (w 0x2dcc1d689b48a53 0x18062b8871a8bab 0x26da31bc571103d 0x1c1c04183ad025e)) (q (w 0x1e3637e87170e1a 0x2dca44dc4f119f5 0x91c181427784ee 0x83401283609153) (w 0x1c3421a87ec86c3 0xc9e244832691cf 0x23de3f685710fc1 0x1c6c3fd85d5103d)))) (q (q (q (w 0x6744ae49018856 0x1444124894c9217 0xbc42db81271482 0x24b621a87b89233) (w 0x22fc429807b0429 0x80c4ae88dc80f7 0x67434182f11232 0x1ec1788303060a)) (q (w 0xc0c0ce82291726 0x23761b082f1060a 0x237448cc1750609 0xc9a1b0c36105e2) (w 0xc9e1b0820d004a 0x1a0c4298b731a29 0x23762138d1486c3 0x1c240698361092a))) (q (q (w 0x1efc106802502e6 0x209a069c3270e8e 0x1c1a193c71d086a 0x12243f04361925a) (w 0x23445b9871a925b 0x1d6a497c3fb0ae2 0x24ba498c71d16e6 0x1be2497c68310a6)) (q (w 0x24de1d785711482 0x1d324a3c4890855 0x226e49684891136 0x25862448cf90ff9) (w 0x124434188531135 0x2e6c4ca497192c2 0x26b63a589958e1a 0x25c43418853125e)))))) (q (q (q (q (q (w 0x26ce1068025128e 0x11cc6458b730df9 0x24c610680251262 0x22cc4e5c4730e75) (w 0x1fba4e7c3fb0ae2 0x12424e8c72d08e6 0x1ec5da49cf939e 0x1ec10189f693a7)) (q (w 0x8a410685b71726 0x1a0c33c88ff117e 0x24b41d7864e93b7 0x193c49b88868c9f) (w 0x251c24a8305033a 0xc140ba820d004a 0x107456e8114910f 0x1abc24a849301ce))) (q (q (w 0x2e4c11489d30c9e 0x1254124895c81cf 0x131c4ae88f8822b 0x10742138c0515ba) (w 0x9403d86af022a 0x1ee1fd8229041a 0x1d2c08ac42717a1 0x39c03d86ff0dba)) (q (w 0x8340128b93110e 0xc140ba819d13b6 0x11cc39b407b8606 0x27442ea80e79042) (w 0x2fb2327c4910f1a 0x1d6c3a587551916 0xc0c03d83468f1b 0x1ee1068025060a)))) (q (q (q (w 0x940d0814119ad 0xc1403d88a9041a 0x1c7421387fc80f7 0x221e4e58826868f) (w 0x20c38680dd1259 0x124247cc16f02da 0x193a49bc94f13a2 0x16dc4b8849509ce)) (q (w 0x1c5a273c20d004a 0x2fb21aac6fd06aa 0xd5421387f712c2 0xff44b049cb868e) (w 0x14cc1cf84930736 0x122449b80831396 0x274e10680250b6e 0x14cc44d893113a9))) (q (q (w 0x24dc33589cb10a6 0x16dc273848913a6 0x17c2273c20d004a 0x139c3ad878d1916) (w 0x4bc38344e78b6e 0x23e44ca8b730dfa 0x1d544b281b88be3 0x1d5c65288fb0373)) (q (w 0x17c43ad8c8b0aea 0x19ec42986cd1136 0x83401284e70d06 0x81c0ff82ed0592) (w 0x25c2273c07b03f2 0x8340128947139e 0x1ec27382ed1366 0x14a2273c07b05c2))))) (q (q (q (q (w 0x83401284e705da 0xeb441d407b80f6 0x139e248849311ce 0x64e0c381930dfd) (w 0x64c36e81830db1 0x1e3615d87ee8be3 0x168a31bc6370fed 0x26aa44dc7ef0576)) (q (w 0x4643e6839f0406 0x17543e485711222 0x12240aa87bf175a 0x943a381730e12) (w 0x9438488dd041a 0x466069807b041a 0x112427b83530a5d 0x16642aa83f30b3a))) (q (q (w 0x2dca0aac4cd151e 0x1f043df8427131e 0x1d1c0b987090912 0x592297c20d004a) (w 0xb0c16280b703f6 0x122417381410f82 0x16dc23484730e52 0x34c03d852f0f9e)) (q (w 0x674453407b8232 0x24dc364895d016f 0x1d64364890081a7 0x1d54485864e8233) (w 0xeb42dc88a70a32 0x40424a83fb01a6 0xfec2b8811881a7 0x5c405b8b928233)))) (q (q (q (w 0x4043a5899501ba 0x193e54887528a5f 0x8a40ce8b9310da 0x1c7c1768303060a) (w 0x22fc106852f16e6 0x34c436c68310a6 0xd9429440d388e6 0x404069836582ea)) (q (w 0x14be5b9852e81a7 0xb5433b81550371 0x15d443687570292 0x14bc3a2874b125e) (w 0x1a0c429810107f6 0x34c248867b0d9a 0x1fba069c10106ca 0x16e428c88210baa))) (q (q (w 0x34e069875b0306 0xbd403d811911ed 0x1ec364411987f6 0x2574317415585ea) (w 0x175440e41b99726 0x14be21381830fd6 0x14bc2af815d0d9d 0x60c0808119190e)) (q (w 0x1ec069857507f6 0x236a069c42705ea 0x1b24297411984be 0x15d417a807b0232) (w 0xdfc0d040d381a6 0xc1418182470406 0xc0c176872e86ff 0x1fcc3d68249002e))))))) (q (q (q (q (q (q (w 0x14be3fe87670fa6 0x175617a807b1521 0x11a40b6884909cd 0x2c7a3b3c45f0252) (w 0x216c610886d8452 0x1fdc04184f9075a 0x1ff43d687e10fea 0xa3c25b855291bb)) (q (w 0x12a6254848c91f3 0x24062cc84af1159 0x242e14a84bb0835 0x163c145840d0981) (w 0x23e42548ba31202 0x1d9c23344a987a2 0x6741f884868b1f 0x33423b3c41d0372))) (q (q (w 0x1d9c456832d096a 0x163c1b5805d12e6 0x12a447c8a0f114e 0xf44540890b01aa) (w 0xbd403d85b911ba 0x5b40418b9a8953 0x1754254458f82e2 0x4040c180d30d92)) (q (w 0x216a254c2f500f6 0x1d9e03883bb0466 0xc0a1e1c19d0785 0x81612380a3040a) (w 0x23762cc84af0821 0x1d0225bc4b71379 0x2e4c4ae82150736 0x23e625c841a8e83)))) (q (q (q (w 0x2e4c0d0886d1241 0x12cc2cc486d914e 0x20643b386f89203 0xd8419384351076) (w 0x20ee190844a86c3 0x3a490c25f0521 0x12a2497c0f701f2 0x12c458344a98232)) (q (w 0xbd403d89318b72 0x134c39a4937851e 0x134e40d87e7102a 0x18d24a3c129138d) (w 0x24da4b8c473025e 0x24de2548ba10952 0x20924c7c6211031 0x10d42b784910efa))) (q (q (w 0x20cc4518679131e 0x21b453e858f0bea 0x12a406a81830202 0x21b24cac1b5126e) (w 0x2072436c1830202 0x12542b789d1075a 0x228c33c898f09ce 0x263e2c785f51066)) (q (w 0x17d421a88a30c41 0x2dc269858f131e 0x3540c1810110da 0x26540da84a9126e) (w 0xd82269c5d5051e 0x2e8426943618202 0xebc37b44d38952 0x24c414a458f8fd6))))) (q (q (q (q (w 0x21b617a807b0c43 0x24de17a807b1511 0x341e980c1179d 0xbd403d82690a5e) (w 0xa44127818301a6 0x14be254893709a6 0x204441380170e75 0x24de3dc87dd0ee2)) (q (w 0x112c19083c10409 0x106c20a89a7065a 0x9a400680c50116 0x15bc40e42058522) (w 0x26560418b48931f 0x9a43a080c514b1 0x23fc1488295036a 0x12543418679117e))) (q (q (w 0xbd403d836112ba 0x21b429785d50512 0x3160c184a909a6 0x1ec14a81c30409) (w 0x14bc106828905ea 0x40425484d310da 0x1d9c40f40c5818a 0x1ee441386f91032)) (q (w 0xd861d6862e840b 0x91c14944d38106 0x60c06a81b90a5f 0xc0a0dcc0c502aa) (w 0x1a0c17188bf171e 0x257445384950342 0xa540da852f1726 0x47608e87ec8c5f)))) (q (q (q (w 0x60c06281b90c5d 0x25fa0dcc1550202 0x263c40f4741828a 0x25fe2b7881e90db) (w 0x12424c7c85316e1 0x2e524d3c473184a 0x253c3fb86ed124e 0xa4c46e85f90452)) (q (w 0x15ac5c983ed02e2 0x1ec2ca85b90a5e 0x10742cc84c705ea 0xbd403d862101aa) (w 0x199c432846287db 0x11a444385f91142 0xeb40418c9d02e2 0x17040228a828c43))) (q (q (w 0x19e40b784e708e6 0xe6c33588ff10a6 0x36420a8419064a 0xeb431080d501ae) (w 0x207c4738acf0106 0xc9c21587dd0ee2 0x40417a807b07da 0x31415784a90306)) (q (w 0x34c0dc8435083a 0x115451540c582aa 0x6e6177837e81a7 0x112a193c3d11215) (w 0x106c1a684b514ea 0xdfe1e8834d882a 0x31606281010371 0x12a620a8c630835)))))) (q (q (q (q (q (w 0xc0a2e0c87b0529 0x1ec2dc46219602 0x159c5f848dd85ea 0x31640ac8a2a8acf) (w 0x14bc0d081f70406 0x5661728303060a 0x1c7a473cc190c65 0x2afc11485d11186)) (q (w 0x193c3aa84f912d2 0x1d6c3a282f500f6 0x3143a58755075a 0x12544d5c67d124e) (w 0x1d2c0aa8755075a 0x26ce0808365018a 0x17445c9891d0c9d 0x193e3a58755075a))) (q (q (w 0x13343aa89ab17d9 0x107421a87590b32 0x2476062874b1366 0x11cc38f80b70c9d) (w 0x1664266875b123a 0x26cc20e84350eb2 0x193e06282f500f6 0x14a40c980b70db9)) (q (w 0x64e06281010c9e 0x1d542e887830db9 0x4040dc81928c9f 0x247661487548327) (w 0x25942aa82c91461 0x249c36689ab8b3a 0x11cc248867d0cf6 0x31e427c80b70e3e)))) (q (q (q (w 0x1b243aa84f90c9e 0x1d4c08c875b0eae 0xbd403d81931522 0xf2c2b5464f818a) (w 0x2524234871f17fa 0x15ae2aa875b0b3a 0x1b4449381cf0e95 0x13343aa84f90ad6)) (q (w 0x1d642cc8595098e 0x107421384350e9a 0x1ec54887530c9e 0x64c08c875b05ea) (w 0x302c29440c5818a 0x64c08080c502ea 0x316080819302b2 0x265c16181fd01a5))) (q (q (w 0x34e172825f18ba 0x1b644b880b70df9 0x1c7438a87170ece 0x64e06281598e0e) (w 0x1bd416a807104a1 0x1ed440a8b9d0e6e 0x279c4c1456b9042 0x1cd4379812f00e2)) (q (w 0x25c436d464f8f66 0x1b4627c87830dca 0x76c03888df1305 0x193c36887bb0df6) (w 0xc14114819f0ad6 0x1b5a2b5c9af0606 0xbb45ce873711ce 0x193e41087b5102a))))) (q (q (q (q (w 0x1a0c14888530101 0x11cc00b8491049e 0x1dac40582ed0e6a 0x2063d9881b0fae) (w 0x11443728b770db5 0x942228c6d10466 0x1bec09780710466 0x67c22887bb0e7a)) (q (w 0x20417681ff0612 0x64c2b582c90c9e 0xbd403d86c91522 0x64e0ba88a68103) (w 0xeb448840818102 0x1b240ac42518106 0xbd403d8a91018a 0x260c11988e088a3))) (q (q (w 0x25c439d456b80e2 0xc22327c81f1032 0x15bc39c46d1848e 0x207c2b586f88de7) (w 0x21b42b586f68ed7 0x14b22b5c76b0ade 0x19a4352839b1546 0xeb410a861d108a)) (q (w 0x1ece436811d0106 0x5a019c0f50065 0x1eac3e887e50eca 0x202e12787ef0e5a) (w 0x206e2fa88a30dad 0x105409083ef143d 0x202a090c0f51872 0x2e4c4ae828f1222)))) (q (q (q (w 0xbd403d85b90962 0x10740ac8ad90b32 0x64c2ea81550102 0x1d9c3d643ef818a) (w 0x1fd4376880b8ffa 0x3d42e0486d921a 0x16641f7886c8b83 0x17540aa81590b82)) (q (w 0x1ec040841d018a 0x5540ac890f05ea 0x1b620acc0c50baa 0x1c7438b87150ece) (w 0x202c3fb43ef8e0e 0x1e2a2e0c7f50dda 0xcc196819b0082 0x105414a8419079a))) (q (q (w 0xfbc2e080f5159e 0xce20e8205084a 0x106413864f0f71 0x1cbc3fe89710f59) (w 0x10421287f50fee 0x1060cf80b70242 0xbd403d803308a2 0x554040841d018a)) (q (w 0x1052019c1590baa 0x170407a8c391322 0x107410283ef084a 0x4840208b468243) (w 0x5542ea81590066 0xbd403d8081083a 0xeec4b44033818a 0x31456c86fe8083)))))))) (q (q (q (q (q (q (w 0x2c2454740818066 0x174404a412195ba 0x11cc36e81210eaa 0xb5433b8753121e) (w 0x2563ad87450e3e 0x173c17c812311a1 0x1b243aa89650daa 0x1c7c23982d5012a)) (q (w 0x1ec33b87530102 0x1d6c06286ff05ea 0x2b9a040c0330e8a 0x15d43a640958882) (w 0x31e43ab80950243 0x1ec04087570247 0xcc06286ff05ea 0xbc44d781b88067))) (q (q (w 0x6e401940818066 0x3224268843882ab 0x66e07a832682b3 0x20c1d689110ff6) (w 0x207c17a807b0fda 0x1ec2dc86c902b2 0x56439d817d05ea 0x6e601981550102)) (q (w 0x228c30d8117056d 0x76c0b785f50bf2 0x23dc3fa84f10106 0x66e0cd85b8822f) (w 0x17540cd8117119d 0xbd403d81550102 0x64c0dc85710afa 0x45e1198afa8103)))) (q (q (q (w 0x15d440e82510fd5 0x1aa41f383028337 0x6e614482ef0362 0x242c17785490c41) (w 0x6e4102c0f51872 0x20417a807b11ba 0x2fda040c03302aa 0x55404a874d02b2)) (q (w 0x20417a807b0066 0x6e6177862082b3 0x2344102c2050b71 0xcc17a807b02b2) (w 0xfb2019c08102aa 0x8a436c87830aea 0xb8c1828303033a 0x1b2438b84f90e32))) (q (q (w 0xcc54887150232 0x31438e82f500f6 0x35420e862e8103 0xd541d68c9d12ee) (w 0x1b2438b84f90e1a 0x1ec0198a910e2a 0x20437e847305ea 0x31438d80c50e3a)) (q (w 0x131c1148af88103 0x1f842398b070526 0xe540cd87fd0fee 0x1ec04a80331382) (w 0x107443c415585ea 0x14bc114876b0f66 0x3d414a8293036a 0xcc548849f0512))))) (q (q (q (q (w 0x1b240aa82f500f6 0x1ec01980810232 0x5d4428408185ea 0x1c62040c0330102) (w 0x204019856f0232 0x12dc2dc4155818a 0x15aa0acc25f1566 0x6d443d852f083a)) (q (w 0x15c414485df052a 0x1b242be81591382 0x1ec019808102aa 0x32e4007419b85ea) (w 0xb8e43e821284a3 0x94662f892304a1 0x9440be89c10de5 0xcc0aa819b0102))) (q (q (w 0x2a542348cee8103 0x25745c981f71456 0xbd403d86c90406 0xb94182817517e2) (w 0x2fc412380330102 0x48a040c0810066 0x4643ab82f500f6 0x20401980c50dfe)) (q (w 0x306c2398c1c8067 0x1c5c21387f68103 0x1bf4213872e818b 0xd5c021411988e6) (w 0x2772091c09f014a 0x83441541558912 0x94628e8b1a8337 0x18a206fc27901bd)))) (q (q (q (w 0xf0c00c413d827a 0xd562908674864f 0x6f21abc51912bd 0x2f461b41bd8b6e) (w 0xf9e29086708787 0x2a1a1f6c5b70d2d 0x129427f43ef8946 0x6160c28cb28873)) (q (w 0xb1200bc17d002d 0x92c247445188ae 0x12de0c889d8891f 0x2b12056c2f30159) (w 0xebc1cc44f18a32 0xfac1908aae89ff 0x11221f5cbcf07b2 0x1bb2297c5990aca))) (q (q (w 0x13e4400454990ee 0x170654888008ad7 0x26ea2e8c0331195 0x206c0b745d581ba) (w 0x18865fb874c8bbf 0x18a63aa81770e6d 0x1fc2317c1771375 0x954400464f97c2)) (q (w 0x19c61d8885a84ab 0x3a05fc0bf179d 0x148426a467584ba 0x175439b4677837e) (w 0x1d3a34bc7170eaa 0x5e622d86ef02f2 0x116e3fb86970f69 0x1a5e2e88c090225)))))) (q (q (q (q (w 0x1c5a379c2ed1181 0x5dc39846298c52 0x1dae03987ea8ecf 0x201a3c1c3251465) (w 0xcc403478b926e 0x15bc40247ad8226 0x202e08987b38066 0x206e548849f0cee)) (q (w 0x117a338c2330ce1 0x11a41af882b87a2 0x4bc27c863512a6 0x1ebc3a7880105aa) (w 0xb5427a46358e62 0x44c019863490a3 0x1a5c40d8a9102b2 0x202408980331006))) (q (q (w 0x18d660481130066 0x9520acc1591015 0x202440188291522 0xcc31a819d0f5e) (w 0x1eba34bc1590226 0x2024401825584aa 0x44c54883090452 0x1a5c05b81130066)) (q (w 0x1eb4604863502b2 0x202c3d641599812 0x183400181ba8c6b 0xe0d685ff0936) (w 0x159a0acc6c902b1 0x44a0d6c15905ca 0x151420d449b8ba2 0x126c06984b5125e)))) (q (q (w 0x3174161805b1102 0xb942dc81ad04be 0xb44001405b82b2 0x1cc409782b70572) (w 0x84c1168829033a 0x17d42fc88a30c36 0xd3406a817110be 0x1f8c3a7808307a2)) (q (w 0x18d429c85b9040a 0x17043d787ff03b6 0x44c01985d11006 0x56413c817500b6) (w 0x8a417783068007 0x5c406a837e80b7 0x69c7e30106 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,74962256253167621847236769),(2,36271648783038509220282407),(3,14794586003383372562438),(10,16980516894),(11,2535548817783202240660741470543901),(12,117660630597718),(13,100957333602311148436799560),(17,62871522110311706454532236),(18,14966702233),(21,12282093703),(22,130857051480199),(25,106115153797167),(26,117660227911766),(28,23878388113937700028153887),(32,111225787599529899735777297),(35,106115422748817),(38,91284894117785883143168038),(43,1071953480082833547),(45,139101174235185),(48,9150639005139001606187),(59,963870386016665623),(61,1004403328727646255),(62,133056477839526),(64,9297861653862831333457),(71,1292559484488859662),(73,517249969260297448407461202620828797698114),(74,1121518367435841689),(77,11843057419692470886414),(78,8892271992068801568913),(86,1139543212849234077),(89,42041886293353041827052630464945422550),(90,66498742345056558871937164),(91,12953297041),(95,8634076110285876387978),(98,8855401009271242760281),(103,7859033637662647066764),(105,3189350970356200185633154158207409634695970847),(111,83568722632727),(112,551307616480813550813920455142348834324486),(114,10293733599277256081474),(115,9298239962829606887517),(127,86322065784966),(136,10551974491763392094230),(137,1425454),(138,106389051186294267465375761),(139,34155991763778151293124625),(140,64683287418149527574257753),(141,139102986543292),(142,16644980814),(144,14362239006),(145,53198639705774138227523718),(147,16980222109),(158,12550643851),(166,16980074635),(170,133605160050823),(172,1135043460438958263),(174,1121530462466654360),(175,1071985919098593450),(185,864774697848676383),(188,10470162465),(194,2398328957001978265617),(198,11806208973588706598929),(201,1581089),(202,83569393803297),(203,10551803340134145040398),(205,1080969473349263407),(210,12214526030),(215,23757471843),(216,16711753881),(217,1819509228529057826),(219,1058473470210654343),(220,16980541633),(221,1324087979945549830),(222,1004403334030155911),(226,8781668101465398689926),(228,1621361843598065703),(231,111225787599529900205940815),(236,136355548889143),(239,17780452848009533727295386665674227718),(240,1139547611231625431),(241,2914887322415409610766),(242,9335137991416534663313),(258,76472749413374057581568153),(263,102266795909178),(269,100067437764751),(296,133606435012778),(298,579412158749395354220035964975),(299,1139547611231649980),(300,1139541563380875469),(301,36272091640008663909163026),(306,15906332699),(307,1071959527396614286),(309,11584825526706659303450),(312,212523165492200682788326650029407069528578917757329434),(313,130857655943345),(315,262728395523801326780344127930417987919886),(318,66800826302568819349110920),(319,15772074014),(322,100059182391311),(324,16644980950),(326,100616455241779),(329,12953542832),(332,13577312602188029485073),(333,139100771532939),(335,14966063159),(336,1116998270905163831),(340,136355549462640),(349,1080992561818869838),(367,170157800778040553344717729201773397532706),(369,14508844018487257410519054),(380,11585037196439035723823),(384,20771479611373918284407259527203119136),(397,14794739153262386675778),(403,963872585375948886),(404,16617114724944771795730637837180223498),(405,1468220762355195910),(419,9298122867041077305433),(423,133606300901577),(425,16711819465),(426,127558516924591),(427,132504641470609),(429,134704738697353),(430,128102769434758),(432,279803768576604355822398652430),(434,106113073422369),(435,1486246156249423882),(444,792357796324418850233786949664),(445,138552827887740),(458,133055269535772),(459,133606435258566),(481,103366643605651),(482,16107839632),(483,130307094601894),(490,8966117537701804040339),(495,1121529913046376658),(496,9335137999663945719984),(499,12282364079),(500,1058470172212813978),(501,73148646162828336496263306),(502,1004403334030155942),(503,4427691495237074878498),(506,8117418660733243310228),(507,1062978719642370187),(511,1062978719844131005),(515,819738705199775883),(517,8228225254555254980759),(521,8191327264458348740758),(523,1099011914909302966),(533,136353804386393),(540,33853944816841031007141922),(541,119311441690777),(545,115459056443467),(550,9335174031210750664882),(552,995407130697097386),(557,708174245916458613843268861984),(571,247617025508219547944967749660),(577,139103053611165),(582,1121529913449144499),(583,1121528814340046993),(587,2535581007247682056356713288040480),(589,1117010368285565102),(592,76473708738656327737770163),(595,297140974714950986839901093940),(596,74961592138866218084008086),(603,4612122915974116999197),(607,7084252339176946802719),(612,7627077364375599745621268613234728),(613,1621361843598065704),(617,279803768576604364068803043350),(618,1117024664956977318),(620,139103993299131),(627,106394622792095407274688544),(628,15906463915),(630,130857656139978),(632,616566981956874076480680189984),(633,1071985919098724522),(634,11584825526706189361181),(639,12322861933837510909966),(640,1639378441399517260),(646,14647165200672710262850),(651,2434171432993476226266909538533430),(660,85772108308513),(663,76473745672683469074399384),(667,139101174456480),(673,279807093454708262015361998880),(676,136353804320784),(679,139103187771579),(686,13724918087124272185396),(692,864753254150823951),(693,1053911039865626720),(701,1751966233395904566),(703,1058466872805515403),(704,37783396411922745173442592),(705,1022605575949762050458300932138),(709,16644980823),(710,1445681871819456526),(711,1089950282312065105),(725,1139533313889231026),(730,123616834470152191827386402),(733,14351864145614343323654),(734,132505379938449),(735,14499438098204019736582),(736,14899036256),(737,1747451634491129890),(738,14942159955973048975366),(739,15089733908562725388294),(740,1842027226665910306),(741,3023169),(742,3514655),(743,3547451),(744,1117010368285564975),(746,86441406101644783734988825),(747,3350793),(748,3219725),(749,1418650926796947470),(750,3481873),(751,2535566137458255851763176300560398),(752,3547409),(753,3186967),(755,3449113),(756,3547417),(757,1116958681439920143),(758,3318043),(759,3416349),(760,83572548182049),(761,3121439),(765,297135834677153679077911314456),(766,1950141653927059470),(767,1769969632627982370),(768,136349643104280),(769,2434136767347830231678982132613144),(770,14499591248083033849922),(771,6368958896100940945220406138454056),(772,8228094636420488282251),(773,3186983),(775,12550627462),(776,3350823),(777,3186987),(778,1121518367435989142),(779,153824247165813226898073070772647151149090),(781,3481903),(783,34155991687194967395319822),(784,16242098206),(785,13355929156955920621615),(786,14020646961053199835196),(787,16712081601),(788,1080949682677350433),(790,3383611),(791,10551803339584254976022),(794,1117025761448353966),(795,136355549724784),(796,26296350451642499535708185),(802,3547457),(803,914332989407846546),(804,1139543212782420168),(805,1819520227806462006),(806,132506990485670),(807,16242098272),(808,14942313105852063088706),(809,15052993570294320398402),(810,3318087),(812,3579064710499651502097),(814,3187019),(816,817138957293746668692014956615),(817,3023183),(819,3481935),(820,3514703),(822,2892119),(824,309519165923708230582120095758),(826,842273747645841542),(827,1117024664151318703),(831,3023201),(832,1418702609883955260),(834,133605830877331),(836,1116958680366063631),(841,3383659),(842,3416427),(846,1085498367248244934),(849,11806208973589243494429),(852,16980353224),(853,12550815898),(856,1094478076094898330),(857,10551785325185745502233),(859,15053083660431359901748),(860,14161502355),(861,34156139261156903793066016),(862,12282150951),(863,133605831188693),(864,14508844000472858901004305),(865,3449209),(866,24181431311140196295327758),(867,23879015370781403396653070),(868,1974494),(870,3416445),(871,139104933011676),(872,12953321617),(873,16175055023),(875,94905289007684416478355482),(880,999917328870719511),(889,106114617442461),(897,139104932790485),(913,8855491099955487432747),(928,106115422830731),(942,1139547609688015048),(947,702614320642777113),(949,1089933784066957327),(955,1089974476467519658),(958,8928926761944420720733),(959,136352327458880),(960,20771215915288153484462613428554760226),(961,999917878961037335),(962,999910181373714586),(963,1288112508703596558),(965,623996740063539188493866762271),(966,1135039063197065294),(985,1089977224977653807),(1044,783705507583754289),(1045,1094496770007425226),(1046,12322934001327489499206),(1047,14832836817),(1048,11142049619144025038865),(1049,3383583),(1050,1445673074652561422),(1051,1445673074652561430),(1052,123615100291544634567647238),(1053,1117012018358452376),(1054,19647110820264355939139598),(1055,1117012018828288152),(1056,8892402627796627103889),(1057,1071957328440713386),(1058,3383599),(1059,12986944725439260139551),(1060,2892063),(1061,138555109589116),(1062,119311240405195),(1063,1139532765609935048),(1064,11585118260681968443421),(1065,3547423),(1066,123314123386407213708361757),(1067,100617059221639),(1068,100617059246215),(1069,309519165923712734181814820878),(1070,11806425149669892284448),(1071,14206428078128464511811598),(1072,8855139778499468304443),(1073,12282380311),(1074,1504313881341321230),(1075,16644489303),(1076,16644751542),(1077,11142315338119512449038),(1079,55011437891655852034883615),(1080,1094477525801844870),(1081,102815746990219),(1082,109962371203209),(1087,10551974489564368805902),(1089,19647258443765338347929626),(1090,12550750365),(1091,9298275991627162722397),(1092,68311392898444385069744174),(1093,136904768675993),(1094,1139547611231568050),(1095,19647258394216945615552526),(1096,3121505),(1097,1121530463808848073),(1098,1292586425543950368),(1099,3514721),(1100,2892097),(1101,114857251103395480815124540),(1102,3121473),(1103,990910129078771846),(1104,10537361542),(1105,3416379),(1106,2580767),(1107,1581216),(1108,12953550993),(1109,10551929453568162258958),(1110,133605160050886),(1111,29319845722916825407553568),(1112,1445681871819423758),(1113,138555109851260),(1114,12322825909438941618190),(1115,16644489294),(1116,12214599767),(1117,117660630564928),(1118,14362787870),(1119,3547439),(1121,106114684526737),(1122,102258474082319),(1123,100617260753046),(1124,139103053709512),(1125,16644751456),(1126,14315123807345938333762),(1127,136353804664890),(1128,16644751390),(1129,16643448862),(1130,16644489246),(1131,139104933011672),(1132,103366643761291),(1133,12953542834),(1137,16712081497),(1138,130857453543463),(1140,999917878961684627),(1141,136355683762240),(1142,136352328237120),(1143,16644489312),(1144,133055269830720),(1145,98416693690502),(1146,132504104698031),(1147,16644751438),(1148,8375821726793006899350),(1149,133606502391978),(1150,19647258394225192422604814),(1151,3383631),(1152,136903694803111),(1153,1589814654229069838),(1154,1135044010932404336),(1155,1139547611231748312),(1156,2744607),(1158,1121524414682103894),(1159,12953264273),(1160,29319661219454985995280398),(1161,127556637876399),(1162,100065759387672),(1163,1134992872366907451),(1164,12953550881),(1165,2170465435547780508135207559380998),(1166,131947905556510),(1167,8781492448984833335435),(1168,133603213631638),(1170,1085498366644265136),(1171,3481969),(1172,1914091971019407408),(1173,16710967385),(1174,14965981262),(1175,118209782145162),(1176,1135044011537186983),(1177,37783211921949166198521888),(1178,118211661627592),(1180,1139547609755230361),(1181,136355885326525),(1182,247607957051741242705001398278),(1183,8296213655892576140887563882840074),(1184,11142315338119445266446),(1185,19647258394225192691040270),(1186,1116976274834137143),(1187,46849454574777929994330134),(1189,1071985919098314891),(1190,8892402629995381784720),(1191,963853889651286094),(1192,999920077649698963),(1194,130854568714382),(1195,1103514963975757970),(1196,139102986403949),(1197,136905372827824),(1198,131951059804241),(1200,9298163401634934923350),(1201,109412398870107956040917039),(1202,14020088508102268911676),(1203,133605092835482),(1204,13577366650333239574576),(1205,7084252354570109820987),(1206,999917328870465671),(1207,8191349782456284315798),(1209,1053964373361049804),(1210,7084387452663326171179),(1211,874060931337305936670510252112),(1212,16711876713),(1213,16712106089),(1214,1094477526070542490),(1215,136355548913776),(1216,139104060407869),(1217,12987016787981636993041),(1218,16712007769),(1219,1094496769738989718),(1220,1121529914053034197),(1221,1094498969164882074),(1222,999917328870744214),(1223,15975236178043704958998),(1225,122059885224090),(1226,279803768576604378913216659487),(1228,309504657042854804172140847118),(1229,103366643802269),(1230,1292566082363932698),(1231,309519165813032273038830600224),(1232,11806479192865420607517),(1233,1585388571379499040),(1234,13356005721448725102666),(1235,309519165923789311319203905565),(1236,1121528814340014256),(1237,7708226848519302078217482333413468),(1238,86445058993886516537311264),(1239,106115489833113),(1240,132507124957392),(1242,1292586425275514912),(1243,29319698112917294823981070),(1244,616566981956874076480680198176),(1245,10551803340134145040406),(1247,1071985919098437771),(1249,29319698112943136233275424),(1250,102815746965565),(1251,29319698112917294823981078),(1252,13577312604388730871887),(1254,788210208870621318),(1256,1134992874514653262),(1259,1589788262728417302),(1263,34156139369260889183813712),(1264,1116992773347090489),(1265,1508768004824694864),(1266,139104060407965),(1268,111225344855148633803726895),(1269,10551929453568162258970),(1271,1071984269831356616),(1272,9298280541960531271859),(1273,136905574195416),(1274,1139547611231781084),(1276,118209782268039),(1277,1139547611231781064),(1278,134156727967970),(1279,9298276039463033012434),(1280,1508759207657734176),(1281,29319845686895725909377038),(1282,240188175867049786649616834577),(1283,29319698112943135964528654),(1284,136905573965977),(1285,999914579554689163),(1286,139104530301141),(1287,98416425255046),(1288,133606435135689),(1289,1418702609883824188),(1291,136905372827856),(1292,10551893412126692425745),(1293,96718234826095207838384153),(1296,1441249191900184608),(1298,16712081616),(1299,100616522317962),(1301,1139540462862344379),(1302,999917328870326407),(1303,16309379274),(1304,111230362982079015997546604),(1306,139103993299101),(1307,8781442908838840983698),(1308,297137347420983308888509530152),(1310,85222285721734),(1311,8191327264458147061898),(1313,12282151047),(1314,13577366650333239771216),(1316,4612122915974116933661),(1317,122060556288027),(1318,2028404386283927193453136806371334),(1319,12282175623),(1320,16711876725),(1321,121510599155912),(1322,34155991687204313848217632),(1323,14161469587),(1325,999917328870269063),(1326,9335169527061367455956),(1327,29319845722916825407553565),(1328,16617053865335653605904364094353457167),(1329,11806353092076122865689),(1330,14020088509751939129436),(1331,132506319511753),(1332,1121527164267323593),(1333,1085498367919333575),(1335,13577366650333239771184),(1336,1089954680358510679),(1337,1071959527396614283),(1338,1139544311555875029),(1339,16980123824),(1340,132506923581645),(1343,62871706699349633019265160),(1344,999917328870596743),(1345,118211661086854),(1346,15975704609030874193934),(1348,16175161566),(1349,37783211944482009621430304),(1350,130307027779789),(1351,16712106225),(1352,1925342),(1353,130857051955366),(1354,1139516821147566234),(1355,103366643826845),(1356,999917878961684615),(1357,29319845686869884500394006),(1358,1139543212648243401),(1360,8929224051753341321418),(1362,777500098112332844916797833275),(1365,16174940361),(1366,122060555894859),(1368,73148646162831639058219212),(1369,133603213631654),(1371,14832697501),(1372,262473513392659556898819031050),(1373,8191327264457543041159),(1375,37782916796570231252451357),(1376,1071984269831094446),(1377,1139544862318362829),(1379,1121529913046393045),(1381,8781442908838572474502),(1382,136903762043084),(1383,999917878961954951),(1385,1071984269831381206),(1386,136903761952921),(1388,12953297049),(1389,1094496768799236243),(1390,16712081624),(1392,16711876809),(1393,16980123823),(1394,11806479192865622130720),(1395,9187478466586318659737),(1396,1661881594719895584),(1397,1094496770006950035),(1398,34156139369260888915304480),(1399,11806479192865622065184),(1400,12987052816778589241376),(1401,896368328807712184896575864842),(1402,13355924648406880313355),(1403,9335169527061703000269),(1404,34155991763780352463994912),(1407,626472924403076050965243756749),(1408,139104597016753),(1410,138554908754137),(1411,138555177189608),(1413,34155991763778153507848224),(1415,846779546028163211),(1416,819708462857895969),(1417,16616688747294723640189032772942249990),(1418,1000285777286411089550051131417),(1422,14020088505352482938909),(1424,309519165923712737481087778833),(1425,122105197422657603906060313),(1426,11806479192865420779552),(1427,11806479223652350337056),(1428,114859759342597481028821024),(1429,117269494144196338226946082),(1431,11806208973589042167833),(1432,122105197422654854925770786),(1434,139100771664029),(1435,133605831155925),(1436,8781442908838572466311),(1437,133606435135701),(1438,1085498363825438862),(1439,15200554014284406333471),(1440,130853629116558),(1441,122060556288147),(1442,15906332826),(1445,62871485144761566481203340),(1446,70427603630808318149271692),(1447,1080963972637270070),(1448,79170139185167),(1449,1094498966815457414),(1450,8781496958631842013354),(1452,1139532765609918618),(1453,118479157797546218477649944),(1454,114912589840528),(1455,133605092442262),(1456,6899906535768877908119),(1457,8966135548799832473746),(1458,133605831139506),(1459,8966135551548611543186),(1460,12282355862),(1461,64684099083895969310842941),(1462,1085498367650693291),(1464,10551893420373096783894),(1465,86441406191725022686732313),(1466,118211728736455),(1472,11142189231282564939793),(1473,134706416558269),(1474,999917878962102422),(1475,139100771729562),(1476,599230082293228958457462407307),(1478,1121528814340161702),(1479,1360184397399375886),(1480,100615380688935),(1481,9664061455),(1482,13577312602188029493265),(1483,12886081569),(1485,102265051004955),(1486,1080966175620202523),(1487,12987070831177165439005),(1489,134156727894231),(1490,12322934001327489499150),(1491,864753256096997423),(1493,8781708649255543324826),(1494,105557411618831),(1495,8929021365024385925136),(1496,1071960077957988527),(1497,8781492448984833540251),(1499,824256600088977543),(1500,1071980970490773638),(1501,1094505567106941094),(1502,1094505567107219622),(1503,1139543759182545066),(1504,65289410570967669760229511),(1506,139102516641963),(1507,133053390708902),(1508,139103993348271),(1509,132505715417264),(1511,1053964372689502346),(1512,12986944725439192760337),(1513,129208187142310),(1514,1139547611231781052),(1515,1094492917286953099),(1516,1053911039865626654),(1517,67103352950441142543122578),(1519,16241836062),(1521,1094505567106998442),(1523,118761685827734),(1524,1058467972987986059),(1525,14295900304),(1526,12987016787981905813536),(1527,65289410570967669760229521),(1528,139101174456496),(1532,702630266581557309),(1534,999920077649698973),(1535,118211594109078),(1539,6936818041062713122950),(1540,1818799),(1542,100059182276625),(1543,12987016787981637378080),(1544,8006850813222590808208),(1545,100617059385486),(1549,1134986279256858705),(1550,702640713217220636),(1551,1602473784304346536324238242103311),(1553,8781474434036232470663),(1555,13356005721448725102634),(1558,16616891588724640790009755555990806549),(1559,79172421288017),(1560,12282380463),(1561,16242098231),(1562,139104597115068),(1566,1949911),(1567,139104127246514),(1568,12953542831),(1569,138554908754131),(1570,1089950282312196177),(1571,819684821075894287),(1573,309519165923789313519502458912),(1575,1012654900665982928595003260938),(1576,999920077112828061),(1577,102816283967627),(1579,1085463728873414798),(1581,129758144315562),(1583,133603213631623),(1587,1067475172243120282),(1588,1044953322795352199),(1589,139104932831445),(1591,1071960626908414091),(1594,118209782366355),(1597,7651278878),(1598,122608969900166),(1599,133605092581515),(1600,10551929462364255281166),(1603,16980517057),(1604,139104933011688),(1605,702630267856855070),(1606,1121528813534494894),(1607,1139516821147631786),(1608,963870386016215063),(1609,8633913996085943459883),(1610,963872585039691799),(1611,79167052046361),(1612,133606300901530),(1613,13023757126250176700438),(1614,279803768724178316658479456278),(1615,12322780866295170981919),(1617,52780920479773),(1618,16712081597),(1619,6442835983),(1620,11806425149670160719904),(1621,11806208974138932191257),(1622,23878056036510077672480790),(1626,869298093920878737),(1627,1094478076094898315),(1629,106115489857681),(1630,130307094667439),(1631,1121524412534620214),(1633,117660629778465),(1634,122408351372412926619615298),(1635,11806461196059701379097),(1636,123617277192009961460531234),(1637,102266863665267),(1639,123315045737123898500644930),(1641,1139543212849496240),(1644,111234162421339913628229664),(1646,12953460782),(1648,1139544862049951931),(1649,6125535304633078786466832821059618),(1650,1288112508703596570),(1651,12987485162342346924063),(1652,1139547611231781051),(1653,16644825270),(1656,963823652342865937),(1657,212947450041573385342862573574),(1658,91281795357530870960750639),(1661,10551893420373096783898),(1663,136905372336299),(1664,23878683284360327426474001),(1671,9298239962829606625341)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568945 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5dc0d6c0b70e61 0x18742e680d3192e 0x1f8c041805b10d6 0x1ecc2dc82050e22) (w 0x17043d788070e9e 0x14dc08980330ba2 0x1b2460481590006 0x16e12e8c748007)) (q (w 0xf9a069c1871305 0x28dc5eb41598476 0x23a2102cc7f0446 0x6543a342d181ee) (w 0x15a410b430782e6 0x225c607434d8422 0x14de1d687be86ff 0xb0a2b3c1f118a5))) (q (q (w 0x2eb41b042c38cea 0x191442e43618f7e 0x125458586830b0e 0x172c42e45698462) (w 0x16142c4852d0b0f 0x12fc3a345858462 0x170604187e8897f 0x1c7a2e8c1f3137d)) (q (w 0x12fe25f81910312 0x2d7a34bc48108c1 0x6243ac47ad81ee 0xb0e58782c28f67) (w 0xada16fcb2705bd 0x11cc394480b859a 0x30c2a9481b8f9e 0x8a402b486d8182)))) (q (q (q (w 0x21e612e8b8690ef 0x21ee00681451711 0x2a8243ec36b08bd 0x118a440c321070e) (w 0x22c2460c36b028a 0x2542458c85d0462 0x21f44b948dd87a6 0x237e0ed84e290fb)) (q (w 0x19c203bc0df00ed 0xf3c4b940df80ea 0x80405346718642 0xb6c4b248e18142) (w 0x242e5ba88ac91cf 0x1fd43fb88e70ff9 0x2c843c749238e5e 0x4a415a49378dc6))) (q (q (w 0x2e605c80d09293 0x1b6a068c2a10f21 0x1cc37d42a180e6 0x1c4464b874e92a3) (w 0x6243e345f18be2 0x8524a9c7531002 0x36c41b48e591ca 0x225450c495f9956)) (q (w 0x12ac2a64971875e 0x36c64e45918b22 0x2f643aa49838306 0x15ae2b588029323) (w 0x1cc22ecc5d90d19 0x12fe25f87c31946 0x47a346c2450449 0x2aea4cbc0cd01de))))) (q (q (q (q (w 0x21843e449b381f2 0x26f65fc87ee90c3 0x281244ec89d1951 0x70459c49bf875e) (w 0x1f9c15d84de9383 0x70426249cb8fde 0x20224e7c5210666 0x22744b249d38ad6)) (q (w 0x275606d8b70913b 0x24ba4dfc187137d 0x8e441e49d983e6 0x64440149db80e6) (w 0x1ecc40349dd8e6e 0x279e58887988f67 0x208a4f6c8530d35 0x1e8a4fbc5730aee))) (q (q (w 0x28164fb87a10ade 0x308a3c5c78b0eb1 0x31bc3044a158052 0x88c08946098b6e) (w 0x324403b87428447 0x2876039817080ef 0x30f250fc3ef0a59 0x28a60898a238a42)) (q (w 0x2f7c38c87eb1306 0x9e4619819f100a 0x136c5e988169467 0x84c29584c7036a) (w 0x217404d883c902f 0xc243e54a3b8462 0x20f2520c2290462 0x20c40281890072)))) (q (q (q (w 0x12bc20c80d517be 0x30cc22087eb0b32 0x14843c48a410b6e 0x27dc13c8519103a) (w 0x30ca520c8a70f96 0x28ea523c9f71116 0x28ee04182310072 0x1f2c0cf82990ded)) (q (w 0x2dc42fc89271476 0x131c257841901aa 0x29040ba8bdf148e 0x1464290881d0f12) (w 0x11043f582790b6e 0x1aba14cc9f71866 0x187c2968287131e 0x20c37b8c450466))) (q (q (w 0xeb440244af8fd6 0xa6461e8c32931f 0xbf40a7816c8533 0x1abc140864510a6) (w 0xeb42968af914aa 0x82e0f3820a829f 0x26e41e809b05fd 0x2092520c7830735)) (q (w 0x27cc2b284330f02 0x2b341918493108e 0x14d4655838d073e 0x18ec33c835712b6) (w 0x146426682290456 0x207441e86f71066 0x28ec041818516e2 0x27dc3b787db101e)))))) (q (q (q (q (q (w 0xa7406d87eb1866 0x201414c87190302 0xe345668adc8acb 0x1334122895b0a6a) (w 0x44c2908c3313ee 0x1e0613c8bdf0aca 0x31c0a581670e71 0x17a4655810b0592)) (q (w 0xe3c09486830c8a 0x2b3441789c7092a 0x36c61989f7083a 0xa6438c8181053a) (w 0xdc0648106818f 0x194c2eb85b50b8e 0x1e403f842f0866 0x179c44b887f108e))) (q (q (w 0x18ec31f86431066 0xeb40c0829d01b6 0x10cc32940c9846e 0x2bc49e414b885e) (w 0x42c03c807f04ea 0x1a0c42985e910fe 0x291e06d89c7092a 0xb5c41281270e71)) (q (w 0x291c0a585b51992 0x203c11b80c91956 0x60414e876f0fb6 0x20141d682990e32) (w 0x211a52cc3710fd6 0x131c536c897130a 0x296417f8a550c86 0x1c640c0829d13ee)))) (q (q (q (w 0x1fac40283ad0532 0x6044bc8a5494b3 0x79c3bb4979875a 0x16d416482cb0f6e) (w 0x1dbc064814b1956 0x2b344bc85650226 0xa744028c3314b2 0x27dc3f582990e32)) (q (w 0x32640787db04f2 0x333c27e89770925 0xddc4e44a7b9992 0x19f447f89270036) (w 0x6a1bbc3ad0cf2 0x2fb41ba837d13c6 0x196c34884cb06ee 0x79c5df401b875a))) (q (q (w 0x29ec41282cb0f6e 0xeb42b281131956 0x60411b801b0b6a 0x2b344bc876f0af2) (w 0xa74402881d1866 0x15cc3f582990e32 0x203c3ed827913ee 0xdc057810686ef)) (q (w 0x5b403c807f0b8e 0x18fc41985e710fe 0x6c2eb83770c76 0x15e43b784330192) (w 0x25e411b818101b6 0x20146198a59159a 0x1fac14c8719053a 0x20743ed89f70ae6))))) (q (q (q (q (w 0x1a0c3228caa8037 0x8dc00d8495148e 0xeb452c8acd12f2 0x203c0468781103a) (w 0x30cc4fb876f0fb6 0x1c640c0829d0fd6 0x9e45ef88050532 0x14d40638adc8037)) (q (w 0x20f440e8229099a 0x1bdc2c7807313b6 0x159408985210036 0x27dc14e8181100a) (w 0x9e45ef80db0fd6 0x125200dc2990e32 0x1fac1d780c791c6 0x20cc33c880513ee))) (q (q (w 0x1fac039817f02e2 0x32614c871901b6 0x127c646809d1969 0x256c0fe8ca50a0e) (w 0x32437b824d1082 0x9e44fb8519099a 0x6c3e583c1013b 0x48a064c27917be)) (q (w 0x20c0898baf1382 0x1982083c6f700de 0x1434302865f0cae 0x2fb424a846b0866) (w 0x19e40e7839b0732 0x17e441989270cce 0x28ca1bbc18302e2 0x41a283c19d0efa)))) (q (q (q (w 0x20c08985070a42 0xdc41c7880506ee 0xd4c2cc84c70192 0x15e43ed880f073e) (w 0xa6438c80db0fd6 0x1bdc5ef809d103a 0x6c3e5827913ee 0x2ebc18440c9904a)) (q (w 0x20c1bbc113020f 0x2d342cc438f8f96 0x41e08387ca8acb 0x1ce440284731305) (w 0x1c643f5856500ce 0x27dc04e881d0532 0x44a2b2c247104a 0x1f2c37b8565020e))) (q (q (w 0x41c2838804820f 0x27440e88250192 0x9e45ef801b0f96 0x4419540c98dee) (w 0x2d0c30280fb0cae 0xc941af84330832 0x19e41cd8399092a 0x2dc42fc88330cce)) (q (w 0x122460487890106 0x11a4238846d075a 0x67451988050e72 0x30cc3ed880f02ea) (w 0x1c6406d87eb0af2 0x1f2c04e881d0532 0x41e13c8bdf0036 0x132c4e484db0a01))))))) (q (q (q (q (q (q (w 0xddc656885f045a 0x1a7c32b832b0042 0x10cc32886050d1e 0x2fb424a8375085e) (w 0x199c33c839b0732 0x60c2fc8833124e 0x263c1c7880510fe 0x203c064859b020e)) (q (w 0x1fac2bc85730fb6 0x207414c871901b6 0x2f7c00d87cb013a 0x28a2010c6f704f2) (w 0x1254341885316e2 0x10744028183075a 0x36c3f58c330042 0x27440e82990e32))) (q (q (w 0x9e45ef801b0f96 0x3265118c328043 0x8cc25788171959 0xe6419280c90f12) (w 0x249c30d86670736 0xec40bf81710bf2 0x2074010808d00e6 0x1fac00d87cb013a)) (q (w 0x1c6413c8bdf01b6 0x14c091401b8532 0xf9c08940218452 0x23204ec229011b) (w 0x272064c2290466 0x17ea04ec2fd1952 0xbf417f81c704de 0x20cc30d863b042a)))) (q (q (q (w 0x632083c2310bf2 0x5c20bfc12f106a 0x20cc47f82999482 0xe3e04187ea86ef) (w 0x1e8401982310f95 0x215a238c8050036 0x75451c44af81f2 0x14b404c849306fa)) (q (w 0x249c2ee86790a56 0x61c0b885f91066 0x1bdc064876b0776 0x207440287db101e) (w 0x32600d87a115ba 0x283c5dc81f3093d 0x304c5b4828f01e2 0x20c0898521037e))) (q (q (w 0x75600d87a10fd6 0x5f43e58ad90e71 0xc221ddc8050312 0x141e0cf803319ba) (w 0x6c3d0823d07cd 0x159408387888acb 0x20743b7880f02e2 0x141c3e583bb15ba)) (q (w 0x41e00d87a1100a 0x324083806f03a9 0x108c2b88757083a 0x1004402841f084e) (w 0x3262c58a7107f6 0x1a94249837d0a55 0x3aa083c3b30cf2 0x8540b7801d0162))))) (q (q (q (q (w 0x21141c781d582e2 0x178c18d81071066 0x40421b866f0ce6 0x62406487db101e) (w 0x6c3d080330f96 0xc6e2be88050eae 0x2c8a1bec38f0ead 0x41c42e86510546)) (q (w 0x1dbc3ed880f0c76 0x6c3d080330f96 0xecc4944107900a 0x1a2c46686410392) (w 0x40c02785bb05fe 0x5bc10980d701b2 0x21141be8171042a 0xc6c38c81071066))) (q (q (w 0x1dbc3ed880f0afa 0x1e8401987cb0312 0x40e40287570036 0x1614083c3ad0fd5) (w 0x1f2c0c481031046 0x1d5c00d87a10066 0xdcc0724103900a 0x20c1ce81d506ee)) (q (w 0x211447f83250fd6 0x9431d84191066 0x162438c82ff01ea 0x1f6c4078823086a) (w 0x83406487f9083a 0x1e8401987cb0312 0x39640287570036 0x3920eac0830735)))) (q (q (q (w 0x396081881d11c6 0x40e17380670415 0x201401981590225 0x82e00d87a10f96) (w 0x125218dc4890da5 0x177433c8099020a 0x17e4419823913b6 0x5c437b858f0fd6)) (q (w 0x82c402806f010a 0x5145b0821c820b 0x11a44b2421d83e2 0xdf64848ba486e7) (w 0xece00d83e70f41 0x283c1ddc1f71429 0x1e8429081bf051e 0x2cfa1d9c3b30036))) (q (q (w 0x2140b8858f1066 0x127c0f98c1300de 0x32429081bf1772 0x62400d87a10ff2) (w 0x24402820b0eae 0x2b742068912886f 0x7c41344507899a 0x141c40e81051826)) (q (w 0x1d5c0c481bf051e 0x1c6400688050416 0x3541d9843701ea 0x1252082c01b0f42) (w 0x4145b441f18b1e 0x1052082c01b0f42 0x8240b343b38912 0x10de06b85c68413)))))) (q (q (q (q (q (w 0x20f2283c51b1679 0x1d5c18387190556 0x20145b480d501ea 0x208c144820b05ea) (w 0x87c1148c1300de 0x1e8408281bf0a42 0xc1c41e45658036 0x1e8406a80f50eae)) (q (w 0x82c17a88050036 0x6c5b487a08b13 0x175e0c487568b17 0x1fac03982450ded) (w 0x8a4155883d0cee 0x1d5c38c8307093e 0x24bc07a81f300ae 0x6fc2b2858b01aa))) (q (q (w 0x41414488230a42 0xbd4402801b0f42 0x23c0b841058416 0x4141c78788811f) (w 0x175c40241f38eae 0x326c24a45658416 0x201429a839f0fd6 0x159406a81050f12)) (q (w 0x1464266824b0eae 0x14d63fc80c90512 0x1d5c06484d30fd5 0x4143c480d50aca) (w 0x71c108458b900a 0x14d42c5881c8423 0x10bc07245358ff2 0x4143c488050866)))) (q (q (q (w 0x145e21785168b17 0x124c1ba84350866 0x145a219c399092a 0x9d45984517886a) (w 0xaac66385890216 0x1e24105876f0c96 0x18ec2fb85e7020a 0x10cc1d383a10a2e)) (q (w 0x17e433388330cf2 0x7cc3ab80d502e2 0x3d438c87eb0aca 0x201429a83fb0f42) (w 0x162640787db0036 0x122434b840915b9 0x42c09f82ab1046 0x11b41f288250e72))) (q (q (w 0x12442c48651198a 0xe9c1d0881d0a2e 0x203c3f58433075a 0xfec10588050fb6) (w 0x14d407a8719125e 0x17dc2f3801b0f42 0x20cc33c85f90cce 0x159406a81f302e2)) (q (w 0x162c0f841f38eae 0x6c3d080f50e32 0x19e4105822f100a 0x1bdc03881711066) (w 0x354082878903e6 0x7c21f2c7570aca 0x20141f287f90192 0x1c40b888330cf2))))) (q (q (q (q (w 0x1d5c0f986f70aca 0x7c6082878901aa 0x13c00e81c71279 0x5bc10a82130162) (w 0x9bc42988bf02e2 0xbfc17e838f038f 0x82c3b787db101e 0x1a0c32281050f12)) (q (w 0xda0f9c805092a 0xbec13a810f067e 0x2cac2f280eb0546 0x1442dd80070ba6) (w 0x5bc0588c81003e 0x20c5b881d50732 0x7cc117822b0fd6 0x191442985e911fe))) (q (q (w 0x203c24a86830cf2 0x201400d876f0fb6 0x1e08287890416 0xb140eb86bd042d) (w 0x6c3d082cb0f6e 0x4a4105808303e2 0xb240828789117e 0x3ae0dd8216806f)) (q (w 0x22fc04185c5009e 0x182c4298b710162 0xac416287b6821f 0x43c00e821703ae) (w 0xb2401b8b311656 0x1dbc3ed880f05f6 0x82c11580830036 0x214c5b888bf0252)))) (q (q (q (w 0xde3f581050f12 0x1922087cccf0b01 0x43c412853306ae 0x20143ed880f0a32) (w 0x364070410f8416 0x18ac1ed810f055a 0x2cc42e485ff0ca2 0x1e843b787db101e)) (q (w 0x8ac11481f10036 0xbdc05881050f12 0x14644d440e18416 0x3841528823021f) (w 0x22fc4298b71006e 0x20c2c7839f0416 0xe841d381050f12 0x8a440280070fd6))) (q (q (w 0x386114810e806f 0x146416f8cd31049 0x1a0c24880e11046 0x1dbc3ed880f006e) (w 0xe7c08287890416 0x201400387eb074e 0x8a466940378452 0x13220f9c51901c3)) (q (w 0x172434782a50ab2 0x7cc4128ccf198a 0x1dbc3ed880f1046 0x1e241158523100a) (w 0x1244087820b020a 0x190c361889703e7 0xe9c1cf80370c7e 0x8a440280070fd6)))))))) (q (q (q (q (q (q (q (w 0x1b0c33c81f2806f 0xdc0b785f71066 0x1e24041839f0452 0x1c3f583a7020a) (w 0x13c2e34037900a 0x85410980b1003a 0x20cc4228b7102de 0x94364401d8106)) (q (w 0x7ce66482a70e32 0x7431d82ff05fa 0x203c2888825199e 0x1e24105876f0fb6) (w 0x1c3f583a7020a 0x7ca152c037100a 0xbf4082876f101e 0x2094667820b05fe))) (q (q (w 0x203c17e82c90b66 0x11a410588050fb6 0x209450b8a5c83e7 0x743298ccf07b6) (w 0x11a415281f30c76 0xe7c3b787db101e 0xe841d381050f12 0xdc40280070fd6)) (q (w 0x19140e382fe800f 0x1c24888af0d06 0x203c3f58083006e 0x82c402876f0fb6) (w 0x1e3ab81050f12 0x208c218842d01c9 0x4143c4880515ba 0x144c49a4037883a)))) (q (q (q (w 0x146429981f1082a 0x1c640128419065a 0x8a40878823086a 0x7c40828805006e) (w 0x1c06487f9083a 0xbf40e3866a806f 0xc9431d81d505fe 0x1c64012841906ee)) (q (w 0x1dbc3ed880f0b16 0x1fe420e81f10416 0x4143c480830192 0xf2c20a40e58eae) (w 0x1fe420e848903e2 0x8bc37b85bd0192 0x1c3f5839f01ca 0xdc10581050f12))) (q (q (w 0x76c5778500800f 0x3262c28568806f 0x13e4412852f0b5d 0x1e2423882af009a) (w 0x1edc35e84f7020a 0xfec1568101006e 0x184c2bd86a10c56 0x17242ff8337062e)) (q (w 0xb246718a1f0b86 0xbf4295826f03a6 0x191445f892705fe 0x125426386830cfa) (w 0x1e843b7880f1616 0x7c410588050036 0x1e24003881d08e2 0xfba00dc823020a))))) (q (q (q (q (w 0x844671403783a6 0x2014083801a809b 0x15a200dc007103a 0x82c402801b020e) (w 0x4143c48007103a 0x20141d680e48037 0x1e24003881d08e2 0x1e3f5801b020a)) (q (w 0x191417f81c705f9 0x42c057816c8037 0x175c00340af81ae 0x1b1a003c8050416) (w 0xeb450340e58106 0x41e16d8ca8820b 0x20c20e3c45309d9 0x50c05f41f18466))) (q (q (w 0x7ce1648372817f 0x1f0a105c1bf0989 0x94205407b80f6 0x8be0ff83e08423) (w 0xa9611f8b6d0a0d 0x25ca068c9e101a1 0x1b1a156c50f0a06 0x117c5ac835f0252)) (q (w 0xc1c0c087c28563 0x146c11f8bb08597 0xbde0c0895e85bf 0x12f218bc23114a9) (w 0x14aa19fc9ef0696 0x16dc5f143738472 0x16dc0f4815e86ef 0x1bf406e8a1c82bf)))) (q (q (q (w 0x1cbc0be87f0871f 0x5d402383270e9a 0x33c43f840479986 0x47a023c0470dda) (w 0x2a4053815b0052 0x15e43ce40a78076 0x33a43fe415b8fea 0x26a193c4f709f2)) (q (w 0x1f8401cc0830072 0x26e3a68797008e 0xf6e3fa849d07d1 0x2b4c094854716d5) (w 0x16642c9816d06f6 0xbfc17e82811912 0x1a0c263864510a6 0x11c3f08bed15f2))) (q (q (w 0x26c089852110d2 0x1fc43a687971866 0xbf416482de87c3 0xe7c11f810e87cb) (w 0xf921f4c0470926 0x1fdc1f486830c8a 0x21a4023803507c2 0xf863f8809b0226)) (q (w 0x286403782670dd9 0x1484023803502de 0x2d144ad43e98e9a 0x20cc1f48129047e) (w 0x1f8402383e50c76 0xd404d811310d2 0xfa653686ac87cb 0x25844b4814107b5)))))) (q (q (q (q (q (w 0x14ac27b89f506f6 0x21a43f083ad08d2 0x1e5c61980351812 0xb244cd872e87b7) (w 0x191426382fd029e 0xeb41ed86af07d2 0xf843f083e50fee 0x21a402387f10e9a)) (q (w 0x1e5c01a809b0226 0xb8411d8b548137 0x2ba4295414f83ce 0xf6e0238327075a) (w 0x256c03b8265138d 0x28941248025073e 0xd443480470d92 0x9941ed87f684cb))) (q (q (w 0x30cc43487e10fe2 0x26c3e080350f2e 0x1f0401a8c41083a 0x1d3443485990136) (w 0x11c67d874c84cb 0x4a467a82c487b7 0xb84620811307b6 0x1abc45f88530fc2)) (q (w 0x131c48683270a4e 0x1e5c619886904ca 0x99604d87c1006a 0x13440f683770645) (w 0x310428e8a911582 0x158401a809b0f82 0x9943fa849d13fa 0x26e43487971866)))) (q (q (q (w 0x3c43881430d55 0x1bb44e08267010a 0x148404d82290472 0x1e5c6198c410f82) (w 0x329416f4265806a 0xb7c13287f685bf 0x3272132c03510d2 0x1f0216fc7e112c2)) (q (w 0x8a401a82310526 0xc9e13281130136 0x32940fe848d0581 0x1fdc4868c8d12b6) (w 0x1e5c6198869064e 0x99404d8229006a 0x235c56a815c806b 0x2174041858c8137))) (q (q (w 0x11cc49142658462 0x102160c72f0ffa 0x108c32940418472 0x9d449e4327883e) (w 0x2bc08581cd0026 0x4e0b8810d05fe 0x43622f864708c1 0x304a0e6c17b0d45)) (q (w 0xbea13ac521005a 0x20dc17d40138026 0xf6e0c4880286ef 0x1fda1f0c1bf1565) (w 0x229442843e58aea 0x214409785da87d3 0xc3c26e87d68817 0x172c4f4442d861a))))) (q (q (q (q (w 0x10ce1c18a7e8863 0x340a186b9179d 0x10c62188ca8886b 0x20f2238c19917dd) (w 0x1192246c29d01b6 0x7fc60344bd80b2 0x132602a802907ce 0x6f2280ca1d0fc5)) (q (w 0x6f62db86750776 0xa2c12f835900f9 0x141e57086750062 0xc1c38882cb0e9d) (w 0x5d42f886d10597 0x136635484d8860f 0x143e419816d0c41 0x2432289c5750fe1))) (q (q (w 0x1c310857505be 0x44c26c88850c9e 0x131403e849f03da 0x16dc0de8507060e) (w 0x3c414580d504be 0x6f633a803101f2 0x1c47885750581 0x4a40a0850f0d96)) (q (w 0x354019851d07d6 0x97c12e85b9060e 0x6f433a80f101f2 0x1b620f6c1bd0d92) (w 0x13942d642c1884e 0xb7e230846312ae 0xf6416284eb08cd 0xb7c635815d0b52)))) (q (q (q (w 0x169422b8c5a85bf 0x2cc2d8430782ba 0xaf415f83070b66 0x22042d940b385be) (w 0xfac35482bd0eba 0x2cc24f84c109a2 0x97412f85b903da 0xc407c80f10516)) (q (w 0x25a2059c675037a 0x15d400340f18462 0x97c059864e83db 0x3022059c67501f2) (w 0x2ce0598113037a 0x2e320dec1fb0145 0x2b5407e41fb8a32 0x31440142bf959a))) (q (q (w 0xb7e26480b2818b 0xb0c16f81ff0439 0x44c0598009028a 0x9424480fc843b) (w 0xb7e2048a0a8587 0xc1e05981eb11b1 0xf663e48d0f05f9 0x21ea1f5cba70fd1)) (q (w 0xd641c2821105be 0x16542c982bf07e2 0x310a108c0091706 0x118415f85950536) (w 0x84400482c31182 0x8741068307057a 0x2ce12f825d0166 0x8465b88909193d))))))) (q (q (q (q (q (q (w 0x8764ae8c2f1005 0x1fdc3fa823114dd 0x252c5d542bd8ffa 0x182215fc5b703ea) (w 0x2cc14a42c3837e 0xaf42e5810685bf 0x131c1ca890d0ffa 0x44c03d848903da)) (q (w 0x1d0412f8b07097e 0x97c58384ad057e 0x27c4161813d03d6 0x127c2db8bb8827b) (w 0xfda15ec0090912 0xaf40f58145168a 0x2c1a09ec25f027a 0x289c14a41eb895a))) (q (q (w 0x18d412e80b3027a 0x236c2a78c4104be 0xafe4248b9e857b 0xb0e06283ad129d) (w 0x1eec39e81970eb5 0xe7c299891c860f 0x122446543958b6e 0x18e40d686ee87ef)) (q (w 0x12243a787f103e2 0x76c17c86310c36 0x21920d6c0250e22 0xc0c2fc82730cce) (w 0x30bc2f882ed0a02 0x16dc45381a10dde 0x44c3f180831006 0x1d3c24487f101ba)))) (q (q (q (w 0x7c60ac80250e22 0x1cc4177840b1011 0x7c412380b70606 0x1f8c3f8808301ba) (w 0x1c4408984890e9e 0xaf43d78159004a 0x200c3d781ad1002 0x6b615e81590226)) (q (w 0x1f8c3f882771001 0x1d3c038848903e2 0xc0c0ba82470dde 0x1ebc08982c9060a) (w 0x5640128711057a 0x20a42f886c080e3 0x23ec0f541f18dde 0x228c36b880107fe))) (q (q (w 0x4bc4dd88090bea 0x5d417781f9040e 0x2dc18483030e62 0x9408981f1048e) (w 0x56440182bd0f5e 0xa4406a828f036a 0x1d3c03881ad049e 0x56408980330c4e)) (q (w 0x44c01983f700e3 0x39408941ad82b2 0x123c2b08a8e81cb 0xec41cd41eb8a32) (w 0x81e1a1803683e3 0x14845dc802d1681 0x2494224402d837e 0x14645478add07e6))))) (q (q (q (q (w 0xce419e852484e7 0xce62af8b0084ef 0x1f8a1a1c3e91375 0x22a21f4c1130066) (w 0x5641f443f385de 0xb7e16f828e87d3 0x183a1e1c3c3001d 0xffe12f86ab18be)) (q (w 0x123e29081c11525 0x26ca264c14310f1 0x23e226cc323159a 0x12a2272cb6507a2) (w 0xf3c2a844eb8912 0x30c401245018ac6 0x143e1758a968a0f 0xb4228bc51f0ba1))) (q (q (w 0x122441542d18912 0x14962af854c8a3f 0x2372297c51d1779 0x5dc2ea45358912) (w 0x153e23e8af682ef 0xf0a2acc5211381 0x3405f43c3996e 0x6060c0848c817f)) (q (w 0x25c222dc62908b5 0x6ac55c448d830e 0x5ee0bd817e8acb 0x812053c199014d) (w 0x11040aa417f801a 0x15a60418112840b 0x10421bec37d02e1 0x20c3a7457b8a8a)))) (q (q (q (w 0x12240ac849a8b03 0x2d4408940038006 0x126e1f48ae307e6 0xc0a2c2c9510eb5) (w 0xb7c1778bc70672 0x20a45c045898006 0x11f4566458b8dde 0x131c3f885990b66)) (q (w 0x30bc24d861f03da 0xfcc1018339036a 0xcc401858905de 0x8a40018ae30226) (w 0x2dc37742ef94ee 0x1c4548880101be 0x1d3c041840b0e62 0xa5412787af01aa))) (q (q (w 0xc1f4828f05be 0x44c01988091006 0x106c32740df85de 0x98458380710966) (w 0xbbc08980330516 0x2a42038c00314ae 0x76c40081ad835a 0x217c11482930f5e)) (q (w 0x1d3c0418193195a 0x3c038829101aa 0xcc06f81b50386 0x1c60ac83e90226) (w 0xeb4147c4f9157d 0x37e0ac80de8673 0x166419283971609 0x19a4263839b0b26)))))) (q (q (q (q (q (w 0x162c03a861d0c3e 0x20a43778c2f04aa 0x200c1f481b50006 0x6fc08980331012) (w 0x96a0acc2ef01be 0x167c09884750a7e 0x1b5c17c896312ca 0xb5445186950d9a)) (q (w 0x18642c082168263 0x15ac40081db0262 0x56405b8731035a 0xc2be82790f5e) (w 0x202440183e9036a 0x37c0df81130066 0xaf4498403385de 0xa4c0ff8cb705de))) (q (q (w 0xcc038800301be 0xc1818ca50067 0xc12480328007 0xce2b085908007) (w 0x1c629487670e21 0x16ca06fc3f502c5 0x21aa098c2e9187e 0x16dc1524159908a)) (q (w 0x9562db8b40835b 0x96e005800d0111 0x1f32149c0250be1 0x99440142a58f66) (w 0xb8a132c74f0fc6 0xa4a15ecb930336 0xa4e0ba80b70de6 0xbda140c28115c9)))) (q (q (q (w 0x8e436e42ef859e 0x10ec4cb43038eaa 0xfa62e08754872f 0x1eea177c2ef0f85) (w 0xfce48b872705b6 0x14b429383ad0f19 0x16cc0fc8c5a87eb 0x11f4205c3690a12)) (q (w 0x6400180348937 0x71e0e3854c8033 0x1ed2284c5370f91 0x19146544537875a) (w 0xe9c667453f8d06 0x9c22c0c491092a 0x14a43a742718682 0x1cb416687be8683))) (q (q (w 0x1bc04182228b13 0xb3404e42238b6e 0xdce1d883728b17 0x621d8c2310a55) (w 0x16360f6828905be 0xbec24982710921 0x17bc31d867905fa 0x9c616685f51066)) (q (w 0x5b42c7c0d516d1 0x164639d87b9025e 0x1e8c4f584890031 0x1cec3dc812f0b22) (w 0x16442f581128b23 0x164639d87b9032e 0xe364ad838d021d 0x1d3c3e1817b0f5d))))) (q (q (q (q (w 0x127443645938e62 0x16a644c809c8b4b 0x2eea2d7ca13056d 0xf4452d45c18a3a) (w 0x24fc19345cb8912 0x26e2af809a8ba3 0x174e59d8a110645 0x6f22eac0730f7d)) (q (w 0xf6c3aa41bd83ee 0x175e1188b0a87b7 0x13522edc5790e49 0x226460744d58382) (w 0x72410a45dd90ba 0x299a0e4c2330a5a 0x26c4191834b0af6 0x26244f985190912))) (q (q (w 0x15ee266838d159a 0x15e42f1cc3d0069 0x4322f2c51904f2 0x10422f5c3d10912) (w 0x122456683230066 0x82e290820a8067 0x85a2fdc6631729 0x228c30d82b91722)) (q (w 0x18260b785f50bf2 0x3142309cb2f1499 0x11a450146218902 0x189e233846106be) (w 0xd7c33c89a308bd 0x4a40b786c51066 0x146c34646298c4e 0x2894266833e8a37)))) (q (q (q (w 0x10de21b814a8c57 0x244a104c3f90411 0x23aa19ac559066a 0xc0df825f05be) (w 0x15451e43f99862 0x18d611e80888c63 0xf9c0fb820311f5 0x8f412d82688c73)) (q (w 0xfe431c8c311826 0xc3bc83e703ee 0x1de410c83e684d3 0x7dc11242198006) (w 0x1de429081bf0432 0xc47542198006 0x6fc07b8bb887f3 0x17ec0f846398a42))) (q (q (w 0x3c04287bf0dce 0xfe42be88890c72 0xc941aa84c704f2 0x9a424f82750416) (w 0x87c1148c1300de 0x1de429081bf0432 0xc3bc8b690006 0x87e11f83e68433)) (q (w 0x1f02134c0030ef2 0x259c0f880d307fa 0x17e441986670cf2 0x1643e18b97143a) (w 0xac00780d50c62 0x96c13487c916d2 0x8643bc87bf0e8e 0x304a015c0030dce))))))))) (q (q (q (q (q (q (q (q (w 0xac069c22503ee 0xc3bc8521037e 0xc2ea87468057 0xae001802b0dce) (w 0xac001823d0ef1 0xae001877907ce 0x75c23181f30589 0x13e44d284df06be)) (q (w 0x1cc5208a1c83e3 0x8662e0800683e7 0x242a0cac1950e21 0x89623f847b159a) (w 0x1c22134cb65000d 0x1c2417681951232 0x9d63888529032a 0x1be21fccc470dc5))) (q (q (w 0x7b401a447b8d12 0x61c40341ed8006 0x21a20c3c7590df2 0xc5f8820317aa) (w 0x1f420f6c1ed05ca 0x154c0034203993e 0x14a62448a8889bf 0x22ec03dc07b0055)) (q (w 0x1c222e0c4890aa7 0x941b24195832a 0xc221b2c0250596 0x279a2eac1750476) (w 0x17542a980470af2 0x2e5a2a9c48906ca 0x17542a983e7047a 0x904184436586ca)))) (q (q (q (w 0x154e2db88428483 0x2d610081ff0169 0x8061d788951439 0x1a141c2830571) (w 0xc47745d591f6 0xf461e880068bf7 0x1a2a6c54d000d 0x127400345518aa2)) (q (w 0x18c64388006893b 0x1a24fc539093d 0x152c00345478a8e 0x15162a280068a97) (w 0x1a2afc55f000d 0xf3400345638ac6 0xf3e1e78006879b 0x1a1ebc3d7000d))) (q (q (w 0x1584003425f84be 0x98e13180068ac3 0x23c2130c261000d 0x14e447546398a72) (w 0x191e4b380068c7f 0x1a324c98b000d 0x27d4003464b93fe 0x194e53a80068c9f)) (q (w 0x1a32dc6bf000d 0x2b1c0034661941a 0x19be45680068cc7 0x1a339c5391561) (w 0x2a9400341e183c2 0xf561ea80068d13 0x1a345cadb000d 0x2bac0034691966e))))) (q (q (q (q (w 0x1a865b380068d3f 0x1a351cb53000d 0x2e8c003415582aa 0x1ae662f80068d5b) (w 0x1a35ecbd5000d 0x2d8c00346bf9912 0x1b0e63f80068d83 0x1a362c9fb000d)) (q (w 0x2d7c00346d19932 0xd3e1a780068daf 0x1a12bc257000d 0x94400346f391ae) (w 0x1136226800684a3 0xa2237bc88d000d 0x105c00342898a72 0x1c665178006882f))) (q (q (w 0x1a08ec5390239 0x1a1400347399242 0x153e29c854e8d0b 0x1a0bfc17f000d) (w 0x21b4003473d8f5a 0x1d5e29c8a048e83 0x1a338c671000d 0x242c003451f8a3e)) (q (w 0x1f629c807c8ecf 0x1dda3b5c97d000d 0x1494003476f8a72 0x1dde48380068a4b) (w 0x1a1f0c3e1000d 0x1ac4003452f8a5e 0xffe1ff80068d63 0x1a0f5c1eb000d)))) (q (q (q (w 0x139400343c38786 0x816102800689cb 0x2efa280c501000d 0xf7c00347798a72) (w 0x14e629c858c87bf 0x1a2c6c6cf000d 0x17ac00341c7838e 0x26e04d80068bd7)) (q (w 0x1a2d2c5a5000d 0xcc00345d38ba6 0x1b3e4c380068067 0x1a2bdc57b000d) (w 0x89400345cb8b96 0x89643087b4800f 0x23d23bec4b10b31 0xf445e74781994a))) (q (q (w 0x14ac10385268f13 0xede1db8616840f 0x1e4430bc5551461 0x25944738a650592) (w 0x1e7c548879d09f2 0x20bc3d28489142e 0x19f44938acd0722 0x62c248867b0d9a)) (q (w 0x11a439284410e0a 0x2b3423e8799083a 0x79c3bc43918eae 0x156429a800e8ef3) (w 0x8a411c86e3123e 0x14843bc87a51492 0x1e641c88725083a 0xb6c23989b88ef3)))))) (q (q (q (q (q (w 0x1de418d879e8f2f 0xc6c62087908637 0xba408d8acc8637 0x1e861c6879e8ef3) (w 0x29921c8c3910ef1 0x2a443ce84f90c2e 0x44c08387910912 0xe3412487908c2f)) (q (w 0x1e94566879f0f2e 0x1c143cc818b0722 0x1e423bcc7250882 0x1de4083861705c2) (w 0x19ec32289270d9a 0x11cc5cf86830cfa 0x1e640c583910f4a 0x1c9420e84410e0a))) (q (q (w 0x41e3ab831b0226 0xb863ab849f1919 0x190c44b8c0f0f29 0x644170879f1952) (w 0x1e3c39282cd083a 0xb863cc8113020e 0x297c11482310f41 0x1e643ab840b08d2)) (q (w 0xb3420e811305c2 0x1e94083878f0e4a 0x2b343ab42e19446 0x259409985648637) (w 0x1b3415982b50462 0x155c29e879f0b9e 0x72c3cb86830cf6 0x29243ab8b9f1516)))) (q (q (q (w 0x1e6c0c88473096e 0x1e3c39282cd083a 0x1e6418d82e1020e 0xb8618e883a8267) (w 0x160c31182c912b1 0x319c2d9431b8d26 0xacc15c82c90252 0x19e42e7831b0a82)) (q (w 0x324c3ca8c0f0d06 0x10743548c090226 0xae6244879d0f1e 0xae43d282d5134d) (w 0x62c083878f083a 0x10f456687250f32 0x323215cc79d0eae 0x1e7a121c38d0486))) (q (q (w 0x2b3424f82430572 0x4ce09987910eae 0x4cc3ab849b1599 0x14f442887428267) (w 0x11cc3418a8b0b9e 0x4cc3d282d5173e 0x1e3c392841d0316 0x1d5a083c799020e)) (q (w 0x41e08387050882 0x41c099c5750069 0x62e21389b4820f 0x5f43cc424396e6) (w 0x1b8a15cc7250e86 0x279c3c8431b981a 0x32ea15cc2b905da 0xae44f3879102ea))))) (q (q (q (q (w 0x93c2a842b98636 0x1e4406880128637 0x1e440688ae48723 0x23fc0f940d18572) (w 0x1b342cf41f39066 0x1af224dc63d0817 0x8be288858d045e 0x1a72288c4890821)) (q (w 0x13443bb461794d6 0x11f42e987668d3b 0x2f436b477788f2 0x1a843a0c2690e82) (w 0x1b8c12580a28d43 0x1de61d683af0f3e 0x1494225834f0981 0x3cc017866f0d22))) (q (q (w 0x1a8423081450d46 0x14961e884890836 0x14943d289d7173d 0x118439281290e86) (w 0x106c06a82b917fa 0x1e6420e83d10912 0x1d9a292c6a10cde 0xf442448993159a)) (q (w 0x28c12381a28f2f 0x106c01383f90142 0x5b40b780d500de 0x19e441987430572) (w 0x554102841d0922 0x121c351838b0726 0x1e5c0948141028a 0xf4424482b90c96)))) (q (q (q (w 0x28e32d84690d42 0x1a0c4b7885319c9 0x1e64051849108fa 0x1a8c3a18155083a) (w 0xf4424482b9028a 0x1302051c4690d42 0x1b44244896d0062 0x11421c9c3d10dae)) (q (w 0x24ec1c9800f0d86 0x98c35686470f2e 0xe4e32d86a104d2 0x28e1c981290145) (w 0x1e641c487791385 0x1a4442683230f2a 0x5541978027083a 0x51419286a30b96))) (q (q (w 0x147c230852506be 0x122415c86a10146 0x12744b940a387a2 0xe262448a2c865f) (w 0x25b410c439387a2 0x12241e883930062 0x285c607879e8063 0xcbc54682e10f2a)) (q (w 0x1e6433c89c7073e 0x3cc3a1816d1066 0x55420e839301aa 0x118409480a30572) (w 0x1dd210cc48907a2 0x12d403782851682 0xc943ca84e50d8e 0x2ec06087430836))))))) (q (q (q (q (q (q (w 0x4a402e8219001e 0xae428f846106be 0x17605183d10912 0x2a2c15a85550635) (w 0x1e9415c878f05aa 0x2a6c19986e08433 0x1a2c0a2800f0e86 0x1c9432381290432)) (q (w 0x122455b86a914a6 0x173c1d6846907a2 0x1743cc8c0f0d06 0xc6e15c841d0f2a) (w 0x25b463484d30ee9 0xae40a2800f0e86 0xcbc2038788865f 0x5242438777017e))) (q (q (w 0x10743ca879907e2 0x25bc06a843f069e 0x122402e831b063a 0x174c3ce432f87a2) (w 0x1e94323835f134a 0xcbc39284810282 0x19e434980a30932 0x10743ca8799181e)) (q (w 0xc6c02e831d0572 0x269424e879c865f 0xd3e3cf84990f4a 0x1204392862f0e85) (w 0x1a0c42980a3069e 0x1e6460786790d26 0x1c1415c841d0f2a 0xc744b780d5087e)))) (q (q (q (w 0xf44244805d0636 0xcbe3cf832f0f1e 0x191c0948a9b0e85 0x25bc06a832f06be) (w 0x1e7c1d6831b063a 0x11a41e884890572 0xc6e3ca805d0f32 0x11fc23e82190e49)) (q (w 0x1d0c0b680d512de 0x214c1e884890252 0x1e6424886830b9e 0x174234841d0572) (w 0x210406887a48433 0x26fc39286e30902 0x1d0c23482b91376 0x3541af8acd0876))) (q (q (w 0x1b4436b86471326 0xf44244878f0432 0x1a0c4298645105e 0x107415c87990922) (w 0x14643ca805d08d2 0x21041c840d18636 0x26fc0b8804b0dc6 0x10ec06a870502da)) (q (w 0xe1436886d7159a 0x1d7c3cd835f08ae 0x214c322882f0f26 0x1e6424886830bd2) (w 0x174234841d0572 0xc6c28c87430f2a 0xa1434687748433 0x5bc2e5896d0dc6))))) (q (q (q (q (w 0x282c094800f091a 0x1d0c10c86470d16 0x1e5418d851901a2 0x1a0c42983d10912) (w 0x107415c87990922 0x28a068c05d08d2 0x10bc0494219893a 0x1b2c249849117da)) (q (w 0x1b342d040938cf2 0x214c4dd87428637 0x11a415c85a10daa 0xb5424486cf01aa) (w 0x1aa43d28ab70e4a 0x174068866f065a 0x93c00b8742865f 0x1e3c19785550aa2))) (q (q (w 0xf443c9875f0f36 0x1e943cc8ab70e4a 0x344337832d0d52 0x89c3ba432f80ba) (w 0x1b0c1af80590422 0x2fc3a1800f1416 0xae410c84b9065e 0xc940aa80a307a2)) (q (w 0x34436780d50cde 0x1e62051c7950912 0x1e7c3ba8743193a 0x1e5405185190a42) (w 0x11a406886cf01aa 0x17615c848900ba 0x140c33086170645 0x224a051c49d14f2)))) (q (q (q (w 0x140c362855f153a 0x1e7c646875681a3 0x2b3401a4219893e 0x28d2113c5750eae) (w 0x4a44db432f890a 0xae43c28743050a 0x303c29f8790869f 0x16cc3cf82c905e2)) (q (w 0xae41c18387142e 0x32343cf42f1890a 0x127c178834f075a 0x41c20e8795065e) (w 0x1dd4113831d0f32 0x1d5c09984890f4a 0x23fc472839a85e3 0x1a0c33c8075117e))) (q (q (w 0xe7c1de84950dc6 0x14143ca8229142e 0x32fc10c8519071a 0x1e6415c841d0f3e) (w 0x8663ab8775044e 0x130c0da82850429 0x1dd41148b0b098e 0x1a0c45f83ad0a3a)) (q (w 0x1e42197c2b9181e 0x107426385d7016e 0x230c3c8434f8572 0x130c0da82150462) (w 0x14743ba832f050a 0xae46078683117e 0xc94142839a865f 0x41c1e2834f065e)))))) (q (q (q (q (q (w 0x23fc1d685230eea 0x8643cc8c0f0cf2 0x130a197c41d0572 0xe1e5a580a110ea) (w 0x130c10d88750151 0xe1c0378105064a 0xa14118801a8437 0x86c0ce87910e86)) (q (w 0x1d7c3cd8069069e 0x1a0c1d6831d0f26 0x67620e82b9181e 0x12403185d90391) (w 0x25c04c84ff0692 0x1b8c08b823300ea 0x23fc493832f033a 0x19e433e88bf0bc2))) (q (q (w 0x10741d68c0f0d06 0x1e6408381490572 0x15f43ba822706e2 0x1d5c2ba80350882) (w 0x1b8a024c51d0432 0x8a411987911186 0x1e74493896901e2 0xeb460780490cfa)) (q (w 0xae420e82190f2a 0xbc43ba8799020e 0xc7451184488093 0x12602482270642) (w 0x1243ab84410265 0x18e24481328093 0x249c0e784f90c49 0x1d633d86cd0cfa)))) (q (q (q (w 0x124a04bc245021d 0x202437d8c1b031e 0x111c1c683228133 0x45e16086ee820f) (w 0x5261cf810f0439 0x2f2c0878beb020d 0x107456e82c2820f 0x6761258272831f)) (q (w 0x7261f9896b0f9d 0x1e9a10cc46917d9 0x1f3a0e4c1c907e6 0x1f1c3e487a7051e) (w 0x101210dc7290f86 0x3ea113c4950cda 0xbb40018009135e 0x8ce079800e8013))) (q (q (w 0x178a160cacd17b5 0x1e64161c5790a42 0xc16142f18006 0xcbe2bc80348587) (w 0x1d0a081c23d0205 0x80a161c0030586 0xc34185861d0cd2 0xa1c14a87928407)) (q (w 0x223a1a4c1b501aa 0x2a543de8349138a 0x4a40f187d08693 0x21ac3d482150692) (w 0x78e101821303ae 0x143c9856f0e71 0x5c429380d5050e 0x1a6c34988530d4a))))) (q (q (q (q (w 0x78c3ef84f9134a 0x80c43582150f52 0xc44189830f061a 0x9244ad41e3862a) (w 0x9262bc87d28407 0xc4636482878912 0x1f52189cc9f0e91 0xc4c3e843158312)) (q (w 0x1ef418a87488693 0x1d2451d87d0862b 0x1ef418887d9062a 0xc2c18943158ef6) (w 0x7843b34313861a 0x13dc2d6866108fa 0xc4c332869509ba 0x1f44187830d0abe))) (q (q (w 0x269428e87d68627 0xc3c18686650d2a 0xc2c1a483110fb2 0xc4c3eb4311861a) (w 0x15dc2b987dd0a3a 0xc4618887df03da 0xc44143c2870b71 0x1f5a188c77b062a)) (q (w 0x1a54350849d11be 0xc341858c9f0cca 0x15dc3a487a9061e 0x92413c877b0622) (w 0x64450042498fa2 0x1f54395882d075a 0xc3418584690902 0x92429082868323)))) (q (q (q (w 0xa1e23c875c8493 0x1f7c27b81910c9d 0x1ef418789a509ba 0x1a5412487930006) (w 0xc343ea882d0cca 0xf3c1ef43118616 0x70c54983230627 0x13b41b4836d001e)) (q (w 0x1f5c28e849d0d0a 0x15c43ee87d10622 0x1f6412487930fa6 0xc560f086f28623) (w 0x3c3a48ce707a9 0x26943ef819110fa 0xeb400187bd0fae 0x23fc33c86650d2a))) (q (q (w 0xc343ea882d1502 0x122418787d90616 0xc441e882490f26 0x1b0c1b682508323) (w 0x64424e8685001e 0x122412487931502 0x6463e8831107a2 0x20c128cc570ef5)) (q (w 0x15424686e90d8e 0x644186830b0252 0xc3de87490312 0xc3e3ea82490f26) (w 0x804374821104a1 0x1b5c32380d500b2 0xc2c3a48189061e 0x1e4c00187bd061a)))))))) (q (q (q (q (q (q (w 0x1b0c0c887d50492 0x15fc08642018fa2 0x804234887d17d2 0x8061e88489001a) (w 0xf441248a810f25 0x98463a42518912 0x9243c98251001e 0x1b240c842018402)) (q (w 0x1c2c06e821084a3 0xc34185877b004a 0x1f4c128821f0fa2 0x1d240c481910402) (w 0x9243c980030f7a 0xb3427a41918faa 0xda449a84608403 0x8c429487d884a3))) (q (q (w 0x15d43358a850fa6 0xc341858c9f0106 0xc3de87490322 0xc3e3e882490f26) (w 0x624186830b0421 0x1e4c00187bd0e92 0x3543e887d50492 0x8c40f1430f861e)) (q (w 0xc3de87490312 0x78e3ea82490f26 0x13dc0da8b8f12b5 0x1a543ec842d03f6) (w 0x19940f187dd117e 0x327c041856f0cd6 0xc3c3eb849f0fa2 0x1d240c8830d0616)))) (q (q (q (w 0x1f6434686e88323 0xe74416807300de 0xc34185866b0fa2 0x1e4c0df87490faa) (w 0x6443bd85210492 0x7ee1d6852c83c7 0x6fc290806f01a5 0x9243c981910ef6)) (q (w 0x34c2c7817081a7 0xc3de87490312 0x1dec12487930faa 0x34e0f188530322) (w 0x64606980d7189d 0x7c19e805119e5 0x134c08289b70162 0x34c1d68083132a))) (q (q (w 0x8e0ff8022803f 0x1462318b43028d 0x5b20a3c1a311c1 0x22442ce41e3933a) (w 0xc8c2e98b848493 0xf3420a430b8912 0xc2e24485d30616 0x1b0c36b88f304d1)) (q (w 0x14741c9830b09e6 0x110438b430b893a 0x169c4bd89c8861b 0xdc4191430f89ee) (w 0xcf657083228623 0xac1f6822902f5 0x8342bc8799037e 0x1cc2448019004a))))) (q (q (q (q (w 0x1bbc3a787310f5e 0x2bc42c8417b8fc6 0x19ac47f88530cf2 0xd3e2ba80188693) (w 0x22d21c3c5710031 0x4bc1d786590692 0x1d6439d86f908f6 0x5e424480190f72)) (q (w 0x122400c857102f6 0x1efa1a4c48911ee 0xa44001824f0402 0x4444f580d50f2a) (w 0x2b521c6c8530b9e 0x1fbc2348add15fe 0xe7c4718b9f0922 0x31e39685b7018e))) (q (q (w 0x27441c8c5750de5 0x87424a8493083a 0x2e6c1c68683018e 0x643a587ab0e5a) (w 0xd240bd81790912 0x11cc1508c8a818f 0xff41cd82a18b0a 0x1254249841d0722)) (q (w 0xe363358179043a 0xe7633588b50929 0x2b521dec2a10102 0x15d42af86f31586) (w 0xe340bc8469077a 0x640bd8349018e 0x8fc66943bd8912 0x15d42ae43c58b6e)))) (q (q (q (w 0xb5400b85a104da 0x194435a83c50132 0x1b9436e86df0de2 0xe7c60e83af0742) (w 0x12442498423083e 0x6436a838d077a 0x5ec01281790912 0x34c06383490afa)) (q (w 0x35414883f88133 0x4440cb824f13d6 0x1b7c3788017025e 0xebc60d86e50dba) (w 0x12521c6c0d3183a 0x1c840b781370ba2 0x322c23787330e4e 0x124c150830708e6))) (q (q (w 0x5e42448019071a 0x26442980c702f6 0x10741c8409981a6 0x5e42448019092a) (w 0xa8604c834902f6 0xa841cf83c512b9 0x2660bd80250132 0xa44373824f0401)) (q (w 0x27ac06a83f90006 0x1b6c0978111032e 0x1e3a150c6e50dba 0x22ac0cb80d516d2) (w 0x632183c073143a 0x83401583e70452 0x1d140128489117a 0x19140638025060e)))))) (q (q (q (q (w 0x1a0c42985cf0542 0x640bc817b0132 0x2da439243078912 0x1cc50e88ab01aa) (w 0x173c15083070e3e 0x31c04c868310a6 0x122400c802502f6 0xe3c38f409982f2)) (q (w 0x28740cb8c94818f 0x8a4139417b80e6 0x22f2150c18d0606 0x191415087470006) (w 0xebc21384950d06 0x5ec3a787450dfe 0x122400c89ad018e 0x1252150c09902f2))) (q (q (w 0x45437f4303884e 0x22e208ac74f0e96 0x9cc40143078006 0x1f0c2c982290472) (w 0x640398303060e 0x8d461681528693 0xb340c68b2f0122 0x20cc31d85f50bde)) (q (w 0xc1c3e1409181a6 0x1ffc3d7812f0122 0xebc1d583a50ed2 0x20cc33c80190692) (w 0x1c441d7839c82a7 0x454429807302a6 0x26415088330cf2 0x456244801902f2)))) (q (q (q (w 0x1fbc0488c870f7d 0x25745cf83b50772 0x1d943d58b9b0606 0x1f8c4a7870d0fca) (w 0x5e42448019022a 0xa8441986790132 0x307418186fc8123 0x20cc33c80910e62)) (q (w 0x5e424480190542 0xc0c46540918132 0x122400c81790122 0x232c1d788f6822b) (w 0x4562448091022a 0x26b4063817b11a1 0x5e400c868310a6 0x31e24480990122))) (q (q (w 0x4543888bd10e19 0x1224048842b018e 0x522048c09902f2 0x321c37382cd1442) (w 0x19e424880810a92 0x271c419821d0c76 0x1b6c09780dd02ee 0x45c36c86e50dba)) (w 0x5e404c80910dde 0x40c4890032 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1581239),(2,36271648783038509220282407),(3,1121517817679814770),(4,869281049879920779),(9,239478555724302879372056982676053456799775627191435274),(10,16980516894),(11,2535548817783202240660741470543901),(12,14362820694),(13,71946493676246668789299004826024402958),(14,8377647825138995449960361045000223),(15,18777475333657287292751875249528897567),(16,396187664055295053276566831153),(17,62871522168858501610348684),(18,14966702233),(21,12281446446),(22,124259176734895),(24,129207045775474),(25,9187446938089654124658),(26,14362787926),(27,4427691495237410521122),(28,23878683261842879380979743),(32,111225787599529899735916561),(35,14362001441),(36,119309226369078),(38,6125535305539846956169048141152290),(40,8191345271708220358794),(43,1071953480082833547),(45,118210050842771),(46,118209714733110),(48,9150639005139001606187),(49,14966767731),(56,85772107784223),(58,874060927979944468760570224700),(59,117659959230487),(61,122608432898112),(62,127556637737075),(64,122608030023824),(70,12282363950),(71,14508844018487257410486286),(73,4594123671356724958304684588397862394318290969),(74,1121518367435841689),(75,1121528812326477969),(76,1004404981955240080),(77,9335174019114646208626),(78,11806740428032691372064),(81,1139543212849717362),(83,534852967607865303783185719431),(86,1139543212849234077),(87,708186330525489717430808944659),(89,1121499123834839191),(90,8117522252870723018904),(91,12953297041),(92,116562393759893),(95,1053964371145973907),(98,1080981568514555993),(100,36574175444396339576037408),(103,7859033637662647066764),(104,1139547611097555058),(105,67),(111,990879889489084564),(112,1139543212849496113),(114,52591188072104872689000474),(115,9298239962829606887517),(117,747804641768571413518958575622),(120,111225787599529898595065903),(127,86322065784966),(129,1062952328141971601),(130,34155733468823776454246414),(131,9187564035528927346832),(134,8191345276106266869906),(135,136905372598448),(136,10551974491763392094230),(137,1425454),(140,64683287418149527574257753),(141,139102986543292),(142,16643940430),(144,14362239006),(145,53198639705774138227523718),(147,16980222109),(152,139102986395826),(153,14362787955),(158,76171514118675878886400139),(163,62871226872330136037998728),(165,123314123386405014953541657),(166,16980074635),(167,130854837248175),(170,118761685311602),(172,15237492522483032907790),(173,128657223237738),(174,1121530462466654360),(175,1058470172212830383),(185,864774697848676383),(187,10551929455767118389273),(188,10470162465),(191,8781618549774399660146),(192,2398324453952106733582),(194,2398328957001978265617),(195,136349106503713),(197,10588867995307262345241),(199,9187442402597007990865),(200,15089589791725851959306),(201,1581089),(202,105563317084184),(203,10551803340134145040398),(205,1080969473349263407),(206,1121528812728942737),(210,12214526030),(214,1085495068511821966),(215,23757471843),(216,16711753881),(217,1819509228529057826),(219,1058473470210654343),(220,16980541633),(221,1324087979945549830),(222,936842740469186696),(226,8781668101465398689926),(227,9003083093889360044146),(228,1135012671697158205),(230,11806208973589243486237),(231,111225787599529900205940815),(234,12322785372643577421855),(236,136355548889143),(239,17780452848009533727295386665674227718),(240,1139547609486778482),(241,18136064199188913963876374),(242,9335137991416534663313),(245,136905372082290),(246,139102583791803),(248,7708211985078360140937538699092066),(249,8377184876975509313405343580282897),(253,13577312602189237706800),(256,11584848044704326213661),(257,136905372827841),(258,1121514514984001650),(259,911160140858078901958682738722),(260,74055451198996003905839258),(261,124258102993071),(263,102266795909178),(264,23879015370789649801011222),(268,12987503185538090393632),(269,5111761502068322764302068058947616),(270,16107307089),(271,16174735535),(273,8228040583872667443215),(274,8855301948774091194429),(275,240186967199498103152342990870),(279,1139547611097579634),(281,968358042658816138),(288,106114617442449),(289,240186664709775253519741476889),(292,1589839395724034140),(296,71032583247638320201138330),(298,122607291908238),(299,1139547609687883890),(300,1139541563380875469),(301,9866182799),(303,102816619585650),(304,100617327632498),(305,102816350888050),(306,72539091244504667975401504),(307,1071959527396614286),(308,124259243802738),(309,11584825526706659303450),(312,390660774542806199975480254115423709274138),(313,1121528812729139352),(314,10200817688),(315,1657386792527667271),(318,66800826302568819349110920),(319,15772074014),(320,96718677547955176427749399),(321,11584821020907001929754),(322,100059182391311),(323,1139547609218253000),(324,16644751475),(326,100616455241779),(327,309519165923789306921090285597),(329,122608499793953),(332,55501070142877549440903508809371344910),(333,139100771532939),(335,14966063159),(338,136352327729185),(340,136355549462640),(342,9335137999114257268946),(344,42041338606387068421567555897875750926),(348,12214255649),(349,1080992561818869838),(350,594269252609198019654694723610),(351,10588994101594923728925),(352,616561242880153808598216147090),(353,12953444382),(357,12886147105),(360,118761685704851),(367,136901748514982),(368,136354006147224),(369,14508844018487257410519054),(375,475406757559489587491872391193),(376,12953444448),(379,2398346975798534291481),(380,11585037196439035723823),(384,20771479611373918284407259527203119136),(385,12986944724889504055321),(389,129207045898354),(390,9187559531929366560792),(391,911200342659676513351532027983),(392,14228717645),(393,136904366006386),(394,139104932782194),(395,34155991687204313848209440),(397,1878069771875614780),(403,123314123386405015691821122),(404,16617114724944771795730637837180223498),(405,1468220762355195910),(407,14362787895),(410,70125593644932582421684369),(412,309519165923789306371334471709),(414,136903694909644),(415,1071984269831356625),(416,85772107784222),(417,37781108803955435071840278),(419,9298122867041077305433),(422,11142698173774585741350),(423,14362820723),(425,16711819465),(426,127558516924591),(427,132504641470609),(429,134704738697353),(430,128102769434758),(432,3894502447669697258207946639400982),(434,14966071329),(435,1486246156249423882),(441,13577312604387052888081),(443,19647258430245742634549270),(444,792357796324418850233786949664),(445,138552827887740),(446,279803768244540444497489870862),(447,15827815375332908326944),(451,14362820729),(452,118211594076295),(457,118207567421554),(458,8707867602271345451038),(459,64987289796530653948436616),(462,1069686582993754852333218693134),(472,13577312604387119996975),(473,118761685926038),(475,18777373921608059924054163248659177506),(477,8781474435136079716487),(481,6936818045460558168178),(483,130307094601894),(487,14295916658),(488,14430134386),(491,14161174642),(492,792357796324581029851909455904),(493,131948912058401),(495,1121520566325100658),(496,102816619552882),(498,131955757572208),(499,12282364079),(500,131948911910927),(501,1080969468920078383),(502,1004403334030155942),(503,4427691495237074878498),(506,911200040096166663786538475568),(507,16644825184),(508,819734300642762767),(511,12550856818),(515,819738705199775883),(517,1878069771875745852),(521,8191327264458348740758),(523,1099002566376079474),(533,136353804386393),(536,279807093454649707523289243680),(537,7564079388915934544008),(538,128657760149651),(539,136129065463146919049809389030130734678022),(540,33853944816841031007141922),(541,119311441690777),(545,115459056443467),(550,9335174027361587183730),(557,86447051503473951885164656),(568,65289410557456870878118033),(571,247617025508219547944967749660),(573,1116971880478400527),(577,139103053611165),(583,124258304254087),(587,2535581007247682056356713288040480),(589,1445724207648178236),(590,15772442738),(591,15705333875),(592,76473708738656327737770163),(595,297140974714950986839901093940),(596,74961592138866218084008086),(599,118209782341767),(603,4612122915974116999197),(606,990907377078362251),(607,12886179873),(612,139100771770515),(613,1621361843598065704),(617,279803768576604364068803043350),(618,9150666055327558262919),(620,75263823593769874975285383),(623,124258908258418),(627,106394622792095407274688544),(628,15906463915),(629,9150553451042148909206),(630,130857656139978),(632,616566981956874076480680189984),(633,1071985919098724522),(640,139102516559986),(643,122607828877465),(644,1080969470195408960),(646,14647165200672710262850),(647,139100771729565),(648,118761685926086),(649,14362239072),(651,129207784300683),(653,1085463728604979342),(655,120960709116018),(663,129208186880114),(666,120960708993171),(667,8855274878243026100282),(668,117660026454131),(673,279807093454708262015361998880),(674,134705409843314),(675,134705409581170),(677,124808731189362),(678,134155586912370),(679,1139547061341495411),(680,134154512908402),(681,1004403334030155946),(684,96768768483463),(687,139104933027954),(688,136905641074802),(689,139104664330354),(690,32040223802814887316750346),(691,102816284008587),(692,95662813470735),(693,1080992561818869856),(701,1121528812796248178),(704,8276094665860160089353458796740640),(705,1022605575949762050458300932138),(707,13614206068893428342816),(708,864776895597092923),(709,96720817586443807652839453),(710,139104932823154),(722,129203019341938),(724,13024225536897521778720),(725,1139533313889231026),(727,37783211921946417352228890),(730,123616834470152191827386402),(733,14351864145614343323654),(734,132505379938449),(735,14499438098204019736582),(736,14966849600),(737,1747451634491129890),(738,14942159955973048975366),(739,15089733908562725388294),(740,1842027226665910306),(741,118207097659506),(742,3514655),(743,3547451),(745,129207180558450),(746,129758144053362),(749,100066027823132),(750,279803768576604373966018437152),(751,2535566137458255851763176300560398),(754,1974327),(755,3449113),(756,3547417),(757,8117535768617138929778),(758,3318043),(759,3416349),(760,10201727009),(761,3121439),(765,16644579424),(766,1950141653927059470),(767,1769969632627982370),(768,136349643104280),(769,2434136767347830231678982132613144),(770,14499591248083033849922),(771,6368958896100940945220406138454056),(772,3712052357313431324092304363569166),(773,3186983),(775,12550627462),(776,3350823),(777,3568255355679117545969908731894423341299343366),(778,1121518367435989142),(781,3481903),(783,34155991687194967395319822),(784,1139532765072941213),(785,13355929156955920621615),(787,549708851730272677939047038990),(788,549708849627267291789582917646),(789,1121528814340161750),(790,3383611),(792,842271545871089778),(794,797233350909706374),(795,136355549724784),(796,117660630016064),(799,136352327688256),(802,3547457),(803,118211057238130),(804,1017935575871864946),(806,132506990485670),(807,1139547610761887858),(808,14942313105852063088706),(809,1139534964968824946),(810,3318087),(812,3579064710499651502097),(814,3187019),(817,1121520566459342962),(819,3481935),(823,118761685827698),(824,1053964373361074290),(825,70730351792734113755660403),(826,842273747645841542),(827,1117024664151318703),(831,3023201),(832,1418702609883955260),(834,124257096065138),(836,777500097337560581117741334587),(838,8892402596457726746766),(841,3383659),(842,3416427),(843,1139532765609566362),(846,1139547609419554930),(847,999920074092601458),(848,1017931725769457778),(852,16980353224),(853,12550815898),(856,846779546565034098),(857,10551785325185745502233),(859,15053083660431359901748),(860,102816619225202),(861,34156139261156903793066016),(862,1139547610761625714),(863,139104932921458),(864,8338874179505261527154),(865,118208976740466),(867,23879015370781403396653070),(868,1974494),(870,3416445),(871,999917878961684594),(872,128107534303346),(873,16175055023),(875,118207835979890),(889,139104932790386),(891,1139547609016713330),(897,139104932790485),(908,15772237938),(913,8855491099955487432747),(924,102816619348082),(926,968374535534567538),(928,124259243548786),(939,16644489331),(942,1139547609688015048),(947,972895731240763506),(949,842273747041992818),(951,846779546498056307),(958,136905238446247),(959,136352327458880),(960,136905372475567),(961,999917878961037335),(962,999910181373714586),(963,1288112508703596558),(964,8634076143821182287986),(965,76171477058537498595442720),(966,1135039063197065294),(1029,11584848044703789326362),(1037,9298023790046486437952),(1046,12322934001327489499206),(1047,14832836817),(1049,3383583),(1052,123615100291544634567647238),(1054,19647110820264355939139598),(1055,1117012018828288152),(1056,8892402627796627103889),(1058,3383599),(1059,12986944725439260139551),(1061,138555109589116),(1063,1139532765609935048),(1064,11585118260681968443421),(1065,3547423),(1066,123314123386407213708361757),(1068,100617059246215),(1069,309519165923712734181814820878),(1070,11806425149669892284448),(1073,12282380311),(1075,16644489303),(1076,16644751542),(1079,55011437891655852034883615),(1081,102815746990219),(1083,1071952929722818609),(1084,1139513522344116371),(1086,1053964373361049739),(1087,10551974489564368805902),(1089,19647258443765338347929626),(1090,12550750365),(1091,9298275991627162722397),(1093,136904768675993),(1095,19647258394216945615552526),(1099,3514721),(1101,114857251103395480815124540),(1102,309519165923766780676683456544),(1103,990910129078771846),(1104,10537361542),(1105,3416379),(1106,2580767),(1111,29319845722916825407553568),(1112,34154552733070276633559054),(1113,138555109851260),(1115,16644489294),(1116,12214599767),(1117,117660630564928),(1118,14362787870),(1119,3547439),(1120,999920077314154635),(1122,102258474082319),(1123,100617260753046),(1124,139103053709512),(1125,16644751456),(1126,14315123807345938333762),(1127,136353804664890),(1128,16644751390),(1129,16643448862),(1130,16644489246),(1137,16712081497),(1140,999917878961684627),(1142,136352328237120),(1143,16644489312),(1150,19647258394225192422604814),(1151,3383631),(1152,136903694803111),(1153,1589814654229069838),(1154,1135044010932404336),(1159,12953264273),(1160,29319661219454985995280398),(1161,127556637876399),(1162,100065759387672),(1165,2170465435547780508135207559380998),(1166,131947905556510),(1171,3481969),(1173,16710967385),(1174,14965981262),(1175,118209782145162),(1177,37783211921949166198521888),(1178,118211661627592),(1179,30908242657111673064529238687224348704),(1180,1139547609755230361),(1183,8296213655892576140887563882840074),(1184,11142315338119445266446),(1185,19647258394225192691040270),(1186,1116976274834137143),(1187,46849454574777929994330134),(1188,1414215499172503602),(1189,1071985919098314891),(1190,8892402629995381784720),(1193,128655746220065),(1194,130854568714382),(1201,109412398870107956040917039),(1202,14020088508102268911676),(1204,13577366650333239574576),(1206,999917328870465671),(1209,1053964373361049804),(1210,7084387452663326171179),(1211,874060931337305936670510252112),(1215,136355548913776),(1216,139104060407869),(1217,279803768724178321057532600345),(1218,16712007769),(1222,999917328870744214),(1224,1080992561818869790),(1225,122059885224090),(1228,309504657042854804172140847118),(1231,309519165813032273038830600224),(1232,11806479192865420607517),(1234,13356005721448725102666),(1237,7708226848519302078217482333413468),(1245,10551803340134145040406),(1246,1134992873239355453),(1247,3579082724901046706193),(1251,29319698112917294823981078),(1252,13577312604388730871887),(1253,109417084915129649931599914),(1254,788210208870621318),(1255,124259243778183),(1256,1134992874514653262),(1257,1135039063197065312),(1258,86441110935733452277014553),(1260,8670938089180433309847),(1262,1080949679992610849),(1263,34156139369260889183813712),(1266,139104060407965),(1268,111225344855148633803726895),(1270,2973983),(1271,1071984269831356616),(1273,136905574195416),(1276,118209782268039),(1283,29319698112943135964528654),(1284,136905573965977),(1285,999914579554689163),(1287,98416425255046),(1293,96718234826095207838384153),(1294,10551893412126692392977),(1297,1761455),(1298,16712081616),(1301,1139540462862344379),(1302,999917328870326407),(1307,8781442908838840983698),(1309,34155069282441135797829663),(1311,8191327264458147061898),(1313,12282151047),(1314,13577366650333239771216),(1316,4612122915974116933661),(1317,122060556288027),(1319,12282175623),(1320,16711876725),(1327,29319845722916825407553565),(1328,16617053865335653605904364094353457167),(1329,11806353092076122865689),(1330,14020088509751939129436),(1331,132506319511753),(1332,1121527164267323593),(1337,1071959527396614283),(1344,999917328870596743),(1345,118211661086854),(1349,37783211944482009621430304),(1350,130307027779789),(1352,1925342),(1356,999917878961684615),(1357,29319845686869884500394006),(1365,16174940361),(1366,122060555894859),(1371,14832697501),(1381,8781442908838572474502),(1382,136903762043084),(1383,999917878961954951),(1386,136903761952921),(1388,12953297049),(1390,16712081624),(1394,11806479192865622130720),(1395,9187478466586318659737),(1398,34156139369260888915304480),(1400,12987052816778589241376),(1401,896368328807712184896575864842),(1402,13355924648406880313355),(1417,16616688747294723640189032772942249990),(1418,1000285777286411089550051131417),(1422,14020088505352482938909),(1424,309519165923712737481087778833),(1426,11806479192865420779552),(1428,114859759342597481028821024),(1429,117269494144196338226946082),(1431,11806208973589042167833),(1432,122105197422654854925770786),(1434,139100771664029),(1440,130853629116558),(1447,1080963972637270070),(1453,118479157797546218477649944),(1454,114912589840528),(1460,12282355862),(1464,10551893420373096783894),(1465,86441406191725022686732313),(1466,118211728736455),(1481,9664061455),(1483,12886081569),(1485,102265051004955),(1486,1080966175620202523),(1487,12987070831177165439005),(1490,12322934001327489499150),(1494,105557411618831),(1496,1071960077957988527),(1497,8781492448984833540251),(1499,824256600088977543),(1504,65289410570967669760229511),(1506,139102516641963),(1508,139103993348271),(1517,67103352950441142543122578),(1523,118761685827734),(1524,1058467972987986059),(1525,14295900304),(1526,12987016787981905813536),(1534,999920077649698973),(1535,118211594109078),(1540,1818799),(1543,12987016787981637378080),(1544,8006850813222590808208),(1545,100617059385486),(1551,1602473784304346536324238242103311),(1555,13356005721448725102634),(1560,12282380463),(1562,139104597115068),(1573,309519165923789313519502458912),(1576,999920077112828061),(1597,7651278878),(1598,122608969900166),(1606,1121528813534494894),(1607,1139516821147631786),(1610,963872585039691799),(1614,279803768724178316658479456278),(1615,12322780866295170981919),(1619,6442835983),(1620,11806425149670160719904),(1630,130307094667439),(1634,122408351372412926619615298),(1636,123617277192009961460531234),(1637,102266863665267),(1639,123315045737123898500644930),(1644,111234162421339913628229664),(1648,1139544862049951931),(1653,16644825270),(1663,136905372336299),(1664,23878683284360327426474001),(1671,9298239962829606625341)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568945 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x73459782a70b91 0x21543cf800300f6 0xe7c512876d101a 0x124431d83a7075a) (w 0x642bc88330cf2 0x1d6a048c0d30912 0x1ed200ac91d002a 0x2e7c00a8091144a)) (q (w 0xeb41cf88330cf2 0x2dcc04b81128123 0x1d1a04bc0190e8a 0xe54114824d14be) (w 0x19ec3668b1d09ee 0x542398b9f05aa 0x24422d809702ee 0xe7c04084890032))) (q (q (w 0x3440e44015875a 0x76c44785750e6a 0x1ca40898083011e 0x43c114824d048a) (w 0x1c7c393873701ba 0x2042448019002a 0x43a00ac3ad073e 0xeb400a87170496)) (q (w 0x1c2200ac081073e 0x88c00181d71016 0x26ec0cb824b00ee 0x1c1c37e86ff025e) (w 0xbf2048c0810912 0x8a41268747059a 0x214c322817704e6 0x83a063c4950d06)))) (q (q (q (w 0x44c2668245066a 0x1d1404b8243077e 0x24404084890032 0x125434188530b9e) (w 0x6fc2ed4097802a 0x5c4089806f0d1a 0x31c38f80dd0486 0x642db8091012e)) (q (w 0x173c42980810912 0x24600a84950d06 0x2cbc009807f1625 0xac0b88135026e) (w 0x1c9406e89c70486 0x1c7c39987270e42 0x214c32284890032 0x34c24a86830bd2))) (q (q (w 0xc2c5807a812f 0x3460bb88bd018f 0x1fc00982d71625 0x1ec04e812b025a) (w 0x1e3c4e381710006 0x1ec43a28761192a 0x17a4322809701a2 0x214c24480190af2)) (q (w 0x25e06984950d06 0x1c1c37e80c70e09 0x24422d8579012e 0x1254341864510a6) (w 0x562448019002a 0xca2048c19f0481 0x1224474409781a6 0x168a063c0ef0882))))) (q (q (q (q (w 0x2774687816f0be6 0x10e2068c8210eaa 0x3440ab8b290702 0x1b342f78d0f0eda) (w 0x20844d081cb0bea 0x20cc31d83d90e6e 0x34617a875502de 0x1cdc3aa817d1005)) (q (w 0x45e4bf85a4822b 0x2a2c2aa853d0aa1 0x11a4410801705aa 0x2b341b48051109e) (w 0x45c20a898d083a 0x20343b6800d0912 0x1ed406180c10176 0x1cdc401817d0286))) (q (q (w 0x5e06987550276 0x5c3fb85750b49 0xadc0e581de802f 0x173c0e682fd165e) (w 0x392028c0d30c8a 0x39c427835f118e 0x89402886830922 0x3643cf80030f92)) (q (w 0x20343b680ab01b6 0x30c06080bb0252 0x1cdc0be81430f6a 0xac2028c7550276) (w 0x11a4073846d14c2 0xe9c1d086790922 0x1440b689c71066 0x2634192841d0fd2)))) (q (q (q (w 0x2ac40a841b082a 0x2ec094880d0eda 0x1cdc0be84890186 0x5c06987550276) (w 0x89417b40179006 0x15dc3cf40518f92 0x17341f481968157 0x169439182b70c66)) (q (w 0x1cdc3da87550252 0x1f244ee8143044a 0x1052072c1130276 0x1fdc2448017061a) (w 0x30c05d857512fe 0xc3436740e581ca 0x15e415487f7002e 0x15dc001879f0176))) (q (q (w 0x1b3a00bc0030f3e 0x15e415487f70882 0x2ac3cf80510e2e 0x4a400b80e5118e) (w 0x1d540a180c10176 0xa443cf40178276 0x5c24487f70af2 0x154a00bc0bb0182)) (q (w 0x1c8c0898c130c6a 0x146006800b03ae 0xb3c028886303c5 0x1a1437b849d1042) (w 0x18dc2ba83d704c2 0x1f243da84890fee 0x12741b740ab8006 0x1a144c984670183)))))) (q (q (q (q (q (w 0x39600b800d07ae 0x1fdc1e9892f17fd 0x2ac0728575022f 0x2ae00b800d0f3e) (w 0x1a8432389930181 0x1fdc1eb80c18912 0x2ac13c85790aee 0x181a055c017001a)) (q (w 0x173c17e82fb0396 0x110c2d0412b8c8a 0x4ac34d86d509c6 0x208416780e500a2) (w 0x12742aa855f102a 0x1f242a886370932 0xc130873d0d0a 0x1ed400b880d04f2))) (q (q (w 0x1c34f405187ae 0xaa42bc87f70912 0x1e7a028c0510f3e 0x3962bb8575022e) (w 0x340558b9d00a2 0x340724051802e 0x12243c440ab802e 0x45e31886aa81cb)) (q (w 0x5c006800b0156 0x4b40288754825b 0x4ee1ed87c880a3 0x1fda028c0510006) (w 0x1443cf85790182 0x3409680ab07ae 0x4541a14017802e 0x342028c7550e6e)))) (q (q (q (w 0x229410040ab973a 0x34c48d40c18222 0x4b606985c48223 0x24fa0a1c0d30b8d) (w 0x34c286414981a6 0x55e069865082a7 0x18120bbc0d31199 0x34c2dd417b81a6)) (q (w 0x63606985be82fb 0x11da0e5c0d3094d 0x34c41c41cd81a6 0x78e0698cc483bf) (w 0xc02100c0d3199d 0x34c60f420f81a6 0x6e069801a844b 0x720a5c0d30295))) (q (q (w 0x34c009401d81a6 0x8d606986028027 0xeda120c0d3064d 0x34c2c0424581a6) (w 0x9c60698270849b 0x10da150c0d30c25 0x34c04942b181a6 0x34e16486b08127)) (q (w 0xf4415bc36b1415 0x16e425a86630646 0xccc007832d0912 0x98e00182a904c6) (w 0xade21d8409056d 0x183c3618263058d 0x3ec15b83d10a22 0x98e0018489001a))))) (q (q (q (q (w 0x98c15bc017001d 0xb1e30786d684c7 0xe2c13e426384c6 0x1bd40cf84330a3e) (w 0x172c21d88030cb2 0x9c3f48155083a 0x67e24483d10836 0x7842d885630951)) (q (w 0x1244410846905ca 0x10741e88489173e 0x19e4401826302aa 0x67c38b86b31066) (w 0x67e13180030f3e 0x2e7c41081e103b1 0x5b441986791006 0x45420e819f01aa))) (q (q (w 0xc3cf873702aa 0x1d540a0812904c6 0x3cc16082a8822b 0x4541e886d71326) (w 0x122400182630016 0x21fc025816c8017 0x191442985e90026 0x1c5c24889450d06)) (q (w 0x3cc23482c10f3e 0x11844c980d501f2 0x12243b6880d0dae 0x55420e801707a2) (w 0x544248404b8312 0x20cc2f386790216 0x36c17b86b30bee 0xa5a08ac189053a)))) (q (q (q (w 0x28b20a8c25f01f2 0x1cdc08a871701e6 0x1f2402581290282 0x55420e88030016) (w 0xf444b681510f3e 0x5fa025c7550912 0x844089823d0a42 0x10ec37a8511064a)) (q (w 0x1d541ed80fb137e 0xd7c234876b0fd2 0x11844c980d50d86 0x183c163800f08ce) (w 0x1f2424488030096 0x2e00b83d10016 0x1b3a025c2e70031 0xc03d41158912))) (q (q (w 0x26006800880f7 0x90a006c0710681 0x148426a40718306 0x5fe28c862a82a3) (w 0x56c1bd89370f3d 0x60e01a85791176 0xeb44108a251165 0xa820cfc7ef073e)) (q (w 0x5c4009807f054e 0x4dc32288530bd2 0x67c42389c70d06 0x204c38e834701ba) (w 0xabc00c87ef0ee6 0x4e00187cf0312 0x67e60981f707cd 0x1bc3c341d9804a))))))) (q (q (q (q (q (q (w 0x84601281d916d2 0x249c26381fb1209 0x31f411485f91226 0x6240d883e70422) (w 0x1fbc00187cf10b2 0x7ee01288090eb6 0xb7a108c48906f5 0x28944104243837e)) (q (w 0x44c03884d3073e 0x4c06e87bb0486 0x7ec0b9871d068e 0x12243fe82110006) (w 0x22cc40487ef0eb6 0xf4423040138912 0x7ee01d843282e7 0xa401785211681))) (q (q (w 0x4fc3c240298726 0x132c0ab868e805f 0x90e0e185388423 0x17d4451828d0569) (w 0xd8c57a426382de 0xacc02782b484fb 0xa362448be8809f 0x170a14bc9750f8d)) (q (w 0x1274360417d82fa 0x1e9c0c487448543 0x1d6c0c487ce8567 0xb1e1d686288583) (w 0xda166c83d0b81 0xbfc607826f068a 0xde31d867905fa 0x7de0fb81ff0589)))) (q (q (q (w 0x20cc31d8b290365 0xb160b885f50d9a 0x131216ac0d70259 0x2e5a16bc1c30666) (w 0xc2211dc23d0476 0x17c4123c24702ea 0x61e2b9818685eb 0xbd40778009001d)) (q (w 0x5e2180c24702f2 0xbb40bc43079142 0x104c19142ed848e 0x10ec08f803d004e) (w 0x5a418380f300da 0x5d424482ed02c6 0xf6123817905ea 0x1b621f80f31781))) (q (q (w 0xc0408f83510831 0x122455b843f00da 0x91c0bc82f502ea 0x9c1ae403d807a) (w 0x9e24481250832 0x166401380090465 0xf406681750882 0x26123817905ea)) (q (w 0xae2013c36b0f09 0x91c0048003030e 0x2e5c0fd843a8013 0x240ba851f0596) (w 0xb2a01ec5cb02aa 0x55401e8ab7087e 0xa9201ec009097e 0xf4220806d8ade))))) (q (q (q (q (w 0xec09280090596 0x5d41658b9701e6 0xacc3d7403d8012 0x12fc01e889e823f) (w 0x3d430a41258012 0x15bc2bb82a50572 0x3c55b813f0c8e 0x12fc165803d0912)) (q (w 0x11c20b1c1250012 0x3bc0668ab70876 0xb2c092847f02c6 0x4960048b97097e) (w 0x5920b1c2c11011 0x10420b4c06503fe 0x27c1a5816908a6 0x10ec191803f0142))) (q (q (w 0x19402c836b019e 0x12fc16581750912 0xe5a032c009172e 0x37c23f8ab7007e) (w 0x5d4032800f019a 0x2e5c25f82cb007a 0x12fc09288a10012 0x2b9a004c03d0012)) (q (w 0xc0ad403d8912 0x1964a98009007f 0x77a04fc0830c51 0x11a443e40a180fe) (w 0x37e511803e819f 0x20541d6809f0ea5 0x12242bb85e507a2 0xc3ce8065007e)))) (q (q (q (w 0xfe06f81130fce 0x1c3c21585750abd 0x1963888489068e 0x27e24485750e1d) (w 0x10ac20e80650b29 0x4f433a40658912 0x314322809c81bf 0x10ac24984f10d06)) (q (w 0x2840b64125859e 0x27431d883302e2 0x49410088e3018a 0x1c043898401031e) (w 0x1c3438787110846 0x122421582750dfe 0x1940018709059e 0x122438789150e0e))) (q (q (w 0x50408c8a9a8143 0x10040c786ab0252 0x1bfc03287110e1e 0x97c244842b04ea) (w 0x1c3c48a80a1013e 0x2cc52140658912 0x16ac12e814d001e 0x641a3842b05d2)) (q (w 0x12240328427006a 0x37c30786aa813f 0x2840e182de8143 0x6404f859b0167) (w 0x10ac0328427006a 0x1224289809f8912 0x28635c80a0818b 0x13442b0831102ad)))))) (q (q (q (q (q (w 0xa8c2cc85950366 0x6fc12a40df854e 0x5c45b9806f0226 0x2b9408cc63b1066) (w 0x1f0c06f86f30026 0x314215841d0006 0x108421487ff0ed2 0x1943a780dd0fc6)) (q (w 0x27c3d784890fe2 0x19604f829f0f32 0x1fc437980a11171 0x10ac0628065013e) (w 0x32032c41d0912 0x194165800d8526 0x44c4298b7280cb 0x1224144409f8d06))) (q (q (w 0x142c0f785d4818b 0x134c0a8811281bf 0x28c342881f001e 0x1fb42db849d01be) (w 0x1fec3ac80dd0eb2 0xe7c07040a38912 0x1840418071011e 0x28c2db821f0226)) (q (w 0x1943ac80dd0fda 0x1be2051c4890ff6 0x214c50e83e7047a 0x303c26986830226) (w 0x31403280a3103e 0x1fec3ac80dd0fda 0x172412640a38912 0x8ac31d8679165e)))) (q (q (q (w 0x20c5b9888f1066 0x303a06fc2cf01ba 0x44c10f881f0b52 0x28c00982cf01be) (w 0x1dc440880650f72 0x1d643f680030f9a 0x298a051c4890ff6 0x4c2070c88f162a)) (q (w 0x20cc33c849108d2 0x1fb41f0811316e6 0x97c24487fb0eb2 0x50406980e0824b) (w 0x19e4248888703c6 0x1c441983a70c76 0xf84089808316e6 0x37405181250026))) (q (q (w 0x1dc43e687ed0eb2 0x19424487fb1022 0xc8a051c003018a 0x1bb411481e506ae) (w 0x12243e08185059a 0x20c2ee863710c6 0x1942808c310226 0x24b43a680030f82)) (q (w 0x34e244801904be 0x1cbc0a0804b0d61 0x1940698013096e 0x28c00187c10556) (w 0x15c406284890032 0xc16583f70146 0x1c3a025c48910d2 0x12e02584890c02))))) (q (q (q (q (w 0x5342d582430ce9 0x15d400c803505d2 0xd400c80b30912 0x28e02584890aea) (w 0x12c2af8ce10899 0x122401a801904be 0xd400c804b0142 0x1632059c0a30912)) (q (w 0x12c244855f02ba 0x174c1ef833c818b 0x127438c836908b2 0x2fac41780b481a7) (w 0x9cc56e8081034e 0x12c244819d144a 0x1db440680de8103 0x2d606e84d30f6a))) (q (q (w 0x30c405e83bb01f9 0x12242db8b6907ce 0x1fa410787e6817b 0x44c05a87e50f56) (w 0x2f60328081017a 0x2bc3d587610449 0x214c2f48ae502e2 0xc0c4e386830c8a)) (q (w 0x2f2057c4b701ba 0x2cc051804b01a6 0x46404e40bd8026 0x1ebc16780811006) (w 0x2cc06e80bd0fc6 0x1d42b240bd8026 0x4ac09b82a70546 0xeb434189c7015e)))) (q (q (q (w 0x2f42e040af981e 0x31405080a3018a 0x312050c0a30096 0x1d460740bd8146) (w 0x37c057879e80eb 0x1943c78081059e 0x1e643cd875f0096 0x3743ca80bd0026)) (q (w 0x15e405184891176 0x3042040c0a10166 0x28940ce8add06a6 0x88a057c04b0912) (w 0x4a40f3817103ee 0x1a0c4e3811310a6 0x1e7c60783ad09a6 0x1e643ca8081015e))) (q (q (w 0x37403285790142 0x122409040818166 0x32f408140a18102 0x1b74089871f0e8a) (w 0x10407882db059e 0x19f43228927013a 0x24743aa83030d06 0x1d3c062875b015e)) (q (w 0x22f4244874d18f6 0x28404084890e8e 0xc03140418596 0x27c5cf40638082) (w 0x16dc00a8725029e 0x122401a804b00ca 0x5602080030f2a 0x2061d7818b1439)))))))) (q (q (q (q (q (q (q (w 0x20437180b70029 0xd445e85790f2a 0x104001848900ee 0x22e403180c50026) (w 0x1040018489006a 0xfe01f8800802b 0x3600a800d0081 0x8a40898bb10e0d)) (q (w 0x25a407882c9059e 0x19f43228927013a 0x1c5c1d68c0f0d06 0x1c54062871d015e) (w 0x12c03285b701a6 0x28c0ca87090e22 0x1c3c48a800d0e1a 0x245200ac00d0912))) (q (q (w 0x3438780150006 0x6fc29c400d8912 0x4cc00680250912 0x6a410b40158912) (w 0x32f44f240418356 0x120c56a869c8097 0x34031c58d024e 0x8740c14065802a)) (q (w 0x122443380188103 0x6fc11e83ec813f 0x264012809f0143 0x540f5409f801a) (w 0x1bcc49c858c8147 0x2ce00a800d015f 0x1c943ce83390f3d 0x15e405bc7950f1e)))) (q (q (q (w 0xf9c05180b30026 0x9411e809f01a6 0x3404c84890032 0x22e204fc015097e) (w 0x26404f823d07ce 0x122400c800d004a 0x113c104856c8133 0x57c5e484ef08ba)) (q (w 0x13b40f4802d082e 0x5424485b7093a 0x1be204fc00d004a 0x15c43dc87591332) (w 0x93c2a584650252 0x2d740098089176e 0x1934056805708fe 0x5411f894d0a66))) (q (q (w 0x1224016807b0032 0x95403785b7197a 0x2b60068025037e 0x3401284810095) (w 0x206459086f88097 0x4c2b887b9103e 0x2e5c056821d0096 0x34012807b0142)) (q (w 0x26404f84890032 0x124c1cf8aaa8097 0x219a03dc469156e 0x12e24480190096) (w 0x3c2a588a10979 0x7642838ab704c2 0x122452781b1005a 0xb60068025002a))))) (q (q (q (q (w 0x1194234824900f5 0x15542a2808900b2 0xf1c4f98a370382 0x41c67f825b09ee) (w 0x133411f81ad0a62 0x9424485b702fe 0x541b28013001a 0xd94244808100ca)) (q (w 0x54016806501a6 0x25da02cc04b0132 0x11a423f849315aa 0x3344e6407b801a) (w 0x1ec0b2816112aa 0x1e7c45084f9075a 0x16dc2bc815b0f2a 0x340cc80250912))) (q (q (w 0x8f42ac80a300ce 0x122400c836500b2 0x4c006802501a6 0x26400a802d00ca) (w 0x12c01688b90096 0x4e04c84890032 0x20cc42986790739 0xb61d78a1d00e6)) (q (w 0x2edc00780ed0e71 0x9400a825f0ace 0xb4371404b801a 0x12c01a802d8af2) (w 0x45a02cc0130912 0x99c11e80871766 0x542db81e714e6 0x16400ac00d004a)))) (q (q (q (w 0x100c50340598026 0xfe41d780658802 0x16400a80e90dc6 0x4c244804b006a) (w 0x12240258035034a 0x122402588bd0026 0x12c01a88b90026 0xae200ac4890026)) (q (w 0x12c01a80598af2 0x4e00980150912 0x56009800319d5 0x1e541fc80650059) (w 0xb0c178802d8af2 0x540488781043a 0xc01a800d004a 0xd402c84890026))) (q (q (w 0x3624480130006 0x4e037851b08f5 0x3dc4478877001d 0x2da400980d501f2) (w 0x304a009c519037e 0x14b200acb6913b2 0x124a012c3ad006e 0x93201bc3a108de)) (q (w 0xa8c2e4804b8296 0x2cc447e4059806e 0x1ce15382a30376 0x225c01b82b10499) (w 0x18340398ae50c86 0x3640c8818d025a 0x9443c24073859e 0x15bc3dc407b801a)))))) (q (q (q (q (q (w 0x9635280248103 0x1474043c00d0b71 0x14bc4a586d08113 0xc4134828b141e) (w 0x24624e851d0616 0x19241e785a50541 0x232a04cc00d093a 0x11a04fc1890012)) (q (w 0xa22050c0090ae2 0x127c35480a394ce 0x4c03085ae815b 0x1cec3c5812f0a7a) (w 0x4e2b78289104e 0x22404080ad0392 0x82c2b440ad88d2 0xcb40978271032e))) (q (q (w 0x20443b888070e76 0x2ce2b78289023a 0xeb4354828f104d 0x2cc40388190e76) (w 0x2042b7811d12fe 0x11a4044849f015a 0x127c05140ad8eae 0x82c08940a38112)) (q (w 0x2064413832d041e 0xa244bf8811100e 0x1d5c040849f0ade 0x2b42408ab70146) (w 0xa22036c06d0112 0x299c19140a38796 0x153c4b980a30ce6 0x28e0068089093e)))) (q (q (q (w 0x15bc0098887100d 0x22404080a30392 0x9c49a401380da 0x206006813f08c2) (w 0x1182051c40f0529 0x2a0c0068a8101fe 0x16457240ad8102 0x2b2059c63b0cf2)) (q (w 0x127c28c828905ae 0x4e044806d0026 0x299c267833f1555 0x1464044849f0026) (w 0x211410940138eae 0x1840418231004a 0x1dc43f68807103e 0x19dc2b780618226))) (q (q (w 0x4e0098089093e 0x1b625184a51391 0x26ea009c0130ead 0x11cc5b4827101aa) (w 0x2414440ad825e 0x1b22009c63f0026 0x55c16240bd801a 0x316200841f0916)) (q (w 0xa9405e8c0900c1 0x44a030c00d0112 0x1bc46280cd833e 0x343d583d10c52) (w 0x2f43da83ad119e 0x34e00987ab0f5e 0x3a06ec00d0da5 0x38634f80df90fa))))) (q (q (q (q (w 0x329c2ef40f7801a 0x1cc409780dd0226 0x3fe0068c0881fb 0x4340cb846904e1) (w 0x203400b8737173a 0x20c31483ad0eda 0x8c44414103801a 0x2e6c2c487e903b6)) (q (w 0x382081c1030fce 0x40c00683d10902 0xe1c00683d11502 0x38604480ff0226) (w 0x2dc444d82cf0fdd 0x1a0c33d88530d9a 0x263406a80f509ce 0x40c07b8469156e))) (q (q (w 0x15c400c83d11502 0x22407080ff0226 0x2f406980610026 0x4a436b40e1801a) (w 0x23c17188cb01aa 0x3de65381db0462 0x3dc083c0ff0225 0x2f407088011006)) (q (w 0x27c009808901a6 0x34e2b9805c813f 0x4c069809f10d1 0x21a2030c09f00c2) (w 0xf4400c409f81a6 0x2f4284877f0c52 0x2eb43df87c30026 0x28400680610056)))) (q (q (q (w 0x18447680610f9a 0x18624d82fa8027 0xb52050c00d1495 0x2d3c57840d381b2) (w 0x37e00680de81c3 0x201c07bc00d058d 0x102c2fa410d903e 0x466138816e822f)) (q (w 0x49645f80410035 0x1eaa093c1bf1995 0x214c14c412d8a6e 0x3433c88ff0d06) (w 0x4ce0e181b68263 0x14b209ec519045d 0x1a0c35788471256 0x44c46282310036))) (q (q (w 0x343b087b11812 0x2f409687b50026 0x14c09182bc829f 0x118c5ce81a300aa) (w 0x1c8c007836b0102 0x12c46654053801a 0x46439b4123810e 0x8a0a8cb9d0233)) (q (w 0x14542d982f30346 0x1662011c75d00d6 0x8c10e406b887a 0x3e43044023873e) (w 0xbcc0ff8b9d00a6 0x44c39185150b66 0x302403586a90eba 0x28a029c00d0026))))))) (q (q (q (q (q (q (w 0x14544c040f98976 0x3e426081b511fa 0xf4c0298231010e 0x1aa43ae80230c52) (w 0x22424f812300d6 0x302408980950106 0x3405e814f0026 0x11a455b80aa8047)) (q (w 0x2e7407380d080a7 0x24bc09482628157 0x14c055808100f6 0x241416784d109ae) (w 0x20c00a811280a7 0x14e256805300de 0xb5c007836d09d9 0x14e28e801700a6))) (q (q (w 0x2adc5f681c90b51 0x494357407b88d2 0x8c44cf852d1026 0xeb408380d18106) (w 0x14e00984c700a6 0x12bc00780850029 0x20cc2aa809281f3 0x185406a8b710b2e)) (q (w 0x135c2348ab7087a 0x2ac1468093801a 0x44c44580830e2e 0x2034410800f01f2) (w 0x8741d683a7002e 0x24a07cc13309ae 0x2ac146802f066e 0x44c44580830e2e)))) (q (q (q (w 0x2084007836d024e 0x4cc26b8017101a 0x18a2049c00d0026 0x244c00a80a300de) (w 0x5da00ac00d037e 0xdd41b383dd0cba 0xe6442384930676 0x19ac341804503aa)) (q (w 0x128c1e98125001e 0x20c11880d101ee 0x3e404980150226 0x53c00980530266) (w 0x5626b8023017a 0x223c029c06f1681 0xb3c02b80d50452 0x5c482800f052a))) (q (q (w 0x1052049c1bf0a42 0xe6c20e866b0bfa 0x2ae00683ad020a 0xc94051809300a6) (w 0x14840df84af0416 0x542049c013093e 0x20343b68469156e 0x2e7407381188147)) (q (w 0x290a07cc80d0eda 0x1ca082c2b7125e 0x204082407381ae 0x4c26880a301f2) (w 0x5404981130106 0x35e0a780bd0046 0x44c06b83ad01a1 0x2f40a784c70126))))) (q (q (q (q (w 0x2ca049c0150046 0x1cc1158b711066 0x1c5c16780451286 0x20343918821020a) (w 0x1ce04182790eda 0x1a0c059c985181d 0x8c406884a3024a 0x222c0418073075a)) (q (w 0x24c24f83550226 0x53c0098023002a 0xbe200ac34f017a 0x18ec31685830a82) (w 0x1d7408d82c9013a 0x1f9c0ed87e90d52 0x13440354023801a 0x3024089802300d7))) (q (q (w 0x155c1224023801a 0x167c52283f508d6 0x1b3449384c71136 0x44c31e864106aa) (w 0xb3c10784f9013a 0x127c3f380230fde 0x1d943f487e50112 0x4c05e8015069e)) (q (w 0x2b40894015829e 0x40c3b6880d1042 0xf44003807b0e6e 0x8e00983150122) (w 0xc7418f843d0ecd 0x1bc04180cc80e7 0x8c43e82b701ee 0x2441e88a81017a)))) (q (q (q (w 0x8e006801300e6 0x24600986a90b19 0x4c04884d10d7d 0x1ee03d80a28123) (w 0x9e006813f004d 0x2a4052803b0116 0x31405a87170332 0x1a0c1ce839f074e)) (q (w 0x8a411580690256 0xb3c68089430dea 0x2034410872301f2 0xdc408980830eda) (w 0x494341839c8077 0xeb411880d10946 0x19c4191803b00d3 0x3fc089808300f6))) (q (q (w 0x244044801904f2 0x53c00a8023017a 0x1004447403b801a 0xb3c02b8229115e) (w 0x2fb202bc821056e 0x14c02b83ad1206 0x6fc290801908d2 0x25cc2a58c3080a7)) (q (w 0x244c192833100a6 0x34268831d06aa 0xdc062849080a7 0x8ac0958683073a) (w 0x208439182cf1286 0x15e041876d101a 0x15c1d680651939 0x229430340578106)))))) (q (q (q (q (q (w 0x18ec13e82fb0292 0x6bc09585830d36 0x78c4a186870456 0x20843918201059e) (w 0x20c3b6880d102a 0x1a4006805708d2 0xcdc02981130106 0x22405e80910076)) (q (w 0x8c00c82790026 0x22ba011c14f002a 0x163423484810b12 0x3fc20e81130462) (w 0x13c579403b8de6 0x1a1c32f826d035e 0x11ac0f181530396 0x226c2cf8cd908de))) (q (q (w 0x1a4c3668927112e 0x18f432086430c5a 0xb3c15d809d0c76 0x2f43f4803b0fde) (w 0x22401187e70fca 0x4c2be814f002a 0x4a434082b4802b 0x1534230824f0aaa)) (q (w 0x89a011c00d09be 0x5ac0ef80970482 0xee03c807f026a 0x17d42da88a304d5) (w 0x271c0b683770482 0x157c0f089f2809f 0x4d406c817c80a7 0x23c15182a7026e)))) (q (q (q (w 0x20040ed826505c6 0x329c11887110112 0x1da46048113012a 0x4c00688030ffe) (w 0xd3c00a80bd0f5e 0x16f455b867080af 0x8a4377810f06ae 0x329c0ed89431a02)) (q (w 0x202408982cf01fa 0x20043f1813d01ba 0x30d2032c00d0112 0x250c35f82c909a2) (w 0x44c653823103b6 0x224400855f01fe 0x734136885080d3 0xf8c1d483a30396))) (q (q (w 0x6fc2ac8aca80f7 0x3c4089408b8a42 0x1ec4b482290116 0x1554377868907ae) (w 0x25942cf837308d2 0x190431686cd124e 0xb3c04e863b0c7a 0x200c034880913a6)) (q (w 0x15f4044880100ca 0x343f187ff0f5e 0x56009801500ae 0x2b7202bc5770f1d) (w 0x5400985770092 0x15e00a805680cb 0x3411c81f30049 0x1ee381832280d3))))) (q (q (q (q (w 0x22e0068a91093d 0x147412c8a6900f5 0x5b43c1882c80f7 0x220c41988ff09b6) (w 0x23e00680250d76 0x16d42ff814b16b5 0x3041bb89c704a6 0x882048c237025e)) (q (w 0xf4c00780851202 0x24406a84150832 0x7e4392812f011e 0x14542d982c905e6) (w 0x1aa43ae8371047a 0x1e6c29089cf14d2 0x1d7c3cf80690dc6 0x22c03d879d0afa))) (q (q (w 0x342bb80130092 0x20c0ac8024810b 0x1e7404281130462 0x1e7c5a7808b00f6) (w 0x15dc3ca875f0092 0x5402b80130afa 0x1202bc34f00ca 0x13f45f6834508d6)) (q (w 0x10c4098801f11fa 0xfec04180d10462 0xf040a34005859e 0x11844c98043156e) (w 0x105403780bb01de 0x145c00783d301ee 0x29442cf4043801a 0x131c0e786a70d9a)))) (q (q (q (w 0x1e7427c82cf0b32 0x22c53489cf0086 0x1b8c00281130a42 0x1e943cf8b4f00d2) (w 0x1e543c7875f0092 0x5402b80650afa 0x161a785770026 0x2ec54d84690bd5)) (q (w 0x1d9c4c981291142 0x35425585970ac2 0xf4408a81550cde 0x251a021c00d0d42) (w 0x1c1c02bc99301b6 0x10c20e8441159a 0x3402e83d1025a 0x24cc13d80508087))) (q (q (w 0x165c23480070aaa 0x35400784ab10fa 0xf4408a81550cde 0x20841678017093a) (w 0xbda00bc00d062a 0x1c5c028c9930252 0xb3c00b8441159a 0x3418a83d11042)) (q (w 0x2a6c067800e802f 0x1d9c4c981290176 0x35425585970ac2 0x12741e881150cde) (w 0x15c38e4065801a 0x19420e8441159a 0x3418a83d10052 0x15e0aa80648053))))))))) (q (q (q (q (q (q (q (q (w 0x4a43228281138d 0x2b3460789930d06 0x44c0148057083a 0xf4400b83ad1476) (w 0x173c4a44017801a 0x1d9c36a827b1326 0x15542b0859f00c2 0xf4433784ab0b2e)) (q (w 0x1c32014c00d059e 0xa42208acd00a2 0x5c3f782cf0576 0xc5424e80bd0086) (w 0x541e8805d0d42 0x5e0068013000a 0x193a028c47d0135 0x249c0288257061e))) (q (q (w 0x1bcc20e8c0f0cfa 0x13c053807680a3 0x25cc09488a10706 0x1d7c3cd846108be) (w 0x165a030c00d0452 0x13c2008aed098e 0x1841e485450076 0x1aec234846b08de)) (q (w 0x56c05b84f91896 0x21bc3af879b093a 0x1e7c02887a5059e 0x2d3c00c89110f1e) (w 0xc6c33d40618f2a 0x11a40e38bed0aaa 0x1b042d2846080cb 0xda42764069801a)))) (q (q (q (w 0xf5c007848f0646 0x145c04c806500d2 0x1e3c3d282cf0f3e 0xcdc4f740658a42) (w 0x50c5768201098e 0xec02780e30802 0x11ac23780230792 0x13e462586bb08d2)) (q (w 0x1d7c3cd806502b6 0x1e7c02887a5059e 0x148403c807f0f1e 0x6448882850226) (w 0x1d2011c795169e 0x1274030815b083a 0x1443d282cf0046 0x15e43c787950f3e))) (q (q (w 0x5400b8019017a 0x1b8a00bc013000a 0xebc28c84cd1082 0xc3ca839f169e) (w 0x327c3548aac8047 0xee0068325065a 0x105420c83cb16e9 0xf44086404f801a)) (q (w 0x20c04f85e510d2 0x15dc00180ff0226 0x1c5a028c003116e 0xc9410187110156) (w 0x45420d8a8d0882 0x641e880730066 0x20c06a80e901b6 0x15dc0288c090226))))) (q (q (q (q (w 0x15ac3114061801a 0x2502032c7af1012 0x3dc02187230506 0xfc094820300ca) (w 0x126424e8993151a 0x1a8418a80730066 0x228c34a861b07a2 0x15e42fa85f90032)) (q (w 0xc041806102e2 0x15dc0288c090226 0x110408a4043801a 0x3a406d80190e1a) (w 0x27b44e5406181aa 0x4a410181db02da 0x12744c98a8d007e 0xc5403980330932))) (q (q (w 0x44c00183d10d42 0x19600687ab1812 0x194034c5790031 0x1442bb804300c2) (w 0x14600187568087 0x214c2348a4b02dd 0x754098866b0926 0xdac07f8113050a)) (q (w 0x105419283d3001e 0x1e5454c804f0832 0x18600680230006 0x14402480d5069e) (w 0x19602180030f32 0x404195801101f5 0x5ec11a83d30cae 0xc9419d83750a22)))) (q (q (q (w 0x199c1ee81d50732 0x4c42fc8493092a 0x3fc089828516e2 0x1e6c3ca83fb00c2) (w 0x144011857d0092 0x19402180030f32 0x1744344051869e 0x186001804300a2)) (q (w 0x302408982851221 0x17400c80610046 0x10c3cc879500a2 0x2822011c00d0006) (w 0x64c01140438ac2 0x242bc80468047 0x1f2030c2b900a3 0x80c4c84065864a))) (q (q (w 0x9fa037c75b09ee 0x1a203ac0230006 0x1a601188d3062a 0x107403cc37f0d31) (w 0x20424c8a3f184e 0x1a841e8800702e6 0x1c7c46988bd00e6 0xc034875b051e)) (q (w 0x8c3aa874503b6 0x1d2c3a7891d001a 0x30240898023007e 0x1a6006857700ea) (w 0x19ba03ac3190d6d 0x34231407b896a 0x216006896c80ff 0x2a62045c00d1325)))))) (q (q (q (q (q (w 0x34567408f801a 0x24e0068a0a8123 0x2ff204bc00d17b5 0x3434b4099801a) (w 0x28e00688c08137 0xab2052c00d18a1 0x3405f40a7801a 0x2ae00684348153)) (q (w 0x28fa056c00d09b1 0x3431340b5801a 0x2ee0068628816f 0x25205fc00d03e1) (w 0x3430a4095801a 0x31600686208183 0x5ca017c00d005d 0x1794034400d801a))) (q (q (w 0x33610681c480d3 0x44a067c20d1919 0x2402340d18476 0x1d0c0288068808f) (w 0x1d12011c0230006 0x8c3d387af000a 0x35e011811e80d3 0x1eba032c1b500c9)) (q (w 0x37601187a7002e 0x38e4018a3b0fc5 0x81a077c31f050d 0xc5401a40f989f2) (w 0x37606e874481fb 0x13dc44b82190c9d 0x3fe65484310c86 0x1af423484f70a85)))) (q (q (q (w 0x3fe07f82c904ae 0x234a06bc0d701b9 0x5a06ec0230026 0x15e407e41018046) (w 0x3f606e857704f2 0x1d3c3aa80ff0e95 0x36c4e341038e8e 0x107422081290e12)) (q (w 0x1a840038057001a 0x142410d802304f2 0x15dc13c88bb0e8e 0x1f0c07e808901ba) (w 0x2445d40578046 0x15e011827900ae 0x41601180170eb5 0x2692080c10100ad))) (q (q (w 0xa41af841d00f2 0x11a4350851f0932 0x31ec4c8874b1896 0x22408282cf0202) (w 0x15c06e80fd0aee 0x9e42bc803501ae 0x1e400b875480f3 0xbba03cc0570046)) (q (w 0x2b34388808b0252 0x1a841e880290882 0x202445c80350e9e 0x9e4011807913a6) (w 0x22407e80d70aee 0x1794028805701ba 0x14619080ee8053 0x292202bc023052d))))) (q (q (q (q (w 0x9bc07c4079883a 0x1d0c002879881af 0x1601480230f22 0x1e443a180170f31) (w 0xe6a00bc0290046 0x3da032c21500ca 0x244400c80dd87a2 0x1efc3e18509175a)) (q (w 0xaf402a80208033 0x68c050807f05c6 0x15c007808106d6 0x2eb43e480f707a6) (w 0xc8c35487bf0f86 0x1d1c009808900a2 0x70c4fc40218046 0x1ac04a802100ab))) (q (q (w 0x4c002802b0c72 0x45a010c0230e8e 0x17240b8855705a6 0x4c401b40578322) (w 0x2bb204ac41d0296 0x15c04a401f803e 0x2440078709008a 0x7c20e82d1007a)) (q (w 0x1f3c27c885b045a 0x2eb448886390042 0x1f1c28480130056 0x1f243a387bf0f86) (w 0x1401187630f8a 0x332a010c08900d2 0x94422834d036a 0x41c0ed80c90462)))) (q (q (q (w 0x1d543a78753075a 0x8400a873f0e96 0x224011800500d2 0x5400c87c8800b) (w 0x41c00280170046 0x1d6c0818758802b 0x1d4c1d6820f0192 0x1d1c3a587550e9e)) (q (w 0x41c00a87450ea2 0x160118089000a 0x4c002800911a1 0x34404640138046) (w 0x5601480050572 0x1400bc575008d 0x10c01383228033 0xa54076800f0362))) (q (q (w 0xb2c25f8019149e 0x8c00980290572 0x15545324021800a 0x134422284690b2e) (w 0x3c09f802f00fe 0x138424c835f0d0a 0x186434a86cd12c6 0x13e401081b5069a)) (q (w 0x293c044895303b6 0x18c0b18015023e 0xb2c09d84bf0032 0x8c00980290572) (w 0x12a002c0bd000a 0xabc0024013806e 0x26c27484a0802b 0xbac062850f0902))))))) (q (q (q (q (q (q (w 0x1200cc0050282 0x18c4002402183ea 0x9e0a280048047 0x4e2014c1410009) (w 0x97c0024015802a 0xbe17280048057 0x1201ec2e90009 0x28ac002404385ce)) (q (w 0x12e0498004808f 0x1202bc0990009 0x323c0024063966a 0x236307800480d3) (w 0x12049c29b0009 0x28c002405b80b6 0x2660528004812b 0x1204dc76f0009))) (q (q (w 0x221400240a18152 0x29643c80048147 0x12054c0ab0009 0x14d400240ab90e6) (w 0x3461ff8004818b 0x12076c2df0009 0x132400240ef8786 0x3f60f6800481f3)) (q (w 0x1205fc0bf0009 0x534002400b8016 0xd7c2348098800b 0x1b603687e48203) (w 0x8742bc802d0f31 0x2f9a016c035117a 0x1d5a01dc1070076 0x41c067c49f019e)))) (q (q (q (w 0x3c04a875c820b 0xecc01d80c308aa 0x1ac3ca8049011e 0x943cc403b8cd6) (w 0xec06a81711066 0x1e6c3af82310036 0x15d401a81070ade 0x6e3cf87950eae)) (q (w 0x7f45e288c9008d 0x6c3c8802f0136 0x15d43ab803500d6 0xa142bb8743020a) (w 0x19200dc1070aee 0x18ec263884511fe 0x96118885d062e 0x85a00dc0890035))) (q (q (w 0x264392403b8222 0x2fb4239835f08d2 0x11e341866b174a 0x3c24984690129) (w 0xf4c047804f0262 0x2dc406a8575006a 0x2d3c07b804710a6 0x1e7c08387950092)) (q (w 0x8c416d86ba808f 0x1e9402387988093 0x41c1428089019e 0x6e00d85770e86) (w 0x3a00cc01900c5 0x107407c80050122 0x3a023c683181e 0x4a4052809300aa))))) (q (q (q (q (w 0x18e4023885302de 0xc3df8bad0f86 0x10743be80ec808f 0x46c056404f981e) (w 0x144354800f00ab 0x16c035803d000a 0x49434140638036 0x1fc43f9804f00cb)) (q (w 0x13e11880830aea 0x13c047c5750fc1 0x6c023808700c6 0xd141084093820e) (w 0x14b41ee84fb03a6 0x9424a84930762 0x4941d686830d5e 0x15bc40c8811100e))) (q (q (w 0x9608e82310106 0x41c00d80470126 0x15415b40478112 0xf400280510d52) (w 0x11c00d83e500d6 0x3a01ec04712fe 0x31404c80a300be 0x4c45f684691036)) (q (w 0x13e400f841d0122 0x1d8c3e387c30a12 0xfec04180030f9e 0x131c44b80b2803f) (w 0x6d410a861f0c3a 0x8c404183ad01da 0x23f406b88b0808f 0x6d407640518462)))) (q (q (q (w 0x202409286af00a2 0x11c3b487ff1002 0x20c2be801f0462 0x18e40278086803f) (w 0x1f200fc003003e 0x2aa023c1c30666 0x11a44e8807f00be 0x23405f853b0b3a)) (q (w 0x1f9c3f780a9001e 0x1b541fa84c7008e 0x1f8c3c6869b0d5e 0x28a023c00307d6) (w 0xb644de804d03ae 0x191445f809d10ba 0x1d943f28279008e 0xc1f587bf0fde))) (q (q (w 0x6c00f808f020e 0x7e01e8089020e 0x7c00180250c7d 0x7e04481070036) (w 0x2f9c44584b301d9 0x9340a5841d0e2e 0x2e2012c803101a 0xf2c15b8167149e)) (q (w 0x15c040804300ce 0x155c2d0846901ce 0x4a406080250b92 0x20cc0b8816f01aa) (w 0x1db440682fb0c76 0xc3e4822b0336 0x1a0c01b86d5020e 0x1c5a023c8211006)))))) (q (q (q (q (q (w 0x9340a5802501ea 0x964018037101a 0x1a0c0128cc9008d 0x8ac410876d101a) (w 0xde08380030f92 0x540eb800101d5 0x17b430582790146 0xb640588b311656)) (q (w 0xbec1bc817102de 0x191445f88531342 0x1fa43b6880d006e 0xc3e4822b1042) (w 0x12cc5f34001820e 0x56220888b01ea 0x1a0c42980d302e1 0x1c5c15180591662))) (q (q (w 0x70c0078045002a 0x8ac00080ed00b6 0x1fa43b6880d020e 0x200c00187c91042) (w 0x3b400a87168003 0xbf417f8cc9054e 0x1a0c012801d0c76 0x20340838001024a)) (q (w 0x1f2441087e90eda 0xfa41f2897f0006 0x41c00d803d003e 0x21740eb804c8003) (w 0x1c7c32288bf0146 0x10c402486af05b2 0x18c3ad84f901e2 0x247406487590242)))) (q (q (q (w 0x1d4439f82790e9e 0x8c404487530e96 0x1d5400d80030e8e 0x605e81070002) (w 0x8ac02c8cc905f5 0x5631d86790026 0x6440dd81dd042d 0xea00dc0d90c22)) (q (w 0x8ac595860b0376 0x741518b24803b 0x6c00986830c8a 0x2dc405880d90456) (w 0x20c00a883302de 0x2009c015108a 0xb6c44e4001802e 0xcb4066401788e6))) (q (q (w 0x4083851d093a 0x7600080d08037 0x7e386829d0f29 0x1254192841d0cdd) (w 0x96000810703aa 0x941cf8a250a11 0x199c3e188ed1176 0x275441986790bf2)) (q (w 0x1c243df87910e8e 0x1e62012c2cb020e 0x8c407f87110302 0x20c00080530016) (w 0x2d3c0644037820e 0xdc51d88ef0f46 0xde000800b020e 0x22dc01dc0010629))))) (q (q (q (q (w 0x1aa40534037806e 0x8a429986f906ae 0x2ec0c0839f075e 0x17404f83d10e36) (w 0x14c45b80830a32 0x14c47781070002 0x2d3a01bc001006e 0x1e64488839f144a)) (q (w 0x21a42bc82850f2a 0xb2c0838037006a 0x28ec02e4037804a 0xf608380010016) (w 0x15ec114803900b9 0x21fa022c1070002 0x1c6c3b880151066 0x20c2b980391022))) (q (q (w 0x114477884b00ba 0x560838001007a 0x1b5c07280a1080d 0x20cc0b681290073) (w 0x41c0058a1b0c76 0x22401282cb0002 0xf63ca870d01b6 0x1bac01e824b0af5)) (q (w 0x22dc00f80db030a 0x41c00a870d0f2a 0xdc00080250596 0x19e41538058802b) (w 0x5c40098833107a 0xa143ca87050f32 0x56c2bc875f0f36 0x5401a807706f6)))) (q (q (q (w 0xb2c0838089006e 0x14c0814013804a 0x27a200ac001020e 0x41c4c8800b0b0e) (w 0x1e438f401f8002 0xe40138029016a 0x7c2bd822907a2 0x446a80150eb6)) (q (w 0x1d3c3a582cb0112 0x1bfc0128743053a 0x7400988bd0026 0x3c433f88468027) (w 0x7e04180f6802b 0x6f4260854700d1 0xd6407d85cb010a 0x112c41f840d06b6))) (q (q (w 0x25c0d084eb05c2 0xc054801907a2 0xec0dc8563060a 0x400980fd005e) (w 0x11a44d540198112 0x4363835f0a3e 0x6ca012c1070106 0x424085855b03a2)) (q (w 0x5ec23a80cb14ca 0x9dc19586570caa 0x274c20e8011004a 0x3c1b887ff1012) (w 0xcc07b80970e62 0xf440948029004e 0xc01c80a900e6 0x17dc2f385f50d9a)))))))) (q (q (q (q (q (w 0x17e430d8041124e 0x2c1fd803f16e2 0x41c04180870a32 0x400980190112) (w 0x1a3c11684ca8023 0x73c66c81e30a56 0x249c4c1806d075a 0x2dc441986790bf2)) (q (w 0x42012c4f901b6 0x4c001832f01b6 0x1cb420e82be8023 0x4a4014809702da) (w 0x401c80a907a2 0x1fbc04480130006 0xc3f1832f0032 0x4600880db0026))) (q (q (w 0x41c041800101b9 0x4c001832f005f 0x4438687170e22 0x2992008c0870a32) (w 0x1b341f785c900ea 0x125c33d82dd045a 0x11cc60789df1896 0xa404b871f083a)) (q (w 0xc054803907a2 0x42be81070026 0x1d6c3a987510e7e 0x1d2c1d680890032) (w 0x1d3c0098003117a 0x22400c806f0eaa 0xde00980870a32 0xeb4038805d0069)))) (q (q (q (w 0x1e7c3cc8001020e 0x4401cc7950e0a 0x21c0018519006e 0x15cc01240118026) (w 0x9600185fb1096 0x2c012802f0e21 0x4c01f8001017a 0x640018869020e)) (q (w 0x22dc00980110112 0xe400880130006 0x235400980bd0006 0x4600880130006) (w 0x1cc1e8808b0065 0x64c00840198002 0x8427940118026 0x194c00d800f0646))) (q (q (w 0x424e80310e82 0x405740138a3a 0x9c007401b8022 0x4410280c70032) (w 0x3200cc8bb0002 0x1e0148001000e 0x1fba006c01f020d 0x1f9c4de89d1113a)) (q (w 0x41e8800b001a 0x38c197801b020e 0xdf2005c0bd020e 0x7e0418c9d0202) (w 0x2e0058007065d 0x37c0258385090d 0xf4406382690046 0x41898011040a))))) (q (q (w 0x22400580188043 0x1c9400f87948017 0x5200cc107002e 0x1e9400c8401169e) (w 0x41c3ce879f0036 0x2f4000805d006a 0x22400587990f22 0x408181068017)) (q (w 0x1c38f40158016 0x543ad8017117a 0x1d3c3a381070eaa 0x2f4044800b0ea6) (w 0xf4400687be800f 0x10941b0400b8002 0x41c005803501d2 0x2e3e187c90f9a))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,115),(1,1581239),(2,2072715),(3,136902084050976),(4,1761313),(5,614090802119094908725160575007),(8,152),(9,139103993258166),(14,183),(16,9298280538114858082460),(19,1269899),(21,12282388594),(22,1080981570528084000),(26,14362787926),(33,1548445),(46,118209714733110),(48,1490977),(50,874015893279261768013175840782),(61,1076485120008577138),(67,238),(68,235),(84,1917075),(91,63474287563835883835883534),(94,241),(112,871582329921244422996807303200),(119,846777345394131058),(126,16980295873),(131,46),(201,1581089),(270,16107307089),(322,100059182391311),(340,136355549462640),(452,118211594076295),(488,14430134386),(607,12886179873),(765,16644579424),(1076,16644751542),(1115,16644489294),(1130,16644489246),(1159,12953264273),(1309,34155069282441135797829663),(1319,12282175623),(1388,12953297049),(1481,9664061455)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568945 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (w 0x2c1548a3b116d 0x382005c007020e 0x8c43cd828500ca 0x402e80350f3e) (w 0x1e8c3cc8791020e 0x235405e800b000e 0x184003c01d000e 0x293c02180ee8017)) (q (w 0x1c25f80110522 0x1e000800b0056 0x3c005c0f30711 0x4405483d1000a) (w 0x3f400180010026 0x1ec0104005800e 0x456c80870882 0x1600280070022))) (q (q (w 0x36008890f000d 0x1400380030059 0x2f400680890326 0x2dc45b4005800e) (w 0x2c00780270bf6 0xc008800907a2 0x41c5c980890152 0x1c05e800d043a)) (w 0x1443480050002 0x70006 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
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
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1716 := (m.upC 33 0 [32, 41] (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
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
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2937 := (m.lowC 56 0 [57, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h59 h79 h86 h92 h95 h97 h103 h109 h112 h115 h125 h128
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u86 (R u82 Z902 82) 86)
  have u84 := (R u86 (R u82 Z906 82) 86)
  have u90 := (R u86 (R u82 Z910 82) 86)
  have u114 := (R u86 (R u82 Z912 82) 86)
  have u22 := (R u86 Z1076 86)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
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
  have good : Claims4 f s2568945 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4136 u112 112),(R u1 Z8 1),(R u1 Z8 1)⟩,(R u86 (R u82 Z1114 82) 86),(R u59 Z2180 59),Z3489⟩,⟨Z319,(R u59 Z1351 59),(R u109 Z2365 109),Z3763⟩,⟨Z565,(R (R Z1653 u92 92) u95 95),(R Z2778 u22 22),Z3920⟩,⟨Z783,(R u34 Z1924 34),(R u59 Z3074 59),(R Z4025 u112 112)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4164,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1178,Z2227,Z3553⟩,⟨Z401,Z1404,(R u34 (R u18 Z2551 18) 34),Z3817⟩,⟨(R Z614 u92 92),(R u98 Z1739 98),(R u127 (R u115 Z2850 115) 127),Z3941⟩,⟨(R (R Z825 u79 79) u112 112),Z2013,(R (R Z3200 u61 61) u64 64),Z4047⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),Z1216,Z2259,Z3617⟩,⟨(R u65 Z449 65),(R (R Z1495 u95 95) u125 125),(R (R u115 Z2644 115) u123 123),Z3857⟩,⟨(R u109 Z654 109),(R u34 Z1810 34),(R u59 Z2927 59),(R Z3963 u79 79)⟩,⟨(R u115 Z962 115),(R (R Z2058 u103 103) u112 112),Z3321,Z4068⟩⟩,⟨⟨Z244,Z1277,(R (R u109 Z2325 109) u125 125),Z3670⟩,⟨Z524,(R u86 Z1528 86),(R (R Z2724 u55 55) u61 61),Z3900⟩,⟨Z719,Z1855,Z2994,Z3985⟩,⟨(R Z1044 u22 22),(R u34 Z2132 34),Z3399,(R Z4103 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4140 u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u86 (R u82 Z1121 82) 86),Z2200,Z3496⟩,⟨(R (R Z348 u79 79) u103 103),(R Z1362 u31 31),(R u127 (R u109 Z2420 109) 127),Z3774⟩,⟨Z587,(R (R (R Z1657 u92 92) u95 95) u128 128),Z2787,Z3925⟩,⟨Z787,(R u98 Z1938 98),(R u59 Z3081 59),Z4031⟩⟩,⟨⟨(R u65 Z125 65),Z1182,Z2232,Z3579⟩,⟨Z405,Z1412,(R u115 Z2621 115),Z3829⟩,⟨Z618,Z1764,(R Z2882 u55 55),Z3946⟩,⟨(R u18 (R u1 Z833 1) 18),Z2017,Z3222,Z4051⟩⟩,⟨⟨(R u1 Z201 1),(R u86 Z1223 86),(R Z2271 u112 112),Z3632⟩,⟨Z462,Z1500,(R Z2670 u51 51),Z3868⟩,⟨Z671,(R u34 Z1815 34),Z2948,(R Z3967 u79 79)⟩,⟨(R u18 Z974 18),Z2064,Z3328,Z4075⟩⟩,⟨⟨Z288,(R (R Z1286 u81 81) u90 90),Z2329,Z3686⟩,⟨Z531,(R u86 Z1535 86),Z2736,Z3904⟩,⟨Z723,(R u109 Z1886 109),(R (R Z3015 u90 90) u114 114),(R Z3999 u112 112)⟩,⟨(R u86 Z1053 86),(R u98 Z2145 98),Z3439,(R Z4110 u103 103)⟩⟩⟩,⟨⟨⟨⟨Z88,Z4149,Z88,Z88⟩,(R (R Z1151 u31 31) u55 55),(R Z2217 u123 123),Z3506⟩,⟨Z369,(R (R (R Z1390 u92 92) u95 95) u123 123),(R (R Z2458 u47 47) u64 64),Z3800⟩,⟨Z592,(R u34 Z1714 34),(R u86 Z2794 86),(R Z3931 u112 112)⟩,⟨Z793,(R u98 Z1948 98),(R (R Z3118 u123 123) u128 128),Z4035⟩⟩,⟨⟨(R u65 Z129 65),Z1191,Z2240,Z3594⟩,⟨(R u1 Z417 1),Z1455,(R u115 Z2627 115),Z3841⟩,⟨Z624,(R u115 Z1782 115),(R Z2907 u128 128),(R Z3952 u112 112)⟩,⟨(R u18 Z891 18),Z2021,(R (R Z3226 u125 125) u128 128),Z4057⟩⟩,⟨⟨(R u1 Z212 1),Z1236,(R u109 Z2306 109),Z3639⟩,⟨(R (R Z509 u66 66) u90 90),Z1506,(R u115 Z2681 115),Z3877⟩,⟨Z690,(R u98 Z1829 98),(R (R Z2961 u123 123) u125 125),(R Z3973 u79 79)⟩,⟨(R u18 Z984 18),(R u109 Z2102 109),Z3341,(R Z4079 u103 103)⟩⟩,⟨⟨Z308,(R u18 Z1302 18),Z2344,Z3726⟩,⟨Z546,Z1542,(R Z2750 u125 125),Z3910⟩,⟨(R (R Z749 u31 31) u47 47),Z1905,(R u63 (R u59 Z3024 59) 63),Z4013⟩,⟨Z1063,(R u98 Z2154 98),Z3456,(R Z4115 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4160,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1158,(R Z2221 u123 123),Z3538⟩,⟨Z378,Z1395,Z2488,Z3808⟩,⟨Z604,(R u34 Z1720 34),(R u127 (R u115 Z2837 115) 127),Z3937⟩,⟨Z814,(R (R Z1982 u47 47) u55 55),(R (R (R Z3122 u92 92) u123 123) u128 128),(R Z4041 u112 112)⟩⟩,⟨⟨(R Z165 u2 2),Z1202,Z2252,Z3613⟩,⟨(R u65 Z441 65),(R (R Z1473 u31 31) u61 61),(R u115 Z2636 115),Z3850⟩,⟨(R Z643 u45 45),(R u34 Z1800 34),Z2912,Z3958⟩,⟨Z934,Z2029,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z4063⟩⟩,⟨⟨(R u65 Z233 65),Z1254,(R u109 Z2313 109),Z3649⟩,⟨Z517,Z1513,Z2706,Z3895⟩,⟨Z701,(R u98 Z1839 98),Z2978,(R Z3979 u79 79)⟩,⟨Z1037,(R Z2114 u97 97),Z3373,Z4095⟩⟩,⟨⟨Z315,Z1341,(R u109 Z2361 109),Z3758⟩,⟨Z558,(R (R Z1628 u31 31) u64 64),Z2755,Z3916⟩,⟨Z779,(R u34 Z1917 34),(R u63 (R u59 Z3037 59) 63),Z4019⟩,⟨(R u86 (R u82 Z1107 82) 86),(R u98 Z2163 98),Z3464,Z4121⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4137 u112 112),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u86 (R u82 Z1115 82) 86),(R u59 Z2190 59),Z3491⟩,⟨Z320,(R u59 Z1356 59),Z2374,Z3764⟩,⟨Z575,(R (R (R Z1654 u92 92) u95 95) u128 128),Z2781,Z3922⟩,⟨Z784,(R u98 Z1932 98),(R u59 Z3075 59),Z4026⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4165,(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z1179 u95 95),Z2228,Z3560⟩,⟨Z402,Z1406,(R u34 (R u18 Z2557 18) 34),Z3823⟩,⟨(R Z615 u92 92),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2859,Z3943⟩,⟨(R (R Z826 u79 79) u112 112),Z2014,(R (R Z3201 u61 61) u64 64),Z4048⟩⟩,⟨⟨(R (R Z191 u66 66) u84 84),Z1217,Z2265,Z3618⟩,⟨(R u65 Z450 65),(R (R Z1496 u95 95) u125 125),(R (R u115 Z2645 115) u123 123),Z3860⟩,⟨(R u109 Z663 109),(R u34 Z1811 34),(R Z2937 u61 61),(R Z3964 u79 79)⟩,⟨(R u115 Z963 115),(R (R Z2059 u103 103) u112 112),Z3323,(R Z4070 u112 112)⟩⟩,⟨⟨(R (R Z272 u2 2) u22 22),Z1280,(R (R u109 Z2326 109) u125 125),Z3680⟩,⟨Z525,Z1529,(R (R Z2726 u55 55) u61 61),Z3901⟩,⟨Z720,Z1868,Z2997,Z3987⟩,⟨(R Z1046 u22 22),(R u34 Z2134 34),Z3422,(R (R Z4105 u103 103) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4143,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u86 Z1126 86),Z2203,Z3498⟩,⟨(R (R Z352 u79 79) u103 103),Z1381,Z2446,Z3793⟩,⟨Z588,(R u34 (R u1 Z1663 1) 34),(R u86 Z2788 86),Z3926⟩,⟨Z790,(R u98 Z1942 98),Z3091,Z4032⟩⟩,⟨⟨(R u65 Z126 65),Z1187,Z2233,Z3582⟩,⟨Z406,Z1413,(R u115 Z2623 115),Z3830⟩,⟨Z619,(R Z1770 u51 51),(R (R Z2883 u55 55) u64 64),Z3947⟩,⟨(R u18 (R u1 Z836 1) 18),Z2018,Z3223,(R Z4053 u103 103)⟩⟩,⟨⟨(R u1 Z205 1),(R u86 Z1224 86),(R Z2275 u112 112),Z3633⟩,⟨Z472,Z1501,(R Z2671 u51 51),Z3873⟩,⟨Z677,(R u98 Z1826 98),Z2958,(R (R Z3969 u79 79) u103 103)⟩,⟨(R u18 Z981 18),(R u109 Z2091 109),Z3335,Z4076⟩⟩,⟨⟨(R u86 Z289 86),(R u18 Z1290 18),Z2341,Z3688⟩,⟨Z536,Z1536,Z2742,(R Z3906 u103 103)⟩,⟨Z735,(R u109 Z1887 109),(R (R Z3016 u90 90) u114 114),Z4007⟩,⟨(R u86 Z1057 86),(R u98 Z2148 98),Z3445,(R Z4111 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4151,(R u1 Z89 1),(R u1 Z89 1)⟩,(R (R Z1153 u31 31) u55 55),Z2218,Z3517⟩,⟨Z374,(R (R Z1391 u92 92) u123 123),(R (R Z2459 u47 47) u64 64),Z3801⟩,⟨Z595,(R u34 Z1715 34),(R u86 Z2795 86),Z3932⟩,⟨Z795,(R u98 Z1949 98),(R (R (R Z3119 u92 92) u123 123) u128 128),Z4036⟩⟩,⟨⟨(R u65 Z130 65),Z1192,Z2241,Z3595⟩,⟨(R u1 Z423 1),(R (R Z1469 u31 31) u61 61),(R u115 Z2630 115),Z3847⟩,⟨Z626,(R u115 Z1792 115),(R Z2909 u128 128),Z3953⟩,⟨(R (R u18 (R Z900 u2 2) 18) u22 22),Z2025,(R (R Z3227 u125 125) u128 128),Z4060⟩⟩,⟨⟨(R u65 Z225 65),Z1242,(R u109 Z2307 109),Z3641⟩,⟨(R (R Z510 u66 66) u90 90),Z1507,Z2690,Z3878⟩,⟨Z692,(R u98 Z1836 98),(R (R Z2964 u123 123) u125 125),(R Z3976 u79 79)⟩,⟨(R u18 Z985 18),(R u109 Z2103 109),Z3351,Z4081⟩⟩,⟨⟨Z309,(R u18 Z1303 18),Z2345,Z3729⟩,⟨Z547,(R u86 Z1546 86),(R Z2751 u125 125),Z3913⟩,⟨(R (R Z750 u31 31) u47 47),(R u34 Z1906 34),(R u63 (R u59 Z3025 59) 63),Z4015⟩,⟨Z1065,(R u98 Z2157 98),Z3460,Z4116⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4161,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1161,(R Z2222 u123 123),Z3540⟩,⟨Z386,Z1399,(R Z2512 u51 51),Z3809⟩,⟨Z606,(R u34 (R Z1729 u2 2) 34),(R u127 Z2841 127),Z3938⟩,⟨Z815,(R (R Z1983 u47 47) u55 55),Z3177,Z4042⟩⟩,⟨⟨Z172,(R u86 Z1210 86),Z2253,Z3614⟩,⟨(R u65 Z443 65),Z1478,(R u115 Z2639 115),Z3854⟩,⟨(R u109 Z651 109),(R u34 Z1801 34),(R u59 Z2914 59),Z3959⟩,⟨(R Z941 u51 51),Z2031,Z3317,Z4064⟩⟩,⟨⟨(R u65 Z237 65),Z1259,(R u109 Z2315 109),Z3651⟩,⟨Z518,Z1516,Z2710,Z3896⟩,⟨Z702,(R u98 Z1840 98),Z2984,(R Z3980 u79 79)⟩,⟨Z1038,Z2117,Z3380,Z4097⟩⟩,⟨⟨Z316,(R u59 Z1345 59),(R u109 Z2362 109),Z3759⟩,⟨(R Z559 u79 79),(R (R Z1629 u31 31) u64 64),Z2756,Z3917⟩,⟨Z780,(R u34 Z1918 34),(R u59 (R Z3042 u51 51) 59),Z4020⟩,⟨(R u86 (R u82 Z1108 82) 86),Z2170,Z3465,Z4122⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4138 u112 112),(R u1 Z11 1),(R u1 Z11 1)⟩,(R u86 (R u82 Z1119 82) 86),(R Z2192 u47 47),Z3493⟩,⟨Z329,(R u59 Z1357 59),Z2375,Z3765⟩,⟨Z585,(R (R (R Z1655 u92 92) u95 95) u128 128),Z2782,Z3923⟩,⟨Z785,(R u98 Z1936 98),(R u59 Z3079 59),Z4029⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4166,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1180 u95 95),Z2229,Z3561⟩,⟨Z403,Z1407,(R u34 (R u18 Z2560 18) 34),Z3826⟩,⟨(R Z616 u92 92),Z1746,(R (R Z2880 u55 55) u64 64),Z3944⟩,⟨(R (R Z827 u79 79) u112 112),Z2015,Z3220,Z4049⟩⟩,⟨⟨Z194,Z1218,Z2269,Z3619⟩,⟨(R u65 Z452 65),(R (R Z1497 u95 95) u125 125),(R (R u115 Z2646 115) u123 123),Z3861⟩,⟨(R u109 Z664 109),(R u34 Z1813 34),Z2946,(R Z3965 u79 79)⟩,⟨(R (R Z964 u81 81) u84 84),(R (R Z2061 u103 103) u112 112),Z3325,Z4071⟩⟩,⟨⟨Z275,(R (R Z1282 u81 81) u90 90),(R (R u109 Z2327 109) u125 125),Z3682⟩,⟨Z529,Z1530,Z2729,Z3902⟩,⟨Z721,(R Z1874 u45 45),Z3003,(R Z3993 u103 103)⟩,⟨(R Z1048 u22 22),(R u34 Z2135 34),Z3427,(R Z4106 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4145,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1129,Z2205,Z3500⟩,⟨Z353,(R (R Z1388 u92 92) u95 95),Z2450,Z3794⟩,⟨Z590,(R u34 (R u1 Z1666 1) 34),(R u86 Z2789 86),(R Z3928 u103 103)⟩,⟨Z791,(R u98 Z1943 98),(R Z3097 u64 64),Z4033⟩⟩,⟨⟨(R u65 Z127 65),Z1189,Z2235,Z3589⟩,⟨(R u1 Z408 1),Z1418,(R u115 Z2624 115),Z3831⟩,⟨Z620,(R u115 Z1780 115),(R (R Z2884 u55 55) u64 64),(R Z3949 u103 103)⟩,⟨(R u18 (R u1 Z838 1) 18),Z2019,(R (R Z3224 u125 125) u128 128),Z4054⟩⟩,⟨⟨(R u1 Z206 1),Z1228,(R u109 Z2303 109),Z3635⟩,⟨Z486,Z1503,(R u115 Z2678 115),Z3874⟩,⟨Z679,(R u98 Z1827 98),(R (R Z2959 u123 123) u125 125),(R Z3970 u79 79)⟩,⟨(R u18 Z982 18),Z2093,Z3337,Z4077⟩⟩,⟨⟨(R u86 Z293 86),(R u18 Z1297 18),Z2342,Z3716⟩,⟨Z541,(R u86 Z1540 86),(R Z2747 u125 125),Z3907⟩,⟨(R (R Z747 u31 31) u47 47),(R u109 Z1898 109),(R (R Z3017 u90 90) u114 114),Z4009⟩,⟨(R u86 Z1058 86),(R u98 Z2151 98),Z3447,(R Z4112 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4158,(R u1 Z92 1),(R u1 Z92 1)⟩,(R (R Z1154 u31 31) u55 55),(R Z2219 u123 123),Z3521⟩,⟨Z375,(R (R (R Z1392 u92 92) u95 95) u123 123),(R (R Z2460 u47 47) u64 64),Z3803⟩,⟨Z596,(R u34 Z1716 34),(R u86 Z2799 86),Z3935⟩,⟨Z796,Z1955,(R (R (R Z3120 u92 92) u123 123) u128 128),(R Z4038 u103 103)⟩⟩,⟨⟨Z158,Z1199,Z2242,Z3596⟩,⟨(R u65 Z437 65),(R (R Z1470 u31 31) u61 61),(R u115 Z2632 115),Z3848⟩,⟨Z630,(R (R Z1794 u97 97) u103 103),(R Z2910 u128 128),Z3956⟩,⟨Z917,Z2026,(R Z3228 u125 125),Z4061⟩⟩,⟨⟨(R u65 Z231 65),Z1247,(R u109 Z2309 109),Z3642⟩,⟨Z512,Z1510,(R (R Z2699 u84 84) u114 114),Z3879⟩,⟨Z694,(R u98 Z1837 98),Z2965,(R Z3977 u79 79)⟩,⟨(R u18 Z986 18),Z2106,Z3352,(R Z4085 u112 112)⟩⟩,⟨⟨Z310,(R u18 Z1305 18),Z2348,Z3745⟩,⟨Z548,Z1606,(R Z2752 u125 125),Z3914⟩,⟨Z777,(R u34 Z1910 34),(R u63 (R u59 Z3030 59) 63),Z4017⟩,⟨Z1069,(R u98 Z2158 98),Z3462,Z4119⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4162,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1176 u95 95),Z2223,Z3542⟩,⟨Z388,Z1400,(R u115 Z2525 115),Z3813⟩,⟨(R Z612 u92 92),(R u98 Z1735 98),(R u127 (R u115 Z2843 115) 127),Z3939⟩,⟨Z817,(R (R Z1984 u47 47) u55 55),(R (R Z3198 u61 61) u64 64),Z4045⟩⟩,⟨⟨Z176,(R u86 Z1211 86),Z2257,Z3615⟩,⟨(R u65 Z446 65),Z1479,(R (R u115 Z2641 115) u123 123),Z3855⟩,⟨Z652,(R u34 Z1802 34),(R u59 Z2916 59),Z3960⟩,⟨Z960,Z2053,Z3318,Z4065⟩⟩,⟨⟨(R u65 Z238 65),Z1273,(R u109 Z2317 109),Z3661⟩,⟨Z519,Z1519,(R (R Z2721 u55 55) u61 61),(R Z3897 u79 79)⟩,⟨Z713,(R u98 Z1841 98),Z2989,Z3981⟩,⟨Z1039,(R u34 Z2128 34),Z3395,Z4099⟩⟩,⟨⟨Z317,Z1349,(R u109 Z2363 109),Z3761⟩,⟨(R Z560 u79 79),(R (R Z1630 u31 31) u64 64),Z2767,Z3918⟩,⟨Z781,(R u34 Z1922 34),Z3071,(R Z4022 u103 103)⟩,⟨(R u86 (R u82 Z1109 82) 86),(R u59 Z2178 59),Z3467,Z4123⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4139 u112 112),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u86 (R u82 Z1120 82) 86),Z2198,Z3495⟩,⟨Z332,(R u59 Z1361 59),(R Z2381 u112 112),Z3773⟩,⟨Z586,(R (R Z1656 u95 95) u128 128),(R u86 Z2783 86),Z3924⟩,⟨Z786,(R u98 Z1937 98),(R u59 Z3080 59),Z4030⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4167,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1181 u95 95),Z2230,Z3572⟩,⟨Z404,Z1411,(R u34 (R u18 Z2561 18) 34),Z3827⟩,⟨(R Z617 u92 92),Z1751,(R (R Z2881 u55 55) u64 64),Z3945⟩,⟨(R (R Z828 u79 79) u112 112),Z2016,Z3221,Z4050⟩⟩,⟨⟨(R u1 Z195 1),(R u86 Z1222 86),(R Z2270 u112 112),Z3620⟩,⟨Z459,(R (R Z1499 u95 95) u125 125),Z2647,Z3866⟩,⟨(R Z665 u79 79),(R u34 Z1814 34),Z2947,(R Z3966 u79 79)⟩,⟨(R u18 Z972 18),(R (R Z2062 u103 103) u112 112),Z3327,Z4074⟩⟩,⟨⟨(R u86 Z287 86),(R (R Z1285 u81 81) u90 90),(R (R u109 Z2328 109) u125 125),Z3684⟩,⟨Z530,(R u86 Z1534 86),Z2732,Z3903⟩,⟨Z722,(R Z1877 u45 45),(R (R Z3013 u90 90) u114 114),Z3995⟩,⟨(R u86 Z1051 86),(R u34 Z2137 34),Z3434,(R Z4109 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4147,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R Z1150 u31 31),Z2211,Z3505⟩,⟨Z362,(R (R (R Z1389 u92 92) u95 95) u123 123),(R (R Z2456 u47 47) u64 64),Z3799⟩,⟨Z591,(R u34 (R u1 Z1669 1) 34),Z2793,Z3929⟩,⟨Z792,(R u98 Z1944 98),Z3111,Z4034⟩⟩,⟨⟨(R u65 Z128 65),Z1190,Z2236,Z3591⟩,⟨(R u1 Z411 1),Z1447,(R u115 Z2626 115),Z3832⟩,⟨Z621,Z1781,(R Z2906 u128 128),Z3950⟩,⟨(R u18 (R u1 Z840 1) 18),Z2020,(R (R Z3225 u125 125) u128 128),(R Z4056 u112 112)⟩⟩,⟨⟨(R u1 Z211 1),Z1235,(R u109 Z2304 109),Z3637⟩,⟨Z498,Z1504,(R u115 Z2679 115),Z3875⟩,⟨Z681,(R u98 Z1828 98),(R (R Z2960 u123 123) u125 125),(R (R Z3972 u79 79) u112 112)⟩,⟨(R u18 Z983 18),(R u109 Z2096 109),Z3339,Z4078⟩⟩,⟨⟨Z300,(R u18 Z1299 18),Z2343,Z3725⟩,⟨Z542,(R u86 Z1541 86),(R Z2748 u125 125),(R Z3909 u112 112)⟩,⟨(R (R Z748 u31 31) u47 47),(R (R Z1901 u97 97) u103 103),(R u63 (R u59 Z3019 59) 63),Z4011⟩,⟨(R u86 Z1059 86),(R u98 Z2152 98),Z3452,(R Z4113 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4159,(R u1 Z99 1),(R u1 Z99 1)⟩,(R (R Z1155 u31 31) u55 55),(R Z2220 u123 123),Z3536⟩,⟨Z377,(R (R Z1393 u95 95) u123 123),(R Z2461 u64 64),Z3806⟩,⟨Z598,(R u34 Z1719 34),(R u127 Z2834 127),Z3936⟩,⟨Z797,(R (R Z1979 u47 47) u55 55),(R (R Z3121 u92 92) u123 123),Z4039⟩⟩,⟨⟨(R Z164 u2 2),Z1200,Z2247,Z3602⟩,⟨(R u65 Z440 65),(R (R Z1471 u31 31) u61 61),(R u115 Z2633 115),Z3849⟩,⟨Z632,Z1799,(R Z2911 u128 128),Z3957⟩,⟨Z922,Z2028,(R u127 Z3260 127),Z4062⟩⟩,⟨⟨(R u65 Z232 65),Z1248,(R u109 Z2311 109),Z3644⟩,⟨Z513,Z1512,Z2700,Z3881⟩,⟨Z695,(R u98 Z1838 98),Z2972,(R Z3978 u79 79)⟩,⟨Z1023,(R u109 Z2109 109),Z3359,Z4093⟩⟩,⟨⟨Z314,(R u18 Z1306 18),(R Z2351 u45 45),Z3756⟩,⟨Z554,Z1617,Z2753,Z3915⟩,⟨Z778,(R u34 Z1911 34),(R u63 (R u59 Z3031 59) 63),Z4018⟩,⟨(R u86 (R u82 Z1103 82) 86),(R u98 Z2160 98),Z3463,Z4120⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4163,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1177 u95 95),Z2224,Z3543⟩,⟨Z400,Z1401,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3816⟩,⟨Z613,(R u98 Z1736 98),(R u127 Z2847 127),(R Z3940 u79 79)⟩,⟨Z820,Z2011,(R (R Z3199 u61 61) u64 64),Z4046⟩⟩,⟨⟨Z185,(R u86 Z1212 86),Z2258,Z3616⟩,⟨(R u65 Z447 65),Z1490,(R (R u115 Z2642 115) u123 123),Z3856⟩,⟨(R u109 Z653 109),(R u34 Z1803 34),Z2921,(R Z3961 u79 79)⟩,⟨(R u115 Z961 115),Z2056,Z3319,(R Z4067 u103 103)⟩⟩,⟨⟨(R u65 Z239 65),Z1274,(R (R u109 Z2323 109) u125 125),Z3665⟩,⟨Z522,(R Z1526 u22 22),(R (R Z2722 u55 55) u61 61),Z3898⟩,⟨Z718,Z1852,Z2992,Z3983⟩,⟨Z1043,(R u34 Z2131 34),Z3397,Z4101⟩⟩,⟨⟨Z318,(R u59 Z1350 59),(R u109 Z2364 109),Z3762⟩,⟨(R Z564 u79 79),(R (R Z1631 u31 31) u64 64),(R Z2776 u22 22),(R Z3919 u79 79)⟩,⟨Z782,(R u34 Z1923 34),(R u59 Z3073 59),Z4023⟩,⟨(R u86 (R u82 Z1113 82) 86),Z2179,Z3488,(R Z4133 u112 112)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
