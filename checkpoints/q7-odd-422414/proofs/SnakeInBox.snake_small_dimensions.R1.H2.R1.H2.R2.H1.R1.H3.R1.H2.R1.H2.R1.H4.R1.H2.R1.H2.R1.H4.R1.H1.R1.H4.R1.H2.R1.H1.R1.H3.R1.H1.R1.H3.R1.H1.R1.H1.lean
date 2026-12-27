import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s2457769 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 123155772080156) (lf 155659) (lf 155659)) (lf 88521357631641) (lf 5436448843) (lf 7852679267)) (node (node (lf 43432789794823) (lf 113261912113206) (lf 43432789794823) (lf 43432789794823)) (lf 129205167022219) (lf 5973385299) (lf 1711436585126035516)) (node (node (lf 30238650343447) (lf 15435874405) (lf 30238650343447) (lf 30238650343447)) (lf 101717107957927) (lf 999920078253801626) (lf 3522875)) (node (lf 102814874558611) (lf 581699) (lf 106994141370980030466244642) (lf 3277173))) (node (node (node (lf 10134610055) (lf 123155906297886) (lf 10134610055) (lf 10134610055)) (lf 811043) (lf 8707854109071898132620) (lf 139104933028083)) (node (node (lf 113811198828687) (lf 12483076154) (lf 113811198828687) (lf 113811198828687)) (lf 96218677297294) (lf 9003002018649834406036) (lf 17249050873)) (node (node (lf 819742003801809042) (lf 138555109113976) (lf 819742003801809042) (lf 819742003801809042)) (lf 101717107974297) (lf 139103322218715) (lf 3408201)) (node (lf 8043618171440365453450) (lf 47834057990151) (lf 13208337187768711561254) (lf 3539325))) (node (node (node (lf 900812294652502150) (lf 13825761358) (lf 900812294652502150) (lf 900812294652502150)) (lf 1368103) (lf 999913480378695822) (lf 991319)) (node (node (lf 936836693155217544) (lf 119860592590926) (lf 936836693155217544) (lf 936836693155217544)) (lf 133603213631667) (lf 66526963769429) (lf 3424537)) (node (lf 101715094462601) (lf 1414162721943142426) (lf 9298154428528259072156) (lf 3359067)) (node (lf 8117414155484147122316) (lf 14564270279) (lf 9150634525732254580904) (lf 15704653930))) (node (node (node (lf 11476885643) (lf 12215238710) (lf 11476885643) (lf 11476885643)) (lf 12416524425) (lf 941365585509941392) (lf 141303956283577)) (node (node (lf 14161207443) (lf 16643981398) (lf 14161207443) (lf 14161207443)) (lf 12416622771) (lf 1558296054712647754) (lf 3260709)) (node (lf 32437673631771) (lf 8389107765) (lf 123710025212065) (lf 3359079)) (node (lf 8191075032088930599054) (lf 99740291233316286277107722) (lf 129207784521898) (lf 10201374744)))) (node (node (node (node (lf 1335431) (lf 128653330300956) (lf 1335431) (lf 1335431)) (lf 123705863954585) (lf 7315529805) (lf 134706483716275)) (node (node (lf 87420906365063) (lf 12214640694) (lf 87420906365063) (lf 87420906365063)) (lf 8633913990596238000266) (lf 6241820693) (lf 141304224653533)) (node (node (lf 47830836371475) (lf 16643981413) (lf 47830836371475) (lf 47830836371475)) (lf 828762948696850582) (lf 53332555817045) (lf 3440961)) (node (lf 120409073885339) (lf 696393) (lf 1089999767986790562) (lf 3252619))) (node (node (node (lf 13355901063) (lf 128653464518686) (lf 13355901063) (lf 13355901063)) (lf 1859747) (lf 1504246261309030414) (lf 139104664576181)) (node (node (lf 7600842271574581174406) (lf 133053390143546) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 1466419) (lf 5839151175) (lf 3162371)) (node (lf 1253401) (lf 136901614297241) (lf 139103053766861) (lf 3293515)) (node (lf 85837127663781805736280076) (lf 127007083520135) (lf 127008828350631) (lf 10604380190))) (node (node (node (lf 2885804043) (lf 14631067738) (lf 2885804043) (lf 2885804043)) (lf 100616656707719) (lf 5436465229) (lf 942135)) (node (node (lf 3422724115) (lf 126457662455886) (lf 3422724115) (lf 3422724115)) (lf 8929061901273753084066) (lf 66526963769369) (lf 3391773)) (node (lf 119309428007061) (lf 102816351084699) (lf 14967070927) (lf 3539291)) (node (lf 1288047087694594070) (lf 15638077641) (lf 1630362445917470794) (lf 85772107743256))) (node (node (node (lf 86321394720907) (lf 1425494) (lf 86321394720907) (lf 86321394720907)) (lf 1400875) (lf 1728595) (lf 141303956185273)) (node (node (lf 10182981059645284720658) (lf 15369715802) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 12685090997) (lf 122610379350227) (lf 3244331)) (node (lf 32437673615379) (lf 103916399599773) (lf 141302345441489) (lf 3359083)) (node (lf 999886538786652302) (lf 120410282221707) (lf 139104127639757) (lf 136349643374616)))) (node (node (node (node (lf 89070240874630) (lf 10940039198) (lf 89070240874630) (lf 89070240874630)) (lf 123705863938193) (lf 15906480331) (lf 134156727894194)) (node (node (lf 113810124972175) (lf 133053121708086) (lf 113810124972175) (lf 113810124972175)) (lf 15906218155) (lf 16443416787) (lf 139104127525053)) (node (node (lf 87421443301523) (lf 128658296356966) (lf 87421443301523) (lf 87421443301523)) (lf 100617260679318) (lf 68725718605909) (lf 3547567)) (node (lf 120407194820747) (lf 1876169) (lf 1876195) (lf 3539321))) (node (node (node (lf 84122371432583) (lf 1425443) (lf 84122371432583) (lf 84122371432583)) (lf 1482915) (lf 114912858267791) (lf 136905641074869)) (node (node (lf 88520417992841) (lf 704579) (lf 88520417992841) (lf 88520417992841)) (lf 92487031301390908245950482) (lf 1777753) (lf 3326211)) (node (lf 84628054252200188107210772) (lf 1116994424628740264) (lf 123709890928797) (lf 3457359)) (node (lf 121506572230805) (lf 126457260597382) (lf 127008761233574) (lf 12483428410))) (node (node (node (lf 5033517067) (lf 15435874339) (lf 5033517067) (lf 5033517067)) (lf 127005338427527) (lf 6510223433) (lf 13798705061769037660214)) (node (node (lf 5570256915) (lf 138552290541646) (lf 5570256915) (lf 5570256915)) (lf 1482805) (lf 136903762026649) (lf 3408159)) (node (lf 7969714099905612644488) (lf 102816283967642) (lf 1843297) (lf 3473761)) (node (lf 88521357615255) (lf 15638012041) (lf 130307900334251) (lf 11678187544))) (node (node (node (lf 95118293082253) (lf 1876142) (lf 95118293082253) (lf 95118293082253)) (lf 96218878664843) (lf 102158438002440724053245970) (lf 1153058410180968632)) (node (node (lf 99516339626131) (lf 136354072559706) (lf 99516339626131) (lf 99516339626131)) (lf 16443220149) (lf 121510733439131) (lf 3195187)) (node (lf 50031738740763) (lf 139100905906333) (lf 9445746397716005191840) (lf 3539307)) (node (lf 53328528793629) (lf 129206509461643) (lf 1135037413930598604) (lf 10940022812)))) (node (node (node (node (lf 4764852231) (lf 10603749406) (lf 4764852231) (lf 4764852231)) (lf 1008894837821505680) (lf 14027432077) (lf 2007157)) (node (node (lf 113811198697611) (lf 113262180548666) (lf 113811198697611) (lf 113811198697611)) (lf 1062952877763674252) (lf 14564368533) (lf 1153060608667254972)) (node (node (lf 100615582834823) (lf 136355146301546) (lf 100615582834823) (lf 100615582834823)) (lf 8120639543) (lf 68725987057741) (lf 3260741)) (node (lf 6862900449933387776138) (lf 125358554317000) (lf 1892455) (lf 3391869))) (node (node (node (lf 110512261177481) (lf 12482723875) (lf 110512261177481) (lf 110512261177481)) (lf 1482925) (lf 122609439662223) (lf 9298262528114529304756)) (node (node (lf 7674566190327676371080) (lf 15704342595) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 102816485367955) (lf 66526963769431) (lf 3547567)) (node (lf 84122774184073) (lf 1531963) (lf 139103053717661) (lf 3359063)) (node (lf 6936696433977169445004) (lf 5436416009) (lf 136904835915977) (lf 14630912090))) (node (node (node (lf 13624254603) (lf 16643981347) (lf 13624254603) (lf 13624254603)) (lf 8486322021408760414342) (lf 114912858284177) (lf 8120901689)) (node (node (lf 12013707411) (lf 1876054) (lf 12013707411) (lf 12013707411)) (lf 3825639445) (lf 136903761928345) (lf 3522847)) (node (lf 7969822190145161560200) (lf 8389107771) (lf 1585320401323032608) (lf 3162467)) (node (lf 122606218076311) (lf 58829979639883) (lf 129758144512170) (lf 113259898847256))) (node (node (node (lf 918828891648401546) (lf 16644423800) (lf 918828891648401546) (lf 918828891648401546)) (lf 129204227498123) (lf 119860996235410) (lf 2072701)) (node (node (lf 954862087519248530) (lf 126458870415456) (lf 954862087519248530) (lf 954862087519248530)) (lf 3825655859) (lf 122610245001371) (lf 3359035)) (node (lf 87421711769747) (lf 499769) (lf 1859683) (lf 3457393)) (node (lf 2214830105) (lf 1053955576194228362) (lf 893009) (lf 10469531676))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 10469810204) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 88521357631633) (lf 6241755211) (lf 7852679219)) (node (node (lf 87420906365067) (lf 12214517814) (lf 87420906365067) (lf 87420906365067)) (lf 6862972516324592599178) (lf 7852433491) (lf 14020088509751603462204)) (node (node (lf 47830836387863) (lf 15436914790) (lf 47830836387863) (lf 47830836387863)) (lf 101717107957911) (lf 990912328639266970) (lf 3350935)) (node (lf 120407060603027) (lf 614467) (lf 133606435250403) (lf 3309941))) (node (node (node (lf 11208351879) (lf 10604027934) (lf 11208351879) (lf 11208351879)) (lf 1368227) (lf 1695823) (lf 136905641320661)) (node (node (lf 6420178585566483398790) (lf 15369453626) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 11745443982) (lf 5973401683) (lf 17249050849)) (node (lf 819738705199775878) (lf 136901614297269) (lf 123709890977949) (lf 3162443)) (node (lf 8043618172539877081226) (lf 98531217821732469624815622) (lf 128108608643271) (lf 3383707))) (node (node (node (lf 1138699) (lf 704547) (lf 1138699) (lf 1138699)) (lf 100617059377319) (lf 999912930287337614) (lf 991287)) (node (node (lf 1204243) (lf 123159127523406) (lf 1204243) (lf 1204243)) (lf 133602945163411) (lf 53332287332377) (lf 3522841)) (node (lf 119307280507017) (lf 103916399648939) (lf 15101321435) (lf 3391835)) (node (lf 8117414157133615890572) (lf 15638012103) (lf 1117020815994978472) (lf 16241524850))) (node (node (node (lf 13624369291) (lf 12483674170) (lf 13624369291) (lf 13624369291)) (lf 15637881001) (lf 1008921229322190992) (lf 136905641238745)) (node (node (lf 12013756563) (lf 16912449622) (lf 12013756563) (lf 12013756563)) (lf 12685058227) (lf 1558296054712647706) (lf 3309861)) (node (lf 50029859676187) (lf 8389107741) (lf 123710025179345) (lf 3211625)) (node (lf 999887088878043286) (lf 120410416455883) (lf 1941613) (lf 15369175064)))) (node (node (node (node (lf 1204363) (lf 133051376877596) (lf 1204363) (lf 1204363)) (lf 123705863954577) (lf 5436448781) (lf 134706483585203)) (node (node (lf 96216999387271) (lf 15369420854) (lf 96216999387271) (lf 96216999387271)) (lf 8633913991695749628042) (lf 7852433429) (lf 139104664527069)) (node (node (lf 30238650327047) (lf 16644874360) (lf 30238650327047) (lf 30238650327047)) (lf 101167352135846) (lf 53332555817037) (lf 3473729)) (node (lf 102815008776339) (lf 11953940565911115726914) (lf 827491) (lf 3277175))) (node (node (node (lf 13356032135) (lf 133051511095326) (lf 13356032135) (lf 13356032135)) (lf 160535408967714) (lf 1504245711217672206) (lf 134706483601589)) (node (node (lf 7600842271574514024582) (lf 136351925076026) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 32439284441139) (lf 5839151127) (lf 3187075)) (node (lf 48929945346069) (lf 136901614280857) (lf 121510733389981) (lf 3342667)) (node (lf 121506840682651) (lf 127007486173319) (lf 127558852821190) (lf 1335440))) (node (node (node (lf 5033287691) (lf 15033172003) (lf 5033287691) (lf 5033287691)) (lf 127005875314855) (lf 53331750412361) (lf 843863)) (node (node (lf 5570207763) (lf 128656685744206) (lf 5570207763) (lf 5570207763)) (lf 8929043885775664726162) (lf 103972048106303450790821912) (lf 3490077)) (node (lf 101715631349897) (lf 103366643826858) (lf 14967070879) (lf 3318163)) (node (lf 1288047087694594062) (lf 14027399305) (lf 1630362445917470762) (lf 86871619387416))) (node (node (node (lf 95117487743115) (lf 14631157850) (lf 95117487743115) (lf 95117487743115)) (lf 1342104577679573002) (lf 50033618231379) (lf 141303956054201)) (node (node (lf 10182981059645553156114) (lf 126458467762266) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 12416622741) (lf 122610379350219) (lf 3309867)) (node (lf 50029859659795) (lf 139100906021037) (lf 141302345375905) (lf 3391851)) (node (lf 1318945) (lf 129206375243915) (lf 139104127639725) (lf 138548666662936)))) (node (node (node (node (lf 1105927) (lf 11678236702) (lf 1105927) (lf 1105927)) (lf 123705863905425) (lf 13758980237) (lf 134156727763122)) (node (node (lf 113811198713999) (lf 136351656640566) (lf 113811198713999) (lf 113811198713999)) (lf 12684992653) (lf 14295916693) (lf 1153060609204256988)) (node (node (lf 100615582834835) (lf 133056342933606) (lf 100615582834835) (lf 100615582834835)) (lf 1515577) (lf 68725718605901) (lf 3178821)) (node (lf 120409073901723) (lf 1745101) (lf 1908965) (lf 3187075))) (node (node (node (lf 110511187370119) (lf 1425571) (lf 110511187370119) (lf 110511187370119)) (lf 1417385) (lf 122609439695047) (lf 139104664330421)) (node (node (lf 114908697059465) (lf 14630469699) (lf 114908697059465) (lf 114908697059465)) (lf 102816619602099) (lf 53332287348821) (lf 3350935)) (node (lf 84628054252200188107210760) (lf 1116994424628740248) (lf 139103322218701) (lf 3490127)) (node (lf 121506572230797) (lf 1646665) (lf 1908841) (lf 1179715))) (node (node (node (lf 9597722763) (lf 15436374118) (lf 9597722763) (lf 9597722763)) (lf 127005875298439) (lf 123709085573325) (lf 2039929)) (node (node (lf 5570453523) (lf 14630469718) (lf 5570453523) (lf 5570453523)) (lf 3825639475) (lf 136904298930377) (lf 3440927)) (node (lf 7969822190145161576596) (lf 1548349) (lf 53332555800657) (lf 3490145)) (node (lf 88521357615247) (lf 8560262142083443769480) (lf 130307900137643) (lf 100065759117336))) (node (node (node (lf 112710479126669) (lf 15436464230) (lf 112710479126669) (lf 112710479126669)) (lf 129204361732267) (lf 133605361361107) (lf 1153058410180837560)) (node (node (lf 99516339658901) (lf 138553095848026) (lf 99516339658901) (lf 99516339658901)) (lf 16443154581) (lf 121510733373595) (lf 3326259)) (node (lf 50031738707987) (lf 851282596235411612) (lf 9445746397716005126304) (lf 3285391)) (node (lf 2214846489) (lf 129207314768011) (lf 1135037413930598572) (lf 11678220316)))) (node (node (node (node (lf 9597689991) (lf 113260301500446) (lf 9597689991) (lf 9597689991)) (lf 1008894837687255184) (lf 15906611405) (lf 68727597867123)) (node (node (lf 96217938911367) (lf 12482953274) (lf 96217938911367) (lf 96217938911367)) (lf 96218744414351) (lf 16443482325) (lf 9445872510601273245884)) (node (node (lf 100615985488019) (lf 138554169589866) (lf 100615985488019) (lf 100615985488019)) (lf 3825639449) (lf 68725987057693) (lf 3293509)) (node (lf 8043492070650799079562) (lf 1630279) (lf 7047274595) (lf 3416479))) (node (node (node (lf 110512261243017) (lf 12483584058) (lf 110512261243017) (lf 110512261243017)) (lf 1876141) (lf 999913480378728646) (lf 9298276040562678857908)) (node (node (lf 936828446616682632) (lf 16643981379) (lf 936828446616682632) (lf 936828446616682632)) (lf 133603213615283) (lf 53332287348761) (lf 3383707)) (node (lf 101715094462613) (lf 1414163272303001642) (lf 139103053652125) (lf 3424599)) (node (lf 8117288054694580748428) (lf 7047159881) (lf 136904835915945) (lf 15033565280))) (node (node (node (lf 10403045515) (lf 16644333688) (lf 10403045515) (lf 10403045515)) (lf 12416524455) (lf 123709085573265) (lf 13872496542763149099064)) (node (node (lf 14161191059) (lf 15435874390) (lf 14161191059) (lf 14161191059)) (lf 7852204085) (lf 1008925627771322520) (lf 3178789)) (node (lf 1269787) (lf 68723570860085) (lf 1585320401054597152) (lf 3195235)) (node (lf 122606218076303) (lf 58829174300683) (lf 1062978719843958954) (lf 10201251864))) (node (node (node (lf 918828892453707914) (lf 16912859260) (lf 918828892453707914) (lf 918828892453707914)) (lf 102816082649227) (lf 133055135768722) (lf 1711436585663037532)) (node (node (lf 1237015) (lf 128657893703776) (lf 1237015) (lf 1237015)) (lf 3825655831) (lf 120410684874907) (lf 3391803)) (node (lf 87421711769739) (lf 499745) (lf 63229100089443) (lf 3482023)) (node (lf 53328528777241) (lf 1053962173263995018) (lf 860241) (lf 113260167282716))))) (node (node (node (node (node (lf 1138823) (lf 15369207836) (lf 1138823) (lf 1138823)) (lf 123705863954589) (lf 7315497035) (lf 7718330419)) (node (node (lf 96216999387275) (lf 119858981978166) (lf 96216999387275) (lf 96216999387275)) (lf 8633913991695816810658) (lf 7852466261) (lf 141304224719085)) (node (node (lf 47832447000599) (lf 16241279077) (lf 47832447000599) (lf 47832447000599)) (lf 101717107859607) (lf 999919527894007962) (lf 3375425)) (node (lf 102814874558603) (lf 680003) (lf 1053968771944571042) (lf 3342709))) (node (node (node (lf 13355835527) (lf 15369224222) (lf 13355835527) (lf 13355835527)) (lf 1400995) (lf 1504246261309063238) (lf 136905641320629)) (node (node (lf 7600770206283894702214) (lf 126456320278586) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 11745411214) (lf 5973401671) (lf 17249018081)) (node (lf 819742003801809030) (lf 101717107875993) (lf 139103053766869) (lf 3195211)) (node (lf 1286173) (lf 127007486189767) (lf 128108608643239) (lf 10201727000))) (node (node (node (lf 1006739467) (lf 1335382) (lf 1006739467) (lf 1006739467)) (lf 96218610196615) (lf 1712209) (lf 942183)) (node (node (lf 1543675923) (lf 13825253454) (lf 1543675923) (lf 1543675923)) (lf 133603213598867) (lf 66526963769417) (lf 3244315)) (node (lf 119309428007063) (lf 103916399648923) (lf 15101321423) (lf 3473755)) (node (lf 1302559) (lf 13490512009) (lf 1925227) (lf 16644178040))) (node (node (node (lf 13624500363) (lf 1425475) (lf 13624500363) (lf 13624500363)) (lf 15637749897) (lf 1008921229322158224) (lf 136905641238713)) (node (node (lf 14161240211) (lf 123159932829786) (lf 14161240211) (lf 14161240211)) (lf 12148170901) (lf 1558296054712582170) (lf 3326245)) (node (lf 32437539397651) (lf 103916399665309) (lf 123710025179297) (lf 3309929)) (node (lf 999887088878043278) (lf 129206509478091) (lf 8389501035) (lf 126454038577176)))) (node (node (node (node (lf 1335435) (lf 136349911810076) (lf 1335435) (lf 1335435)) (lf 88521223381137) (lf 14027432139) (lf 133605898215603)) (node (node (lf 113809185431687) (lf 126456051843126) (lf 113809185431687) (lf 113809185431687)) (lf 12684992683) (lf 14564368595) (lf 139104664527037)) (node (node (lf 47830836371463) (lf 16912449637) (lf 47830836371463) (lf 47830836371463)) (lf 101167352135830) (lf 68725987057755) (lf 3506497)) (node (lf 120407194820755) (lf 1679561) (lf 860261) (lf 3342711))) (node (node (node (lf 7305658333200028598407) (lf 136350046027806) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1384611) (lf 114912858300615) (lf 139104933028053)) (node (node (lf 79724190736521) (lf 138550948364346) (lf 79724190736521) (lf 79724190736521)) (lf 32439284424723) (lf 5839052823) (lf 3227907)) (node (lf 48932092846103) (lf 136901614182553) (lf 139103053766813) (lf 3359055)) (node (lf 86322065875085) (lf 126457663258823) (lf 127558852821158) (lf 1425552))) (node (node (node (lf 2885902347) (lf 15033720928) (lf 2885902347) (lf 2885902347)) (lf 100617059360903) (lf 6510223439) (lf 843831)) (node (node (lf 3422740499) (lf 133054732320846) (lf 3422740499) (lf 3422740499)) (lf 8929061900174174208146) (lf 136904298930389) (lf 3522845)) (node (lf 119309428007049) (lf 103366643826842) (lf 14966972575) (lf 3375457)) (node (lf 1288047087694561294) (lf 15638143177) (lf 1630362445917274154) (lf 10200834072))) (node (node (node (lf 112709673787531) (lf 15033811040) (lf 112709673787531) (lf 112709673787531)) (lf 1342130965958639626) (lf 63228026216531) (lf 136904835801273)) (node (node (lf 86321931657363) (lf 128657491050586) (lf 86321931657363) (lf 86321931657363)) (lf 16443187381) (lf 122610379350171) (lf 3326251)) (node (lf 32437673615371) (lf 139100906021021) (lf 9445746397716005191888) (lf 3457387)) (node (lf 18144022470681) (lf 129207314800843) (lf 130307900154029) (lf 86871887822876)))) (node (node (node (node (lf 1006706695) (lf 100066161770526) (lf 1006706695) (lf 1006706695)) (lf 725166411895472272) (lf 14832771277) (lf 1099011914909499570)) (node (node (lf 96217938911371) (lf 138550679928886) (lf 96217938911371) (lf 96217938911371)) (lf 15906349229) (lf 14832836821) (lf 1153060609204256956)) (node (node (lf 87421443301511) (lf 136354877866086) (lf 87421443301511) (lf 87421443301511)) (lf 3825655861) (lf 68725718605853) (lf 3195205)) (node (lf 120409073868947) (lf 1876173) (lf 1941733) (lf 3219847))) (node (node (node (lf 92919001391241) (lf 12214255651) (lf 92919001391241) (lf 92919001391241)) (lf 1482921) (lf 113813078204559) (lf 9298276040563618513076)) (node (node (lf 114908697043081) (lf 15033172035) (lf 114908697043081) (lf 114908697043081)) (lf 100617462112403) (lf 48934106603545) (lf 3482023)) (node (lf 84628054252200188107194376) (lf 1116994424628641944) (lf 123709890863261) (lf 3539279)) (node (lf 121506572181645) (lf 5973286983) (lf 8121032777) (lf 13825605710))) (node (node (node (lf 10403029131) (lf 15704809578) (lf 10403029131) (lf 10403029131)) (lf 6715398561535624495238) (lf 114912858316945) (lf 8121131097)) (node (node (lf 10134659219) (lf 15033172054) (lf 10134659219) (lf 10134659219)) (lf 3557187605) (lf 123709622395033) (lf 3473695)) (node (lf 7969822186296669536392) (lf 4094124085) (lf 1585320401323098192) (lf 3514795)) (node (lf 122606352326811) (lf 1663051) (lf 129207851638955) (lf 102264782405656))) (node (node (node (lf 112711552966797) (lf 15704899690) (lf 112711552966797) (lf 112711552966797)) (lf 102815948431499) (lf 133604958691475) (lf 1121530463204868280)) (node (node (lf 117108525703317) (lf 15033213024) (lf 117108525703317) (lf 117108525703317)) (lf 9002857885867424759956) (lf 122610245066955) (lf 3359031)) (node (lf 50031738707979) (lf 1135011022429913260) (lf 9445746397715736690848) (lf 3375473)) (node (lf 53328528793625) (lf 1053962173398221003) (lf 1067481769849749676) (lf 100066027552796)))) (node (node (node (node (lf 10134560903) (lf 10603905054) (lf 10134560903) (lf 10134560903)) (lf 352291) (lf 14832738445) (lf 68727329415221)) (node (node (lf 113810124955783) (lf 119859250413626) (lf 113810124955783) (lf 113810124955783)) (lf 96218677297294) (lf 14832803989) (lf 2105567)) (node (node (lf 100615985488007) (lf 136355683172466) (lf 100615985488007) (lf 100615985488007)) (lf 8120639513) (lf 123709890978005) (lf 3342661)) (node (lf 8043618172539944263826) (lf 47834058006599) (lf 7047274567) (lf 3473789))) (node (node (node (lf 756688309946753158) (lf 1335363) (lf 756688309946753158) (lf 756688309946753158)) (lf 1876149) (lf 936862535504150670) (lf 991347)) (node (node (lf 936836693155233932) (lf 16912449603) (lf 936836693155233932) (lf 936836693155233932)) (lf 133602810945683) (lf 48934106505241) (lf 3178773)) (node (lf 119307280507029) (lf 1414163272303001626) (lf 9298167940976811344076) (lf 3539287)) (node (lf 8117414157133615939732) (lf 99135754527527676485877768) (lf 136904835670185) (lf 1876112))) (node (node (node (lf 11476787339) (lf 16912449571) (lf 11476787339) (lf 11476787339)) (lf 11342766217) (lf 123709085556881) (lf 141303956283625)) (node (node (lf 10403111059) (lf 15704342614) (lf 10403111059) (lf 10403111059)) (lf 4094074901) (lf 1794139) (lf 3195173)) (node (lf 17044376608787) (lf 68723570860061) (lf 123710025212121) (lf 3309923)) (node (lf 122606218043535) (lf 99739700883462732043010058) (lf 129758144315562) (lf 119856968712216))) (node (node (node (lf 1171471) (lf 102266795671606) (lf 1171471) (lf 1171471)) (lf 129205167055019) (lf 133055538421906) (lf 1711436585663037500)) (node (node (lf 17044108140563) (lf 136354475212896) (lf 17044108140563) (lf 17044108140563)) (lf 3691405335) (lf 999920078253867210) (lf 3473723)) (node (lf 102815008792731) (lf 466977) (lf 106993846205060452603936802) (lf 3506545)) (node (lf 6509830173) (lf 1053962173398212746) (lf 202317388120144) (lf 10469687324))))) (node (node (node (node (node (lf 1204359) (lf 126454307012636) (lf 1204359) (lf 1204359)) (lf 88521357598865) (lf 6241787981) (lf 134706483716307)) (node (node (lf 113809185431691) (lf 123157516910646) (lf 113809185431691) (lf 113809185431691)) (lf 8633859947400709554314) (lf 5973385237) (lf 141304224719037)) (node (node (lf 30238650327059) (lf 16242221170) (lf 30238650327059) (lf 30238650327059)) (lf 100617327796375) (lf 1810525) (lf 3408193)) (node (lf 120407060603019) (lf 811075) (lf 1089997568963535010) (lf 3211639))) (node (node (node (lf 11208417415) (lf 126454441230366) (lf 11208417415) (lf 11208417415)) (lf 1466531) (lf 1504246261309063182) (lf 139104664576213)) (node (node (lf 7600842271574581174410) (lf 128655343566906) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 96218677297294) (lf 5973401623) (lf 141304157634784)) (node (lf 819742003734659206) (lf 136901614297257) (lf 121510733455517) (lf 3244363)) (node (lf 85837127663781805736280084) (lf 113812943986823) (lf 128108608413863) (lf 10470162460))) (node (node (node (lf 1812062219) (lf 14630469667) (lf 1812062219) (lf 1812062219)) (lf 127005338443943) (lf 53331750412365) (lf 942167)) (node (node (lf 1812111379) (lf 15369617486) (lf 1812111379) (lf 1812111379)) (lf 6863008549520194945170) (lf 53332287234073) (lf 3375389)) (node (lf 119307280490633) (lf 103916399583387) (lf 15101321375) (lf 3490139)) (node (lf 17044242358287) (lf 14564335817) (lf 59930564976683) (lf 16912613500))) (node (node (node (lf 7453250302387237781643) (lf 13825851470) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 1044936279962468488) (lf 1008921229187940496) (lf 136905641107641)) (node (node (lf 14161436819) (lf 14630559834) (lf 14161436819) (lf 14161436819)) (lf 16443154611) (lf 1558295504352788506) (lf 3162411)) (node (lf 50031738724379) (lf 139100906021045) (lf 123710025113761) (lf 3342697)) (node (lf 999887088878010510) (lf 129207314784459) (lf 8389501005) (lf 128653061865496)))) (node (node (node (node (lf 1335443) (lf 138548935098396) (lf 1335443) (lf 1335443)) (lf 123705863938201) (lf 14832738507) (lf 134156727894226)) (node (node (lf 96217938927759) (lf 128655075131446) (lf 96217938927759) (lf 96217938927759)) (lf 11611234445) (lf 14832804051) (lf 139104664395965)) (node (node (lf 47832447049751) (lf 16913309820) (lf 47832447049751) (lf 47832447049751)) (lf 101167352037526) (lf 53332555816989) (lf 3522881)) (node (lf 102815008776331) (lf 1745097) (lf 958565) (lf 3449251))) (node (node (node (lf 1122313) (lf 138549069316126) (lf 1122313) (lf 1122313)) (lf 1417379) (lf 114912858300559) (lf 139104933028021)) (node (node (lf 114908697059469) (lf 13825065027) (lf 114908697059469) (lf 114908697059469)) (lf 63225878470707) (lf 12617969311018801217558) (lf 3293443)) (node (lf 48932092846101) (lf 833265998702641304) (lf 139103322218709) (lf 3408207)) (node (lf 103914386186389) (lf 113263121064070) (lf 127558852591782) (lf 12214992950))) (node (node (node (lf 5033385995) (lf 1876131) (lf 5033385995) (lf 5033385995)) (lf 127005875364007) (lf 6510223437) (lf 712759)) (node (node (lf 3422773267) (lf 136353267253326) (lf 3422773267) (lf 3422773267)) (lf 8929061901273685835922) (lf 123709622493337) (lf 3359007)) (node (lf 6789122479188201341064) (lf 103366643761306) (lf 1008928926708908190) (lf 3408225)) (node (lf 1288046537603203086) (lf 14564270217) (lf 1630361895557480490) (lf 10939990040))) (node (node (node (lf 95118293049483) (lf 1425509) (lf 95118293049483) (lf 95118293049483)) (lf 102816082665643) (lf 50033618214931) (lf 1153058410180968664)) (node (node (lf 99516071190675) (lf 133055537627226) (lf 99516071190675) (lf 99516071190675)) (lf 12685058197) (lf 121510733439179) (lf 3162419)) (node (lf 50029859659787) (lf 139100905971869) (lf 8302034753247350751392) (lf 3506539)) (node (lf 2214846493) (lf 120410416439435) (lf 139104127393965) (lf 10469269532)))) (node (node (node (node (lf 1543626759) (lf 102265185058846) (lf 1543626759) (lf 1543626759)) (lf 1008894837821505688) (lf 15906513101) (lf 133605831098546)) (node (node (lf 113810124955787) (lf 12482797626) (lf 113810124955787) (lf 113810124955787)) (lf 15906218125) (lf 16443449557) (lf 1153060609204125884)) (node (node (lf 100615985504407) (lf 138553901154406) (lf 100615985504407) (lf 100615985504407)) (lf 3825655833) (lf 68725987057749) (lf 3227973)) (node (lf 120409073868939) (lf 1876181) (lf 2007269) (lf 3375485))) (node (node (node (lf 110511187435657) (lf 12215148598) (lf 110511187435657) (lf 110511187435657)) (lf 1876137) (lf 122609439694991) (lf 9150688575524852891828)) (node (node (lf 720655664502898824) (lf 15435874371) (lf 720655664502898824) (lf 720655664502898824)) (lf 133602945179827) (lf 53332287348809) (lf 3514795)) (node (lf 88520954929301) (lf 1116994424494424216) (lf 139103322218653) (lf 3162451)) (node (lf 121508719730829) (lf 5973352521) (lf 13282196222757368004680) (lf 1179734))) (node (node (node (lf 11476770955) (lf 16241680498) (lf 11476770955) (lf 11476770955)) (lf 8486285992611741450374) (lf 123709085573321) (lf 8121131065)) (node (node (lf 10403094675) (lf 827478) (lf 10403094675) (lf 10403094675)) (lf 7852171315) (lf 136904298930329) (lf 3490079)) (node (lf 7969822190145161576584) (lf 4094124061) (lf 1585320401323098144) (lf 3539297)) (node (lf 122606352326799) (lf 58829174317131) (lf 129758144512202) (lf 10201096216))) (node (node (node (lf 774704907479523466) (lf 16241770610) (lf 774704907479523466) (lf 774704907479523466)) (lf 129205167038635) (lf 133605361344659) (lf 1153058409375531192)) (node (node (lf 954862087250813074) (lf 15369764960) (lf 954862087250813074) (lf 954862087250813074)) (lf 1499191) (lf 122610245066907) (lf 3211577)) (node (lf 85232590957988797898440714) (lf 1135011022027194524) (lf 9445746396616225063072) (lf 3408241)) (node (lf 6509830175) (lf 981897982156300426) (lf 1135037413527748780) (lf 102265050841116)))) (node (node (node (node (lf 11208302727) (lf 119857371365406) (lf 11208302727) (lf 11208302727)) (lf 417827) (lf 15906480269) (lf 112434528969722038816768052)) (node (node (lf 113811198697607) (lf 123157785346106) (lf 113811198697607) (lf 113811198697607)) (lf 11745444006) (lf 16443416725) (lf 2097374)) (node (node (lf 711652314142883974) (lf 138554706460786) (lf 711652314142883974) (lf 711652314142883974)) (lf 11511308765289750364184) (lf 123709890977997) (lf 3162439)) (node (lf 8043618172539944263818) (lf 56630687948871) (lf 6913024071) (lf 3506557))) (node (node (node (lf 900812294115631238) (lf 13825064995) (lf 900812294115631238) (lf 900812294115631238)) (lf 1026919682631073954) (lf 999913480378728590) (lf 991335)) (node (node (lf 936836693155233928) (lf 13825130574) (lf 936836693155233928) (lf 936836693155233928)) (lf 102816619585683) (lf 66526426882073) (lf 3277077)) (node (lf 119307817394327) (lf 1414163272302936090) (lf 8265136760400524181660) (lf 3211609)) (node (lf 8117414157133615939724) (lf 14027399367) (lf 1049465172316979368) (lf 15436218470))) (node (node (node (lf 13624270987) (lf 16912769148) (lf 13624270987) (lf 13624270987)) (lf 15637749927) (lf 123709085524113) (lf 141303956283609)) (node (node (lf 12013723795) (lf 16241279062) (lf 12013723795) (lf 12013723795)) (lf 7852236853) (lf 50033349713947) (lf 3227941)) (node (lf 17044376608779) (lf 4094074909) (lf 123710025212113) (lf 3342691)) (node (lf 720663361889681550) (lf 99740291179273090748661770) (lf 1062978719843958954) (lf 123155503644696))) (node (node (node (lf 43432789794827) (lf 12214362166) (lf 43432789794827) (lf 43432789794827)) (lf 129204361715851) (lf 1744981) (lf 1711436585662906428)) (node (node (lf 17044108140551) (lf 138553498501216) (lf 17044108140551) (lf 17044108140551)) (lf 11437233557518980268054) (lf 999920078253867162) (lf 3506491)) (node (lf 120407194837147) (lf 175925887434784) (lf 106994141352965631956762658) (lf 3539313)) (node (lf 6509830169) (lf 1679437) (lf 1990771) (lf 119857237147676))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe62491c44d0849 0xefc21f4925878e 0x24a634e89278886 0x1d82495c64d1125) (w 0x1e8c36747618f46 0x724496c7050d9f 0x24c63d18704925f 0x7dc499c1710391)) (q (w 0x24d6478882d1156 0x1c3a49bc0dd0699 0x56c1a6470f8d72 0x24ee0b8889e9273) (w 0x1eb249ec5830b55 0x156a49fc09f011a 0x1b3c3a6494183ee 0x24ae31f892a9287))) (q (q (w 0x24ac48a86431119 0x1be63d186f89257 0xc444a2c25b0619 0x25261618010928f) (w 0x170a4a5c3130619 0x1034492494d84be 0x1dd24a8c441129f 0x11641cc49538f46)) (q (w 0xb0c186445988aa 0x16a418849558226 0x2566161861712af 0x1b624adc6411231) (w 0x9f415346d98d72 0x257e134834e92bb 0xc3a4b0c2c10619 0xd2a4b1c119049a)))) (q (q (q (w 0x3740f249658582 0x1ffa4b3c69d03ce 0xa8a4b4c37f06ae 0x190447e496b8142) (w 0x25be325891492db 0x236a4b8c64b1149 0x23824b9c63f0c82 0x25d64b989150c96)) (q (w 0x25de34e818d09fd 0x21a24bcc1710395 0x25f643c897b8c82 0x25fe320864f1125) (w 0x25fc47086431105 0x25464a884429303 0x92c2d782630615 0x26160fb87ba9307))) (q (q (w 0x261e11382c50021 0x262634e845b0881 0x1a744c5c20b03cd 0x1b6c3c986ee931b) (w 0x1702377c22b0562 0x18ea2e0c3c30b4e 0x17c2ee498f85da 0xd4c49c49918546)) (q (w 0x264e17082c69273 0x265614682910d29 0xcec4cbc6f90e09 0x7dc1ac837f1333) (w 0x1fec1f688089337 0x12344a7499d8ffe 0x140427f85710ae6 0x93c2d6494f8a86))))) (q (q (q (q (w 0x26863108612933f 0x268e3cc879b0e9d 0x135c2ba49a58ab2 0x78c08b8882934f) (w 0x26ae05081e49353 0x424d6c8450021 0x26be4308837012a 0x1d4a4d8c6bb0f2d)) (q (w 0x26d638689b38eaa 0x1dec39849b78ab2 0x1cce3aa87328e63 0x1c1a4dcc9430ab1) (w 0x424ddc7990f36 0x1d024dec183030e 0x27063a689bf8f46 0x1bea4e1c6b70dfd))) (q (q (w 0x270c3a349c58f36 0x20ec4de889c9387 0x21264248010937b 0x26f40c48181030a) (w 0x271e4df8796937b 0x424e4c85f0021 0x20ec008484d909a 0x1afc3b986e09077)) (q (w 0x1c72074c0e90456 0x1afe372838b0d66 0x272e299852f0731 0x273629483e30a01) (w 0x6724e7c24f053d 0xe620cec19f0016 0x213c008419f88a6 0x1e8c37a484f8732)))) (q (q (q (w 0x2746154833c8deb 0x274e2ca85970d25 0x1ce239dc78f0e75 0x190449047398f46) (w 0x193c40e49d591c6 0x20dc00849d7902a 0x276613882a2906f 0x276e441831911c1)) (q (w 0xc424eec64f1129 0x14a41cc49df849e 0x220c25c889293c3 0x279639c874c93c7) (w 0x1b5a3ccc79b0f31 0x97c11f46b78d6e 0x1bdc3ca86dc8daf 0x25b446a49e78456))) (q (q (w 0x2364422823e92db 0x27a6389838a908b 0x27ae2ca85970d29 0x217e487885f047d) (w 0x243e44d86411155 0x20744f6c6411059 0x27c626b898093df 0x27ce40a86431059)) (q (w 0x1ace11586b30dc9 0xc04008805b054d 0x9bc1a7834b01c6 0x27d61f785008dcb) (w 0x78a4fbc09503c9 0x19ca4fcc18b0222 0x189436b49fb8c42 0x88c33986770b2e)))))) (q (q (q (q (q (w 0x27f62cb86108daf 0x1841a549ff8b22 0x1741a84a01869a 0x7a2501c18f03ca) (w 0x9f414f4a058326 0x63c04a81e8940f 0x282e13e85dc9413 0x2836050854d03d1)) (q (w 0x1cb2507c6210c21 0x160c2ec49b19362 0x284e2a2869e9423 0x1cb250ac24f0549) (w 0x28663a68a178f46 0x1e6c3a14a1b8852 0x287e2c18616943b 0x1b52510c6210cdd))) (q (q (w 0x190446c4a238e62 0x93c2d74a259216 0x28a612782a6944f 0x110421f83b100ca) (w 0xd5c4074a2b8132 0xd5c4544a2d86b2 0xd8c43d4a2f9016 0x279c18f4a318fe6)) (q (w 0x28ce419801093cf 0x35c24e81b101f1 0x21064208010946b 0x6ea51bc2e501f1) (w 0x58c4724a398a56 0x165c3074a3b9002 0x9ec1514a3d8b22 0x176a520c099147f)))) (q (q (q (w 0x176e1f282730bda 0x237a12bc22304ad 0x19c2521c64b0c8a 0xc32522c5930b2e) (w 0x1de2523c113057e 0x12e443c46b58d6a 0x1454472477990d2 0x1772524c80111fe)) (q (w 0x17da525c28d052a 0x119a526c595082e 0x1da2233c38f0726 0x8d419947a38f46) (w 0x17405b4333866a 0x24c43b4433580ae 0x8cc11c83308ed3 0x294604987a8949f))) (q (q (w 0xdfa529c5e50d01 0x11142204a559376 0xb84174834c94af 0x296e13782a294b3) (w 0xdfc52ec9970679 0x2986152886894bf 0x1b6c531c7930d51 0x3e2532c22b0006)) (q (w 0xf3c01f44998932 0x1aac354800294cf 0x1aae1df83b08d53 0x1102534c7990eed) (w 0x186433e4a6b8052 0x110c355843e94db 0x29be2f2867c8d57 0x1fa2538c35306fd))))) (q (q (q (q (w 0x19ea539c3170632 0x17942e44a758bca 0x29e61ac867e94ef 0x161a35cc6b90e01) (w 0x1e5a2c3c2290b22 0x2740f347018df2 0x18403185e094f7 0x9a42f185d894fb)) (q (w 0xd8c33f4a7f8cfa 0x2a0e1f684429503 0x1782542c08f0f75 0x1cb2543c05d00be) (w 0x9a4153472d92a6 0x2a2601582a492a7 0x2782545c27d0545 0x125c31b49e18a4a))) (q (q (w 0x2a3e0ca84fe951b 0xa8a548c77b0ed9 0xabc19e4a93851a 0x1dae3cd876a952b) (w 0x1cda54bc49b0d31 0x1eb239bc7130f26 0x1c8a54cc0a10122 0xf7438987238f26)) (q (w 0x2845194a9b8716 0xf0c133409d813a 0x16cc3374a9d878a 0x2a861768336953f) (w 0xe624a2c94504ad 0x1840f2451f8a3e 0x12541cc4aa38546 0x2a9e050843e954b)))) (q (q (q (w 0x15ca554c4970731 0x134c1cc4aab840a 0x2abe1198336955b 0x19bc33b82ed0c71) (w 0x2ace17183729563 0x19ba28ec51d0a3d 0x16fa28fc5b30c32 0x2ad6337867304c6)) (q (w 0x67a55bc2550b59 0x284221419f88ae 0x2aee12d82569573 0x1a023e7c7cf0021) (w 0x1c4a35dc6bb0f2e 0x298e1c5800314c6 0x2af634782f10c75 0x2ac2116c22d0021))) (q (q (w 0x79255fc66f0b2e 0xb041884ac18106 0x15d420a85709587 0x2b1e2d98670958b) (w 0x8aa564c2c106a1 0xf1c2b84acb8d7e 0x125c3494acd8ae6 0x234c0b387fc959f)) (q (w 0x20c10581e495a3 0x16162c8858495a7 0x1df256ac3c1075d 0x96c11f4ad78eaa) (w 0xc3418882e904ee 0x2b66160834d06a2 0x13fc56dc49b0c1d 0x2b4c3d64add88e6))))))) (q (q (q (q (q (q (w 0x8244fc4adf8a8e 0x98c3394ae18a8e 0x250c2ab4ae38cde 0x103c27f4ae58392) (w 0x40c0e44ae78a0a 0x2bae160861695d3 0x1b42576c2b50619 0xefc2d74aef8f36)) (q (w 0x160c3074af18792 0x2bd614a869295e7 0x13fc27e806307f1 0xba414a823e95ef) (w 0x2be63398ae30d26 0x1d0257dc36306fd 0x155a35dc4e10d76 0x2bbc3a14afd894e))) (q (q (w 0x5c427289330e87 0x1354267839895df 0x2ab62668aac95ff 0x2c061ec816309c9) (w 0x1db63b6877b0e89 0x9c411f477b89c2 0x2c0e12882470022 0x2c1617382f10695)) (q (w 0x722583c9430ab5 0x80c4b34b0982c2 0x2f400d80409617 0x14342724b0d8182) (w 0x2c463518376961f 0x2c4e031805b087d 0x2c5627189c10aad 0x24458bc20703cd)))) (q (q (q (w 0x2b5c3a94b198d3a 0x1b8e371822a8ea7 0x1a0256bc2c10c21 0x7921bdc55906f6) (w 0x121435f4b1b82fa 0x20c443285570456 0x1144227874d10de 0x204c0488b1a8d7f)) (q (w 0x2c6e34e81eb03ee 0x1e5c43d86bf0cf5 0x21e42608aca8d7f 0x20c443286bf0d42) (w 0x155c228844f10de 0xb6c1bf44c18e9a 0x1e5c38283610d06 0x1afe0bf81e48d07))) (q (q (w 0x21ec2ac86830981 0x1a342fb44c18e9a 0x9541638233069e 0x17ac31d468385ce) (w 0xc0411f8677163b 0x185c17386830496 0xf0c23c85ad0c1e 0x1a741d78ad5071e)) (q (w 0x170a341c5830bb2 0x19cc2e14b1f8c46 0x183c308848d0602 0x97c34e8399163e) (w 0xb9c58e823e9643 0x16e423c860f0c2e 0x97c12a8b21071e 0x21c441985ab0b62))))) (q (q (q (q (w 0xfac03186830b06 0x17842ec83f107e6 0x2c2c188711066 0x20c10381de8d07) (w 0x156c50c8424963b 0x2c8e10987ac9643 0x17f2592cb070391 0x112c2ad4b27889a)) (q (w 0x2ca6226855a8897 0x1fca595c069016d 0x192c4394b2d86da 0x2cc6192830e965f) (w 0x7dc4094b338492 0x2cde2268558966b 0x16b238ec71d0715 0x8cc58f85ab0056))) (q (q (w 0x160c30786270bee 0x50405b4b398726 0xdfc4dd86809677 0x218c4ddc35903fe) (w 0x2cfe5978868967b 0x1eb25a0c9a30cf5 0xa044c34b43810e 0xb1c0058282968b)) (q (w 0x2d261048122968f 0x7225a5c7010d01 0x1c3c57d4b4d9286 0x7ac0f24b4f8eae) (w 0x10fc012843a96a3 0x2d3e5a7855696a7 0x15525aac35d0679 0x218a5abc5fd0ea6)))) (q (q (q (w 0xd4c1ae8b598696 0x2d760f5857296b7 0xebc12a83f11291 0x2c7c2f085ab0b5a) (w 0x17dc2c182330522 0x20cc4388b390726 0x160c30786270c2e 0x2f43d64949967e)) (q (w 0xec258fc07d03d6 0x72a59cc43b16a6 0xa418749439286 0x1eb40488b3496bf) (w 0xc34013825696c3 0x2d145a342578616 0x16ac2d6802b0496 0xb9c11f863b0b76))) (q (q (w 0x160c30786170bc2 0x10442f485ed167e 0x21c441989490732 0xd645a5833a9293) (w 0x2d2e4e08558968f 0xc345b1c0e108f1 0xd645ac4b658cc2 0xca43e84b5986a6)) (q (w 0x2da61a7886296cf 0x1c4a5b5c10f0391 0x1c4e1c587590f26 0xc323accb230fa1) (w 0x182c5b24b2381c2 0xf542f04b658922 0xd642fb86bb0522 0xb0423c88630726)))))) (q (q (q (q (q (w 0x1a7c5b2861101ce 0x178c43884dd0a1a 0x21a4327886108d2 0xa41884b658cf2) (w 0xa0c12982c10b62 0x178428080610022 0xe64208841b0bda 0x2db62c1847308ee)) (q (w 0x21ec5b7c6a10d3d 0x21845b6886b16ca 0x21c441988690c9e 0x2d9659f85831292) (w 0x16ec2d6825b0ced 0xe642f6823e96db 0x2db433984910c4a 0x193c4304b718b06))) (q (q (w 0x2c14185e096e7 0xe6423c84110bda 0x2dde352869e96eb 0x2b625b2cb6510da) (w 0x11e45ba80e101ca 0x2cf43e84ad98b06 0x184418983290582 0x2b64246849116e2)) (q (w 0x1434434864f10c2 0x178c438883309ba 0x1a7459f85831292 0x2dd612585ac967b) (w 0xadc3084b798b76 0x2de411f8b7b8c4a 0xe6432785ed10c2 0x21c4419847310d2)))) (q (q (q (w 0x2df659f85831292 0x12342478af90d2d 0x2be62f486210732 0x16c41fb8005075d) (w 0x184414883010bc2 0x123424885f716e2 0x193c4308ad90726 0x2cfc2c1854510d2)) (q (w 0x252434e8af916fa 0x218256cc83310e2 0x193c5b3c4bb16ce 0x2b6459e886c96e3) (w 0x2df44358af910f6 0x21c44198b650d3a 0x1c5c1c549499292 0x17f4534867a8e2f))) (q (q (w 0x16b401583ae94d3 0x16cc57cc5ab15b3 0x2d961d585b0967b 0x16c24a4c94912f9) (w 0x17f24a6c5ab129a 0x18843494b7d8b66 0xd6419f4b7f8d42 0x2e0e01880b89703)) (q (w 0x19fa5c2c25f0b7d 0x8443d64b878c32 0x189415b86129713 0x2e3607b81ba9717) (w 0x15da5c7c17109c9 0x2e462228b899712 0x183a38dc71b0715 0xb9c31d4b938af2))))) (q (q (q (q (w 0x218a5cac60f0c2e 0x2cb60b88163165a 0x156a39bc7370715 0x1d543a34b979436) (w 0x2e660cb85048e8f 0x12823a0c9310e81 0x1941fb493181ea 0x1a4a5cdc5d90bae)) (q (w 0x1a4c43d4b9d8a5e 0x15d25cfc5070a1a 0x1a4a5d0c573092a 0x170c57c4ba39396) (w 0x13fc1a482830466 0x2e9603283f70a86 0xb0c11985c3156d 0xeac4c380110506))) (q (q (w 0x126c311894d174a 0x19430b860f0726 0xd0c1468282956f 0x21c44198ab6974b) (w 0x2e9e3518698956f 0x1a942b6866315f1 0x1b4457487589753 0x5c41a086fb0f36)) (q (w 0x15dc13b81eb10c6 0x204c2dd8663047e 0x2ea42a3886915f2 0x21ac5d38b950d4a) (w 0xf9c20783e5081a 0x9a44388ab70732 0x2e9430782e70552 0x160c30b85d700ca)))) (q (q (q (w 0x20cc4a48b3f1422 0x183c311897c8df7 0x2be23accb3f0b06 0x183c4be869f0cba) (w 0xcec380867e956f 0x8fc13b886306b2 0x9a443888330b76 0x2be417382a90c32)) (q (w 0x1a6443d8b950a1a 0x1945d2860f0d3a 0x21b44198a110c2e 0x21ac1f2840f0df6) (w 0x21c43ac839907ce 0x2cfc4a485830bae 0x1d641cc83e5156e 0x2cfc2c185d710e2))) (q (q (w 0x9c18546fb9292 0x1a8c5d14759861a 0x28de06c8a369067 0xb322c2c2290b09) (w 0x88c12a42cd844e 0x18de2cb863684ab 0x162231cc5970c71 0x89c16545898452)) (q (w 0xa0e11282828597 0xa22142c2250509 0x8941434289844a 0x9661118258850f) (w 0x1702167c227059d 0x165c31a45c18b26 0xb2611382c88c6b 0x263a163c227058d)))))))) (q (q (q (q (q (q (q (w 0x165c31d498f8b2e 0xa2e112828a8c77 0x16fa2fac5950be9 0x164c2e145bf8b26) (w 0x17de2ca85f68b87 0x17ca2f8c5950be1 0x15244e645f38b2a 0x264e1138992939b)) (q (w 0x272553c54d154d 0x165c546409d812e 0x2ade2a68ab8951b 0x9b255cc49b1579) (w 0xe041d1426d843a 0xf861c183e08747 0xf721efc38307bd 0x16342db43dd8706))) (q (q (w 0x16de2c7861e8b1b 0x11c2158c21f0561 0x8741354471870a 0x15fe110857e84d7) (w 0x16022bec2210af9 0x151c56942218442 0x187e08c8b328b03 0x2c0a10fc21f0ddd)) (q (w 0x8bc37246ef844a 0x1abe35780028dcb 0xa358c6b10005 0x1b6c11540038d5a) (w 0x1b6e36e822a8d5b 0x8aa36ec6df0455 0x1c541c5422b8dc2 0xe2e38c838a8dbf)))) (q (q (q (w 0x19421dec7210779 0x1e1c32846e18f16 0x19463c686508e2b 0x1b02364c79b0d91) (w 0x1d5436546c18f1e 0x1b0e38886c28d97 0x1c7a366c7110d99 0x1e4c37347118f26)) (q (w 0x1c663ca875a8dcf 0x1c92378c7950de1 0x1e5436d471f8f2a 0x1b7e3ca86de8db7) (w 0x1b72001c7890005 0x1e2438b46dd8f12 0x8ae3b9822a8e2f 0x1ca21c5c7730715))) (q (q (w 0x1d2c35747218e96 0x1c6e3a5871a8d5f 0x1bca376c7030dd9 0x1c0c35846f38e06) (w 0x88e11180108d63 0x42118c2310021 0x89400842298452 0x89e1138010844b)) (q (w 0x42117c22f0021 0x20440084703907a 0x1ca642980108e4b 0x423a5c8570021) (w 0x216c00847558fe2 0x1dce42a80108eb7 0x8fa008c7ab0021 0x3411f40098012))))) (q (q (q (q (w 0x3e007823e801b 0x15f211fc3870afd 0xe1c110457d870e 0x8fe2c5823e8443) (w 0x8822bec58b0af9 0x16442c442218b16 0x162612f85c08aff 0x28aa2c5c5971571)) (q (w 0x2ddc4a645c1800a 0x11d41fb82250756 0x1e1e032839908e6 0x88a3c4c0e708f1) (w 0xd342d680e50056 0x8e417885c30506 0x1e24308863b046a 0x1a7c35186a5129a))) (q (q (w 0x21c43c3839307ce 0x175c50880650df6 0x1e1e59f89490b06 0xbb45d3828d001d) (w 0x9541868665131e 0xebc30885b104be 0x11e400380e101ce 0x2be41fb8393081e)) (q (w 0x1943c385450a86 0x2cfc2c18a110bae 0x1e1e43889490df6 0x28ca3c4ca1d0e5d) (w 0x59c5aa478b82f6 0x1e3e18189928f1b 0x1c0619e87010cf9 0x1e4e0068009044d)))) (q (q (q (w 0xdfa3cac5070ae5 0x39c308479b86ae 0xedc56547ab88f2 0x204603082868fe3) (w 0xa1a41ec28d06ed 0x214e1a8834d051a 0x2ba242ac00b01ca 0x1f440b18b010e86)) (q (w 0x216e2478ada90af 0x28ae30884910c2d 0x141c29a8b010fe5 0x151c409854510ce) (w 0x72a55cc54310d6 0x2af62158a239446 0x204a569ca9114ed 0x2ab44be4adb8396))) (q (q (w 0x1a5c14a85f49607 0x139a5aacb9d1667 0x5f41a64ba38e86 0x2ea6352897c974b) (w 0x9a45ac4bab8d3e 0x43408486b096b3 0x1acc3af4bad839a 0x1a044e384e4975f)) (q (w 0x2ec61ae851502ce 0xe861d0839d14c5 0x29da2dac5b51595 0x1fcc2bc8b010eda) (w 0xf64283853110b6 0x28ac18085b09767 0x193c1cd857910c2 0x285c3d1842514ee)))))) (q (q (q (q (q (w 0x19bc2d985fd0eea 0x21a44be86230ce6 0x215a5dac8750bca 0x1fcc0f582130a2a) (w 0x11145c885770f5a 0xe6459f8bb3176a 0x204c434869d10e2 0x151443383d90a8e)) (q (w 0x21d45d5854310d6 0x145458048578f0e 0x2e4e2348b929723 0x2d525d9c4e70b92) (w 0x215c43d89cb0c4e 0x2eac34e88710732 0x215e4388b030f0e 0x9a443082c116b5))) (q (q (w 0x218c2e6864f0d02 0x26fc5d88a910f2e 0x2ae43f98b038e8a 0xf6443485070a6a) (w 0x2c0255cc54510ce 0x2c0e1ec85151606 0x29dc2fe85791679 0x1cbc50b876b0eea)) (q (w 0x8442bb4b3d8bca 0x2c0c3f987ad08ba 0x1a7442b85e51572 0x219c2a3881310d2) (w 0x1e1c43a8bab0a8a 0x2d6e2bc8a769573 0x2ed611f86b10ebd 0x14d422e82110ae5)))) (q (q (q (w 0x1db63b684e6976f 0x1f43d680730179 0x7cc08186d9039a 0x2be433186109773) (w 0x2ee43b88a770af2 0x87a5dcc8690582 0x139c33e80d305ae 0x271450e8799067a)) (q (w 0x5c41ac89330da2 0x193c4308bb910c6 0x135c3e8810303e6 0xf6458187f312fa) (w 0x159443488671026 0x2eac2a285470ac6 0x2cfc2ff886f0bca 0x2ae43c3887510ae))) (q (q (w 0x3c0048a329573 0x11a43094b03801a 0x26fc3d18bb29757 0xd4c346837f0e0a) (w 0x1a8c34f4bb38bc6 0x2eee55c887b1773 0x2ef6367807d0395 0x2c325dfc16315d1)) (q (w 0x1eb418986710b76 0x135c3e881f31766 0x219c1ec8b3f0aee 0x107c3c388750a8a) (w 0x188434b8b2d082e 0x2eec2a388130d46 0x215c299897d16fe 0x2eca5e0cab910f6))))) (q (q (q (q (w 0x7ac2b286730626 0x2dfc34b8b2d1782 0x204c1ec897d0c42 0x2eec2a2854710ce) (w 0x2ae443d86a30a66 0x1e1e42b878710ea 0x215e161811b0619 0x19c455cc5a50615)) (q (w 0x252e154894a9767 0x2eee2e5805107b9 0x2f061ac818910c5 0x2f0e57d837f0fe6) (w 0x7cc3f9817f1025 0x150c34f4bc583f2 0x2f264be86a5178f 0x19fa3c3c78710d6))) (q (q (w 0x1e242704bcb8f32 0x19ec4d884248f13 0x1aea4d8c5e507b2 0x21a235dc5e507b2) (w 0x138a5e6c8770c8e 0x24b41bf4bcf8e86 0x17f4396842497a3 0x2f561b6869697a7)) (q (w 0x17845ebc2910bed 0x17f25edc5d717b3 0x88a5eec6930bc6 0x1c6c3b24bdf8046) (w 0x2f8e04481e697c3 0x28ca5f2c1930a01 0x179c5654be781ba 0x2fae3cc867c97d3)))) (q (q (q (w 0x1a4a5f6c5e50bf9 0x2fbe3168b339666 0x1a5c2f582e91605 0x18b457186730d26) (w 0x56c2804bf190e2 0x2f6e1f68bda97e7 0x2fd60b1851509c5 0x70c0df80d701ed)) (q (w 0x2c0e4388b0297ef 0x1382238c73708e1 0x641d1473787b2 0x14e429d83988747) (w 0x175c1ea84e08a73 0x2fe637d858308d2 0x2b3a598c24b1661 0x7fc1bf4acf892a))) (q (q (w 0x2ff623484e297f7 0xe8e21383a30849 0x2ed25ffc5831729 0x1724023801901a2) (w 0x6621384e509c2 0x285c4df87a3084a 0x3461ec85550e9a 0x175a4afc95f10c5)) (q (w 0x18a43084bb58b06 0x100c2124c01856e 0x11cc37d4c03880e 0x28ca602c8710732) (w 0x78c02f808901c2 0x301e0f284ff0a02 0x10a4212804b07c1 0x3026359876687c3))))))) (q (q (q (q (q (q (w 0x155a602c3e71809 0x30361bf8c0b936a 0x1402607c9411025 0xf542134c1187e6) (w 0xa441c685f69827 0x160c5da85e11292 0x94c1d485b0982b 0x160c1618c179466)) (q (w 0x16c41e185ac9833 0x307611982549837 0x307e309868f0699 0x18ea610c44d1641) (w 0x103c5cd4c2385e2 0xb2a612c583176a 0x309e1a8834f05c6 0x18424dcc9b90391))) (q (q (w 0xd3a614c6290576 0x117c3d64c2b830a 0xc32617c56d185b 0x30ce06e8c3181c6) (w 0x13fc309815b13a1 0xfdc0058478986b 0x21560738854986f 0x1e1a61cc3530cfd)) (q (w 0x9dc2fb4c2d985a 0xd3a61dc5e10bae 0x179c2fe4c3d84ee 0x30fe1608a008bcf) (w 0x3e2620c2c10615 0x310e0ab815901aa 0x722617c543185d 0x1acc3c24bcf979e)))) (q (q (q (w 0x311e189837e988b 0x149e29585270731 0x175c2f0841b17ad 0x1b74374826c97af) (w 0x312e2a5869e9893 0x301a5f0cbe10b19 0x301e2a5817f0406 0xd742ac89a30d01)) (q (w 0xac12a4c4d8a36 0xb32627c5ad0b56 0x3146188830f05c2 0x16aa629c4b10ce5) (w 0x12cc2aa4c558b72 0xf0457c4c578a2e 0x13441cc4c598b56 0x10544924c5b89b2))) (q (q (w 0xd641bf4925892a 0x17f41dd8be098bb 0x31860c184fe98bf 0x1a842d9866317b9) (w 0x18bc191867097bb 0xdac34c4c638d42 0xd9c34b4c658bd6 0xb2a633c6a10c5e)) (q (w 0x31a61a5834f01c6 0x2ac61c783c91561 0x16aa5bec5e516f9 0xafc1884c6b8b66) (w 0x19ec28f85fc98db 0x1d3c3cc87510d6a 0x31be19186728a3f 0x31c61b282b30699))))) (q (q (q (q (w 0x19da639c3271605 0x31de2dd8c75864e 0x156263cc61914e9 0xdc45814c7b8a3e) (w 0x17bc34c4c7d86de 0x1fcc63e869698ff 0x139a640c5070a1e 0x7fc2ad4c8388d2)) (q (w 0x321e0148ad4990b 0x2874226874f0aa9 0x322659f894917f2 0x322e59f858318b1) (w 0x1d3c2138b1f0ab1 0x2874209840d0e62 0x11341ea8b9b0e8a 0x16e460a894917f2))) (q (q (w 0x143426e84230b06 0x18946374b1f90f6 0x25f458f8b3e97f3 0x295433f4b1f979a) (w 0xb0413b834a94ab 0x32365b68c4e98df 0x178c3cc875106f5 0x248c5cd872f0e62)) (q (w 0xe6c57c83d5071a 0x21cc49e8583182a 0x2c7c22688690c96 0x2f3421184dd0a1a) (w 0x301460a437b90f6 0x21a432588730b72 0x301623b8616963f 0x30541f98a331832)))) (q (q (q (w 0x160c2d68af904a6 0x193c325886110e6 0xdec4358b1f10d2 0x2f34436897d0846) (w 0x25245cf8c8886f7 0x108c64584b1079a 0x2dfa58fc6210d42 0x2cfc2dc8949184a)) (q (w 0x108c26e8b1f0cde 0x2c7e31086a110da 0x2524644c9e116fd 0x24f459f4c8b90e2) (w 0x2cfa647c3c1079a 0x324e3378c918b72 0x2c7c4358c8b191e 0x2f341bd86a10c42))) (q (q (w 0x17945ab437b92fa 0x322e2d98b1f889a 0x143422685e501a1 0x219443d88690c96) (w 0x21b45e685ff1062 0x346258837b10ea 0x323e1bf89b50ab5 0x26fc49184a909c1)) (q (w 0x11342aa874d142e 0x1a842dd8c81192b 0x325264bc64b10e6 0x21a443a83d90962) (w 0x1a5a64cc86d06f6 0x141c5cf8c9b852a 0x318c1938b031932 0x193c4308c970ce2)))))) (q (q (q (q (q (w 0x344350862110d2 0x21b44be8bcd0962 0x3461bd887507b2 0x1e2625187891245) (w 0x14344348c95094a 0x2e7e43a83d910f6 0x21a43278b67192d 0x1a84310866f0ce6)) (q (w 0x2f341ec80d1173e 0xdec43a886d12fa 0x16dc1c4858c81a3 0x1e043b1859916cf) (w 0x183c11586db0b0a 0x19ec340861905be 0x2c7c2aa874f0f32 0x1b6e2ff844d0bca))) (q (q (w 0x1a023b1c1010391 0x1e8c3cc85cb16b2 0x1554306874d0e9e 0x15e422685e50db6) (w 0x21bc43d8c8b18b2 0x25f432984231062 0x21cc2588bcd10ea 0x21b41bd88690c96)) (q (w 0x11342f18b5696b3 0x16cc1e689e116fe 0x2da25abc4b110e2 0x3041ab821703a6) (w 0xf3c3f987ad0176 0x27842968925052e 0xdfc1a986970d2a 0x26542ab87570e1e)))) (q (q (q (w 0xc9c3e88b0303fe 0x318c33883130652 0x2d64350862116ae 0x21c4434864f10c2) (w 0x344435886d12fa 0x8fa0e9c4b1179a 0x29dc1ce82178e26 0x303a389c5e517a6)) (q (w 0x152c6074b5782fe 0x1c4c1ea8b570a02 0x1dd43be87a31366 0x219443785b30bfa) (w 0x146428b84b10bfe 0x146c3f988690c96 0x34443581d30a0e 0x1794436844d179a))) (q (q (w 0x323a5acc37b10ea 0x1f4443181ff06b2 0x184c18983290582 0x2da64be8bcd0ce2) (w 0x2e7e08c8253061d 0x61c0c184db1466 0x188c57b84ff071a 0xfe42814bd38cce)) (q (w 0x47c1c6800b0306 0x61c0dd4c0f89b6 0x4fc1cc8a3300ea 0x303c26c8113027a) (w 0xc2c12582531606 0x152c62c8609061a 0x2da4311866717a6 0x12c421188711716))))) (q (q (q (q (w 0x192c439864f10c2 0x141c28d87f310d2 0xdec068886b03a6 0x21b4226897d179a) (w 0xf6c135413d96b2 0xdfc53b85cb06b2 0x1d3411f870f0f46 0x156c376875d0eae)) (q (w 0xecc0ff871d0e36 0xc4c19487d109b6 0x12c42ff886510de 0x218432585190a2e) (w 0x2f340e988690c9e 0x1794436844d12fa 0x316209fc37b10ea 0x123409f86710c0e))) (q (q (w 0x192c4398423027a 0x2d644be8bcd10d2 0x2d5c4d9876e827b 0x13fc27e83d514ee) (w 0x4fe258887510da 0x13644d98c850fa1 0xfa453b83990ede 0x28cc0c3850107aa)) (q (w 0x11dc306830b04a6 0x31642bc813f091a 0x2d6409e869d0cd6 0x21d42118871089a) (w 0x21cc32788610962 0x146c3f988690c96 0x34443581d30a0e 0x25f45e6886d06f6)))) (q (q (q (w 0x26cc2ad413d90f6 0x2f743f9877d03fa 0x12c42dd8c7d089a 0x318c6398670827f) (w 0x192c4308873027e 0x1a5c14a88690c9e 0x4f4350862116fe 0x21b44be81d30a0e)) (q (w 0x10541cc413d979a 0x74e1948672827f 0x29a425d86190fa2 0x179422685b31916) (w 0x1f445e28ae887b7 0x16c2335c15b0652 0xc3c18580290c12 0x28cc129866b0ce6))) (q (q (w 0x152c0c381831026 0xf5428384fd0a06 0x146c28c87f30e26 0x17fc432886f07b6) (w 0x1e8c3bf86d9179a 0x1df44d98c570eea 0x11342d985e50bfa 0x1a02335c87312fa)) (q (w 0xf541ac84fd0a0e 0x15e41608a7710c6 0x1a7432e860f0c26 0x1dd43d18bcd0cd6) (w 0x11342fe87770f32 0x19ae2d9897d0bca 0xca43e884bb1909 0x3dc09b830c96af))))))))) (q (q (q (q (q (q (q (q (w 0xd4c5e081c1037e 0x19cc30c860b0cfa 0x141c28d87f300ea 0x16ec5fc83db1606) (w 0xe6423b87770f32 0x2d5c43885b908e6 0x17942fe877d1366 0x184209bc44d0b66)) (q (w 0x141c5f943db9572 0x218c1ac8681067a 0x19741ed82a90582 0xf545ab81370d3a) (w 0x11cc1cc83ff0e26 0x26cc3cc8c570cd6 0x1df43bb86b90f46 0x17942fe877f0eea))) (q (q (w 0x21c42d985b9089a 0x25f42ff886510de 0xd3209bc873179a 0x197643183db8582) (w 0xdfc5e1835306b2 0x1f443ab81ff0e1e 0x25f4189832916ae 0x94c5f3466b979a)) (q (w 0xe6c30485af061a 0xe3459e892315f2 0x2bdc27f83d507d2 0x113443a842309fa) (w 0xf5e1eb8c5e87d3 0x129450b86b51246 0x1b6c3cb879d0966 0x21bc1f485070cf6)))) (q (q (q (w 0x193c430883110ca 0x1134434864b10e6 0xfa630c88750bca 0x248c2578c5707ad) (w 0x285c39c86b51366 0x11343cb879d0f3e 0x280443143d78bca 0xf5c33e835306b2)) (q (w 0xe6c1d480fb1466 0x182c57c85ab061a 0xfa423484770c0e 0x19dc33a869d0c32) (w 0x21bc22685e50cd6 0x21cc329842310ca 0x192c3278861026e 0x21ec4be8bcd10d2))) (q (q (w 0x326c5bf413790ea 0x2fe42dc8b0313c2 0x193c325886110e6 0x18843378ae310d2) (w 0x21ac09e81370d42 0x2f34438837b01a2 0x2fb2068c86d12fa 0xaec3094137889a)) (q (w 0x1c405b413d8c4a 0xf5e3d5860e86f7 0x2f340688c910f0d 0xb0412b43e992fa) (w 0x174c341869e84af 0x30541d48b9b07ee 0x192c439893d0b06 0x1e1c1c6842310d2))))) (q (q (q (q (w 0x25f45e680d10d4a 0x26fc3d180188cd7 0x19ec2ce8797142e 0x17941ec89b114d2) (w 0x20c4432866b10ea 0x19bc30c887b0bfe 0x2f343c384d307d2 0x21ac4be80d10d4a)) (q (w 0x16765188a548033 0x660688bc90031 0xfdc02f80590175 0xe3449e8c15078a) (w 0x29dc23582168cd7 0x1e5c4df87a309c2 0x21d42f283d90cf6 0x21bc32588730cd6))) (q (q (w 0xecc2ff842310ca 0x21ac337861910f6 0x1e1c26983e910d2 0x25f45e680d10d4a) (w 0x643d68449088a 0x7ac108859c8cd7 0x1eb433585430aea 0x186443d8019088a)) (q (w 0xfa433b83130cde 0x344352878709a6 0x2e2200cc97d179a 0x21ac28a87f3185a) (w 0x134c00c850710f6 0x2f3406886a50f0e 0x1a9461743e992fa 0x134c00c850707d2)))) (q (q (q (w 0x25f40688bcd0f0e 0xfa65d782208033 0x134c00c86211925 0x2f3406887870d4a) (w 0x80c0f2401992fa 0x186433840d18122 0x1460288a9a8b3b 0x19ae03e809d15b5)) (q (w 0x2b2a341c2910505 0x123c5f8461d8c3a 0x2340438a328db7 0x19dc1948c8c8e27) (w 0x1dfe5f783988e73 0x28ca3c3c0df0699 0x204c3d683ab1616 0x7f40fb84410fe6))) (q (q (w 0xbc41a647ab96c2 0x29a602e843e9363 0x19fa54dc3f10bc2 0x43c0e6461b8c36) (w 0x2c0e169821e95b7 0x11a437d8c190c2d 0xfb41f8886b09c2 0x21842c18c1507aa)) (q (w 0x2cf6325864f10e6 0x2f3400c886710d2 0x1a7a5abc74d137e 0x21cc2c18a9b0f56) (w 0x11d41cc47ab8c96 0xe9451986fb16b3 0x21a25b4c8710756 0x155422285570f56)))))) (q (q (q (q (q (w 0x219c5e6886d16ae 0x2e4c27047ab8032 0x1e145b34b5794ee 0xb7c2fe86b30ece) (w 0x16a456188628ecf 0x184c308897901c2 0x1c4c04882c31026 0xf5421d843f00fa)) (q (w 0x6241ed443b96ae 0x21ac1ac8a3110c6 0x218422287ad0876 0x192c32788730ece) (w 0x219c418886f10d2 0x1d5c36c85ff0032 0x1ad43a687a3137e 0xd4c33d86190ea2))) (q (q (w 0x17943a787990d02 0x218a21dc87b10ea 0x1a7c1ac8a311636 0x1d3c3cc86810f5a) (w 0x219c21d887b0bca 0x16da21dc8750032 0x2c623c1c71b0f06 0x7fc40987d1022e)) (q (w 0x2dcc518c69f03ee 0x1eb4434801910ce 0x21b43d5843b0aae 0x10ee43c8b6f179a) (w 0x30523d5c40f1549 0x11445654b1b87da 0x25ec21d4b57889e 0xb7c22787828877)))) (q (q (q (w 0x1794340867b0ece 0x21944378b3d10ea 0x17fc00c88671062 0x1ad43a689bf10f6) (w 0x25ee3a787990ea2 0x166443484b70966 0x193c1298860967b 0x1bec1cc84751466)) (q (w 0x2da449e85b10b72 0x160c60a83e507e2 0x28c43d64b6790e2 0x29da5b4c5591463) (w 0x2554389477b8ef6 0x8fc3bd83d5087e 0x113c3d6871b0eba 0x21944378b69088a))) (q (q (w 0x13023bdc3290bfe 0x2eec53b44c18f46 0x1c8c11f869f0982 0x113c38d89e90eba) (w 0x21843bd8a310ab2 0x2194437864f0946 0x12cc25b85990bfe 0x219c43484bb0fa2)) (q (w 0x21d443d85e50032 0x21e459e886916ce 0x16da260c01910ce 0x12143c14723988a) (w 0x130459f42df85be 0x12164368bcd0876 0x183a260c3f1087d 0xb7c33d477b8c46))))) (q (q (q (q (w 0x251456142df8d02 0x2dbc24249458582 0x194c3bc448590f2 0x10ee242886d0876) (w 0xf5a242c6191871 0x18c0f24a318cc6 0x2cfe17182c6967b 0x73a5b4c2c506a1)) (q (w 0x2d9c43341cf8e86 0x2d9e4348b2f0032 0x56c0b8895f0b95 0x120c1eb8b150af2) (w 0x1d9c228897b08fe 0x1a0433d83530c32 0x192c3d186b50f32 0x155c3a687510e9e))) (q (q (w 0x21ac434883110de 0x11fe43d85e50bfe 0x7242e5804704d5 0x1e8c11f81cd1266) (w 0x1e5c3ae86eb0db2 0x113c33d871b0f42 0x25ec33985590c32 0x21bc32584a716e2)) (q (w 0x179432985ff10ca 0x12cc25b84b110f6 0x194c5b3887508fe 0x153440988690d3a) (w 0x64433854910d6 0x9a42e7426b92fa 0xb0457583510af2 0x724431815b09be)))) (q (q (q (w 0x1b6423484ab1266 0x21843a687a30eae 0x1214309447f8c9e 0x9ac4364483869a) (w 0x21b40fb8bcd0876 0x219c21d854d1026 0x16e4337426b8032 0xf5c24686da890b)) (q (w 0x188443985830c1e 0x2f34434897d0c96 0x1a7400c88670a92 0x197226fc43b04d6) (w 0x21840ad8b2d02e2 0x155c23f864f162a 0x18845b8867288ff 0x21d423f84b10ef2))) (q (q (w 0x204c434869d09be 0x219c2a4886b0a9a 0x10ec1358bcd0032 0x153440981f710da) (w 0x21b400c88670876 0x17f43a9855a84d7 0x11fe1ee85c88877 0x644338b1b165d)) (q (w 0x21ec286886b179a 0x137e434886d04d6 0xf8c23b8c170731 0x140427f8add07de) (w 0x2d9232ec54910e2 0x61c0c18a3304a6 0x94c2d7465d8cba 0x28cc2dc83a70db7))))))) (q (q (q (q (q (q (w 0xf8c23984770732 0x21c428084ff07de 0x295c2ad43a78a92 0x1dbc36c89b30cd6) (w 0x1bae00c88670ee2 0x110c2228b070cd5 0x1bac53b83d516a6 0x61c0c18a330756)) (q (w 0x19742bc83a702b6 0x192c327887310c2 0x146c3f9850712fa 0x21ec286886b0a92) (w 0x64433886d04d6 0x137c43a8869179a 0x19ae23b8c6089bf 0x16bc36a86b516f9))) (q (q (w 0x204c1d582530392 0x61c0bf88751466 0x19741d3858302b6 0x193c253887310c2) (w 0x219c2a4866b0c96 0x137c2a987790032 0x21ac3f98bcd10d2 0x21b443d850d0a36)) (q (w 0x19da1d3c26b0a0e 0x315226fc5bb065a 0x105c1cc4553874a 0x16ec19386708cbb) (w 0x18844308c810dd7 0x2f34434897d0c9e 0x2cbc436826b074e 0x25f23a9c86b10d2)))) (q (q (q (w 0xe9c3a987678d42 0x1de62a4869e8ea7 0x1d9c00c88670ea6 0x153459a43a7874e) (w 0x21b41d3869f0ea7 0x1e2a3b3c01910ce 0x2c6458580d1022a 0x2d840fb87d11026)) (q (w 0x1fcc3a9876703fe 0x21b41d3826b0a1e 0x21ac3d6801910ce 0x1d4c6038b348ea7) (w 0x21b41d3826b0a0e 0x21b41d381fd0fe6 0x261c1a6426b8f5a 0x1d4e08d81e2874f))) (q (q (w 0x644338a1304d5 0xc2a00cc26b1752 0x126c1cc426b8552 0x1e2e2f486928ecf) (w 0x1eb633884970c71 0x79a3f9c0dd023d 0x104c03c4831822e 0x219e0b384e290c7)) (q (w 0x17da436c5831299 0x1a16342863b0472 0x21be01380e10445 0x9f415282510b09) (w 0x7bc0f2881490e3 0x192c441487383d6 0x1a7422083ab111a 0x25ee152886092bf))))) (q (q (q (q (w 0x21824beca1f1121 0xdb43fa4a33811e 0x295e286850f112a 0x26be43089af0545) (w 0x2b763fa82030f5d 0x20dc585c065135d 0x179462687f49633 0x1ebc43e888f01a2)) (q (w 0x26bc520806104fe 0xd3a068c8370d3a 0x3444304b1b84f6 0x11144c086a1112a) (w 0x1a7404b8b19087e 0x141c33f40d1906e 0x1a842808603112a 0x5944498885043e))) (q (q (w 0xcec18d831d02ce 0x1f4c1ab837f067e 0x80c103887d0fea 0x21843d781e504f6) (w 0x9a402e806100ca 0x1c3c35c8799135e 0x11342ad87570e9e 0x220441b869d1112)) (q (w 0x32c074416581a2 0x138c097848705b2 0x1b344df837f034e 0xd5c3ab874d0e1e) (w 0x3a622688808197 0x32c2ac84451626 0x21f4442850f02ca 0x5ec0c781910fea)))) (q (q (q (w 0x1a74444883502b6 0x5e441b40cb906e 0xb6628d8b4e825f 0x180e430808f0f5d) (w 0xd4c1ac834d10f9 0x2cb618e88929633 0x2252597c27d06a1 0x2d3e4498b358d42)) (q (w 0x22025b0c5830bc1 0x1a741ea83d90886 0x110c22a83fa96cf 0x225222ac69d0882) (w 0x143c28a88870d46 0x20dc03089ae96e3 0x374301897b004e 0x2dce301897a935f))) (q (q (w 0x9a41514b7d804e 0x1ae4430833f1713 0x1fd443e835702b6 0x180c4d781e70406) (w 0x2d3a5c9c7af0d3a 0x156c2ac84c90a36 0x17e428d8680969f 0x263444386a1112a)) (q (w 0x80c3fa887d06ae 0x1a7430189af03ce 0x2ea65c987a10f5e 0x1114226895f1101) (w 0x32c10387d3169e 0x7ac4c68887031a 0x26bc0f382030fea 0x1d5c3d7869d0c06)))))) (q (q (q (q (q (w 0x21824afc1931726 0x25ea22ac4551516 0x1430184550056 0x223c5b384e488ab) (w 0xa8c3a6827d137e 0xac2268861169e 0x1c0d084551102 0x1f4c0f5815b000a)) (q (w 0x80c3fa8b71040e 0x221c4af888516e6 0x180c4d781e7131a 0x224a0d0c7af0d3a) (w 0x2d3c2ab8ba90992 0x32c0c58b930eae 0x257c4428b710342 0x1f4c4c6888703d6))) (q (q (w 0x79c10187f5040e 0x1ebc34e8603135e 0x4be0bd812e8197 0x1a740658b7d03d1) (w 0x82c3d741a18c06 0x130634e84c088ab 0x7924afc28106a1 0x180c34e80cb08aa)) (q (w 0x6840058b0a88ab 0x14344bb888492f7 0x38422a88870a0e 0x180c34e80cb03d2) (w 0x22445ad861692ef 0x155c3a687a30c8e 0x3840f281eb12ee 0x221c44184bb01be)))) (q (q (q (w 0x7a408887d308aa 0x2636301869d0196 0x22544d7c6a11301 0x25ec41b898d1617) (w 0x180c21f83d50342 0x25f4446497b8d3a 0x37c441864b0c8e 0x130441b897d81c2)) (q (w 0x32c0f4897b111e 0x13060d086030d3a 0x120c30c8a7910f9 0x2c62241c0cb0c26) (w 0x191c448497b8196 0x1d3c44187990906 0x156c07080df12ee 0x7940f581e901a2))) (q (q (w 0x684301869d0196 0x13042228455110e 0x1f4c25d888281a3 0x81c3d744838222) (w 0xc6c5f48680931b 0x1d3c387879906fe 0x20d443f85590eae 0x26343e981eb1112)) (q (w 0x32c0f28455110e 0x221253cc6030d3a 0x1a74283850d13ea 0x27d622a88870196) (w 0x1f4c26384c314f1 0x115444381e5131a 0x263606586030d3a 0x263453cc36315b9))))) (q (q (q (q (w 0x344241883713ea 0x1a7406581e503d2 0x115444381a10c06 0x34658584c1088a) (w 0x1a74065897d03d1 0x294c44744c18c06 0x1e6406f897b0982 0x22544bb85570e9e)) (q (w 0x7ac0f48483135e 0x180c34e80cb03ca 0x220a241c455110e 0x146c56e44c192fe) (w 0x7ac2418165131a 0x180c34e80cb03ca 0x344440844d0342 0x130459a8455110e))) (q (q (w 0x1a844f1816481a3 0x1a7406581e503d6 0x115444381a10c06 0x29e444a41658906) (w 0x32c0f280d102ca 0x3032065c69d0c06 0x1ac2068c4c9063a 0x19fa0b2c16902da)) (q (w 0x6861b0837f05b6 0x5ae0b5816f0d5d 0x5be29a85310731 0xc6c1bf44558ada) (w 0xb8c1a8448386aa 0x3441b44c1869e 0x1eba301c88b001e 0xd3a4bbc8610126)))) (q (q (q (w 0x24301497b86ca 0x25f62bc8c6a8c07 0x263624b848d0c1d 0x19a4d7c08b0549) (w 0x9f41a749e384fe 0x29e62c1898c93eb 0x11e256ec0990885 0xb8c34b4b0b891a)) (q (w 0x2cd6069821e9633 0x2d3e28080e509f9 0x268e2ad89a30cf9 0x7925b3c2470b59) (w 0x2dc62a3817d040a 0xfea5b1c48d16c5 0x9c1524b73881a 0x155c4e084e096fb))) (q (q (w 0x176420883f69727 0x28642134ba98bc2 0x180e4458602975f 0xd325ddc45b0ae5) (w 0x6040de4bc1858a 0x35c0e140f181e2 0xf445864bc3837e 0x9625e2c0c104ca)) (q (w 0x160c5ec4bc984be 0x18943084bcd976a 0x91c14f4bd38576 0xd3c071834a97b3) (w 0x2f9e011829e97bb 0x6ec0de829300f1 0x2fbe0b181ca97d3 0x27345f8c3a50731)))))))) (q (q (q (q (q (q (q (w 0x37c0108226939b 0x301e171837697e7 0x4fa607c0df044d 0xefc2828501091e) (w 0x30561198288827f 0x185c30782e7058d 0x2dce5b98440982f 0x9fc1514c19956e)) (q (w 0x30be12682a4985b 0xa9a61cc24f061d 0x952622c2250446 0x31562d585b104be) (w 0x175a62bc41b0bed 0x16ba341c5e10d06 0x16fc3384c5f879a 0x110c09f843e98c3))) (q (q (w 0x31ae258866e827f 0xa5c0334c738c32 0xa542fb4c7d8522 0x8c01285b09903) (w 0x11ec2478500990b 0x474607447b9732 0x184a645c30f0616 0xd6c19d4c8d81c2)) (q (w 0x35c0f1435b8556 0x18845ce83d6991f 0x188456b4b9d8d4a 0x177c1a182c69923) (w 0x1a4c34a840f05c6 0xd0c2ef4c938bd2 0x3256349869509de 0x1a5a64bc4f50d3d)))) (q (q (q (w 0x17841a1869f09d2 0xf5c3388993192e 0x39c6498399079a 0x1a8431086110c1e) (w 0x32541eb4c93931a 0x324c11e8595058e 0x184430780e7131a 0x1a52649c6a10c42)) (q (w 0x164c3c985eb06d6 0x2b8c337899305c2 0x39c64986a10ce6 0x324e31086110c1e) (w 0x10462ec84110bc1 0x1edc64ac64f0f5d 0x1ed622687b49933 0x621d6c3ad0059))) (q (q (w 0x8d41638c9d84fa 0x183c07383cd0b7e 0x113421d4c9f8c22 0x11345d7855a8877) (w 0x32861b18800975f 0xf341cc8c9f0821 0x177a64fc593131a 0xcb43c985ed04ee)) (q (w 0xe341ca83e709b6 0x325c61d45df85c2 0x26346498bc70bbe 0x39c64f86711326) (w 0x26341eb86110c1e 0x1456a8c548bbf 0x146c2ab4bc78506 0x327e12882a49877))))) (q (q (q (q (w 0x9fc1138ca3990a 0x16ec3c982bb178e 0x178462c85950bda 0x13d42a48bb5179a) (w 0x39c649869f07ae 0x177c4c686110c1e 0x221432788d28bbf 0x32141518948978f)) (q (w 0x17841a78063044e 0x9dc55a85d9052a 0x264c57182e10f26 0x164c30880e70ce6) (w 0x252630785df0cde 0x325e3078c9707ad 0x325a652c06307ed 0x9dc2f08949071e))) (q (q (w 0x19cc17087931326 0x177c337859315c6 0x177e308860f01ce 0x32924a4c44d084d) (w 0xd2420885e109f6 0x1764640834e992f 0x183c64b8c818822 0x1d2a64bcc930c22)) (q (w 0x1d2e483800d0012 0x228c00680091075 0x329e0c98350994b 0x454654c09b03cd) (w 0x894111829e9957 0x2f7a656c00d0012 0x2f7e151829f00b6 0x29ea652c00f1949)))) (q (q (q (w 0x2f745ef4a7b8a9a 0x32b60078cac995f 0x9bc657ccaf069d 0x32ce4128cad1963) (w 0x2094004800d0e49 0x18da65ac825001e 0xc4265bc6950936 0x263a65cc24d0232)) (q (w 0xd3265dc6111456 0xeba65ec351051a 0xf142d74cbf9836 0x160c2d84cc187a2) (w 0x33162c185ac9987 0xa7a663c2e90695 0x32dc6324cc984b6 0x2f8a65bc36b0bd6))) (q (q (w 0xe6c2d84ccb840e 0x31a61b58c68999b 0x18da667c48f08f1 0x106c2fa4a97952e) (w 0x1a4a668c6970d2a 0x38c1884c9b9936 0x33562f585d899a7 0x2a4c1a74cd784e6)) (q (w 0x23c0084cd984de 0x331a66dc09b012a 0x2a5c31a4cc785c2 0x1434287880e8c6b) (w 0x63c0c5884c952f 0x8240f34cdd913e 0x1d7c11f4cdf8a8e 0xf642124ce18d66)))))) (q (q (q (q (q (w 0x33961ec842699c7 0xfe62828ae707f1 0x2a5c3ff851b11e5 0x79402e834e952f) (w 0x2b142a04ae7831e 0x2fcc1a64ce78ae2 0x188434a4bf383ca 0x2fc20c807a99d3)) (q (w 0x2b9c5f94ceb816e 0x55c24c814e95cf 0x62c08881de8933 0x33b612d82a497e7) (w 0x1782677c27d1751 0x18645d54cf184fa 0xe341c7854099e7 0x292654b8a4899eb))) (q (q (w 0x33de5e080e50c25 0x11e267cc5e51051 0x9144d74cfb8a86 0x9ec1128cb519fb) (w 0x2141114cff84de 0x33fc151829f0116 0x22c042872499ff 0x117422f83989a03)) (q (w 0x2df60108b7c9a07 0x303a682c2911969 0xc3c1858d0796fa 0x342e4f0853e9a13) (w 0xa5411982391965 0x343e55686729a1b 0x19c433983cd1709 0xe3c5c286769a23)))) (q (q (q (w 0x344e6888639092e 0xfcc68ac1870a01 0x143428d881f0fda 0x175a68bc69d0a0e) (w 0x119268cc5d900ca 0xd32231c463071a 0xb9c1788b0500c2 0x346e148829e88cb)) (q (w 0x27bc32783291029 0x1741444d1d903a 0x8cc6648d1f854a 0xdc0a84d2184b6) (w 0x34961ec84e49a47 0x207a693c36f0d2d 0xf0449e4d298a1a 0x2c3414d2b879a))) (q (q (w 0x32d41258247058e 0x183c30b8625168a 0x91c4094d2d8b06 0x189465a85bb0b5a) (w 0x152454d4d2f8b06 0x160c1c9841707ae 0x32d254dc3f1176a 0x2f3464982b716f2)) (q (w 0x39c39283f11536 0xeac2c18d2f0c22 0x1c941f28b589537 0x2a6c1488279176a) (w 0x2a6e1d283ab104a 0xfc41cc84750e49 0x209454d85e10822 0x2a6e1d283ab0b06))))) (q (q (q (q (w 0x32d45acc5bb0b59 0xf945da85ed1a5a 0x188c31283990822 0x160c4128a9b0c1e) (w 0x204a54dc3a50756 0x170c6274d2d84fe 0x34c611982731a5f 0x204a54dca9b13dd)) (q (w 0x11e2699ccb504e6 0xf9c69ac3af000e 0xfcc3924d378732 0x1ea261bcc3708ee) (w 0x30dc5e640bb8176 0x188c54d838d0752 0x16ec6824d3993de 0x34dc57c8411176a))) (q (q (w 0x160c4128d390732 0x27bc31286231536 0x91c5a282829a0b 0x32d42dd85ad0056) (w 0x1c9269cc9ef0b06 0x16b4627802b0586 0x34f618782c69a77 0x19941d780070052)) (q (w 0x9dc1398d3b0b4e 0xe642088d390466 0x18943118a9b104a 0x34e62c1861713de) (w 0xb0c69dc64f1029 0x34e41d4881d0e4a 0x34162c18d050c2e 0x160c30882b71a75)))) (q (q (q (w 0x34ee334830e9a73 0x34dc27a839307ed 0x34ec152869f0d06 0x183c30880e7058e) (w 0x325a69bc58315f2 0x32d469b82c104ee 0xa457c85bb1a72 0x1c941d48c850056)) (q (w 0x183c30880e7103a 0x2a6c2c188251a0a 0x26545084c9793de 0xadc5bc8cb50bd6) (w 0x188464986a10c22 0xa8c4094d058b06 0x341464b8279150e 0x32d469bc58313de))) (q (q (w 0x160c4f782b716f2 0x17840318c809a73 0x160c31282c7168a 0x341464b800b000a) (w 0x205a640cd3913de 0x345c1348b45168e 0x17dc41085e30822 0x34dc2ef86a51a32)) (q (w 0x160c1548d391902 0x341464b8005105e 0x104461b4b4793de 0x325c0028a9b0bc2) (w 0x28ac30b89ef1a0a 0x325c6968583168e 0x2f3254dc9ef1a0a 0x189431485c3071a))))))) (q (q (q (q (q (q (w 0x315465a82b70c22 0x14032827f04f2 0x24f42c185b104be 0x9443924b479536) (w 0x183c308828301ce 0xa0a61bc62517a6 0x39c15d872504a2 0x27ca640c60f0c22)) (q (w 0x18a45ca886f061a 0x320431582e705da 0x16c44128239186e 0x34cc5a38a9b0b06) (w 0x24f42c185b104be 0x16405d462b9536 0x204c1288725150e 0x34142e183c907a2))) (q (q (w 0x2a6c49e85b104be 0x2ee2c1862b0bc2 0x8e41278d0d058d 0x18ec30888139026) (w 0x16c412f85c3071e 0x17dc11c8a9b127a 0x18ac2ec80bb0822 0x204c5154b478b06)) (q (w 0x17dc5a385b90732 0x2a6c2d8893d104a 0x160c31584110bb2 0x188c43640bb8176) (w 0x16e41cc4813871e 0x32d42f58813172a 0x209407382bd0c1e 0x2a6c49e85b104be)))) (q (q (q (w 0x160c31584110bb2 0x17ac31d40bb8176 0x18a42fb4813996a 0xe642dc88130472) (w 0x104405d86111456 0x16c412f862b0bb2 0x20942c18a9b127a 0x116c049843e8177)) (q (w 0x22c607462b8a8a 0x204e152830f0616 0x2a6e45584bf0fa9 0x1f7a5a3c3c90b85) (w 0x23f225cc4b9097e 0x30de25c87e90976 0x132646a84c90fb5 0x320608d8cd30ea5))) (q (q (w 0x2b142b883c90ecd 0xb323b3c5470aea 0x325e173860b01ce 0x334e1c7839308c1) (w 0x341661b84c911c1 0x22fa686c3d91235 0x1f9a68bc7d90976 0x185a696c8fb0976)) (q (w 0x17414f4d338b0a 0xc2c06f82cc9a6f 0x9fc4c842cd861e 0x34de69b82a49323) (w 0x15469cc41f00f1 0x34fe0de81c30d32 0xa926a0c0bb1055 0xfec4934d4384be))))) (q (q (q (q (w 0x7b43b14d45871a 0x351e04a8a3e8ec7 0x32b26a4c2b90699 0x352e2c88585048e) (w 0xd341a7827b181d 0x141c27f8a489a9b 0x8404189ac9a9f 0x35464fc81e503c6)) (q (w 0x1ea21e2c3c5007d 0x9f45824985930a 0x354e0798158960b 0x20da6aacc5b0656) (w 0x136a6abc111022a 0x218a6acc38d0726 0x164c5c2486380b2 0x1c4e0498712970b))) (q (q (w 0x33a225cc4b90991 0x45c6ab44c98d42 0x1afe2a586be99d3 0x3c26abc6a31425) (w 0x3c3c940f186ca 0x332e08a8cca8f27 0x32da5dfc1ed177d 0x28f45ca4cb78472)) (q (w 0x11c61c28470972b 0x1d9a3c1c58f0f05 0x291468847678b26 0x355611e8d549a23) (w 0x4fa60cc54d1831 0x1a843bf413f8a92 0x29c00280a88eff 0x4840038124814f)))) (q (q (q (w 0x4861628cf68153 0x3062068c1ff01a1 0x1a8c5aa41258142 0x228e4518ca496ab) (w 0x3066515863b0c21 0x329600280070331 0x79a67bc36314a9 0x160c56c4d5b804e)) (q (w 0x350c6564ad9927a 0xac2d38bc89abb 0x2f264d985568b4f 0xa7c69b82910511) (w 0x358620683f69abf 0xe561ca85951735 0x31344714d638b22 0x294a6b2c7fd11aa))) (q (q (w 0x1d4a6b3c74f0f32 0x93c6884d6982f2 0x46c16183109ad7 0x35be2f285ca9adb) (w 0x4960928d450761 0x170a6b8c0650d55 0x1d4a6b9c5ad1836 0x2a8a6bac11b1862)) (q (w 0x186a551c69d012a 0x216c1eb461b938e 0x35e630685869aef 0xa0a6bdc11703c5) (w 0x35f62ec85d700ca 0x3da604cc090b19 0x9341114d7f893e 0x4746224d819916)))))) (q (q (q (q (q (w 0xbc43384d838236 0x262e047898a9b0b 0x361e04f80990e49 0x303a6c4c5370d2d) (w 0x35ac1854d8b8052 0x17da6c6c2b70c4a 0x31126c7c5d90822 0x3c3ad4d91801e)) (q (w 0x364e4858009001a 0x30c265fccbf0b61 0xfc43554c318236 0x30c45064d95800a) (w 0x30c60508d811b06 0x173a6cbc64711a9 0x3740cd4d9987b2 0x36761e880409b37))) (q (q (w 0x1ea6cfc5430a01 0xb0465d4da1883e 0x306412585849b47 0xd2a6d2c2c11882) (w 0x3c1144da78522 0x36a62c88009001a 0x1e4a6d5c2690695 0x3c1114dad8566)) (q (w 0x66a6d8c00d1b5f 0x36ce5ee834f00c6 0x178c2f28a0b111d 0x36de13e8cae9b6b) (w 0x2cda6dcc5490a09 0xd8c5294d679ace 0xda46d64dbb8f32 0xc326dec351069e)))) (q (q (q (w 0x36fe1608c41004e 0x9c1248dad0619 0x370e137829e9b83 0x1a526e2c08b0e49) (w 0xd4c1a54dc78c6a 0x372e27884789b93 0x19ca6e6c5370335 0x373e350862d092a)) (q (w 0x37460118021061d 0x374e1e483c70ced 0x2a4a6eac4d7023d 0xa9a6ebc35100b6) (w 0x375c1a54dd9849a 0x376e06e83509baf 0xc326eec2bf061a 0x2a1c4ae4ddf81ba))) (q (q (w 0x9346e882a49bc3 0x3796127830a9bc7 0xc34187824b1b59 0x37a61258cbe9bcf) (w 0x33ce2718cf30cfd 0x20a26f5c19517bd 0x33246d44ded8176 0xc9c6d44def998e)) (q (w 0x362c1854df18646 0x16b42d882631bce 0xd9c1a64d8b8496 0x26c64d88ad69be7) (w 0x37d608d811d0f9d 0x1f8c006800f0f9d 0x7323f1c7e30012 0x21543094df7895a))))) (q (w 0x2bd435086969bf3 0x90c1874af58d42 0x9bc5ee4dfb864a 0x3c00482249bfb) (w 0x3400488409bff 0x700c8c7001e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14647012050793696149510),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,80274013634694),(12,174),(40,2028463814962558657141726528421931),(78,113810124980367),(83,927837191354318991),(84,100066162573463),(93,1094503917570736158),(101,141299459285046),(104,544988887400284185),(116,927841585306673206),(120,8117409665079062012051),(144,1099011912359174291),(146,38884584380628900704251967597477707910),(151,6715331001493094449206),(155,13577366647034503503951),(158,1121529911972421813),(159,8412701699742960402574),(178,123615100291544634567647238),(181,122407096840658888262115334),(183,1026944424931295389),(206,981886983952629915),(207,1026944424327389391),(208,14020966716625668972576),(231,1562766114872803342),(233,9445854496201421283481),(267,282281160255261593010564563010),(271,4206308038458818846738),(272,194621209395299),(273,91819019944070),(274,94018043199622),(275,98416089710726),(276,124804368777350),(277,220458792681506),(278,92918531571846),(279,95117554827398),(280,99515601338502),(287,194621209362531),(298,819750800968704134),(299,73450729886136926427529384),(300,1035927981128999046),(309,101167352037427),(310,163834346430474),(321,837765199746654346),(322,1053944579064430763),(323,1053937981860438154),(324,1053944578930204810),(325,1053944579064422538),(344,11289920813158069854226),(355,837769598330101906),(356,1089973376620331187),(357,1089971177462849682),(358,8929061902373466046630),(359,1089973376620322962),(364,4612122915973512822813),(367,517249969341432039186687935647780430217282),(409,136351858475160),(410,770203506942501000),(429,11585118260682304167978),(445,6383294111765278867592),(453,14794739153262386675778),(458,1058471821681836238),(464,16617114724944771795730637837180223498),(465,827042477460455760500823244872),(467,8965964399367460831366),(470,569514685130430389350961315975),(478,125732122559049518329413640),(482,896308694488260742),(491,1099011914909565140),(493,1094478076094898330),(494,12175256455500821782538),(495,12175328513094859710474),(496,827043686533867342118183862342),(500,4206335085348504633378),(508,70730351788228314701971594),(520,129207784546474),(541,3984965147614729855008),(549,12986944725439193096224),(554,633894217187867485659100414109),(556,1026937277300465809),(561,123159329751184),(562,134702725243019),(563,123159598211216),(568,282280555275775397087943393298),(573,599230082477696399194557923467),(575,7343049349592778218679346689310730),(577,1441184319908610073),(578,9445854496202428186825),(588,455616342022563348727372857480),(604,123155503849561),(608,102816485294234),(612,1139547611231781052),(623,9445854489054595588249),(654,1026944424931451080),(655,874063048175385205299556876368),(659,1026942225773822109),(668,1139536064882999453),(681,1121523315976560841),(702,194620672491619),(703,16242262243),(704,1013397337668722827),(706,15705358563),(707,16242229475),(708,136355079839911),(709,136355885326525),(710,1621361843598311496),(718,1153058409375268981),(723,128106460790951),(730,299613227499554069437905010722),(731,13724918087124272185396),(735,128108541313192),(736,67103057766501668680491147),(737,136355079848104),(749,8670987641972487217325),(751,77380440032896890051510454),(755,1657393389329055821),(760,138554371817676),(761,138554371817644),(762,130307833036972),(763,138554371571884),(769,819754099772031030),(781,12802603403636021887036),(782,2535590913185958623057218462302242),(783,100616656593031),(789,1013423729169260689),(794,77380403143911792570761396),(795,1117027414004367540),(796,1135041812513849524),(797,1135043461982617780),(808,15053083658781287170102),(814,1067478470241165512),(821,8966117539901095518355),(833,8670987639222433071242),(834,9482743481300378353868),(852,14351864145614343323654),(853,8486502186836680622214),(854,213311967100962),(855,14942159955973048975366),(856,15089733908562725388294),(857,224856839192610),(858,3481969),(859,3514655),(860,3547451),(861,37782879880570134554337340),(863,986376289995956366),(864,3449113),(865,3547417),(868,3416349),(869,3514653),(870,3547421),(871,3383583),(875,77380440028378443594170535),(876,3547423),(877,1044962120432017543),(878,218259769425954),(879,14499591248083033849922),(880,14757935753601934344246),(881,222108060123170),(882,56826413437437686706446470),(883,3186987),(885,9445854496202427916457),(886,3350827),(887,69823878608786598065922194),(888,3219763),(889,3350835),(890,3383607),(892,3383611),(893,1094503916161794222),(896,37783211994004011390222362),(897,80273610948675),(903,3547457),(904,3187015),(905,113809252556943),(906,14462787848422581518390),(907,14647165200672710262850),(908,3219811),(909,14942313105852063088706),(910,15052993570294320398402),(911,3219787),(912,3318091),(913,36272091640017462015459362),(914,711649014735487006),(916,1035908187906162790),(918,3023183),(920,3481935),(921,3514703),(923,12765628834750780817487),(924,633900564306715417388942475417),(925,3449175),(928,2842945),(929,2842911),(931,3514715),(933,8929034874177625145458),(937,8191178615430451511443),(938,702641815480746012),(940,101167352135815),(941,1116972981198831736),(944,3383655),(945,10551785325185745502233),(947,77380292409394807593762975),(948,2974017),(949,3416427),(950,1634856698018086938),(953,1053922586415644778),(956,17181663439),(957,1121529913046376658),(959,76473745623141674552754376),(961,297140974714950986839901093940),(963,846779544618852499),(964,240188176272923199417480724550),(965,9445872510601206137037),(966,11585118278274758623261),(967,837771247530205330),(969,1026919683100868776),(970,9445746397715199426653),(972,3416445),(973,1441184320109936669),(977,3383659),(981,1026942225639629000),(982,633901471628318969761451409588),(986,113259362132049),(999,684627416971264024),(1009,810742502202212376),(1016,247614909555980318217855205410),(1017,711653963477475462),(1032,1053937981860438171),(1033,6789226074075332485258),(1048,8191178615430451503246),(1049,9335151509363786260680),(1051,819735405792378934),(1053,837749804301860922),(1054,1135011022027186332),(1056,927821796849270862),(1058,98967590600790),(1060,981864992377716826),(1062,1008886590141939808),(1063,7822338331537795268742),(1065,8633918497494601515146),(1066,1053958323832209555),(1067,1094475876803010707),(1069,133605831188693),(1071,1135006073687965820),(1073,111611974123661),(1075,12765561280206010277917),(1078,74962366992199753001402566),(1079,116009685147786),(1080,8375664078813198925959),(1081,67102098297087161037758493),(1105,837768498281513018),(1159,16644522042),(1169,1504255607157899334),(1170,125359158403281),(1171,999912930287362190),(1172,1157538917245329550),(1173,16644882614),(1174,2629919),(1175,1445673074652561430),(1176,73752592536779443454320793),(1177,10551947470165694996502),(1178,708176663915671796788658708502),(1179,846779546229465235),(1180,102816283074587),(1181,8264979067335235330075),(1182,1094503917638443206),(1183,13892706439),(1184,1585320401054597151),(1185,1589788262728417294),(1186,73450729886136376067539078),(1187,100617260703894),(1188,1504255607157899278),(1189,100615380738099),(1190,9150625517433353994438),(1191,77379665184064755872301210),(1192,68916963049800271264268430),(1193,96218408665131),(1194,1094475876802961555),(1195,8523418188582915293334),(1196,73450766883216111613165715),(1197,136355146186839),(1198,1058448728514674830),(1199,1058448728715903115),(1200,1094477526137757846),(1201,828762948495417479),(1202,1094478076094898346),(1203,1157513075835953294),(1204,96722109052197495193927712),(1205,113811198918815),(1206,16644833376),(1207,136354877866071),(1208,126456320155706),(1209,1884281),(1210,2031846),(1211,113811668459574),(1212,10551947470165694996494),(1213,842272647530389658),(1214,127006881423459),(1215,16644489303),(1216,2031798),(1217,1040440377856114857),(1218,123155906691105),(1219,1094477525801844870),(1220,9482639877615610110094),(1221,8302034728504513446033),(1222,133605831155925),(1223,1135043461982617785),(1224,129758144094347),(1225,837771247731761298),(1226,1153060609203740843),(1227,2629947),(1228,1445688469694595114),(1229,37782510797050629058805791),(1230,7490080713748104462364),(1231,1044962122311065775),(1232,1139547611231568050),(1233,309520072655047510439846445088),(1234,1715924790516776992),(1235,77380439947316950446899353),(1236,67101286662872519668318262),(1237,8191286710067912761498),(1238,80273610948694),(1239,96218408689799),(1240,73450582312183786861117594),(1241,3514721),(1242,2892097),(1243,1445708812874547232),(1244,29319845686869884500394006),(1245,37782916796576828322414617),(1246,707150362641645626),(1247,3383643),(1248,2892123),(1249,2842939),(1250,3416379),(1251,3121499),(1252,1134987379708313724),(1253,1139536065151606984),(1254,626467483757186866425871523994),(1255,127005875364010),(1256,1414228693312036890),(1257,140754468774108),(1258,16913465468),(1259,12215107614),(1260,96218878427275),(1261,136351656362041),(1262,138550679928919),(1263,1040432131183337622),(1264,1139536064883155144),(1265,71031845175179849388621963),(1266,2892119),(1267,36271464193988486215516184),(1268,14315123807345938333762),(1269,140754468774076),(1270,136350045757470),(1271,16644292638),(1272,123709622239385),(1273,136351656951838),(1274,1058449279075868826),(1275,8191142586633432547467),(1276,8191196629828960985235),(1277,9445872513350522044600),(1278,133606032556210),(1279,16309330098),(1280,103366643826827),(1281,8191196639724632793227),(1282,8191340759860443791502),(1283,129205167055014),(1284,8191196638075298168971),(1285,1062978718233223343),(1286,932341340804694166),(1287,1139547611231699122),(1288,1094504467595583658),(1289,17181712591),(1290,127005875363982),(1291,3383631),(1292,2892111),(1293,1589814654229069838),(1294,3416411),(1295,1094503917571162290),(1296,9445872513350522175704),(1297,1508723469435748366),(1298,2031845),(1299,1044962120432017583),(1300,1040432130981970062),(1301,133605831123122),(1302,138548934582331),(1303,1089973374874959933),(1304,75264598438093461590319316),(1305,819742553087795254),(1306,121508115734677),(1307,116560246309013),(1308,66196252509633430609363084),(1309,8265123215508995563547),(1310,16309330130),(1311,102816082411659),(1312,113812004266123),(1313,1982567),(1314,140754200338616),(1315,842274297670213779),(1316,1135030266030686301),(1317,129206173802669),(1318,138554371612844),(1319,136351858475181),(1320,932341340737495070),(1321,1711436585058926652),(1322,4612208486565724749856),(1323,57128644878783260614418486),(1324,102816753819802),(1325,102816082665614),(1326,1445688469694595098),(1327,2213875032012842336282),(1328,11141234774),(1329,2028448957264014187361744988487686),(1330,30225580694789332557447174),(1331,977373487780929670),(1332,8191291231262544846987),(1333,8191291231259122057351),(1334,1711502556964683836),(1335,1711436585663029308),(1336,175934544478240),(1337,136349642858551),(1338,1711436585663029340),(1339,1630371791766306890),(1340,1094503917571219669),(1341,932333094467453063),(1342,129207784136843),(1343,114856623850986658133934123),(1344,1711436585662906397),(1345,8670969634171181908110),(1346,1008902534469902432),(1347,129207784038539),(1348,109413152178311),(1349,129205167054990),(1350,1117027414004408500),(1351,8191345281055680061587),(1352,3481963),(1353,103915594293390),(1354,11585073225236054728730),(1355,1135026963334570077),(1356,13892837519),(1357,9150422813659485626426),(1358,905332938857848998),(1359,1153058410180837481),(1360,1117027410178801816),(1361,1157521322240368779),(1362,1026942225639637192),(1363,936862535503962271),(1364,1103507267595632840),(1365,77379554490089513994674333),(1366,1121521666642092236),(1367,1116994424494465176),(1368,633901471628318967562361249993),(1369,851282596168302748),(1370,77380440032889742756085960),(1371,932356186829086879),(1372,8597223194669492920498),(1373,1035929630799093894),(1374,23879015370781403396653070),(1375,77380550735878780488450260),(1376,8191075032088930558091),(1377,1094477526070509718),(1378,9445746397715736666272),(1379,1153058410180575337),(1380,1094477526070542490),(1381,30226244885683271100694562),(1382,9445746397716005068960),(1383,1153060608667230421),(1384,981870486445580315),(1385,1914098568290648138),(1386,119310837670022),(1387,1099011914909311159),(1388,8966176093294126809288),(1389,10551929453568162258958),(1390,8191286724913870004363),(1391,1013405584341549195),(1392,1013412731167121555),(1393,1153058410180837545),(1394,29319845722898681519357974),(1395,67102319806644735907676311),(1396,10551929440923711389721),(1397,1094498968359362743),(1398,828762948898046099),(1399,27808651491856696322809878),(1400,127007620407462),(1401,1099011915513651410),(1402,1139547611298758829),(1403,70730351792736862400528588),(1404,1044962122311254216),(1405,1441220603993653277),(1406,12986944727638752886807),(1407,1026944424662892697),(1408,104576031414278396255133725),(1409,4206308040108220506130),(1410,1103511113872875695),(1411,1292586425275514912),(1412,10551803340134145040406),(1413,119861331779730),(1414,62871522074282909435568268),(1415,12765709902292852490266),(1416,9482639867718797721756),(1417,999913480378343563),(1418,29319845736440270149648410),(1419,8191070525190499868814),(1420,9445872510600199184563),(1421,846779546028163211),(1422,5866758253904959512715),(1423,37782879934616629288829007),(1424,29319698112943136233275424),(1425,950360688727310483),(1426,29319698112917294823981078),(1427,1657384043480358991),(1428,1585320401054588960),(1429,5903665248452677296264),(1430,1116992766971658265),(1431,1058448728716075162),(1432,1040432130579177622),(1433,9445872510601139028172),(1434,4206308054401871675443),(1435,1585320401323024416),(1436,8486502187386772472008),(1437,55918722804413952234209420),(1438,8191268687422998823051),(1439,851282596369686674),(1440,1589839395724034140),(1441,113811131588747),(1442,8966176068551625236614),(1443,136355079921832),(1444,68008792693332682669703302),(1445,1562802403186180128),(1446,1589788262728417302),(1447,999920078253801619),(1448,999886538786586657),(1449,999913480378728583),(1450,76473561155699288189870284),(1451,30226724537062932370325538),(1452,1121523315976249510),(1453,1630427868067356746),(1454,9445746397716005126177),(1455,896317493198766215),(1456,1094503917571096746),(1457,119861331779735),(1458,1040455772629418119),(1459,1044962122311000233),(1460,1094477525197996179),(1461,10551929453568162258970),(1462,9445854489055267061929),(1463,16980582622),(1464,1013412731167154318),(1465,579423041812259353445935464586),(1466,1044962122311065769),(1467,16711950558),(1468,1121523315976364201),(1469,1121529913046130869),(1470,11745288327),(1471,1139547611231781084),(1472,1414199006430838810),(1473,62870046267194771252543623),(1474,128108541313191),(1475,1711502556964552764),(1476,11745214507),(1477,1121529911972389045),(1478,4462655053787590042416666524139660),(1479,12765561280205473407007),(1480,104576695564619044209549341),(1481,29319845736440270149992480),(1482,9298276039463033012434),(1483,29319698112943135964528654),(1484,8191340772507713495179),(1485,8707921672962785788108),(1486,76473745663678469648425178),(1487,1040432681274515591),(1488,9445746397715535364256),(1489,1292583126337929242),(1490,846779546229530781),(1491,1139540463198109884),(1492,8670987648019868237962),(1493,134156727500883),(1494,8296213655892576140887563882840074),(1495,3579064710502537232398),(1496,4612172457219889520669),(1497,633900564749437275705580118194),(1498,1094504467595583690),(1499,9445746397714998075537),(1500,16980386014),(1501,77379554490089513927573649),(1502,1860065263333138458),(1503,10551947485558790660121),(1504,1094478076094660755),(1505,8117414157133615882380),(1506,8597119575042276073612),(1507,14631223386),(1508,1932097572630626336),(1509,1878069771875614780),(1510,9298253517067185127626),(1511,27808651527870649867649046),(1512,157783945576480),(1513,1121529913046163637),(1514,9445872510600199233693),(1515,1135036313882042570),(1516,127005338452137),(1517,9298217483321558556876),(1518,103366643761299),(1519,96218677207186),(1520,297137347494842347175700660290),(1521,8191075032088662122631),(1522,8191345281055143190687),(1523,96218677108871),(1524,544755278406032920444406988938),(1525,1878069771875745852),(1526,1657393389530579024),(1527,10551947455322220896270),(1528,8523422699330979070151),(1529,6899802946929194852494),(1530,12765709898993713274909),(1531,544757697290793403921059741836),(1532,9445854495651665469621),(1533,1441205211099496473),(1534,1558361475721682970),(1535,623996742166823858302160109778),(1536,1139544311555612853),(1537,1504253408134668358),(1538,1094498968963268755),(1539,1135011021960085660),(1540,36271648864116496652468258),(1541,1445708812874612768),(1542,3579082729847909711904),(1543,98416425255046),(1544,8670969634721742667915),(1545,1504313881341321230),(1546,1053944578863079562),(1547,8966135548799832473746),(1548,9298276039463032750258),(1549,127008761258150),(1550,819750801304248454),(1551,76473524203656097062863002),(1552,3579064710502537543712),(1553,1135043461982617789),(1554,73450951463264434129682638),(1555,8929066404872709161106),(1556,1139544311555645621),(1557,846779545692643467),(1558,129204361478283),(1559,100617059156103),(1560,7637780809464249835658),(1561,101167351947411),(1562,6369280803736230665563365718851643),(1563,1117015863091470423),(1564,1040432681274695830),(1565,12987070831177165439005),(1566,1058449279075852442),(1567,1094478076094898315),(1568,1094477526137757862),(1569,534854176828936409132123234440),(1570,788210208669253766),(1571,175934276075552),(1572,3911160132179350274058),(1573,17181663391),(1574,37782916796570231252451357),(1575,8560329705972183711912),(1576,8929061901822569136274),(1577,1153058410180575321),(1578,8523413684433464967302),(1579,138554371711148),(1580,1044962122311344334),(1581,1121521666105114777),(1582,1441220604195176480),(1583,1040450824424702118),(1584,77380440032889740876775592),(1585,1139547610493149365),(1586,9445872505652396908717),(1587,1139547609687875765),(1588,76473487157030168680571050),(1589,1153058410180968537),(1590,842273746773524627),(1591,8966176069101918019757),(1592,842273747780214938),(1593,1153058409374720089),(1594,9445854489604351516841),(1595,9445854489054595702953),(1596,1711502556964675676),(1597,5192913417960998179557891159752736),(1598,8744666513181148037259),(1599,9445872497405053075629),(1600,8191178618729053544595),(1601,1558361475654434842),(1602,127008760782983),(1603,119310837670039),(1604,76473745663678469782593736),(1605,828762947891486858),(1606,1099011911687790739),(1607,8191075032088662155411),(1608,9335174031210079281335),(1609,9335174031210683580598),(1610,12214992983),(1611,134704335896755),(1612,1491088),(1613,1153060609204125869),(1614,15772115115),(1615,127005338222727),(1616,1008892086827352125),(1617,127008761045127),(1618,837756402579759239),(1619,986391134678106271),(1620,8191142586633432514695),(1621,8191142586633432539271),(1622,1026919682832433320),(1623,103366643802282),(1624,103366643802285),(1625,56826413414915290053197854),(1626,810742502202261534),(1627,77380587624863328481271981),(1628,824256600088977543),(1629,9298276039463032791218),(1630,102816283992218),(1631,1040455772562309254),(1632,127007083249801),(1633,1094503917571063974),(1634,1094503917638443174),(1635,102816753819818),(1636,101716571013289),(1637,999886538719502471),(1638,127008760971335),(1639,121510666330258),(1640,9445872510601138765996),(1641,117112015798416),(1642,1139539913509019818),(1643,1139539913509036205),(1644,842269349196808334),(1645,96217938935951),(1646,8264857502583775559738),(1647,1013397337601654926),(1648,4206317070949995151394),(1649,12322906976431257542726),(1650,12322906976431257542670),(1651,5192920848324896149784143856926876),(1652,716156463526002742),(1653,51989713904173907562283144),(1654,101716571005070),(1655,71032730812578761746538634),(1656,1058470170803527855),(1657,7708172377343631389729685710012442),(1658,1135028616763613340),(1659,4612208486565456117789),(1660,1053929182612791326),(1661,1013432525933666450),(1662,96218610016391),(1663,56523923683067255363608606),(1664,6457072074813548388382),(1665,1026944424327389329),(1666,136354475475033),(1667,98418035974282),(1668,828762948495523978),(1669,626466576915257210063367504028),(1670,9298212923638247186507),(1671,77380440032888643043033272),(1672,9445854496202360815783),(1673,5192920855579188991284658006556839),(1674,8191345281055142944907),(1675,927825092632322126),(1676,129758144512139),(1677,130303873360038),(1678,101715430023198),(1679,8633913992245572624550),(1680,1053944579802652841),(1681,65289410570967669760229521),(1682,12765628834750780792858),(1683,9445872510600199184541),(1684,8043492053604476100638),(1685,1094503917571219657),(1686,8634085116382599127127),(1687,74961924229792541808378024),(1688,614089292400864661346956189867),(1689,1094503367748239538),(1690,8043735295270669844679),(1691,11745411211),(1692,1067447679351627914),(1693,9482747978299311702166),(1694,56221839824645732097507474),(1695,5192923322692562860233022061576336),(1696,1058472916629209118),(1697,128104850071694),(1698,70730351783723065471516810),(1699,102816082550923),(1700,846779546430816403),(1701,8634098642579275219111),(1702,6936818041062713122950),(1703,76170591776981236353024093),(1704,549701900628450086569601278038),(1705,65288783476248604570755208),(1706,75263159357832243644145800),(1707,16980385999),(1708,123159866613912),(1709,8191106557836413485191),(1710,8597209658031483486350),(1711,1067481767030939814),(1712,981899631557959818),(1713,129207985979598),(1714,623989485401600664824447459360),(1715,37782879903088682245521440),(1716,8191178615430451536019),(1717,77380440032864450968412327),(1718,1094475325906346131),(1719,1630371791766306858),(1720,69521425914549045226987654),(1721,1117019716348870822),(1722,8191183131674529751187),(1723,1099011914909589722),(1724,126459072635059),(1725,8191178615430451511449),(1726,8707921672960638042284),(1727,1103480874954039442),(1728,6789226074074862731402),(1729,6752296548333794738314),(1730,9445854489602539585717),(1731,7637740263321761865758),(1732,9445872510600534786205),(1733,571997215260334315930247307402),(1734,77380440028360851341090991),(1735,1135036313881641130),(1736,564555066033151200969620537478),(1737,1116991675178483832),(1738,8671005664617467854987),(1739,15033327712),(1740,13355924648408021327914),(1741,8043492070650799120522),(1742,1049431082355728518),(1743,1013430877135913114),(1744,1067447680156934282),(1745,76171477315281164759933111),(1746,5111781311830583955540573393682601),(1747,1067456478330634413),(1748,124806650757288),(1749,103366643826731),(1750,8412557571359201657000),(1751,68915413320611904489603206),(1752,8412526040113757872262),(1753,65893947393870761792094364),(1754,61057653792573688533327926),(1755,129205234262191),(1756,986403781008244890),(1757,1878069771271634973),(1758,68915671624569631903293594),(1759,1094477526137757831),(1760,68915671629080378624761991),(1761,102816082665638),(1762,52896334436872588398510110),(1763,77380587624863328548389044),(1764,102816283967549),(1765,995412080042664082),(1766,626465670110198494160244326538),(1767,1139547609755197624),(1768,101167351849095),(1769,1153058407831904440),(1770,75263934283211826116313222),(1771,6899884020519922909323),(1772,824254950485901447),(1773,842270998262898835),(1774,842274297670353043),(1775,828762948696760467),(1776,8670987630975357599883),(1777,101167352111239),(1778,1040432681274720431),(1779,69823878640316744065187990),(1780,8523413688831578546310),(1781,986391134476779675),(1782,1094501713648107550),(1783,8375664084311025746090),(1784,1121521114201645228),(1785,1139513522210095258),(1786,6752224486891466080280),(1787,10551929462364255281166),(1788,73753441168057331587858579),(1789,824254950418882710),(1790,846779546028318867),(1791,8412526040113959207050),(1792,927840490828922958)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2457769,get4 s2457769 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2457769 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ffa15ac2b50615 0x72c4bc8e0382c2 0x16762d9859c9c0b 0x2392703c6210ce1) (w 0x380a704c8c307b2 0xf645774e0382e2 0x8bc12c8d3695df 0x3836134829e9c17)) (q (w 0x383e08781010fb5 0x3400780091099 0x3c00480109c23 0x15403c4e13801a) (w 0xa8a70ac1c3037a 0x385e00280230512 0x38660b381710fd9 0x226a70dc1630fed))) (q (q (w 0x38763ea88170206 0x383c3e981031105 0x23de47b8e109c1f 0x3400780090e51) (w 0x3c3a549039206 0x38461ea85cc8e97 0xd4270fc19f1625 0x65c14085e11af2)) (q (w 0x33525ccc69d1732 0x198456b4cd584ee 0x2f9c1514d799b46 0xc5c0f9837e97cf) (w 0xcf4026826c9c43 0x3234186426d8676 0x303c6464e238586 0x389620f85f6991b)))) (q (q (q (w 0xbc423289370445 0xbb4185830d004e 0x1bcc3c2446585ce 0x1bce16b82b10b6e) (w 0x24de324864f11bd 0x135c33987670ced 0xf2c059803e8ecf 0x165c2c9866e9c4f)) (q (w 0xe7c1ec89109c53 0x2bfa715c429084e 0x38b646c87fd0a6a 0x209a717c00b058d) (w 0xa7a718c7e503e6 0xb043094e338602 0x322e69b8c8a9c6b 0x234a557c239155d))) (q (q (w 0x38e60b88e378c82 0x72407d89d10621 0x1c1412d86cf0df2 0xb441aa8483066e) (w 0xcce094833303e6 0x1af41dc80eb0269 0x12435886a90e3a 0x26cc0e5833f0ab6)) (q (w 0x142436786f90d82 0x1c24386850f0a16 0x7cc1bf80d10e0a 0x196a075c0ff01fa) (w 0x142434b86190b6a 0xc4c34e85070a16 0x4d642188d71162 0x3f407f804b14c9))))) (q (q (q (q (w 0x26fc0e481cb171e 0x155c3ab874d0db2 0x1f453045b583e6 0x1b6419b81cb04b6) (w 0x4d434b879105da 0xd6447185b50a0e 0x4a4329869d06a6 0x210c46b88b103e6)) (q (w 0xdfc075892e826b 0x210c46a88d3026a 0x12e40f988b111ae 0xc4c71c83330252) (w 0x1ff2075c6410ca6 0xd641ab88e31b12 0x93c68d41298d3a 0xcce14b80bc826b))) (q (q (w 0x7ac22280bd0f6d 0x196e12282a48b6b 0x1af604d811503bd 0x22fa3c8c087087d) (w 0x1c6a68dc5d707da 0x36dc44d4d898a2e 0x26b271cc35306b2 0x23c4b381e502f6)) (q (w 0x20743db87fd1956 0x1a740f581f703fa 0x78a71dc1ff0fb6 0x16644ba4ae795ce) (w 0x179e22785e69c7b 0x17646c78295195d 0x39064348e3f84fa 0x1c4c4d68a890881)))) (q (q (q (w 0x3842389c69d1482 0x24c151843f04d2 0x1c4c45f4a898d3a 0x1c4e2fe8b27088a) (w 0x35463fe817d1aa1 0x17e446983e11a35 0x346e33e850d0bc6 0x1acc13682d70cfe)) (q (w 0x1d743af87210dda 0x8842cd859f0bce 0x285c32287990d6a 0x1c14383870b0df2) (w 0x1a9446a884311ae 0x21a471f889b1c72 0x1a84471857911ba 0x346c0d04e119c7a))) (q (q (w 0x1ad439887970bce 0xb6c13686fd0df2 0x1c8437686b305a6 0x167c110875d0ebe) (w 0x38441bf86450b36 0x38e471f8e3b1136 0x210c46b88dd10d2 0x238c35288d50af2)) (q (w 0x1e0a110ce3d0d42 0xdfc28c851705b6 0x167e2f28a530cfa 0x1c8628c85170e39) (w 0x346e45f84451511 0x1e8c35a81370bfa 0x38462f287050e16 0x19f428b82db0e45)))))) (q (q (q (q (q (w 0x1ddc4d987990ab2 0x2a223bbc5fd0efa 0x167c45f87970f46 0x1ddc2228451089a) (w 0x210c46b88b106fe 0x1edc7088e3b0bca 0x9ec437477d90d2 0x2bac6bc89611882)) (q (w 0xd4c1ac889b195e 0x19342cd88830efa 0x8842bd88df10d2 0x1a9446a86530af2) (w 0x88671e86a111c6 0xc2a2bdc3f30bc1 0x93c1548a899976 0x236c2bc886904da))) (q (q (w 0x8842be875f0dda 0x112e262844a9977 0x1762262c5191b11 0x36262f1884504e6) (w 0x181438a82ab07d1 0x210c46b865304da 0x15f43af86ed0e32 0xfa638286f90442)) (q (w 0x18143008a7f0675 0x1e6438286f90af2 0x8e46c746058e0e 0x39c19d82c704d2) (w 0x1bb6308860f0552 0x1f6c40e8d510f6d 0x7ac0ff81f703fa 0xfa465d898094ff)))) (q (q (q (w 0x237c38286f90cf2 0xfa61ac88dd0c0a 0x93c302c5ff0599 0xc4c18a88830e2a) (w 0x21a41688e3b06fe 0x194c35288d50d66 0xb4646d884311ae 0x944d682c31511)) (q (w 0x93c2d88d37054a 0x21a411088db0af2 0x23844c0863d11be 0x226c1ac83e905a2) (w 0x15f43af87191c82 0x19e4110857911ba 0x15f61288b6487d3 0x35cc14f8d371829))) (q (q (w 0x34dc1198d8a8e33 0x26b2544c24f1ae6 0x30e41278b7d1a6e 0x2cdc68d855896cb) (w 0x32ee0478b70982b 0x1c6268dc1811a91 0x85a38cc981049e 0x146428b86010776)) (q (w 0x17ec529867d0ab6 0x1c3470887991366 0x88446b88b10e0e 0xb6c67042178bca) (w 0xeec2ad42db8c02 0xb42300c4510bfa 0x145c30087210dbe 0x1ad44d98c150a32))))) (q (q (q (q (w 0x1e5c3ce879f0f46 0x85c1bf82db0cfa 0x1a9446a8e3b0f6e 0x210c46b88b10e32) (w 0x171411088db0af2 0x226c1ac83e90bca 0x235c16d42d190d2 0x260216dc2211086)) (q (w 0x291c3ed4a899512 0xc5418d87131106 0x13143b286e30b1a 0x1ad44d98c150c02) (w 0x1e5c3ce879f0f46 0xdfc18982db0cfa 0x210c46b88b1042e 0x29fc32983e90bca))) (q (q (w 0x1edc34e86a511aa 0x88446d82d11512 0xc2a10bc8d90af2 0x267c1278dad0cd2) (w 0x8fc324888316f2 0x32bc359826f0ebe 0x2a2410b835306c2 0x15e442188d911ae)) (q (w 0x21a4168822111b6 0x30e406f830a842f 0x93c6b9826316ca 0x88446d8579133e) (w 0x1a844c088690d42 0x35ca10bc21711c6 0x2112110c5ad1a86 0x189418582d18486)))) (q (q (q (w 0xcec15486110cc2 0x375a16dc26904e6 0x94607436184f6 0x350c69b8c390616) (w 0x93c2d88d7304c6 0x6044d643e9933e 0x16d603e85b48b1b 0xe62389c0690371)) (q (w 0x44c18847659836 0x2a2604987b694ff 0x305634e84450882 0x236a6a4c2731be1) (w 0x354632689370b06 0x25d431e858311bd 0xf644694d8b91c2 0x384604781e49baf))) (q (q (w 0x34dc152808b1359 0x38f65438c2c9c73 0x16c46428093075d 0x19f2720c2a51836) (w 0x1bb430c86251b12 0x91c1278883126e 0xce435088e31c82 0x1c1c3cc87050df2)) (q (w 0xcec6f8826a8ddb 0x93c14f826904e6 0x1be43768d511106 0x19ac3fe46ed8e0a) (w 0x141c286851b11a6 0x1a042fc85589b13 0x26cc3cb8d891c87 0x1ba413686ff0df2))))))) (q (q (q (q (q (q (w 0x24dc17c83150dba 0x94412789ad1106 0x210c46b8e3d1c82 0x38ec46e87b70d3a) (w 0xd6443486a511aa 0xb32722c6a111c6 0x2d961278b65056a 0x39146a885831106)) (q (w 0x1edc376837f0626 0x1a9446a8e3b11ba 0x238c1ac833910d2 0x362434046ed8d42) (w 0x2f9c2ec89ad0bc6 0x1c1c37c879905b6 0x1a9446a869d0e0a 0x185a16dc6a111c6))) (q (q (w 0x9344d682c31646 0xb6c1bf83131026 0x1a9446a8e3b1c7a 0xb6e35088e306b2) (w 0xa7c69b8d491025 0x21403489e297cf 0x1ff44d6818707e6 0x143428d8d8911a6)) (q (w 0x1e644d98e4293c7 0x8a26a4c7070e1a 0x178c30c89911c46 0x1682721c6810cfe) (w 0x22fc2fd8c150736 0x1d844d98b370ab2 0xc4c72187970f3e 0x9344f18d4906fe)))) (q (q (q (w 0x220c16d8be70482 0x1bb446d864d1486 0x1edc10b869d06b2 0x38ec35088e311ba) (w 0xb6e43486a511aa 0x2da42ac815b1285 0x8a42c3844d1b12 0x21412788bf103a)) (q (w 0x93403e8093011e 0x354414f82a31106 0xb6c44d8e3f04fa 0x1a8446a88e31c76) (w 0x1edc434869d0d4a 0x362c1f442db91ba 0x237416d898112ea 0x21451f42db90d2))) (q (q (w 0x38e412889ac8b43 0x145c3008be08ddb 0x352435a89b30a32 0xdfc3be870b0e1a) (w 0x38ec2f283590c92 0x93c46a88e31106 0x390432986a50d42 0x235c45885990e32)) (q (w 0xb6c2e287b710d2 0x2f7c28047618672 0x172c46983d504d2 0x141c2868d8914ee) (w 0xdfc3828d490f46 0x238c71d85e506b2 0x290c35286a111aa 0x1a743b088db12ea))))) (q (q (q (q (w 0x1d8616d8869042e 0xe241dd85b71345 0x30242fd83898f0a 0x192418a877d0d66) (w 0x235447188830bca 0x194c35286a1049e 0x235c2cc87191c82 0x17143db88691086)) (q (w 0x1c661be837905b6 0x2762409cd371025 0x26945294943810a 0x21144a189ad1b12) (w 0x204c126824316f6 0x2354471877d0bf6 0x191435286a11106 0x25d44b9864d1486))) (q (q (w 0xde41be871911b6 0x21a434e87610626 0x1c6619c82db0f6e 0x234c37683d51a29) (w 0x141c2868d8914ee 0x1c146a48d650f46 0xd643be837f0bf6 0x23544718e3b0bca)) (q (w 0x1a7432986a50d42 0x16143db8869042e 0x171438c857f0bfe 0x29fc557421785b6) (w 0x38e440982890586 0x2604127829f1a6e 0x278e12788128ec3 0xc5435983891811)))) (q (q (q (w 0x1df42fd89e31106 0xc4c1bc837d0bca 0x1a8410b88d511c6 0x16643b086530d4a) (w 0x1c642bf85850bfe 0x21a442188d70672 0x85e16d85c50f6e 0x185c13780e516d1)) (q (w 0x24dc5e982c5108a 0x1bb4123824f1106 0x204a1bcc5a11c82 0x2bac6bc896110de) (w 0x236c3268a431106 0xde62d086a106f2 0xde44c083e912e9 0xe266a4837e86f3))) (q (q (w 0xd8c1a681810ff9 0x17ec4d2471986a6 0x362438c877d14a6 0x1a8446a88e31c76) (w 0x17fc34e86530d4a 0x16842c286ed058a 0x21a43db83790afe 0x85c44d82db0b8a)) (q (w 0xebc1c7898e8bf7 0xcdc1a689830d0e 0x44c06e809305da 0x278c63682a5191a) (w 0xb142fd8981049e 0x15fc2c286ed000e 0x85c44d85a106f2 0x21a43db82db0b8a)))))) (q (q (q (q (q (w 0xb6e04c82a2842f 0xfb45a7437984fe 0x1bb66428cbe8bf7 0x1ff238cc3d51291) (w 0x5c440e47618a36 0xfcc5cc477d91a6 0x25862228b529027 0x2b024d2c09f0549)) (q (w 0xfb45a949e382f6 0x1e7c32c8bc894ff 0x303232cc67f14aa 0x195632c86570caa) (w 0x184232bc3ef087d 0x196646e88831aa2 0x237252ac16d0d51 0x135c3394b999aa2))) (q (q (w 0x6ec71681529793 0x2d625f0c1a5041e 0x2f9e2c18b59848e 0x236a606c08114c9) (w 0x21145f38c158c9a 0x220c32c89810c4a 0x220c49b88dd04e6 0x31b65f388448cb3)) (q (w 0x1dd43cb86010b3d 0x1dbc3d1870f1366 0x167e2f285cb0ee2 0x1dd613488b103ee) (w 0x234c3fe820f129d 0x56c0b881610a0e 0x388419f8a530fb6 0x1e8c38786b90f2e)))) (q (q (q (w 0x23542f285cb0ee2 0x18442bc86430eea 0xd64441821711b2 0x226c32c8269103a) (w 0x33842e547758bfe 0x1e5c35c87a306b6 0x19342f2867d0f42 0x210c46b87750c32)) (q (w 0x196413483591106 0xa221adc5ff1136 0xd6c49b46598472 0x16d4215435b9106) (w 0xe6c189837f084a 0x24f433b870f142e 0x1e843cb8297117e 0x21142a98d2b0b72))) (q (q (w 0x178c1ea83990cfa 0x28ac5f386190c4a 0x177c20885d90bc2 0x26043268d5111b6) (w 0xd64441821711b2 0x116c2ba45b591ba 0x1ba413647758a8a 0x253e49b88828dd3)) (q (w 0x14c468145b58b6a 0x2edc57f85750ae2 0x305660a888299c3 0x146428b850d00a1) (w 0x294c53b859f0c02 0x235c45884230bca 0x2502028c1f70bfe 0x113433e85b318e6))))) (q (q (q (q (w 0x167e10b85e5026e 0x15e42f28a6d0c21 0x26cc2cf88bf00a2 0x1c343d187990d6a) (w 0x190c38287070e16 0x23540fb837f1302 0x387c4d640519106 0xf542838d9f16a6)) (q (w 0x1e8c3cc8a7714a6 0x23640cf87050e0e 0x1f6c0f589a694db 0x67c5368e2106fe) (w 0x184c2bc847308ee 0x269e10b88d90c22 0xbf42838b5d1265 0x1be44df833d09c6))) (q (q (w 0x1e52536c1710d9e 0x1e5c1bf8a5303d6 0x1e561ac8a6d0e0a 0x234a536c45b0f6d) (w 0x184c4d384690f2a 0x29b42a28359042e 0x7ac4f88574934f 0x1c3c710837f0fb6)) (q (w 0x269c30c867d0f42 0x85c2a285e514da 0x269e4c083591106 0x56c26b8e0f0391) (w 0xf542838d9f0ada 0x1e8c3cc8a7714a6 0xdfc38287070d9e 0x15d471687da94db)))) (q (q (q (w 0x7ac0f981ef0ae6 0x85c3ca88d314da 0x1e564c083591106 0x340c2fe84cd153d) (w 0xdfc38587b70d6a 0x17941ac821711b2 0x33843fe45fd888a 0x7bc3ed8a6d8f6e)) (q (w 0x1e542fe81eb03e6 0x17f64c0821711b2 0x5c41ec876d0b91 0x11a42fe854311a6) (w 0x179430886130af2 0x14d401b83988bfb 0x340c03885770182 0x137c3db87fd108a))) (q (q (w 0x1f6c0f581ef13e2 0x1e843878e2106fe 0x186431186250cfa 0x269c45f85e50bfa) (w 0x85c46c80511302 0x14640e83591106 0x10ec45f8a89054d 0x19cc2d985a50962)) (q (w 0x7dc10b86110ce2 0x8fc1ee8a768bfb 0x1d7c3958b270bce 0x180435980471812) (w 0x26cc49981cd0392 0x1e7c36c87a30d6a 0x19f43d087970f3a 0xbec2f285fd0c32)))))))) (q (q (q (q (q (q (q (w 0x210c46b88d503ee 0xc4c2cc85ff06b2 0x375a023c3150632 0x15d445f8a770a86) (w 0x340c1098775047e 0x1e5c3db875f0f46 0x188c2f2867d0d66 0x11c26b86730c32)) (q (w 0x276c18a83170fb6 0x30542cc80510626 0x210c46c88d70bfe 0x20741ac8883042e) (w 0x84c3db40478b6a 0xd6c023893680a3 0x2352023c89b1106 0x7ac0fb81ef14da))) (q (q (w 0x7cc3ed821711b2 0xf762228aa686b7 0x29ba2dac08f0f6d 0x1844d645e78c32) (w 0x1c344d98b368bfb 0x77a3b6c37f0ebf 0x11e23cac11102f2 0x294a3cfc6171456)) (q (w 0xf6453b87a30f2e 0x1e7c2bc858311ba 0x1edc3fe808f0f2a 0x7ac0ff81fd0fb6) (w 0x153445f83590eda 0x1a7c2a388d50a1a 0x269e10b8c4b11a6 0x1e6436e8a530dd1)))) (q (q (q (w 0x1d5c3a782f90d72 0xd6442188d7166e 0xdf436ec3150a1a 0x234c45f88d5134e) (w 0x1a7c625854d0a8e 0x11c4418217182a 0x85c34f40479136 0x220c023893686fb)) (q (w 0xa8c5be85fc808f 0xedc3c145fd81ba 0xaac20086e98902 0x138c33f85590aae) (w 0x1e643a6833d161e 0x1b4436789c5143a 0x287467942ab8a1a 0x1f45c449a78f32))) (q (q (w 0xa92536c1cb067e 0x347c5ec4a6f80fa 0xedc2458782953f 0x15640d3867f0812) (w 0x102628d85570d02 0x2a9e36c86b914d9 0x23525a9c20d0f6d 0x74093405180a2)) (q (w 0xb9417081531aa6 0x33843db401d857a 0x15d2172c21711b2 0x9044a94b5d9a06) (w 0x73417f833b00fa 0x1c1436786f50df2 0x1f6c70783171c42 0xbfe1ac82419106))))) (q (q (q (q (w 0xc6418a840900a1 0x26cc382879706fe 0xcf437f86f90d96 0xbfc5a987fd02c2) (w 0xaa444188b103d6 0x17fc40e8359008e 0xbec1c440519136 0x5c428682ab1266)) (q (w 0x20741ac88b111a6 0x1c642f042ab8c86 0x23741518d5100fa 0x26cc19d859f04d2) (w 0x1be450b87990d6a 0x1c14383870b0e1a 0x167c136440986b2 0x27143cc86b50e9a))) (q (q (w 0xd6436886d50d9e 0x5b404086a884db 0x9b40e481cd02d2 0xc5417d86ad0dce) (w 0x152445f840906fe 0x22c44c0869f0556 0x220c10b884311ae 0x20742ff83590552)) (q (w 0x1c1417d837e84db 0x9b402342ab9266 0x114c57f426d9136 0xb962a182e48813) (w 0x1bfc37c86b70555 0x20744698171067a 0x19cc2838b868557 0xc4c4ed84d70ae2)))) (q (q (q (w 0x1be4382879706fe 0x150c3fe8161067a 0xaac13688d505ca 0x11c1548883042e) (w 0x14444d881d06b2 0x6ec01b816e84db 0x38c06c807102a2 0x137c163884501be)) (q (w 0x19344f888db003a 0x23543db87fd1302 0x236413681f703de 0x20740238883042e) (w 0x7cc17f401d80a2 0xaa444d801d0fb6 0x220c49b881d008e 0x14636e876c803b))) (q (q (w 0x78c0f28095181d 0x144441426d9956 0x1a7a028c50d06b2 0x144172c8bf0a9a) (w 0x14610b8c4b11a6 0x14446a854706f9 0x303a028c01d1136 0x9b465581e702f6)) (q (w 0x305c58f8b9884db 0x19c42588b0b0b66 0x153445f89810ce6 0x264c28682e704da) (w 0x1afc3ca88d3058e 0x1ff43ed87b7011e 0x220c10b81fd03fe 0x1440f5801d008e)))))) (q (q (q (q (q (w 0x23746a885e085ff 0x644469851514a6 0x303c3fe806100c6 0x1e5c0f38cab04da) (w 0x7940ad833d0df2 0x343a136c2a90a8e 0x7e43fe8981176e 0x264c173826d0fb6)) (q (w 0x7943db80e3058e 0xbfc46a85470b6a 0x85c46c805103d6 0x226c1ac80471106) (w 0x764418937003a 0x31400b83b714c5 0x19fc20580450916 0x72c0e485570ab2))) (q (q (w 0x26cc3cb81a9034e 0x1bfc37c86cb0d6e 0xd740b0851b067a 0x5c428689b8808f) (w 0xdbc1b8884480a3 0x1b3c37c8a6c818b 0xa9421c85b084db 0xd765fe861285ff)) (q (w 0x744718b7f1301 0x97c2f48d5e88a7 0xcb45718e0718b6 0x1a342dac9810b3f) (w 0x31410b88d908a6 0x11c2229c01d11c6 0x155c2ac84810802 0x1d243ab84e3171e)))) (q (q (q (w 0x5c41558aa7055a 0x14dc46983b311aa 0x114c283852d0a72 0x226c46c88d706a6) (w 0x17fc00e88e31106 0x18844c042ab903a 0x114e10b8697055b 0x1afe00e847191c6)) (q (w 0x260236ec4c91301 0x1b9e07982f50656 0xd763688a1d06b9 0x2654151807d12f2) (w 0x1bd60b88217108a 0x1b7434586e70b6a 0x1afc283852d11a6 0x226c10b88d90556))) (q (q (w 0xaae40e801d11c6 0x54c0a7801f14cd 0x2c022dac2e905de 0x16946af46dd8e86) (w 0x19cc1e685bf0b06 0x283c1958e070b3e 0x1a4c14a898106e6 0x74471821711b2)) (q (w 0x7415688e28dcf 0x260462985568e33 0x85c1748aa70eae 0x21123b6c16106ae) (w 0x13a429f49538bd6 0x106c34f8613091e 0xab422982170d2a 0x29b627486128a7f))))) (q (q (q (q (w 0x8cc37a88d30d3e 0x1b9c283876d06e6 0x238c10b88d50e32 0x1b9e44d87fd003a) (w 0xba44c089f10ce5 0x85c349829506e6 0x1c1237ac01d11c6 0xdfc5498719977a)) (q (w 0x188431489db06e6 0x5841ab801d11c6 0x219a3b6c89b0ffa 0x234c55387491756) (w 0x1db437a85070a42 0x5841ab801d11c6 0xaac373889b0ffa 0x18845d546e7903a))) (q (q (w 0x1d244c088670deb 0x141c29088d3154e 0x1b9c29f816108a6 0x226c15587fd06ae) (w 0xaae40e801d11c6 0xa946a1825b1c0d 0x1b3c0e6807d1302 0xd4c062837f0e0a)) (q (w 0x114e00e88e3042e 0x234c0b8835d1265 0xab434b85070a5a 0x238c44d821708a6) (w 0x1f6c18b8e0f003a 0x352c6af42ad9106 0xaac156881c86bb 0x1b3c3828e20855b)))) (q (q (q (w 0x1ff41ab81610ec6 0x226c15587db055a 0x1612155c81d1106 0x143c43342ad8bd2) (w 0x14fe317884488a7 0xa8a373c0f305e9 0xaac4a7476380fa 0x276e1b782c68edb)) (q (w 0x316c30785bb0559 0xcb457180e71c0e 0x1a5c1b780c5058e 0x253c4c0862116fe) (w 0x1db4471821711b2 0xa5455942ad803a 0x26043108b7f0d2e 0x238c10b82ad129e))) (q (q (w 0x34e2156c01d0eda 0x6f40e0869b041a 0x38c06c823905ce 0xb2616782c90016) (w 0x70410682971a71 0x2c07180d9037a 0x1a643048c97182e 0x237a164c2c90d2e)) (q (w 0x226c15482af0556 0x90440e42ab9106 0x9041a984708483 0x226c00e82ab055a) (w 0xab612882a08483 0x9064418241126d 0x12c240840114c5 0x155c2ac81070216))))))) (q (q (q (q (q (q (w 0x24cc4bc8b8f09c6 0x1bfc35b87471366 0xecc46a8171067a 0x14b429c853711a6) (w 0x210c46c88d71162 0x2972167c507103a 0x114354447182c2 0x2c240e581070216)) (q (w 0x1adc0d486ad02c2 0xc5419e86ff0d96 0x210c46b88b106fe 0x11c40b085071106) (w 0x207444182cf0ffa 0xd044e18b8e808b 0x42c35480490096 0x5c40e481cb020e))) (q (q (w 0x210c46b88b10d5a 0x12042008aca8093 0x2e3c27185570ab2 0x1b443678a1d0e9a) (w 0xecc46a81710092 0x14b429c853711a6 0x1141ab83550ffa 0x210c46c88d71162)) (q (w 0x904283881d1106 0x74471889b0556 0x1afc57180c4808b 0x85c4c089f10c42) (w 0x1ff429b81f30fb6 0x235400e88e303de 0x24dc40e804503ee 0x167c06240459106)))) (q (q (q (w 0x41e02f89ac8093 0x35441b7837106b9 0x18845078b7f0d2e 0x238c44182171302) (w 0xabc46f8241803a 0xaae441889b0552 0x18845bf80490591 0x85c46c89810482)) (q (w 0x220c49b801d11c6 0x1a5c5ec80c48093 0xcec31088db04d2 0x226c10b89810c9a) (w 0x24dc00e88e31106 0xc5c1bf87050df2 0x220c15580490fb6 0x9044ed82c88093))) (q (q (w 0x1edc04782170f2a 0x238c022804903d6 0x17f40f240c5803a 0x7fc46a85471316) (w 0x23c0f580c50fb6 0x24dc02280490f6e 0x1afc49b40499106 0x12602483531106)) (q (w 0x15c42b984cf1a05 0x9061468372818b 0xcf2155c6210d2d 0x1ae4157c37f05f2) (w 0x7f459b87570e1e 0x234c56888d50a1e 0x15342a58547117e 0x1243fe835706fa))))) (q (q (q (q (w 0x12602288831136 0x302426485e3164d 0x1ad41bf835306aa 0x1d4432689370e1e) (w 0x210c46b8b370eae 0xcb442242c98ca6 0x2dc6aa8dd300e2 0x1f6c0478037017e)) (q (w 0x85c0f581ff0f6e 0x236c2dc8e06859f 0xb2432689370626 0x14e429d83b3059e) (w 0xb26283821711b2 0x114c46f82a90de9 0x1be44df8a95067a 0x121c20587f0859f))) (q (q (w 0x6a42ac8557062a 0x1b1c3a6837f034e 0xd5c0fe82cf0e0a 0x260416487fd15a2) (w 0x151c45f88d311aa 0x141c1be854d0a96 0x235c45880450092 0x238c441889b1086)) (q (w 0x153445f401d803a 0x1260b48a54808b 0x14d40cf8aad0ae9 0x14d455641a98a62) (w 0x21a2164c5730aea 0x160c649401d803a 0xfb44a488be859f 0x216c3bf42f987aa)))) (q (q (q (w 0xb1a18ac38f0726 0x189c3b2434181ce 0x383c40e435d8b06 0xaac29b87fc8803) (w 0x102e10b835306ae 0x11c62868171134d 0x12061278ca3197d 0x2040b24487803a)) (q (w 0x140a2cfc1c9039a 0x28a40098507020e 0xcf4134815b02ca 0xaa4161860d1336) (w 0x121c2cf80fb0622 0x152445f844b0e42 0x93c28688d30d3e 0x1be44d989750caa))) (q (q (w 0xdfc382870d0d9e 0x210c46b88b103ee 0x226c1ac88d5042e 0xa92083c01d11c2) (w 0x93c3db844b811e 0x41c243c81d12ea 0x2244d64107803a 0x21a234dc1df163a)) (q (w 0x2382083c8e3020e 0x18f446f46ad8c7a 0x1b2e2a588d28d7f 0x41c356c6ad11bd) (w 0x1bd62c18cbe820f 0x140c032805f1451 0x303c65f81870c1a 0x93c61c8de50232)))))) (q (q (q (q (q (w 0x234c3fe854912ea 0x1954283850d0a36 0xc4c44d835906fa 0x74470831d0fb6) (w 0x140e46a881d03ee 0x17845438061027d 0x238c28188688cab 0x30e44ba4503820e)) (q (w 0x26a23b2c01d022e 0x234c3fe817f0402 0x21a23b6c50d0a36 0x1f6c18985030eca) (w 0x41e4708107063a 0x140e28686cb0ed9 0x41e47081070d7d 0x1be40b889d108e1))) (q (q (w 0x1ba2238c7050e0e 0x19fc34081a1080a 0x2e3c27185570ab2 0x2a9c3a487570f42) (w 0x234c286817108e2 0xd64458837d0a92 0x41c329889b11c6 0x101646a81f70bfe)) (q (w 0x156c30c85b318d5 0x1ad44d9867d164e 0x1c1c385870d0f32 0xc9c4224471889a) (w 0x1f417c46cb8646 0x342217cc2a30bba 0xbe413986cb0dae 0x12c4374c2171322)))) (q (q (q (w 0x1134238855b0bc6 0x26cc3828a17042e 0x3fc0b247658e1a 0x3fe26387210b3e) (w 0x1d9446e85e508e1 0x238c1ac821706fe 0x7dc00e81071136 0x11c620288bf11aa)) (q (w 0x3fc36f873f0995 0x2e1436c8aa70766 0x1ba46848735049e 0x16cc3bb85e31322) (w 0x146428b84b10cee 0x235c45885590ab6 0x17fc32982171086 0x41c2388313003a))) (q (q (w 0x226c0fb88e306b2 0x101445f88d5089a 0x342413982d081ff 0x19f217cc99105f2) (w 0xbe42f18b270b3a 0x1d3c50b86b50f32 0x22fc07f874d0ea2 0x23544718359080a)) (q (w 0xc4c0838d8d1136 0x3fe00e821708e2 0x19c425886191345 0x17943bb85b30cee) (w 0xc4c22680ff11ba 0x22fc1be854f08e2 0x85c42188d7080a 0x194c44d88e306b2))))) (q (q (q (q (w 0x20740fb85ff020e 0x34c37940ff91aa 0x3fe07f886881a7 0xcfc19d80cf1605) (w 0x85c3af82e4819f 0xa8c138884485cb 0x322c6c08cdb0486 0xdfc1898d8d10ae)) (q (w 0x143444d835905ca 0x85c07f8c4b11a6 0x238c46a801d020e 0x5ec6c042e590d2) (w 0x1e5c5c38d1085f3 0xcf44d686f904a6 0x1a6c154815b02f6 0x140c42b830d061e))) (q (q (w 0x1f6c3db8329022e 0x7ac0fe81ff0ffa 0xbdc10b80ff05ca 0x226c471835911aa) (w 0x236a07fc01d020e 0x9cc14f824f0c8a 0x3fc46f81070d96 0x28a2172c01d10d2)) (q (w 0x236a202c07d04d2 0x3fc1728a4316ca 0x236a172c01d10d2 0x180430e44719486) (w 0x26cc28c85170cfa 0x1c344dd87990d6a 0xdfc3ed87070e16 0x235c45883130652)))) (q (q (q (w 0x7444d83591086 0x34dc68344c791be 0x132e1278c390616 0x2354263850388e2) (w 0x3fc00e8869020e 0x238c17288dd0bca 0x1e5417c81de81ff 0x21a4172c117011e)) (q (w 0x1ff43ed87b70652 0x7dc0fe81ff103a 0x7408380ff03d6 0x101419f40ff91aa) (w 0x1a52083c17112f2 0x3aa17cc2ed05d2 0x184c34b87db09d2 0xbb417082e90642))) (q (q (w 0x3ae00e889b042e 0xb32263cd371a11 0x3ac35f459d85a2 0x362c4cf40eb91c2) (w 0x9cc075884504c6 0x1a7c4ba824f053e 0x742438217003a 0x121e08989ac81d7)) (q (w 0x1a5430483111972 0xa242bf8aaf051a 0x34dc14f8d5f1ae6 0x746908217049e) (w 0x21a407f80eb12ea 0x21a4265897481d7 0x132c00e459f803a 0x3ae43480eb12ea))))))))) (q (q (q (q (q (q (q (q (w 0x103c4c8843707ed 0x13245bf8a9309d6 0x18762f582730bba 0x176430e89cf0b0d) (w 0x1a7c36585eb04e6 0x14e234dc217003a 0x27ec70382ab079a 0x3444139853e8dd3)) (q (w 0x85c15282a30486 0x18bc4a985d88a7f 0x34241218d110536 0x14fe29f8217150e) (w 0x1bce3108d11098d 0x85c00e853f0b0e 0x1874636453f8d36 0x1cfe10b869f1b1a))) (q (q (w 0x17a46e785391a15 0xb8c2dc86950d2e 0x1cfc1668c630c5e 0x1a6c29f824f1bca) (w 0x14fe00e821711b2 0x188450789951c65 0x7436582171486 0x32fa34dc8db0b0a)) (q (w 0x13242bf8c851512 0xa9414f8d5f051a 0x74365869b049e 0x85c37984708d37) (w 0x14fc34d84cb003a 0x3fc00e886901d6 0x3fe1318b7481d7 0xd7229fc5831801)))) (q (q (q (w 0x136433b435d8bd2 0xc2a34dc3290b72 0x132a39fc2e305d2 0xd641bf87658626) (w 0x207408388d28edb 0x7444d85470a86 0x1c1436786f90d3e 0x85c4ba81078eda)) (q (w 0x226c471835901d6 0x1df23bbc869003a 0x17723bec5470a86 0x178c2fc807d1826) (w 0x1864139867d0546 0x131c1218d6b108a 0x1c141bf83131b1a 0x2a9c13687350f42))) (q (q (w 0x7410b889b06b2 0x151c3be88bf103a 0x3ac10b869f1426 0x17e63bb889b11c6) (w 0x17e4521810711b5 0x238c1ac80eb042e 0x41e434801d1136 0x5c41ac826d0e09)) (q (w 0xb4c59a426d9136 0x101446d45f9867a 0x1be432281cb067e 0x101600e889b0d9e) (w 0x179e2d985e70ce1 0x26b44bc82710ec5 0x185c37f82c30d6e 0x211427384690bf2))))) (q (q (q (q (w 0x2dec3a4824d0486 0xc4c2c28aa7098e 0x17fc136837f0eda 0xd6400e82f711ae) (w 0x1db4238426d9136 0x9b446f84050e0a 0x21a444d8359003a 0x207446988bf07b2)) (q (w 0x151c2a185450efa 0x226c47180eb06fa 0x41e08388dd0eee 0x25d2136c2c31809) (w 0x25e403e8869142a 0x226c469801d0d9e 0xdfc189859e8bf3 0x151c40e85f90e0a))) (q (q (w 0x167e1be80eb0a86 0x93c46c835d1abd 0x18fc46d86bf003a 0x14dc34c812911c2) (w 0x3ac44d83570ffa 0xdf42cf8353020e 0x1bca2cfc869042e 0x2e7430e85830d96)) (q (w 0xa7a2fcc543042e 0x18bc16686cb04e6 0x187600e82170d26 0x1774514805f07ed) (w 0x31dc631884504e6 0x272c299855d0b72 0x17e4238824f0c3a 0x151400e821711b2)))) (q (q (q (w 0x157424245f98a86 0x2e745bf88330b0a 0x150c10b88d90c42 0xdfc1898502890b) (w 0x121446f84050e0a 0x1df4083801d0bf2 0x3ac1be8547103a 0x131a202c59f1136)) (q (w 0x2ab4339862f05a2 0x23642f585e90d96 0x3ac083801d042e 0xf5a168c4050b3e) (w 0xc5631088d9062a 0x121600e824f1abd 0x236c2c283151485 0x41c20282d1090a))) (q (q (w 0x167c075837d0a86 0x74365859c85a3 0xc5409a8470862b 0x1ff431785370d32) (w 0xd4c1ab840b0252 0x7444d821705a2 0x167c075837d020e 0x2ab42b8410790d2)) (q (w 0x31610980c48253 0x26b2168c3211aa5 0x2141868be101c6 0x5340188143028e) (w 0x2bfc03980c1017a 0xc5610b88d90aee 0x2cc05a85fd0375 0x542202c15302b2)))))) (q (q (q (q (q (w 0x22c713829f060a 0x1c40e18a93051a 0x10141928321108a 0xc542b18d0301ea) (w 0x7ac00e88d910d2 0x1f6c3db81ef0ffa 0xdf42a3881d03e6 0x56218ac10701d6)) (q (w 0x1c40da8845064a 0xe6401b82d10182 0x15742af85310a6a 0x1ff43db87db062a) (w 0x151c40e81ef03e6 0x3ac00e88d906fa 0x2472075c10703d6 0xb4632081078c8e))) (q (q (w 0xc561b283690c05 0x1f121bec27b1855 0x88c18844058c82 0x36b40078009001a) (w 0x11c604288368817 0x12161a6883d06a1 0xe00186c502ed 0xd3a0bbc3490545)) (q (w 0x167614a85038522 0x32fa2cfc26f0031 0xa9400c45f9849e 0x187615180188bfb) (w 0x1eba35fc09f193d 0x12ac5a646c5821e 0x2f3a379cb150aae 0x1bce37984a3094e)))) (q (q (q (w 0x10ea2f6c5ed0bb9 0x2f7c00c47638bc6 0x1dde0728b0a8edb 0xa3beccd90031) (w 0x177a001c07f0102 0x1ffa305c60b0c1a 0x202a3f8c7ed0a96 0x28a400c48338c8e)) (q (w 0x210e04f82a6907b 0x1f1a46fc64f110d 0x2b924a7c7a70a36 0x16ec2d7495382c6) (w 0x247e323891e9337 0x22324d1c6471055 0x136a4d4c64f0c96 0x19cc3388495079a))) (q (q (w 0x29cc59687d293a3 0x383c08287ca93b7 0x295612182a4820b 0x38a252ec00d1bfd) (w 0x18841eb4a738d3a 0x3c006819a9513 0x17ac6d985dc952b 0x2a9e2a6854904ee)) (q (w 0x2ace500836b0019 0x2b461b5836711ed 0x2b9619283210815 0x2a9a580c36b1b4d) (w 0x2b941864aa786d6 0x254e287895295cb 0xd3a51eca3d120d 0xdac1488af509da))))) (q (q (q (q (w 0x1a64276834c95eb 0x29b45bf4b038d3a 0x241c3a54a6d8c42 0x241e1b58c3c8e97) (w 0x1eba281c36b0a05 0x177218cc7c50632 0x88c1854b1d87e6 0x2cb6004800d163f)) (q (w 0x1e4c16085031b8d 0xdac34e89eb069a 0x127c51b45038466 0x2d36694882e966b) (w 0x2d4e3c98a5d06a1 0xd4236ec6dd17dd 0x2b9254aca5d152a 0x5c43794b659b5a))) (q (q (w 0x279e16989e68de7 0x1f025bac24b0599 0x43c4424b8787b2 0x2c0452e4b8991a6) (w 0x8a43cf4b8f8696 0xd3a5ccc2c11b7e 0x6142c64b9d84ea 0x2eae03881be8b1b)) (q (w 0x2ef600280070335 0x2f7e2ce82770bb1 0x2f860068dad1be5 0x6e254ac7931529) (w 0x2ff61b4834f051e 0x2d4a5cec3691739 0x1e4a5a9c36706d6 0x1c0d14c0585ce)))) (q (q (q (w 0x1cc0dd4c09800a 0x18b631686729827 0x5625d5c3711755 0xdc0604c2b807e) (w 0x314e07a81ba987b 0x31fa635c0f3029d 0x14ee1b8869d0a76 0x6f2596c7931659)) (q (w 0x2c7a636c0f306de 0x9741874b1f844e 0x324e02783de98e7 0x1b3c4e28705055d) (w 0xdc426442af8da2 0x44c3cf4c978bd6 0x160c6f44cab861a 0x98c12d85ac99e7))) (q (q (w 0x15242a6881e9a0f 0x206c2a588c09a13 0x152c4424d0b9a12 0x7f43d34d0f902a) (w 0x1a5c2e88d769a2b 0x1ab2694c69d0d2a 0x44c39242d185a2 0x161412982288d5b)) (q (w 0xcac31286729a73 0x125424e81509a93 0xda41b28cb49aa7 0x35962f288ca9aab) (w 0x21126b5c9250375 0x3d40ac4d7786ca 0x27764ee88e29b13 0x1d5260ac9a91829))))))) (q (q (q (q (q (q (w 0x362e0068009001e 0x363619685bb0ce1 0x228e1b8836f1145 0x290c46d86471225) (w 0x20ce41987fc9b3f 0x369e416863f104d 0x35f62ec828d1af9 0x371e30783410c21)) (q (w 0x1a5230fc61f19e5 0x9a42f1834b0c12 0x15e42bf85cf0b92 0x31cc0ab45cf8d3a) (w 0x17626e7c32518e7 0xe344364dd7852a 0x19ee4e3867a9bd3 0x37fe41586491029))) (q (q (w 0x387e3c9800f0f3d 0x542719c1f10f4d 0x2e3c5814e39804e 0x1e7a581c69d13d6) (w 0x152c70f4b8f8f26 0xb8c17886109c77 0x38ee6d48e3a9c83 0x2cb2721c117061d)) (q (w 0x38cc3d44b2d801e 0x39160f88b089c67 0x36a45d4839514b9 0x363c3048350872b) (w 0x392632088ce9c8f 0xc2c3ac81130445 0x18a46684e4b861a 0x66a726c69d0472)))) (q (q (q (w 0x1f2a727c34d1402 0x1baa728c1f703fe 0x36a45c746eb8d3a 0x244244b8f801e) (w 0xb32729c00f001a 0x1a7412585bb1c0e 0x190408187e8859b 0x7d40f887c89cab)) (q (w 0x1f2c0fd87ec83eb 0x23a472941f583ea 0x384e3de8e1283f7 0x2ed2729c0d901ed) (w 0x238a72bcb610522 0x12ec47147618ec2 0x4ac0d34e598fd6 0x396e32088448257))) (q (q (w 0x23aa724ce49117d 0x245a72ec8d30c96 0x39864718e5f8c96 0x23c2731c4bb0fc9) (w 0x19043fe4e379c6e 0x2c2c5c54e65901a 0x23446b286809ccf 0x6fc24e80f69cd3)) (q (w 0x1e4c5074e6b8372 0x26342de84da9cdb 0x2b0a737ce0713f6 0x5c44794e718042) (w 0x18fc4894e73915a 0x191448e49138c7a 0x2dd611a8b749ceb 0x244e4898e751229))))) (q (q (q (q (w 0x1782526ca4d0bb9 0x246d74e758502 0x18846884daf801a 0x1fdc0b1889c9a23) (w 0x2bb60898aec9cef 0x39e658489330ffd 0x362a73dc2250bc1 0x191c40e4d8b900a)) (q (w 0x244432588dc9cfb 0x34b669688dc9cff 0x3a06403864b0ff9 0x3a0e3ea84bb1135) (w 0x3a163e484bb0ff9 0x6440f2451b8a36 0x105c1994e878106 0x2cf2199c5f30be2))) (q (q (w 0x4745f14b3d8106 0x55c639803e97c7 0x2f41e5804098e7 0x9946ce4041816e) (w 0x367614b8da08797 0x38926d0c01b1c4d 0x2846c34e25852e 0x381e3508e069b0f)) (q (w 0x346a6fac1171be9 0x1a841554d1b86ca 0x27ee35089fa8557 0x4126a8c64f1aa1) (w 0x6145ce410585ee 0x228e1b688a2973b 0x2f22541c5491505 0x8043ca4bc98d4a)))) (q (q (q (w 0x278e10189e28f2b 0x26c2713c54b1d0d 0x1c64649b18566 0x16d611a85b4991b) (w 0x2d52281c2390a05 0xe445584b558a5e 0x37e61628df89563 0xb22374c6a10dd1)) (q (w 0x165c1ae42c98d4a 0x33861068ce086bb 0x11a166c3270599 0x15140d4404783e2) (w 0xb9610382e48353 0x3692689ca451a25 0x8cc7054da5846a 0x17162e285ce9c17))) (q (q (w 0x262a092c54d0249 0x189c5aa45cf8a8e 0xf1e1e38ab09317 0x3442166c2350599) (w 0x1a940d44ab18d42 0x254e0f889528353 0x89216cc1fd05b1 0x29725aac11d0236)) (q (w 0x10143db4d118522 0x396e72d8d929d0f 0xf5a744c5e511f5 0x40c5844e8b8a42) (w 0x3a3e4d1881c9d1b 0x23aa44dca9b1135 0xa546c7439f873e 0x3c1118cbe9537)))))) (q (q (q (q (q (w 0x36a4748c009001a 0x237425f87e69d27 0xe5c74589d29d2b 0x90c50343978b2e) (w 0x3a5e15f82269d17 0x1eea74cc24f1ae5 0x2646ca4e339c66 0x201c74688269b2b)) (q (w 0x3a6e46d88a50fca 0xa8a74ec1ed1001 0x58419e4e9f84e6 0x347e68f829e9d43) (w 0x143c59b89c11a49 0x380c40f49c182ce 0x2146164ea39c32 0x363e1128d8e9d4b))) (q (q (w 0x3a9e151828f0081 0x2c5a754c2030ea5 0x11346714b17811e 0xd3c1b58be09d57) (w 0x1c4e10687129d5b 0x2f86756827517c1 0xd3c1a682bf0449 0x63c0c287ec9d5b)) (q (w 0x1ab608b86ac9d5f 0x3ac60c5817d0ea9 0x3ace076820d029d 0x3ad60bd81170f91) (w 0x1db22bdc27f0af5 0x6e275bc0610016 0xafc1a84eb9841a 0x7dc3f64ebb84fa)))) (q (q (q (w 0x7dc4134ebd83fa 0x3b061b68eac9d7f 0x299e0a98a67029d 0x604761c1f70e49) (w 0xd4c6234ec59d7a 0x3b2604787c49d8f 0x3b2e030805b0545 0x29a2766c2011af5)) (q (w 0x89c1a84a6980ca 0xc2275dcebb04fa 0x2c6c75643098226 0x2c8e0738b229637) (w 0x1aaa58cc2e71631 0x185a767c06300b6 0xfda768c0e301ca 0x7fc3d2442f885e))) (q (q (w 0x3b5604881e69da7 0x3b1675e81851d89 0xcf276bc48d0731 0x1c3437f837f1296) (w 0x3b6612689a49297 0x311276dca3702a1 0x9ec1a84edd8142 0x3b862de8c749dbf)) (q (w 0x11ea5a1c0991685 0x67a23dc00b032e 0xcda3dec45b0f7a 0x89c58f8311022e) (w 0x3b8e118822d0446 0x11ea5bac0ff16e9 0x414200447b87de 0x9a46e4867c820b))))) (q (q (q (q (w 0x37260fc87a68803 0x363e114822f1b1d 0x1732608c1911821 0x8242b845cd8bca) (w 0x123c24d86148413 0x3b961fd84428c2b 0x3e22c0c18f0b01 0x3b9e0a8815705d6)) (q (w 0x1e92774c4170bad 0x103c1fa4dc99b92 0x23b652988ec87eb 0x138a775c1ef0f4d) (w 0x18fc4644eed82e2 0x1d0c7764eef919e 0x7cc3ef4ef19266 0x34944e38a529de7))) (q (q (w 0x207c0f787fe938f 0x3bde0f987c89deb 0x4067108101125d 0x14f61c6838f0a79) (w 0x3492710ced30f75 0x193440a47438e86 0x93c00c464d904e 0x4dc1cd897c9da7)) (q (w 0x1e8c35a8ce30b92 0x11343cb879d142e 0x1e761ec8a530bca 0x1ea23c7c0df0f1d) (w 0x19ec692497d8422 0x38a455a467b8bca 0x19bc2d1860e956b 0x3bde0f78ef69df3)))) (q (q (q (w 0x230239bc7371051 0xf6453b4efb889a 0x3bfe61780189dfb 0x3c0622f82130ae9) (w 0x3af440081ef1041 0x1cde77687369e07 0x206a782ca270031 0xa7c00c4f07889a)) (q (w 0x1cdc0b881ce9e13 0x1cde70c833c839f 0x3bdc3e581f90fd9 0x3c2e0f7880e9def) (w 0x3c363fd8bf51035 0x3c3e15d826f0f25 0xa921d3c37d074d 0x3c3c1a64f118036))) (q (q (w 0x9444d74f0f869e 0x1d0e3a181ca935f 0x892429c98710a5 0x25941ed80610302) (w 0x1d145488efc9e27 0x3c5e0c082289e2b 0x3c6636c8a6f0399 0x23444658d650b95)) (q (w 0x3c761b48da89e37 0x266a78fc26f0531 0x8941a5499b848e 0xdf41d389870302) (w 0x3c5e0c28f16874f 0x3c864178efd1051 0x2102744ce8911fd 0x32791c1850302)))))))) (q (q (q (q (q (q (q (w 0x9ec1124f25973a 0xdfc1a98cae9e4f 0x117c10585749e53 0x23f40fb882c9e57) (w 0x221c0fb88149e5b 0x282e50580189e5f 0x17163a687a30b89 0x3bce7288ef31041)) (q (w 0x62736cda91cd9 0x32bc00c4f319336 0x3bae77587a8995f 0x190e32186491239) (w 0x190c448863d1125 0xc4c1548a5e8c87 0x24761278c390622 0x102c6d68cc70619))) (q (q (w 0x90c664830e8817 0x846ec440b8816 0x37662a3869e94bf 0x41670781051029) (w 0x3cce1eb86251c3d 0x226445386dd0fed 0x8c12c46dd913a 0x34dc05282a49e6b)) (q (w 0x270e4e188669e6f 0x38ae1ec8e2b11b9 0x386e0e489331c35 0x36ce13e8db30bc1) (w 0x6ea150c2a10031 0xbb41974f3980d2 0x3cf64968c5c9e77 0x1a945094f3f92f2)))) (q (q (q (w 0x3d0e26580189e83 0x3d1e57d8f458626 0x15fa7a4cf4506fd 0x26bc14f8cbf04e6) (w 0x1d2c19384ca9e97 0x24dc448824f1e96 0x30e401483ae9e97 0x31dc193899b09a6)) (q (w 0x1c478f4f4d8d4a 0x18bc6684f1f86d2 0x22442658d9e99a3 0x24c7a54f4f926e) (w 0x24dc4488f4f0646 0x3d2e15287c31b3e 0x24dc448824f1b3d 0x3d4614b81c09e9f))) (q (q (w 0x72a7a5cf4f1e95 0x9bc14e4f4f82c2 0x36f60c48dbc853b 0x47a7a5cf4b05a1) (w 0x298a7a9c0050016 0x21da244c489018e 0x28642ac48779e96 0x5f410181e29433)) (q (w 0x4c406381c894c7 0x24940ac40c781fa 0x249406040fd8376 0x6cc05c4f4b82a2) (w 0x3d5e6d081509eab 0x3024afc18f12bd 0x5ba7acc1bb028e 0x6ea7adc5711e56))))) (q (q (q (q (w 0x7327aec06902f6 0x11345cb4f5f8db2 0x84c57f85769ec3 0x3d962778bd69ec7) (w 0xa92217c40d085d 0x3b844e54f678872 0x3762770c69d0aba 0x14342704dd98d4a)) (q (w 0x3dae0428a5a9ed3 0x3db64218099044d 0x139a6edc2bf1bb5 0x297c08f4f6f943a) (w 0x34dc180836094bf 0x2dce5b984429ee3 0x2e42396c72d0851 0xafc1114b919e2a))) (q (q (w 0x3c56187830d049a 0x3dce30986610d3d 0x307e09e8c1f0909 0xc327bac35314a5) (w 0x93c2d84f77864e 0x62c0ca854e9ef3 0x33bc1be8db29ef7 0x36ce2a285430a8e)) (q (w 0x1a5a7bec07d0bf9 0x18bc3398f7f85d2 0x18bc17c86729f03 0x3e0e14980c085f3) (w 0xfda7c2c3d91231 0x246c8440f881e 0xa3452e4d91801a 0x3e1e33982e915c6)))) (q (q (q (w 0xa2400280991ae1 0xcac52e4285850a 0x340c2b94d71865a 0x8442b84f898416) (w 0x267c00c4f8b8a6e 0x3e3e4ae80189f1b 0x25e2511ca23084d 0x195a7c8c1711746)) (q (w 0x386c44e4657812e 0x28ec0804e799cf2 0x2e6a080c8870fbe 0x156251dc5d7081a) (w 0x331c3394f938a0e 0xc9c12184c69f2b 0x2be41df85aa9f2f 0x3e6e2a28e489f33))) (q (q (w 0x93c7cec64f1101 0x5340b785769f3f 0x3e8603880c1006e 0x3094297868b07ad) (w 0x3e8e2c185430a8a 0x327d2c1810f3d 0x37845498e41048e 0x2d845d48db300be)) (q (w 0x9f42a185450b06 0x1bb46a185ac9b67 0x191c4664de19ae6 0x3ea62a288bf1f4f) (w 0x23427d5c515134d 0xdfc62e83530556 0x220419487d89f5b 0x1fea7d7cb6b15d2)))))) (q (q (q (q (q (w 0x3eb41ab88d10a6e 0x1b3c382837f18ba 0x3e727d6c3131f5e 0x7cc7d7c7d90652) (w 0x5c47cd88bf1f5a 0x23042a3881b1132 0x3eb67d485430a8a 0x151445f864b1191)) (q (w 0x193c7a188809f63 0x3ec42a28fad117e 0x3ece0f98ae89f5b 0x1d41b48bc31615) (w 0x1fec4408df11c6a 0x1cf436c8bbf0c9e 0x1d633388bf1182 0x38d45138df91615))) (q (q (w 0x193c25788810736 0x3e725dfc4b1117e 0x1d45df84691c6a 0x31643ec8ad90206) (w 0x135c2698aad0cce 0x231c2a185650aba 0x151c2a2881b117e 0x3ea47cd8fb11f5a)) (q (w 0xdfc49c8fb280eb 0x24e60f9870f0db2 0x1dc43d084011e35 0x22fa200c8d11aca) (w 0xc4c2a3881b1272 0x3ec42c186090802 0x288433786190af2 0x3e6c7d4869d00ea)))) (q (q (q (w 0x22fc7d785451f5a 0x1ce2200c5451f36 0x151445f869d1f3e 0x10042d680751f36) (w 0xbdc19747399f62 0x18947d884011a0e 0x3e6c34e80750cde 0x215239cc7391f52)) (q (w 0x2bac3cf80e517be 0x1ce444082c1133e 0x18942008d071c02 0x1a747d480750cde) (w 0x3eb47cd85430a8a 0x37442940759f62 0x37941868f53023e 0x3e7456c86091b7e))) (q (q (w 0x134c62c8647119a 0x1d433b867109ae 0x151445f869d1f62 0x1d67d68f9b0a8e) (w 0x232444085a51881 0x3eb403a864b0c9e 0x28c2200c545117e 0x33ea39cc543099a)) (q (w 0x193c4408aeb1646 0x100439c86730c46 0x3e6c2a288bf0d3a 0x31fa200c0751f5a) (w 0x272c3bf8e0106d6 0x231c34e85b90b76 0x1d47d68f9b0a8a 0x22fc2008fa68e73))))) (q (q (q (q (w 0x1e2c55644018a8a 0x1e2e34e86730aba 0x2324440858315ad 0x192c323864f10ee) (w 0x19947d68545117e 0x215603a8f9b0802 0x23362a2864f117d 0x220239cc73911a1)) (q (w 0x36aa466c545119a 0x19e47868f1b06d2 0x24e43a487710e72 0x38d4160857908d2) (w 0x191c43b88c915ae 0xca470087d90c96 0x199442a88cd0646 0x1d4200831304c6))) (q (q (w 0x22fc40d8f9b1f5a 0x151c2a185451182 0x56c28384e280eb 0xdac580834d174e) (w 0x1ce63878f488803 0xf640f784e70e92 0xda4417891b101e 0x21562c2835306d6)) (q (w 0x23361608ddf1731 0x56c2008d0d09cd 0x366443a4401997a 0x10043a28a911273) (w 0x21541a5826904de 0x32f40ad80750a8e 0x24e2200c5790582 0xdac1a5826904de)))) (q (q (q (w 0x1d1454882c100ea 0x203c0f78f4890ab 0x9a41a5835306d2 0x2154417891b1b32) (w 0x1d243a2870f1522 0x15e416080750a8e 0x12ac0e448558b0a 0x3d2438286cf1273)) (q (w 0xd4c1b4880f03de 0xd2c137887a9463 0x238c65e815b1462 0x21ee2c28547105e) (w 0x141c1378d2510e9 0xdac5808ba70696 0x1d4200885510f6 0x10061608cbd02b6))) (q (q (w 0xdac1a5826f10d5 0x2156160854311e6 0x21542008ed10f3d 0x10062a182c1197a) (w 0xdac42acdfd0031 0x247e48f88e290f7 0x37345d34a3190f6 0x247c1b58ab31602)) (q (w 0x8ec2a385431462 0x66a48fccbd0802 0x1a5c1a785371d6e 0x151c2a1869d132a) (w 0xc0433b4a3186d6 0x272c548c5b91836 0x2ace2ae869d1b3e 0x18da548c69d1521))))))) (q (q (q (w 0x15fc11d852f1566 0x100448f82bf1462 0x100611982390cf2 0x184a48fce2b084d) (w 0x375a171c2f105c6 0x321c33b4a3184e6 0xfb46dc4ab3861e 0x2efe01880be974f)) (q (w 0x16044d64bdf8116 0x20742a38ae11996 0x25ec422458191aa 0x30405e803500ba) (w 0x16043ed497b80d2 0x3ac0fc81fd03de 0x3ac65d88688b03 0x542570c5810ffa))) (q (w 0x31fe6a681b9015a 0x56419683251301 0x31fc1b28845006a 0x16043fe80eb03d6) (w 0x18ff 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14955417426364607916704153666395979791),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,80274013634694),(12,174),(14,12483739734),(32,50780788066544879878111366),(34,122606217510990),(35,2535548817783202240660741470543901),(36,117570471193471488694116358),(40,309514329630138465305336471574),(58,15101321294),(78,113810124980367),(83,927837191354318991),(84,100066162573463),(93,1094503917570736158),(98,77379665184065855450980497),(99,708186330525489717430808944659),(101,141299459285046),(103,777460802746696892727100358698),(104,544988887400284185),(105,36272091640008665855344691),(116,927841585306673206),(117,1523798),(120,8117409665079062012051),(126,37887237359087562859652910133361606792),(127,1040455771153162409),(128,4543799548086983461980589080707103),(130,100066162573335),(131,136355683172439),(144,1099011912359174291),(146,4746653365566657063391271668760710),(148,633900564159114441002747265184),(149,5760432135305116150217077826986007),(151,6715331001493094449206),(154,1067480117562171565),(155,13577366647034503503951),(158,1121529911972421813),(159,8412701699742960402574),(178,123615100291544634567647238),(181,122407096840658888262115334),(183,1026944424931295389),(187,842271548354289806),(206,981886983952629915),(207,1026944424327389391),(208,14020966716625668972576),(212,75264044999739703767072925),(231,38883123725234639562891388470669000718),(233,9445854496201421283481),(250,711654513232846881),(253,981883686357368922),(260,77379554490089514531545241),(267,2105430),(271,4206308038458818846738),(272,9150625516330419536014),(273,91819019944070),(274,94018043199622),(275,98416089710726),(276,124804368777350),(277,220458792681506),(278,92918531571846),(279,95117554827398),(280,99515601338502),(287,194621209362531),(288,851282596235403420),(298,819750800968704134),(299,73450729886136926427529384),(300,1035927981128999046),(309,101167352037427),(310,1094498968963309715),(321,837765199746654346),(322,70730646949642642327437483),(323,1053937981860438154),(324,1053944578930204810),(325,1053944579064422538),(334,842269349196906638),(336,11409866894),(341,1139547611231649980),(342,1040427732599685255),(343,10588701346726209126426),(344,11289920813158069854226),(346,828762948898177171),(355,837769598330101906),(356,75264044999740253589995677),(357,1089971177462849682),(358,76473745609628124609700009),(359,9335174031210683621558),(360,2031858),(364,563003285641297949),(365,113811198918795),(367,517249969341432039186687935647780430217282),(369,133604757184693),(370,55617339998821276233965713),(380,9445872513350052282549),(383,8523413698179038044326),(388,6789226075724599992467),(394,6973711533059362496566),(396,136351656837177),(409,9298226494914899878030),(410,770203506942501000),(416,950361788171845811),(429,122051562315807),(430,76473598089726430331855014),(432,842270998598623371),(444,129206509232267),(445,6383294111765278867592),(446,846779546028187787),(452,4612122918172804710432),(453,14794739153262386675778),(458,71032435610616092207415434),(459,9445872510051047719137),(463,8486484108109022879815),(464,16617114724944771795730637837180223498),(465,827042477460455760500823244872),(467,8965964399368870273158),(470,569514685130430389350961315975),(478,125732122559049518329413640),(482,896308694488260742),(483,9445868009750827507913),(485,128103306305670),(491,1099011914909565140),(493,1094478076094898330),(494,932356185285451857),(495,12175328513094859710474),(496,827043686533867342118183862342),(500,1117019716348993711),(506,1053963823470985419),(508,70730351788228314701971594),(512,626468390340889132300464742573),(514,16644178007),(516,8412728726838752960665),(517,68915671624572380950904982),(519,995415378242396298),(520,129207784546474),(535,981899631356141706),(541,3984965147614729855008),(549,96218408804497),(553,12765583798204147130397),(554,633894217187867485659100414109),(556,1026937277300465809),(561,123159329751184),(562,134702725259445),(563,123159598211216),(568,55012581810496695578968118),(573,8929224051203115540619),(575,7343049349592778218679346689310730),(576,1040455772562448559),(577,1441184319908610073),(578,9298001285247925452954),(579,6752197464743073595478),(580,16617236399593237087901235419493253126),(588,455616342022563348727372857480),(604,123155503849561),(608,102816485294234),(610,122408351372412926619615298),(611,101167352111270),(612,1139547611231781052),(613,127005942538415),(623,9445854489054595588249),(641,76473708680091388760924314),(653,5756068766866727477337),(654,1026944424931451080),(655,874063048175385205299556876368),(659,1026942225773822109),(668,1139536064882999453),(669,1139533315029967005),(670,1135030266232520905),(671,9335147005214604058805),(681,1121523315976560841),(701,1058470171944280203),(702,1040455772629491847),(703,16242262243),(704,79720364646429),(706,15705358563),(707,16242229475),(708,136355079839911),(709,136355885326525),(710,842259452384034902),(718,130304678666394),(719,12550774955),(720,102816082436235),(723,128106460790951),(730,57128423450335020332531856),(731,13724918087124272185396),(735,128108541313192),(736,67103057766501668680491147),(737,136355079848104),(738,874062140669395314921765167178),(742,1630371791766110250),(743,1013406134097330321),(749,8670987641972487217325),(751,77380440032896890051510454),(755,940911810296651624955966726204),(758,1058458625931321514),(760,138554371817676),(761,138554371817644),(762,130307833036972),(763,138554371571884),(764,8523413688831578595462),(765,8670969634721743102099),(766,1360014),(768,13578388964699202461728),(769,819754099772031030),(770,6863017558368784269427),(773,77380440028388890766655667),(778,1094498969097773234),(781,12802603403636021887036),(782,1392782),(783,73450914551748141755211929),(789,1013423729169260689),(790,9445872513348710080696),(794,77380403143911792570761396),(795,1117027414004367540),(796,1135041812513849524),(797,1135043461982617780),(801,16644980918),(806,126456052301854),(808,15053083658781287170102),(810,71032804635591001771688075),(811,8191340771408537182347),(812,1053944579534184586),(813,96218609991815),(814,1067478470241165512),(821,8966117539901095518355),(829,37783211989518006096617498),(833,8670987639222433071242),(834,9482743481300378353868),(845,9445854489053589069977),(852,14351864145614343323654),(853,8486502186836680622214),(854,6752197464743073595422),(855,14942159955973048975366),(856,15089733908562725388294),(857,224856839192610),(858,3481969),(859,3514655),(860,3547451),(861,37782879880570134554337340),(862,6457081089160232771719),(863,127007485976711),(864,3449113),(865,3547417),(866,819734302857355287),(868,3416349),(869,1121498024323154006),(870,3547421),(871,3383583),(875,77380440028378443594170535),(876,3547423),(877,1044962120432017543),(878,38884340952089902338576044580126580750),(879,14499591248083033849922),(880,14757935753601934344246),(881,222108060123170),(882,56826413437437686706446470),(883,73751411801025943633633433),(884,76473745663674069051441309),(885,9187577554024994889897),(886,1040455772562309263),(887,69823878608786598065922194),(888,3219763),(889,29319845736439718850330655),(890,8966176092742692946054),(892,3383611),(893,1094503916161794222),(896,37783211994004011390222362),(897,80273610948675),(903,3547457),(904,3187015),(905,56825306493165181198278795),(906,14462787848422581518390),(907,14647165200672710262850),(908,1445734097615052826),(909,14942313105852063088706),(910,15052993570294320398402),(911,3219787),(912,123315045737123898500644930),(913,36272091640017462015459362),(914,711649014735487006),(916,1035908187906162790),(918,1661872248266997774),(920,3481935),(921,3514703),(923,94906506713487256108621874),(924,1950185644525846560),(925,3449175),(927,103916131229862),(928,2842945),(929,264946977058585738679398121486),(931,3514715),(933,1089970077414260850),(937,8191178615430451511443),(938,702641815480746012),(940,101167352135815),(941,1116972981198831736),(943,1445708812874539040),(944,1134992874514653270),(945,8744225118631794171936),(946,127005875363897),(947,77380439947296056504737945),(948,2974017),(949,3416427),(950,11409776786),(953,1053922586415644778),(954,9445746394416597434513),(955,119861331779739),(956,17181663439),(957,1121529913046376658),(958,102815948292238),(959,76473745623141674552754376),(961,297140974714950986839901093940),(963,846779544618852499),(964,240188176272923199417480724550),(965,626472924513743009007202459832),(966,11585118278274758623261),(967,102266997989527),(968,8191291231262544633995),(969,1026919683100868776),(970,716158662683549838),(972,3416445),(973,1441184320109936669),(974,571966081029748775686446374972),(975,1094498968896159890),(977,3383659),(981,1026942225639629000),(982,633901471628318969761451409588),(986,113259362132049),(990,123709286916303),(999,684627416971264024),(1009,810742502202212376),(1016,1004388484850630684),(1017,711653963477475462),(1032,1053937981860438171),(1033,9482684926257677164683),(1048,8191178615430451503246),(1049,16241623068),(1051,819735405792378934),(1053,837749804301860922),(1054,127005875323022),(1056,927821796849270862),(1057,932341341542989959),(1058,98967590600790),(1060,981864992377716826),(1062,1008886590141939808),(1063,7822338331537795268742),(1065,73450877460084016599351430),(1066,103366643785875),(1067,1094475876803010707),(1069,133605831188693),(1071,1135006073687965820),(1073,111611974123661),(1075,12765561280206010277917),(1078,74962366992199753001402566),(1079,116009685147786),(1080,8375664078813198925959),(1081,67102098297087161037758493),(1083,1982578),(1085,139100771688595),(1101,1116994972370542650),(1105,1139514620849135674),(1126,73450287164279157398134922),(1135,123157516910679),(1142,114856586921469712085499964),(1147,1008905284121591904),(1153,1035926881885814886),(1155,1139539910891774106),(1159,16644522042),(1161,16644980966),(1166,571983612963129055019895357466),(1167,100953940049925979601756174),(1169,1504255607157899334),(1170,125359158403281),(1171,999912930287362190),(1172,1157538917245329550),(1173,16644882614),(1174,2629919),(1175,1445673074652561430),(1176,73752592536779443454320793),(1177,10551947470165694996502),(1178,708176663915671796788658708502),(1179,1982519),(1180,10551929468961325047834),(1181,8264979067335235330075),(1182,1094503917638443206),(1183,13892706439),(1184,1585320401054597151),(1185,96218878451851),(1186,73450729886136376067539078),(1187,100617260703894),(1188,1504255607157899278),(1189,129361814882669232803545114),(1190,9150625517433353994438),(1191,1134992877668802653),(1192,68916963049800271264268430),(1193,3579078226246335963158),(1194,1094475876802961555),(1195,8523418188582915293334),(1196,73450766883216111613165715),(1197,136355146186839),(1198,1058448728514674830),(1199,1058448728715944075),(1200,999912930286821457),(1201,828762948495417479),(1202,1094478076094898346),(1203,1157513075835953294),(1204,96722109052197495193927712),(1205,113811198918815),(1206,16644833376),(1207,136354877866071),(1208,126456320155706),(1209,1884281),(1210,2031846),(1211,113811668459574),(1212,10551947470165694996494),(1213,34563721126903431897794939045352136790),(1214,1013398437448884254),(1215,16644489303),(1216,2031798),(1217,1040440377856114857),(1218,123155906691105),(1219,1094477525801844870),(1220,9482639877615610110094),(1221,9335147004664445837516),(1222,133605831155925),(1223,1135043461982617785),(1224,129758144094347),(1225,837771247731761298),(1226,1153060609203740843),(1227,2629947),(1228,1445688469694595114),(1229,1121523314097250473),(1230,7490080713748104462364),(1231,1044962122311065775),(1232,1139547611231568050),(1233,133051510874142),(1234,113811198886023),(1235,1032515441575152628765896966170),(1236,15436529751),(1237,8191286710067912761498),(1238,80273610948694),(1239,127005338247303),(1240,8966135536155247419546),(1241,3514721),(1242,2892097),(1243,1445708812874547232),(1244,29319845686869884500394006),(1245,37782916796576828322414617),(1246,707150362641645626),(1247,3383643),(1248,32342344752912630836101149),(1249,11621863147636018077725),(1250,3416379),(1251,37782879880570134352855066),(1252,1134987379708313724),(1253,1139536065151606984),(1254,626467483757186866425871523994),(1255,127005875364010),(1256,77380440032886443751178392),(1257,140754468774108),(1258,16913465468),(1259,12215107614),(1260,96218878427275),(1261,136351656902713),(1262,16912924796),(1263,1040432131183337622),(1264,1139536064883155144),(1265,999886538987937931),(1266,2892119),(1267,36271464193988486148407320),(1268,14315123807345938333762),(1269,140754468774076),(1270,136350045757470),(1271,16644292638),(1272,123709622239385),(1273,136351656951838),(1274,1058449279075868826),(1275,8191142586633432547467),(1276,8191196629828960985235),(1277,1139547611231617208),(1278,133606032556210),(1279,16309330098),(1280,103366643826827),(1281,8191196639724632793227),(1282,8191340759860443791502),(1283,129205167055014),(1284,8191196638075298168971),(1285,129758144315579),(1286,932341340804694166),(1287,1139547611231699122),(1288,1094504467595583658),(1289,17181712591),(1290,127005875363982),(1291,3383631),(1292,1508759207657734176),(1293,1589814654229069838),(1294,3416411),(1295,1094503917571162290),(1296,9445872513350522175704),(1297,24181431311140196295327758),(1298,2031845),(1299,1044962120432017583),(1300,1040432130981970062),(1301,133605831123122),(1302,138548934582331),(1303,1089973374874959933),(1304,1058470169931014317),(1305,819742553087795254),(1306,121508115734677),(1307,116560246309013),(1308,66196252509633430609363084),(1309,8707921672962785812686),(1310,15369650290),(1311,102816082411659),(1312,113812004266123),(1313,1982567),(1314,140754200338616),(1315,842274297670213779),(1316,1135030266030686301),(1317,129206173802669),(1318,9298217473974568583338),(1319,136351858475181),(1320,932341340737495070),(1321,1711436585058926652),(1322,100617059377294),(1323,57128644878783260614418486),(1324,102816753819802),(1325,102816082665614),(1326,1026919682631098536),(1327,55314813373493891359236242),(1328,11141234774),(1329,8191196629279070929041),(1330,30225580694789332557447174),(1331,455612715245090992391564951686),(1332,999913480378474635),(1333,8191291231259122057351),(1334,76473745663678469447049394),(1335,11745411087),(1336,175934544478240),(1337,136904567415000),(1338,1711436585663029340),(1339,1630371791766306890),(1340,1094503917571219669),(1341,932333094467453063),(1342,129207784136843),(1343,8670969634171249090695),(1344,1711436585662906397),(1345,1058466322848465038),(1346,1008902534469902432),(1347,129207784038539),(1348,9335174031210079535316),(1349,129205167054990),(1350,1117027414004408500),(1351,8191345281055680061587),(1352,616563963369134864528970277043),(1353,103915594293390),(1354,564566551271195428713596698780),(1355,1135026963334570077),(1356,13892837519),(1357,9298226495469085237418),(1358,905332938857848998),(1359,70730683680983610035609766),(1360,1117027410178801816),(1361,1157521322240368779),(1362,1026942225639637192),(1363,76473229064756467697295516),(1364,1103507267595632840),(1365,77379554490089513994674333),(1366,1121521666642092236),(1367,136351858401432),(1368,9335174031210347692199),(1369,633900564306602812552703828134),(1370,9445854496202361077960),(1371,932356186829086879),(1372,8597223194669492920498),(1373,1035929630799093894),(1374,23879015370781403396653070),(1375,77380550735878780488450260),(1376,8191075032088930558091),(1377,1094477526070509718),(1378,9445746397715736666272),(1379,1153058410180575337),(1380,1094477526070542490),(1381,30226244885683271100694562),(1382,9445746397716005068960),(1383,1153060608667230421),(1384,9335061411529963667552),(1385,1914098568290648138),(1386,119310837670022),(1387,1099011914909311159),(1388,8966176093294126809288),(1389,10551929453568162258958),(1390,8191286724913870004363),(1391,1013405584341549195),(1392,1013397337064259617),(1393,1153058410180837545),(1394,68915671624574030218207382),(1395,8191201148272062488730),(1396,10551929440923711389721),(1397,1094498968359362743),(1398,828762948898070675),(1399,264946977058585753522872246294),(1400,127007620407462),(1401,1099011915513651410),(1402,626472924513752013457275183277),(1403,70730351792736862400528588),(1404,1044962122311254216),(1405,1441220603993653277),(1406,12986944727638752886807),(1407,1026944424662892697),(1408,1139541010403442861),(1409,626465065573366618506594238632),(1410,1103511113872875695),(1411,1292586425275514912),(1412,10551803340134145040406),(1413,119861331779730),(1414,62871522074282909435568268),(1415,12765709902292852490266),(1416,9482639867718797721756),(1417,999913480378343563),(1418,29319845736440270149648410),(1419,8191142586083274047633),(1420,1153060607593193651),(1421,6936818045462168944774),(1422,1062978719373934731),(1423,828762946549137542),(1424,29319698112943136233275424),(1425,116010826260627),(1426,29319698112917294823981078),(1427,1657384043480358991),(1428,1585320401054588960),(1429,5903665248452677296264),(1430,8412544060560386654376),(1431,1058448728716075162),(1432,1040432130579177622),(1433,9445872510601139028172),(1434,134702188167317),(1435,1585320401323024416),(1436,8486502187386772472008),(1437,55918722804413952234209420),(1438,8191268687422998847627),(1439,851282596369686674),(1440,1589839395724034140),(1441,13892706443),(1442,8966176068551625236614),(1443,136355079921832),(1444,68008792693332682669703302),(1445,1562802403186180128),(1446,9298140884736309698590),(1447,999920078253801619),(1448,999886538786586657),(1449,9335079425928473149594),(1450,824252750724522122),(1451,30226724537062932370325538),(1452,1121523315976298665),(1453,1630427868067356746),(1454,633894217187867485659368521873),(1455,896317493198766215),(1456,1094503917571096746),(1457,119861331779735),(1458,68915671624570731414888598),(1459,1044962122311000233),(1460,1094477525197996179),(1461,10551929453568162258970),(1462,9445854489055267061929),(1463,16980582622),(1464,1013412731167154318),(1465,70730351783723065270190218),(1466,8929264587446643253417),(1467,16711950558),(1468,1121523315976364201),(1469,1121529913046130869),(1470,11745288327),(1471,1139547611231781084),(1472,1414199006430838810),(1473,62870046267194771252543623),(1474,128108541313191),(1475,1053921483749449803),(1476,981884780364947479),(1477,1121529911972389045),(1478,4462655053787590042416666524139660),(1479,8966144560396730990760),(1480,37782879907591732116840477),(1481,29319845736440270149992480),(1482,9298276039463033012434),(1483,29319698112943135964528654),(1484,73450287164279157398061194),(1485,8707921672962785788108),(1486,102815948316811),(1487,1040432681274515591),(1488,9445746397715535364256),(1489,1292583126337929242),(1490,846779546229530781),(1491,1058466323049865370),(1492,8670987648019868237962),(1493,76472675437228434505547921),(1494,8296213655892576140887563882840074),(1495,3579064710502537232398),(1496,4612172457219889520669),(1497,633900564749437275705580118194),(1498,1094504467595583690),(1499,9445746397714998075537),(1500,16980386014),(1501,77379554490089513927573649),(1502,981871590655615111),(1503,7674566194725924225159),(1504,1094478076094660755),(1505,8117414157133615882380),(1506,8597119575042276073612),(1507,14631223386),(1508,1121530462734844057),(1509,1878069771875614780),(1510,9298253517067185127626),(1511,27808651527870649867649046),(1512,157783945576480),(1513,1121529913046163637),(1514,9445872510600199233693),(1515,1135036313882042570),(1516,127005338452137),(1517,9298217483321558556876),(1518,103366643761299),(1519,7674633752569162375303),(1520,76472970648196653763477643),(1521,8191178615430451437703),(1522,8191345281055143190687),(1523,9187573052624927580329),(1524,544755278406032920444406988938),(1525,1878069771875745852),(1526,1657393389530579024),(1527,10551947455322220896270),(1528,8523422699330979070151),(1529,6899802946929194852494),(1530,12765709898993713274909),(1531,544757697290793403921059741836),(1532,9445854495651665469621),(1533,1441205211099496473),(1534,6899861494274374975636),(1535,623996742166823858302160109778),(1536,1139544311555612853),(1537,1504253408134668358),(1538,1103507265045233832),(1539,1135011021960085660),(1540,981886983952621703),(1541,1445708812874612768),(1542,2028436574840568770642637335158794),(1543,98416425255046),(1544,8670969634721742708875),(1545,66498483964537087903039633),(1546,1884342),(1547,8966135548799832473746),(1548,9298276039463032750258),(1549,127008761258150),(1550,819750801304248454),(1551,616567589962067704939780735130),(1552,3579064710502537543712),(1553,1135043461982617789),(1554,73450951463264434129682638),(1555,8929066404872709161106),(1556,1139544311555645621),(1557,4381495706021261492624337325392006),(1558,129204361478283),(1559,100617059156103),(1560,7637780809464249835658),(1561,101167351947411),(1562,6369280803736230665563365718851643),(1563,1117015863091470423),(1564,1040432681274695830),(1565,12987070831177165439005),(1566,7674750846159474008204),(1567,1094478076094898315),(1568,1094477526137757862),(1569,534854176828936409132123234440),(1570,788210208669253766),(1571,175934276075552),(1572,3911160132179350274058),(1573,17181663391),(1574,37782916796570231252451357),(1575,8560329705972183711912),(1576,8929061901822569136274),(1577,66498779112442267255906444),(1578,8523413684433464967302),(1579,138554371711148),(1580,1044962122311344334),(1581,1121521666105114777),(1582,1441220604195176480),(1583,1040450824424702118),(1584,77380440032889740876775592),(1585,1139547610493149365),(1586,9445872505652396908717),(1587,1139547609687875765),(1588,76473487157030168680571050),(1589,55617266144289887205113992),(1590,76472675473257231524511897),(1591,8966176069101918019757),(1592,842273747780214938),(1593,4381495706021814894946548746158214),(1594,9445854489604351516841),(1595,9445854489054595702953),(1596,1711502556964675676),(1597,5192913417960998179557891159752736),(1598,8744666513181148037259),(1599,294033045371054411074136131250041521881121),(1600,8191178618729053544595),(1601,1558361475654434842),(1602,127008760782983),(1604,76473745663678469782593736),(1605,828762948495523999),(1606,1099011909875818634),(1607,8191075032088662155411),(1608,9335174031210079281335),(1609,12175328513094859710491),(1610,12214992983),(1611,9335174031210683146397),(1612,1491088),(1613,1153060609204125869),(1614,15772115115),(1615,127005338222727),(1616,1008892086827352125),(1617,127008761045127),(1618,837756402579759239),(1619,986391134678106271),(1620,8191142586633432514695),(1621,73450582451795925199634585),(1622,1026919682832433320),(1623,12617998506),(1624,103366643802285),(1625,56826413414915290053197854),(1626,810742502202261534),(1627,77380587624863328481271981),(1628,824256600088977543),(1630,102816283992218),(1631,1040455772562309254),(1632,127007083249801),(1633,1094503917571063974),(1634,1094503917638443174),(1635,102816753819818),(1636,101716571013289),(1637,999886538719502471),(1638,127008760971335),(1639,121510666330258),(1640,77380587629362526907965612),(1641,117112015798416),(1642,1139539913509134509),(1643,1139539913509036205),(1644,842269349196808334),(1645,96217938935951),(1646,8264857502583775559738),(1647,1013397337601654926),(1648,77379665184065851223122065),(1649,12322906976431257542726),(1650,12322906976431257542670),(1651,5192920848324896149784143856926876),(1652,716156463526002742),(1653,51989713904173907562283144),(1654,101716571005070),(1655,71032730812578761746538634),(1656,1058470170803527855),(1657,73450914551748141755211910),(1658,1135028616763613340),(1659,4612208486565456117789),(1660,1053929182612791326),(1661,1013432525933666450),(1662,96218610016391),(1663,56523923683067255363608606),(1664,6457072074813548388382),(1665,1026944424327389329),(1666,136354475475033),(1667,127008761127081),(1668,122609438769182),(1669,122601586933790),(1670,9298212923638247186507),(1671,1004402778501988382),(1672,1067478468093370536),(1673,633901471628318968659725156519),(1674,85771571437601),(1675,927825092632322126),(1676,129758144512139),(1677,102816485187731),(1678,101715430023198),(1679,1053944579131539622),(1680,1053944579802652841),(1681,65289410570967669760229521),(1683,9445872510600199184541),(1684,626471413319574999824065855659),(1685,1094503917571219657),(1686,1053965468308422745),(1687,74961924229792541808378024),(1688,614089292400864661346956189867),(1689,1094503367748239538),(1690,8043735295270669844679),(1691,11745411211),(1692,8634098644228005576842),(1693,9482747978299311702166),(1694,56221839824645732097507474),(1695,5192923322692562860233022061576336),(1696,1058472916629209118),(1697,128104850071694),(1698,70730351783723065471516810),(1699,102816082550923),(1700,9445854495651665453209),(1701,8634098642579275219111),(1702,6936818041062713122950),(1703,76170591776981236353024093),(1704,15772442679),(1705,8154420235271450837128),(1706,6973711525362110013470),(1707,16980385999),(1708,123159866613912),(1709,8191106557836413485191),(1710,8597209658031483486350),(1711,1067481767030939814),(1712,981899631557959818),(1713,129207985979598),(1714,1053955570891857998),(1715,37782879903088682245521440),(1716,8191178615430451536019),(1717,564566249851307184059699069068),(1718,1094475325906346131),(1719,1630371791766306858),(1720,9187505471138766872729),(1721,1117019716348870822),(1722,8191183131674529751187),(1723,6973711527561804357718),(1724,77682782163752040904728759),(1725,8191178615430451511449),(1726,8707921672960839467182),(1727,1103480874954039442),(1728,6789226074074862731402),(1729,6752296548333794738314),(1730,9445854489602539585717),(1731,932341339932188702),(1732,65289853400915678606860424),(1733,810742502202245148),(1734,9445854496202427801753),(1735,1135036308512653446),(1736,8412526041763293757582),(1737,1116991675178483832),(1738,8671005664617468125323),(1739,15033327712),(1740,13355924648408021327914),(1741,8043492070650799120522),(1742,130302598029450),(1743,1982694),(1744,114910240563337),(1745,76171477315281164759933111),(1746,623996742166819330510323900585),(1747,136354878177310),(1748,124806650757288),(1750,8412557571359201657000),(1751,1026919682631073959),(1752,8412526040113757872262),(1753,601709892008019879543866613935),(1754,61057653792573688533327926),(1755,129205234262191),(1757,1878069771271634973),(1758,68916852234211894783967389),(1759,1094477526137757831),(1760,68915671629080378624761991),(1761,102816082665638),(1762,52896334436872588398510110),(1763,9003105606937009897652),(1764,85772108693537),(1765,995412080042664082),(1767,7969817691493806317718),(1768,101167351849095),(1769,1153058407831904440),(1770,75263934283211826116313222),(1772,16711950495),(1773,842273747041968275),(1774,842274297670353043),(1776,9150625516332499984550),(1777,101167352111239),(1778,1040432681274720431),(1779,69823878640316744065187990),(1780,74962366992199753001443526),(1781,986391134476779675),(1782,1094501713648107550),(1783,8375664084311025746090),(1784,1121521114201645228),(1785,1139513522210095258),(1786,824246153117777944),(1787,10551929462364255281166),(1789,824254950418882710),(1790,846779546028318867),(1791,133053122068510),(1792,927840490828922958),(1793,981870484633411611),(1794,86446239585456102966550542),(1795,1139547611231748280),(1796,8265123242997524987979),(1797,8486322025257453633670),(1798,11745411115),(1799,100065758928919),(1800,8191142586633432547473),(1801,98967590600848),(1802,544755279439118145865691332752),(1803,8633913992245572591751),(1804,711654509138894875),(1805,86445058993852977741291542),(1806,837756402310529047),(1807,73450656274819708553101480),(1808,123155504037921),(1809,1099011912090706067),(1810,16913375373),(1811,986376289995858059),(1812,140754200338648),(1814,8302030247994227081244),(1815,837769598330101899),(1816,1035914785915191329),(1817,1008893188419747873),(1818,1099011913835569335),(1819,16644784218),(1820,65288156192370657376403591),(1821,73450656261288018413158559),(1822,129207784300683),(1823,1135036313881764015),(1824,133605830926517),(1825,828762947891486873),(1826,10551974491763392094230),(1827,623995835472459123137264828570),(1828,16644685902),(1829,828762948696744074),(1830,9335147004664311414965),(1831,65893393987040002270527634),(1832,86871619936289),(1833,954862089062776981),(1834,1116976276310319127),(1835,1094503917571096749),(1836,1134990677303369817),(1837,136351522848936),(1838,15436824666),(1839,138553901154391),(1840,16913318012),(1841,8486186877131357364311),(1842,16644276252),(1843,75264598370534517028331666),(1844,114857251076358489888112700),(1845,465519862336850895076083253388),(1846,76473745663674068514472104),(1847,5192923331459304437516757691080856),(1848,8965959893569615552647),(1849,9298140900131283918875),(1850,1058470170803527819),(1851,8043618171433854951451),(1852,86446239720617418101612566),(1853,8670987639219748421766),(1854,10604142622),(1855,15705358442),(1856,15436316700),(1857,837753100084912186),(1858,702645111263797276),(1859,2031760),(1860,1135035763991093344),(1861,1058448729051619497),(1862,86441406101644783734988825),(1863,16241639454),(1864,69823878815969223959216296),(1865,8523422696030631985320),(1866,1053925883809448025),(1867,842273747645841542),(1868,9150625516330956480680),(1869,708171222568765808353030750240),(1870,8264843959342521901081),(1871,129204361732238),(1872,11584825526706189361181),(1873,981871590654828571),(1874,129204361502859),(1875,433331305990408097205903802502),(1876,67102135213101559642742929),(1877,12322906979730530623558),(1878,6936818045460759527558),(1879,842258351797813276),(1880,6899798441129537486876),(1881,55616380669045303061651592),(1882,55314223010125689078906904),(1883,1269899),(1884,56825306493165181198278796),(1885,71031291808897980798419078),(1886,86871888371745),(1887,1035914782559707169),(1888,76471457997153916479946886),(1889,5829828728713110102049),(1890,6899793937529641377825),(1891,175934545535008),(1892,1116988925526794360),(1893,11745321099),(1894,8191178614880561479833),(1895,8486502186833526481030),(1896,133605830647955),(1897,15503646887),(1898,8191286701821508370577),(1899,1026940026213728456),(1900,113811735830663),(1901,534854176644378894203255701640),(1902,7637740263871517638790),(1903,842270998598467723),(1904,626472923923402159903175270569),(1905,9150409306712719835270),(1906,579423041812259353995691278474),(1907,534854175943384603354314457224),(1908,1058470171273437386),(1909,86871888756769),(1910,12765561280206010277919),(1911,136354878570574),(1912,27808651527885493341773846),(1913,123155906756641),(1914,981871590655082529),(1915,86871888822305),(1916,633900564749491321102279524551),(1917,981897974974726225),(1918,13356005718149586182223),(1919,12282085511),(1920,77379554490087314501607569),(1921,123155906789409),(1922,127558852591799),(1923,927828391167139870),(1924,1392806),(1925,1134992876326101023),(1927,73450656103665879947215002),(1928,96218408624263),(1929,8965964399369407144070),(1930,6899911046515867697290),(1931,1022419930287661190),(1932,15975668589028874379286),(1934,8375673092610127626397),(1935,8707705472140105195665),(1936,896344759403038889784344436766),(1937,7600900817820719300686),(1938,8412557569709195894923),(1939,842269349062525062),(1940,11806758476523107713056),(1941,77379554490087314501656721),(1942,1117015863494377505),(1943,1008906382692761633),(1944,136904701427881),(1945,616567590220394196610464448680),(1946,1035927981128999055),(1947,7600846779573194588294),(1948,66496823744058005491163275),(1949,1103483625746530456),(1950,1292601816491950112),(1951,37782289436121743336136718),(1952,16711950543),(1953,15503655095),(1954,15503646777),(1955,11806956639301738430493),(1956,1441278886632980512),(1957,4624936607492623158634518515122312),(1958,75264155680195898076684457),(1959,10551803340134145040398),(1960,71636972226331059042861204),(1961,86871620378763),(1962,547232367410423296172934414472),(1963,534853269544185811960295751823),(1964,4462667441650463633521819805425804),(1965,5192861427203010442492959561851025),(1966,66496823753066854013345931),(1967,1950076232918024206),(1968,3579064710502268796942),(1969,633894217187858474061530341521),(1970,9298217483321692872915),(1971,1004416529713193126),(1972,12765709902292852555850),(1973,842269349196734603),(1974,62568515887658852229988495),(1975,1878051077896093722),(1976,6899915550115495256203),(1977,9187573045476692795570),(1978,1711471770639097948),(1979,1121496924475957398),(1980,1040455772025577647),(1981,8265145761001031032979),(1982,1359887),(1983,9445872510600199217333),(1984,9445872513348978540725),(1985,7674696810111240904840),(1986,9150638968849547518027),(1987,77380440032888642438930603),(1988,633894217187867487858391769233),(1989,77380587521269540660158609),(1990,127558852821175),(1991,129205166981262),(1992,27506087995559712257204238),(1993,1585388571379499040),(1994,77380440032882043422941354),(1995,136901480013993),(1996,1044962122311278798),(1998,113261912186958),(2000,42539920811642829160894088303491621009),(2001,76473524266718039268647133),(2002,73450582451797574131359899),(2005,1032515441575152628214060523546),(2009,1288077324264357913)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2457769 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x321e2ae8c1315fd 0x3b45fe8c7f0155 0x7ac0f987db135a 0x3ac40e85810ffa) (w 0x304e29a8c128157 0x6ec0b7855f1879 0x35340a84c3d91b2 0x31fe0b781b7006e)) (q (w 0x2d4152825b02b1 0x31fc0788f63108a 0x3ac5fe8217187a 0x151446c8c870156) (w 0x26b40768c1306b6 0x2b8440e81f30fb6 0x21a40f585810ffa 0x6ec2af897a8157))) (q (q (w 0x1a40f987db03d6 0x3ac2c087fd173a 0x3c6570881d06b6 0x3c407a8d0312f5) (w 0x7ac46c80ab173a 0x1f6c2c087fd01d6 0x2ae570881d03e6 0x2ac01881eb0181)) (q (w 0x7cc3ed80f51a06 0x16043fe8ae1103a 0x6d47b140f191b2 0x3d468180f100e6) (w 0x16043fe88d9042e 0x2b8440e81f30fb6 0x9c0108a6081e3 0xc40788c8702a2)))) (q (q (q (w 0xd6c0f987db0156 0x7ac46c8ae1103a 0x62055c5810ffa 0x158c0a880f196fa) (w 0x1f6c018835b03d6 0x16340be881d03e6 0x3ac2c087fd0156 0x3d8c03980c090d3)) (q (w 0x7ac46c821710d2 0x20740f987db0062 0x1ff4055858d02fa 0x2e2434c0eb0b02) (w 0x157c0d981510042 0xd6c0f588691c5a 0x20740f987db0062 0x1ff4055858d02fa))) (q (q (w 0x3020d9c0eb0b02 0x3d40d6835b9a06 0x7cc3ed80310366 0x2ac2c6817d103a) (w 0x1ff407581eb11b2 0x28fc4d640ab8b02 0x23c0ef8795022a 0x1f6c40e801902fa)) (q (w 0x2ac46a81ff03ee 0x7ac07585810ffa 0x14342ab40ab8f6e 0x1abc0d086e28367) (w 0xcc22c0c70f0f32 0x542357c66705da 0x30405f81ad0042 0xda46bb48698062))))) (q (q (q (q (w 0x28fe0578d6a92f7 0x6ea530c92d0399 0x189417a4ae181da 0x30f624e80f897fb) (w 0x31fe0428dfd1359 0x32ee46e864f111d 0x8c2692c2e91b09 0x8926a6c13d01ca)) (q (w 0x2f044cd827b0756 0x3d7a6b5cf0f069e 0x23c3b8881d020a 0x27742f287b70b96) (w 0x9456a8a2109be 0x9a4152807d0872 0x352c4cd8cbb0af2 0x1a7c5f38b5917b2))) (q (q (w 0x8d411985bb0032 0x260460a82170156 0x19da6bbc883126e 0x8c26c2c66f1e76) (w 0xaec69281211402 0x271c45f4dab8c4a 0x32ec5e380930a2a 0x28444ee815b032a)) (q (w 0x26b44c387fd090a 0xd4c1b4829506d6 0x9bc52d8c7f010a 0x1edc4d78dab108a) (w 0x220c49b8d77042e 0x36ae00e8c151302 0x27745e38b910ff9 0x11dc45f881d06ca)))) (q (q (q (w 0x24c0478f0f1be6 0xa7c1528d4d044a 0x35442d28cbb1a6e 0x4f415d8bd30af2) (w 0x1edc4d78dab11b2 0x260444189371aee 0x12125c8cc15003a 0x16944d689871da2)) (q (w 0xa7c042836906d6 0x21141378a5b18fe 0x36ac3db89af1722 0x744418937182a) (w 0xa9200ec0191aee 0x13dc23c4883848e 0xd3430b8a2b01ca 0x36da49bc2bb1c82))) (q (q (w 0x3cd414f49ad852a 0x316c4fd4b918546 0x11041f18bf098ff 0x3c025f8c459087e) (w 0x3144e58d5189aa 0x139628784e49aef 0x3342421c2511085 0x20441a54cd18472)) (q (w 0x3b446e54811869a 0x11e26d5c34d0c2e 0x36e624784f101ca 0x372e1a5827d0b09) (w 0x37361b483651959 0x15c26ebc3d909cd 0x12dc38e4ddf8a3a 0x59c2724df98966)))))) (q (q (q (q (q (w 0x15563a6855489cb 0x4c400a82dd14c9 0xb760e68133018e 0xf2715c5831751) (w 0x96c058801b0296 0x19dc1e985af0882 0x134c2dc83a50aea 0x1e6a01ec5450d4a)) (q (w 0xb741bf414b83de 0x38b6497837e85bb 0x93c437858515d5 0x3c0613d827d1882) (w 0x25a23d6c7ad0ced 0x20324b4c89d1dea 0x9fc2f04f0d83de 0xfb432a4f1b87e2))) (q (q (w 0x3cd607d81c88cab 0x7023c3c0dd0f0d 0x8346914f3b8926 0x3d7e3518acc9a47) (w 0x2b327cdc44d1131 0x112438d4acd840a 0x121e08c84868893 0x33ba6bbc6a31aed)) (q (w 0x24c0428bd90b0e 0x2a927cfca8b04fa 0xf3e0a78153079e 0x2c60aa80b102a5) (w 0x2e920aac05f085d 0x6ac7aa442f86da 0x177402c840e8357 0x9dc2f58c650532)))) (q (q (q (w 0x31961838d36954b 0x641818de31d2d 0x3e9e32388769eab 0x4a26f1cde30031) (w 0x1a940b78bb70422 0x646328f548253 0xfae1f585dc98cb 0x2082316c4cd0c59)) (q (w 0x1ed43dd4b4d969a 0x65c0c28a488f6b 0x1403580409eab 0x3dc41278d1280d7) (w 0xc0469b4d139a6e 0x9ec689840b148a 0x6463282b30582 0x291613e85d88817))) (q (q (w 0x216c30784e907ad 0x3dc625284289a27 0x2d7268bc44d1a2d 0x2fd25aec6a51c52) (w 0x26fc36781631272 0x24e405d8cf89273 0x1c1438387990d02 0x209c1b185151f4e)) (q (w 0x2ee32587051272 0x20d25facf4913ad 0x16dc3c0822b1e92 0x2a040d0848b0b1e) (w 0x24e43638797034e 0x191c3278bf502c6 0x8ae1b185150c82 0x2a040d0848b0e45))))) (q (q (q (q (w 0x24e43638797034e 0x2144413890102c6 0x192c32383630456 0x2ee05d85150c82) (w 0x2592115c50d0de5 0x122e7d383690b3e 0x163e4ef83611b35 0x62363c6cf1e69)) (q (w 0x137424584850b1e 0x3e9c16082390cf2 0xf6c2c28fa48917 0xb04740836918de) (w 0x2ec26e848b1f4e 0x17943938c928917 0xb7c38b84e109c6 0x113c22884b30946))) (q (q (w 0x1e842ac8557166e 0x190432387490eae 0x1434327888910fe 0x12ce787801885bf) (w 0x1b640e4858f82b6 0x8ec1198fa705be 0x2ec3fa8369102a 0x1c8e327848b110e)) (q (w 0x1d5c3a7804f0b01 0x12ac57e8b93162a 0x1c8c08484a7021a 0x21fc40a88870a1a) (w 0x193c2458889106a 0x70c03887ae809f 0x1606107853101ea 0x1ebc0388d031705)))) (q (q (q (w 0x8ec0c28181045e 0x1f41b48581041e 0x8ec11981cb0966 0x20547078fa706d2) (w 0x8cc36c858f0c9e 0x12ce7d383690476 0x220403a819f0591 0xf6472b8cba8b1f)) (q (w 0x1c8e60a8fa707aa 0x1c8c27381c70855 0x12cc39a87490b1e 0x383c255820f0b02) (w 0xda440a823b095a 0x12ce320864f1126 0x160603e8a5b0031 0x3214447872316b5))) (q (q (w 0x284c1538e2b1102 0x9bc1d3837d04a2 0x734368876b0032 0x13c35284b30b02) (w 0x224c3fa8c1506d2 0x1904327848b102a 0x13e7d380bb09ba 0x122e5e98b591c3d)) (q (w 0x1b643998df70855 0xf6477e87710ede 0x1a7c4408db3111e 0x224c7d386a51426) (w 0x193c4458c150c82 0x1e647ba8d6a8967 0x56c7b0874f1102 0x72c6fb84a715fa))))))) (q (q (q (q (q (q (w 0x143416f86d9039a 0x224c7d384b3110e 0x193c4458c150c82 0x122c2bc8583111e) (w 0x190444984dd1f4e 0x64327888b182a 0x220a16fc64f102a 0x122e00c8c1500fa)) (q (w 0x641d388710695 0x180c18a82bb17a6 0x1fd416f807d0916 0x3e9c320864f1126) (w 0x122e50a858485bf 0x2c8c4c78f771e65 0x1e7c515859701c2 0x12ce1608ad715d6))) (q (q (w 0x2cbc740824d1e2d 0xb04245858312ba 0x24bc416448b9f4e 0xc4c6f880fb06fe) (w 0x622c7cc411586 0x3a02245c07d0916 0x3e9c6df8f171da6 0x20341298f168e47)) (q (w 0x192c3918df1122a 0x3e9c33c84b30c82 0x3c5c5be82868e47 0x203461f89650b06) (w 0x163c6f88353122a 0x56c3918c411586 0x19e425986410c96 0x2984416458f9f4e)))) (q (q (q (w 0xc4c6f880fb06fe 0x2972391cc411586 0x623c0c25b14b2 0x1e04186892f9e02) (w 0xf6c56483530e46 0x12cc2c8848b0b1e 0x3e9c02782df0582 0x2ec33c84dd0c82)) (q (w 0x19d47118e66809f 0x92c2d28da90c4a 0x3d0c43e42df9be2 0x122e32588a50c9e) (w 0x732259c9df0031 0x3c222c7c6d91efa 0x163c3b885cb04d2 0x122c1948e1d0bca))) (q (q (w 0x160c4538579102e 0x192c45286411156 0x3e9c027864f10fa 0x2294327887d1da6) (w 0x1a7a245c04f0c96 0x267c32088ab0cd2 0x193c43e864b114a 0x2294327887d0996)) (q (w 0x135c33b458f8c96 0x163a2e5c3290d4a 0x229400c824f05fe 0xbfe327887d0c96) (w 0xbfc2c7c4810031 0x13c43e88a50916 0xf7a027c64b0c9e 0x12f42e384af073a))))) (q (q (q (q (w 0x144c2db871d0cfa 0x11bc77684e70a22 0x87c39587850002 0x1cec38284830d66) (w 0x1b4c3678a1d0f32 0x193c0818ae90da2 0xd640b886410c8e 0x1c144f38c5c8003)) (q (w 0x2144320864f0d9e 0xc3217fc64b1202 0xca417f893301f6 0x25d419f80010fca) (w 0x240445b8851182a 0xaa4325835902e2 0xac437886f685ff 0x317408482d3063e))) (q (q (w 0x1adc382893315d2 0x193c17f86ff0df2 0xac60b886410c8e 0xbc22283bd0e39) (w 0x16cc0ab85770d62 0x141c28885130096 0x3bb427385cb09ae 0x43425587e50626)) (q (w 0x3ec2568109094e 0x25e44998ae918ba 0x271435b87470e0a 0xac419e86ff0df2) (w 0x240445b8851182a 0x8ac47c86a502e2 0xbe325835912ea 0x271419f80010679)))) (q (q (q (w 0x83c3f28ae90da2 0x2ec1ac8e81005e 0x21440b8822b11f2 0x192c4808827116e) (w 0xb4c480821e8003 0x87c7a18888805f 0x193c323864b005e 0x79a017c2d30626)) (q (w 0x2842a689ab01ba 0x365413f8a288097 0x436050854d1b06 0x3b3a158c0051d9d) (w 0x347a17fc0611452 0x245a18fccad0486 0x63258e5d0002 0xcfe221840d0881))) (q (q (w 0xc421cecc65061d 0xb046468e230f02 0x3941ed8ac9051a 0xa456143bd9c6a) (w 0x19a42e143df8056 0x11be4c185af15e2 0x35e427d868707b5 0xfec2c28aeb0c22)) (q (w 0x122e6df80050582 0xdb41b48df10d4d 0x17544b283511b36 0x11bc2458a830f3e) (w 0x84220833f0886 0x141608027023a 0x12ae1ef8dbf000e 0xc44289c24d0031)))))) (q (q (q (q (q (w 0x2ef2255c4ab0582 0xc4453d82491e3a 0x297c00c45b78582 0x331c2db8119023a) (w 0x2a0c2ea896506a2 0x36fc1ef80070582 0x122c129846e8b6f 0xcfc221856b0b6e)) (q (w 0x35e41ef82c10882 0xcfe6df84ab0d46 0x2042237c0231ce1 0x19843438aaf054a) (w 0x122e16086111af2 0x16142d786691c91 0x2b0c08c8f8f0916 0x144c2378dbf07be))) (q (q (w 0x8ba19fc46f067e 0x19846d88361077a 0xb0455d8eef0646 0x12cc12d88c7067e) (w 0x1e1a255c2c1060a 0xd422dbcddb051a 0x171e1608ddb0eda 0xb04255830d125e)) (q (w 0x28043c388408957 0x38041938e488de3 0x1bc417485c7051a 0xb042558ac31882) (w 0x1ce439e44ab867e 0x1a1c71a8469095e 0x171e1a98c370d4e 0x1bc63308df115ad)))) (q (q (q (w 0x3d4c2e38b711621 0x3ec2458585042e 0x31043788c3f0e7e 0x170c2d683b08917) (w 0x3d4a2e3c3251b52 0x1bc42e3848b16a2 0x19422189290736 0xd1c146828100ba)) (q (w 0x122e61f873f1882 0x122c1a8805b0541 0x165c6d8448b8582 0x92c2d486111362) (w 0x17403284430d56 0x122c75b8ac9051a 0x27f2245cc3f0582 0xa343c085c79b52))) (q (q (w 0xba412d82c11592 0x18443438d788de3 0xd8455d46f78582 0x110c37b85a91b52) (w 0xba4378806300b6 0x122c188830d04b6 0x3b92221c2c1187e 0x2a4c4a28a1f0b52)) (q (w 0x96c1768da90c0e 0xe4c18886f1032a 0xef43308687131e 0xb0418685910452) (w 0x1fb47d5882e8917 0x1c1c36781cb103e 0x15ba38ec37f0e0a 0x1f438e81eb1eae))))) (q (q (q (q (w 0x1a9c4c784970916 0x56c0ca818b01ae 0x1bc4343858b06d2 0x198419b831306a6) (w 0x8a41de82ed1b52 0xc3412d85910886 0x36a442a82c10622 0x164411483bd05da)) (q (w 0xc44186825b0886 0x3b44111448b8582 0xc3424586f707b6 0x122e22182c10622) (w 0x1c8e4b287870449 0x2bac37b886f1881 0x8a44978dda8def 0x110c24587230dee))) (q (q (w 0x2ce422d80a28e57 0xa1c2c185d50d56 0x2f440e689ee8147 0x24c03e8be903d6) (w 0xe3c1c980a3054a 0x19842c5863b0d4e 0x12143958313060a 0x3542db82f10d0e)) (q (w 0xef46ed80dd0236 0xd4c37b85910452 0x110c24580fb0e46 0x28e160833f0956) (w 0xc3418886f107b5 0x28c34f40d58582 0xef613d8018867f 0x31a2221c3471bd5)))) (q (q (q (w 0x94460d448b8472 0xe761ce830a8957 0xc22378c2430031 0x4740f44309857e) (w 0xe7237bc1930136 0x62124c249064e 0x30fc391472b9962 0x16562ca8d108e47)) (q (w 0x47a2e3c5c714b9 0x2c646473988ee 0x1ab608c86ac8e77 0x288239ec18f1d61) (w 0x152c5f247858d42 0xf622b803c9023 0x28a22bc54d1355 0xe4c4c540a38d3a))) (q (q (w 0x7b60f68e8c9083 0x3aa2463c32115d9 0x3ad46fa492982f2 0x24e62a38f2a925f) (w 0x195a4bcc6a31f15 0x1a847c046578a92 0xbe634e82f89307 0x2b324c5c2031eb9)) (q (w 0x84460949ab8a8e 0x18b6351862c9363 0x11ea1cbc591072d 0x26b4522447b8a92) (w 0x279e3508cd0935b 0x290a035c23300d5 0x8dc77049fd8bfe 0x287e2a38f889403)))))))) (q (q (q (q (q (q (q (w 0x21a210ec21d1891 0x16c17f4869841a 0x496050812485ff 0x36aa510c2031eb5) (w 0x8cc75346158c2a 0x298611d8fa094bf 0x3e1a1cbc6a3072d 0x1417f4a7b9c52)) (q (w 0x28862a38a2085ff 0x73a541c6a11cdd 0x83453041cf838a 0x1e76286879c94c3) (w 0x196a55dc0250549 0x26cc594465b813e 0x161464f8228959b 0x2bf62dd858495db))) (q (q (w 0x36a2588c96b0031 0x3b7a58ac36b06ce 0x106c2644b39832e 0x16e458a83990d2e) (w 0x2d4635086210b76 0x29925adcb150d2d 0xd421afc08106be 0x197421f4a65877a)) (q (w 0x59c400465d924e 0x2e0e74f8018924f 0x247c214839f11a5 0x2af42548f6e873f) (w 0x47c18844298da2 0x3c6d780090f26 0xe546b1800c923f 0x2f462f28c4c872b)))) (q (q (q (w 0x192c40e4be5889a 0x44524bf5904e 0x12ec5904c138c96 0x396428687dc9643) (w 0x30de2ad85590976 0xc42624c6231df1 0x31a607f825b0c12 0x7d60fa8e9d0fbd)) (q (w 0xa8a646cb190f25 0x38bc60c4a87950e 0x9cc4d68cd71c56 0x26b62c183951d32) (w 0xd3a649c5f71735 0x70a656cba914fa 0x6760d1819d00aa 0x331e3ea831d1155))) (q (q (w 0x62668c36d074d 0x16040e54d119a6e 0x35ae13980188b03 0x16c26bcc1711bad) (w 0x273c00c4dab9da6 0x375e1318d729b63 0x2e426fac2731c55 0x175a6fbc39504e6)) (q (w 0xa0a707c41f0826 0x39dc0e54e1f9c5e 0x29f40d14e059c0a 0x2a1e5438ba89c47) (w 0xc7c00c4e2f84e6 0x39be02d81a29ccf 0x22b448d83d91f21 0x246e468882f11e6))))) (q (q (q (q (w 0x39c6003800b0149 0xa7400c4e7781ee 0x3434479429d80fa 0x2dfc14a87929a1b) (w 0x62507ca0f0556 0x332400c4e8d9abe 0x3a9e01385fc9d3b 0x1542ee841307ed)) (q (w 0x125c31d4413852e 0x3aa62c18df6892f 0x3ac6155829516fd 0x4b61bf812d0391) (w 0x1f475aca150031 0x2c1e58381ca9d9f 0x3b7e07d815b01a9 0x234224cc2190931))) (q (q (w 0x352c54f4ee18a1a 0x3c4254fc2330b0a 0xd8c456401f803e 0x349a516ca2d0fee) (w 0x6740de4d278c52 0x3b8677088c0833b 0x15da772cf6d054d 0x16542f04eed8d3a)) (q (w 0x103c2eb4eef8bae 0x34662b785d79a32 0x346434e85d70aed 0x231c4b18b1e8baf) (w 0x34543dd4d198642 0x3be67b2860e9a2b 0x19da788c07d0c39 0x132278ecaad0d4a)))) (q (q (q (w 0x3a72795c5eb1496 0x2db47774f358ba2 0x2dec2ef4f578b06 0x38c4d04f5b8c4a) (w 0x3b5c3094f5d81ca 0x213a76bc6291632 0x246d4800f1456 0x213e76b800d0f26)) (q (w 0x3b5e61f828712c9 0x394a7b2c36d1ded 0x394e0de834d093e 0x2f54729818119fd) (w 0x3bcc77b86a30a6e 0x1a625eac1eb1eca 0x332406083471b3a 0x5440a7855d0ac6))) (q (q (w 0xd40c080dd01ae 0x3a3a729c00b0d46 0x33240a74f659782 0x3db606f80d90686) (w 0xa6c68e830913ad 0xc241b68cea8613 0x394c7b28f6d06a2 0x20946bb8cff0016)) (q (w 0x37fa7b2c0350466 0x1c0c08cd11d82 0x3c0c67f836d06fa 0x2f560f58bd51eca) (w 0x3b06196832513e5 0x3b0475986ad13ad 0x33fc781800b006a 0x3ace24e81588d5b)))))) (q (q (q (q (q (w 0x53c26784d7131d 0x4843c380d702a2 0x33fc01a8e8f1782 0x96c18482a49d83) (w 0x3b41a88c8702b2 0xddc7b68ce10302 0xd411988251d82 0x1a944f7430999fe)) (q (w 0x2f540f586ad0612 0x2c7568dfe8613 0x1c77b83a70302 0x90c123864c8d5b) (w 0x3d344eb464d9aaa 0xa940498bf513de 0x3bcc77b8d550c9a 0xb2422f81288c9b))) (q (q (w 0x33fc5e98a428253 0x1ab46d38585104e 0x1ab439248278c9a 0x193441389af0b42) (w 0x3aa2326c64d1b6e 0x18f4522882b1c6a 0x271c31d882d1052 0x2c428a84cf09ae)) (q (w 0x39406e80d7103e 0x33fc417815b032a 0x32d452d80931036 0x2c426b882c8d5b) (w 0x20ac06f80d90c7a 0x9bc3568b6906a2 0x347465a8a5b19fe 0x32d41b5829506a6)))) (q (q (q (w 0x1ab63268f030fda 0x1dd40628d510f55 0x27ba3d5c5450c56 0x1ab417882e91792) (w 0x275a356c64d1e06 0x1ab42d08cb31a32 0x8d418446ad8c9a 0x1ab635683098c9a)) (q (w 0x209e15982bb1bfd 0x32e44f98d7117f9 0xd340c087251d1e 0xdf441288270696) (w 0x3cc11c83091aaa 0xcca413c64d0d5a 0x1c414c8dfd1b8a 0xdf44138cb504de))) (q (q (w 0xc246aa8db703d6 0x26bc6d343338d5a 0xdf44f38d1b0e4a 0xdea413cd551b6e) (w 0x1c944f9c08b0062 0xdf44138cb51bfa 0xc243568d550666 0x2aa2184c1eb0c9a)) (q (w 0xcce29b89791ebe 0x2bea1beca510031 0x338a326c7ed1dee 0x12a4235875d0892) (w 0xf6477e84e1047e 0x1e8c3268523103e 0x1e5c3878a17137e 0xc4c30c8a750f42))))) (q (q (q (q (w 0x1e1433b866f105e 0x20641d9869b0b72 0x192c28385ff1046 0x307a224c6a51bda) (w 0x205c234815b0582 0xd8c5d886bb138e 0x20bc3f683d90bca 0x14744e5816f103e)) (q (w 0x1122235c507104a 0x11266f6846b09a6 0x7ac77587ab1ded 0x20bc3f680bb0032) (w 0x14744e5816f103e 0x1a94224881b007a 0x20745fa89d713de 0x11ae7478449904a))) (q (q (w 0x2f22326c4491055 0x37c460a46ad8652 0x14bc2f58a8913f6 0x20940f788048d77) (w 0x1ebc32487c29047 0x3934694834a8f87 0x393a412c3670576 0x310c0ac8a3701de)) (q (w 0x2d941948502904f 0x2e240ad81571b9e 0x38140e681cb01f6 0xc4c4b4482b91d2) (w 0x8e47c18dfd1886 0x14c5ef807b045e 0x1c1405f80c110d6 0x14cc297882b0d9e)))) (q (q (q (w 0x207c2ae85610abe 0xdc2a385371dea 0x150c47489cb0f72 0x21ae03e80be9057) (w 0x272c3dc80371056 0x15842af854311d2 0x55c17581509057 0x399434d87f491d3)) (q (w 0x1a8c4e5864f1d02 0x21ac5f749698a6e 0xe5c4b4886b83de 0x20ac2b0855f1f4e) (w 0x21ac3fe4a518d9e 0x15842af853714a2 0x1122435c6cf1056 0x21ac40e8fa70a8e))) (q (q (w 0x1e1c727486b8a8e 0x11e430989a294a3 0x310c1798a3701de 0x150c68e881d02b2) (w 0x15742b0852f0a6e 0x32c443a49a38a8e 0x7bc0a587430dba 0x202c2648e648dbb)) (q (w 0x1b7636e87fd0c8e 0x58c70c834f0fed 0x1d42ee86dd02b6 0x1ec6ce8f83051e) (w 0x15142a38053081e 0x14cc29b85070a86 0x1ee03e85610abe 0x30236ec78f1db5))))))) (q (q (q (q (q (q (w 0x20ac2b0855f00f6 0xc4c4d1886b0e0a 0x1ee2b0855f017e 0x8411880530181) (w 0x55c62180ef017e 0x14bc29b807b02b2 0x14e2ae85610abe 0x3a1c3df869b0f5d)) (q (w 0x1ee3db864b0c9e 0x56462182ef104d 0x28dc51a834c8e87 0x3e9a3c7c15111d2) (w 0x3bc23c88278c26 0x56462182f3146e 0x15742b0852f0a86 0xcc2435c0eb0a6e))) (q (q (w 0x18d23e1c7c31342 0x1f0c19489df1a66 0x36bc148899504e6 0x4ec15282a304b6) (w 0xbac29b80f901b6 0x90435189eb0a5e 0x14dc17580190546 0x1fd43cd887c8483)) (q (w 0x17f418983050c9e 0x3ec70d86cf0e0a 0x21ac36e824102a2 0x15742b0852f01d6) (w 0x151c0298eeb1056 0x1ff2120c9a30a6e 0x18d629b880512d2 0x72407d88e91c25)))) (q (q (q (w 0x3bac367863502c6 0xa8c13782a504b6 0x15842ae87430032 0x151c2a185370a5e) (w 0x20ac02989a30482 0x1e3c6cd87808c6b 0x1c14538874313d6 0xa8c137827b0c6a)) (q (w 0x1d0c1898019054a 0x14bc2a186a30482 0x14c775855d0ac2 0xd42120c5370a8e) (w 0x209a31ac7430606 0x56462182f3146e 0x17431a80eb08f2 0x8409380a500b6))) (q (q (w 0x15141208e711dce 0x14bc2b0855d00a6 0x18d62a385430a6e 0x17431a8305053d) (w 0x3b9c0108127014a 0x14c12080a71ce2 0x158429785370a8a 0x3aa029c5470aba)) (q (w 0x38643fb42419f4e 0xe5c4e5430582c6 0x1ea31ac0eb1f4e 0x18d402980370d46) (w 0x2364323874a8c6b 0x8dc11e823b072e 0x8bc54a46dd9396 0x21ec54a47438462))))) (q (q (q (q (w 0xe4401d80330e86 0x14dc02986350dba 0x209a3a5c5470a86 0x54c1a682ed1b72) (w 0x3bc15c8787003a 0x1d0c3a58367118e 0x15742b085370a86 0xec1c885470c6a)) (q (w 0xae602986dd0066 0x36b41708127079d 0x8e41b38e4f146e 0x259465b84008e87) (w 0x1a8c1e78677024e 0xdac61e83d10aba 0x2c3a18a9504ea 0x14bc29985610066))) (q (q (w 0xe4429b803b0a86 0x151c02986350dba 0xcc37280188e97 0xec2a18a9506d6) (w 0x18d436e83910a6e 0xcc23c0c0530a8e 0x1d2c3c0848b0f0a 0x2c3a18a9504ea)) (q (w 0x14bc29b85430572 0x18d42ae85610a66 0xf4401d83910a8e 0xce02986dd0066) (w 0x14e70183051139 0x21141b58aa50801 0x1a8c1208fa7003a 0x7213ac5430a8a)))) (q (q (q (w 0x9d47d382d11402 0xae6745801884eb 0xa62182c54708d5 0x17ac48382770826) (w 0xf461b585430a8a 0x185454482c11301 0x150c297827506d6 0x140c61f88cc8803)) (q (w 0x104e1b583371302 0x161420985b90f09 0xf444e5855d0802 0xe5c2a18033171e) (w 0x2bbc48c43d184ea 0x190471b8e55121e 0x16e44e5440181d6 0x1e1454485850827))) (q (q (w 0x14bc28380750802 0xe5c0198ef70aba 0x14dc18283d104ea 0x621e8c5470a86) (w 0x292c207846b9322 0x150c1cb8b8f0bd6 0x122e1e882750a8a 0x160c24584c912e9)) (q (w 0x15141e885eb0bae 0x2e3c2ae85610abe 0xe5e2a18275072e 0x141c2a1840100e9) (w 0x14dc18280331dee 0x188457140338a8e 0x11e40708ac2860b 0x16144c08e350496)))))) (q (q (q (q (q (w 0x14bc01983d187ae 0x9d41cb83050a86 0xc42200c6a30aba 0xb0476b8a510486) (w 0xcc200868f1302 0x8cc29b85430a8e 0x157413a8397060a 0x3e8c13a40338d46)) (q (w 0x9d418289750066 0xce1cb86a30aba 0x150c7d386291049 0x7213ac01d0066) (w 0x32741a543979f4e 0xcc1b382750566 0x39344f382d084eb 0x9d613a803306ce))) (q (q (w 0x2602159ce4d0065 0xb8c4fd84791646 0x150c2ae82b305d2 0xbe2159c0330a5e) (w 0xacc7d189750d76 0xce019855d0a86 0xce01982750481 0x87c3ac80c3163d)) (q (w 0x252c39b8f530552 0x2424478880d06ae 0x271435b89db198e 0x14c0758ae90da2) (w 0xc6c18b83131dee 0x241410f4275863a 0x47c43780c31342 0x3d4c15487590616)))) (q (q (q (w 0x1adc1ab894b0e6e 0x3ac57486d1138a 0x97c2d285be8567 0x2a241b9873f09a6) (w 0x3ac415589fb1c0e 0xcc2a188a905f3 0xbe440544018c5a 0x14c01984010566)) (q (w 0x18b418d83171dee 0xc4c2a3854304ea 0x107c5e287ae8567 0x381c2b18565155a) (w 0x274c4488b7f13f6 0x2e2a17cc6a30066 0x27ec4a5837316c6 0x23bc1ab8eb10556))) (q (q (w 0xbe420082b30ffe 0xcc189831704ea 0x14c0758ae90d6e 0x9d62a38ef70a86) (w 0x1904406814b1155 0xdfc1a98a2f0556 0x1b3c382803304ea 0x150c02980eb15d2)) (q (w 0x3ac32385471dee 0x390416f873e84eb 0x1f92159c2cd1cda 0x3ac415982f98c96) (w 0x193c3f487d30556 0x3e9c07589d30c82 0x3ac01986a304ea 0x28444ba42758a86))))) (q (q (q (q (w 0xdcc758828d052a 0x2f242c18974862f 0xc5c31482e91c82 0xc5e12082750066) (w 0x6414f824f1301 0xcc1b98eb1051a 0x231c4c044018482 0xb8c17484791792)) (q (w 0x150c13a84010c52 0x100618b82411082 0x10042c28a8912e9 0x9042a183171082) (w 0x10066818f62862f 0xd5c7a4448b9dd6 0x243c4c089750a07 0x381436787051cca))) (q (q (w 0x150c2f7848b0a5f 0x1a6413a854713a6 0xc5c34b86270556 0x14ce12086a30066) (w 0xc5c2a182ab0a5d 0x302297c2410066 0x122c22e8035083e 0x2e3c29781eb1dd6)) (q (w 0x151c4e985430a66 0x189c314869904ea 0x1a8c01983170d2e 0x84c05e448b8482) (w 0xaac20b841f1d0e 0xc5c34c848b00fa 0x9d412086a30066 0x122c2008e868917)))) (q (q (q (w 0x1a5c31382ab13a6 0x9043518033062e 0x3ac4159427584ea 0x2fd44eb89ef0556) (w 0x274c13a83179d1e 0x151c2a180330d46 0x274c556830484eb 0x6f2245c6a30066)) (q (w 0x7ec1b7869705e6 0x1f41088a551756 0x7cc0e680190f72 0x1a8c0ad8171110a) (w 0x3ecc13a80330a86 0x274c2a1831683f7 0xc5e01986a30a8e 0xc5c075810303f5))) (q (q (w 0x92c634830e83f7 0x14ce09a88788a5f 0x3d4c1448bd910f1 0x2e3c125852f06ba) (w 0xaac4c089750a66 0x349c4e986990d2e 0xcf21aec0eb0c82 0x25d40b8824b04d6)) (q (w 0x1612135c9811c6e 0x381c1eb85bb0f16 0xc4c13586210c5a 0xd4c1b8837f171e) (w 0x1b3c4e2870506ba 0x151c0fd81f30da2 0x90413a83171a4e 0x150c01986a313a6))))))))) (q (q (q (q (q (q (q (q (w 0xb347588e6c83f7 0x7ec3e987e50fd2 0x3ac4e9864b0c82 0x90401986a31a4e) (w 0x17a424541fb84ea 0x7ea135c03316fe 0x22920fdc0eb0c9e 0x192c1558eb10566)) (q (w 0x150c327887d1f4e 0x3ac351803313a6 0x7ee0fd890f03f6 0x1e40a88035001d) (w 0x70c00580dd052e 0xe4c07a819d037a 0x1002007c637151a 0x274c0e18d3f00e6))) (q (q (w 0x7ec10786a30066 0x3cd42fa42b384ea 0x33ec2bb8617082e 0xacc07681491326) (w 0x7ec1078233064a 0x1a5c313869904ea 0x1db218bc6a30066 0xa5c1aec1bf1786)) (q (w 0x3c18b8b8f0b2a 0x9d40fd820f0d32 0x1a5c2a3854313a6 0xd7218bc6a30066) (w 0x7ec10782970522 0x1a8c019869904ea 0x641238d5e86bb 0x122e35180330d32)))) (q (q (q (w 0x122c2c1861f182d 0x34fc0768cfb0a8a 0x189c13a81fb041e 0x122e35180330d2e) (w 0x33ec2c28e67182d 0x122c3138d3f01da 0x1a5c007835d171e 0x9d40fd820f0d32)) (q (w 0x150c01986a313a6 0x15c2f0448b8a8e 0x388c0df886300f2 0x1596378830a8a67) (w 0x146048079037d 0xec2b28157024e 0x14cc3048aff0732 0x3b4313848b0bd2))) (q (q (w 0xc5c1ae8b8f1a7e 0x83c34c8697001e 0x1a8c4e9827503f6 0xee2a385430066) (w 0xcc4e985e90801 0x39ba18bc1fb0d46 0x107c05c81bf1786 0xd418b85f5082e)) (q (w 0x189c1ae8b8f0076 0x150c34c8697001e 0x151c351803313a6 0x3e13a81fb041e) (w 0x83c039845d0181 0xee0fd803504ea 0xc94078c0f1024d 0x544250815901c2))))) (q (q (q (q (w 0x100457f862701ea 0xcc4e980350076 0x9d40fd820f0d46 0x150c5c78e870a8e) (w 0xdc4351803313a6 0x3ac7d38275001e 0x1a5c31982b2801f 0x1a8c11c836f01e6)) (q (w 0xee13a81fb0066 0x3c07582ab1f4d 0x39b2159c0330076 0xdc41208317860a) (w 0xec00784d70566 0xcc4e9827503f6 0x228c1a5400f8d46 0x274c54a8c8d14ba))) (q (q (w 0x16ec6cf403b8672 0xe5a13ac67703f7 0xec4e98317064e 0x150c019800f18ce) (w 0xc5c13a86a30a8e 0x3c633803b13a6 0x1a8c2a385430066 0xace63a839684eb)) (q (w 0xebc18bc0250bf9 0x2a2413585850b5e 0x98c12d801d1f4e 0x13342a18545064e) (w 0x2d442c2426b89a6 0x18845448e070f16 0x1a8c01989d30a86 0x13346cf835d801e)))) (q (q (q (w 0x17a42bf437184d6 0x15141b88af9155a 0x134c351803313a6 0x9ac266835d03f6) (w 0xfac01280a486e3 0x91c1538f9f1336 0x92c1ce43eb84fa 0x15fc1f580188803)) (q (w 0x7ec2698af9155a 0x274c2a283711b3e 0x151c00786a30066 0x150c266826b06ba) (w 0x1a8c633803b04ea 0x3c01985430a8e 0x1c12135c2d103f7 0x3d2429781630d8e))) (q (q (w 0x26044ba8e3703de 0xeba13ac9ef1cca 0x98c2d7435d87be 0xd421b8c24b1882) (w 0x88c4c3829b1ca6 0x84c2d08cfd19d6 0xdfc4ed83190032 0xdb41a9826b03f6)) (q (w 0x3c1b3803b04ba 0x1a8c2a385430066 0x9ac0fd827484bb 0xd9c01d836d06a6) (w 0x1a4c2a3800f0a86 0xf4218cc0330d46 0xe4c18c85e90d1a 0xd9c01d826b03f6)))))) (q (q (q (q (q (w 0x3c35185430066 0x2b6c3fa43198a8e 0xf463678da717de 0xf44382825d053d) (w 0x36cc13e8a8b00fa 0x7471b89d30032 0xec18c85f50572 0x151c2a1803306ce)) (q (w 0x7ec135836d0d46 0x21bc309425d801e 0x332414f898702ae 0xd413e85a119fa) (w 0x3bdc7758aff0032 0x1a342fa825d03d6 0xec1b6826b13a6 0x1a8c2a1803306ce))) (q (q (w 0x97618c8547001e 0xec12e82750d25 0xdb4351803306ce 0x7ec1358353001e) (w 0x251a12ec5470a86 0x3a13ac2c114a2 0x18246564319993a 0x151418c83678696)) (q (w 0x97434b800f0a86 0xc6613586a30066 0x3c4a0fdc1fb1301 0x251c76b827516fa) (w 0xec18c81fb0582 0x9ac12e86970c52 0x1a8c01985430a8e 0xdac6584033801e)))) (q (q (q (w 0x3e00c8033001e 0x62019c6a30d3e 0x12fc3e5403b9bd6 0xa3c4b241fb905a) (w 0xbb47bf425d8526 0x87a13ac69d04d7 0x1b340d380c905aa 0x69e6fd8b648193)) (q (w 0xc1471482e91cd9 0x87e35082ab13f6 0xa4e16180dd13bd 0x35ca16ac5831da1) (w 0x26d47a440ff81fe 0x1f7a1e8c5570633 0x20021f5c7c903fa 0x107e1f581ff03f2))) (q (q (w 0x2aaa244c3b90911 0x261c597448b82de 0x14ce6a8851c8a5f 0x274210fceb1043d) (w 0x1a8463f89fb155a 0x34ac1cc45d78c42 0xc471c45e994f2 0x22408a81e08bdf)) (q (w 0x187e0b884e68c2b 0x542313ced90031 0x41c470462d891a 0x1fa40f9882c820f) (w 0x18d67c183748c67 0x24ca31bc3131e7d 0x2ba2347cc5d125a 0x1a5e3f5882f1ce6))))) (q (q (q (q (w 0x3aa34cc02114d5 0x124c31646bb9826 0x1b1e2a48a7e8c5b 0x1e7c07280e101a9) (w 0x62366c2c115d6 0x1b7628082ff85fe 0x6239bcadd0031 0x3745d3473f9e36)) (q (w 0x1904786474381c2 0xe3c26a8b5d0e97 0x3bac77b8f0303d6 0x24c00c47818156) (w 0x15d477589890f17 0x3e9a3c7cf0303d6 0x15bc055848f12b2 0x1e3c1d881eb1e06))) (q (q (w 0x2aa3e1c0070f02 0x255c1eb482b9f4e 0x1f0c31d882b0586 0x1474463878f0762) (w 0x7ac2ba856f0d4a 0x3bac6bb80070f02 0x1e064118ef71e06 0x2ac3c084d70e95)) (q (w 0x3c0c775811308b6 0x7bc3aa474b9dee 0x116c0468bbe8f03 0x2f402c843e811b) (w 0x1d2c0468781010e 0x3bdc78181eb08b6 0x107457f408d9dd6 0x377a20ec575018a)))) (q (q (q (w 0x35da3a5c5431aa2 0x193c3fa4781801e 0x1fb47818075011a 0x1cac516408d8ff6) (w 0x3e9a3c7c37f06a6 0x267453b857904da 0x1ffc2838b4f07aa 0x26cc59481b30aae)) (q (w 0x1e3c382870d0f46 0x362c0ff880f0d3a 0xc8c19387c91d0a 0x1e9a3e1c3130652) (w 0x90c78a8dad1286 0xe744028c650032 0x1fea431ca651057 0x21ae222844d1626))) (q (q (w 0x3b147578f551372 0x1a74431815b0e7a 0x3ec35288010d42 0xe74415830d004e) (w 0xddc5c58fa690c7 0x21bc2db87870ffa 0xc3401388630eaa 0x16de350839d1056)) (q (w 0x44c74283d11d01 0x28b43528801061a 0x20ca1e8c6a10b6e 0x3c0a1e8c3d10586) (w 0x353c1e881eb0ea6 0x2c8c35086a50d3a 0x3b2c58f43d19866 0xf441878019049a))))))) (q (q (q (q (q (q (w 0xf4475b87548ea7 0x20ac08e8ca49057 0xfaa3a9c5b70ea6 0x7ac78181ff1af6) (w 0x218e04280189057 0x21ee30e88758f4e 0x201c2c28b7b1485 0x3d241548998900f)) (q (w 0x9fc00688071bca 0x28b44028a551286 0x200441588750d42 0x1fdc3a9869d0d4a) (w 0x21ec00c82690b6e 0x378c3aa400d8f4e 0x72006c3d1001a 0x16de3fa83d18c9e))) (q (q (w 0x259c3a9c08f0031 0x27e41f548078eaa 0x302a415c1eb03fe 0x3a14070837f1a9e) (w 0x1a8457381e306a6 0x200441580070e7a 0x27d239ec69d0d4a 0xfaa43acb2f180e)) (q (w 0x1a7478181ff1996 0x2cf468a487b9a2a 0x16da448c1eb1e06 0x1a74448400d801a) (w 0x15459d48918d4a 0xfac04181e503ce 0x7ac78181ff1a2a 0x3435288010d3a)))) (q (q (q (w 0x200434e886a9147 0x16843d3486b8d4a 0x203c62e80190fee 0x168600683130d42) (w 0x1fec22287910f4d 0x1c344d98b370ab2 0x200434e88a30b42 0xf743fd47918d4a)) (q (w 0x1c344d98b370ab2 0x1f246c581ff0f1e 0x1a841948323064e 0x3418986a51002) (w 0x1d5410d873c87bb 0x96c152809b011e 0xc4c3528d8b065a 0xf742db421b801a))) (q (q (w 0x1cf619185b687bb 0x33f43d348a3801a 0x1e3a454c00d065e 0x189c6c587fb0ebe) (w 0x1a9440086a1064e 0x1fea3afc00d0626 0x26cc59b855912c2 0xcb46c5878f0e1a)) (q (w 0x1a8434e875f1152 0x228c00683131002 0x1d7e1ee86a51e06 0x1e64454ca531011) (w 0x37f438383531496 0xc4c350880f0f1e 0x1a941ee8f03001a 0xf763c8875f0eaa))))) (q (q (q (q (w 0xc9c40586490fe9 0xf741bb8d8b0242 0x1a84451875f0eaa 0x643c8800d0cc2) (w 0x1a941c4880087bb 0x28b40068313101e 0x201a1c4c6a107ba 0x7ac7818d1510f6)) (q (w 0x1a9440087910712 0x21ec71387548713 0x2d3c0f58f031a2a 0x1a9440086a1152e) (w 0xf7634e83890a0e 0x1d7e34e8be30b6d 0x16dc18882531d01 0xcf4154875f03a2))) (q (q (w 0x1fdc5fd87050df2 0x332c40887c9145a 0x14040ad800d0626 0x1a8454b8b4f0eaa) (w 0xe2428386a51002 0x1b3c2c041d18d3a 0xc9c004878f0e0a 0x3418988050646)) (q (w 0x1fb43aa83dd02b6 0x14045a781d10332 0x1a9440086a1152e 0x16dc1c485070d3a) (w 0x1ac46fc82168333 0xcf44a08017019a 0x1be44d981cb0392 0x1684382870d0d9e)))) (q (q (q (w 0x21ac3f68a2d0fee 0x200c0218191032e 0x203c28c87f90fde 0x1a8454b850102b6) (w 0x141c34e86a51002 0x1e9a00bc3dd0712 0x16da00bc0170332 0x362a021c7fb0c4e)) (q (w 0x228c52d82a504b6 0x10c511807d0032 0x5c3f683d5001a 0x29245a58b0e819b) (w 0x3343aa81950ffe 0x1a8440786a51002 0x33600b806307aa 0x38c07286131065))) (q (q (w 0x1d520ccc00d0cc2 0x33422681990086 0x5c352880100c6 0x362c03e8cec8087) (w 0x1b643c781cb0032 0x3418986a10e1e 0x1e3c38c8cd8819b 0x202413485cc8333)) (q (w 0x6641bb8875069e 0xf5418986a1101e 0x29640668771002e 0x643f6800d0086) (w 0x7a463285b68087 0x1e9a066c1930d3a 0x1f44a487fb0122 0x64c24280cd07aa)))))) (q (q (q (q (q (w 0x285c4df8b0f0ffe 0x203c35288010e0a 0x24600b83d50d42 0x1e3c2d0821b0031) (w 0x3418986a10122 0x10e006873d0086 0x21ec448882b0ea9 0x1a94400869d1e06)) (q (w 0x1df41bb4091802e 0x1a84032805f069e 0x10c0ad8a59002e 0x2522066c00d0122) (w 0x1c143fd8a17053a 0x362c3aa878f0c4e 0x200419382bf0602 0x5c1ea83130d4a))) (q (q (w 0x56c52c86a1090a 0x33400680910086 0x1fd432782168087 0x2ca2021c0430123) (w 0x1c344d981ff1d0a 0x24419487c917f6 0x3418986a51002 0x3363508043145a)) (q (w 0x189c3aa87c3042d 0x200404880cd0ff6 0x36350800d0d4a 0xfbc1f88a491151) (w 0x166c1d14091901e 0x20243888a77026e 0xed425283f313d2 0x2ca454b85190a2e)))) (q (q (q (w 0x1fec2268b371246 0x1e6435a89b30122 0x1c2c3868a170f46 0x22442d087050e0e) (w 0xf540218a2d001a 0x1a84400880f002e 0x39943fc88030d4a 0x32141288220801b)) (q (w 0x94c07f830e802f 0x2466eb85ac8087 0x7a41888349054d 0x33634e809b049a) (w 0x15c207fca9b0bb1 0x184a0ccc5730812 0xf420e8cb3f0b16 0x26d462e41e985ee))) (q (q (w 0x86e1ac82ae842f 0x1f1a110ca930031 0x398c47c429d98ba 0xe2613d8a28855f) (w 0xe8e114809b0549 0xf7610285471ad1 0x2592204c2b70f3d 0x6d40ac457386da)) (q (w 0x162e1068f588b03 0xf542838a19084d 0x13f2213c50509fe 0x1b3c1ea874d1f26) (w 0x109c0ad81cb1446 0x14160bd89f6884f 0xbd6079832b05e9 0x166e119825f1a3d))))) (q (q (q (q (w 0x30e22d0c3290619 0x1946a245b7822e 0x3d422e6c3b10d56 0x93c0934711893e) (w 0x1c6635f800b1a6e 0xa241178113155d 0x184c3308aa08e7b 0xaa46f247558ef2)) (q (w 0x87c20987848ebf 0x1de6127839c8827 0x21da1c4c3890031 0x2954020477d9986) (w 0xfac3e7812300d2 0x3944710808f03d6 0x193c3e940418fbe 0x1043ed811b0f1f))) (q (q (w 0x1f3a020c7df1ca2 0x1040ef817b02f2 0x388404783eb03d6 0x3052020c7df1ca2) (w 0x3884225824d04a2 0x10602087df1ca2 0x1cbc50e84a309c1 0x10602087d087d7)) (q (w 0x21da3c8c5971809 0x3c5bb47c38c2e 0x1f462c185be8f9f 0x21da402cc2510ed) (w 0x24c3e248079342 0x26044e789749017 0x2b92415c27d1023 0x224c3f482bf197a)))) (q (q (q (w 0x242c07d810f0206 0x132c3828ec6857f 0x3e9c4bf86cf07b6 0x3cb415f81cd12ea) (w 0x20b40ca854311c2 0xb4215fc07d1d92 0x65415f83f908ee 0x1d6a15fc82b0016)) (q (w 0x1f14435c08b010a 0x2da443b42bf857e 0x544089898090eb 0x5bc0df487b81da) (w 0xd401b80ad1b9a 0x3b44d88aff10f6 0x242c78686330302 0x7ac4358ec9105a))) (q (q (w 0x21ae3e28ec91e5a 0x73421584ad11c1 0x1dc43b786d90e66 0xa6c65f85791b32) (w 0x21ac408897504d2 0x23c41ec87c50116 0x246403e88cf057e 0xafe764882d1056)) (q (w 0x2f04408c6871845 0xb1476886111456 0xafe40582be9057 0x1d2e35284d70e95) (w 0x347468186230ce5 0x27bc35284d70aee 0x1212224c1eb0892 0x19ec0ad80530582)))))))) (q (q (q (q (q (q (w 0x3c2c77a8c251012 0x3bdc055808d0f02 0x7bc00687751046 0x141c0f58f031dd6) (w 0xe642bb841b0e96 0x2fe430c86231a06 0x193c3fa869b0d5a 0x39940558e8109ae)) (q (w 0x7ac22481ef001a 0x3c0c77b8eeb1046 0x112601080be811b 0x23043fd80bb117d) (w 0x271c46e474b91a2 0x58c05d83630a2a 0x3b3c2148bee8eeb 0x3434471864b122e))) (q (q (w 0x150c0b1877513ba 0x3b7c0e64163801e 0x1c1436781cb1c0a 0x39744798ecf1e8e) (w 0x3c3a58163178e 0x58e04685450a86 0x3b3c7c884a91579 0x13c1ec87f51d46)) (q (w 0x1ffc40788090c9e 0x1d2c0b18e810ffa 0x3c2a18545011a 0x207c05d882e82c7) (w 0x58c05dc7ed103a 0x58e0078543011a 0x3c2a1808d0175 0x8d452c82568177)))) (q (q (q (w 0x2b24160827d090a 0x150c0ad805304af 0x305405d8163001e 0x2a4c03e871c8853) (w 0x9f44b28def06a6 0x10a40b1800f011a 0x30542a186cd0582 0x292c36b44298626)) (q (w 0x3743918dd500c6 0x1a74620830d119a 0x25123a5c2c10a86 0x1d2c21483290fe6) (w 0x25d435d8257177a 0x3c2a1808d182a 0x3b3c0e5425782c6 0x1b3c3828f488853))) (q (q (w 0x28b404684290e97 0x160c3668053001e 0x2ec2a1816304ae 0x10a62c18ca28177) (w 0xb9c1eb838f1299 0x91c2c18d63135a 0x1e423bac6f50b4e 0x1a743ba85df1c5e)) (q (w 0x1fce37a82470b06 0xf5c1738595150d 0x2b641c6838f1736 0x1bd412385830fe6) (w 0x2b641c68c928b2b 0x160c2a18545001e 0x358c6f48c928fe7 0x1fcc2d387fb8b06))))) (q (q (q (q (w 0x1e7c0058df51e66 0x1bd412385951456 0x358c00780190852 0x2ec2c185430a8a) (w 0x316205dc16304ae 0x274c10f8a0f0b76 0x95e34e86211a26 0x10a66d48b150e55)) (q (w 0x15442cac1ff0081 0x4540bb81de8b4f 0x351c4c3417783d6 0xb142d38cdb02ee) (w 0xc244c241778032 0x15440fb801902ee 0x26140fb830882ef 0x16bc60a43098aa2))) (q (q (w 0x53c0a9826515aa 0x171c6b8829b01da 0x44406a8cbd090a 0x1c7bd8b6917e6) (w 0x1fce2a689ff03d6 0x1fcc3cf8cdb15d9 0x1a741848c4b1a8e 0x3452184c1770aa2)) (q (w 0x2fcc090808f06ca 0x7ac34e8c4b1616 0x3af41b286e68243 0x189409e8d490242) (w 0x154434e83090656 0x642a8859502ee 0x5de3ce88808243 0x3cbc68783590a9a)))) (q (q (q (w 0x32ec4d489dd10fa 0x7dc055864f0242 0xb943df43098aa2 0xca42658bf51d02) (w 0x192c0fb81fd0612 0xb962d380190156 0xc2600c80930a9d 0x33942f28beb0e5d)) (q (w 0x1b9e3118d028b4f 0x29cc34e8f57156a 0x18c629479d88be 0x11741fb80591a06) (w 0x3d4110819c8fe7 0x2b8c5c78163173a 0x151c34e86231a92 0x150c2b385630abe))) (q (q (w 0x18c46c847ff8016 0xcd46b880351792 0x159c00c82a304e2 0x218c2b18a731a06) (w 0x202e2a28cd29013 0x16c2411c6091571 0x33ec4118617060e 0x2e7c1d78c730226)) (q (w 0xf242b385630a8a 0x218e7cb80188c2f 0x3c31c86170b7e 0xf2419486ad1016) (w 0x1d6461546178b96 0x185c11a82e705e6 0x172c35683290792 0x16ba30bc5630ace)))))) (q (q (q (w 0x94400c4317862e 0x185e30b8c9884a3 0x1f40aa8eef073d 0xe5a1cfc4450a86) (w 0x392c1cb47598652 0x5640188809181e 0x3c31c849f02a6 0x1d645e486170ace)) (q (w 0x18c468143978ac6 0x29cc3ac8bc9072e 0x2f221cbc6170ac6 0xe5c30b8a730dce) (w 0x1ffc0d146318ac6 0x70c23a83691cde 0x188c07a84a10376 0x1fcc038879d1a06))) (q (w 0x18c41968b8f0176 0x1a7430b83971a92 0x157c2a185450a8e 0xe5e2b18a730ace) (w 0x158c34e8ae3065e 0x943 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,76170813119867130424549408),(1,14955417426364607916704153666395979791),(4,1026919682631073927),(6,17248256028),(7,16980386015),(8,80274013634694),(11,1117019716348928135),(12,174),(14,1491030),(15,11745173639),(23,47832581431314),(25,2072801),(29,120409073991835),(30,1121523315909451977),(32,123155503128600),(33,9150625516330956275847),(34,122606217510990),(35,2535548817783202240660741470543901),(36,117570471193471488694116358),(37,932341340871843987),(39,5829734127279257632800),(40,309514329630138465305336471574),(41,8043618172539943247899),(53,6383294109016499798155),(58,15101321294),(61,140750978490512),(70,133601267253281),(72,1117019716349010086),(78,113810124980367),(81,1157558707447849038),(83,927837191354318991),(84,100066162573463),(85,704545),(88,65288783350142316842197135),(93,1094498419475726492),(98,77379665184065855450980497),(99,708186330525489717430808944659),(100,71946777714169203276126589839881773082),(101,141299459285046),(102,77680383816778441594945671),(103,777460802746696892727100358698),(104,544988887400284185),(105,36272091640008665855344691),(106,1094477526070411414),(116,927841585306673206),(117,1523798),(120,100066162565266),(126,37887237359087562859652910133361606792),(127,1135036313881780394),(128,4543799548086983461980589080707103),(130,100066162573335),(131,16644980856),(134,8670902060383414247575),(144,623997044398274253959027499041),(146,579425459663898567308504809606),(148,75264044999740250368745617),(149,5760432135305116150217077826986007),(150,792368066622536500613640044569),(151,6715331001493094449206),(154,1067480117562171565),(155,13577366647034503503951),(158,1121529911972421813),(159,8412701699742960402574),(165,1441184320109928477),(170,119860794843279),(177,8966171585845671477404),(178,123615100291544634567647238),(181,122407096840658888262115334),(183,1026944424931295389),(187,4685746704750458405027620873273398),(204,633894217187867487858056233113),(206,4462669911486872350414054800654482),(207,1026944424327389391),(208,14020966716625668972576),(211,68915671624572380950765718),(212,75264044999739703767072925),(213,66800826086393288456257672),(217,12987070831177367224352),(231,4746311655727807407251948566659086),(232,614091709883496945490031198354),(233,9445854496201421283481),(244,55),(246,10551929455767118389273),(250,8264852999535111446559),(253,9150296712869919252510),(260,77379554490089514531545241),(267,1589839391898402848),(269,10588994080701988208666),(270,477436539572674570),(271,1139547611231650008),(272,12684992654),(273,91819019944070),(274,94018043199622),(275,98416089710726),(276,124804368777350),(277,37782510941182860168790047),(278,92918531571846),(279,95117554827398),(280,99515601338502),(287,194621209362531),(288,1982650),(292,1121499123834757255),(296,15503515783),(298,819750800968704134),(299,626472924476831505361627889844),(300,1035927981128999046),(302,1094477526070567053),(309,1153060607593226421),(310,1094498968963309715),(314,1139533316036698293),(321,837765199746654346),(322,70730646949642642327437483),(323,1053937981860438154),(324,1053944578930204810),(325,1053944579064422538),(329,8966158051953823932563),(334,11807051193449007480864),(336,11409866894),(341,1139547611231649980),(342,1040427732599685255),(343,8486511163792654278743),(344,1035949973978701963),(345,9445854495102983667881),(346,828762948898177171),(348,129205167120553),(351,1116995523670302840),(355,837769598330101906),(356,75264044999740253589995677),(357,1089971177462849682),(358,76473745609628124609700009),(359,9335174031210683621558),(360,2031858),(362,1094503917570711699),(364,563003285641297949),(365,113811198918795),(366,29233222134314316329596796922178171858345584148490),(367,616567590331079164650402971815),(369,133604757184693),(370,76171514208773712640745505),(378,75264635128894884081279129),(380,126454038454296),(383,999912929011916939),(386,9445872513350522044585),(388,8265145767596154560655),(394,6973711533059362496566),(395,127558852329607),(396,1589897674336206880),(399,70730573000523566361731244),(409,5132056289260196206371665603698833),(410,770203506942501000),(415,1094496767792570446),(416,950361788171845811),(429,68917073707718123921178760),(430,8966045471310599381175),(431,16616952421096659452198624012779249674),(432,842270998598623371),(435,606664070164329536047505957034),(440,8966158060200966676649),(444,129206509232267),(445,6383294111765278867592),(446,113810057846814),(452,1040434330541867147),(453,14794739153262386675778),(458,8670951612624034693288),(459,1121520017240367257),(462,102816686727334),(463,55499934337845985640465867943883956303),(464,16617114724944771795730637837180223498),(465,8375610030669062881418),(467,8965964399368870273158),(470,569514685130430389350961315975),(478,12550758539),(482,896308694488260742),(483,9445868009750827507913),(485,128103306305670),(487,564567458592767445992035500180),(488,1490999),(491,1099011914909565140),(493,1094478076094898330),(494,1013410532143898771),(495,1094484123408851079),(496,827043686533867342118183862342),(500,1117019716348993711),(501,12359732910584870133834),(506,1053963823470985419),(508,70730351788228314701971594),(512,1040434330609311913),(514,16644178007),(516,8966135553197677650066),(517,77380550735848540630048907),(519,995415378242396298),(520,129207784546474),(521,76473745663675721003573464),(526,5192861427203010406464162140135565),(527,123155772538913),(531,4503237213220062389126429973667854),(532,1139535512845320360),(535,1139513522008613021),(541,3984965147614729855008),(545,986392234793754779),(548,7674566193626412548231),(549,96218408804497),(553,12765583798204147130397),(554,633894217187867485659100414109),(555,932341340871843994),(556,1026937277300465809),(561,123159329751184),(562,134702725259445),(563,123159598211216),(565,15839617163),(567,1094477526070321287),(568,55012581810496695578968118),(573,1089991520239968395),(575,7343049349592778218679346689310730),(576,1040455772562448559),(577,1441184319908610073),(578,9298001285247925452954),(579,824242854582894678),(580,136128400686889749762659555718424179056646),(581,633894217187867481260516696221),(587,1135043461982658740),(588,37222116291050888817349565011710836872),(592,616567892341155120077004521652),(597,1040455772226838663),(601,127005875388566),(604,123155503849561),(608,102816485294234),(610,122408351372412926619615298),(611,101167352111270),(612,1139547611231781052),(613,127005942538415),(623,9445854489054595588249),(626,12765583798203610259485),(641,11806956639297309245469),(642,8191142586633432572043),(649,12282290311),(653,5756068766866727477337),(654,1026944424931451080),(655,874063048175385205299556876368),(659,1026942225773822109),(663,73450914353572713774268550),(665,633894217187867488408617296017),(668,1139536064882999453),(669,1139533315029967005),(670,1135030266232520905),(671,9335147005214604058805),(681,1121523315976560841),(682,1855536378965327952),(690,101167352135849),(697,9335146978823103660189),(701,1058470171944280203),(702,1040455772629491847),(703,16242262243),(704,547234786147519752868272906376),(706,15705358563),(707,16242229475),(708,136355079839911),(709,544759209185834099065677291660),(710,842259452384034902),(711,127008761299127),(714,123155503652897),(717,1053970418393014441),(718,130304678666394),(719,12550774955),(720,1121496924475826326),(723,309520072618126996296549498894),(730,57128423450335020332531856),(731,8523224525002308313241),(735,128108541313192),(736,67103057766501668680491147),(737,136355079848104),(738,874062140669395314921765167178),(739,8965928365623847772328),(741,1121523865665069209),(742,4746653366775988855512702708203654),(743,1013406134097330321),(747,76473745663674071266197688),(749,8670987641972487217325),(751,77380440032896890051510454),(755,940911810296651624955966726204),(756,8966176092744169758924),(758,1058458625931321514),(759,65288156192370657376477319),(760,138554371817676),(761,138554371817644),(762,130307833036972),(763,138554371571884),(764,8523413688831578595462),(765,8670969634721743102099),(766,1360014),(768,13578388964699202461728),(769,819754099772031030),(770,6863017558368784269427),(773,77380440028388890766655667),(778,67101286662872519668801671),(781,12802603403636021887036),(782,1392782),(783,12765556771658043711519),(787,13893034119),(789,1013423729169260689),(790,7859263322892843270280),(793,1116979579208007713),(794,623984650916158647625929859208),(795,55917431253055030549536782),(796,1135041812513849524),(797,1135043461982617780),(801,16644980918),(806,1013431422797365278),(808,15053083658781287170102),(810,8670996659618042208395),(811,986402681496264843),(812,1053944579534184586),(813,113811198910599),(814,71637267527380069558861966),(821,8966117539901095518355),(829,37783211989518006096617498),(833,8670987639222433071242),(834,9482743481300378353868),(839,37782289436121743336136726),(843,5801393134317497642352485331558432),(844,999913480378310791),(845,9445854489053589069977),(852,14351864145614343323654),(853,8486502186836680622214),(854,1121530462734835865),(855,1103501218134016168),(856,15089733908562725388294),(857,224856839192610),(858,3481969),(859,3514655),(860,3547451),(861,9298194960923160199200),(862,6457081089160232771719),(863,127007485976711),(864,3449113),(865,3547417),(866,819734302857355287),(867,1058466322915647623),(868,3416349),(869,1121498024323154006),(870,1094498968896233655),(871,3383583),(875,77380440028378443594170535),(876,3547423),(877,1044962120432017543),(878,67103500542406482804007051),(879,14499591248083033849922),(880,14757935753601934344246),(881,222108060123170),(882,56826413437437686706446470),(884,76473745663674069051441309),(885,9187577554024994889897),(886,1040455772562309263),(887,69823878608786598065922194),(888,12282306727),(889,29319845736439718850330655),(890,8966176092742692946054),(891,67103463504789951357378695),(892,3383611),(893,1094503916161794222),(896,37783211994004011390222362),(897,80273610948675),(903,3547457),(904,606662256222175263997708968090),(905,56825306493165181198278795),(906,14462787848422581518390),(907,14647165200672710262850),(908,8523328103394550407307),(909,14942313105852063088706),(910,343045005578683985999096334404659137691662),(911,3219787),(912,123315045737123898500644930),(913,8965964399369407094918),(914,711649014735487006),(916,1035908187906162790),(917,12617998509),(918,1661872248266997774),(920,3481935),(921,3514703),(923,999912930287337611),(924,73450324165839400142561414),(925,134156727279763),(926,5030616993865876554747850454548614),(927,129207784562827),(928,2842945),(929,1058466322848080019),(931,3514715),(933,1292660098929754144),(937,10671497359),(938,601705055529883572345939230872),(941,1116972981198831736),(943,1040432681274695731),(944,1134992874514653270),(945,8744225118631794171936),(946,127005875363897),(947,77380439947296056504737945),(948,2974017),(949,3416427),(950,11409776786),(953,1053922586415644778),(954,337600488052886129315266391550040139489414),(955,119861331779739),(956,1040434330609311919),(957,1121529913046376658),(958,1058472919313989746),(959,76473745623141674552754376),(960,1139536065151049873),(961,297140974714950986839901093940),(962,1139547611231748312),(963,103366643605651),(964,240188176272923199417480724550),(965,13892722831),(966,11585118278274758623261),(967,100065759387672),(968,134702188298408),(969,1026919683100868776),(970,716158662683549838),(972,3416445),(973,1441184320109936669),(975,1094498968896159890),(977,3383659),(981,633894217187799909121479876753),(982,77380550735878780488188084),(986,123159127916625),(990,123709286916303),(993,124258908258418),(999,16980582625),(1000,8966176093843614138536),(1009,810742502202212376),(1016,1004388484850630684),(1021,5111781311830621047205797658411180),(1026,71335294367430789385797746),(1027,1139547609016713330),(1029,1013432526000758928),(1032,1157561460119470269),(1033,9482684926257677164683),(1041,74055672618481581798391991),(1042,76473561196230585190146229),(1043,134154512908375),(1045,9482743480200128323731),(1048,8191178615430451503246),(1049,16241623068),(1051,819735405792378934),(1053,837749804301860922),(1054,127005875323022),(1056,1139544312092827861),(1057,1040445325121503367),(1058,98967590600790),(1060,981864992377716826),(1062,1008886590141939808),(1063,42540427916454807787496717762430337192),(1065,73450877460084016599351430),(1066,103366643785875),(1067,1094475876803010707),(1069,133605831188693),(1071,1135006073687965820),(1073,16711606441),(1075,12765561280206010277917),(1076,65289668811875002524770439),(1078,74962366992199753001402566),(1079,116009685147786),(1080,8375664078813198925959),(1081,67102098297087161037758493),(1082,842266599142613106),(1083,1982578),(1085,74961370530209113669001352),(1089,127005338443918),(1101,1116994972370542650),(1123,100617461899411),(1126,73450287164279157398134922),(1135,123157516910679),(1142,114856586921469712085499964),(1147,1008905284121591904),(1153,1035926881885814886),(1155,1139539910891774106),(1159,16644522042),(1161,16644980966),(1165,41875428490876228158385511650449162254),(1166,571983612963129055019895357466),(1167,68915524037107342856405144),(1169,1504255607157899334),(1170,125359158403281),(1171,8264843959346414444571),(1172,8191178614880561422481),(1173,16644882614),(1175,6752224488540732620824),(1176,73752592536779443454320793),(1177,10551947470165694996502),(1178,708176663915671796788658708502),(1179,1094498969231777973),(1180,9445746394416194773137),(1181,8264979067335235330075),(1182,1094503917638443206),(1183,13892706439),(1184,1585320401054597151),(1187,100617260703894),(1189,129361814882669232803545114),(1190,9150625517433353994438),(1191,1134992877668802653),(1192,68916963049800271264268430),(1193,3579078226246335963158),(1194,1094475876802961555),(1197,136355146186839),(1198,1058448728514674830),(1199,1058448728715944075),(1201,828762948495417479),(1202,1094478076094898346),(1205,113811198918815),(1206,16644833376),(1207,136354877866071),(1208,126456320155706),(1209,1884281),(1210,2031846),(1211,113811668459574),(1212,9335065933273478963345),(1213,851283145185796182),(1214,1013398437448884254),(1215,16644489303),(1216,2031798),(1217,1139547609688113333),(1218,123155906691105),(1219,1094477525801844870),(1221,8117283551094550700171),(1222,133605831155925),(1223,1135043461982617785),(1224,129758144094347),(1226,1153060609203740843),(1227,2629947),(1229,1121523314097250473),(1231,1044962122311065775),(1234,113811198886023),(1235,1032515441575152628765896966170),(1237,9445746396615218028701),(1239,127005338247303),(1240,8301958157414907936913),(1241,3514721),(1243,1445708812874547232),(1244,29319845686869884500394006),(1245,37782916796576828322414617),(1246,707150362641645626),(1247,3383643),(1248,32342344752912630836101149),(1249,11621863147636018077725),(1250,3416379),(1251,37782879880570134352855066),(1252,1134987379708313724),(1254,626467483757186866425871523994),(1255,127005875364010),(1256,77380440032886443751178392),(1258,16913465468),(1259,12215107614),(1260,96218878427275),(1262,16912924796),(1263,1040432131183337622),(1264,1139536064883155144),(1265,999886538987937931),(1266,2892119),(1268,14315123807345938333762),(1270,136350045757470),(1271,16644292638),(1272,123709622239385),(1273,52896887902251792209158279),(1275,8191142586633432547467),(1277,1139547611231617208),(1278,942183),(1279,16309330098),(1281,8191196639724632793227),(1282,8191340759860443791502),(1283,129205167055014),(1284,8191196638075298168971),(1285,129758144315579),(1286,932341340804694166),(1288,1094504467595583658),(1289,17181712591),(1290,127005875363982),(1291,3383631),(1292,1508759207657734176),(1293,1589814654229069838),(1294,3416411),(1295,77379665184064755402530961),(1296,77379665184062552822489233),(1298,2031845),(1299,1044962120432017583),(1300,1040432130981970062),(1301,133605831123122),(1302,138550948626493),(1304,1058470169931014317),(1305,819742553087795254),(1308,66196252509633430609363084),(1309,8707921672962785812686),(1310,15369650290),(1311,4624926718781908451817054773846159),(1312,113812004266123),(1314,1062978719843836079),(1315,842274297670213779),(1316,1135030266030686301),(1317,129206173802669),(1318,9298217473974568583338),(1319,136351858475181),(1321,1711436585058926652),(1322,100617059377294),(1323,57128644878783260614418486),(1324,102816753819802),(1325,102816082665614),(1326,1026919682631098536),(1327,52896887902249042893193350),(1328,633893309866146819351958986897),(1329,8191196629279070929041),(1330,102816283836555),(1331,455612715245090992391564951686),(1332,999913480378474635),(1334,76473745663678469447049394),(1335,11745411087),(1337,136904567415000),(1338,1711436585663029340),(1339,1630371791766306890),(1341,9445854496201421332651),(1342,129207784136843),(1344,1711436585662906397),(1345,626472924476808986261361860760),(1346,1008902534469902432),(1348,9335174031210079535316),(1349,129205167054990),(1351,8191345281055680061587),(1352,616563963369134864528970277043),(1353,103915594293390),(1356,13892837519),(1358,905332938857848998),(1359,8634098645878145671337),(1361,1157521322240368779),(1363,76473229064756467697295516),(1366,1121521666642092236),(1367,136351858401432),(1368,9335174031210347692199),(1369,633900564306602812552703828134),(1370,9445854496202361077960),(1371,932356186829086879),(1373,109413152374919),(1374,23879015370781403396653070),(1375,77380550735878780488450260),(1376,8191075032088930558091),(1377,1094477526070509718),(1378,9445746397715736666272),(1379,1153058410180575337),(1380,1094477526070542490),(1381,30226244885683271100694562),(1382,1932097572362117152),(1383,1153060608667230421),(1384,9335061411529963667552),(1385,1914098568290648138),(1386,119310837670022),(1387,1099011914909311159),(1388,8966176093294126809288),(1390,8191286724913870004363),(1391,1013405584341549195),(1392,66496823744058005826723980),(1393,1153058410180837545),(1396,10551929440923711389721),(1397,1094498968359362743),(1400,127007620407462),(1401,1099011915513651410),(1402,626472924513752013457275183277),(1403,70730351792736862400528588),(1404,1044962122311254216),(1405,1441220603993653277),(1406,1121524965713928361),(1407,1026944424662892697),(1408,1139541010403442861),(1409,626465065573366618506594238632),(1410,1103511113872875695),(1411,29319698112917294823981070),(1412,10551803340134145040406),(1413,119861331779730),(1414,62871522074282909435568268),(1416,13892927647),(1417,999913480378343563),(1418,1139535512979595432),(1419,8191142586083274047633),(1420,1153060607593193651),(1421,6936818045462168944774),(1422,1062978719373934731),(1423,828762946549137542),(1424,240186664709775268365698596889),(1425,116010826260627),(1426,29319698112917294823981078),(1427,1657384043480358991),(1428,1585320401054588960),(1429,5903665248452677296264),(1430,8412544060560386654376),(1431,1058448728716075162),(1432,1040432130579177622),(1433,9445872510601139028172),(1434,134702188167317),(1435,1585320401323024416),(1436,986391134678147211),(1439,851282596369686674),(1440,1589839395724034140),(1441,13892706443),(1442,8966176068551625236614),(1443,136355079921832),(1444,68008792693332682669703302),(1446,9298167939323516395550),(1447,999920078253801619),(1448,5132066197314277501419498837278907),(1449,9335079425928473149594),(1450,824252750724522122),(1451,30226724537062932370325538),(1452,1121523315976298665),(1453,77380587606840682627948712),(1454,75263934305761714184126609),(1455,896317493198766215),(1456,1094503917571096746),(1457,119861331779735),(1459,1044962122311000233),(1461,10551929453568162258970),(1462,9445854489055267061929),(1463,16980582622),(1464,1013412731167154318),(1465,70730351783723065270190218),(1466,8929264587446643253417),(1467,16711950558),(1468,1121523315976364201),(1469,1121529913046130869),(1470,11745288327),(1471,1139547611231781084),(1472,1414199006430838810),(1473,15772000398),(1474,128108541313191),(1475,1053921483749449803),(1477,1121529911972389045),(1478,4462655053787590042416666524139660),(1479,8966144560396730990760),(1480,1035927981598785704),(1481,29319845736440270149992480),(1482,9298276039463033012434),(1483,29319698112943135964528654),(1484,73450287164279157398061194),(1485,8707921672962785788108),(1488,9445746397715535364256),(1489,1292583126337929242),(1490,846779546229530781),(1492,8670987648019868237962),(1493,76472675437228434505547921),(1494,8296213655892576140887563882840074),(1495,3579064710502537232398),(1497,633900564749437275705580118194),(1498,1094504467595583690),(1499,9445746397714998075537),(1500,16980386014),(1501,77379554490089513927573649),(1502,981871590655615111),(1504,1094478076094660755),(1505,8117414157133615882380),(1507,14631223386),(1509,1878069771875614780),(1510,9298253517067185127626),(1511,27808651527870649867649046),(1512,37782879903082083833348125),(1513,1121529913046163637),(1515,1135036313882042570),(1516,127005338452137),(1517,9298217483321558556876),(1518,103366643761299),(1520,76472970648196653763477643),(1521,8191178615430451437703),(1522,37782879903081534077534237),(1523,9187573052624927580329),(1524,544755278406032920444406988938),(1526,1657393389530579024),(1527,10551947455322220896270),(1528,571997215112904494473913966734),(1530,15436333086),(1531,544757697290793403921059741836),(1532,9445854495651665469621),(1535,623996742166823858302160109778),(1536,1139544311555612853),(1537,1504253408134668358),(1540,981886983952621703),(1542,2028436574840568770642637335158794),(1543,98416425255046),(1544,8670969634721742708875),(1546,1884342),(1547,8966135548799832473746),(1548,9298276039463032750258),(1549,127008761258150),(1550,819750801304248454),(1552,3579064710502537543712),(1553,1135043461982617789),(1555,8929066404872709161106),(1556,1139544311555645621),(1558,129204361478283),(1559,100617059156103),(1560,7637780809464249835658),(1562,6369280803736230665563365718851643),(1563,871585958027008451779867836448),(1564,1040432681274695830),(1565,12987070831177165439005),(1567,1094478076094898315),(1568,1094477526137757862),(1569,534854176828936409132123234440),(1570,788210208669253766),(1571,175934276075552),(1572,633900564712543781512793440455),(1573,17181663391),(1574,37782916796570231252451357),(1575,8560329705972183711912),(1576,8929061901822569136274),(1578,8523413684433464967302),(1579,138554371711148),(1580,1044962122311344334),(1581,1121521666105114777),(1582,1441220604195176480),(1583,1040450824424702118),(1584,77380440032889740876775592),(1585,1139547610493149365),(1586,102816619585687),(1587,1139547609687875765),(1589,55617266144289887205113992),(1590,76472675473257231524511897),(1591,8966176069101918019757),(1592,842273747780214938),(1594,9445854489604351516841),(1595,9445854489054595702953),(1596,1711502556964675676),(1597,5192913417960998179557891159752736),(1598,8744666513181148037259),(1600,8191178618729053544595),(1601,1558361475654434842),(1604,76473745663678469782593736),(1605,828762948495523999),(1607,8191075032088662155411),(1608,9335174031210079281335),(1609,76170997623369657875005612),(1610,12214992983),(1611,9335174031210683146397),(1612,1491088),(1613,1153060609204125869),(1614,15772115115),(1615,127005338222727),(1616,1008892086827352125),(1619,986391134678106271),(1620,8191142586633432514695),(1621,73450582451795925199634585),(1623,12617998506),(1624,103366643802285),(1628,824256600088977543),(1629,15704965226),(1630,102816283992218),(1631,1040455772562309254),(1632,127007083249801),(1634,1094503917638443174),(1636,101716571013289),(1638,127008760971335),(1639,121510666330258),(1640,9335146978822566682758),(1641,117112015798416),(1642,1139539913509134509),(1643,1139539913509036205),(1645,96217938935951),(1646,8264857502583775559738),(1647,1013397337601654926),(1648,77379665184065851223122065),(1649,12322906976431257542726),(1651,5192920848324896149784143856926876),(1652,716156463526002742),(1653,51989713904173907562283144),(1655,71032730812578761746538634),(1656,1058470170803527855),(1657,73450914551748141755211910),(1658,1135028616763613340),(1659,4612208486565456117789),(1660,1053929182612791326),(1661,1013432525933666450),(1662,96218610016391),(1664,6457072074813548388382),(1665,1026944424327389329),(1666,136354475475033),(1667,127008761127081),(1668,122609438769182),(1669,122601586933790),(1670,9298212975317508284491),(1672,1360011),(1673,1099011914909606109),(1674,123155772473377),(1675,927825092632322129),(1676,824258249356419210),(1677,102816485187731),(1679,1053944579131539622),(1680,1053944579802652841),(1681,65289410557456870878118033),(1682,1153058409375310005),(1683,9445872510050443370653),(1686,1053965468308422745),(1687,74961924229792541808378024),(1688,614089292400864661346956189867),(1690,8043735295270669844679),(1691,11745411211),(1692,8634098644228005576842),(1693,9482747978299311702166),(1694,56221839824645732097507474),(1696,1058472916629209118),(1697,128104850071694),(1699,102816082550923),(1700,9445854495651665453209),(1701,8634098642579275219111),(1702,75264598230903135491145862),(1705,8154420235271450837128),(1707,16980385999),(1708,123159866613912),(1709,8191106557836413485191),(1710,8597209658031483486350),(1712,981899631557959818),(1714,1053955570891857998),(1715,37782879903088682245521440),(1716,8191178615430451536019),(1717,15772000427),(1718,1094475325906346131),(1719,1630371791766306858),(1721,1117019716348870822),(1722,8191183131674529751187),(1724,104576031409769848825667615),(1725,8191178615430451511449),(1726,8707921672960839467182),(1727,1103480874954039442),(1728,6789226074074862731402),(1729,6752296548333794738314),(1730,77380439978838847558844568),(1731,932341339932188702),(1732,65289853400915678606860424),(1734,9445854496202427801753),(1735,1135036308512653446),(1736,8412526041763293757582),(1737,1116991675178483832),(1738,8671005664617468125323),(1739,15033327712),(1740,13355924648408021327914),(1741,8043492070650799120522),(1743,1982694),(1744,114910240563337),(1745,76171477315281164759933111),(1746,623996742166819330510323900585),(1747,136354878177310),(1748,124806650757288),(1749,127008761233591),(1751,1026919682631073959),(1752,15503646890),(1753,601709892008019879543866613935),(1754,61057653792573688533327926),(1755,129205234262191),(1756,14832787611),(1757,1878069771271634973),(1758,68916852234211894783967389),(1759,1094477526137757831),(1760,68915671629080378624761991),(1761,102816082665638),(1763,9003105606937009897652),(1764,85772108693537),(1765,8486524694388450672815),(1766,8412566580757211185309),(1768,101167351849095),(1769,1153058407831904440),(1772,16711950495),(1773,842273747041968275),(1774,842274297670353043),(1776,9150625516332499984550),(1778,1040432681274720431),(1779,69823878640316744065187990),(1781,986391134476779675),(1783,8375664084311025746090),(1784,1121521114201645228),(1785,1139513522210095258),(1786,601709892007974833099011104906),(1787,581901339742464828108375974056),(1788,123314123386405015691821122),(1789,824254950418882710),(1790,846779546028318867),(1792,927840490828922958),(1795,1139547611231748280),(1796,8265123242997524987979),(1797,8486322025257453633670),(1798,11745411115),(1799,129207784546445),(1800,8191142586633432547473),(1802,544755279439118145865691332752),(1803,8633913992245572591751),(1806,837756402310529047),(1807,56221766037669437796352171),(1808,123155504037921),(1809,71032730812567764683939986),(1810,16913375373),(1813,73450914551754740368490634),(1814,2213861508018545573910),(1815,8670987648019868278957),(1816,1035914785915191329),(1817,1008893188419747873),(1818,1099011913835569335),(1819,16644784218),(1821,73450656261288018413158559),(1822,129207784300683),(1823,1135036313881764015),(1825,828762947891486873),(1826,10551974491763392094230),(1827,623995835472459123137264828570),(1828,16644685902),(1829,828762948696744074),(1835,1094503917571096749),(1836,1134990677303369817),(1837,136351522848936),(1838,15436824666),(1839,138553901154391),(1840,16913318012),(1842,16644276252),(1844,114857251076358489888112700),(1845,465519862336850895076083253388),(1846,76473745663674068514472104),(1847,8043618172539877081231),(1848,927828394523099279),(1849,9298140900131283918875),(1850,1058470170803527819),(1851,524948842978250908809173270671),(1852,86446239720617418101612566),(1853,8670987639219748421766),(1854,10604142622),(1855,15705358442),(1856,15436316700),(1857,837753100084912186),(1858,702645111263797276),(1859,2031760),(1860,1135035763991093344),(1861,1058448729051619497),(1862,130307832889510),(1864,69823878815969223959216296),(1865,8523422696030631985320),(1866,1053925883809448025),(1867,842273747645841542),(1868,9150625516330956480680),(1869,708171222568765808353030750240),(1870,12416532649),(1871,129204361732238),(1872,11584825526706189361181),(1874,129204361502859),(1875,10134601863),(1877,12322906979730530623558),(1878,6936818045460759527558),(1880,1139547611231649965),(1881,66801121486515990867157128),(1882,15503646862),(1883,1269899),(1884,56825306493165181198278796),(1885,71031291808897980798419078),(1887,1035914782559707169),(1889,5829828728713110102049),(1893,11745321099),(1894,8191178614880561479833),(1895,15503646735),(1896,133605830647955),(1897,15503646887),(1898,8191286701821508370577),(1899,73450877464594764998754476),(1900,113811735830663),(1902,7637740263871517638790),(1904,9298140911124588765262),(1905,9150409306712719835270),(1906,7637758287067730985106),(1907,534854175943384603354314457224),(1908,1058470171273437386),(1909,86871888756769),(1910,8302039256846978121888),(1911,1058470170803470504),(1912,27808651527885493341773846),(1913,123155906756641),(1915,86871888822305),(1916,76171329741333525503385819),(1917,981897974974726225),(1918,13356005718149586182223),(1919,12282085511),(1920,73449143452635238231269527),(1921,123155906789409),(1922,127558852591799),(1923,927828391167139870),(1924,1392806),(1927,73450656103665879947215002),(1928,1392655),(1929,8965964399369407144070),(1931,1022419930287661190),(1932,15975668589028874379286),(1934,9187523509180333392056),(1935,8707705472140105195665),(1936,896344759403038889784344436766),(1937,7600900817820719300686),(1938,8412557569709195894923),(1939,842269349062525062),(1940,11806758476523107713056),(1941,9335174031210683383981),(1942,1117015863494377505),(1943,1008906382692761633),(1944,136904701427881),(1945,616567590220394196610464448680),(1947,7600846779573194588294),(1948,66496823744058005491163275),(1949,66498779342142890883367052),(1950,1292601816491950112),(1951,37782289436121743336136718),(1952,16711950543),(1953,15503655095),(1954,15503646777),(1956,1441278886632980512),(1957,4624936607492623158634518515122312),(1959,10551803340134145040398),(1960,71636972226331059042861204),(1961,86871620378763),(1962,9298167922280885215325),(1963,633900564712561804157841391796),(1965,9445854495652940890293),(1966,1139547611231117459),(1968,3579064710502268796942),(1971,1004416529713193126),(1972,12765709902292852555850),(1973,842269349196734603),(1976,12322825909438941618190),(1977,9187573045476692795570),(1979,1121496924475957398),(1980,1040455772025577647),(1981,8265145761001031032979),(1982,1359887),(1985,7674696810111240904840),(1986,9150638968849547518027),(1990,127558852821175),(1991,129205166981262),(1994,77380440032882043422941354),(1995,136901480013993),(1996,1044962122311278798),(1997,927843784329928762),(1998,113261912186958),(2003,1982551),(2005,1032515441575152628214060523546)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2457769 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x158c34e8a7b1b61 0x39bc03581a28c2f 0x150c30b8bc3037e 0x2ad41cb85670abe) (w 0x1c42b1869d08be 0x70a0d1c5470176 0x68c1b48e350926 0x2e3c25080bb00e2)) (q (w 0x151c34e862315c6 0x29cc2b3855f0a86 0x158c5398d030ac6 0xf5a250c80b0347) (w 0x2b8c1e484a10fa2 0x158c2a1869d0cde 0x1b9e2a380ba8c63 0x3584031806f037d))) (q (q (w 0xa3c14b85dc8eb3 0x1514373875917ee 0xa5e2b3855f0a86 0x292c14a846b1ac1) (w 0xa562a28543052e 0xa5e2a383690175 0x150c2a2827706ce 0x188c1cb829486cf)) (q (w 0x1e400580f6852b 0x1e65fb84191c2a 0x151c2a28e711f1d 0xd1c526446b84b6) (w 0x150c2a28d6117d2 0x17762b3855f001e 0x3c14081851c8d 0x11ac07b85dc8dcf)))) (q (q (q (w 0xe5c03c83750dce 0x159c05d800f0abe 0xa542a18b8f0a8e 0x29cc31886230346) (w 0x105c505446b8ac6 0xdd43738d6108d6 0x188c14a80bb00f2 0x3c2a185450c62)) (q (w 0xe5c2b3855f0a8e 0x39dc0dd42958346 0x151c1438347054a 0x157c2b380790a8a) (w 0x151418b83ac868f 0x8b40c08852862f 0xd1c66480a7062e 0x2ec130825b0a8a))) (q (q (w 0xe342a380a904c6 0x6145c642618832 0x157c20c82610016 0x9862a380bb0ace) (w 0x9842308af11829 0x96c5718c750c46 0x151434e8b8f04c6 0x68c1cb856314e6)) (q (w 0x2fda130c543052a 0x2ec197825d19a6 0x159c2af85450a8e 0xa5c11981a3072e) (w 0x3b3c2d3425d84c2 0x1ec43e387bf06b2 0x2fda130c075001e 0x16fc23084190c2e))))) (q (q (q (q (w 0x151434e866f0792 0xe5c2b385630abe 0x192c13043178466 0x1f0418b86190f72) (w 0x8cc05d832f0942 0x68c1cb84450a8e 0x9740758543052a 0xdd4311807884c3)) (q (w 0x9845c78ae30176 0x151c34e81a304ba 0x159c2af800f0a86 0x1e61cb856314e6) (w 0x163a0d1c5451d25 0x35ac2f6425d8a8a 0x10340d1825d0afe 0x98c55a832f08c2))) (q (q (w 0x29cc2a28abf0c72 0x3c1e383970ac6 0xcba12ec0790d3a 0x972130c547123e) (w 0x1aa12ec54519a6 0xe7a035cd6102aa 0xcbc03a87331b62 0x3d220aac28d0466)) (q (w 0x1c347d38d9f0156 0x554110429586a6 0x15fc119832f052a 0x646178a5e82ab) (w 0x9bc12042958ace 0xa5405782990032 0x11742f88233065e 0x1e4007825d02aa)))) (q (q (q (w 0x9cc4e74155872e 0x1ac77785870032 0x1514119832f02aa 0x1e41cb85670a86) (w 0x98c159406b84ba 0x1a7403c806b04c2 0x1ae1cb856314e6 0x2d4072802d0451)) (q (w 0x16942d18069015e 0x184430981c3037a 0x159c2af85470176 0xbac1708ab51f4e) (w 0xc8c054801d05d2 0x19bc1e48547072e 0x158c34e806b05da 0x70c05d8fa6805b))) (q (q (w 0x157c2a284610832 0x7417482eb0ace 0x19bc1e485470646 0x158c34e806b05da) (w 0x3dc0ce402d805a 0x2ec31182c306ea 0x8d4119830b1882 0x16fc5c28d9f182a)) (q (w 0x157c00785430a8e 0x19cc33b83970ace 0x1a740168dd30ac6 0x193c68187ae80d7) (w 0x208c2c74079803a 0x1ac539854500f2 0xb433986230cee 0xe7203cc69d0ac6)))))) (q (q (q (q (q (w 0x3ac00e80a99da6 0xb403580791f4e 0x1e92035c981005b 0x3a1a03cc7a903e6) (w 0x151c4f740f7805a 0x1b3400e4155805a 0x341c5af419d81d6 0x25342e18589075e)) (q (w 0x25d44c08a251f32 0x3dc22f802d0a8a 0x5c41ac833c8483 0x25d42c182d084bb) (w 0xa56016824104c3 0xd741b88b471e09 0x3dc22f80eb003a 0x16142bf8545005a))) (q (q (w 0x36a214cc241052a 0x3c4c14b82b386ca 0xdc45a385af04a6 0x15142a3835d0176) (w 0x15fc07b845f005a 0x338a07bc2410b0a 0x1ccc3a384e70952 0xf64487876f02e2)) (q (w 0x1ac07b895b1dfa 0xb403a81550af2 0xa641208295088a 0x27542a1802d1c6e) (w 0x2f42016c00f005a 0x284443b406b83e2 0x5562c18f5a81ef 0x21da0f8c2b710ed)))) (q (q (q (w 0xaf443b42418576 0xa663128876852b 0x21da15bc62910ed 0x183c43b42bb8c22) (w 0xbae3098876857b 0x21da18bc58310ed 0x17fc2bf4347930e 0xe7e3048876872f)) (q (w 0x21da1d6c60d10ed 0x17fc16543c78c0e 0xf2631088768597 0x21da22ec47310ed) (w 0x17fc23e445f88ea 0x11ae23b887688c3 0x21da160c2c110ed 0xb1443b44738c46))) (q (q (w 0xb0e1618876858b 0x161a23ac6d710ed 0x2bac43b44778bfe 0x12865ca887688fb) (w 0x21da2afcb4510ed 0x2b0c43b456396fe 0x15fe5c588768acf 0x21da2c1c84110ed)) (q (w 0x24f443b458797fe 0x169e42b88768b13 0x21da2eec6fb10ed 0x28ac43b45ed90b6) (w 0x181e5da88768be3 0x21da304cc3510ed 0x2fe443b43d787ae 0x183e43688768c1b))))) (q (q (q (q (w 0x21da308c98d10ed 0x17fc62846138cd6 0x188664888768c2f 0x21da2efc5df10ed) (w 0x2f4c43b4623979a 0x18a65e088768c4b 0x21da318cda310ed 0x2b6443b46399832)) (q (w 0x1b5e6df88768cd7 0x21da373cad710ed 0x310443b46fb92ca 0x1e766d288768eb3) (w 0x21da264c4c910ed 0x381c43b47a59c6a 0x4f609e88768fa3 0x21da3f9cc1710ed))) (q (q (w 0x31bc43b47ff9912 0x202e61488769013 0x21da39dc73b10ed 0x27ec43b42ab8556) (w 0x1ba637488769047 0x21da29fc53f10ed 0x2dec43b48419802 0x1e7e3cf887690a7)) (q (w 0x21da42bc9a710ed 0x2d8443b42cf859e 0x21ae4aa887690b7 0x21da436cbe710ed) (w 0x29b443b48919732 0xb462ff82d09147 0x20ca454c5ff1b3d 0x32ac43b48338bfe)))) (q (q (q (w 0x23be6e3887691d3 0x21da482ccf310ed 0x38ec43b490b9cae 0x244e2ff8912923f) (w 0x21da496caf310ed 0x2ac443b493d9506 0x9b613688769287 0x11ea4a2c5ff16e9)) (q (w 0x3b4443b447b8bfe 0x190e2ff86429293 0x21da1d3c3a710ed 0x3c4c43b494d987e) (w 0x255e787887692ab 0x21da4accc9710ed 0x2b2443b460b8c16 0x25865c7887692b7))) (q (q (w 0x21da4b2cf7310ed 0x3ccc43b49679512 0x1e163c2887692d3 0x21da4c3cd4d10ed) (w 0x233443b4937926e 0x26267158876919b 0x21da4c6cdb310ed 0x331443b49939e02)) (q (w 0xf6e1ed88769333 0x21da171c2e310ed 0xb7c43b433f867e 0x2676689887685bf) (w 0x21da3d6c5ff0f59 0x3eac43b49a196a2 0x171e2e388769347 0x21da06ac0d510ed))))))) (q (q (q (q (q (q (w 0x17fc61347238e46 0x28e0518876934f 0x21da39cc73910ed 0x11bc43b471d8e3a) (w 0x26a64ff887688df 0x21da1efc3df10ed 0x1dec43b49ad9892 0x26d675888768ef7)) (q (w 0x21da4e5cf5d10ed 0xdc443b4825904a 0x274e6fa887686e3 0x21da4edccd110ed) (w 0x39b443b49e79e56 0x27d67ab887693d7 0x21da4fccd2710ed 0x3b5c43b49fb9eb6))) (q (q (w 0xc16182887693ff 0x21da500cef910ed 0xd7443b484f909e 0x15ce2b9887686bb) (w 0x21da2ebc5d710ed 0xb5443b44098812 0x17a62f4887685ab 0x41a0e8c1d110ed)) (q (w 0x87c43b41078bfe 0x14be2978876843f 0x21da149c29310ed 0x35b443b45ff8d9a) (w 0x1bd637a88768d9b 0x21da3aac75510ed 0x20ac43b44138826 0x282e6a488769057)))) (q (q (q (w 0x21da046c08d10ed 0x1dd443b416382c6 0x1fee3fd88768eeb 0x21da05dc0bb10ed) (w 0x48443b425784ae 0xb9617288768243 0x21da14bc29710ed 0x67443b436786ce)) (q (w 0x5560aa8876833b 0x822299c5330189 0x3bb42b742098a8e 0x21de1068a388adf) (w 0x283e47c864b11a9 0x284654282a5049e 0x1a1e58a86870575 0x18a63148f27069d))) (q (q (w 0x1e7a3c6c9c30f19 0x221a4e1c2c71a96 0x2032511c8810876 0x62512c8fd08a6) (w 0x3aac4404a2b9a42 0x191c00e4a2f911e 0x28de3c087ae946b 0x1fd2225c2470895)) (q (w 0x221c29b8a3983f2 0x221a521c7d303fe 0x28de44581fd146e 0x38444304a4d9486) (w 0x348a535c12f14a3 0x29ac30a81150362 0x6aa536c88b0a72 0x33a2538c6150112))))) (q (q (q (q (w 0x29c45354a7380d2 0x14e401b8a6d124a 0x29cc0ef4a6b9116 0x33a20d5c1ab0172) (w 0x29b604781df1656 0x29b40d881d91a45 0x6404781ab124a 0x222c29c803714d6)) (q (w 0x6c631f888c8357 0x14dc3d781ab1e5d 0x7ac5218a4d0fea 0x222c3c08f2e8357) (w 0x4bc57088368a6f 0x18fe05780830112 0x33a40f34a43816e 0x2fc31f8a4300d2))) (q (q (w 0x31b4301463f9466 0xc401a812f1756 0xdee1bd86029487 0x33f41bd827518d5) (w 0x23c536812f03b2 0x14dc521863f0032 0x1fd21bdc1ab03d6 0x1f4a1bdc37b146e)) (q (w 0x6c229bc37b1472 0x224c2468583125a 0x4a450f8333146a 0x221c0078bb712f2) (w 0x7ac44580cb03fe 0x14dc1bd87d30356 0x6c60f988148357 0x1ebc1bd87d30356)))) (q (q (q (w 0x53420e8f4a8357 0x31449281450292 0x154528414d9116 0x354c6748083016e) (w 0x14cc0a68ce7018a 0x6ac0fc87d31116 0x7bc40a85470196 0x7f444387af03d6)) (q (w 0x2c5c430414d8fea 0x151c0a681410667 0x7bc40a81f90fa6 0x1fd40fe88870f5e) (w 0xe4c24e83ce8283 0x1841518860829b 0x5346d08ce910e6 0x32c2a380c51742))) (q (q (w 0x221c0f581ef102a 0xd40a0888b03fa 0x1fd40fc87d30f5e 0x339c0a18332829b) (w 0x151c29981eb029a 0x222c3d781fd110e 0x205406581f90fa6 0x50e0d587f503de)) (q (w 0x33a441b8c8f029d 0x1f4c0f580830112 0x20542a387af03f2 0x1fd40fe888703de) (w 0x340a0a6c1430282 0x2e21bdc9251d66 0x50c0a6837b083a 0x32c2a380c50282)))))) (q (q (q (q (q (w 0x221c3e987af102a 0x1fd40fe81f903de 0x15ba0a0c1eb1116 0x2fa0a1caff0b02) (w 0x185479740bf83d6 0x7ac0d680ed106e 0x3cba0a6c14100d2 0x7ac0a6814f19d2)) (q (w 0x340a0a6c14100d2 0x10640a68aff1b12 0x5360a081eb1116 0x338468185691b11) (w 0x2fc0a680b683df 0x22441b40bf83d6 0x3b479780898106 0x7ac0a081ef017e))) (q (q (w 0x8441b41ef9116 0x53c02d80dd06f7 0x222c0a681ef01fa 0x3f605f814103d6) (w 0x37479789b115fd 0x5044458ce9106e 0x7ac0a7802102b2 0x20c093414d817e)) (q (w 0x53c010814d0016 0x3020a6c0bf03d6 0x7ac0a080fd00d2 0x20dc045886081fb) (w 0x2fc0a680ed01fa 0xba431a40bf8282 0x5e40f08eb9147e 0x3f60a4814514c6)))) (q (q (q (w 0x394071c0e305d5 0x26c451a898f029b 0x222c07e8f2f0252 0x5240a081ab03d6) (w 0xd6a0a4c393017e 0x5661c981eb1116 0x3cbc0f7c089016d 0x5260f5814902b2)) (q (w 0x2bfc79780fd03dd 0x6ac0f5888b0292 0x3cba07ec0bf0282 0x3f40398aff0666) (w 0x2fc0a281411116 0x6b430a883681fb 0x7ac674815101da 0x5160a0806901fa))) (q (q (w 0x6d40a4cd030add 0x7ac224415981ea 0x5c430d84e2835b 0x7443e846d06b2) (w 0x6b441b87870e76 0x141c0db8523110a 0x2254681898f0ade 0x54444980690356)) (q (w 0x7ac445814102b2 0x180c12d85fc835b 0x37449881bd05e2 0x7ac0a8814101c2) (w 0x6d47538836836b 0x6b4298856f015e 0x3cbc094815902a2 0x1a40388145102a))))) (q (q (q (q (w 0x2fc0a081eb1116 0xdec05b40af81fa 0x3741748375030a 0x14c452781bb0386) (w 0x6ac0f5888b0252 0x20c05b41458282 0x7ac0a28f2f19d2 0x2fe05f813b015e)) (q (w 0x33a409dc35b1e5d 0x2bc05f81eb1116 0x2fc0428860817f 0x2fe05781eb016e) (w 0x2de0f580af016d 0x222c05b80890275 0x54407680f5015e 0x50407e81eb017e))) (q (q (w 0x2be5198f2e8113 0x16c611814d106d 0x190c2c584cf0386 0x4a40b7856f028e) (w 0x222c05980ad015e 0xdc0a081ab03d6 0xcc2056c0890062 0x3b2c43040af85d2)) (q (w 0x15a40a980dd106e 0x6bc05781eb017a 0x4a405680350062 0x504670808903d6) (w 0x51c0a440af9116 0x2ce01b816f01ea 0x1cc05a8aff0add 0x6ea05ac03702de)))) (q (q (q (w 0x2cc05a81c3015e 0x5040f5888b02de 0x2f2057c089006e 0x7442398399082a) (w 0x191c59f888b05d6 0x1a42938ccf016b 0x33a4088801d1316 0x3cbc09781e10272)) (q (w 0x5040f5888b062a 0x22401a8031006e 0x33a205bc0af015a 0x4bc0f081390e26) (w 0x224018814103d6 0x2bc79780b7015a 0x2d40dc40898f5e 0x1a46a3853d199e))) (q (q (w 0x7ac09788371316 0x1e540d5801d0a96 0x6479787af011e 0x2b60a080f30112) (w 0x1abc1708b0b104d 0xc408a814f02a2 0x152c0f580f3015a 0x1ebc0478795003a)) (q (w 0x50404480191e5e 0xa8c3778e0a815b 0x2b46c889f3054a 0x23c3ca81eb1116) (w 0x50400c8f2f0f5e 0xa8c19a8836815b 0x1e54056803519fa 0x6479787af011e)))))))) (q (q (q (q (q (q (q (w 0x21ea056c14103d6 0x50c57f8837065a 0xd4060807300d2 0x5040568089005a) (w 0x2182034c88b03d6 0x1a63d7806919fa 0x27c44c086471415 0x135c50540af803a)) (q (w 0x2de0728cfa816b 0x224056869d015d 0x20dc05b80e2815f 0x28d426784d71846) (w 0x6ec2b781c300b6 0xdc01880b302de 0x180c03880c1017a 0xb403487af015e))) (q (q (w 0x7ac4458089015a 0x122a018c1410356 0xde44580cb0a8e 0x7ac034c1291301) (w 0x2260a0888b005a 0x205406589ab006d 0x1f4c0a0808903e6 0x134c4c040378062)) (q (w 0x504445803702de 0x32c0d840378f5e 0x1eba044c0310fa6 0x2240a0888b1442) (w 0xc43e980370362 0x22623482bc806f 0x1f4c01b81ff110d 0x298430140318062)))) (q (q (q (w 0x6dc1d3403789be 0xe443680c11a42 0x5bc4d780371b0a 0x222c01682110ade) (w 0x260433782990cee 0x16e460a4037982a 0x15bc0b78981006e 0xde445802d0422)) (q (w 0x2c344d78ad51335 0x2ab4039864b111a 0x222c01b84d709a6 0x742a2802d0422) (w 0x7432388611302 0x1ebc445821100d2 0x313a01bc9810d4a 0xc5c71f40399c7e))) (q (q (w 0x2b613882da80d3 0x1e12057c92711c9 0xf0462f40b38b72 0x2fe32380aa816f) (w 0x2762060c54d1da9 0x36c3e140dd812a 0xbcc59a80f901c7 0x192c00e40f5893e)) (q (w 0x3f61898c5c81f3 0x4be0c18187106d 0x1d4435a85e7026d 0x2be209cc74f0f32) (w 0x23da09dc3910b26 0x12c42f18e010876 0x1a4c64d85b30b76 0x5064e886710ce6))))) (q (q (q (q (w 0x1f6a0a1c64701d5 0x164409d41458c8e 0x51e04d82ac8277 0x1bb20a4c6470f6d) (w 0xa7c152827d072e 0xc8c6f88e90829b 0x28d209dc13b064e 0x640a4808f142a)) (q (w 0x240c32588d88293 0x5462a58a04829f 0x8f44d483411479 0x267c322890282a7) (w 0x164411e86491116 0x5662c9823b046e 0x5640a9899f029d 0x8dc2c8823d0032))) (q (q (w 0x23620a7c5930476 0x564373888b0c9e 0x53c2cb85910032 0x54e761884c829f) (w 0x108c19f847b08c1 0x384313811e82b3 0x3846c38a148307 0x2e8a0c3c01917ea)) (q (w 0x620d5c93302e2 0x192c39441ad988a 0x60c08c8487035f 0x189c114418381c2) (w 0x21bc07081830b62 0x29742c284088307 0xb6c0568ea50e32 0x53c00c809914aa)))) (q (q (q (w 0x384230847908ce 0x1e7a0d8c1830a8a 0x10f20dac3070b0a 0x60c00c80990362) (w 0x28a40da82a68363 0x2640d883f100ca 0x38423081830032 0x23940d5889e8363)) (q (w 0x60c03282da836b 0x289448741b78032 0x6dc39b41bd91e2 0x1cda0d8c1830362) (w 0x60c0d8854907de 0xfbc5a1813e8307 0x152436e814f09e2 0x83479c41b187de))) (q (q (w 0x7467938018836f 0x56c0db8e7912b6 0xe2407541e18392 0x1840db8a2483df) (w 0x74c51488f1121e 0x21c34e85450032 0xaa4516833c846f 0x168c271879f113a)) (q (w 0xca441186751492 0xbfc0db8053037a 0x21c1c48641046e 0x116c109856e80a7) (w 0xbfc0db405380a6 0x124c2348052837b 0xec404381ef0922 0x333c2308479071e)))))) (q (q (q (q (q (w 0x18441e40539616 0x1b640f0808d036e 0x21c24980530e92 0x118423c838f0762) (w 0x6f40464053999e 0x1adc3a381e1046e 0xe2432080530dfe 0x2c2c234808703de)) (q (w 0x11842488493199e 0x14e23c838f0762 0x11e424886ad1d0d 0x6de2e08018810f) (w 0x6dc00c84391429 0x14c043838f08ce 0x6c423c838f0762 0xa408f818701f6))) (q (q (w 0x396a029c18301c2 0x21e118822f045a 0x14c0438329163d 0x3840c18029023e) (w 0x9e01389a480a7 0x14e02980e101e1 0x21f2043c0270031 0x363a078c8850356)) (q (w 0x9c09141838d46 0x21bc4d240278412 0x2a8c02980e11dba 0x38401380530ad6) (w 0x67c2478053091a 0x62013c019029e 0x14c07081879dba 0x2c4c5a481e4833f)))) (q (q (q (w 0x38434c819f012e 0x9e01380530a9a 0x195c23c838f036d 0x38450986a51dc6) (w 0x14c013811d0a9a 0x25c17f81e4833f 0x1534352856b1dc6 0x2b412782848363)) (q (w 0x6c434f41b7854a 0x384013811d033e 0x25aa013c0530a9a 0x564050854d036e) (w 0x3840508c45021a 0x566029811d0a9a 0x67e2ad89e5095d 0x11e41c784911569))) (q (q (w 0x620d8c0e116c6 0x13bc667415982b2 0x6f60328b10836f 0x56407080870245) (w 0xe4c1f18478810f 0x3841f881868247 0x7860298087022a 0x14c09181bd07f5)) (q (w 0x61a091c1e101c2 0x21c08a812307de 0x4fc043c05301c2 0x14c070809d029e) (w 0x45655b8018813b 0x20da091c053010e 0x48c014801d0c9e 0x14c070809d0322))))) (q (q (q (q (w 0x2dbc311409d82b2 0xb1c11a82551ae6 0x89413f85f11cea 0x48e1c9885b062e) (w 0x25c21f844518f5 0x225441b850d0bca 0x32ec10f88870196 0x48c4bf8bc70c9e)) (q (w 0x118423c838f0762 0x384014801d199e 0x56401380530a9a 0x45404e8b63010e) (w 0xc2013c053010e 0x564013805387a2 0x21e22b8018804f 0x278204bc14f0731))) (q (q (w 0x53c377409d829e 0x4560a7895081c3 0x22091c14f0b0d 0x53c3bf4009829e) (w 0x7860a78526830f 0x183a0f2c14f18b5 0x53c22a41ef829e 0x84e0a785388413)) (q (w 0x1e4a09fc14f027d 0x53c4e64237829e 0x8f60a78d028477 0x379a142c14f1b81) (w 0x53c3ff42ad829e 0xb6e0a786e8858f 0x3120d4c14f0351 0x53c16440c5829e)))) (q (q (q (w 0xba60a78b528593 0x2cb2179c14f14b9 0x53c48f42ff829e 0xc560a78be0860f) (w 0x3c92198c14f12ad 0x53c28e4333829e 0x5be0a7816e866b 0x25821a0c14f1b21)) (q (w 0x53c50f435b829e 0xe260a7896886f7 0x37321c8c14f1b79 0x53c4c64399829e) (w 0xf3e0a787808763 0x19521e8c14f08b1 0x53c18f43e3829e 0xfee0a78dae863f))) (q (q (w 0x197220ac14f1341 0x53c0d34419829e 0x10760a789ea834f 0x4a221cc14f1e39) (w 0x53c5f84129829e 0x10fe0a787aa887b 0x175a224c14f109d 0x53c2f44455829e)) (q (w 0x6660a7819888af 0x68a209c14f0825 0x53c6ae41a3829e 0x105620a8584829f) (w 0xf043278f05110d 0x19bc24a88d5012e 0x132420d83c90d42 0x169474643c18556))))))) (q (q (q (q (q (q (w 0xf042dc80970bda 0xf0615584c90836 0x101c09884890265 0xc8c142839c8263) (w 0x193c45842858472 0xe141c1861e880f 0xe141c18f6888b3 0x1ecc09488b488b7)) (q (w 0x7ac40c808d03ee 0x11b604987b288c3 0x248c22681fd1431 0x148429688b50ff2) (w 0x11ee1c183810a0e 0x33545ec83fb1ae5 0x1a413e82cf1016 0x190445d4069862e))) (q (q (w 0x150c244c8b116ee 0x9b41f182248917 0x21fc18b83ed10b6 0x24bc04343e3880e) (w 0x7fc23087b30182 0x1c3c7a481eb03fa 0xe0c1ac8a770ee2 0x21e203887f070e)) (q (w 0x22f2060c525030d 0xf8c45c808716de 0x1524313833f112e 0x22d4203887f115e) (w 0x22dc32088bb0916 0x158a043c8b10c96 0x172445e85e308f6 0x1cbc3b5838714ee)))) (q (q (q (w 0xe0c24588b51246 0x11743bd43e38702 0x94c60d809708c3 0x3bbc1f383f30e06) (w 0xc5c1368b7910a6 0x22dc04383e31172 0x22c4320864b1176 0x352043c40710fe)) (q (w 0x152c60841938326 0x11ee6f7863087c7 0x116c28689bf0aa9 0x12ec0e987d68917) (w 0x74e203887f0962 0x2c82247c61107ad 0xe0445a844d0b2a 0xdda248c7d70706))) (q (q (w 0xfac245449d9e2e 0x22f4491844d0a1a 0x1a7c5bb86a1116a 0x22cc1c18381067e) (w 0x22c4203887f010e 0x1ccc767842a8917 0xc5c45c8a770ede 0xe0c1c0864b116e)) (q (w 0xe1e203887f070e 0x12442a781170b41 0x108c1c388bd0f9e 0x21fc2ff88b10582) (w 0xe1e2458087080e 0x2e4c7bb850716b5 0xf2440381d302b2 0xb0445983850706))))) (q (q (q (q (w 0x1a7404385ff1162 0x22bc2a6881903ee 0x1d445a840710fe 0x22f20acc48b070e) (w 0x20640fb8159009e 0x22bc03a854d116a 0x22cc458848b070e 0x22c20acc339010e)) (q (w 0x5660ac88bb0c82 0x21fc127846d0549 0x22c432588b7080e 0x2e020e9c8af10ca) (w 0xcc51488bd04d2 0x22d43a486b902e2 0x1d1439888651246 0x225c04388b308b2))) (q (q (w 0xe0c1c081d302b2 0x22c21c3c40710fe 0xe1e1c388b70c96 0x1244100811703bd) (w 0x114c0ad87f91162 0x248c3978a1d09ce 0xe141c18381116a 0x21c4598159112e)) (q (w 0x21fc1c3881903a6 0x151c24441df880e 0x77e1c3881903be 0x474381850515bd) (w 0x151c10281e31ad2 0x139c0b387f902b6 0x287422c8819070a 0x77c03e842b0e5e)))) (q (q (q (w 0x22cc1c1838103a6 0x21fc0ac8897010e 0x26d41ad4387880e 0x31b400c88bb1bf6) (w 0x12443208201022e 0x141c203887f1162 0x116440c815b09c2 0xe1427381670ff2)) (q (w 0xe1c45a845b117a 0x21c4598159112e 0x1f4215872f143a 0xe0c1c081d303be) (w 0x3a82043c8b10c8e 0x93c537415986ae 0x74e4a28e9882cf 0x15ec75d81950445))) (q (q (w 0x92417941df849a 0x9443be4381850a 0x176414d84408707 0x188c1eb83f70d0a) (w 0x170c5a3838d071e 0x1a7435286a31c7a 0x31543be858904be 0x1dea1c2c383062e)) (q (w 0xe1434f438788be 0x1e7c3058774880f 0x1fea220c3170fe6 0x2c4e9839502aa) (w 0x151400783b10882 0xc5c62a8385080e 0xe0c3be858904be 0x252407181c0870b)))))) (q (q (q (q (q (w 0x8947078d7d0586 0x2ea41fb840f0ba6 0x3cea071c5ff0d06 0x35fa0dbccfb036e) (w 0xe560df81c1041e 0x17b40b785b90c75 0x3fc0db82bd072a 0x1024777805900ca)) (q (w 0x2ec071800b14fa 0xc5c2a38545001e 0x93c1c1858904be 0x48a02cc77d070a) (w 0x17ac5bb81ef071e 0xc5c15e87c30f22 0x3dc3be858904be 0xe3c5bb81ee81c7))) (q (q (w 0x164071847900b2 0xe3431140e38016 0x214c42085c3036f 0xc5c07180651dde) (w 0xe143be858904be 0x8e45dc863881c7 0x17fc11182830586 0xe141278383062e)) (q (w 0x2ddc07180590efa 0xb0c11141ef80b2 0x1a1434f42838be2 0x7bc07b841107ae) (w 0x164071828316ee 0xc5c3be8383070a 0x10e42f5812280b3 0x3dc12583010f22)))) (q (q (q (w 0xc5c20880971836 0x3c345856c81c7 0x2db401c41ef8d46 0x1fcc0f781230d4a) (w 0x2c3cf847901c6 0xefc1e183f707ae 0x216c07b8097074a 0x16418b841108ae)) (q (w 0x38e0e080ba8073 0x38946ec8e230d3e 0x117c30584930dce 0x1dec239841301fe) (w 0x104422b80f70d4a 0xc5c01c85ed0be2 0x88c1f8866a81ff 0x8cc6b985c30056))) (q (q (w 0x216c07b83170bee 0xe41c780590822 0x34ba0e0c0ff062e 0x10d42fb82a30466) (w 0x70400582c307ee 0x164208885b01ee 0xc5c01c85f1071e 0x28ea01cc03301fe)) (q (w 0xf9404b40ff8f7a 0xa341ba41c1874a 0x198c33541ef85e2 0xc5c69a82bd0246) (w 0x34f2178c03300b2 0x1c01580290cca 0xebc33583670f86 0x15b41ad83d71a6a))))) (q (q (q (q (w 0xc5c35289fb16da 0x48a178c2f100b2 0xe34091c2f11a6a 0x3fc0e08b9b100a) (w 0x181c0198059062e 0xbcc0a78b6681ff 0xb0c14a8d311c3e 0x15b42af81830d4a)) (q (w 0x151421a83ab085a 0x18442f885ed1736 0x19407f838f0726 0xe402c83170c0e) (w 0xcc1c9862280cb 0x3fe01c80650ba6 0x25c20d84170245 0x3fc032803300b2))) (q (q (w 0x174c01981b680b3 0x62091c03900ca 0x151420c814f8536 0x1942e9812300b2) (w 0x18ea02cc0ff0072 0x35ca091c2350b76 0xf5c2d681230712 0x19414880ff00b2)) (q (w 0xe618b80390066 0x307202ccb770941 0x19614582870bfe 0x2ddc31d882b0cb1) (w 0xe402c84790d3e 0x1ef4534405987ae 0x2db207fc54500b2 0x48e62a825515aa)))) (q (q (q (w 0x15840b7869b1cd5 0x17fc0f780bb072a 0x1a9434f85470246 0x11e417384a101c2) (w 0x2c03080570f3e 0x15e07f83d7000a 0x1862ff824f0515 0x1084070c16f0175)) (q (w 0x313c2dc8183812e 0xa1c1198291051e 0xe4030802d0a8e 0x6dc1238330836f) (w 0x12843f983490686 0x3fc1fe879f08f2 0xe402b806100b2 0xb1465e85c680c3))) (q (q (w 0x60a0dbc949126e 0x15020c1c02d0a8e 0x38e07185610372 0x38a06dc54701b6) (w 0xe3406d87c301b2 0xa441478a930306 0x91c14d81b70512 0x184003894900ca)) (q (w 0x15c1fe80590a8e 0x361202bc03901fe 0x16616180970b72 0x1dcc41d81710cf5) (w 0x94c4e488490e4a 0x39c415140618fe6 0x15142a380ed1a46 0x361429a80970aba))))))))) (q (q (q (q (q (q (q (q (w 0xb0c12a80970b72 0x1d4030800701be 0xe43e184a116da 0x141c2a3869d0c32) (w 0x1861a785350aba 0x2ea032c64f006d 0x3b4c03240db8a8e 0x11e40038cbf01b6)) (q (w 0x150c0ce85450bda 0x2a4c69180a481c7 0x14d40b7806100b2 0x32fc09180db00ae) (w 0x252406c80df0586 0x151c2a180070016 0x1f0c17381a30a8a 0x38c2508b6d133a))) (q (q (w 0x1662ae869d0bda 0x15c1478c1b0305 0xa5c2a1834f0b3a 0x5bc5de40578346) (w 0x382030cc1b197e 0xac1a340a58a8e 0x33d42dc83330b56 0x151c2a18061014a)) (q (w 0x2db44ce82e70a8a 0x1fcc02b855d0d3a 0x1f0c173854507ea 0x157434e8b6d133a) (w 0xe42f680e30942 0x38202bc0590a86 0x1f0c25080571522 0x17b42a3855d01c6)))) (q (q (q (w 0x221c16c87f480af 0x2c2202cc64f13ba 0x16443e87f5094e 0x1c14367864f13ae) (w 0x3ac516808d06fe 0x186159833080b3 0x2962dd83270f59 0x62070c2490011)) (q (w 0x38e36b80e108f6 0x6240c08f170f3d 0xd941b480e30582 0x281a071c6fb0ae6) (w 0x3ba436340ff849e 0x6b2091cbdb07da 0x2c64165418380fa 0x1bac1cf830a836f))) (q (q (w 0x39741938b790496 0x16f40b741b9978e 0x2ec26b86770aee 0x706196869d0a8e) (w 0x270a0f7c64b1c61 0x9147938c4504fe 0x8d415282a30f2a 0x193c01842458466)) (q (w 0x640558f970493 0xa1e0ed852e84ab 0x23c103824519d5 0x55a01ac233006a) (w 0xa9413281dd03ae 0x8cc34e84750cee 0x21b460a4157865a 0x90c72141d78032))))) (q (q (q (q (w 0xcb400c81d703bb 0xf5c20a859a83af 0xc141e487d109a2 0xf5a103c32d0d3a) (w 0x9162dd86630b0a 0x266c133801f15a9 0x13441228c15048e 0xcb40ee854d02ae)) (q (w 0x328200fc01903ae 0x55e1a988ff074e 0x75e1238f671335 0x77635d85ff1829) (w 0x90c18582c1063d 0x772122c233046a 0x81c0eb81dd8b0a 0x7c2a7801904aa))) (q (q (w 0x2a2c3e886ba83af 0x7c19682551a86 0x81e00c81d710da 0x33c46db849d0a5d) (w 0x95435d8233046a 0x26404f81d710da 0x7c2a78207086e 0x84c1b9401f8032)) (q (w 0x259c2e886950d26 0x134426c829f140e 0x7c18283c91286 0xcb411982350d3a) (w 0x7e00c81d710da 0xb405d820f0381 0x77200fc01f0a8e 0x7062a3800f04aa)))) (q (q (q (w 0xc9c1258ab30b5d 0x720ebc5bb0d3a 0x2ec0e081d700ca 0x397a032c5470a8a) (w 0xe4000c001009e 0x9542a3800f00ca 0xae400e40bb8372 0x19603280bb01d6)) (q (w 0x2ee49e8afd0fa1 0x2dc26d8495030d 0x96c34e83051ab2 0x61e00f80650176) (w 0x16120e0c61112cd 0x1a7418281c1030e 0xe3c66485dc830f 0x7040c38acf0ba2))) (q (q (w 0x77634e8305091a 0x7744a1829f0bb9 0xe3c2468acf0ba2 0x35640c384570382) (w 0x1a74182801f00ca 0x1f441938c1483bb 0x115c0ee84db079a 0x1a741828d59030e)) (q (w 0x30520c3c065003e 0x7c0328d5908ae 0x15344dd804e83bb 0x1f4c2868a2f0bca) (w 0x193c4ee8cbb110e 0x7742c285af0736 0x7c12a81b9142e 0xc4c0c3801d00ca)))))) (q (q (q (q (q (w 0x199c247825b04c6 0x27740d9888683bb 0x1d34103c01d0c9e 0x1940c384b103ba) (w 0x223a0eec1b904aa 0x16ec22b867118f2 0x6cc3a78c150f32 0x1a7444388950a1a)) (q (w 0x7743278d590962 0x7c12a81b9003a 0x16120eec18700ca 0x17fc160889112be) (w 0x47c378830e84cb 0x189c00f83270586 0x15940ee80650a9e 0x992133c1dd064e))) (q (q (w 0xc9c2b242658b4e 0x324c12280188513 0xa241cf854d0466 0x7c6ac8267064e) (w 0x19c4032818703ba 0x9160ee83270d3a 0x91412f8c8b0031 0x7760ee832704ce)) (q (w 0x9162868b410365 0x2772133c31716d9 0x30520c3c18710c6 0x1a742f28cbb04ce) (w 0x2b8c30c84bb048a 0x743c7801d0d3a 0x95400f81dd10c6 0x7446f81b9030e)))) (q (q (q (w 0xa1a00fc06510c6 0x7fc47f41878136 0x7760fc879a8373 0x34e2122c27f0031) (w 0x17fc2b38181062e 0x46608c894d07b6 0x178c3468ac7164d 0xa1e3d18d9884ab)) (q (w 0xbac13a80e5199d 0x9d615b81f1061a 0x2252070c28501c1 0xfac283850d043e) (w 0x12c43278cbb07b2 0x12945174285803a 0x1534142801d0c9e 0xc1a142ca351302))) (q (q (w 0x1a7418b81551c5e 0xa262a5801f0a9a 0xa243f28a0b1bed 0x3e44c0801f050a) (w 0x1a7425884bb146a 0x3e600e854b0a9a 0xa1600e854711bd 0x742a380f911bd)) (q (w 0x15347ce40f98032 0x2f1a07cc0f9003a 0x25a07cc0f90a96 0x3d4402c428b87fe) (w 0x28c418980d90bb2 0x19dc1a3822f04e6 0x1f0c2dc84ab0f22 0x13d427c8473012e))))) (q (q (q (q (w 0x177c2bd83e709d6 0x1a74167831713ea 0x19c1fa81be80b3 0x254100817b1526) (w 0x64138806f0a9e 0xd941b4835a80cf 0x3d1462e406f92aa 0x33e42a68d1681b3)) (q (w 0x26cc3408557186e 0x364383870d0f32 0x143426e83590de6 0x345c61b427185ca) (w 0x16547a4428f8aae 0xa463ab870f0aa2 0xf6427084a91841 0x3a0c027854d1132))) (q (q (w 0x3ac1488359114e 0x26fc2a885950a1a 0x167c6f842918e9a 0x27fc2378870852b) (w 0xa547328aaf12aa 0x253437d83db119a 0x13742ff835306c6 0x1d5c38782911e92)) (q (w 0xe2a148c5510b2a 0x235c37087db0986 0xa5604385510972 0x19e414a8271009d) (w 0x15341db859905ee 0x155c682844f1a2e 0x15442ca82910ab2 0x56c42b42718a1a)))) (q (q (q (w 0xb044048cbd06a6 0xa5615788da8523 0x3aa14bc5430f75 0xa8e3e2829b8c82) (w 0x5662d082a902b1 0x141c4a78647043d 0x1ed42ad85590962 0x150c2a58e330a92)) (q (w 0x1cd47b8855a855f 0xa5c15780ea8567 0x5643d742af8546 0x5847228b6b01f6) (w 0x1ae43d887a90f4e 0xa8c15787570db2 0x152c71980eb052e 0x12ec2ad41598a86))) (q (q (w 0x5b42418c0c82c3 0x40c59281cd02d2 0x1fc440187f70fde 0x1b6438780eb09ba) (w 0xa5e043855b0eae 0x7b60f6850313ad 0x3d240ae815f06bd 0x387443e8b25039a)) (q (w 0x7b445088171072 0x3a6c327870f052e 0x1b642a580eb0c96 0x576043855b0eae) (w 0x1f543e485030fa5 0x192c3278e9b02ba 0x156c3ab870f0db2 0x576075854b089a))))))) (q (q (q (q (q (q (w 0xc9c63a825f0739 0x7b604383a082bf 0xdfa12fc2b50c09 0x33e38786b9019e) (w 0x1b3214bc4d502dd 0x80c70842a3849e 0x14344db8c5c855f 0x66614b8198856b)) (q (w 0x15d42b885310f79 0x2eea0ccc20f0332 0x21c35842978a8a 0xb9e0438bac8597) (w 0x1c6a178c0870e2d 0x21c4f44305810e 0xd0e04386de865b 0x1e0a1afc0870d51))) (q (q (w 0x21c0b54367810e 0x596043816482d7 0x1c821b9c0870989 0x21c0234375810e) (w 0x1260438048808f 0xb72001c0870005 0x21c6fc42dd810e 0xe160438b568707)) (q (w 0x4c21c5c0871595 0x38c4ad4087810e 0x4c62c680ea81c7 0x7d21cac97b01d5) (w 0x1a9405a41f5838a 0x33608e80cc816b 0x2a7a1d0c69d0815 0x52414443b1846a)))) (q (q (q (w 0xede70b8d1e8513 0x40215bc2b71049 0xfbc09f410183ea 0x3bda09fceb71686) (w 0x7ac7818eeb087e 0x2254035888683eb 0x1ae447887d0fea 0x4fc2a485fb1cf5)) (q (w 0x15245a7813f0452 0xf0e32580ea877f 0xca426543eb8672 0xfae1f5891687df) (w 0x291c11183a11671 0x641948963073a 0x22b426583ea87eb 0xfae00c832907ea))) (q (q (w 0xfd678c87571651 0x40c72f88d1049e 0x1fac72c801911c6 0x20bc4ee83eb03ee) (w 0x150c47f85490a96 0x39cc55e43eb93aa 0x2c8c58543f79a1a 0x18342bf832307ff)) (q (w 0x10264c98018880f 0x102e07182c1061a 0xf6c4aa81890231 0x217c13b828d0b0a) (w 0xca419083250c72 0x2343f580e30816 0x46616081c503e6 0x1f4146ca8b0031))))) (q (q (q (q (w 0x2d544ef43218396 0x1c7213dc9cf04f6 0xa32205ca9300fa 0x257c0c589c908de) (w 0x20ba207c95b0582 0x1c14367840f0642 0x256c1a9815b06fe 0xc32190c2771012)) (q (w 0x103e16086d70e46 0x1bc0818953101d 0xca419387eb1cb2 0x238c2a488f313aa) (w 0x284c47f833f0c4e 0x2051c0a311a2 0x23cc47180a31bca 0xb04468833f0a92))) (q (q (w 0x1f0a000c019038a 0x2a2c2c28d0d1906 0x16c36888f3143a 0x56c4e481c91672) (w 0x3ec4c9895b1bb6 0xb0436b830d1bca 0x40c47140a38032 0x256c1a9815b1c5a)) (q (w 0x217c3f5826f0696 0x27541918329064e 0x6416080a30626 0x34449040018002) (w 0x32f43f58a4905be 0x76408b835300de 0xc3420782650496 0x17fc16087590dae)))) (q (q (q (w 0x28e2a388ff07d6 0x63c0c58d390bfd 0x4417856701aa 0xc9c191885f0642) (w 0x1212125c31313aa 0x1c8c4e48369031e 0x996160811b023a 0x217c13281930495)) (q (w 0x20bc4ea8323064e 0x63c53241938002 0x64c2d386d71392 0x61608001105e) (w 0x1b5c0518a031391 0x20bc0f582c10b4e 0x6e2051c0010232 0x45c24287eb16e2))) (q (q (w 0x35452c8b5500ba 0x46441782c106a2 0x23fa02ec0a30002 0x11bc08e87eb19be) (w 0x203c4e481f903fa 0x1740be818f0316 0x60008119105e 0xb434e8a611d0d)) (q (w 0x8cc18882e1066e 0x8c30b80db1ba2 0xa7202ec0070042 0x28e6cc87710e1e) (w 0x3834051804f1159 0x84405387c10f72 0x1d40b7856f03d6 0x16bc02e866d0b72)))))) (q (q (q (q (q (w 0xb42a385790b0a 0x3ac00785430a8a 0x36c6e88313004a 0x1c01080230c2e) (w 0x29e03c86ba8147 0x1c41088f831cd5 0xb42a380a7814e 0x25d208cc00f0a86)) (q (w 0x28c2d881190652 0x942a385431812 0x374418882e10036 0x84011861701b6) (w 0xca405340a3800e 0x3c051803900ba 0x151c2a18c09005a 0x374418882e10036))) (q (q (w 0x84011861701b6 0x16bc4ba401b800e 0x6c1ad826300ca 0x3744188861705c2) (w 0x1c01180250042 0x53200dceff0a86 0x53400c405d84a6 0x28e129801b0a8a)) (q (w 0x6c1298b7d0acd 0x17fa051c0190146 0x150c05185851152 0x11dc23740a78036) (w 0x9340538cef12ba 0x151400d80a30032 0x185a00dc0050a86 0x25d2010c021049a)))) (q (q (q (w 0x6c3be869f0d4a 0x1c0108025049a 0x934152824d140e 0x186404440218032) (w 0xcec026833c8113 0x21e00a8086809b 0x3bba051cd5b1db9 0x113421340a79b52)) (q (w 0x53613f8b1c8233 0x25463e868918ad 0xf8c0a683f30322 0x1a744ca89ce829b) (w 0xb3419384008323 0x6e67678b068327 0x29634e81930149 0x7e617682e105d5))) (q (q (w 0x18e20fec6bf0031 0x62125c229044e 0x3afc47c409b8136 0x98e67e8018849b) (w 0x62132ccdb0031 0x2e1c215427f8b9e 0xb7e5978018859b 0x592118c2310495)) (q (w 0x1194339424b8102 0x1a7400e80eb0646 0x341432383c885c3 0xbb63ef8e590fb6) (w 0x2b8c4c18c9b0fc5 0x64400c43118d3a 0x5144ce8df10643 0x19cc3ef8e590622))))) (q (q (q (q (w 0x12c4682869d05da 0xcec32582948677 0x3e43e5433b8fb6 0xbb418885070de6) (w 0x341425887df1cb2 0xcee3ed833b0faa 0x10a452c8db90279 0xc4419d83e3933a)) (q (w 0x10434e867315c6 0x1f7c72c82ed028a 0xcee3ee84b11a0a 0x16e411b89e70b09) (w 0x13ac04e880703f2 0x5144ce833b09d2 0x19bc3398ae30622 0x12c434e8e5905da))) (q (q (w 0x3a5a176c7df1a0a 0x8ac02743118742 0x1f743ed87cb0677 0x1e221d0c2ed0fbe) (w 0xa5413889f507aa 0x1a7430684a50c96 0x14343ed8d050962 0x51417687df0fba)) (q (w 0x3e41d0854d0fb2 0x15621d0c0410742 0x72218cc3590632 0x1c1436781cd0496) (w 0x345c18c83751e92 0x1f8432584a7052a 0x1f6c3ef84b70f9a 0x1043e585490fb2)))) (q (q (q (w 0xbb41ac83a10a96 0x92e3ed878f0faa 0x56c0c4851b1371 0x31dc68b87e3197a) (w 0x1f6c32584a7052a 0x1f2c2a482ed0fbe 0x18341d0854b0082 0xb04682869d0962)) (q (w 0x19ca125c24b028a 0x4f414c84f714b2 0x92c3c742ed8d3a 0x1b943bc424b8fb6) (w 0x2a9a18cc0eb003a 0xe8607589070262 0xdac18cc3190031 0x153c00e862701d6))) (q (q (w 0xb8442288a90292 0x92c25d84b11a0a 0x4ac0e444019cb2 0x1c1438386cf0d92) (w 0x4c474283631e92 0x189c1888cbd02b6 0x22a40a4854f1cfa 0x19e400e80eb1a0a)) (q (w 0x92c25d88d30a1a 0x341417088450802 0x4ae12584bb0962 0x6218ac1970629) (w 0x1524454840180ba 0x39641b5872a881f 0x3ac0af82e1108a 0x341412584bb003a)))))))) (q (q (q (q (q (q (w 0x8ba208c69d0962 0xc4465e8195032e 0x104433c840f0827 0x1a740af88450256) (w 0x7407584b105c2 0x365c682824b0976 0x152c779412b817e 0x208c1e483e2881f)) (q (w 0x183442289b50823 0x1a7400e80eb02be 0x1c1c368812c882f 0x1bc74283631346) (w 0x2ac2a7881d0c4e 0x18344228cbd02b6 0x74160869d02be 0x341420b8e5901d6))) (q (q (w 0x92c25d88d30962 0xa443838afa825b 0xc347428d390626 0x7640be818f0ace) (w 0x17fc286812d0316 0x211465e80ab11a6 0xb0434e815f0c1a 0x105c72c80eb003a)) (q (w 0x12c4682824b0976 0xc4c30c8cf6825b 0x1b5c3d28e850ec2 0x4b420984f70312) (w 0x211465e84171cb2 0x3ac30682c102be 0x1a7425d80ab003a 0x4ac1258d050962)))) (q (q (q (w 0x100c241838a825b 0x2f3c0da818f8e0a 0x24cc0b884a30d9e 0x12f447a884b0206) (w 0x6d644f88e5096a 0x235432583210529 0x4ac68283c9025a 0x1a74258860d11ee)) (q (w 0x4b4682812b003e 0x1e3406487488643 0x20040578a4910ce 0x23fc1ac88e511ea) (w 0x11cc1458304815f 0x19dc33986e30b72 0x32634e83130636 0xf54704890b1a59))) (q (q (w 0x641018a5e8517 0xcb41af87b50026 0x300c0ba817300fa 0x138427384250856) (w 0x1c1450b89bf0516 0xa5405780c918ba 0x212c25284a30c96 0x239425a84bd11ea)) (q (w 0x153446182f7113e 0x183447b81b51042 0x235400f869d0962 0x23fc682824b0256) (w 0x235446f812d0642 0x2c042644013825a 0x94c2b340af95a2 0x13c0b9ccdd03b2))))) (q (q (q (q (w 0x239446a864b052a 0x2bc47f8cbd0672 0x1a74258860d11ee 0x4ac00f80130582) (w 0x87a009c12d1a0a 0x4c46f40af8822 0x272009c12d11aa 0x5d610f87850b72)) (q (w 0x1c143678ecf0399 0x5d41f58c5d036b 0x12c432582950192 0x23d4425812b1a0a) (w 0x208408184b5097a 0x235412580130a96 0x2352101c12d113e 0x80c443428b8c9e))) (q (q (w 0x38b2101c12d0516 0x56c0c483131942 0xb042098cbd0dae 0xa2e1f5854b1042) (w 0x40c05788f711be 0x2354125854b1042 0x4ac10182ed025a 0x4e2588d050026)) (q (w 0x237a095c69d04cd 0x1a74101801302be 0x4b446a8d050962 0x80e50880188027) (w 0x4b609680131de6 0x4c09680f91de5 0x3bc4367818e8027 0x4b608181ab1266)))) (q (q (q (w 0x271c46e80ff0031 0x1ff41b1851501d6 0x56c09888a901ff 0x57c1888845197a) (w 0xb8446988bf11c6 0x3c258869d01d6 0x6c16885430a8a 0x57e51a86470026)) (q (w 0x1a7413e8b051f29 0x1c141438e94831f 0x9a41a9837f04c2 0x36c0718955063a) (w 0x67445f801b0af2 0x7447080eb11a6 0x4c0af85450a86 0xe47c281aa8497))) (q (q (w 0x57c44d89750946 0x1514467854703f6 0x6ae009854311e2 0x3c4908547009d) (w 0xce42a184bf11e2 0x12fc0fd81030356 0x6ae00985470496 0x7ee00d806f01b5)) (q (w 0x92e2a1801d01d6 0x128c1fb8ef1009d 0x3c7678039094a 0x150c032824b0a8e) (w 0x151c00785070d76 0x99e009854302be 0x129436a87310599 0x92c7678039039a)))))) (q (q (q (q (q (w 0x84435d854300ca 0x150c25882670ade 0x36c2a3800f005a 0x4b2108c15f0026) (w 0x231441f88990946 0x12d425e85450422 0x6ac032824b0206 0x4b6009854302be)) (q (w 0x3b3c0648f3d0399 0x239c479889d1cba 0x3c258812d108e 0x92c08184b5097a) (w 0x57c2a181ab00ca 0x193c43e40c98026 0x32ec1ec80f0825b 0x92c01c864f0946))) (q (q (w 0x3c35d854300ca 0x1d45e385430a8e 0x19412581030192 0x6ac009815f0a86) (w 0x19344be856e8193 0x3242a380db005a 0x326009815f0962 0x36c1ad8f171979)) (q (w 0x6c30682c10bfe 0x3c62a180650d3a 0x151c007804f13b9 0xce42a180650496) (w 0x150c5e3826781e2 0x12c40d580c901e2 0x1fa2064c15f0026 0xa1e3ed81ab8c82)))) (q (q (q (w 0x8443e942958192 0x1f743ed864f094e 0x1f642a387cb0a86 0xa5400985450192) (w 0x3243ee829504ce 0x57c00985430962 0x1932108c1f30193 0x7ac2b7821102be)) (q (w 0x151c258802d0192 0x2ac0d582118026 0x73c3ea41ab8192 0x1f9407880391d9e) (w 0x128c32584a70062 0x141c055815f0c9e 0xb406481eb0ade 0x1f2c2a187dd0962))) (q (q (w 0x151410887d90a8e 0xb72009c1ab0026 0x5b438786d90d86 0x3260b08b250eae) (w 0xcda078c36d12a9 0x3544a3830d04ea 0x3c43fe895301f6 0x25cc130827111c6)) (q (w 0x4c2a7881d0c4e 0xb04469819d11c2 0x17120afc2d101d6 0x143c068855706a6) (w 0x238c1ec842f0ffa 0x25cc130827111ba 0x3ac16088e10026 0x674469815f008a))))) (q (q (w 0xb0c08f404585a2 0x6476c8c391bca 0xe2a068c9750626 0x120c06881330772) (w 0x142c28486c10e0a 0x1bcc36986cf164a 0x242442c893502e2 0x4c3208e37121e)) (q (w 0x11408182d10a9e 0x4078880c81a3 0x190471b804f12a6 0x40c06886270672) (w 0xb44009854f13de 0x9e407b40d1808a 0x1bd448283fb0bd6 0x78c0050a7e)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1135009922716500082),(1,1825612476385536330874805383479311),(4,98967590600839),(6,17248256028),(7,16980386015),(8,80274013634694),(9,14966521945),(11,1117019716348928135),(12,174),(13,123710024900743),(14,1491030),(15,1121518917392867442),(16,129207717257351),(19,14161666199),(22,15101321425),(23,47832581431314),(24,12214255649),(25,2072801),(26,4422015956667104354633967406760050),(27,123707273224246),(28,1058472921126355058),(29,120409073991835),(30,1121523315909451977),(32,123155503128600),(33,9150625516330956275847),(34,41210611681270760764834514401151418393),(35,309515236545769524621889232925),(36,14351832620417824284678),(37,932341340871843987),(38,1414163272303001611),(39,5829734127279257632800),(40,309514329630138465305336471574),(41,1490977),(43,76170850049420917630279794),(44,22747239882981133955112718180882820418114113749106),(46,69823066983576950551928947),(48,562081301574764766021884788850),(50,9187491981233692680306),(51,4746638511797748881335166994423947),(52,8671010148973964288114),(53,5111746643765315411758913308508191),(55,65893357075531958716514418),(58,15101321294),(60,86871620321313),(61,140750978490512),(67,209530010150096005081318533518633598901057455961227273),(68,124252666609747),(70,86871888511009),(72,1117019716349010086),(75,14228750536),(77,10671480967),(78,139103053766856),(81,4503207492083601522874104759304330),(82,75264155671176054236848243),(83,1058456975187476648),(84,127006143873207),(85,704545),(86,113811198943371),(87,76473745573595479367024754),(88,65288783350142316842197135),(89,9335174024612338540658),(90,1121520014421336178),(91,127008157278374),(93,626472924144758563744095862898),(95,942113),(96,76473745623136726280667336),(98,9445746397716004675729),(99,708186330525489717430808944659),(100,1115169304108169202558442007937498676564533270),(101,141299459285046),(102,9482468727634087108743),(103,1072090532096617398152890499104),(104,41210611681270760764861566236223602713),(105,36272091640008665855344691),(106,842273745968218226),(108,11806956639301738651680),(109,123710024679538),(110,96218878566539),(112,1121499123834781831),(113,842273747042017394),(116,927841585306673206),(117,1523798),(120,76473229100784714691731570),(122,1103506163989913714),(124,122607761612889),(126,1441253593973219360),(127,571983612262040207272490688538),(128,554663030772336848386302378015),(130,100066162573335),(131,16643981427),(134,8670902060383414247575),(138,8191331766408306016398),(140,549711573879402146557249970190),(144,623997044066183301240246247457),(145,9298217483321558556807),(146,579425459663898567308504809606),(148,9187491980680044454033),(149,75264303281179433580699762),(150,102266795909178),(151,8080493645739030790198),(152,86322065752150),(154,1067480117562171565),(155,13577366647034503503951),(156,7160324490651575010192703099625532),(157,9187518993483393589420),(158,1121511768487010418),(159,14698537099),(160,348491185613331860423144533977975464591392),(161,1523827),(162,10201489432),(163,1040427732599824519),(164,15503450227),(165,1441184320109928477),(166,9482684920207410192523),(167,11476983951),(168,986391133402873998),(169,8264852994036614610977),(170,9445854491254625575026),(171,623989486545600564960034553917),(172,8228234247457905778832),(174,4523519615572336181932372437622816),(176,12986944724889504055321),(177,8634089659018379493490),(178,15089702383366206349318),(179,127005875363855),(181,14942272545964605792262),(183,123709890822301),(185,38386002190218445359843468107060084794),(186,9335174024612539990130),(187,4685746704750458405027620873273398),(193,80273610948623),(195,581899222978442745702012502130),(199,75264303245146786324979887),(200,76473561142187387312791725),(201,9335174024612808155305),(204,9445746397715132293273),(206,124259444605014),(207,240186967199498103152342990870),(208,14020966716625668972576),(209,8523409194577598709928),(211,6899906538517992513686),(212,9187491980133442781341),(214,80273879416966),(215,1035908187906162775),(216,9445854488504974336151),(217,12987070831177367224352),(218,11843850127442916401174),(219,77380587498729549807632499),(220,571983610085157767337612664858),(222,113813077876875),(224,9335174021863693820018),(232,102815814008966),(233,74961924229784845294100595),(235,9187519002830651711657),(238,1441184320109912089),(239,71032730817071915745009831),(240,121510733349021),(242,136903761952921),(244,55),(246,2028456387322359838346022978994186),(247,1035914785915068449),(248,100617462112370),(250,9445665307080028028961),(252,115461137539186),(253,68010305583067300923506802),(254,15503843463),(257,123157584535648),(259,106394770294006895184904224),(260,77379554490087314971754653),(265,139103053611165),(267,1589839391898402848),(269,10588994080701988208666),(270,477436539572674570),(271,1139547609688113266),(272,12684992654),(273,91819019944070),(274,94018043199622),(275,98416089710726),(276,124804368777350),(277,37782510941182860168790047),(278,92918531571846),(279,95117554827398),(280,9298275986130812846194),(283,98968060395688),(285,76473081472792229632860314),(286,123709286916241),(287,194621209362531),(288,102816485367922),(290,15771984011),(292,12214525985),(293,1013432522980081750),(294,1035951070201561121),(296,15503515783),(298,7464560635917674467344367366185039),(299,626472924034087127944053293170),(300,1035927981128999046),(302,11585118278274758623263),(303,6863017558367844589683),(304,16644923619),(305,11342585991),(306,10671505551),(309,1153060607593226421),(310,1017933924591100018),(312,4746655842957007361353084870336603),(317,8523238035801391882399),(319,123705729663121),(321,68312167945452498931728498),(322,122607761612896),(323,16644243480),(324,9187537021628348489887),(325,2810232853475219172136630028624894227348979734),(326,15772115086),(327,7140032168159245733044115817029664),(328,8458346693065245050021560651055195),(329,8523220017003292156018),(331,9445746396615620690065),(332,136905640812658),(333,1523833),(334,11807051193449007480864),(336,11409866894),(337,8523220017003560591474),(341,1139547609687883890),(342,8523238036351483216022),(343,8191142586083542515857),(344,1035949973978701963),(345,1069686582993754852333218693134),(346,37782510941179011878289440),(347,9335056923873255006322),(348,129205167120553),(349,134155586650226),(350,134155586912370),(351,1116995523670302840),(352,102816619585650),(353,100617327632498),(354,102816350888050),(355,9335174027361318928498),(356,9187491980683265704093),(357,1841990940500246534),(359,9335174026812368273522),(360,2031731),(362,1058472916428152946),(364,563003285641297949),(365,9335174000970690699378),(367,129205167079578),(369,115461405974642),(370,76171514168235261365592097),(371,1012721393541430119660534218762),(372,1139514622124294298),(373,134154512908402),(374,75263860505274618786259058),(376,1787984033285242952),(377,98967590625448),(378,75264635128894884081279129),(380,126454038454296),(383,828762948831117480),(387,8228058599376662290546),(388,8265145767596154560655),(392,76171514118675878886400134),(394,9335038892432046751883),(395,129208120270962),(396,1040434879626526806),(399,8633913996644156039340),(406,1747451636638908488),(408,6936818041063652671602),(409,842272097640358027),(410,123709890977992),(413,47757181997695477261533215),(415,999901933895303246),(416,810744151738220686),(417,1769969634775760968),(419,842271545871089778),(429,981883686357368946),(430,7600959387707767185522),(432,842270998598623371),(435,36272091640008665385730100),(440,8523287577596651708530),(441,14942425704640249831496),(442,15053106169082507141192),(444,129206509232267),(445,9445746396615956226193),(446,113810057846814),(448,9187320822454533054599),(449,15052993577442018517068),(450,3689785710090689871906),(451,1121520566324584562),(452,75263971181233261386203250),(456,8080516178031825715357),(458,103915124400214),(459,15705333875),(460,851283145655648413),(462,102816686727334),(463,134705409581170),(464,76473229064756466757451862),(465,8375610030669062881418),(467,6936818041062914310258),(470,124808731189362),(472,1053967119858131113),(475,1053944579131539591),(478,12550758539),(479,8670960626971927199878),(480,5132066194594120588763097979568224),(481,1523815),(482,896308694488260742),(483,134705409843314),(484,139104933027954),(485,128103306305670),(487,139103321661585),(488,116562259992721),(491,1099002568523808882),(493,846779546565034098),(494,1013410532143898771),(495,896319142465953906),(496,827043686533867342118183862342),(497,5132066197616139976383142858915954),(500,1117019716348993711),(501,138553432170620),(503,1121523313090617497),(506,433329187750461813825162436630),(507,41875428490870181241535359303859560462),(508,70730351788228314701971594),(509,98967590600871),(511,981904029939859639),(512,8523323606393670393971),(514,16644178007),(515,9445854481905555513458),(516,6899911046515599270002),(517,23021081826471409064616211916017327294573575405594),(519,1008928926775574561),(521,623997043660336917224757764230),(522,626472924144799119783128162418),(526,9335173996571838972018),(527,123155772538913),(532,1139535512845320360),(541,3984965147614729855008),(542,69823657423518442399604878),(545,986392234793754779),(548,5192923322693632915526476530778226),(549,1040427732532715665),(554,9335174019113974956146),(555,1058472920589369458),(558,120410819158130),(560,1121520566727778418),(561,123159329751184),(563,123159598211216),(565,120410684416114),(567,842273745229897842),(568,55012581810496695578968118),(569,136905641074802),(571,15436898419),(574,1017928977057505394),(575,7343049349592778218679346689310730),(576,1040455772562448559),(577,1441184319908610073),(579,824242854582894678),(583,1099002568523849842),(587,1135043461982658740),(588,37222116291050888817349565011710836872),(601,127005875388566),(608,102816485294234),(611,101167352111270),(613,127005942538415),(623,9445854489054595588249),(626,12765583798203610259485),(642,8191142586633432572043),(649,12282290311),(655,874063048175385205299556876368),(663,71031291772857637833588850),(669,1139533315029967005),(681,1121523315976560841),(689,1139547610761887858),(691,842273746773524594),(695,1013430876934635680),(701,1058470171944280203),(702,1040455772629491847),(703,1121511768218574962),(706,15705358563),(711,127008761299127),(719,12550774955),(723,828762947421626482),(730,57128423450335020332531856),(731,8523224525002308313241),(735,128108541313192),(741,1121523865665069209),(742,4746653366775988855512702708203654),(749,8670987641972487217325),(759,65288156192370657376477319),(761,138554371817644),(762,130307833036972),(764,8523413688831578595462),(766,1360014),(767,1017933375104016498),(768,13578388964699202461728),(769,819754099772031030),(772,6369280797389296321101713841291323),(774,9445854480806043885682),(777,8191345281052122964082),(782,1392782),(784,9335174021861613166706),(786,1121520564580032626),(787,13893034119),(788,6936818041062712983666),(789,1013423729169260689),(790,7859263322892843270280),(793,1116979579208007713),(795,55917431253055030549536782),(796,9298276030114096889970),(797,1135043461982617780),(801,16644489331),(806,1013431422797365278),(808,15053083658781287170102),(813,113811198910599),(835,77682818814024367364964466),(839,37782289436121743336136726),(843,5801393134317497642352485331558432),(845,9445854489053589069977),(853,8486502186836680622214),(854,1121530462734835865),(857,224856839192610),(858,3481969),(859,3514655),(860,3547451),(861,9298194960923160199200),(862,6457081089160232771719),(864,3449113),(865,3547417),(866,819734302857355287),(869,1121498024323154006),(870,824250001945419890),(871,3383583),(875,842274297670066290),(876,3547423),(877,1044962120432017543),(881,222108060123170),(888,12282306727),(889,29319845736439718850330655),(890,8671010159418250674290),(891,67103463504789951357378695),(892,3383611),(893,846779546565165170),(896,37783211994004011390222362),(903,3547457),(904,606662256222175263997708968090),(906,14462787848422581518390),(911,3219787),(914,711649014735487006),(916,1035908187906162790),(918,1661872248266997774),(924,66196473861552366888730738),(925,134150553231474),(926,5030616993865876554747850454548614),(927,129207784562827),(928,2842945),(929,1058466322848080019),(931,3514715),(933,1292660098929754144),(937,10671497359),(938,542281213450311638752116801650),(940,842274297670320242),(941,1116972981198831736),(943,1040432681274695731),(945,8744225118631794171936),(946,127005875363897),(947,77380439947296056504737945),(948,2974017),(950,11409776786),(953,1053922586415644778),(955,119861331779739),(956,1040434330609311919),(957,1121520566325100658),(958,1058472919313989746),(965,13892722831),(967,100065759387672),(970,716158662683549838),(972,3416445),(973,1441184320109936669),(974,623996741834566266351730892914),(975,1017933374499733618),(977,3383659),(978,1098993770350174322),(993,124258908258418),(1000,1139547610493157490),(1009,810742502202212376),(1016,1004388484850630684),(1017,8338874179505261527154),(1027,1139547609016713330),(1032,1157561460119470269),(1033,9482684926257677164683),(1041,1139547609419415666),(1048,8191178615430451503246),(1049,10469924892),(1051,819735405792378934),(1057,1040445325121503367),(1062,1008886590141939808),(1065,1121520564311597170),(1066,103366643785875),(1073,16711606441),(1076,65289668811875002524770439),(1077,828762947018973298),(1078,9187537021625127215218),(1079,116009685147786),(1080,8375664078813198925959),(1082,842266599142613106),(1083,542279700448223087761007190156),(1089,127005338443918),(1105,76473745632146124961103986),(1108,1884275),(1123,100617461899411),(1135,123157516910679),(1140,68312352417405634432147570),(1142,114856586921469712085499964),(1143,9003029023752843591794),(1153,1035926881885814886),(1157,1058472919582482546),(1159,16644522042),(1161,16644882547),(1165,41875428490876228158385511650449162254),(1166,571983612963129055019895357466),(1172,8191178614880561422481),(1173,16644882614),(1177,10551947470165694996502),(1179,1017936123883069554),(1180,9445746394416194773137),(1181,8264979067335235330075),(1183,13892706439),(1184,1585320401054597151),(1188,124255217016946),(1189,129361814882669232803545114),(1193,3579078226246335963158),(1194,6936818045460960821362),(1196,9335174026808475754610),(1197,842273747041992818),(1199,1058448728715944075),(1201,828762948495417479),(1202,9187478463285770469490),(1206,16644833376),(1207,136354877866071),(1208,126456320155706),(1210,2031846),(1211,113811668459574),(1215,16644489303),(1216,2031798),(1218,123155906691105),(1219,75262532168530987465097330),(1220,71032915280019497700900978),(1224,129758144094347),(1226,1153060609203740843),(1227,2629947),(1228,1058473471284396146),(1230,1099002568859426930),(1231,1044962122311065775),(1233,1032495794575179479080858001434),(1235,6899902032168378056819),(1238,633900564269754368099884785778),(1239,127005338247303),(1241,3514721),(1242,1139547609687761010),(1244,29319845686869884500394006),(1245,37782916796576828322414617),(1246,707150362641645626),(1247,3383643),(1248,32342344752912630836101149),(1250,3416379),(1251,37782879880570134352855066),(1252,1134987379708313724),(1253,1139547605325471858),(1255,127005875364010),(1256,77380440032886443751178392),(1258,16913465468),(1259,12215107614),(1260,96218878427275),(1261,9334894770645156020338),(1262,16912924796),(1263,1040432131183337622),(1265,999886538987937931),(1267,9335174026810422042738),(1270,136350045757470),(1271,16644292638),(1273,52896887902251792209158279),(1275,8191142586633432547467),(1276,9445872497403442208882),(1278,942183),(1280,76171329705299780346536050),(1284,8191196638075298168971),(1285,9445854480805909438578),(1286,932341340804694166),(1287,15436873824),(1290,127005875363982),(1291,3383631),(1293,1589814654229069838),(1297,554659403994661805327848488992),(1299,1044962120432017583),(1300,1040432130981970062),(1301,128655344214185),(1302,138550948626493),(1303,827014676003959746272273416246),(1304,1058470169931014317),(1306,1491059),(1312,113812004266123),(1314,1062978719843836079),(1316,1135030266030686301),(1317,129206173802669),(1319,136351858475181),(1321,1711436585058926652),(1322,100617059377294),(1323,57128644878783260614418486),(1324,102816753819802),(1325,102816082665614),(1331,455612715245090992391564951686),(1335,11745411087),(1338,1711436585663029340),(1342,129207784136843),(1344,1711436585662906397),(1349,129205167054990),(1351,8191345281055680061587),(1352,616563963369134864528970277043),(1353,103915594293390),(1356,13892837519),(1358,905332938857848998),(1367,136351858401432),(1373,109413152374919),(1374,23879015370781403396653070),(1376,8191075032088930558091),(1378,9445746397715736666272),(1382,1932097572362117152),(1385,1914098568290648138),(1386,119310837670022),(1390,8191286724913870004363),(1396,10551929440923711389721),(1402,626472924513752013457275183277),(1403,70730351792736862400528588),(1404,1044962122311254216),(1409,626465065573366618506594238632),(1410,1103511113872875695),(1413,119861331779730),(1414,62871522074282909435568268),(1416,13892927647),(1417,999913480378343563),(1418,1139535512979595432),(1421,6936818045462168944774),(1423,828762946549137542),(1426,29319698112917294823981078),(1428,1585320401054588960),(1431,1058448728716075162),(1432,1040432130579177622),(1433,9445872510601139028172),(1435,1585320401323024416),(1436,986391134678147211),(1441,13892706443),(1446,9298167939323516395550),(1450,824252750724522122),(1452,1121523315976298665),(1454,75263934305761714184126609),(1463,16980582622),(1465,70730351783723065270190218),(1467,16711950558),(1468,1121523315976364201),(1473,15772000398),(1480,1035927981598785704),(1481,29319845736440270149992480),(1483,29319698112943135964528654),(1490,846779546229530781),(1495,3579064710502537232398),(1497,633900564749437275705580118194),(1507,14631223386),(1509,1878069771875614780),(1512,37782879903082083833348125),(1515,1135036313882042570),(1518,103366643761299),(1521,8191178615430451437703),(1522,37782879903081534077534237),(1526,1657393389530579024),(1527,10551947455322220896270),(1530,15436333086),(1543,98416425255046),(1546,1884342),(1549,127008761258150),(1558,129204361478283),(1560,7637780809464249835658),(1564,1040432681274695830),(1565,12987070831177165439005),(1569,534854176828936409132123234440),(1571,175934276075552),(1573,17181663391),(1574,37782916796570231252451357),(1580,1044962122311344334),(1582,1441220604195176480),(1584,77380440032889740876775592),(1585,1139547610493149365),(1586,102816619585687),(1587,1139547609687875765),(1592,842273747780214938),(1600,8191178618729053544595),(1610,12214992983),(1612,1491088),(1614,15772115115),(1615,127005338222727),(1619,986391134678106271),(1620,8191142586633432514695),(1623,12617998506),(1624,103366643802285),(1628,824256600088977543),(1629,15704965226),(1630,102816283992218),(1631,1040455772562309254),(1632,127007083249801),(1638,127008760971335),(1639,121510666330258),(1641,117112015798416),(1643,1139539913509036205),(1647,1013397337601654926),(1649,12322906976431257542726),(1655,71032730812578761746538634),(1660,1053929182612791326),(1662,96218610016391),(1664,6457072074813548388382),(1668,122609438769182),(1669,122601586933790),(1670,9298212975317508284491),(1672,1360011),(1674,123155772473377),(1676,824258249356419210),(1677,102816485187731),(1679,1053944579131539622),(1680,1053944579802652841),(1682,1153058409375310005),(1691,11745411211),(1693,9482747978299311702166),(1696,1058472916629209118),(1699,102816082550923),(1707,16980385999),(1708,123159866613912),(1714,1053955570891857998),(1715,37782879903088682245521440),(1716,8191178615430451536019),(1719,1630371791766306858),(1722,8191183131674529751187),(1724,104576031409769848825667615),(1725,8191178615430451511449),(1728,6789226074074862731402),(1729,6752296548333794738314),(1734,9445854496202427801753),(1735,1135036308512653446),(1737,1116991675178483832),(1738,8671005664617468125323),(1740,13355924648408021327914),(1741,8043492070650799120522),(1747,136354878177310),(1748,124806650757288),(1749,127008761233591),(1752,15503646890),(1754,61057653792573688533327926),(1757,1878069771271634973),(1761,102816082665638),(1764,85772108693537),(1765,8486524694388450672815),(1769,1153058407831904440),(1774,842274297670353043),(1776,9150625516332499984550),(1778,1040432681274720431),(1781,986391134476779675),(1785,1139513522210095258),(1790,846779546028318867),(1808,123155504037921),(1814,2213861508018545573910),(1819,16644784218),(1823,1135036313881764015),(1828,16644685902),(1829,828762948696744074),(1838,15436824666),(1840,16913318012),(1844,114857251076358489888112700),(1849,9298140900131283918875),(1854,10604142622),(1855,15705358442),(1856,15436316700),(1859,2031760),(1860,1135035763991093344),(1861,1058448729051619497),(1867,842273747645841542),(1868,9150625516330956480680),(1870,12416532649),(1871,129204361732238),(1874,129204361502859),(1878,6936818045460759527558),(1882,15503646862),(1883,1269899),(1894,8191178614880561479833),(1895,15503646735),(1897,15503646887),(1900,113811735830663),(1904,9298140911124588765262),(1905,9150409306712719835270),(1906,7637758287067730985106),(1907,534854175943384603354314457224),(1909,86871888756769),(1911,1058470170803470504),(1913,123155906756641),(1915,86871888822305),(1917,981897974974726225),(1918,13356005718149586182223),(1919,12282085511),(1921,123155906789409),(1923,927828391167139870),(1924,1392806),(1928,1392655),(1931,1022419930287661190),(1935,8707705472140105195665),(1936,896344759403038889784344436766),(1937,7600900817820719300686),(1940,11806758476523107713056),(1942,1117015863494377505),(1944,136904701427881),(1947,7600846779573194588294),(1951,37782289436121743336136718),(1952,16711950543),(1953,15503655095),(1954,15503646777),(1956,1441278886632980512),(1959,10551803340134145040398),(1961,86871620378763),(1962,9298167922280885215325),(1968,3579064710502268796942),(1973,842269349196734603),(1979,1121496924475957398),(1980,1040455772025577647),(1981,8265145761001031032979),(1982,1359887),(1990,127558852821175),(1995,136901480013993),(1997,927843784329928762),(1998,113261912186958)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2457769 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12ca07bcf4512e9 0x2d54021875b0586 0x153413080f11312 0x333c4fc404392ea) (w 0x2abc6908d9303f2 0x6434e82a30996 0x13943a081dc81e3 0x57c078880c82bf)) (q (w 0x1904021891907b2 0x153472489751c6e 0x11406880f7121e 0x85c0d9404385a2) (w 0x3dc021892101e3 0x4c3208e37121e 0x9ec00c4043808a 0x34402182c112ea))) (q (q (w 0xc5c6f0404385a2 0x643b280c8808b 0x4c3258915089a 0x152446788591212) (w 0x10c2a5882d0206 0x2852068c8ab11c2 0x192c48a8019057e 0xfd2068c8e101a2)) (q (w 0x4c12789df01f6 0x22fc2a5881d0032 0x10c07582c10a92 0x344320897505a2) (w 0x7fc4b6404392da 0xda419840438086 0x2602030c06101a3 0xe44ba40438086)))) (q (q (q (w 0x150c470863d01ef 0x57c320810682bf 0x10c2a180f70086 0x151c0f780aa81ef) (w 0x36643b4837e820f 0x25542bc826906a6 0x18f40ce816301c6 0x22fc46e801b063a)) (q (w 0x7447080eb11a6 0x15142a385430156 0x58e7a1889282bf 0x58c189868f009d) (w 0x3c490854311e2 0x193c2a3882d0206 0x57c2a3896f0c66 0x57c320804301ee))) (q (q (w 0x10e143804301ee 0x6207bc0690031 0xd4c716415f9bca 0x32f41a5815b02c7) (w 0x57c189813b04ee 0x7400d83110846 0x32fa0d5c0eb001e 0x6c0d583971da6)) (q (w 0x740e284230a9e 0xe541998eac8357 0x20cc0988c71014a 0x151431388d512a6) (w 0x4c26e81ab117e 0x3ac00e88a90086 0xba458d40a58c8e 0x2c9400c815b00ba))))) (q (q (q (q (w 0x75c0758013089a 0x22fc00e88a90086 0x234c2a188d50a92 0x22a202ec647014a) (w 0x191c075801d0152 0x6ae20084128153 0x152402e80a90276 0x22a402180a511a6)) (q (w 0x17632380eb003a 0x3ac00e86cb0559 0x153c3138318814b 0xdac007801d038a) (w 0x100474b40a981d6 0x2a42a483151606 0x3ac00e819306d6 0x17407d80a50472))) (q (q (w 0x64e02188a90c8e 0x32f40ad813101fd 0x153c45f801b0622 0x3ac00e81c50086) (w 0x1ff207fc8d311c6 0x77618981cf85b2 0xc4465e830d0262 0x4c2a2862711aa)) (q (w 0x238c075801d0086 0x4c40d580fe8263 0x17407d80a50326 0x22a4323801d01d6) (w 0x29644e8405d8086 0x1a74633862f09da 0x1ff2052c5430086 0x153c4a9862700de)))) (q (q (q (w 0x234c431824b11aa 0x740e280430026 0x38408f40ff81d6 0x13dc2358af501aa) (w 0x10c1e488071146 0x64e00e80eb0582 0xc3408f84091bb9 0x71402186cb01c2)) (q (w 0x38600e80eb0582 0x32f436b818903b9 0x64c00080e10826 0x4c07f854311aa) (w 0x3ac16081c50086 0x2a42c240e1803a 0x153c31381310742 0x3ddc12581c50bfe))) (q (q (w 0x38407d830d0d96 0x7402180eb0582 0x6240e780008153 0xc4c46a80a90326) (w 0x3547bb830d0496 0x3ac16080e101f6 0x7140218013003a 0x1a7420340a980ba)) (q (w 0x73207fc04301c3 0x265436c81319e22 0x5c40b141938d3a 0x23e444f83170782) (w 0x64c3ab855711ca 0x141c4e8899d0626 0x4c34e83c9136a 0xa0c3be41638086)))))) (q (q (q (q (q (w 0xf941f88433012e 0x189c18b890b0aa6 0x142424183848327 0x1b3c59286f30e0a) (w 0x243434b8e73115a 0x714009827110ba 0x3d4c60741ab8206 0x189c00c8c391bca)) (q (w 0x23b40438132839f 0x1b3c3cc86c1039a 0x1c14383870902da 0xc4c62e8e2d0192) (w 0x22744798359039e 0x4c0d5884711ce 0x10c0c98103038a 0x24cc1ac874a810f))) (q (q (w 0x21c472889f11fe 0x3fc1ad81630d76 0x192c08181c50a9e 0x10c02e88630152) (w 0x18341ff857e810f 0x218c34e81a30276 0x12a41fb40c98a8a 0x47a0b1c1c51236)) (q (w 0xd64017894b0186 0x13c79f817104ba 0x1b444e286b7038a 0x2272017c103039a) (w 0x1b3c382802f01b2 0x3b3c0b18103039a 0x6c35d803900ea 0x714043800f0a8a)))) (q (q (q (w 0x2c2a017c0a900ba 0x1d605788071396 0x2924027855711c9 0x1b3c3a680750002) (w 0x1bc65e815b15d2 0x153c07f862706b6 0x218c05481c50026 0xbc16083390086)) (q (w 0x218c01781fb00ba 0x1122017c05d0086 0x318c6ac84e9079a 0x1a7420e860d0afe) (w 0x158a043c5430086 0x1f444e885b30ec6 0x75c19388f91192 0x150c2a480130d3a))) (q (q (w 0x5d2061c0430792 0x279c1808585016e 0x2744e8899d100e 0x21c4da84e909d6) (w 0x10c34e83c90186 0x7c45d940878a86 0x4ec17f829910a6 0xf3404b409d8d3a)) (q (w 0xc8c6ac867108ba 0x240c30682990afe 0x1524021869d013a 0x218c02140c38a86) (w 0x47e548809681b3 0x13d422b87c30ef6 0x4ee18b890b07ce 0x31c44c88390005))))) (q (q (q (q (w 0x1b643618c5d039a 0x58459287570e1e 0x8a2001c2d90206 0x4ca063c0850116) (w 0x1b040b282e7002a 0x1c241ba816d0d9e 0x11444dd8e2d0e0a 0x22646b2835918ba)) (q (w 0xc22688c5107e 0x4c09d8f430626 0x2a4081805d0086 0x561f5854909ba) (w 0x227c1ac81b51e91 0x150c0548103002a 0x4e410e401587d6 0x33c0b683130636))) (q (q (w 0x11343ab8b250006 0x232448083591652 0x30c00a88f9114a 0x10c009869d01b2) (w 0x152426e864f0206 0x192c04383eb0a86 0x56017805d0152 0x30c19386f10739)) (q (w 0x3a0206cc64b0086 0xf7c61d86650db6 0x1b3c114874d0dae 0x65c57487c30f4a) (w 0x56c0ca84f70312 0xb0406c828b197a 0x150c04383eb002a 0x1740218013005e)))) (q (q (q (w 0x56054864b0206 0x141c1f186f310f9 0x1a741b789f905b6 0xbe14c801f110a) (w 0x26d206cc1c50675 0xd6c099c32f13a2 0x3644ee83c9005e 0x1a7444389530fea)) (q (w 0x7c32788850026 0xdc06d402f8086 0x5742968b32806f 0x152444080130d3a) (w 0x4ee02182cf0792 0x96c05b85f5058d 0x4ec05286030176 0x5d46ac82cf110e))) (q (q (w 0x10c60a8103005e 0x2a43278015006e 0x8cc09940a580ba 0x1a741e480a50472) (w 0x193c00a80370086 0x2ca2052c05d0152 0x10c009869d0272 0xc4c22680028177)) (q (w 0x4c43e83590176 0x152444084dd110e 0xdc01780a507d6 0x32ec05481030c9e) (w 0x1a74021805d02aa 0x349205dc015182a 0x117404b834d0b72 0x4f41208d5909ee))))))) (q (q (q (q (q (q (w 0x10c34e80bb05da 0x193c01b802f182a 0x1740548103002a 0x4ce12380188177) (w 0x19dc23984db016e 0x10c2dd869d0ce2 0x16bc1cd8f608277 0x16ec09d825b1efa)) (q (w 0x221c60a80430026 0xc6c10e413b8c9e 0x2c9400180cf02da 0x2ca422687570272) (w 0x4c34e887d06b2 0x137444388890086 0x2941f5813b065e 0x40c01785491102))) (q (q (w 0x193c05d805d006e 0x4c2001c0150152 0x1d5c00c86d904de 0x4ec30180031652) (w 0xbc2a488810176 0x193c00a8037110e 0x2a4081805d0026 0x5628389b48007)) (q (w 0x16ec18b8c590255 0x2cbc3bb818e805f 0x90409e86250b0a 0x1f0c08f805880bb) (w 0xf9c27a84570ef6 0x152401783171dde 0x52473e402f8a86 0x163a02cc8a90006)))) (q (q (q (w 0x1e8c79080a58af2 0x13c1ac8f490e0a 0x20bc40d881d13ae 0x350440f854f001e) (w 0x238a054c0590006 0xc5c65e827100ea 0x67446a809d0582 0x7c00e80eb11a6)) (q (w 0x141c5c940758086 0x1a740fc826b08d2 0x16e46ac84488177 0x2ec3e8882313a2) (w 0x1a7414c82390026 0x12a451740bb8086 0x14343a68b93142e 0xf6405d89dd040e))) (q (q (w 0x193c65d88871102 0x10c34e81550026 0x3fc03a801f0177 0x10c02c80a90a8e) (w 0x40e02c80ff178e 0x47e1e489951b61 0x163a095c0430d3a 0x4e602c8131862e)) (q (w 0x9c46868ecf175d 0xc1c009812b0272 0x10c02c801f0206 0x22433f41398152) (w 0x29477e408989c2 0xd647a487050f46 0x5cc65e40a5913e 0x23ec05283390582))))) (q (q (q (q (w 0x4e409588ff0262 0x16400f8103060e 0x29605485470086 0xf5444c83590111) (w 0x242c14889bf0f32 0x9c43a6874f062e 0x4ac77088d1051e 0xc1c03a80a51186)) (q (w 0x10c02c801f0206 0x502052c0a90a8e 0x4c6021869d0792 0x4e602182890031) (w 0x28bc1ec84a91725 0x277428681391976 0x2ca43a68a170262 0x29419788871102))) (q (q (w 0x151c03a80130c9e 0x10c02c801f0206 0xb045d240758152 0xd8c1ac87f1113a) (w 0x1d5c3878f4906a6 0x4c09588f31652 0x2f1c2a388e51a16 0x2a4081830700ea)) (q (w 0x1640018043003e 0x205c09a8f1e80eb 0xd643d480190fe2 0x1d5c3878f4906c6) (w 0x21c4178f0702c2 0x13742cc81d70186 0x152c40e85431042 0x1d42a589d70086)))) (q (q (q (w 0x2fd203ac0590006 0x2292052c0750006 0x192c3878e810f36 0x1614075875712b2) (w 0x26741f185570626 0xf244da850713a2 0x2a602180130d3a 0xd644df87990111)) (q (w 0x22943a6874f07b2 0x192c28681b31192 0x2262c28e7f1cc2 0x178c00c89911b01) (w 0xd6418986810b4e 0x3ac32588a501e2 0x1d3c3cc850d0522 0x30e0098e610366))) (q (q (w 0x16140ce85ff0111 0x3841ad80130186 0x2a472e8043003e 0x7c070835b00ea) (w 0x2942a380590086 0x2a632588f88113 0x2942a38089141d 0x152c5fa408980ea)) (q (w 0x305403a80030112 0x3fc4eb407580ea 0x9c408f882e8113 0x350441080430d3a) (w 0x7c044835b13ae 0x152468485450086 0xc03a854d00b2 0xc03a854d17ea)))))) (q (q (q (q (q (w 0x92202cc0bf0007 0x10c00f80ab013a 0x2c3203acef30a8a 0x226038856f09a6) (w 0x1d404481f30c99 0x3bcc77b8079005a 0x16400f800303d6 0x151c10140598086)) (q (w 0x164124800303fe 0x103a02cc0030156 0x16600180590a86 0xc77981ff0405) (w 0x29402c8c14814b 0xe02c8003020e 0x3fc05d4059828a 0x7c3ee80410fb6))) (q (q (w 0x296001804300b2 0x1e3a05dc12b0fd5 0xc02c87db01fe 0xf8c37987d4817f) (w 0xf244da850713a2 0x1043ef87db0d3a 0x16400f80030fba 0x3643f540c38086)) (q (w 0x1043ef87db0186 0x2fc3f180030fba 0x10c02c801f0f96 0x30e09c80bf8006) (w 0x2e4c3e9850d0175 0xf6467184a90c9e 0x1d3450b80c30fce 0x2942268b29060e)))) (q (q (q (w 0x4c05f854d0fb2 0x1f7402087df0fb6 0x10c02c801f0006 0x29600187db05f2) (w 0xd6400c8cb10fa9 0x1d5c3878f4906a6 0x27404387eb1652 0x1f7c021801303ae)) (q (w 0x15243ec80590082 0x1e3c2cc8003014a 0x1f6c17c80030fb6 0x3b3c31b40138006) (w 0x13c3e980879e86 0x1fac3ee87db0c9e 0x150c2a387cb001e 0x29d204ec0030026))) (q (q (w 0x19bc3d186190f2e 0x5bc2bc85b91dfa 0x224283855d00ae 0x2740f5807900ea) (w 0xb434e80390fce 0x3c3f587dd0a8e 0x19406d85450fb2 0x4c2a1800300b2)) (q (w 0xc3ed82f90086 0x4e1f780188007 0x15e16880438006 0x28d202cc93b11c9) (w 0x34dc68c405780ae 0x69a032c24f0006 0x1d600180eb090e 0x22652584371525))))) (q (q (q (q (w 0x7204ec3290ef1 0x15c454407580ea 0x151400d85f880af 0x241fd8cbe814b) (w 0x19c42d28d1e8013 0x282c14c8155091e 0x25c407540bb8656 0xa6426c8c60817f)) (q (w 0x3c61958a0b0187 0x12ca07fc3250995 0x26411782c30226 0x15c1ad8ed9054a) (w 0xc00c824f00ca 0x3fe001801901fe 0x1aea081c54f12ea 0x3ac3798507136a))) (q (q (w 0x2fc070801f06b6 0x15c2a780ff0206 0x153c07f80eb0152 0x3862a780ff1cba) (w 0x3aa07fc8830c05 0x41e070810392fe 0x2ea08fc12d01d5 0x6402b869d0472)) (q (w 0x5444a40bb8006 0x2ca00ac22b0de6 0x26d429d821303ca 0x52059c0570006) (w 0x237c5e380570c9e 0x7c07580bb06b6 0x15c0708107023e 0xc34e80f0802b)))) (q (q (q (w 0x41e02b80f1803e 0x5607080151829 0x2f42c2828307a1 0x543208f2c81c3) (w 0x93c124411f81d6 0xc240758019054a 0x962095c015130a 0x1c474f80ad01c2)) (q (w 0x41c1ad82a513e6 0xc2408f801f0256 0x540f5808d130a 0x15c2a780030032) (w 0xa070c9ef002b 0x5400c89d707de 0x5600a8bf501c2 0x3ac00c806512fd))) (q (q (w 0x24469b83a281c3 0xc12785b70546 0x6400a810300ae 0x26bc033822e8123) (w 0x112c04783070f2a 0x1534001801900ae 0x23e048897480cf 0xd602b80350005)) (q (w 0x1fd2048c0bb011d 0xc4440887d1382 0x6443278bc71976 0xf2412b83170166) (w 0xc1c2a680eb0032 0x23c00f80150122 0xca42db40bb80ae 0x32ec0bb89dc820f)))))))) (q (q (q (q (q (q (q (w 0x3ac516864f178e 0xc00c81070512 0x2ec00a854d011e 0x2ec0338c988177) (w 0x6408382890122 0x237c00a808f0006 0x3ac0018019020e 0x23a033c08f002a)) (q (w 0x246033805701e2 0xca44b185a7035d 0x37407580570006 0x7c04883070032) (w 0x540338057011e 0x89200ac067182a 0xa944e781130132 0xc12786270ace))) (q (q (w 0x153c4c0806780ae 0x299a047c019002a 0x1944c040918432 0x62c43a40998032) (w 0xd6c1378147045e 0x2cc205dcd4700ae 0x1d44bf8003022e 0x2646a380bb0466)) (q (w 0x1d604780150032 0xa94047c0930121 0x19c400380ef0b4a 0xa6419580271616) (w 0x1a7409e89371416 0x15c2a7801f002a 0x246001801900ea 0x7c05784290381)))) (q (q (q (w 0xd4c205409980ae 0xe7c65e834b02b6 0x1a7433b866f0626 0x2be1378057011a) (w 0x66c06b808f1525 0x32f41b0834b1b36 0x3ca41898671073e 0x12c42ab87570e1e)) (q (w 0x1a746e185a5015e 0xd6c1378843011a 0x292402b854f003e 0xc00c80910132) (w 0x1dea047c01500ea 0xc0938ee70c5a 0x252443a40af80ae 0x199c24740bb80ae))) (q (q (w 0x86401f80af0932 0xd6c13780bb024e 0xc00c8057003e 0xc2452d403f802a) (w 0x210c0478553007e 0x153c048835b04de 0xc00a8019013a 0xfe02b8075003e)) (q (w 0x27741fe8db51445 0x48400585b30c9e 0xcac15b8b0b0ce2 0x1a7409e8a0b0532) (w 0xa242a6801d00ae 0xc00c8015013a 0x1d3c6dd87f48017 0x155c3278cbb13ba))))) (q (q (q (q (w 0x2c04c8a490242 0x15c01f80f90512 0x6403a809d003a 0x282a005c003002a) (w 0x1a7409e8d1b1616 0x272201fc0570006 0x48442189bd009e 0x7419c854f00d2)) (q (w 0x9bc04e80990666 0x641b48dfd0662 0x2c01f835b0006 0x15c03a801f002a) (w 0xd6c1b4833102fa 0x1d400f800b007e 0x2e00a801900ae 0xbac0728a410335))) (q (q (w 0x9042c28b05165e 0x161201fc057126e 0x15c2ff86fb0112 0xd6c1378b9104de) (w 0xfe01f805700eb 0x15c2ff8e8b0b09 0x23e00589748113 0x16d41778b0b0bdd)) (q (w 0xa9c1a582eb0452 0x62c0ed81d903aa 0x257c597827d160a 0xc49b82410b0a) (w 0x62c114409180ae 0x17fc1608cb912b6 0x2665c880570006 0x351c02b835b04de)))) (q (q (q (w 0x61c54540918122 0x153a057c0570b0a 0xfe00a8019007e 0x9bc01f8d470131) (w 0x23c00f805d06b6 0x2c00a801900ae 0x9041b28dca807f 0x1d402ec057126e)) (q (w 0x6400a800b007e 0x14ba03ac0570a9e 0x1614545809f1e2e 0x290432d822c811f) (w 0x6400a854f00ea 0xb144ed86388133 0x23c04c8007013f 0x153c03a801f1482))) (q (q (w 0x2c01f805d00ae 0xd6a03ac019002a 0xa047c05701a2 0x27c11640998d7a) (w 0x23c00f80af0132 0x1d4100817d1a8e 0x15c005803f00ba 0x2e00a80030032)) (q (w 0x5400c806711bd 0x2a42a7800b11aa 0x25b201fc00b11aa 0x274142405d8016) (w 0x54001801900ba 0x24402ec00b007e 0x19e01f8019002a 0x2c04480350f75)))))) (q (q (q (q (q (w 0x6400a805d1a8e 0x288a005c067007e 0x1aa00ac5b30c9e 0x1b421084450c9e) (w 0x267427a846b044e 0xedc2d282bd0576 0xb1c1f58cf91a3e 0x79433880150bc6)) (q (w 0xa6419584b109b2 0x19407081551416 0x152400c869d0472 0x234001815901d6) (w 0x56005854b00ae 0x88c3e180df0161 0x293c66b80f5092e 0x378400b84f51d3e))) (q (q (w 0x2424088ef0af6 0x6402b83171dde 0x2c00181590a92 0x1cf416189de802f) (w 0x131c4e789af045e 0x93c74c8da91a6e 0x36a4004403580ae 0x5c01a81028013)) (q (w 0x2c00181590032 0x14a40f24017802a 0x15c0018175136a 0x1fd45f2888e807f) (w 0x193c02ec88110fa 0xbc1f7803f07d6 0x6400a8009002e 0x23400180eb0a92)))) (q (q (q (w 0x56005854b00ae 0x91c67e86f51a3d 0x152400c80570466 0x56400b803f8016) (w 0x237a00bc00b0006 0xfc00a801707de 0x2c001801902b2 0x13dc171401581d6)) (q (w 0x83403988770386 0x13640f281e11932 0x2c34e80e11416 0x64032801501e6) (w 0x18ea00bc0570006 0x176427c84eb0e22 0x12044778a3119ae 0x15c18b8eef04e6))) (q (q (w 0x2c2a480090032 0x6401a840480cf 0x5400b806701d6 0x3262033c0eb12fe) (w 0x147a035c0670086 0x141c295855903ca 0x11c2036c0030d3a 0x6fc0dd8a9301da)) (q (w 0x4bc2f2844d00da 0x643278cbb1102 0x15240388003041a 0xb9403589af0016) (w 0x152c00c802f01d6 0x15c02180b307d6 0x152400b8009002a 0x10c46f800b00ce))))) (q (q (q (q (w 0x112004c0eb00ce 0x91c005854900ae 0x91c1198d1f0032 0x325200ac0090032) (w 0x2401f801503ae 0x26075800b0a92 0x8dc05384f50f85 0x25d200ac0571b52)) (q (w 0x1d3415940178012 0x1efa017c6cf0db2 0x24075803f8c96 0x8d4061860c8087) (w 0xc19480570d3a 0x8bc1618e4a808b 0xc4b180571d4a 0x19c7cb801480cf))) (q (q (w 0xca40058019008a 0x5c00480430006 0xd0200ac009182a 0x10e0428a5513b2) (w 0x3ac32587290f7e 0x542c2826d10a6 0x258c00580570012 0xc00c80170652)) (q (w 0x932004c009182a 0x13dc4ad40158c96 0x15c114822508fa 0x44c7bd80d4802f) (w 0xb0459c8cb9002e 0x1524001801900ae 0x244c080178016 0x6402b8068808b)))) (q (q (q (w 0x5c64c4069802e 0xd1c65e406b8012 0x3dac52d808b1bd6 0x2c00c805704de) (w 0x282c26f860280db 0x1c602b80030d3a 0x37cc2bc8d6f07d5 0x3fc02b89370482)) (q (w 0x73403e8f1104d2 0x1d340ad86d90f46 0x11345948b250eae 0x32ec03680710962) (w 0x7400580190c9e 0x240358069002e 0x12b45cb406b808a 0x4dc1f54073894e))) (q (q (w 0xcac33885b3082a 0xc34e89370532 0x1f435a80ff00ae 0x113459480730ea2) (w 0x1b403884b109a2 0x1ac087888f0d8a 0x7400580030032 0x1140048069002e)) (q (w 0x7400585491f3a 0x152c4eb8009002e 0x237c00480170016 0x30540048017003a) (w 0x14a005c009002e 0x26004800b002e 0x6c2a285471e6d 0xd2005c24f0012))))))) (q (q (q (q (q (q (w 0x294032800b0762 0x15c00485430072 0xda005c0190206 0x25c34d80178c9e) (w 0x135c2b785310a6a 0x3ac016869d0016 0xc02b80db041e 0x10c113400b8012)) (q (w 0x6c02b81f10586 0x2c35d402d8012 0x2400785430a8e 0x3794192806e806b) (w 0x15c001801b0582 0x7201bc0090a86 0x36c01a8037002e 0x1e7201bc0570012))) (q (q (w 0x32f403780c9064a 0x6c2ff82c11e2e 0x150c01c800f0006 0x62007c0570012) (w 0xc947254037806e 0x38c2c2828100de 0xc00d85ff0582 0x6e004854300ae)) (q (w 0x15c00480db182a 0x6a01ac037006a 0x2c4ba400f801e 0x2ac033803e8037) (w 0x7c1ad8019006a 0xca42a18057016a 0x1ea01bc0030012 0x7c34e85bf005a)))) (q (q (q (w 0xdc2c288e90b96 0xca400485430016 0x6402b801b0006 0x5a001c00b182a) (w 0x15c06d8003001e 0xe01a80ab0012 0x1d7a004c0fb1239 0x2714347825d0626)) (q (w 0xd6400489330da2 0x43c075400982e2 0x3e04388fe8017 0x5e00c80931429) (w 0x24c1cb85d51451 0x6e00c862b03a6 0x261200fc0170f89 0xe0c328402d802e))) (q (q (w 0x1c147a483550d66 0x26e459286cf0a16 0x5c417b85991266 0x3b3c0394035889a) (w 0x23f4226803501d6 0xa6c4848859119e 0xfa201bc981121e 0xdc71b4039862e)) (q (w 0xe601c8018806f 0x275201bc2d1006d 0x243c01b80090066 0x7c4c08e370032) (w 0x285443c40098536 0x244c0401f80fa 0xde1f480188013 0x9746bc80d30cf9))))) (q (q (q (q (w 0x1e8c35c87470f2e 0x15e477e87710ede 0x271c288801907d2 0xf3c49083590bca) (w 0x25b474386331232 0x7140558e490c82 0xe40b882f703ee 0x38dc00482d1121e)) (q (w 0x5c743403f9302 0x240558249007e 0x111c28c85588013 0xfe0e98018802f) (w 0x10e4c082d10071 0x1c14367801f1e9d 0x7e45583571e92 0xfe0218397007d))) (q (q (w 0x97c58f40438c86 0x31c50a4045849e 0xfa429686131d0e 0x7c406869f0d4e) (w 0x3cb402180090032 0x10e4c08003038a 0x10a02bc0030d3d 0x31c1f440438536)) (q (w 0x732032c019142a 0x19474340678216 0x2034032c5230c26 0x10c0758641003e) (w 0x7e0018009007e 0xfc046800300c9 0x7140048043003e 0x24c21e40099302)))) (q (q (q (w 0xa5c03c401f8006 0xfe00181eb0332 0xd6a004c00912e9 0x10e00c8e9f14aa) (w 0x462032c2690c39 0x5ac37140698006 0x1b60fc83fa80d7 0xc3c0f88243046d)) (q (w 0xc5b7406f861a 0x1d613982f280e3 0x3e44f800f11c9 0x132c14f832300e9) (w 0x16cc2dd8bed114e 0x8ac0754075849e 0x113404388d080f7 0x1aca042cefb1f36))) (q (q (w 0x1d3c38787990342 0x13c32885590eae 0x228441c88ad0a1a 0x16640048653038a) (w 0x129c0dc408985ee 0x243442e803501d6 0x2240b8808711a2 0xf8201ac0090ca6)) (q (w 0xd0c1da83bb17da 0x1240e440898e3e 0x12dc2538081065a 0x145c04487150566) (w 0x26cc4a08559002e 0x1c3c3678a170d6a 0x3d24382870b0e1a 0x239c46088f306b2)))))) (q (q (q (q (q (w 0x21401a889d108e 0x166432982f7001e 0x3e004814300e2 0x5c410d800b1265) (w 0x3bec7cd844d11a2 0x684035401781d2 0x1260408066806b 0x12401a800b1371)) (q (w 0x1d3c38786d90f32 0x21f428685590eae 0x228441c88ad1132 0xd603d88948017) (w 0x277415a82fb00a1 0x1c400b800b006a 0x2e0078009178e 0x97200bc21b1265))) (q (q (w 0xbec17e8c5d132e 0x16447f8887002e 0x3c005889f11ca 0x1aea005c00900e2) (w 0x2c00481c500e2 0x3a7c52a83408017 0x5e1e188f8801f 0x3de403a839b0e59)) (q (w 0xa45134035933e 0x277c33483290e72 0xd403483ad1bca 0x22640b38057038a) (w 0x247cd8071115a 0xd600581430032 0x25c69d845d1359 0x26643be8c1b0052)))) (q (q (q (w 0x115c0ba8d8f04a6 0x214c77783e707e6 0xa618b8b7904da 0x12602b86690995) (w 0x1245138abb075d 0x1260048019049e 0x29bc2268a1b166d 0x3d4a028c24f0a0e)) (q (w 0x8a46f289df0652 0x14457b846b075a 0x267c513839b0752 0xc2dc838d038a) (w 0x2401480490032 0x11fa024c00b0286 0x1c9c16b823f009a 0xdcc17883670eba))) (q (q (w 0x19f430085190a2e 0x1e6435a89b31cd2 0x1c2c38686f90f46 0x35947a487050e0e) (w 0x231403888d106b2 0x50c01480491196 0x243298599006a 0x22a401ac00b09ba)) (q (w 0x1cc01781cc8093 0xc2c616886e805f 0x15fc19181f100de 0x1c02026c00f1d3e) (w 0x13fc154861902b6 0x14600187c3057a 0x5940f68383033d 0x1fc0408169038e))))) (q (q (q (q (w 0x2714169833c80b3 0x38b41c186d10d66 0x252a033cb250392 0x19c07d84a7159a) (w 0x1464028846900b2 0x17946b385070a2e 0xd6402685851222 0xbc03e80711cc2)) (q (w 0x192c226890110a2 0x12401a80bf01d6 0x12600c80090016 0xd402483c31191) (w 0x26bc69b884c806b 0x18242358019049e 0x19f428386190f76 0x1c1c37c879914a6))) (q (q (w 0x3a241ac8f490e0a 0xa447d807111fe 0x50c00b8003113e 0xa60058009006a) (w 0x11543fa83130295 0x95201ac52d0a52 0xaac2b18353188e 0x1d4438786b5006a)) (q (w 0x5d42588b290eae 0x21a408240358d42 0x56c097840d00ce 0x71427f84fd15ee) (w 0x12600188351112 0x16cc38780fd0ce9 0x129c594843b0eae 0x11a41e3805900ce)))) (q (q (q (w 0x141c28b85190092 0x32ec02e85e51ace 0x1ebc41a8889062e 0x21f401a889506b2) (w 0x220407480eb005e 0x18645e5874e8093 0x1362838a01166e 0xc3f982d509fd)) (q (w 0x11ac64f8d8e80bb 0xd642bd804d00ba 0x2be2026c87d112a 0x10ec1ba85b30766) (w 0x19c08484a70596 0x1464028846900b2 0x17946b385070a2e 0x20d4444804d1976))) (q (q (w 0x21f401a889506b2 0x6403f808100fa 0x220407480eb005e 0x1d5c03280ce809b) (w 0x13402484b11652 0x2224075802f00fa 0xd444a835901d2 0x3ac327887d1102)) (q (w 0x240a180290016 0x9c60787c28017 0x12c05182a4804f 0x15d2017c0030142) (w 0xc2b840358006 0x12e00185008093 0x79a026c00309f9 0xc0f140518006))))))))) (q (q (q (q (q (q (q (q (w 0x176001811480b3 0x2b12032c0031625 0xc30440678006 0x1ae001820880d3) (w 0x184a039c003151d 0xc64040758006 0x1fe00183f880f7 0x1aaa040c0031ae9)) (q (w 0xc6b440858006 0x22e00180c48113 0x278a047c0030591 0xc5f140918006) (w 0x2660018adc8127 0x2b0204ec00313ed 0xc6bd409f8006 0x28e0018d948143))) (q (q (w 0x2822052c0031251 0xc76640a78006 0x2be00189648153 0xcfa058c00316e5) (w 0xc5ae40b38006 0x2ee00186f6816b 0x2dda05fc0030561 0xc09440c38006)) (q (w 0x31e0018504818b 0x1732064c0031061 0xc15740d18006 0xe0018ca881a7) (w 0x6204ac0950031 0x21c400c40d58bb6 0x36e677801881af 0x6206eccb90031)))) (q (q (q (w 0x360400c40df941a 0x3a66c1801881c3 0x62076cc310031 0x21b400c40ef824a) (w 0x3ce52a801881e3 0x6204cc0990031 0x27400c40f586f2 0x28e0518018813b)) (q (w 0x62053c0a70031 0x2d6400c40f9874e 0x3fe4d7801881fb 0x62081c3410031) (w 0x291400c41078732 0x42e42180188213 0x62087cb390031 0x110c00c40bb8176))) (q (q (w 0x45618f80188227 0x62086c10d0031 0x340400c41199dca 0x4861d18018823f) (w 0x62092c52f0031 0xa4c00c40c7818e 0x4a671f8018824f 0x62066c0cd0031)) (q (w 0x2b400c412b8afa 0x4b63148018815b 0x62097c1df0031 0x55c00c406180c2) (w 0x4d615180188263 0x62069c0d30031 0x53400c413783ea 0xe00180188273))))) (q (q (q (q (w 0x62007c00f0031 0x11400c406f80de 0xbe0178018808b 0x16200cc01f0031) (w 0x2a642fe401f8222 0x34540bc801e80b3 0x48c5eb83be803f 0x6a401f411187da)) (q (w 0x37a01fc1eb0d4a 0xfc09b4123831a 0x35404b403f8d4a 0x1cfc6c783870712) (w 0x154c08880f10256 0x3c616780d5862e 0x3882060c38f0181 0x1d4c0f58265003e))) (q (q (w 0x34e0bf80d2803f 0x1d2088c6a50ecd 0x32c02b412b83c2 0x4ee0048da6826f) (w 0x17f20a0c1e9026d 0x2054769814586fa 0x51e004897503d2 0x51c54c8eb50282)) (q (w 0x48c0d6414b92ea 0x3a654c813f01d2 0x1aea091c32910d5 0x189c038808507da) (w 0x6b20a6cc150296 0x4520aac13f04da 0x55435d4115815a 0x1c4313814d0b0a)))) (q (q (q (w 0x5360a588a9182a 0xc340abc66105d5 0x363c161874308d6 0x56602b80710c4e) (w 0x5642c2826d0021 0x1c45a186bb0c4e 0x1e2c0a588a9182a 0x1e2c008414d829a)) (q (w 0x5040a641599686 0x3b4191804282bb 0x189c0748a9901ea 0x214c08a80ee8087) (w 0x189c07480430b0a 0x52c454814d02ba 0x3061c980c08087 0xeac11d89cb106d))) (q (q (w 0x5d409f80c100ba 0xd6c6c68d5880bb 0x26d459987f506de 0x141c28782ab043e) (w 0x3ac02e88850de6 0x1a840f4888710fa 0x50c07889770792 0x1760f4814b0086)) (q (w 0x1a41ea8ad30df9 0x11c3fa81e1009a 0x118417585790552 0x20d41c7847308ba) (w 0x36444280191112 0x22541ac8c9901d6 0x223c443887d00ba 0x52c021814301e2)))))) (q (q (q (q (q (w 0x9a4067401983d2 0x143452987a11622 0x312c44a888506b2 0x6440a80cb00e2) (w 0x222444380f1111e 0x52c02181e910fa 0x28ac3aa40198286 0xb0c235812302be)) (q (w 0x89c01384b2808f 0x189c09f80470452 0x22b4027889c804f 0x10c75a8018808f) (w 0x1b3c382829c809b 0x12cc18980fb039a 0x1ea40ac82c302be 0x11c026807d0f16))) (q (q (w 0x35401380eb0c4e 0x640a5814300e2 0x6476980590086 0x231c00740198086) (w 0x261477981530f16 0x434028400f8c4e 0x7ac051800f003e 0x3e0f480190062)) (q (w 0x932021c0bf0139 0x10c017404d93fa 0x344058402f83d6 0x214c08180ad0c3a) (w 0x1e2c079804d02aa 0x25d40178585130a 0x640188627001e 0xb4018400f83d2)))) (q (q (q (w 0x7c2fe402d83d2 0xc40078ed3005a 0x22007c1e90032 0x205200cc00f1e82) (w 0x660f48019026e 0x7e48980c3001d 0xb600780c30275 0x394557825b00d9)) (q (w 0x28c11880ed0d9a 0x337c00f8d570186 0xb454c810d01be 0x7e00780190042) (w 0x3a404281bd01dd 0x64313802d1532 0x6c3d4401f803e 0x6400780090072))) (q (q (w 0x6e00780c3003e 0x7c00d8a991d69 0x1e2c2fe401b8032 0x3b4c00481448043) (w 0x1ac10a8034805b 0x10c402283290cda 0x36ac7c6878b1686 0x6c31383971d6a)) (q (w 0x51c01e86a50032 0x1ee2017c01f001e 0x1e2c3d487c7010e 0x9c01980471d6a) (w 0x3c0a380eb005e 0x16400c801b003e 0x6600f80191da6 0xc4007803f0059))))) (q (q (q (q (w 0x16400f81e90032 0x7c00c80311da6 0x244400400f83d2 0x44200cce21109a) (w 0x27b4075401b8652 0x3052004c009003f 0x7a440a88870016 0x35045fa400b801e)) (q (w 0x50c005800f0052 0x2c0078028804f 0x2fd200fc01f0053 0x2d3403a811f1d6a) (w 0x359c3f687a90a0e 0x1c4417835917a2 0x2084414844d003e 0x9c01488171036))) (q (q (w 0x2e0a1800b001e 0x187200fc1e9026e 0x26c77f4027848a 0x48404a8eb48053) (w 0x2c09a8ed3006e 0xb60a18975003e 0x55a014c0290e51 0xa423585a70586)) (q (w 0x2e0a014c0570272 0xc4c3df806f0ea6 0x113401488eb056a 0x192c73088a51192) (w 0xb4038800f01d6 0xa60058143003e 0x313474080d30f7d 0x229446485e5089a)))) (q (q (q (w 0x3c3258e7f1cc2 0x2c016807101d6 0x14346b3402f8052 0x397445288c906b2) (w 0xbc3258e7f1cc2 0x1c4075800f0052 0x2443df4029805a 0xbe2f28c4d1d02)) (q (w 0x25401780271cfd 0x22944648729089a 0x47408d864b1cc2 0x2c00780710052) (w 0x9e016801f01d6 0x12cc04d8095044d 0x344409040299d6a 0xa408e802d997e))) (q (q (w 0x7c0138ed3026a 0x7e0a1800b001e 0x34444264017802e 0x4d47698029023a) (w 0x7a400f88870016 0x42005c0170286 0x4610283dd018e 0x2c00bc0c312e9)) (q (w 0xe08e8002803f 0x8141ee80c71dc6 0x3b4c3a985fc804f 0x504743801f005f) (w 0x2e00580c30012 0x82c49c83350091 0x134c19a837a803f 0x7e352801f099a))))))) (q (q (q (q (q (q (w 0xc44ba802f0011 0xa2019c1e90016 0x38840448029822e 0x2c01881eb1a2a) (w 0xcc4ba800903d2 0x1ec0148dc8806b 0xd40f58ed3004e 0xc400489750066)) (q (w 0x2aa004c1e90016 0x2d200ac00b002a 0x135c356808b0936 0x9e35280c51dee) (w 0xc400481eb002a 0x25a00ac1e90016 0xca46698dd300ce 0x1e4352808f09ae))) (q (q (w 0x7ac00789851dd6 0x7a400580310012 0x3c0098014801f 0x7a400580311de6) (w 0x7ac00780270012 0x7a400580310012 0x20402d8b1e801f 0x4e19480a10192)) (q (w 0x69405281ff0031 0x24c0098041083e 0xca4070401583d6 0x388404480a902f6) (w 0xc40f580151a2a 0x8f405c401583d2 0x19c433983cb099a 0x8f405e40198d4a)))) (q (q (q (w 0x27c02a801908e6 0x4c0408b1f0106 0x199c05a40138126 0xc0c175401988e6) (w 0x4c00c827f0362 0xc400f86a50286 0x24007801503d2 0xc4017800b03d6)) (q (w 0x4e005800f03d2 0x540f480110061 0xc400981eb0006 0x24005800f03d2) (w 0x54009801b1b92 0xc40f58009001e 0xce4001c1e90016 0x2e27981b68013))) (q (q (w 0x3e1a5811306a1 0x327423b812f1e11 0x1a9a008c0031256 0x1bec15c82c10d0e) (w 0x3274495801100ae 0x2c4d340118006 0x1a44039400b8006 0xc0058bdd01ce)) (q (w 0x4a42f086a1001e 0x4464e84770212 0x8c784400b8006 0x204c64e828d024a) (w 0x15c64e803b0006 0x256a005c0030016 0x4a423b86fb0226 0x3274008800b00e2))))) (q (q (q (q (w 0x904001400b8006 0x461b28002801f 0xa009cc9d0005 0x65c0014015868e) (w 0x6e0ca80028033 0xa00fc1890005 0xd1400140238692 0xa60c28002804f)) (q (w 0xa017c18b0005 0xd2c00140318302 0xd61a780028067 0xa01bc3510005) (w 0x167c00140398582 0xfe1de8002807b 0x26f2020c3690005 0x159c00140438012))) (q (q (w 0x11e06b8002808b 0xa024ca570005 0x1884001404d90ea 0x1565ee800280a3) (w 0xa02cc6250005 0x36c001405d995e 0x1a652c800280cf 0xa035c6fb0005)) (q (w 0x4f4001406d8eb2 0x1ce42a800280df 0xa01dc03b0005 0x3c8c0014075814e) (w 0x1ee07c800280f3 0xa040cf170005 0xb7c001408392b6 0x21e1c88002810b)))) (q (q (q (w 0xa044c9870005 0xf6c001408b820e 0x2461468002811f 0xa004c009009d) (w 0x43c001404f8166 0x27658a80028127 0xa04fc0bb0005 0x319400140a1873a)) (q (w 0x2967aa80028147 0xa053c46f0005 0xd7400140a986e2 0x2b615c80028157) (w 0xa059c0cd0005 0x130400140b58bfe 0x2ee65380028173 0xa05ec1d10005))) (q (q (w 0x3dc00140bf825a 0x31674b80028183 0xa063c3810005 0x38c001406180c2) (w 0x32e0a880028193 0xa066c1310005 0x24fc30e40018002 0x2f4454826c8007)) (q (w 0x2c2c2803d018e 0xa82067cc1512ea 0xddc1178513014e 0x9b403588530126) (w 0x21c454803900a2 0x16144ba8863019e 0x2c2005cc150016 0xc113402b8056)))))) (q (q (q (q (q (w 0xaa001c04d006e 0x15400a8119127e 0x1e2c30e402b8066 0x14653e8066809b) (w 0xac4a480270f3d 0x27435340038006 0x2b4035842300a2 0x244c027808300ae)) (q (w 0xae60a800b0026 0xac2c289130169 0x282015cc150016 0xf40a782f30646) (w 0x31c05e405190c6 0x3c440e54055807a 0x1d3c36c89a3103e 0xd4c5248b370eae))) (q (q (w 0x324000800d02b6 0x1c402b808500d6 0x19e01c804f0026 0x19c041c5850169) (w 0x305401588a90016 0x1b447888bee80cf 0x340ad83531346 0x21403580c90002)) (q (w 0xe4009807100ae 0x19c41088e50106 0x305401588a90016 0x37404080608003) (w 0x47798f03016a 0xac43188a90072 0x312000c00b182a 0x244042809b012a)))) (q (q (q (w 0x1445aa80ca8017 0x1d40624013807e 0x27c00980bb0146 0x161445480b48027) (w 0x44ba80130016 0x1543b6400b982a 0x25d460a800b005e 0x1fa000c0170002)) (q (w 0x1c3b6400b88d6 0xe3c408873a800f 0x2a405380ab044a 0x23c03482f30bfa) (w 0x108c036804500ae 0xfc769803d009e 0x89405385fc8027 0x36c401f8013024e))) (q (q (w 0x44c08ed305a2 0x22046b388868027 0x8ba00bc88f112a 0x2af2015c2211686) (w 0x1dcc0c183d9199a 0x10c03c82230e4a 0x56c00080310052 0xbe1288f088053)) (q (w 0x264ee8009178d 0x1c41d2801d0256 0x451a80131e62 0x2f1c02480168063) (w 0x7446f83530c9e 0xddc018800b0186 0x30403880bd017e 0xf4179803f146a))))) (q (q (q (q (w 0x3262005c0010026 0xf4179800b04c6 0xe7c56a86748017 0x3f479885bb1d3a) (w 0x545a180350116 0xc6000861d006e 0x141c00bc64f002d 0x5a01cc01d0096)) (q (w 0xc400e80391492 0x1c400a8b4300be 0xdc06080130186 0x2c30e803506a6) (w 0x2c0178a350002 0x8464c400b8002 0xeba010c0010266 0x2f407280af153a))) (q (q (w 0x4cc0098f310046 0x8651a80210002 0x3cc40108025008d 0x4c01e82f301fa) (w 0xa010c00b0002 0xcc1bb801f0102 0x1c430e805b002a 0xe000810b0026)) (q (w 0x277200ac04100f5 0x72c36887991502 0xbac52487a90c32 0xac03e80e50036) (w 0x30c03880270442 0x15c00a800d02b6 0x402006c013146a 0x310c08289b9019a)))) (q (q (q (w 0xf141eb865f0cc2 0x26422284670b52 0x18c03280a50f52 0xcc11781190032) (w 0x5410c800d00e6 0x42c02680030466 0x4c061805700e2 0x56c0008a350182)) (q (w 0xa2001c0210016 0x5c00e400d8102 0xec02e8a4906a6 0x4c0618071001a) (w 0x8400580010182 0x840038a350006 0x72001c0530016 0x8a423580078012))) (q (q (w 0x2e401f806f00e2 0x28d4009800300b2 0x2407f8c988013 0x3adc04440098002) (w 0x1c400f80068017 0xf4a003c0130012 0x16e41d48cc1016e 0x118c03b8421012e)) (q (w 0x117427d84f101fe 0x9440fe80070336 0x24072800b000a 0x8e42f9806f0186) (w 0x30400980710006 0xbd2002c001146a 0x140468ef30022 0x30c001800f0532)))))))) (q (q (w 0x3c22001c013146a 0xc76985fd00a2 0x524001c0010026 0x50400140058002) (w 0x108c059802c800f 0x140278057026a 0x400180071da6 0x0)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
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
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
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
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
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
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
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
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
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
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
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
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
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
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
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
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h24 h32 h56 h59 h95 h97 h107 h119 h125
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u88 := (R u24 Z1182 24)
  have u23 := (R u56 (R u32 (R u24 Z1191 24) 32) 56)
  have u22 := (R u56 (R u32 (R u24 Z1197 24) 32) 56)
  have u20 := (R u56 (R u32 (R u24 Z1200 24) 32) 56)
  have u8 := (R u56 (R u32 (R u24 Z1202 24) 32) 56)
  have u96 := (R u32 Z1606 32)
  have u34 := Z1712
  have u98 := Z1713
  have u120 := (R u56 Z2859 56)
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
  have good : Claims4 f s2457769 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z3952,(R u1 Z12 1),(R u1 Z12 1)⟩,Z804,(R u34 Z1906 34),(R u59 Z2914 59)⟩,⟨⟨Z318,Z4038,Z318,Z318⟩,Z1069,(R u34 Z2119 34),(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z518,Z4141,Z518,Z518⟩,Z1369,(R Z2326 u125 125),Z3596⟩,⟨Z650,(R u34 (R u1 Z1663 1) 34),Z2513,Z3847⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3972,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 (R u1 Z840 1) 18),Z1955,Z2992⟩,⟨⟨Z346,Z4057,Z346,Z346⟩,(R (R Z1178 u88 88) u119 119),Z2166,(R u127 Z3291 127)⟩,⟨⟨(R Z561 u107 107),Z4167,(R Z561 u107 107),(R Z561 u107 107)⟩,Z1423,Z2358,Z3653⟩,⟨Z669,Z1764,(R Z2617 u55 55),Z3879⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3994,(R Z191 u66 66),(R Z191 u66 66)⟩,Z917,(R Z2009 u119 119),(R u63 (R u59 Z3024 59) 63)⟩,⟨⟨(R Z405 u88 88),Z4104,(R Z405 u88 88),(R Z405 u88 88)⟩,Z1274,Z2235,Z3434⟩,⟨Z599,(R (R Z1473 u31 31) u61 61),Z2380,Z3733⟩,⟨Z722,(R u98 Z1827 98),Z2697,(R Z3913 u8 8)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4017 u23 23),(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1010 82),(R Z2060 u120 120),Z3110⟩,⟨⟨(R u65 Z447 65),(R Z4122 u107 107),(R u65 Z447 65),(R u65 Z447 65)⟩,(R u82 Z1316 82),(R (R Z2297 u47 47) u61 61),Z3493⟩,⟨Z621,(R u32 Z1513 32),Z2465,Z3784⟩,⟨Z772,Z1877,(R (R Z2752 u119 119) u125 125),Z3932⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3956,(R u65 Z26 65),(R u65 Z26 65)⟩,Z810,(R u34 Z1917 34),Z2947⟩,⟨⟨Z331,Z4042,Z331,Z331⟩,Z1074,(R u34 Z2135 34),Z3217⟩,⟨⟨Z525,Z4149,Z525,Z525⟩,(R Z1388 u95 95),Z2330,Z3616⟩,⟨Z654,(R u34 Z1720 34),(R Z2539 u97 97),Z3854⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3976,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 (R u65 Z866 65) 82),(R (R Z1983 u47 47) u55 55),Z2998⟩,⟨⟨Z351,Z4062,Z351,Z351⟩,Z1235,(R u59 Z2184 59),Z3317⟩,⟨Z565,Z1430,Z2363,Z3668⟩,⟨Z695,Z1782,Z2636,(R Z3897 u8 8)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3998,(R u1 Z206 1),(R u1 Z206 1)⟩,Z951,(R u56 Z2014 56),(R u63 (R u59 Z3031 59) 63)⟩,⟨⟨(R u1 Z414 1),Z4108,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1283,Z2242,Z3452⟩,⟨Z607,Z1490,(R u127 Z2422 127),Z3741⟩,⟨(R (R Z747 u31 31) u47 47),(R u98 Z1837 98),(R (R Z2721 u55 55) u61 61),Z3918⟩⟩,⟨⟨⟨Z275,(R (R Z4023 u23 23) u107 107),Z275,Z275⟩,Z1023,Z2064,Z3115⟩,⟨⟨(R Z483 u2 2),Z4126,(R Z483 u2 2),(R Z483 u2 2)⟩,(R u82 Z1325 82),Z2303,Z3521⟩,⟨Z630,Z1534,Z2478,Z3801⟩,⟨(R Z776 u95 95),Z1887,Z2787,Z3938⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3962,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z818,(R u98 Z1937 98),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z335,Z4047,Z335,Z335⟩,(R u82 Z1109 82),(R u98 Z2151 98),Z3223⟩,⟨⟨Z539,Z4153,Z539,Z539⟩,(R (R Z1393 u95 95) u123 123),Z2335,Z3620⟩,⟨Z659,(R u98 Z1737 98),(R u98 (R u82 Z2577 82) 98),Z3864⟩⟩,⟨⟨⟨Z172,(R Z3981 u23 23),Z172,Z172⟩,(R u82 Z903 82),Z1991,Z3007⟩,⟨⟨Z384,(R Z4081 u107 107),Z384,Z384⟩,Z1259,Z2223,Z3327⟩,⟨Z588,(R Z1442 u96 96),Z2368,Z3684⟩,⟨Z704,(R (R Z1796 u97 97) u107 107),(R (R Z2646 u119 119) u123 123),(R Z3902 u8 8)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4005,(R u1 Z213 1),(R u1 Z213 1)⟩,Z962,(R u56 Z2028 56),(R u59 Z3042 59)⟩,⟨⟨(R u1 Z424 1),Z4113,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1288,Z2265,Z3462⟩,⟨Z613,(R (R Z1499 u95 95) u125 125),Z2435,Z3761⟩,⟨Z751,(R u98 Z1841 98),Z2733,(R Z3922 u23 23)⟩⟩,⟨⟨⟨Z287,(R Z4027 u23 23),Z287,Z287⟩,Z1052,Z2088,(R Z3119 u123 123)⟩,⟨⟨Z491,Z4131,Z491,Z491⟩,(R u82 Z1332 82),Z2309,Z3555⟩,⟨Z634,Z1546,Z2484,Z3809⟩,⟨Z781,Z1894,(R Z2800 u120 120),Z3942⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3967,(R u1 Z101 1),(R u1 Z101 1)⟩,(R Z827 u96 96),(R u98 Z1944 98),Z2965⟩,⟨⟨Z342,Z4053,Z342,Z342⟩,(R Z1126 u88 88),(R u98 Z2158 98),(R Z3227 u125 125)⟩,⟨⟨Z546,Z4160,Z546,Z546⟩,(R u32 Z1401 32),Z2343,Z3637⟩,⟨Z665,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2594,Z3874⟩⟩,⟨⟨⟨Z186,Z3985,Z186,Z186⟩,(R u82 Z910 82),Z2002,Z3016⟩,⟨⟨Z401,Z4093,Z401,Z401⟩,Z1267,Z2229,Z3339⟩,⟨Z593,Z1447,Z2374,Z3716⟩,⟨Z718,(R u34 Z1812 34),Z2681,(R Z3908 u8 8)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4013,(R u65 Z227 65),(R u65 Z227 65)⟩,Z967,Z2044,(R u59 Z3081 59)⟩,⟨⟨(R u65 Z440 65),(R Z4117 u107 107),(R u65 Z440 65),(R u65 Z440 65)⟩,(R u18 Z1302 18),Z2269,Z3467⟩,⟨Z617,(R u32 Z1504 32),(R (R Z2459 u47 47) u64 64),Z3765⟩,⟨Z763,Z1866,(R (R Z2748 u119 119) u125 125),Z3928⟩⟩,⟨⟨⟨(R Z296 u66 66),(R Z4032 u23 23),(R Z296 u66 66),(R Z296 u66 66)⟩,Z1059,(R (R Z2112 u97 97) u107 107),Z3177⟩,⟨⟨(R Z510 u66 66),Z4135,(R Z510 u66 66),(R Z510 u66 66)⟩,(R u59 Z1345 59),Z2317,Z3589⟩,⟨Z645,(R u32 (R u24 Z1617 24) 32),Z2488,Z3829⟩,⟨(R u32 Z789 32),(R Z1901 u97 97),(R u56 (R u24 Z2875 24) 56),Z3947⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3953,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z805,(R u34 Z1910 34),(R u59 Z2916 59)⟩,⟨⟨Z328,(R Z4039 u107 107),Z328,Z328⟩,Z1070,(R u34 Z2125 34),(R Z3203 u64 64)⟩,⟨⟨Z519,Z4142,Z519,Z519⟩,Z1370,(R Z2327 u125 125),Z3613⟩,⟨Z651,(R u34 (R u1 Z1666 1) 34),Z2525,Z3848⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3973,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 (R u65 Z859 65) 82),Z1958,Z2994⟩,⟨⟨Z347,Z4058,Z347,Z347⟩,(R (R (R Z1179 u88 88) u95 95) u119 119),(R u59 Z2173 59),(R u127 Z3293 127)⟩,⟨(R Z562 u107 107),Z1424,Z2359,Z3661⟩,⟨Z670,Z1770,Z2623,Z3881⟩⟩,⟨⟨⟨Z194,(R Z3995 u107 107),Z194,Z194⟩,Z948,(R Z2010 u119 119),(R u63 (R u59 Z3025 59) 63)⟩,⟨⟨Z406,Z4105,Z406,Z406⟩,Z1277,Z2236,Z3439⟩,⟨Z600,Z1478,(R u127 Z2411 127),Z3735⟩,⟨Z723,(R u98 Z1828 98),(R Z2699 u120 120),(R Z3915 u8 8)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4018 u23 23),(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1011 82),(R Z2061 u120 120),Z3111⟩,⟨⟨(R u65 Z449 65),(R Z4123 u107 107),(R u65 Z449 65),(R u65 Z449 65)⟩,(R u82 Z1319 82),(R (R Z2299 u47 47) u61 61),Z3495⟩,⟨Z622,(R u32 Z1516 32),Z2466,Z3794⟩,⟨(R Z773 u95 95),Z1880,Z2753,Z3933⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3958,(R u65 Z28 65),(R u65 Z28 65)⟩,Z812,(R u34 Z1918 34),Z2948⟩,⟨⟨Z332,Z4043,Z332,Z332⟩,Z1075,(R u34 Z2137 34),Z3220⟩,⟨⟨Z529,Z4150,Z529,Z529⟩,(R (R Z1389 u95 95) u123 123),Z2331,Z3617⟩,⟨Z656,(R u34 (R Z1729 u2 2) 34),(R u34 (R u18 Z2551 18) 34),Z3855⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3978,(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R (R u18 (R Z900 u2 2) 18) u20 20) u22 22),(R (R Z1984 u47 47) u55 55),Z3001⟩,⟨⟨Z352,Z4063,Z352,Z352⟩,Z1236,(R u59 Z2186 59),Z3318⟩,⟨Z569,Z1436,Z2364,Z3670⟩,⟨Z701,Z1791,(R (R Z2641 u119 119) u123 123),(R Z3899 u8 8)⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3999,(R u1 Z207 1),(R u1 Z207 1)⟩,Z952,Z2016,(R u63 (R u59 Z3035 59) 63)⟩,⟨⟨(R u1 Z415 1),Z4109,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1285,Z2247,Z3456⟩,⟨Z608,(R (R Z1495 u95 95) u125 125),(R u127 Z2424 127),Z3756⟩,⟨(R (R Z748 u31 31) u47 47),(R u98 Z1838 98),(R (R Z2722 u55 55) u61 61),Z3919⟩⟩,⟨⟨⟨Z276,(R Z4024 u23 23),Z276,Z276⟩,(R (R Z1044 u22 22) u23 23),Z2065,Z3116⟩,⟨⟨(R Z484 u2 2),Z4127,(R Z484 u2 2),(R Z484 u2 2)⟩,(R u82 Z1328 82),Z2304,Z3524⟩,⟨Z631,Z1535,Z2481,Z3803⟩,⟨Z777,Z1888,Z2788,Z3939⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z3963 u23 23),Z88,Z88⟩,Z821,(R u98 Z1938 98),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z336,Z4048,Z336,Z336⟩,(R u82 Z1119 82),(R u98 Z2152 98),(R Z3224 u125 125)⟩,⟨⟨Z541,Z4155,Z541,Z541⟩,Z1394,Z2337,Z3632⟩,⟨Z660,(R u98 Z1739 98),(R u98 (R u82 Z2583 82) 98),Z3866⟩⟩,⟨⟨⟨Z176,(R Z3982 u23 23),Z176,Z176⟩,(R u82 Z906 82),Z1995,Z3010⟩,⟨⟨Z386,Z4083,Z386,Z386⟩,Z1262,Z2224,Z3328⟩,⟨Z590,(R Z1443 u96 96),Z2369,Z3686⟩,⟨Z706,Z1799,Z2647,(R Z3904 u8 8)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4006,(R u65 Z221 65),(R u65 Z221 65)⟩,Z963,Z2039,Z3071⟩,⟨⟨(R u1 Z426 1),(R Z4114 u107 107),(R u1 Z426 1),(R u1 Z426 1)⟩,(R u18 Z1290 18),Z2266,Z3463⟩,⟨Z614,Z1500,Z2446,Z3762⟩,⟨Z752,Z1850,Z2736,Z3923⟩⟩,⟨⟨⟨Z288,(R Z4028 u23 23),Z288,Z288⟩,Z1053,Z2096,(R Z3120 u123 123)⟩,⟨⟨Z497,Z4132,Z497,Z497⟩,(R u82 Z1334 82),Z2311,Z3561⟩,⟨Z637,(R Z1547 u96 96),Z2485,Z3823⟩,⟨(R u32 Z783 32),Z1898,(R Z2801 u120 120),(R Z3943 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3969,(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z829 u96 96),(R u98 Z1948 98),Z2966⟩,⟨⟨Z343,(R Z4054 u107 107),Z343,Z343⟩,Z1167,(R u98 Z2160 98),Z3229⟩,⟨⟨Z550,Z4161,Z550,Z550⟩,(R u32 Z1406 32),Z2345,Z3639⟩,⟨Z666,Z1746,(R u59 Z2596 59),Z3875⟩⟩,⟨⟨⟨Z187,Z3986,Z187,Z187⟩,(R u82 Z912 82),(R Z2005 u119 119),Z3017⟩,⟨⟨(R Z402 u88 88),Z4099,(R Z402 u88 88),(R Z402 u88 88)⟩,Z1268,Z2230,Z3341⟩,⟨Z594,(R (R Z1469 u31 31) u61 61),Z2375,Z3719⟩,⟨Z719,(R u34 Z1813 34),Z2682,(R Z3909 u8 8)⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4014,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z998 82),Z2046,(R Z3097 u64 64)⟩,⟨⟨(R u65 Z441 65),(R Z4118 u107 107),(R u65 Z441 65),(R u65 Z441 65)⟩,(R u18 Z1303 18),(R Z2271 u107 107),Z3488⟩,⟨Z618,Z1507,(R (R Z2460 u47 47) u64 64),Z3767⟩,⟨Z765,Z1868,(R Z2749 u119 119),(R Z3929 u107 107)⟩⟩,⟨⟨⟨(R Z298 u66 66),(R Z4033 u23 23),(R Z298 u66 66),(R Z298 u66 66)⟩,Z1063,(R (R Z2114 u97 97) u107 107),(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z512,Z4136,Z512,Z512⟩,(R u59 Z1351 59),Z2320,Z3591⟩,⟨Z646,(R u32 (R u24 Z1620 24) 32),Z2499,Z3830⟩,⟨Z790,(R Z1903 u97 97),(R u56 (R u24 Z2878 24) 56),Z3949⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3954,(R u65 Z24 65),(R u65 Z24 65)⟩,Z807,(R u34 Z1911 34),(R u59 Z2927 59)⟩,⟨⟨Z329,Z4040,Z329,Z329⟩,Z1071,(R u34 Z2131 34),Z3214⟩,⟨⟨Z522,Z4147,Z522,Z522⟩,Z1375,(R Z2328 u125 125),Z3614⟩,⟨Z652,(R u34 (R u1 Z1668 1) 34),(R Z2537 u97 97),Z3849⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3974,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 (R u65 Z862 65) 82),(R (R Z1979 u47 47) u55 55),Z2995⟩,⟨⟨Z348,Z4059,Z348,Z348⟩,(R (R (R Z1180 u88 88) u95 95) u119 119),(R u59 Z2178 59),(R u127 Z3296 127)⟩,⟨(R Z563 u107 107),Z1428,Z2361,Z3663⟩,⟨Z671,Z1778,Z2624,(R Z3895 u8 8)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z3996 u107 107),(R u1 Z195 1),(R u1 Z195 1)⟩,Z949,Z2011,(R u63 (R u59 Z3029 59) 63)⟩,⟨⟨(R u1 Z408 1),Z4106,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1280,Z2240,Z3445⟩,⟨Z601,Z1479,(R u127 Z2416 127),Z3738⟩,⟨Z724,(R u98 Z1829 98),Z2700,(R Z3916 u8 8)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4020 u23 23),(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1012 82),(R Z2062 u120 120),Z3112⟩,⟨⟨(R u65 Z450 65),Z4124,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u82 Z1322 82),(R (R Z2300 u47 47) u61 61),Z3496⟩,⟨Z624,Z1532,Z2468,Z3799⟩,⟨(R Z774 u95 95),Z1881,(R u56 Z2755 56),Z3934⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3959,(R u65 Z29 65),(R u65 Z29 65)⟩,Z814,(R u98 Z1932 98),Z2958⟩,⟨⟨Z333,Z4044,Z333,Z333⟩,(R u82 Z1107 82),(R u98 Z2145 98),Z3221⟩,⟨⟨Z530,Z4151,Z530,Z530⟩,(R (R Z1390 u95 95) u123 123),Z2332,Z3618⟩,⟨Z657,(R u98 Z1735 98),(R u34 (R u18 Z2557 18) 34),Z3857⟩⟩,⟨⟨⟨Z139,Z3979,Z139,Z139⟩,(R u82 Z901 82),Z1985,Z3003⟩,⟨⟨Z380,Z4064,Z380,Z380⟩,Z1247,(R u59 Z2190 59),Z3321⟩,⟨Z575,Z1440,Z2365,Z3680⟩,⟨Z702,(R (R Z1793 u97 97) u107 107),(R (R Z2642 u119 119) u123 123),(R (R Z3900 u8 8) u23 23)⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4000,(R u1 Z211 1),(R u1 Z211 1)⟩,Z960,(R u56 Z2019 56),(R u63 (R u59 Z3036 59) 63)⟩,⟨⟨(R u1 Z420 1),Z4111,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1286,Z2261,Z3458⟩,⟨Z611,(R (R Z1496 u95 95) u125 125),(R u127 Z2428 127),Z3758⟩,⟨(R (R Z749 u31 31) u47 47),(R u98 Z1839 98),(R (R Z2724 u55 55) u61 61),Z3920⟩⟩,⟨⟨⟨Z277,(R Z4025 u23 23),Z277,Z277⟩,(R (R Z1046 u22 22) u23 23),Z2076,Z3117⟩,⟨⟨Z486,Z4128,Z486,Z486⟩,(R u82 Z1329 82),Z2306,Z3525⟩,⟨Z632,Z1536,Z2482,Z3806⟩,⟨Z778,Z1892,Z2789,Z3940⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3964,(R u1 Z89 1),(R u1 Z89 1)⟩,(R Z824 u96 96),(R u98 Z1942 98),(R Z2962 u123 123)⟩,⟨⟨Z340,Z4049,Z340,Z340⟩,(R u82 Z1120 82),(R u98 Z2154 98),(R Z3225 u125 125)⟩,⟨⟨Z543,Z4156,Z543,Z543⟩,(R u32 Z1395 32),Z2339,Z3633⟩,⟨Z663,(R u98 Z1740 98),(R u98 (R u82 Z2586 82) 98),Z3868⟩⟩,⟨⟨⟨Z184,Z3983,Z184,Z184⟩,(R u82 Z907 82),Z1997,Z3013⟩,⟨⟨Z392,Z4085,Z392,Z392⟩,Z1264,Z2227,Z3335⟩,⟨Z591,(R Z1445 u96 96),Z2370,Z3688⟩,⟨Z715,(R u34 Z1801 34),(R u56 Z2664 56),(R Z3906 u8 8)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4008,(R u65 Z225 65),(R u65 Z225 65)⟩,Z964,Z2041,(R u59 Z3074 59)⟩,⟨⟨(R u65 Z434 65),(R Z4115 u107 107),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u18 Z1296 18),Z2267,Z3464⟩,⟨Z615,(R u32 Z1501 32),(R (R Z2456 u47 47) u64 64),Z3763⟩,⟨Z754,Z1852,Z2745,Z3924⟩⟩,⟨⟨⟨Z293,(R Z4029 u23 23),Z293,Z293⟩,Z1057,Z2100,(R Z3121 u123 123)⟩,⟨⟨Z498,Z4133,Z498,Z498⟩,Z1337,Z2313,Z3572⟩,⟨Z638,(R Z1548 u96 96),Z2486,Z3826⟩,⟨Z784,(R Z1899 u97 97),(R Z2802 u120 120),Z3944⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),(R Z3970 u107 107),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u18 (R u1 Z836 1) 18),(R u98 Z1949 98),Z2972⟩,⟨⟨Z344,Z4055,Z344,Z344⟩,(R (R Z1176 u88 88) u95 95),(R u98 Z2161 98),(R u127 Z3251 127)⟩,⟨⟨Z555,Z4165,Z555,Z555⟩,(R u32 Z1413 32),Z2356,Z3641⟩,⟨Z667,Z1751,(R u59 Z2602 59),Z3877⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3991,(R Z188 u66 66),(R Z188 u66 66)⟩,(R u82 Z914 82),(R Z2007 u119 119),(R u63 (R u59 Z3019 59) 63)⟩,⟨⟨(R Z403 u88 88),Z4101,(R Z403 u88 88),(R Z403 u88 88)⟩,Z1271,Z2232,Z3412⟩,⟨Z595,(R (R Z1470 u31 31) u61 61),Z2376,Z3724⟩,⟨Z720,Z1824,Z2693,(R Z3911 u8 8)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4015,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z999 82),Z2052,Z3108⟩,⟨⟨(R u65 Z443 65),(R Z4119 u107 107),(R u65 Z443 65),(R u65 Z443 65)⟩,(R u18 Z1305 18),Z2276,Z3489⟩,⟨Z619,Z1510,Z2462,Z3773⟩,⟨Z768,Z1874,(R (R Z2750 u119 119) u125 125),Z3930⟩⟩,⟨⟨⟨Z300,Z4034,Z300,Z300⟩,Z1064,(R (R Z2116 u97 97) u107 107),(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z513,Z4139,Z513,Z513⟩,(R u59 Z1357 59),(R Z2323 u125 125),Z3594⟩,⟨Z647,(R u32 (R u24 Z1623 24) 32),Z2511,Z3831⟩,⟨(R u32 Z793 32),(R Z1904 u97 97),(R (R u56 (R Z2880 u55 55) 56) u64 64),(R Z3950 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3955,(R u65 Z25 65),(R u65 Z25 65)⟩,Z808,(R u34 Z1916 34),Z2946⟩,⟨⟨Z330,Z4041,Z330,Z330⟩,Z1072,(R u34 Z2132 34),Z3216⟩,⟨⟨Z524,Z4148,Z524,Z524⟩,Z1381,Z2329,Z3615⟩,⟨Z653,(R u34 (R u1 Z1669 1) 34),(R Z2538 u97 97),Z3852⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3975,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 (R u65 Z864 65) 82),(R (R Z1982 u47 47) u55 55),Z2997⟩,⟨⟨Z350,Z4060,Z350,Z350⟩,(R (R Z1181 u95 95) u119 119),(R u59 Z2180 59),(R (R Z3316 u96 96) u120 120)⟩,⟨(R Z564 u107 107),Z1429,Z2362,Z3665⟩,⟨Z694,Z1779,Z2630,(R Z3896 u8 8)⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3997,(R u1 Z205 1),(R u1 Z205 1)⟩,Z950,Z2013,(R u63 (R u59 Z3030 59) 63)⟩,⟨⟨(R u1 Z411 1),Z4107,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1282,Z2241,Z3451⟩,⟨Z606,Z1481,(R u127 Z2418 127),Z3739⟩,⟨Z735,(R u98 Z1836 98),Z2710,(R Z3917 u8 8)⟩⟩,⟨⟨⟨Z244,(R Z4022 u23 23),Z244,Z244⟩,(R Z1021 u88 88),(R Z2063 u120 120),Z3113⟩,⟨⟨(R u65 Z452 65),Z4125,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u82 Z1323 82),(R (R Z2302 u47 47) u61 61),Z3517⟩,⟨Z628,Z1533,Z2470,Z3800⟩,⟨(R Z775 u95 95),Z1886,(R u56 Z2767 56),Z3935⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3960,(R u65 Z31 65),(R u65 Z31 65)⟩,Z816,(R u98 Z1936 98),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z334,Z4045,Z334,Z334⟩,(R u82 Z1108 82),(R u98 Z2148 98),Z3222⟩,⟨⟨Z531,Z4152,Z531,Z531⟩,(R (R Z1392 u95 95) u123 123),Z2333,Z3619⟩,⟨Z658,(R u98 Z1736 98),(R u34 (R u18 Z2561 18) 34),Z3861⟩⟩,⟨⟨⟨Z141,Z3980,Z141,Z141⟩,(R u82 Z902 82),Z1988,Z3004⟩,⟨⟨Z383,Z4079,Z383,Z383⟩,Z1248,(R Z2192 u47 47),Z3325⟩,⟨Z581,(R Z1441 u96 96),Z2367,Z3682⟩,⟨Z703,(R (R Z1794 u97 97) u107 107),(R (R Z2645 u119 119) u123 123),(R Z3901 u8 8)⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4004,(R u1 Z212 1),(R u1 Z212 1)⟩,Z961,(R u56 Z2025 56),(R u63 (R u59 Z3037 59) 63)⟩,⟨⟨(R u1 Z423 1),Z4112,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1287,Z2262,Z3460⟩,⟨Z612,(R (R Z1497 u95 95) u125 125),(R Z2430 u107 107),Z3759⟩,⟨(R (R Z750 u31 31) u47 47),(R u98 Z1840 98),(R (R Z2726 u55 55) u61 61),Z3921⟩⟩,⟨⟨⟨Z281,(R Z4026 u23 23),Z281,Z281⟩,Z1051,Z2077,(R Z3118 u123 123)⟩,⟨⟨Z488,Z4130,Z488,Z488⟩,(R u82 Z1331 82),Z2307,Z3553⟩,⟨Z633,Z1545,Z2483,Z3808⟩,⟨(R u32 Z780 32),Z1893,Z2799,Z3941⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3965,(R u1 Z99 1),(R u1 Z99 1)⟩,(R Z826 u96 96),(R u98 Z1943 98),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z341,Z4051,Z341,Z341⟩,(R u82 Z1121 82),(R u98 Z2157 98),(R Z3226 u125 125)⟩,⟨⟨Z544,Z4157,Z544,Z544⟩,(R u32 Z1400 32),Z2341,Z3635⟩,⟨Z664,(R u98 Z1742 98),(R u98 (R u82 Z2587 82) 98),Z3873⟩⟩,⟨⟨⟨Z185,Z3984,Z185,Z185⟩,(R u82 Z909 82),Z1999,Z3015⟩,⟨⟨(R Z400 u88 88),Z4091,(R Z400 u88 88),(R Z400 u88 88)⟩,Z1265,Z2228,Z3337⟩,⟨Z592,(R Z1446 u96 96),Z2371,Z3697⟩,⟨Z717,(R u34 Z1810 34),(R Z2671 u20 20),(R (R Z3907 u8 8) u107 107)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4012,(R u65 Z226 65),(R u65 Z226 65)⟩,Z966,Z2042,(R u59 Z3075 59)⟩,⟨⟨(R u65 Z437 65),(R Z4116 u107 107),(R u65 Z437 65),(R u65 Z437 65)⟩,(R u18 Z1297 18),Z2268,Z3465⟩,⟨Z616,(R u32 Z1503 32),(R (R Z2458 u47 47) u64 64),Z3764⟩,⟨Z759,Z1855,(R (R Z2747 u119 119) u125 125),Z3926⟩⟩,⟨⟨⟨(R Z294 u66 66),(R Z4031 u23 23),(R Z294 u66 66),(R Z294 u66 66)⟩,Z1058,Z2109,(R Z3122 u123 123)⟩,⟨⟨(R Z509 u66 66),Z4134,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1341,Z2315,Z3582⟩,⟨Z643,(R Z1552 u96 96),Z2487,Z3827⟩,⟨(R u32 Z787 32),(R Z1900 u97 97),(R Z2805 u120 120),Z3945⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3971,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 (R u1 Z838 1) 18),(R u98 Z1950 98),Z2989⟩,⟨⟨Z345,Z4056,Z345,Z345⟩,(R (R (R Z1177 u88 88) u95 95) u119 119),(R u98 Z2163 98),(R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127)⟩,⟨⟨(R Z560 u107 107),Z4166,(R Z560 u107 107),(R Z560 u107 107)⟩,(R Z1418 u20 20),Z2357,Z3642⟩,⟨Z668,Z1763,(R u59 Z2608 59),Z3878⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3993,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 (R Z916 u66 66) 82),(R Z2008 u119 119),(R u63 (R u59 Z3023 59) 63)⟩,⟨⟨(R Z404 u88 88),(R Z4103 u107 107),(R Z404 u88 88),(R Z404 u88 88)⟩,Z1273,Z2233,Z3417⟩,⟨Z598,(R (R Z1471 u31 31) u61 61),Z2377,Z3726⟩,⟨Z721,(R u98 Z1826 98),(R Z2696 u120 120),(R Z3912 u8 8)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4016,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1000 82),Z2055,Z3109⟩,⟨⟨(R u65 Z446 65),(R Z4121 u107 107),(R u65 Z446 65),(R u65 Z446 65)⟩,(R u18 Z1306 18),Z2294,Z3491⟩,⟨Z620,(R u32 Z1512 32),Z2463,Z3774⟩,⟨(R Z771 u95 95),Z1875,(R Z2751 u125 125),Z3931⟩⟩,⟨⟨⟨Z315,Z4036,Z315,Z315⟩,Z1065,Z2117,(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z517,Z4140,Z517,Z517⟩,(R Z1362 u31 31),(R Z2325 u125 125),Z3595⟩,⟨Z648,(R (R u32 (R Z1629 u31 31) 32) u64 64),Z2512,Z3832⟩,⟨(R u32 Z796 32),Z1905,Z2912,Z3951⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
