import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2577932 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 14631329882) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 62126769446957) (lf 8855446076609772716176) (lf 7986896983)) (node (node (lf 118209782161559) (lf 133057014022256) (lf 118209782161559) (lf 118209782161559)) (lf 35737953558553) (lf 123709622493337) (lf 3227941)) (node (lf 53328528793629) (lf 4228341815) (lf 15101305041) (lf 119856968712216)) (node (lf 3288670247) (lf 15638012041) (lf 68726792478765) (lf 16107044899))) (node (node (node (lf 112161730035853) (lf 128656685744206) (lf 112161730035853) (lf 112161730035853)) (lf 106114751733905) (lf 14564368595) (lf 16712016089)) (node (lf 7969714099905612644488) (lf 136901614297241) (lf 121510733439179) (lf 3244363)) (node (lf 53330676293649) (lf 12953526449) (lf 958565) (lf 113260167282716)) (node (lf 8560118009301034123400) (lf 13758980237) (lf 7449927759) (lf 128654538260526))) (node (node (node (lf 113260302041231) (lf 126458467762266) (lf 113260302041231) (lf 113260302041231)) (lf 1089973376486105250) (lf 3468384250458863616022) (lf 563017031416119356)) (node (lf 120409073885339) (lf 103916399648923) (lf 68725987057741) (lf 3187075)) (node (lf 106113677861009) (lf 1745091) (lf 1044962122311188646) (lf 13087522846)) (node (lf 12684992683) (lf 114912858300559) (lf 16175145137) (lf 131953610063926))) (node (node (node (lf 10182981059645553156114) (lf 16107044965) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 4353710855362368127014) (lf 66526963769431) (lf 2040001)) (node (lf 3468267126628559306766) (lf 68723839311917) (lf 6510338127) (lf 126453501706256)) (node (lf 1482921) (lf 1035945575462789314) (lf 8855486620552901755048) (lf 12483584058)) (node (lf 97318524510375) (lf 62128917192721) (lf 68727597867123) (lf 12483264570)))) (node (node (node (node (lf 2617368583) (lf 15436636262) (lf 2617368583) (lf 2617368583)) (lf 91882494582086001678942224) (lf 102158438002440724053245970) (lf 7986667575)) (node (node (lf 117659959230615) (lf 16241361010) (lf 117659959230615) (lf 117659959230615)) (lf 66524816023605) (lf 9150593986187843240136) (lf 3309863)) (node (lf 35736342749201) (lf 4228309023) (lf 1013430876934635680) (lf 128653061865496)) (node (lf 7046832169) (lf 120410416455883) (lf 132507057873069) (lf 16644333688))) (node (node (node (lf 43432789811215) (lf 13825441870) (lf 43432789811215) (lf 43432789811215)) (lf 8855234388183685070992) (lf 14832836821) (lf 8389615723)) (node (lf 7969822190145161560200) (lf 136902151184537) (lf 120960977617098) (lf 3309923)) (node (lf 123705863954589) (lf 1597507) (lf 2007269) (lf 15369207836)) (node (lf 102816082665643) (lf 8707854109071898132620) (lf 1974385) (lf 102266795671606))) (node (node (node (lf 79724190736521) (lf 136354072559706) (lf 79724190736521) (lf 79724190736521)) (lf 7852236853) (lf 119311441748167) (lf 1007727)) (node (lf 119859250954395) (lf 103366643826858) (lf 123709890977949) (lf 86871082516496)) (node (lf 352291) (lf 1745101) (lf 66528037642343) (lf 123155906297886)) (node (lf 15906250925) (lf 936862535504150670) (lf 64329148424243) (lf 105565599039546))) (node (node (node (lf 116560313417877) (lf 16644874360) (lf 116560313417877) (lf 116560313417877)) (lf 101717107957927) (lf 66526963769417) (lf 136355549806784)) (node (lf 88521357615247) (lf 106115557187741) (lf 6376087583) (lf 136349106503696)) (node (lf 1026919682631073954) (lf 5973352521) (lf 4501501009324950700074) (lf 13825064995)) (node (lf 792729753094504590) (lf 123709085573321) (lf 112434528969722038816768052) (lf 119859653066816)))) (node (node (node (node (lf 110511187435657) (lf 16644595832) (lf 110511187435657) (lf 110511187435657)) (lf 106114751783081) (lf 133605361377491) (lf 66528440295513)) (node (lf 3246879176145877778452) (lf 106115288719541) (lf 51133398278171) (lf 3309875)) (node (lf 35736342732825) (lf 35738222010417) (lf 106994141352965631956762658) (lf 10201563160)) (node (lf 11342766217) (lf 981897982156300482) (lf 1080994217999302828) (lf 102266258800686))) (node (node (node (lf 25840603750407) (lf 126458199326806) (lf 25840603750407) (lf 25840603750407)) (lf 92487031301390908245950482) (lf 9003002018649834406036) (lf 8255332443)) (node (lf 50031738724379) (lf 1531963) (lf 120410617757850) (lf 3342697)) (node (lf 106113677910161) (lf 811075) (lf 4353927054535982596134) (lf 133051376877596)) (node (lf 837765199746654370) (lf 61028331806735) (lf 508967238281003088) (lf 113261912113206))) (node (node (node (lf 7674638247921714299016) (lf 131956428636256) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 16443154611) (lf 118761685926086) (lf 974943)) (node (lf 121508719730843) (lf 1548349) (lf 123709890863261) (lf 102264245534736)) (node (lf 1400995) (lf 56630687948871) (lf 62129453998121) (lf 131951999451166)) (node (lf 61026184060971) (lf 1712209) (lf 4501537041969656250418) (lf 119859250413626))) (node (node (node (lf 47832447000599) (lf 131956831289446) (lf 47832447000599) (lf 47832447000599)) (lf 828762948696850582) (lf 136903762043093) (lf 3293443)) (node (lf 87971601793174) (lf 106115557073053) (lf 1843297) (lf 10939990040)) (node (lf 100617059377319) (lf 14027399367) (lf 129758144512202) (lf 14630469667)) (node (lf 96218677297294) (lf 123709085573265) (lf 134706483601589) (lf 128655746220096)))) (node (node (node (node (lf 2885902347) (lf 123159127523406) (lf 2885902347) (lf 2885902347)) (lf 132504104607919) (lf 1089990970954113218) (lf 545000433883217976)) (node (lf 101715094446217) (lf 106115288719513) (lf 4501428942933745877066) (lf 3260741)) (node (lf 53330676293661) (lf 292768064398032928) (lf 8929278099347788546210) (lf 100066027552796)) (node (lf 15637815465) (lf 7315529805) (lf 7584210991) (lf 117659421818926))) (node (node (node (lf 113810124972175) (lf 136353804124246) (lf 113810124972175) (lf 113810124972175)) (lf 133603213615283) (lf 65426915254343) (lf 8255135803)) (node (lf 50029859659787) (lf 4501284810151336230954) (lf 68725987057755) (lf 3309941)) (node (lf 106113677893785) (lf 1859779) (lf 128108608413863) (lf 95668115193886)) (node (lf 1417261) (lf 4058707078566841499662) (lf 16175177961) (lf 12214640694))) (node (node (node (lf 3422724115) (lf 15435874405) (lf 3422724115) (lf 3422724115)) (lf 1499191) (lf 118211594469526) (lf 778303)) (node (lf 8117414157133615939724) (lf 68723839311931) (lf 995415378645057692) (lf 117657408552976)) (node (lf 1384611) (lf 127008023060679) (lf 132506789404841) (lf 11678277678)) (node (lf 4058562945784431853606) (lf 53331750412305) (lf 134156727894194) (lf 128655343566906))) (node (node (node (lf 47830836371463) (lf 131957099724906) (lf 47830836371463) (lf 47830836371463)) (lf 100617260679318) (lf 123709622509721) (lf 3277077)) (node (lf 1318945) (lf 4362592315) (lf 436900846807679008) (lf 105563317338136)) (node (lf 819750800968704162) (lf 14564335817) (lf 129207784521898) (lf 15435874339)) (node (lf 35737416622097) (lf 123709085524113) (lf 8121147495) (lf 12885917760))))) (node (node (node (node (node (lf 1589410) (lf 15033983072) (lf 1589410) (lf 1589410)) (lf 35737416572945) (lf 1728595) (lf 7986896951)) (node (node (lf 118209782210711) (lf 136355548954736) (lf 118209782210711) (lf 118209782210711)) (lf 66524816023607) (lf 136903762026649) (lf 3309861)) (node (lf 18144022437905) (lf 4228341807) (lf 15101304993) (lf 123155503644696)) (node (lf 3825541159) (lf 1663051) (lf 68727060930637) (lf 16107462768))) (node (node (node (lf 1171471) (lf 131955220676686) (lf 1171471) (lf 1171471)) (lf 132503030800529) (lf 14832804051) (lf 16712016057)) (node (lf 7969822190145161576596) (lf 106115288703129) (lf 121510733439131) (lf 3342667)) (node (lf 88521357631641) (lf 12953526433) (lf 1876195) (lf 117658213859356)) (node (lf 1400875) (lf 14832771277) (lf 7449927727) (lf 131953073193006))) (node (node (node (lf 113261375783055) (lf 128657491050586) (lf 113261375783055) (lf 113261375783055)) (lf 7852171315) (lf 4353854988144777773078) (lf 563017031415988284)) (node (lf 120409073901723) (lf 103916399583387) (lf 68725987057693) (lf 3219847)) (node (lf 123705863905425) (lf 1679561) (lf 127558852591782) (lf 113260301500446)) (node (lf 11611234445) (lf 114912858267791) (lf 1085497268139327664) (lf 133053121708086))) (node (node (node (lf 99516339658901) (lf 16108003440) (lf 99516339658901) (lf 99516339658901)) (lf 4353710855362368126998) (lf 53332287348761) (lf 1974497)) (node (lf 3468267126628559273998) (lf 68723839311901) (lf 6510338079) (lf 128652524994576)) (node (lf 1876137) (lf 1646665) (lf 9150666052578913616040) (lf 12886237248)) (node (lf 97318524510351) (lf 123709085573325) (lf 66528306159669) (lf 13087801408)))) (node (node (node (node (lf 4764852231) (lf 15705071722) (lf 4764852231) (lf 4764852231)) (lf 106114751783085) (lf 120410953392339) (lf 113038991888536552793096246)) (node (node (lf 117659959279767) (lf 16644014200) (lf 117659959279767) (lf 117659959279767)) (lf 35737953443865) (lf 9150593986187708924056) (lf 3244331)) (node (lf 53328528793617) (lf 4228243487) (lf 1859683) (lf 131951596797976)) (node (lf 7046897705) (lf 129206509478091) (lf 130307900154029) (lf 1015843))) (node (node (node (lf 43433863553039) (lf 119861129461846) (lf 43433863553039) (lf 43433863553039)) (lf 1466419) (lf 16443449557) (lf 8389615707)) (node (lf 1269787) (lf 9150449853405433594024) (lf 990912328639266970) (lf 3342691)) (node (lf 88521357598865) (lf 581699) (lf 1892455) (lf 126454307012636)) (node (lf 129204361732267) (lf 1695823) (lf 62129856946257) (lf 105565330604086))) (node (node (node (lf 114908697059465) (lf 14630748250) (lf 114908697059465) (lf 114908697059465)) (lf 12416622771) (lf 119311441748119) (lf 1007711)) (node (lf 119859250970779) (lf 103366643826842) (lf 121510733455517) (lf 10939924496)) (node (lf 417827) (lf 1026937276964864194) (lf 62129454243881) (lf 15369224222)) (node (lf 12684992653) (lf 114363102478478) (lf 4501537042520553046098) (lf 13087752250))) (node (node (node (lf 1237015) (lf 1015909) (lf 1237015) (lf 1237015)) (lf 101717107957911) (lf 53332287234073) (lf 3162371)) (node (lf 88521357582479) (lf 103916399665309) (lf 6376054863) (lf 9664692240)) (node (lf 1368103) (lf 7047094345) (lf 4501501009324950503466) (lf 13825761358)) (node (lf 96768768688294) (lf 132505178595529) (lf 112434676543674628493180980) (lf 123158187999296)))) (node (node (node (node (lf 109961364504713) (lf 1597564) (lf 109961364504713) (lf 109961364504713)) (lf 97318524493969) (lf 981902380739748034) (lf 66528305946681)) (node (lf 3246879176145877778440) (lf 101717107974297) (lf 67626206978123) (lf 3350935)) (node (lf 53328528777241) (lf 292768064666533936) (lf 133606435250403) (lf 86871887822876)) (node (lf 15637749927) (lf 1053955576194228418) (lf 7584211051) (lf 105564793733166))) (node (node (node (lf 43432789794823) (lf 128657222615126) (lf 43432789794823) (lf 43432789794823)) (lf 92487031319405306755432466) (lf 1761367) (lf 8255332411)) (node (lf 32437673615379) (lf 33539064422427) (lf 1810525) (lf 3309933)) (node (lf 123705863954577) (lf 1630403) (lf 4353927054535982366758) (lf 136349911810076)) (node (lf 1053937981860438178) (lf 61028197556239) (lf 508967238281003056) (lf 117659958689846))) (node (node (node (lf 7674638256168252850316) (lf 133055940280416) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12685090997) (lf 972895731106496662) (lf 974911)) (node (lf 121508719763613) (lf 35738222026805) (lf 1008927827197329612) (lf 105562780467216)) (node (lf 1466531) (lf 98531217785703672605851654) (lf 108807456308923179341512744) (lf 133051511095326)) (node (lf 61026184060967) (lf 53331750412365) (lf 134706483585203) (lf 123157785346106))) (node (node (node (lf 30238650327059) (lf 133056342933606) (lf 30238650327059) (lf 30238650327059)) (lf 101167352135846) (lf 119311441764505) (lf 3326211)) (node (lf 87971601793166) (lf 864795044787683500) (lf 436900847076180048) (lf 95667712540696)) (node (lf 127005338443943) (lf 14564270279) (lf 129758144512170) (lf 14631067738)) (node (lf 1450033) (lf 132505178595473) (lf 1103514964915290292) (lf 131954281152576)))) (node (node (node (node (lf 5033385995) (lf 13825253454) (lf 5033385995) (lf 5033385995)) (lf 132503030849681) (lf 6241853525) (lf 545000433077911608)) (node (lf 119307280490633) (lf 136902151184567) (lf 4501428942933745877018) (lf 3293509)) (node (lf 35736342700049) (lf 12953559225) (lf 827491) (lf 102265050841116)) (node (lf 12416524425) (lf 14027432139) (lf 7449960551) (lf 123156980039726))) (node (node (node (lf 113811198713999) (lf 14362312790) (lf 113811198713999) (lf 113811198713999)) (lf 133603213631667) (lf 65426915254295) (lf 68727732084829)) (node (lf 50031738740763) (lf 4501284810151336230938) (lf 53332555816989) (lf 3342709)) (node (lf 123705863938201) (lf 11953940565911115726914) (lf 127008828350631) (lf 100066161770526)) (node (lf 3288703019) (lf 4058707078566841466894) (lf 132507057856721) (lf 15369420854))) (node (node (node (lf 1812127763) (lf 15436914790) (lf 1812127763) (lf 1812127763)) (lf 65424767508519) (lf 1777753) (lf 549504033107984446)) (node (lf 8117414157133615890572) (lf 68723570860077) (lf 1008927826794610844) (lf 119856431841296)) (node (lf 1417379) (lf 127008023109831) (lf 136904835915977) (lf 12214255651)) (node (lf 4058562945784431853582) (lf 62127843434513) (lf 134156727763122) (lf 131953878499386))) (node (node (node (lf 47832447049751) (lf 133056611369066) (lf 47832447049751) (lf 47832447049751)) (lf 1515577) (lf 136903762043081) (lf 3293461)) (node (lf 18144022470681) (lf 4362592311) (lf 436899747296051232) (lf 13087473688)) (node (lf 1035923583082487970) (lf 15638077641) (lf 1941613) (lf 15436374118)) (node (lf 62126769446959) (lf 132505178546321) (lf 8121147479) (lf 13826023502))))) (node (node (node (node (node (lf 2617319431) (lf 1876163) (lf 2617319431) (lf 2617319431)) (lf 62126769446953) (lf 63228026200147) (lf 7986798679)) (node (node (lf 100066162573463) (lf 16107143280) (lf 100066162573463) (lf 100066162573463)) (lf 66524279136281) (lf 123709622395033) (lf 3326245)) (node (lf 35736342749209) (lf 4228341791) (lf 15101272225) (lf 15369175064)) (node (lf 7046766631) (lf 58829979639883) (lf 68727060930605) (lf 16241680498))) (node (node (node (lf 17043571204103) (lf 133054732320846) (lf 17043571204103) (lf 17043571204103)) (lf 132504104607889) (lf 16443416787) (lf 1121530463204868280)) (node (lf 7969822186296669536392) (lf 106115288604825) (lf 121510733373595) (lf 3342675)) (node (lf 88521357631633) (lf 12953460897) (lf 1908965) (lf 119857237147676)) (node (lf 58827831894059) (lf 15906513101) (lf 7449731119) (lf 136351119769646))) (node (node (node (lf 113261375897743) (lf 131956025983066) (lf 113261375897743) (lf 113261375897743)) (lf 4094107701) (lf 4353854988144777674774) (lf 563017030879117372)) (node (lf 102265185861787) (lf 102816351084699) (lf 123709890978005) (lf 83572547584016)) (node (lf 8265006124671624773776) (lf 1745097) (lf 127008761233574) (lf 117658348077086)) (node (lf 15906218155) (lf 113813078204559) (lf 1990771) (lf 136351656640566))) (node (node (node (lf 117108525703317) (lf 16242221170) (lf 117108525703317) (lf 117108525703317)) (lf 4353710855362368028694) (lf 66526426882073) (lf 1974465)) (node (lf 3468267126078467915790) (lf 106115557187765) (lf 6376087639) (lf 131951059927056)) (node (lf 1482925) (lf 5436416071) (lf 1925227) (lf 1335363)) (node (lf 97318524477583) (lf 132505178595533) (lf 68727597867093) (lf 113262583201856)))) (node (node (node (node (lf 2617434119) (lf 16107724912) (lf 2617434119) (lf 2617434119)) (lf 97318524526737) (lf 133605092925651) (lf 2039929)) (node (lf 1253401) (lf 66524816023593) (lf 1794139) (lf 3211569)) (node (lf 53330676293663) (lf 1581121) (lf 63229100089443) (lf 133051108442136)) (node (lf 11879653543) (lf 129207314784459) (lf 1080994218402152620) (lf 1335420))) (node (node (node (lf 25840603750411) (lf 123159664394326) (lf 25840603750411) (lf 25840603750411)) (lf 63225610018867) (lf 16443482325) (lf 8389615675)) (node (lf 32437673631771) (lf 9150418326558640242840) (lf 120960977617050) (lf 3211625)) (node (lf 106113677910169) (lf 614467) (lf 65427989127207) (lf 128653330300956)) (node (lf 129205167038635) (lf 61028331806795) (lf 62129856946225) (lf 12214362166))) (node (node (node (lf 114908697043081) (lf 126458870415456) (lf 114908697043081) (lf 114908697043081)) (lf 12685058227) (lf 119311441649815) (lf 1007679)) (node (lf 86322065875085) (lf 103366643761306) (lf 121510733389981) (lf 95667175669776)) (node (lf 811043) (lf 1630279) (lf 66527500755017) (lf 126454441230366)) (node (lf 15906349229) (lf 114363102445710) (lf 4501537042520553046066) (lf 113262180548666))) (node (node (node (lf 30238650343447) (lf 1876092) (lf 30238650343447) (lf 30238650343447)) (lf 101717107859607) (lf 66526963769369) (lf 3187075)) (node (lf 87421577519247) (lf 103916399599773) (lf 6376054815) (lf 85772107743256)) (node (lf 56628540203047) (lf 7047159881) (lf 4501501008774590709802) (lf 14362001443)) (node (lf 96768768688270) (lf 114912858284177) (lf 136905641320661) (lf 15369502784)))) (node (node (node (node (lf 109962438246537) (lf 117661569302606) (lf 109962438246537) (lf 109962438246537)) (lf 132503030849705) (lf 1089988771796639938) (lf 545000433883349080)) (node (lf 101715094462613) (lf 136901614297269) (lf 51133398212635) (lf 3178821)) (node (lf 35736342732817) (lf 292768064666533920) (lf 8634112179769926238370) (lf 10940022812)) (node (lf 12416589993) (lf 1053962173263995074) (lf 7584211047) (lf 13087653934))) (node (node (node (lf 43433863667727) (lf 131955757547606) (lf 43433863667727) (lf 43433863667727)) (lf 102816619602099) (lf 65426915254355) (lf 8255266907)) (node (lf 50029859659795) (lf 67624059232299) (lf 53332555817045) (lf 3285391)) (node (lf 123708011454623) (lf 1663171) (lf 4353927053985891008550) (lf 10469998620)) (node (lf 1053944578930204834) (lf 61028197523471) (lf 508967238280806448) (lf 119858981978166))) (node (node (node (lf 7674638256168252850312) (lf 136354475212896) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 16443187381) (lf 118761685926038) (lf 909407)) (node (lf 8117288054694580748428) (lf 35738222026797) (lf 1008927827197329564) (lf 13087408144)) (node (lf 1859747) (lf 118211393167559) (lf 108807751456828358694338600) (lf 136350046027806)) (node (lf 61026184060943) (lf 53331750412361) (lf 133605898215603) (lf 12483076154))) (node (node (node (lf 47830836371475) (lf 136354877866086) (lf 47830836371475) (lf 47830836371475)) (lf 101167352135830) (lf 123709622509769) (lf 3350935)) (node (lf 87971601760398) (lf 851282596235411612) (lf 436900847076180000) (lf 100065759117336)) (node (lf 127005875314855) (lf 15638012103) (lf 1062978719843958954) (lf 15033720928)) (node (lf 35737416622125) (lf 123709085556881) (lf 1117027413064843444) (lf 133053792796736)))) (node (node (node (node (lf 95118293082253) (lf 15369617486) (lf 95118293082253) (lf 95118293082253)) (lf 106114751766673) (lf 7852466261) (lf 16712114393)) (node (lf 119309428007061) (lf 101717107875993) (lf 4501428942933745811482) (lf 3342661)) (node (lf 53328528744465) (lf 12953559217) (lf 860261) (lf 105563585773596)) (node (lf 15637881001) (lf 14832738507) (lf 7449960527) (lf 15369355310))) (node (node (node (lf 113811198828687) (lf 123159932829786) (lf 113811198828687) (lf 113811198828687)) (lf 837769598330101922) (lf 52232641470487) (lf 68727731888189)) (node (lf 102815008792731) (lf 4501284810151336165402) (lf 68725718605853) (lf 3252619)) (node (lf 106113677893777) (lf 1646787) (lf 127558852821190) (lf 102265185058846)) (node (lf 7315267629) (lf 4058707078016750108686) (lf 16175177937) (lf 126456051843126))) (node (node (node (lf 3422740499) (lf 15704342629) (lf 3422740499) (lf 3422740499)) (lf 65424767508503) (lf 53332287348821) (lf 2040049)) (node (lf 1302559) (lf 68723570860061) (lf 6510338139) (lf 123154966773776)) (node (lf 1482915) (lf 963883583378350274) (lf 136904835915945) (lf 12215148598)) (node (lf 4058562945784431820814) (lf 62128917192781) (lf 133605831098546) (lf 133053390143546))) (node (node (node (lf 100615985504407) (lf 136355146301546) (lf 100615985504407) (lf 100615985504407)) (lf 35737953558581) (lf 119311441666201) (lf 3178789)) (node (lf 18144022470673) (lf 4362592303) (lf 123709890961617) (lf 113259898847256)) (node (lf 1035927981128999074) (lf 14027399305) (lf 68727060930667) (lf 15704342563)) (node (lf 62125695688721) (lf 132506252353681) (lf 8121147447) (lf 14362894422))))) (node (node (node (node (node (lf 1543626759) (lf 15435874371) (lf 1543626759) (lf 1543626759)) (lf 62126769446929) (lf 63228026216531) (lf 7986798647)) (node (node (lf 117658348617879) (lf 136355683172466) (lf 117658348617879) (lf 117658348617879)) (lf 35737953542169) (lf 136904298930329) (lf 3162407)) (node (lf 53328528793625) (lf 4228309039) (lf 15101206689) (lf 126454038577176)) (node (lf 3825606697) (lf 99740291179273090748661770) (lf 110016382146554406048989228) (lf 16643981347))) (node (node (node (lf 25840603766799) (lf 136353267253326) (lf 25840603766799) (lf 25840603766799)) (lf 8855301943827497320616) (lf 14295916693) (lf 8389615731)) (node (lf 7969822190145161576584) (lf 136902151184553) (lf 120410684874907) (lf 3318163)) (node (lf 106113677910173) (lf 869298094524989600) (lf 1941733) (lf 123155772080156)) (node (lf 90068884478223274941366282) (lf 15906611405) (lf 110620845065368920025317422) (lf 11677958190))) (node (node (node (lf 1187857) (lf 133055537627226) (lf 1187857) (lf 1187857)) (lf 7852204085) (lf 4353854987594686316566) (lf 1007735)) (node (lf 119857371906203) (lf 846779546229620890) (lf 123709890977997) (lf 85771570872336)) (node (lf 319523) (lf 1876169) (lf 1908841) (lf 119857371365406)) (node (lf 12685025453) (lf 114363102478534) (lf 67627817787443) (lf 12214829110))) (node (node (node (lf 116560313385109) (lf 16643981413) (lf 116560313385109) (lf 116560313385109)) (lf 4353710854812276670486) (lf 53332287332377) (lf 1843393)) (node (lf 88521357615255) (lf 106115557187757) (lf 6376087631) (lf 133050571571216)) (node (lf 1876149) (lf 5973286983) (lf 4501501009324950700106) (lf 1597603)) (node (lf 96218744414351) (lf 114912858316945) (lf 68727597867061) (lf 117660629778496)))) (node (node (node (node (lf 92919001391241) (lf 16241942642) (lf 92919001391241) (lf 92919001391241)) (lf 132503030849709) (lf 133605361361107) (lf 66528440393785)) (node (lf 48932092846103) (lf 66524816023577) (lf 52233044189259) (lf 3162419)) (node (lf 18143888220177) (lf 35738356260921) (lf 106993846205060452603936802) (lf 136349643374616)) (node (lf 12416524455) (lf 129207314800843) (lf 1067481769849749676) (lf 100067235512366))) (node (node (node (lf 43432789794827) (lf 15369683030) (lf 43432789794827) (lf 43432789794827)) (lf 63225878470707) (lf 14832803989) (lf 8255332459)) (node (lf 50029859676187) (lf 9150449853405299277976) (lf 120960977551514) (lf 3309929)) (node (lf 123705863954585) (lf 680003) (lf 4353927054535982596166) (lf 131951865233436)) (node (lf 129205167055019) (lf 44535523139599) (lf 62129856716849) (lf 13087719478))) (node (node (node (lf 7674566190327676371080) (lf 128657893703776) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12148170901) (lf 118211661586583) (lf 974959)) (node (lf 103914386186381) (lf 102816283967642) (lf 123709890928797) (lf 100065222246416)) (node (lf 1368227) (lf 47834058006599) (lf 66527500754985) (lf 128653464518686)) (node (lf 1433647) (lf 113813011087502) (lf 4501537042520552914994) (lf 117660227125306))) (node (node (node (lf 47830836387863) (lf 128658296356966) (lf 47830836387863) (lf 47830836387863)) (lf 100617327796375) (lf 123709622509781) (lf 3195139)) (node (lf 720663361889681550) (lf 106115557138589) (lf 6375989279) (lf 86871619387416)) (node (lf 88859811084653856798556166) (lf 7047028745) (lf 129207851638955) (lf 14362632278)) (node (lf 96768768655502) (lf 132506252353743) (lf 136905641320629) (lf 126456722931776)))) (node (node (node (node (lf 109962438312073) (lf 119860592590926) (lf 109962438312073) (lf 109962438312073)) (lf 106114751783057) (lf 1089990970819895490) (lf 545000433883349048)) (node (lf 119309428007063) (lf 106115288719529) (lf 67626206978075) (lf 3227973)) (node (lf 53328528777233) (lf 292768064666468384) (lf 8929260084949279064226) (lf 95667980976156)) (node (lf 11879653513) (lf 1053962173398212802) (lf 7584211023) (lf 113261375242286))) (node (node (node (lf 96217938927759) (lf 133055269191766) (lf 96217938927759) (lf 96217938927759)) (lf 133602945179827) (lf 52232775721031) (lf 8255266875)) (node (lf 32437673615371) (lf 67624059232283) (lf 53332555817037) (lf 3309935)) (node (lf 88521223381137) (lf 1728707) (lf 128108608643271) (lf 10940039198)) (node (lf 1053944579064422562) (lf 4058707078566841499718) (lf 508967238012370992) (lf 123157516910646))) (node (node (node (lf 7674638256168252833928) (lf 15033401440) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12685058197) (lf 118761685827734) (lf 909375)) (node (lf 8117414157133615939732) (lf 35738222026781) (lf 1008927827197264028) (lf 113259361976336)) (node (lf 10773348927599370633250) (lf 127007486189767) (lf 136905372803303) (lf 10604216350)) (node (lf 61026049777679) (lf 62128917192783) (lf 134156727894226) (lf 126456320278586))) (node (node (node (lf 30238650327047) (lf 15436054630) (lf 30238650327047) (lf 30238650327047)) (lf 101167352037526) (lf 136904298930391) (lf 3178773)) (node (lf 87421510402190) (lf 864795044384964764) (lf 436900847076114464) (lf 102264782405656)) (node (lf 127005875364007) (lf 13490512009) (lf 129758144315562) (lf 1876131)) (node (lf 35737416622121) (lf 132505178579089) (lf 8121147507) (lf 136352327729216)))) (node (node (node (node (lf 112710479126669) (lf 126457662455886) (lf 112710479126669) (lf 112710479126669)) (lf 132503030833297) (lf 7852433429) (lf 16712114361)) (node (lf 119309428072601) (lf 136901614297257) (lf 4501428942383386017818) (lf 3211591)) (node (lf 53330676293657) (lf 12953559201) (lf 893029) (lf 13087506460)) (node (lf 15637749897) (lf 15906480331) (lf 7449960495) (lf 126455514972206))) (node (node (node (lf 95668115996815) (lf 14630559834) (lf 95668115996815) (lf 95668115996815)) (lf 1089971177462849698) (lf 4353854988144777773126) (lf 563017031416119388)) (node (lf 120407194837147) (lf 4501284809600976371738) (lf 68725987057749) (lf 3342711)) (node (lf 123705863938193) (lf 1679555) (lf 127558852821158) (lf 105563719991326)) (node (lf 11879686315) (lf 114912858300615) (lf 16175177905) (lf 128655075131446))) (node (node (node (lf 5570224147) (lf 15705350250) (lf 5570224147) (lf 5570224147)) (lf 65424633258023) (lf 53332287348809) (lf 2040033)) (node (lf 3468267126628559306774) (lf 68723839311925) (lf 6510338135) (lf 15369109520)) (node (lf 1417385) (lf 1035941177416278210) (lf 9150666052579048063176) (lf 12482723875)) (node (lf 4058562945234340462606) (lf 62128917192777) (lf 2007157) (lf 136351925076026))) (node (node (node (lf 118208171548823) (lf 15704490090) (lf 118208171548823) (lf 118208171548823)) (lf 35737953558569) (lf 136903762043033) (lf 3195173)) (node (lf 35736342749213) (lf 4362592287) (lf 15101305049) (lf 117657945423896)) (node (lf 1384489) (lf 15638143177) (lf 62129722712141) (lf 15704809578)) (node (lf 35737416605713) (lf 8855378520966094717072) (lf 7986896999) (lf 14630469699))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1e4a446c41108a1 0x1b4a447c1fd040e 0x223e44786cd03f6 0xf5c2cb84e1076d) (w 0x16542cb881e9123 0x1e7c01d86e09127 0xd2a44ac5950b32 0xdc41e5489786f2)) (q (w 0x17e42974899879e 0x21c42cc879e9137 0x16542d187a28f3f 0x7e418c479f8f3e) (w 0x21342a48854913b 0x22862368706913f 0xbfc451c0bb01bd 0x1d543ef84dd021a))) (q (q (w 0x11b438548a59092 0xf2a453c88310a2 0x22ae01d88a987ce 0x228643a88a11099) (w 0xc62456c0ab0595 0xa0c30b48af840e 0x22ce05d87d29163 0xd2a45ac5130a79)) (q (w 0x17e430a48b788fa 0xbec3c748b98a92 0xa3c18c48bb85fa 0x22fe31c865a917b) (w 0x1b82460c2ff01c5 0x9d2461c87107c2 0x165432d48c5831e 0xbec1418260918f)))) (q (q (q (w 0x232e1c784a89193 0x158a466c27b04e9 0x104425448cf8326 0x234e1cd889691a3) (w 0x1dfc00148d5879a 0xfb41a5477f9016 0x6bc0f848d787ce 0x236e0fd831891b3)) (q (w 0x137c086807b1145 0x23762a386149147 0x237e1f0811d09f1 0x1cfa470c3030f25) (w 0x1f42471c7ab0612 0x1ea2472c6350c6e 0x20c2473c2f905f6 0x21c2474c5f90bf6))) (q (q (w 0x20e2475c5930b36 0x23a647488750c0a 0x434476c0bb01c1 0x17ec30487c491df) (w 0x20e42fe87b291e3 0x23541e748f391e2 0x17e42fe87bc91ab 0x1f14303887491eb)) (q (w 0x6940ed48f591ea 0x43408486dc91ef 0xbf417c879091f3 0x23f623084f891f7) (w 0x3d247fc1530005 0x1b0434749018266 0x240e04180f68d1f 0x103422a842b0bad))))) (q (q (q (q (w 0x241e16c8312920b 0x762484c2550be9 0xde422b490b83f6 0x1524299490d86e2) (w 0x24462a4861a921f 0x38a456c2d11159 0x244e184810700da 0xc5248ac24b0479)) (q (w 0x3d248bc10d05b2 0x5dc29f4919826a 0x247603f80f49237 0x3ca48fc07f01e1) (w 0x1dbc0014921807a 0x1d7400149238ffa 0x204c001475d8f5e 0xbe418b49258f1a))) (q (q (w 0x24a62728746924f 0x1f82495c3010e79 0xa496c7d10c56 0xa3b0c7cb0ec2) (w 0x3043b9c8010ee6 0x1d8c001492f8ec2 0x200c00147638fc6 0x19d434e49318eea)) (q (w 0xd2a499c6850676 0xd6c1e3493587d2 0x24d62638934926f 0x248a45bc473116d) (w 0x1fc49cc93109be 0x24f609680f11277 0x20ea49fc3e30695 0x20524a0c75709da)))) (q (q (q (w 0x1d124a1c74309da 0x250e4a184ef09d6 0xd2c3bbc7770005 0x251e2758922928b) (w 0x252619a83370951 0x222a4a5c22b0575 0x1ec24a6c83b0bf6 0x1cfa4a7c8270bfa)) (q (w 0x1eaa4a8c2f9060a 0x1f1a4a9c7e70c12 0x5dc13c49558c12 0x1ecc23087c492af) (w 0xa0c42a49598f6e 0x21524adc7b70fd6 0x5a24aec82d0bf6 0x21b43c687a70416))) (q (q (w 0x2586313864292bf 0x257e4af82110f4d 0x1dbe417876f02d1 0x5a234ac6950675) (w 0x1f7a3c6c86d0f1a 0x1d524b1c7cf0bf6 0x23ca4b2c7450bf6 0x1d52243c479090e)) (q (w 0x1d0a4b3c73b0bfa 0x1f924b4c7510b2e 0x1a124b5c7f30b2e 0x1cea33ac1570cea) (w 0x13743b9468585f6 0x54c13c496d9262 0x30c3b9496f829e 0xccc19b845892e3)))))) (q (q (q (q (q (w 0x25d6183879292e7 0x1d8c4bbc2fb0eb9 0x25ee0d7857692f3 0x25f63f582fb0f6d) (w 0x25fe3fb85f70fe9 0x26063d585fd0fed 0x260e3db85fd10a9 0x26163f386010fe9)) (q (w 0xd824c3c3550799 0x13b441749898666 0x18e4421474b8e96 0x2032472c8e50fb2) (w 0x1e424c5c8090b2a 0x1cf24c6c739060a 0x26364c6830b0606 0x20aa494c9290e89))) (q (q (w 0x24a649484ed09d2 0x263e3a885930e9d 0x1ff24c8c1770a85 0x7c24c9c74109da) (w 0x16743a7499582ee 0xb5c39a49978e86 0x189c32d499985b2 0x26762d287e49337)) (q (w 0xbf439c499f8f26 0xc2c3c949a18e7e 0x15124d0c9a105fe 0x20e24d1c3330672) (w 0xa4d2c75509da 0xa3acc7590f2a 0x25be4b9879592de 0x1dae3fd876b0005)))) (q (q (q (w 0x269e3a9850d0e9d 0x1cda4d4c24f00d1 0x175a3bac77509c6 0x7724d5c5230a52) (w 0x53c0bd49ad8616 0x166c2ca887882f7 0x18142ff8836935f 0xb9411a82c89363)) (q (w 0xde41cd84009367 0x1e8a4dac3cd079e 0x1e824dbc8790b3e 0x1e864db85990b26) (w 0x1e663cc84610f49 0x1e6c4dbc59f109d 0x215c25e883c9373 0xe942c849bb8e4e))) (q (q (w 0x178430c43a58a4e 0x26fe1718314937b 0xaea4e0c6591139 0x48c07849c3845e) (w 0x114a4e3c07f138b 0x172a229c333066e 0x11b430c49c98806 0x27362be863e9397)) (q (w 0xb2a2c7c5270b1d 0x77a4e7c24b04a6 0x274632c8655034a 0x1d524e9c5470c2d) (w 0x10f413149d58bc2 0x10f632c864b0b9e 0x275e43e82830fe1 0x25824eac9d50ead))))) (q (q (q (q (w 0x19ac00049d985ba 0xa144e5466b8cda 0x272e2f086428cdb 0x173a4edc57d0c89) (w 0xa1413249dd8bc2 0x7b40d182bc93bf 0x278e0df81b493c3 0x279614082830e1d)) (q (w 0x279e3ef81a50f49 0x190a4f4c2850c31 0xfac1a549eb8986 0x27be0b681de93db) (w 0x190a4f8c4b30c7d 0x145a4f9c4c305ba 0xf3a28bc1550a46 0x15ec32249f5871e))) (q (q (w 0x10f62f0843c93ef 0xc524fcc2830631 0x7b24fdc65905ae 0x7ec2da49fd835e) (w 0x2806117826093ff 0x280e2a483e10b6d 0x2042502c2830e7d 0x16d2503c7e30506)) (q (w 0x138c3a04a098af6 0x1dd63ba80031262 0x98a505c16d03b9 0x283e1428a0d80da) (w 0x7b24e8c16d13a1 0x7b2508c1c1038e 0x13843b54a13831a 0x27242564a159262)))) (q (q (q (w 0x13ee1f084fa942f 0x286619a83370961 0xa50dc5e11051 0x131449a4a1d9022) (w 0x287e01e8758926b 0x22ba510c5470c35 0x7e437248af8cb2 0x288e0e781fb0f46)) (q (w 0xf32512c6511221 0xa143fb45078a0e 0x11d41aa8456944f 0x28ae2be85b49453) (w 0x5ea282c50501e1 0xd6c1e748c5918a 0x28be26384ae945b 0x1c72518c4c70695))) (q (q (w 0x152430b4a3385ba 0x28de214834a946b 0x115251cc355078d 0x11d41a54a3b86e6) (w 0xe742564a3d88de 0x29062bd863e947f 0x14c2521c4c51461 0x140c0794a4582da)) (q (w 0x292611785ce948f 0x16ca525c3bf08a1 0x197c3f54a4d8a92 0x29463258644949f) (w 0xf3a49fc3e9127d 0x294e19984b101da 0xf261f880390791 0xf1a52ac03d079d))))))) (q (q (q (q (q (q (w 0x64c0bc4a5787de 0x289440489a30a7a 0x1ebc37d8811050a 0x20c03f845b08ee) (w 0xccc3b3897308a2 0x295452b880d0672 0xccc40084e50ffa 0x1dcc2728922850b)) (q (w 0x29664628278944b 0x1bc637d86f10005 0xa1619a83370509 0x195432885491489) (w 0x5660ac800294b7 0x29763b984e70ed5 0x207252fc23b04f1 0x1daa417c82f09d6))) (q (q (w 0x8ec1674947928e 0x24ce499815694c3 0x298e3fe84eb0ff5 0x299636c84eb0dad) (w 0x299e41a84eb1045 0xa12534c6590631 0xa1619a833714a6 0x5b4328865904cd)) (q (w 0x29ae25e864494a7 0x135a28ac5230a29 0x13e226ac4d50692 0x104422a44d787c2) (w 0x29be21685d694db 0xc52538c40f095a 0xe3c1e34a738c9a 0x29de26484ac94eb)))) (q (q (q (w 0x29e6325846309e9 0x37a51dca3b08b1 0x28fc2584a7b8c96 0x19b62fe866c947f) (w 0x29f6276806f01bd 0x196a53fc23b0bb9 0x101c24d4a818bee 0x2a161c984a89507)) (q (w 0x2a1e2cb83d70771 0x18a42c9857d0acd 0xdde1bb80168acf 0x2a2605d830501bd) (w 0xd2a545c0bb0939 0x1272240c4850902 0x121631a8385015e 0x382546c3850ad9))) (q (q (w 0x2b406f4a8f8052 0x11b430d4a91860a 0x5c02b4a938a92 0x2a5e1ad8458952b) (w 0x2a6631584b90939 0xbda509ca1303e1 0x66c00a4a9b8cce 0x1a8a54ec0a30337)) (q (w 0x41c386730d26 0x2a7e2fc865a8d47 0xe4550c12b01e9 0x2a9611d85d89547) (w 0x37a553c0bd01e5 0xf641dc4aa9815e 0xa40714aab8052 0x2abe03d8444955b))))) (q (q (q (q (w 0x37a53ec10714f9 0x14fa558c30900f6 0x13e2559c1750ab2 0x11b427a4ab587aa) (w 0x2ae625c84f4956f 0x13d255dc3d909f1 0xd442224abd8966 0x2b0625c863e957f)) (q (w 0x404561c4c309e9 0x1a7634e833a958b 0x1e3a563c62d0cb5 0x152444d4ac98612) (w 0x28361848a0c9137 0x13d2565c62b0cb5 0x43418a4acd823e 0x2b461af8450959f))) (q (q (w 0xf1a569c5df0c7d 0xf5c2da436186c2 0x2b5e0bd827295ab 0x13ca56cc0bb0935) (w 0x5d429f4adb87ae 0x17bc11b85d895bb 0x1a5e34b833a95bf 0x233e29e88cf0a89)) (q (w 0xafa570c0bb0579 0x1e7c32d4ae38176 0x15860c9856095cb 0x114422c80810915) (w 0x1a6e34d833a95cf 0x2ba631584e90cb5 0x175c2ee82510be9 0x2a2e31c8a8a95d7)))) (q (q (q (w 0x2bb631c80b10939 0x2b42218c0650861 0x4444fd4aef88de 0x2bce1c8857095e3) (w 0xb2a39ccac90e71 0xd6c2284ac985d2 0x2bde1a6889095eb 0xc6257cc34d0775)) (q (w 0xce428b4afb8502 0x14560aa85148a2f 0x5e2120c1530481 0xcdc2094179829e) (w 0x17ce29485f28827 0xd7228cc1550a31 0x54c11f435d8666 0x105e19b8416847f))) (q (q (w 0x6d20d8c1510361 0x5440d941b582a2 0xe4619a83908367 0x106220ac3370829) (w 0x53c0be4419866e 0xd7e199835e82fb 0x242211ec1530479 0x14a42fa49098a52)) (q (w 0x6de0a881b68beb 0xe4a1cac3350729 0xcd41cb4393866a 0x225644a8892872f) (w 0x157a469c33511a5 0x14942b1455f8a4a 0x164629385908ac7 0x24522c6c5270b19)))))) (q (q (q (q (q (w 0x5444f1415382a6 0x69e0a481a6922b 0x17aa2a9c51d0aa5 0xcb41c345eb8a42) (w 0x155628e8554870f 0x8ca2f4c5210bd1 0x52c11842338296 0x8c628f85868297)) (q (w 0x5ba197c32f0811 0xcac1a9416f828e 0xd4e0a685108657 0x244a204c14d0a1d) (w 0x13a4544450f89c6 0x161e26e8a988a23 0x2872483c2f9120d 0x138c47747898f12))) (q (q (w 0x228e18488a291df 0xa21ec5fb0879 0xcb4351415182a2 0x1a8e17f8916865b) (w 0x283a489c30104cd 0xc2413149178612 0x283e26f844493c7 0x2a3a50ec62b0931)) (q (w 0x137455c4a8f89de 0x2bf627180de9533 0x2aba57fc4dd0935 0x56c0014aaf8c12) (w 0x2c06304865a82b7 0x2338c6710001 0x19bc00046738ce6 0x19be33e81568003)))) (q (q (q (w 0x55a33ec67f02ad 0x1a0c0ab467f8d02 0xcee34c833a82af 0x182a2d3c6b70b4d) (w 0x1b04343460b8d7e 0x636180008d03 0x19fa33ec6c30cf9 0x1af434b467f8d7a)) (q (w 0xcee35a833a8d07 0x19c233dc6a70cf5 0x1a9c34d46718d4e 0x19ce34986728d0f) (w 0xa0a7c14f0005 0x554001415d82ba 0x1a4e3b2800282ab 0xa34bc7370005))) (q (q (w 0x1e1400146998ef6 0x1a9e3c180028d37 0xa35ac7150005 0x1d9c0b440038d96) (w 0xd4e198835282d3 0xd4a198c3310811 0x146c19843538a36 0x102640287768663)) (q (w 0x146228ac3390a29 0xce40aa45198a46 0xca6194869282ab 0x1a5a0b4c80502d1) (w 0x202434c451b8e82 0x1a5e407869a8d27 0x1ad234cc80d0d4d 0x1b54001469b8e3e))))) (q (q (q (q (w 0x1a9e2fe88c88007 0x23ba35ac4ed1561 0x138454346b7860a 0x1afe2748a8a8d7b) (w 0x2aba360c10b151d 0x17e454946c389da 0x54e13581528d97 0x126238ac6350cb5)) (q (w 0x153c4994737870a 0x7040d9454d8a9a 0x126a2a7c2cf0596 0xacc2b54765915a) (w 0x1d9e16c89268567 0xd823bbc385093d 0x108c537477b8712 0x176421285dc8f07))) (q (q (w 0x201603d89e28f0b 0x1c52456c3850acd 0x1e8432d47158b3a 0x23be1ca83c69193) (w 0x29aa537c2e10ce9 0x12f42424a6b85ba 0x2a2e28588ac950f 0x176a547c5fd0cb5)) (q (w 0x8ac4664a938806 0x2abe03d80e2919b 0x172a558c39b0951 0x142c2e54b038a1a) (w 0x2c1e1c28a1c960b 0x16c2584c0b10935 0xb8c32145b18b2e 0x2c360e285909617)))) (q (q (q (w 0x2c462b88b0f8af2 0x26f2589c5970cb5 0x18c45404b158bee 0x2c661478910962f) (w 0x8c611886870d65 0x1ab633e86ad0aa5 0x196a359c5e11171 0x189c5404b1b8c5e)) (q (w 0x2c76319865a9503 0x22ba48ec12f1239 0xe141db4b1f851e 0x12f44ec4b218b3a) (w 0x16142c1893293b3 0x161620385ca8b07 0x196a2e5c06f01c5 0x17fc32d4b238c02))) (q (q (w 0x2c9e05584ac964b 0x2ca61c180ab095d 0x1ad2588c38f1621 0x19c06d4b2b8156) (w 0x2cbe2018736965b 0x1152598c18b0aa5 0x100c24c4b3380fe 0xd342018450966b)) (q (w 0x1142448c8910932 0xd6429e4b37882e 0x2cee03f84569673 0x15c259ec51315d5) (w 0x2cc430c4b3f8a26 0x1e6427c4b318c2a 0x1ac633a86b09683 0x190a5a1c35908a1)))))))) (q (q (q (q (q (q (q (w 0x17844e64b4585b2 0x2d2600781a0968f 0x2d2e2a283750a7d 0xc525a6c3d709f1) (w 0xe745794b4f84f6 0x8fa579c513167e 0x2d4616782cd049a 0x2cd25a9c8ff059d)) (q (w 0x184c3214b558706 0xa3410283128c27 0x190c2f385e50b06 0x6b42c8428d8c8a) (w 0x2cda2c1c5790ae2 0x12ba2f2c34506b2 0x8ec1394b378726 0x1aee33a86ba96af))) (q (q (w 0xd2a5acc4c309ed 0x2c325adc4cd0996 0x2c362b88579074e 0x69e33f868b034d) (w 0x90233fc3d709ed 0x1a2e13c82770496 0x3dc22b802315f1 0x234e21088d296bb)) (q (w 0x11ee23d84710695 0x15c42bc858b0361 0x2d7e2ad853c8b17 0x29f259cc55b1671) (w 0x2c9c35a4a7d8156 0xe8c44b4b278806 0x105425448978852 0x2d8e11f82c896c3)))) (q (q (q (w 0x161a5b2c0ab01e1 0x15f42d84b678176 0x1ac57e45b187ae 0x2dae1d1834a96d3) (w 0x2ce25b6c23b0595 0x181c32d4b398a26 0x2dc609280f296df 0xd245b04b738072)) (q (w 0x14f25b0cb11161a 0x101c21f4b7586b6 0x2dde21088ca887f 0x1a325bcc1c50361) (w 0x13da104c2090cfa 0x2d8208bc3e1022e 0x2d6c257467d871e 0x2d862148b768d1b))) (q (q (w 0x25825bbc357078d 0x81433a49618bc2 0x16ac31f42018402 0x17a22d5c5e109e6) (w 0x17a25bdc6870d72 0x10745bd45e98d76 0x926322863f0492 0xf1a31fc38b1151)) (q (w 0xe2c1e346bb8892 0x27b61f289ec9153 0x287251cc3eb1471 0x1ec2884b7b8706) (w 0x2dfe1aa88ee96fb 0x18525c0c24d0479 0x108420b4b838bc2 0x14f41bf88ce970b))))) (q (q (q (q (w 0x2d7e1ab8b5e970f 0x2cea5c4c4070885 0x23fc1654b3b916e 0x2e361aa888c9717) (w 0x12725c7c35508a1 0x8bc4894b918976 0x2e5603e80f49727 0x3d25cbc6531379)) (q (w 0x6642b14b998072 0x137c27a4b9b86fe 0x2e7e31a87be973b 0x1ec255ecabd095d) (w 0x23d25d0c7bf0b3a 0x115a5d1c8f306b6 0x10e427c4ba588f2 0x2e9e275865b0776))) (q (q (w 0x13e25d4c28f0f89 0x2eae270845508b6 0x115a5d6c1af059d 0x144c2bc4af995f2) (w 0x2ec617187c6975f 0x2e725d9c46d09ad 0x164c5154b9d88c6 0x2ed631687a89457)) (q (w 0xc5a4edc62913b5 0x2dc3394bb783f6 0xb7c18a4bb98166 0x91c3214bbb8512) (w 0x19ba123c2df062a 0x19c25dec1f503ee 0xd2a5dfc0b50172 0x55a5e0c4d1099e)))) (q (q (q (w 0x2c725e1c1f503ee 0xe2c4554b1d8bfe 0x22ae06184b08717 0x2f16166824d059d) (w 0x2ec62688bb10e31 0x175a5e3c6630f81 0x7b25e4c42b0842 0x6bc1664bcb8436)) (q (w 0x2f3e0fc8766979b 0x7c25e4c5131791 0x28c25e8ca1302fa 0x24540f84bd38852) (w 0x86c0f7491583de 0x2f409480f297ab 0x2f6601e83cc97af 0xb225edc39b0729))) (q (q (w 0xe7c1c84bdd8472 0x196a5efc5790ae6 0x65c1bb4be185fe 0x5f25f1c04f00a6) (w 0x144c5874be58326 0x17bc2ec4b0f967e 0x194c30c45ef8472 0x2fa60b981ea97cf)) (q (w 0x12725c4c6011711 0x13a40704beb870a 0xd5c1a54bed815e 0x8cc31685ea97df) (w 0x17ae12186910d72 0x1c0a35cc6590629 0x2fc6140895b08fe 0xf1a2b4c1a50ad1)))))) (q (q (q (q (q (w 0xa0418a43eb87d6 0x93417b4bf38cb2 0xb5c5f94bf5838e 0x2fe60618b8a97ef) (w 0x2daa18fc31f1715 0x2dae25884af0846 0x57c0da4bfb86e2 0x2ff648a8bd102fa)) (q (w 0x17742eb82510479 0x2f6e5ed83cc97ff 0x143429a4c0194aa 0xf3446984568a6b) (w 0x11541b9835e91a7 0x10442ee4c0388b2 0x175c12885dc980b 0x8f42ee4c078822))) (q (q (w 0x1d9a11ec411180e 0x11b427d4c09840e 0x302e041896e89f7 0x248a606c17704ed) (w 0x279418a4c0f8106 0x17843364c118cb2 0x5440a781f09827 0xccc19a8a54982b)) (q (w 0x305e01e8c1494ab 0x1dd450a8c1994aa 0x15140c981789837 0x47c3804c1d8a7a) (w 0x30863328844983f 0x2fda299c34d0a65 0x2fc43db4bf78222 0x308e08d88ae97e3)))) (q (q (q (w 0x29a60fc811b14d1 0xb3416782e5047d 0x15e45bc8570984b 0x2494609878896f3) (w 0x309e3ae86611827 0x554614c23d0d2d 0xb3c616c9391857 0x25b449880ed184e)) (q (w 0x286447f81510eea 0x309e3ba896d01da 0x30be3ba80831271 0xa618c35b0a89) (w 0x1dd401c8a1f1382 0x47c619c2811383 0x1d744988c270ec6 0x1bc2613ca15185e))) (q (q (w 0x24ee3ba8c271276 0x115c05383550029 0x9ec141878908fe 0xc49881211382) (w 0x24e44b981590072 0x17844f949c18eea 0x30b43b0869b0f12 0x249406180bf0cc2)) (q (w 0x1d744e08763127a 0x2854498896d0c96 0x1bc44b7893b0eea 0xc9a49ec93b1272) (w 0x198417a8229055a 0x2fc61987630cca 0x3c44b7875d0186 0x4740ac815b02ba))))) (q (q (q (q (w 0x23449c800312e6 0x285401c893b127a 0x24c44b68c1b0eea 0xab407a8774855b) (w 0xf3c5fd83ca85eb 0x1a5c23d8c129277 0x30c253823d08a2 0x1d741e7838901e6)) (q (w 0x2e4c3b0493d82aa 0x1a5c32880f30186 0x113c34985dd02da 0x1bc4035893d06b6) (w 0x554041875d00fe 0xf3a49ec75911fe 0x24f44e0c333066a 0xd641a5493d8812))) (q (q (w 0x24e449e8a1493e7 0x25b460d877505ea 0x3072156c2ad1262 0xb7449242f586b6) (w 0x24f61c785789273 0x192c32c89390575 0x1d7411e8697045e 0x1a6c0aa876112de)) (q (w 0x25b405580c3017e 0x24e63ba82ad01ce 0x2bea5fdc6610fd5 0x240c3ae4c1383f6) (w 0x294a613c7751272 0x8f43b08697045e 0x28640a888ff059e 0x1ac3ac815512da)))) (q (q (q (w 0x1dd449c89031836 0x19646094a53984e 0x1dd452980f6984f 0x2dd442d4a539272) (w 0x3072616c5230a4a 0x1a4c617c35b02aa 0x1dd45298c1b1206 0x234c54b49039272)) (q (w 0x2352469c35b145a 0x14c249cc4210892 0x240c50a45318a1a 0x294e2be856a9207) (w 0x115a46ec45b11b9 0x7ec0ed4c3386b2 0x30de49e877e986b 0xb3c349876113a2))) (q (q (w 0x54450f875d05ea 0x306c4b788ff02aa 0x3ac4b980e90046 0x1dd44818a15055a) (w 0x24345bf42ad92da 0xab449147758686 0x130c27d42ad89be 0xab6156893089bf)) (q (w 0x2c4221ec22f0879 0x23fc13944fb8b16 0x240e21184148b17 0x1dca4b6c5570a7d) (w 0x1c44ef49d189ca 0x141e28382ac93bf 0x285632586511605 0x3022581c6630559))))))) (q (q (q (q (q (q (w 0xa0c4834b7f822a 0x30e632c89be9837 0x15e245ec6591179 0x1b2261dc573073e) (w 0x1b5a61ec02b006a 0x30f661e8743004e 0x22ee45d89750f55 0x22144228a9910a1)) (q (w 0xc2c183873a92eb 0x310601a80e2987f 0x110a621ca990fd1 0x1b4a622c07b0c12) (w 0x311e3f5873f0216 0x3c2517c38d145d 0x2b43974c49817a 0x15ca625c7db0ea2))) (q (q (w 0x182441545898b12 0xd439f4c4d8f6a 0x19345c84c4f8fca 0x30c1674b918cb2) (w 0x1d74180876098a3 0x24ae495873a98a7 0x7aa4ecc5e113b1 0x315e0a88c55829e)) (q (w 0xb0c0f64c5982d2 0x31762038afe98b7 0x317e0a888ff0591 0x1ce25c8c3851721) (w 0x2bac11f4739987e 0x6a419b83410592 0x10240aa8c5918be 0xc1c18087610eb2)))) (q (q (q (w 0xc243ae4c3f8eba 0xc8418d8c3e98c3 0xa6415182a9054a 0x238c17f8684987f) (w 0x238e20385ce8d0b 0x128c631c423082d 0x31961ed8a2a8947 0xb8c633c4bd13b5)) (q (w 0x146c17f876298d3 0x2422636cc3f18d7 0x2582637c5d90f0a 0x30fc3b14c718986) (w 0x31ce25c89da987f 0x1faa63ac17d03d5 0xf6427b4c778cc6 0x238647087c898f3))) (q (q (w 0x161a63dcb4b06b9 0x144c2a24c7d870a 0x1fbc1a887e698ff 0x320e289853e9903) (w 0x7aa129c2530591 0x1512642c195031e 0xf6447e4c87869a 0x31763268c5c91fb)) (q (w 0xb32644c4230825 0x24c2645c1a91422 0x3e4097892311fa 0x1e2400180f112de) (w 0x3dc01b8a1f0ed6 0x30fc17e8c6d0cb2 0x19645a048fd8542 0x3e432c865716ba))))) (q (q (q (q (w 0x1e5c097879b07b2 0x3c409586cd143e 0x31b415080f1013e 0x3dc47e8c3f05fa) (w 0x30fc17d875d18da 0x27c03e875c813f 0x27e61f82fb18da 0x30fa129c24b04a5)) (q (w 0xf84411479792ee 0x12ec39a48fd87b2 0x2e444b849778972 0x1dfc3b5869b0ec2) (w 0x4bc07a4b418156 0x1f5c50186d096bb 0xbe432b87df0fb6 0x5dc5ae89310592))) (q (q (w 0x7cc107820d04d2 0x30fc0f681f11422 0x31b43cb807d0542 0x116c58a88129407) (w 0x29fc03480a1101e 0xcdc1a080bd002a 0x56c3c48761067a 0x280c01b80e902aa)) (q (w 0x27c61f82f904f6 0x1f414e82a10526 0x1d62034cc6d0f2e 0x1a461f809f85fa) (w 0x1a40b4879480d3 0x1e5c03e829d0526 0x5a40a8406998da 0x30fc17c87608f2b)))) (q (q (q (w 0x28460d487589407 0x30fc17e87951406 0x1a43cb829d0526 0x280e4b9815080d3) (w 0x2c56424846d0e01 0xeea470c8fb11c1 0x196455d48fb87b6 0x1f2418087aa9577)) (q (w 0xc043ae4b5d91ce 0x31b6605875c987f 0x1aac1a94c8d8602 0x199c3e94c8f8cea) (w 0x323664687609923 0x199c330848b08a1 0xcf419b83330682 0xdc0014c9382a2))) (q (q (w 0x12c451f8392992b 0x30c50c8150992f 0x326e4b789789933 0x1a46058c9312f1) (w 0x324c19081ec9927 0x327e3338930993b 0x2f45ef8ca19682 0x55464982b10186)) (q (w 0x32766468c9d007a 0xd040b482a715d5 0xb9c47f823f066e 0x32744e782cd059e) (w 0x324c0aa84091816 0x302c4bc42a7991a 0x12e457f42a7854e 0x324e07482cc991b)))))) (q (q (q (q (q (w 0x258204fc09f0ec5 0x302c45d4c9d8972 0x1d72651c661054e 0x1eda652c759060e) (w 0x2ada653c79b060e 0x130c4254ab78986 0x20924bbc9770e4a 0x17843734a1b9436)) (q (w 0x11b45cb4ca98dd6 0x32ae22d8618972f 0x32b61538c0b1949 0x1e8e3e083070f45) (w 0x16da657c6610f49 0xc1c3674cb18cae 0x318428d46cd8d9a 0x29542c18b4098c3))) (q (q (w 0x30544988335067e 0x55415882190cce 0x316c1934cb381e6 0x32943b180f31966) (w 0x2d4a659c79718b7 0x78c16682e502d2 0x202a65ac20b0422 0x276c19a833f0b06)) (q (w 0x24c462c84c302b2 0xb9c1728699124a 0xc9c332866705a2 0x1dfa65bc155196a) (w 0xb0c4988bdf1722 0x1dac0aa83270cce 0x31944924cb98156 0x78c34c8bdf0efe)))) (q (q (q (w 0x25c465c81f30432 0x5543b58cb70186 0x1e5c4bc8c950d36 0x1bc46598ca5007a) (w 0x78e630875d05f6 0x25e465a82e9064d 0x1e5c0f18ca5017a 0xc2428d47978de2)) (q (w 0x1e5e3cb8c609967 0x78c3cb8aa718c1 0x1e5e65a832683c7 0x32b4553c08901e1) (w 0x25e417480f30f2e 0x78c0468ca5017a 0x32d60d78bde8f2f 0x1a643c484df1261))) (q (q (w 0x19943308667124a 0x329464a869b021e 0x25e4079879703c6 0x32de17d876289bf) (w 0x305265cc1af0af1 0x2f7c19a8cbb943e 0x73c0d781550af2 0x2a4e2ef8a9297bf)) (q (w 0x30c6528bdf0efd 0xa9c62d4bdf89be 0x23465280ed0112 0x1e5c4bc830d03c6) (w 0x2e443fd41e389be 0x305448c880314aa 0xa9c01e8ca0854f 0x25e40558ca50562))))) (q (q (q (q (w 0x1e5c34d8bdf0aca 0x78c26f80c30ee6 0x1ed417d87e883c7 0x1fe417d87c6854f) (w 0x1b3c17d86d289bf 0xd0c1a284d88f2f 0x25de4bb89ba9723 0x21124ddc9db1051)) (q (w 0x15f43a74bdf93b6 0x2ade32c8ab698b7 0x11520f1c1e318c1 0xfe41a54ca1810a) (w 0x6ac2c44ca587ea 0x32f62cc85b68b13 0x32160af81b51909 0xd2a584c6391611))) (q (q (w 0x30425643fb87f6 0x14be2ff852e997f 0x22a2660c37f0ac5 0xdcc45a4cc387ca) (w 0x157429f437f86fe 0x33162cc865a8abb 0x3072663cc6f04e9 0xe3c1e54cc9839e)) (q (w 0xfc401d83ca9997 0x1cf43168756999b 0x1e663cc879a999f 0x33463ef84650ded) (w 0x1e221bdc37b0ac5 0x1c0a669c6f108ca 0x215266ac46108ca 0x335666a870f08c6)))) (q (q (q (w 0x20b6416846d0dfd 0x174e12885d30481 0xffe1a2834907fd 0x20b666a882d1071) (w 0x174e22a85d304e9 0x9ca66bc96f1245 0x11b43a44cd98482 0x1bbc33086670eaa)) (q (w 0x302c4164cdb8e7e 0xdd42b04cdd8cc2 0x9dc2e981770c4a 0x328c32e808308ae) (w 0x11b423187f70fce 0x33743f686f90fd6 0x302c3f3437588b6 0x197c37c87f708ca))) (q (q (w 0xac466d83750cce 0xdd661f830505f2 0x199c3cd846d195d 0xac41ba88e10de6) (w 0x302c3cc43758606 0x1586470878f0cc2 0xdc0a7833d0029 0x174e03480a701ea)) (q (w 0x5c42e9812d0ec5 0x116c3ae807d04ee 0xdd42b0806905f2 0xc0615883030602) (w 0xc042b0c6670ec5 0x243c3a6430185f2 0x9dc1a6816b02ee 0x11843a2808108ae))))))))) (q (q (q (q (q (q (q (q (w 0x19943a487550ea2 0x1cfc4c686670cc2 0xdd403483011256 0x194c32b82f9060a) (w 0x30f2180c2b108b6 0x7ba1bac3ef07fa 0x22620ccc1990326 0x16d22e9c343072a)) (q (w 0x32d45a0478f840e 0x295407b80c3017a 0xac40a7893102aa 0xd4429a47999232) (w 0x196432687768a6b 0x1ddc65a880a8eef 0x1d7453f880f080e 0xbec19b8a550ff6))) (q (q (w 0x326c0a781551246 0x2ac06189710ec6 0x1e663cc80f70fcf 0x22660a78a550ed5) (w 0x23e436481210e91 0x1f041eb87b091f3 0xb7405682ba9233 0x263601a87b09257)) (q (w 0x23da5a0c59f0cb5 0x11d45e948f78b3e 0x146619c851897a7 0xab264dc337029d) (w 0xa643ae4285850a 0x23e647c8c469947 0x17aa623c0390a35 0x13b462245c78b8e)))) (q (q (q (w 0x31162728b888bd7 0x2a1a242c4e70909 0x13a44764a8789ce 0x10fe300843e91db) (w 0x2fc2557c4ed155d 0x138c5f04bf1861a 0x15a631b856897c3 0x2a1253dc64d14f5)) (q (w 0x26ac5754cdd9292 0x29ae3168a6a95d7 0x2daa66fc62f168d 0xbec6094b6b9432) (w 0x30d617e8c349827 0x2b0a49cc3371271 0xd0c3bd4ce18232 0x338e272849e8ef7))) (q (q (w 0x13da672c4e50931 0xbf40ed4ce789ba 0x2bee17d8afa99d3 0x172a2a6c51d0a99) (w 0xbf446d45cb89da 0x16ae32a85aa99d7 0x23fa676c4dd09e9 0xc144764cef82d2)) (q (w 0x10fe272843e91db 0x19fa272c309155d 0x167c2b4467f89c2 0x2abe2708b4c8ad3) (w 0x2c4a546c59d1519 0x139c38a4b1389c2 0x300601e8c008e2b 0x2c6a58cc5f91631))))) (q (q (q (q (w 0x12941ca4b1b8c02 0x215c0808734894b 0x1e142fa85d899e3 0x33ce1c78ccc8beb) (w 0x22d244dc5951135 0xe3c49d4cf586ba 0x2f9629c8be49277 0x1baa67bc6591585)) (q (w 0x33da67cc82907b2 0xa4462c4cf78602 0xb744b04cfb852e 0xe461cd839099fb) (w 0x1d8a62ec4b918b9 0x100c6014cff85f2 0x340e1af84569a03 0x27aa682c66519fd))) (q (q (w 0xd4447d4d078c9a 0x3426330876291f7 0x174c4c44d0b85f2 0x338a600cc010ba7) (w 0x343e1e58d0d8706 0x158a688c1130e39 0x542689c53f1696 0x33ba68ac1eb1346)) (q (w 0x4c19381a10382 0xdc03e80eb0abe 0x8dc47f851b067a 0x7ac0f7827704e6) (w 0x1d54488874c8027 0x244434941a18ea2 0xc0432987890d32 0x4c13d8d0b1a0a)))) (q (q (q (w 0x34546858d05060a 0x682009cc3f19fe 0x341418083050ca6 0x24420d0c27b1a16) (w 0x1a4c13d83010ca6 0x20e447d86e88abf 0x195c2af882710ea 0x32b40118d0b0cb2)) (q (w 0x68401b803d0d32 0x6860f78d151a0a 0x93428d80eb064d 0x68413b827319b2) (w 0x30fc18282b10026 0x1ba2009c1ef19fe 0x2afa0d0c8271576 0x822afc6590ca6))) (q (q (w 0xc1428d40218742 0x21dc2a4888a91f7 0x25dc4a4814e9223 0xc0432c84f30966) (w 0x13ce67f86670026 0x2afe17782f118b1 0x199c55f84f31261 0x4c0b88cff064e)) (q (w 0x1b2c37844f3987e 0x327c34c86930f12 0x3414279827b00d2 0x4c0bb8cff1a16) (w 0xf5c44c44f3987e 0x13cc33389310d32 0x4c67f8d0511f6 0x14ce2998bd889e7)))))) (q (q (q (q (q (w 0x213436e83db1032 0x342c32b8653113e 0x30fc009817702d6 0x13cc67f8131026a) (w 0x152429946cb87a2 0xf5c1f086e90dae 0x195c32986cb1186 0x5dc0b58d0b1a0a)) (q (w 0x33fc0988c3f0026 0x341434c83d109e6 0x4d427c88508a67 0x3e41808d0519fe) (w 0x1b2e299865909e6 0x227e0098a55029d 0xd4432b8653121d 0x196427c884d1032))) (q (q (w 0x14cc07c816b0602 0x33fc27981350d96 0x30fc009889f02ee 0x4c0d088548027) (w 0x4d407c8d0b0602 0x227c2798cff0262 0x248c607896e8027 0x4e61f80130343)) (q (w 0x33fa299c6670e91 0x3e467b46cb8cce 0x1b2446f86ee913f 0x227c389813d0272) (w 0x196436587490eae 0x1d442798cff0602 0x1d641828d050026 0x1f407840138606)))) (q (q (q (w 0x13ce35885548603 0x32c2181c3030eb1 0x2582358c01303e6 0x22642c546cb8966) (w 0xc8436486d714aa 0x53c2c5489f842e 0xc1444f87629187 0xc0c0098c3f05f2)) (q (w 0x1daa44fc3e107ae 0xc0c00183db1832 0x237c10b876291bf 0xbe6181801305f2) (w 0x240246fc40719c5 0x14cc4a848fb806e 0xbe6182889f05f2 0xc162b98c3b0b21))) (q (q (w 0x14ce4398549110d 0x84444fc1691829 0xbe435849018416 0x243e63d85448d63) (w 0x25ca4a8c6610f11 0x33fa63dc923181e 0x15243494cb192a2 0x7cc32b85b719c7)) (q (w 0x4c0bb8cb105f2 0x20ea17ccc3f0606 0x1ac261fc8370bc2 0x344a358ccb119c6) (w 0x84417c86b102aa 0x16a4658860d19fe 0x1a6217cc3030026 0xc0c0098cff0432))))) (q (q (q (q (w 0xe7c2c7401385f2 0x1a5c62e892485f3 0xb9c1728c588607 0x163e0408274873f) (w 0x28f2358c23b18dd 0x11942af4c5d89a2 0x21942f0886c8abf 0x178434b4cb190d2)) (q (w 0x33fe3c4892519ef 0x53a11ac23519dd 0x10942f94d0582d2 0x17ce28685d0884b) (w 0x342e44285e11101 0x315268ac9d50ea5 0xcfc2c14d17835e 0x175a68cc339066a))) (q (q (w 0x130c33f4d1b8822 0x45e32c81169a3b 0x8d268fc2e313b5 0x348616782cd05da) (w 0x1862691c23b0591 0xdcc51b4d2593aa 0x28de22a845912e6 0x15ca693c20718c9)) (q (w 0x8d2694c3050392 0x34ae13a827702ea 0x2a4e24d8a930c85 0x2fa2696c6670559) (w 0xccc1b04be98422 0x13d21b0c38f14ea 0x6bc5f44d2f88c2 0x34c60418c0c97d3)))) (q (q (q (w 0xf1a699c19d0b15 0x7ba250c4510942 0x14041564d359132 0xa6c0aa85f49a6f) (w 0x207c0b687b09a73 0x34f600982bc9a77 0x167c28686071489 0x168c2cf886e948b)) (q (w 0x350605687249a7f 0x23da6a1c0e111da 0x167c2b548f78026 0x20f22b5c637034a) (w 0x1ea26a2c819070a 0x270a6a3c013060e 0x2ec6a049c38c66 0x35261c286be9a83))) (q (q (w 0x1f626a5c4631889 0x1bfa6a6c6330c5e 0x98a37fc07b00da 0x28026a7c22f0c06) (w 0x28026a8c0130c06 0x2ec3894a018026 0x1bc3d94d538162 0x12b237fc6ff0dea)) (q (w 0x28de2088a3f146e 0x35561b883791119 0xef26abc8ff0bb5 0x4c56343bd89de) (w 0x356603d8264958f 0x213c6adc2d913b5 0xaee00982ba9abb 0x187e358861f1549))))))) (q (q (q (q (q (q (w 0x277a552c2911a71 0x41418a49df82da 0x6142aa4d5f8502 0x142c2c241858a5a) (w 0x169401a89ac8b0b 0x358e2d1865a9ac3 0x29226b2c0271181 0xbfc28d4a49880e)) (q (w 0x35a6185851a9acf 0x12e1be804b0029 0xdf6511888f0fe5 0x223e2d2859f1041) (w 0x1d322b4c57d0ad1 0x7aa6b5c707020a 0x2baa6b6c2c904d2 0x35be19c83370682))) (q (q (w 0x35c600981e30f99 0x2f2a6b9c23b0bb5 0x16841dd4d75806e 0x18e424e4d7786a2) (w 0xb4c14483129af3 0x9c07043138ca6 0x4d40794d7b8176 0x35fe01188ec9afb)) (q (w 0x29ba6c0c4bf0d0d 0x2f45c54a6f85be 0x12cc22d85089b07 0x361e0e181b49b0b) (w 0x36265ab8c9b14fd 0x1a726c5cc9b16ad 0x362a6c6c4c1097e 0x230a6c5ca7f0c3e)))) (q (q (q (w 0x5dc2c5461f8c3e 0x36263588d889b1f 0x360255ac4691569 0x179c6474d818982) (w 0x340b745e78bc2 0x14fc0cc8d12991f 0x364647f85f48333 0x344a5b9c0bd16e5)) (q (w 0x34ce48d81771a66 0x332a6c9c3830d7d 0xec48a4d958076 0x9ec4614d9782ee) (w 0x366e01b80f29b33 0x1af26cec593158d 0x183c18a4d9f8706 0x183c32386428c1f))) (q (q (w 0xaf4594856c8c1f 0x15b64e48cbe857b 0x1e624e4c2e91b05 0x4c570479983ce) (w 0x19aa570c2d90c5a 0x16545634b29816e 0x15760b9855c997f 0x368616c80130629)) (q (w 0x196a6d1c4b30c85 0x1e142094da58026 0xa0c6d04da78bba 0x1dee1f1877a9b53) (w 0x244a4f0c01313c1 0x319a489c16b00d6 0x1dc33542dd85ba 0x18b4009892a98cf))))) (q (q (q (q (w 0x2a262718a889257 0x22fa6d5c5951061 0x1a0433748bf8026 0x36b62cd88308d03) (w 0x2c724e1c0131385 0x165c2da4daf8b36 0x36ce31b8da49b63 0xae26dac1fb0ecd)) (q (w 0x2d3a0ecc1d904be 0x76212fc2d90026 0xe142b541d98026 0x18b40ec4db78afa) (w 0x193c50041d985b2 0x4c15c4a0183a6 0x2ca60598b288573 0x2d02633c07318cd))) (q (q (w 0xf445154b418026 0xcc42f185cc9b73 0x19c2198c6a902ae 0x1d122f1c031005a) (w 0x2ec5494dbb8dfe 0x35e26dec62d0972 0xb6464e4d79870a 0x36fe16c8960993b)) (q (w 0xc5a6e0c5f7158d 0xb640098ae103a2 0x2ec4a58dbc83a3 0x15da4a5c62d0026) (w 0xfea0e4c1bf0392 0x1ac28843f787ee 0x2b8600e805287f7 0x20da6dec0131639)))) (q (q (q (w 0x67456e4dc38bee 0x3716259867e95bb 0x358a6e3c013118d 0xd44764dc991d2) (w 0x36ba6e6c8151b97 0x5c466c4daf8026 0x37460158ce89b9f 0x1cd26bdc0131af5)) (q (w 0x196a6e9c7310bc2 0x26bc4374dd585f6 0xa0c18a48eb91d6 0x18a43158842935f) (w 0x376662187f89baf 0x221a6edc627108d 0x21226eec5fb0c02 0x21226efc88b0972))) (q (q (w 0x2a643da4de19532 0x379654c87729bc7 0x18626f3c97709e9 0x70417b4de999fe) (w 0x2b0a6f5c2cb059e 0x167c58d4ded88c2 0x2a4e3158a929bdf 0x238a6f8c9bf0e65)) (q (w 0x7bc3ac4df38bc2 0x359e6b3865a9beb 0x37de27a843b01bd 0x21ea6edc62b1bb5) (w 0x1c826fcc6290c4e 0x1ad43e34dfb85c6 0x201630488049bfb 0xd3e1a7845f141d)))))) (q (q (q (q (q (w 0x13926ffc5931089 0x164c4114e018046 0xf5c3724e038b3a 0x222247ec8fd0dae) (w 0x376e6ed884b0c62 0x38162d285a3103d 0x213a08bc4c3022d 0xc45df4e078c52)) (q (w 0x382e31487c69c13 0x383630486050f79 0x13e425c83d9102d 0x8340f64e0f89ea) (w 0x1cea709c1a91c23 0x2ea437a498d931a 0x289c37c4ba993ca 0x1c43774a2793ca))) (q (q (w 0x1f1a70ac4330dfe 0x1bc6204de39bc6 0x84c0b881ee9c2f 0x386e31886969c33) (w 0x236a505c5a31415 0x37dc32d48db8506 0x387627287c09bef 0x374256ac1fb15a9)) (q (w 0x166441141f983f2 0xa0c3674dd18b4a 0xbf43b14e1f8dd2 0x388e38a874e9c43) (w 0x1b6a673c4b919cd 0x2212712c6eb0972 0xb3a713c72f05c6 0x1cb2714ccef0f2a)))) (q (q (q (w 0xb8c4b04e2b8e2a 0x2ec31c8df69c5b 0x193c32488e29bef 0x38be11582ba91c7) (w 0x3362718c62d1095 0x74432d4e3382ea 0x17f439941d18c72 0x23b43f44e358e32)) (q (w 0x20ac03d87b49c6f 0xce4199853c9c73 0x29ee24b8a7a9c77 0x13d210fc21f15c1) (w 0x18ac3e34a7b94f6 0x43417f831895c3 0x38fe31e83149c7b 0xbfc720c1d50631))) (q (q (w 0x118454c4e43821a 0x391e5378d8c9c8b 0x392639982e31115 0x1ea2725c3f3043d) (w 0x7c06a4e4d8176 0x132c03280d49c9f 0x38c631c8e309ca3 0x212444584b91bed)) (q (w 0x279e4f3887c9ca7 0x358200dc01b070d 0xa0c71e425b84b6 0x35862fb8824870f) (w 0x395619c83331839 0x20e20e8c2ff03a1 0x21da6e1cddd1b86 0x18a443c4ddd8972))))) (q (q (q (q (w 0x18d443f4e57910a 0x2826ebcdd71096 0x211272cc429085e 0x211272dc8790c6a) (w 0x208a72ec8850c56 0x209a72fc8210afa 0x1e22730c7b10506 0x20ea731c75d0506)) (q (w 0x181c3d9495592aa 0x21ca706ce0d1062 0x26c64d888310c02 0x1d32732c2fd062d) (w 0x1c82733c7550bf2 0x101c2e84e698232 0x1dc43ff89328ba3 0x12e44214771907e))) (q (q (w 0x72c06a47ff90fe 0x18042f941cb85e6 0x20fe4c0865a8be7 0x1c72499c5a3153d) (w 0x6945714e6b8202 0x12ee25d848495c7 0x1e52736c6330f91 0x180c39d4e6f837e)) (q (w 0x180c2ff87bc9ce3 0x39d6080871a9ce7 0x35343ee863710f5 0x39e6317887e9cef) (w 0x208273dccef1b4d 0x1e2273ec7cd0c6e 0x328e6518e7f8bfa 0x3a0642485fd0f69)))) (q (q (q (w 0x3a0e3ef863710f9 0x3a1643e86351091 0x1f82743c62d0fb1 0x1222744c6370c52) (w 0x18dc3df44898842 0x69443c4e8b8f52 0x375c32d4e8d8fb6 0x1f1c2fe888a9d1f)) (q (w 0x1d3c31487569d23 0x3a566e1865a9d27 0x1cf274bc3d71455 0x21ba74cc7cd006a) (w 0x351c3ac4e9b8bfe 0x1ce40968d4783c6 0x24b6718892c9d3b 0x2a42718c7950609))) (q (q (w 0x2fb43e84e9f8202 0x18e43a34bed8e36 0x18b43c64ea18e7a 0x18b44444ea38ec2) (w 0x189c3ee4ea58c66 0x3aa675287e11d4f 0x3aae3d88a8f104d 0x1f7a756cdd10cb5)) (q (w 0x2102757c7a90bfa 0x17ec4134eb18c56 0x3ad62cc86989d67 0x35ea75bc6b50e91) (w 0x47c3f94d7b8216 0x41c37c4eb98e16 0x47c3774ebb821a 0x17f44414ebd821a)))))))) (q (q (q (q (q (q (q (w 0x181c3834ebf8f82 0x118c53d4ec18dea 0x39ea53dc06f0cb6 0x4043764e7b82aa) (w 0x44c3894ec3820e 0x208a761cec30dde 0xd42e54ec59882 0x1bf423688268b97)) (q (w 0x2fae31a8bea9d8f 0x3b263878e171071 0x1b12765c46d0fbd 0x3b1c1ec86e908da) (w 0x1a6a766c4f509ee 0x3b463788ecf8226 0x2cfe5d781c5167d 0x193c2fd8e5312c5))) (q (q (w 0x11b44454e538866 0x3b2c37b4ed38e22 0x1c8426188289d97 0x13d425c8cf89dab) (w 0x12e47694cf989f2 0x118c41d4ed79d9a 0x89434c4ed98e22 0x33e676b8cf89db7)) (q (w 0x1dfa76bc5fb0edd 0x3acc40a4edd9456 0x20ac3028840902b 0x20ec30288769d67) (w 0x21242fd882a9dbf 0x3b8e72f88289dc3 0x1a5a772c2691a25 0x17ec4414ee79502)))) (q (q (q (w 0x397c3224ee9906a 0x19fc3f94e5f9052 0x3bb633088149dd7 0x19846b48ec90ea9) (w 0x3b262198eed0bf6 0x3ab2776c08704e9 0x1f343328ead8c5a 0x385c3a84eef9ad2)) (q (w 0x3bbc1eb86651ad2 0x3b2627c808d1d92 0x3bbe09e821d064d 0x3a1a778c5fb12a1) (w 0x3a8c6624e879d12 0xe3c59f4ef38d32 0x12ba77ac79f0f42 0x18b4743838f125e))) (q (q (w 0x3bd432d4ef7891a 0x3bdc779c1cf1de6 0x10cc6b48eed046e 0x199477884b3011a) (w 0x18b46624ef59d92 0x199477a871b0e5e 0x3bd62618ef11ad2 0x3a9a77cc38f16f1)) (q (w 0x55433e4ea59d4a 0x3a9432d87a11d4f 0x3bc477a86651d4b 0x3b242198d69039e) (w 0xa6c2fd87889de3 0x18b477b871a9deb 0x73c3328ea51de6 0xa4426184b30866))))) (q (q (q (q (w 0x35a47648ef11dea 0x19844b28ac69d4b 0x19943a84ec98866 0x1cf476485991de3) (w 0x3a9627a8ea5020e 0x3a9675281070a35 0x1bc0838c411051 0x3a9675289249d93)) (q (w 0x41c75286611ca5 0x144440b4e539ad2 0x33144224ef38f9a 0x24b472984b90cca) (w 0x9da77bcea51ad2 0x23a477dc175010e 0xa5c219808d0cc2 0x2092729c4631ca6))) (q (q (w 0x3bb277ec1071c2e 0x23477a8eff8476 0x394c33084331b86 0x3bce6208ef29ca7) (w 0x212a70bce170f99 0x35a453d84f51dee 0x118c7528e53020e 0x211428887da9deb)) (q (w 0x3a9477a85990cca 0x3a960378463020e 0x3a9411d8aa51dfd 0x266a752c08d0866) (w 0x3b243328efd1ba2 0x37e473c88889deb 0x1e8473cc65b1bf3 0x3bd43328ea71def)))) (q (q (q (w 0x394c2198d69039e 0x2a6443b4ea79d4a 0x2e244404efd9082 0x3c0e6628f01908a) (w 0x3a9c782cddb0cca 0x1bc2318d691d4a 0x18b470b4ea59ca6 0x3b243328dd10cb6)) (q (w 0xa5c7764e17820e 0x12c42ea8b0c9d4f 0xe3c7538a7d095e 0x29f63328433011a) (w 0x3a1e7448e8710fd 0x199453e87a10cb6 0x394c6b481cf1c2e 0x3bec5724a7d9d4a))) (q (q (w 0xa5c04681cf0866 0x394c53e892d1d4a 0x145a53ec6651ad2 0x232270bc1611c66) (w 0x3bd4332867d1cee 0x394c2198d69039e 0x3a9414b8a7d1c2e 0x196c2d18efc9193)) (q (w 0x23244968f031566 0x41c6b48a7d1c2e 0xa5c729806f08c6 0x23477f48c99d4a) (w 0x232475282970866 0x145c0438d2a94fb 0x199477b815f0cfa 0x3c1414b8433011a)))))) (q (q (q (q (q (w 0x35a40e78a7d1dea 0x3a94729806f08c6 0x9bc60248c99192 0x144c6898b3d120a) (w 0x9ca482c4111356 0x23fc6b78a7d829e 0x385e3308d2b9ade 0x24241a2842b15a1)) (q (w 0x176c1358c028857 0x10ae2088d6f0856 0x24241a4842d19b9 0x104421589051aae) (w 0x385c14d8d6f1246 0x385a215c8c90cca 0x28aa215c42b052e 0x554586490587c2))) (q (q (w 0x1044332838f1196 0x2bd40aa8b869807 0x23fc6024d5786b6 0x19846b78d570a2a) (w 0x10444d586651806 0x10ae464842b1246 0x20ae4158dcd0f9d 0x1d82601c4b90cfd)) (q (w 0x2d9e3b9878d16ce 0x38944258b151c1d 0x34e26e6cecd19f2 0x3bba707c29119de) (w 0x35bc0ad4e5385e2 0x1ac7794e0f9c1e 0x113c2a24ea59ad2 0x3b266b48ef29d4f)))) (q (q (q (w 0x25ba753c5d51d4d 0x2324083882b1d4a 0x2ec425442b8856 0x330457a482b8fc2) (w 0x29f41378ea70a86 0x23fc56b454386b6 0x19943308d6f0a86 0x23242158923039e)) (q (w 0x17545c384568a87 0x14ac54b835b185a 0x9dc332866102f6 0x73c491854304ea) (w 0x1f7a0bdc42b1192 0x34e2215c7d70bf2 0x248c4b7829104d6 0x35bc0ac88c902f6))) (q (q (w 0xd24245417b8cc2 0x33060aa8d888a87 0x1e220bdc17b0cc2 0x21ca69cc78d1dce) (w 0x221a6c4c5f70bf2 0x17fc6ce4ea58bfe 0x222c49587329d4f 0x30fc45c4ecd8fbe)) (q (w 0x20e441688351062 0x221454088809dcf 0x209454088289103 0x3bbe6c4865a9ddb) (w 0x3bce3f081a510fd 0x1f3441485f71d59 0x3ab676283d7104a 0xcd40ae815b16cd))))) (q (q (q (q (w 0xd6c49b8a750706 0x11b427c83d11d5a 0x2d9e0838d690f12 0xd6c5ba837b0799) (w 0x38c0118035104e 0x35a475684f886f7 0x2e1c64d8af49d5b 0x344c295835b185a)) (q (w 0x3b142368eac9d8b 0x35a45b3851906f6 0x21d21bdc06b020e 0x1e7c3ef8887163a) (w 0xe3c27d4b1d839e 0x13ec6f2892489f7 0x35a458e846d1d5a 0x2c760e78517020e))) (q (q (w 0x21d443e8ea71105 0x2d9e3ef888b110e 0x1e7c58e8e771dde 0x5ec0e7806b06f6) (w 0x23246b489230cca 0xdee4648cd70cc2 0x3bbc4418b4d104d 0x1e7c75481071ad2)) (q (w 0x13ec6f04b1d839e 0x13ee28b888b16ce 0x13ea5b3c1611c65 0x35a43308b1d1dde) (w 0x19943cf8ea9020e 0x5ec1bd829716ce 0x168c59244fb839e 0x11b433088a1110e)))) (q (q (q (w 0xdec14b8b6709f6 0x2346b484f11d52 0x3a9443a437b82f6 0x3bb441344fb9b12) (w 0x9dc4b9814e9143 0x2c96292853c963b 0x22845a688811105 0x19943308d691ba2)) (q (w 0x3b12440c10702f6 0x2204450c92302aa 0x220633288c90cc2 0x196a5a6cd1902b5) (w 0x2d3473c4d8989f6 0x1e7c56b8235169b 0x34e256bc66109f6 0x13ec56b8291169a))) (q (q (w 0x1994440879f0cc2 0xdec0bd8d69039e 0x22066b088268523 0x56256bc5ff10e1) (w 0x2b925a6c1751346 0x56269cc4fb039e 0x2d3469c8df91a32 0x35a414886650cc2)) (q (w 0x2be2148c37b02f6 0xd41eb8c4100d6 0x198441688831d8e 0x2346b484f11ba2) (w 0xa44236845b020e 0xd6c22b437b8cca 0xdec33088a095f3 0x266a1bdc6651192))))))) (q (q (q (q (q (q (w 0x1984769888709f6 0x19941bd88a18f3e 0x5ec0468d69039e 0x23fa1bdc29108da) (w 0x5d433082731022 0xdec33288a1052e 0x73c0bd829108da 0x205a0bdc08d1ad2)) (q (w 0x2352148c7cd0c72 0xd6c516837b866a 0x232609e80d69143 0x31ba0bdc17b0a35) (w 0x10446ab4b4d9dca 0x355e2cc8a809a73 0x1bc26b0c22b1255 0x24ac3974de182f6))) (q (q (w 0xf3a6f2c8850fb6 0x3584398437b86f6 0x370c2fb858f0fba 0x1c346ab870e9c67) (w 0x335a73bc7110e16 0x17dc34b4ea58102 0x3aa43c4865b1d4f 0x5547184ead8cc2)) (q (w 0x2112718c2ef05e2 0x1b940e48d7b071e 0x1f6c76d81cf0452 0xc9c75685991ba2) (w 0x39dc09c8b671c62 0x5ec70b86650cc2 0x38cc44441c99ad2 0x3aa432d42298bee)))) (q (q (q (w 0x7243c482291ad2 0x19846b4817b1cee 0x3b326bdce170cca 0x370c114858f0456) (w 0x38c602280528453 0x16644428ac50e5d 0x72633281c91af6 0x1e846b48e171d59)) (q (w 0x7260e786650392 0x163c05180630481 0x11844a84d7b8102 0x4e470b8d7b1246) (w 0x33144414d7b88b6 0x5412780a4998b 0x163c22b83590482 0x331423089230102))) (q (q (w 0x37846bd845b0452 0x3aa46b481c90cca 0x2963308e1716ce 0x115405184271351) (w 0x3312114c0810b1e 0x8a46e1892308c2 0x3aa433080a50282 0x35a46f08d7b1c2e)) (q (w 0x29633281c908b6 0x3aa427d866515c9 0x2946b481cf1c2e 0x24ac39540a58cc2) (w 0x1b220e4c7d710ee 0x29428d4241920a 0x163e54f8706814b 0x142c28985690e11))))) (q (q (q (q (w 0x1c4414b829b169a 0xa64332870b0dee 0x16642c7817b014a 0x1c3c6b486650e16) (w 0x1bdc388862d0536 0x15a60bd80a50532 0x1c343328d570e15 0xa6c3878d690ad2)) (q (w 0x5ec05282990e22 0x2d5c6b7814e814b 0x15a668c88c282f7 0x183414c817b1d4d) (w 0x199414c85688b1f 0x163c73c80a51bc2 0x378414c860d02f6 0x3ad46b480a512a2))) (q (q (w 0x5442bc40a58cca 0xba409c83268ad3 0x241619a88c28b1f 0x24141e383331185) (w 0x25466d287609257 0x26a638584631069 0x2b9636383e10e5d 0x2d3643886051069)) (q (w 0x2d5e39586050e45 0x331637b84630f9d 0x2b0e27c8ac315c9 0x2b0c37584d71109) (w 0x1bb423187229587 0x2b0e4168ac295cb 0x248a58ec0831639 0x4c34b8b1d1646)))) (q (q (q (w 0x199434c85990ec2 0x2c7670b8ea9014a 0x249434d8c710f11 0x20c07a4b238d2e) (w 0xcfc26d84a89aaf 0x35ee19b8341066a 0x378614b829b1c1d 0x37044924e0f963a)) (q (w 0x370634b87890ec2 0x1f843ee8b970fbd 0x2c225cbc0130dee 0x3ad46e04b098806) (w 0x383c58e829b0cca 0x303c5c48772963b 0x12925c4c06b0d2e 0xf428d44a5873a))) (q (q (w 0xdf60e7837c9b83 0x1bc2707c0ed0a35 0x1f43784e3380fe 0x385612c8e149cef) (w 0x22ea651c2a91945 0x4c15f48bb9d3a 0x35de2758d76857f 0x3a7a590c4e71641)) (q (w 0x18d454644e389c6 0x35663048d58951b 0x2ad26afc2fb1abd 0xcfc3bd44e189c2) (w 0x227617e889c8ef7 0x8c2279c51d09e5 0x5342f342318a3e 0x147e3188a48829b)))))) (q (q (q (q (q (w 0x2d022f3c0131a85 0x193c0ec4a498c6e 0x2ad62d28ad483b3 0x7e2505c3071415) (w 0x4246b241f98b4a 0x236e18388da95ab 0x1a32571c63515c5 0xbec4fc468d9432)) (q (w 0x2aa626e8aa893f3 0x186a5a0c4ef1881 0x18bc2f94c418bf2 0xaf631b82bc8be7) (w 0x252a198c5f70661 0x144c2eb44dd89ba 0x252e1848d588c5f 0x29326a1c0131a9d))) (q (q (w 0x139c5f54a4d8b2a 0x536290814c89cf 0x172a28fc6090a3d 0x4c57145218616) (w 0x16ae32485aa8b97 0x2aa2567c2ff159d 0xc2c5a04aa98202 0x183e329860e95c7)) (q (w 0xb2215ec0130579 0x2cda4d9c9b319de 0x325c20a84230692 0x3e43308ac297d7) (w 0x49c332812d0262 0x6ca561c4f1014a 0xba419382cd037e 0x286446141bf817a)))) (q (q (q (w 0x2d1c34b4d4f8186 0x1e243bf8699124a 0x39da6accdf9168f 0x35626b2c0f11d9e) (w 0x6fc6a78e7992ee 0x2940e7866109e2 0x6fe5618665163a 0x2f41748d191715)) (q (w 0x2d4e0a88b529a9f 0x3a7e0618e9d9432 0x34be3c48d2f1245 0x25c44918a830d2d) (w 0x376c6978d650156 0x3a7c33084f112ee 0x2c7405281bf1a9e 0x6fe70b8ac30cca))) (q (q (w 0xba4078826b0595 0x13c473c4d4f817a 0x3b446974d659d3e 0xa6414d84f112ee) (w 0x29458e8e9f037e 0x2b0c58e80a51a9e 0x54469141bf837e 0x29460581be8537)) (q (w 0x1b642fd86e8814b 0x1b6676b8788837f 0x24c2561c57d109d 0xc8c4614b1d826a) (w 0x2b260608ac88647 0x3192697c0a51261 0x199c69741fd83fa 0x34be06284ac98cb))))) (q (q (q (q (w 0x1f3a526c57d1499 0x2c439a4cd199a2 0x1f4425e871a8163 0x35de1ed8d769c2f) (w 0x14ca73cc20b0469 0x344a299c9110bc2 0x6bc4d9491182ee 0x3a9e2ca8efc9367)) (q (w 0x1d44385806f1e01 0x379c0938e951d4e 0x3b9c4168ea901f2 0x1f3c23087d280df) (w 0x11846d588348f9f 0x36ae7548eef1bce 0x20f43e989d90e4d 0x214e6d5885710a6))) (q (q (w 0x224c43885a11045 0x19f44ecc65b1127 0x6bc68c8c549b57 0x370c6d5806e9bcf) (w 0x3112037cea90a2e 0x31c1654dab88c2 0x1f6c52687d69d2b 0x379a526c7d90fc2)) (q (w 0x1c6a4d9c9b30416 0x1f6c3e986d1022e 0x196a753c0130fc2 0x1a6c67f878d1a0e) (w 0xba417282e71262 0x1c6a173c2d11b86 0x1f843ee87d318e2 0x4c326865705ce)))) (q (q (q (w 0x268c6c742e785a2 0x2e5c3e9464d82ee 0x166c43b4b978026 0x36b44194ead90fe) (w 0x21342d088189b5b 0x3b3e2d088289d9b 0x1a6267bccf70c81 0x118441d4ed18b2a)) (q (w 0x166c3eb4ed390ae 0x166c3964ed78fb2 0x166c4214ee58e56 0x32b44614ee79082) (w 0x2b9a776c43318f6 0x185a77ac3330682 0x13ec34c8cff19c6 0x29360098a4c99c7))) (q (q (w 0x210277bc3e11c49 0x17e46d24efb8972 0x36f62ca8dbc9dfb 0x1bdc3e98bb30da1) (w 0x373e0b08dce9767 0x21122d5c4b90b55 0x64c7624eff9532 0x23da762cb751862)) (q (w 0x2d0c1a54f01806a 0x3c0e0358ae29687 0x207a782c78315d5 0x3b3c43b4f078b3a) (w 0x373e14b8dce9d9f 0x1d443aa88b90e99 0xcd401f83ce9e13 0x1654426403f8666)))))))))) (q (q (q (q (q (q (q (w 0x11844984f0b90a2 0x21423b7c76f0f12 0x3c36441883508c2 0x213a3e7c7cf0fbd) (w 0x1bca787c7d30c6e 0x31943ac46f3956e 0x20446f6869a956f 0x319607c89230646)) (q (w 0x20b434c84d70005 0x3e4632813d0272 0xc8a26bc6650cce 0x2e2226bc4d71026) (w 0x199c03e882d1d3e 0x79416083269713 0x3c413b827501ea 0x35925c4cab71712))) (q (q (w 0x2e2418d82971366 0x353c3328ab709ae 0x230a4d9c4d71712 0x39e474a4b899af6) (w 0x2e2619382111712 0x199c5c482d11645 0x26ce55b84d71366 0x8d413981e10591)) (q (w 0xc9c108c20b0422 0x2adc26b89b305d2 0x26ce0d4879489af 0x2c8e13d8ce30f11) (w 0x5ea26bc66509ae 0x3bd20bdc23b154a 0x230c552c33d066e 0x199c0bd84d71713)))) (q (q (q (w 0x5ec3328b2289af 0x844191832682f7 0xe7c0b8858a8423 0x135c4018211063a) (w 0x5ee55b866702f6 0xc6c67d81a91ad9 0x5dc4d18d8f0642 0x1f7a0bdcab702f6)) (q (w 0x23ac32d8013149a 0x9bc0ae8cd88423 0xc14108431b82f6 0x199413b832383c2) (w 0x3aa455b820b03e6 0xe7e27d851702f6 0x1a4c34c84610d65 0xc6c4088813101e))) (q (q (w 0xc6e4918665073e 0x199418d832304e5 0x3aa455b820b03e6 0xc6e27d851702f6) (w 0xc8e66d8d151e11 0xc1427d8ea90421 0x2a9447f827303c2 0x199c33285170636)) (q (w 0x2adc10581f302f6 0x1a4c65f869883c3 0x73c11b876112be 0x8de03e851a8423) (w 0x1e2218dc1550609 0x29f410886930bf2 0x2adc33281e11ade 0x4e475341e182f6))))) (q (q (q (q (w 0x4c3ef87db1766 0x4e4429421181f2 0x1be10880f900de 0xe7e441859510e9) (w 0x23ac449867d00de 0x199c33282111b12 0x199c5c485171d52 0x1be0bd81e1064e)) (q (w 0x4c3f08ac50e35 0x165432d80131d96 0x50419181c91bca 0x8ac037813d0262) (w 0x7841938665061a 0x4f627d817b1d52 0x5040438aa514f9 0x4f413a806f0262))) (q (q (w 0x34ac0f083270cce 0x4f655f82e680df 0x4f4777898b1185 0x3aa418e86670cca) (w 0x36f43ef413d9b9e 0x4f44418875110e 0x2adc037817b0cca 0x199c5c4406f9a56)) (q (w 0x371c428406f80de 0x215442685f90cca 0x215c0bd87d30c5a 0x2ada037c66700de) (w 0xc12037c06f0c9a 0x3b44349413d82a2 0x3aa45cb8d890393 0xa6413d817b0cca)))) (q (q (q (w 0x1ba0bdc66700de 0x14620bdc17b1bc2 0x7ac67d81ab1bc2 0x5ec488832102ee) (w 0x19940378297156e 0x1bc41478cea80df 0x1cfa0bdc7630d32 0x1b4a0f0cebb1d7a)) (q (w 0x48464a4211823a 0x47c37842978ec6 0xb9e0ae82f68533 0xc163e4811f0ded) (w 0xc7611d88c514bd 0x3e403e829701e9 0x14341a6852e8643 0x43428d43238a92))) (q (q (w 0x2a822c5c76309af 0x8ec6d34853806e 0x248a4c5ce1b118b 0x2f434d4a4d8102) (w 0x196c3088cbc94fb 0x84437c4aa183f6 0x146c11b80f08423 0x115449142378de2)) (q (w 0x1cfa55bc45b08c2 0x3a943784abf9cd6 0x13e42d78318958b 0x5544c587728b5f) (w 0x2c8e0a882ce9317 0xaba4c5ce9d1315 0x230c0ac815d011a 0x10cc5528ac5958a)))))) (q (q (q (q (q (w 0x1f2431c87e8954b 0x16be2d7865a9713 0x2afc08c810d0e25 0x1f940868742957f) (w 0x1fbc086874c972f 0x8de08f82369767 0xc863b183210531 0x2112632c10d1711)) (q (w 0x222a65fc7db0c72 0xc0266cc87d0c52 0x166c3f843018246 0x25dc7164cdb8fde) (w 0x23fa67dc84b0e4a 0x6bc1678579066a 0x196c55c8eac9a2b 0x11846d6865a9573))) (q (q (w 0x1dfa55cc4fb1572 0x183a695c6930b36 0x5746c84d4f85b2 0x2f9a6b6c1551acb) (w 0x4c3b0430f861e 0x1a5c64e892497cf 0x2d1264ec7630ec2 0x24925a2c4b90bc2)) (q (w 0x2a9449184611532 0x7aa6bdc4f100de 0x1dca6c4c21502e2 0x12cc2b64d7b9af6) (w 0xb4468386430e3a 0x1fc42868a191716 0x13ec66d865b0fea 0x26822b6c06f0fde)))) (q (q (q (w 0x34543c98d631d3e 0x13ec28b8d7b0ada 0x1bc3fa85e10fde 0x146a2b6c06f0ff2) (w 0x15b46bd82ff1d3e 0x15b6695865a85ff 0x1a4a17fc2ff09f6 0x345404f87591266)) (q (w 0xbfe28b806f05fe 0x15c4257857b13e1 0x16843f2838f0f27 0x4c3f7865b19b6) (w 0x1fd43fc85e10f92 0xc3c4e547f58a2e 0x12cc50b430f8bc2 0x1f642f0850d061e))) (q (q (w 0x4c3eb87dd0fc2 0x16843e6430f8ada 0x16843b5456d8fae 0x196c3c9838f0d26) (w 0x15ec67b47938bc2 0x1684412838f0ae2 0x1f7443982d90cb6 0xc3c5f385170f26)) (q (w 0x13ec17f89250fea 0x248a17fc06f1af6 0x1bc17f8461154a 0x32043f242ff89e2) (w 0x1e4e50c8d6c861f 0x21da17fcd7b05fe 0x10ac2fc87ef1a9e 0x1f76783886e8857))))) (q (q (q (q (w 0xbfc7548aa51315 0xf1a17fc06f09e2 0x1e4c6bd47f593da 0xc0c49142ff85fe) (w 0x33ea181c0ab0ee6 0x2ae43f48847125e 0xac46fc84f10606 0xbfc278806f154a)) (q (w 0x1bc64e87728607 0xb8c63843038606 0x1a6c34b89250ec6 0x130c38e47938182) (w 0x34ac77e48738ff2 0x1e4c6fc87610d26 0xc0e17f806f0606 0x249449184071919))) (q (q (w 0x2ac6ed87730d2e 0xbfc278806f154a 0xbfc03787931267 0x15a64a4856885ff) (w 0x190c3b584b3071e 0xb642f08efd0b42 0x1a5c49287630d26 0x1e4e75485170ec2)) (q (w 0x24ca4c5c2e313d5 0x1bc18182ff0f26 0x166c2d0882085ff 0x377442043038fba) (w 0x35b2215c5f90856 0x1b1217fc2ff1ade 0x1d8a3c9c121023e 0x8de07c80dd046e)))) (q (q (q (w 0x1f763b1811914f9 0x162a499cc651d41 0x268617f806f046e 0x24b45528dc90d25) (w 0x1bc3ee88e10eb2 0x1bc4d0858b09e2 0x46434d48e185fe 0x8dc3b180bf1343)) (q (w 0x1bc17f88e10b16 0x23863c184d2846f 0x2f2a4c4c0111311 0xc842c549cb8076) (w 0x8de11b82ff00de 0x24b46d242ff8f12 0x27ae16c84dc8643 0x233618a88cd0575))) (q (q (w 0x27c63a784ed1065 0x285e1c78b6b14e9 0x1c4255cc999124d 0x105245ec88b117a) (w 0x10dc29744158842 0x32c445c44378caa 0x21a4297c85b10c6 0x13bc4114c65947a)) (q (w 0x33ac2b04c718ea2 0x7c40ca89b29903 0x27ec39a49b383de 0x13b428d4c8d8fc2) (w 0x27343bf4c9d9246 0x33de3258699124a 0x24fc32f89091255 0x145415687850bb2))))))) (q (q (q (q (w 0xa1447f8c9d050a 0x331a484c409193a 0x264c156865f11fe 0x1a6a495c9090a2a) (w 0x2fc0018ab9022a 0xccc19a8a190792 0x1d8434c88ff03f6 0xc7452c82ad0eb2)) (q (w 0x24ac60c8d2d0ec6 0x2c4218ec9471212 0x241c39e43c982aa 0xc743bd83c8920f) (w 0x2baa18ec947055a 0x241425484c50cbe 0x10442ee82ad04d6 0x9ac4b988fe84d7))) (q (q (w 0x1daa135c4110bba 0x20a2482c51b09de 0x9aa484c75709de 0x1dca135c31d02aa) (w 0xf1a18ec51b09d2 0xc72274c44f127e 0x24ae1358a250106 0x9ac49589d119ad)) (q (w 0x20c4276874c84d7 0x20d427687509063 0x275421b88b89257 0x13b42a48753134e) (w 0xab432f8923134a 0x10de495883104d6 0x10da45cc50d0acd 0x24a413585170cfa)))) (w 0x4379286 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14499438098204019736582),(1,1179664),(9,516155),(13,12175328513094859710491),(16,111611974221965),(31,932352336927637648),(37,114910240563337),(52,12416393279),(55,136352395354206),(79,12886327359),(82,869295339906777135),(88,702629717698109467),(139,4612194978515822813201),(158,1080993118353375404),(165,11289920813158069854226),(166,37783396502000237560561704),(167,1589415),(168,1589419),(169,102266997989527),(170,227),(171,14905419600110310195234),(172,1589417),(173,1589421),(174,1589429),(180,107214464712872),(183,10847144907794660253702),(188,100067236446375),(189,8855301930080044179488),(190,126456052383911),(194,13282196230454150496295),(204,74962256293718159898493070),(205,109963579097225),(208,12282224726),(211,2150183021712667094620374800023562),(216,102266259734699),(217,128654538801323),(218,128655344107691),(219,128655344124075),(223,1117010364996706320),(228,16108011631),(229,4462605538907061055616509398958228),(232,2535593382718844513869897874538527),(236,309520977762821076142776508458),(240,864778000075071521),(241,102816552321087),(252,355820107844632593),(254,4612194984014454841361),(256,123616834470152191827386402),(260,2271877479334687806636249575604240),(264,7084234350619175419937),(271,72845455256526777952116878),(276,65289927187904618030137497),(280,277331515939597768003812868140),(281,11289920815357093109778),(282,842273747646120104),(283,9150620989087667724382),(286,8966135553749580988598),(287,133053122248883),(288,391232578355881277534075486238),(291,37783433282878050847334432),(292,170161456621576387110593497139729249402946),(297,102816753819818),(301,35968457975834282608156703),(303,833234654902837280),(309,1094506666282901599),(322,932352335920947295),(326,1393962652810086960464033542832548501860614178),(328,981897980947685454),(331,7084337941660029427745),(332,83569393803297),(333,1094481374696923319),(339,981890284097585215),(342,1835103),(345,302090619030650835145106874395),(348,549472143847866410),(349,549472143847866394),(350,544759810032956857159256596522),(351,549471593488007194),(366,4612194984015260246045),(371,873803893511127196),(378,8523413693780991590574),(380,130307833028780),(383,1117019163706794078),(384,824246153520562329),(385,128658297176175),(386,7084387477404552478753),(391,8486466157489234174016),(393,4464648029931456340016),(397,131957167325354),(398,14631026783),(399,873804443132633242),(400,8043618150546624200763),(401,60148524155869726090551399),(404,67),(405,12027736546106405347334),(406,262466865186225991416331452422),(407,12470512451469814947858),(408,549916578125628597215060713394414268252194),(413,14794739153262386675778),(423,4353868498393367126038),(425,194621209362531),(430,117661570236615),(431,126457663258823),(432,71032878391039350506381512),(442,8892344068353730928655),(443,109412682498185),(445,8412692695292820635790),(446,1080969473349263407),(447,1094503917571219657),(451,4464548950739385712671),(453,1058459725644292241),(456,119860794867915),(457,128656686547147),(458,128657491853515),(459,128657491869899),(463,1117024664419237999),(466,131957301846188),(478,4058639521273291726862),(484,1080993117883719884),(501,1085481323207401670),(507,8892357580805304238225),(509,680093575471693855),(511,1080981022584717456),(516,229),(521,119861130461395),(522,133055471337683),(523,133055538430163),(524,133055538446547),(530,134706416476340),(533,5030607100017227096523025536524320),(536,73752592536779443454320793),(539,8855473100954906378335),(542,309521584070567438007828676663),(543,517963990832963654),(553,118761685803158),(573,9187505488733838868674),(576,8412728726838417309849),(578,3948017612972643049501),(579,1013429225385042039),(580,9150593986187843231944),(592,66801232180508277658476742),(593,133055739748507),(594,128657693171867),(605,3948040130970779901981),(618,123160135155868),(619,86867928686625),(622,73446855664506345412321311),(623,105565331095615),(624,544988886527975456),(625,436881601528569878),(626,391843406298734606),(627,481935743771074586),(628,4624946527637844451930583275683991),(633,297137347494716228791800496162),(637,136355684073591),(642,1013429223841546390),(643,932353985322532959),(647,436879402505281550),(648,409860003831472150),(650,15705358563),(651,16242229475),(652,16242262243),(653,1294366),(655,4280162589091381600311),(656,3210089279036695240729),(663,74962330121229054029799512),(664,35667554925223303713710118),(665,74962330076133126856122473),(666,292188609947429303471884066854),(673,9150593986187239162008),(678,2454431560583041301546289728946210),(679,1053945129088696474),(681,13282160193960348811304),(682,13282196222757367775272),(686,1121523315976298665),(687,36573806464478319221088278),(688,1843264),(689,1117024664621220008),(691,563012083009732682),(692,1058470172011749578),(693,486447588594638895),(694,1035941176476033082),(705,8855495625551522644155),(706,68611041800172726217564247),(707,563003285842771994),(708,1085496717980590253),(709,105563720261665),(710,131957302050988),(711,7121285486749087408281),(712,131957301805228),(723,122105640351707897185026094),(725,309521584070648515997811302488),(727,20273120539856966756898918692509122592),(728,4612194984016132972623),(739,14905523218638552064018),(741,3948013091778883608607),(744,36876591447815424607707186),(745,70730646931632093518160014),(753,122406174417886809864421391),(754,8929264583050610270409),(755,65892212976519090115174414),(756,2434178864865468816020628893401122),(757,396364601467789343),(759,1121529913046163637),(761,4243233078744013488178),(762,1117026313418735794),(773,123314861355260900778098742),(775,37783396511001936975593504),(777,37783433413497285260050489),(783,1094498967285620919),(791,1099011915513651410),(799,1058459725644046478),(806,127005942538415),(821,14351864145614343323654),(822,544999333096251417),(823,14315123789751604543522),(824,14942159955973048975366),(825,15089733908562725388294),(826,15089887040847405711394),(829,3318037),(830,73148867582310617599099087),(831,508960090381475872),(832,10884029392041627942946),(833,14647165200672710262850),(834,105565331374143),(835,14942313105852063088706),(837,1089973376687325334),(838,8412701696994047139994),(839,3186995),(841,1884262),(842,14315123807345938333762),(843,1982578),(844,1966192),(845,1277980),(846,15052993570294320398402),(849,4612122903329330626591),(851,544971292731129894),(854,2271889873848535090615370251567138),(856,9150679559526753444023),(857,4612231017211802476632),(858,391843406298734618),(859,3579078213603831308302),(860,427877702755090464),(861,8006855317922267128010),(862,508960089509019662),(863,414381198463688735),(864,3579024168757156331537),(865,396364600662482975),(869,995364245246730300),(870,819750799357239312),(876,9150548929847785488503),(888,1245208),(889,3529515642590729821277192037072925),(895,963870386016215063),(906,531483586009358398),(923,36876185524866912287866959),(924,100067236364351),(933,125908443971679),(940,1425454),(942,1490998),(944,1523770),(945,1572928),(946,463043376393134016744292761661),(947,562985691509030944),(949,1687630),(951,74961665921321318558793817),(952,539769061058762446553242501160),(953,1785946),(954,8634058129426230091926),(955,3948013104425213616154),(957,8486515704233438339277),(959,1917034),(961,133605831188693),(962,133605831123122),(964,2031736),(966,98967590600828),(967,4169459615996366561297),(969,684626314707607585),(970,98967590625448),(971,864791193677455376),(972,56523739197617068433391679),(975,131956831797359),(976,131957100232815),(977,1080963977804906559),(999,9150593984536695742522),(1006,7084391984856363180065),(1011,475425498824765623832872665151),(1018,72846193301955953345216706),(1023,1053962166686457949),(1026,391843957598208031),(1034,1117010369157455950),(1045,981886981669904411),(1046,1117015867252736089),(1047,125908444364895),(1048,1035945572643422303),(1055,614076294640054461014615785534),(1065,788217356233130129),(1081,864776896872423488),(1088,1117025762320244814),(1094,1094495120471548102),(1095,128656685785135),(1096,35893516906349038996672578884435828810),(1097,131956832059503),(1098,1035906536960811024),(1099,1026942225639678146),(1100,96218475913294),(1101,544997684231815238),(1102,292764765259038737),(1103,810744151738220686),(1104,69823878775441777262977166),(1105,29319808824925078294028319),(1106,614084152805618043778272600086),(1107,9150666047626010296409),(1108,1058460275534569670),(1109,986403780672577695),(1110,4612194984015730270287),(1111,4169392038360845123601),(1112,4464643554372395474999),(1113,8264979067335235330075),(1114,1094503917638443206),(1115,8412692696941886718105),(1116,4612203994514123972682),(1117,100067236323391),(1118,74959009184804001494204448),(1119,531485235478224955),(1120,3468280637427441385486),(1121,13020627127),(1122,8966135553199758074039),(1123,4501537040870480265278),(1124,66498041368780108440174737),(1125,1058466873409683663),(1126,3712052376354677155896754998345754),(1127,74962256293719262832951494),(1128,1094495670428688586),(1129,8523422700980246069390),(1130,68916778559838786648817806),(1131,8412670175645416308881),(1132,1058448728514674830),(1133,4464621008333423632416),(1134,1049458018310078580),(1135,4501523517975896342554),(1136,8966135556498762973388),(1137,4280162600086766542898),(1138,128657491705979),(1139,102266795728959),(1140,136354878636151),(1141,131957100691567),(1142,409860003831472142),(1143,8634058125577939419334),(1144,136351656632407),(1145,136353804632183),(1146,136354878374007),(1147,481917598943272974),(1148,1008911880251637793),(1149,1013406134097330321),(1150,1080977169931051089),(1151,1589427),(1152,869293696008708238),(1153,133055739773139),(1154,13825720415),(1155,56220880346193240149852190),(1156,113260301877343),(1157,34156212980577554080808998),(1158,118211527385238),(1159,1040455773099507878),(1160,74962256293718160435437736),(1161,6161892629037869097010),(1162,1053944579131490446),(1163,4464643520833666670617),(1164,8855364996965891448886),(1165,1044962122311065775),(1166,1013428124329910414),(1167,968361891486449817),(1168,932341340871843994),(1169,1753174),(1170,124),(1171,292766965087731744),(1172,119861130018911),(1173,1080981568917209183),(1174,14631256187),(1175,86322065391674),(1176,1835104),(1177,65893541556477994853998625),(1178,68917073748282960456048834),(1179,1040449725382910154),(1180,8412692696942356586638),(1181,71032804604059206437519502),(1182,1058470171944542378),(1183,8412728724089973891266),(1184,117658348388447),(1185,117661569892447),(1186,116561924391106),(1187,14362984543),(1188,14765744323),(1189,391843957598109727),(1190,136353804157047),(1191,1117005969500332110),(1192,837736608819953758),(1193,963875885588340800),(1194,117659959001207),(1195,1040432131183337622),(1196,9150593984536427307062),(1197,9150593972441799458873),(1198,1117015867252465760),(1199,869293696008290350),(1200,563016481593065532),(1201,1117010367815278650),(1202,1117010365936230430),(1203,1116992773750186014),(1204,1080977170870689822),(1205,1080977173152391232),(1206,1121528813870399654),(1207,14429905046),(1208,102815008776282),(1209,14430003350),(1210,8855446081551400108064),(1211,123159933321309),(1212,12886392895),(1213,1062978718233223343),(1214,1008911881861857343),(1215,1117025761380720704),(1216,1116998272918937664),(1217,1117015865104982112),(1218,1089988770453708864),(1219,968388282987126926),(1220,8486466153638326837385),(1221,4612235521360111607837),(1222,7600878300365559554063),(1223,1080992564033478686),(1224,1044962120432017583),(1225,117660831694943),(1226,1040432130981970062),(1227,1053955573106466846),(1228,85766269542459),(1229,4612217506412718964798),(1230,927847083804196911),(1231,927847088032440384),(1232,85768417058849),(1233,15503745190),(1234,1117010365936238687),(1236,8855401009271242760281),(1237,16309330130),(1238,4058499894839288782862),(1239,4464404833902378016800),(1240,133056343752823),(1241,6899915548466227757198),(1242,72543814295617704243101838),(1243,1053965465556877359),(1244,1053965469784858720),(1245,7600567523956274872380),(1246,4612231018861204013112),(1247,4611978786491785805853),(1248,13893132430),(1249,517946946456313882),(1250,716158662750707862),(1251,968361341596418201),(1252,873804443132616861),(1253,1085481321395208337),(1254,4612235521361185693788),(1255,102816753819802),(1256,14630510679),(1257,1049405241550602296),(1258,1116979576859156510),(1259,9150639008432972570679),(1260,72544035606960258243346494),(1261,563012083009683516),(1262,37783433413511580656222258),(1263,299617156619161784526542594073),(1264,53199193063047703353057306),(1265,4353683833214512390166),(1266,1116976274834137143),(1267,9150639005139001606187),(1268,4464643554371321651225),(1269,73446855664506345747865631),(1270,8892357580805304344770),(1271,33249260347934903093248014),(1272,1053959971152937055),(1273,69823878766432928203858114),(1274,1058466322848465038),(1275,1067421839351578684),(1276,544971292731113504),(1277,3505174140419945267229),(1278,1058448728581857422),(1279,4169459615996366561327),(1280,34760712756848120325087279),(1281,14429806742),(1282,7084261359569871495198),(1283,1116999922856960055),(1284,1067415241476407344),(1285,463901001410535438),(1286,4353683833214512390169),(1287,4353868498943659786262),(1288,102815948431406),(1289,96218677321870),(1290,4280162597888548659282),(1291,71032804604059206840533146),(1292,14698438810),(1293,1089984367642452046),(1294,4612109407376003186762),(1295,113810124955694),(1296,1049405241550372920),(1297,1080943079768596527),(1298,14631485535),(1299,1116998270905163831),(1300,1013428127551529110),(1301,563012083009585200),(1302,1040449725315760270),(1303,1058469622188712090),(1304,68917073748282960657318082),(1305,7084252354570109820987),(1306,4464643554372999766072),(1307,8966144560948835467414),(1308,1085485721589465289),(1309,118211594494102),(1310,8412728726839155589314),(1311,120410617782426),(1312,1067421839351775324),(1313,8412728729038447247554),(1314,4243233079294842822703),(1315,1013431422864801934),(1316,531483586210521135),(1317,7969961829225159319755),(1318,100615582834774),(1319,136902083346496),(1320,563009333425307708),(1321,37783433377478385053810730),(1322,113812541137055),(1323,1085491219147604166),(1325,36574175471427834958241839),(1326,14631419999),(1327,1094477526070509718),(1328,1094477526070542490),(1329,117661570195551),(1330,963883579619401744),(1331,1080981572138434655),(1332,3505174138770073788433),(1333,563009333156601885),(1334,1094495120471548054),(1335,123617277192009961460531234),(1336,1094498968963555482),(1337,553978492321464352),(1338,1058466322915647686),(1339,1013430326775750810),(1340,4538335941879778246681),(1341,19608344243072691544901774122540064793),(1342,102815008776220),(1343,1094498968359362743),(1344,4612231017211601076286),(1345,36876480672772091640733722),(1346,70730278001252019864174786),(1347,4612167953620597465117),(1348,3579078210303484485654),(1349,8375384821547146109007),(1350,481939042305957930),(1351,4501550550019490693175),(1352,3468253615829677219862),(1353,601692660903777071975251804186),(1354,515043509127709532471063355532),(1355,1040449725517127830),(1356,563003285842886688),(1357,1013413832088191132),(1358,534850549165912247018506551433),(1359,4501550550020094935102),(1360,20273181387089706720828449925246730287),(1361,932332544308986001),(1362,1117015867320172727),(1363,7896026206651471315096),(1364,3579078211952684802070),(1365,33249039131134402605867025),(1366,28412671625748202878320657),(1367,508960090113040416),(1368,990912328639324365),(1369,1085494518957400233),(1370,4169450602749730758703),(1371,945838393240854617),(1373,3579064710501799034897),(1374,66196141802114401211973664),(1375,864778000343506977),(1376,4612235521360850067547),(1377,8634085101539662078048),(1378,9150553441145336553558),(1379,563014831990095931),(1380,986394433817034909),(1381,4612217503662866128958),(1382,3579091739248066830361),(1383,436884902009831455),(1384,69521204589670402503540930),(1385,1103450636370673756),(1386,3468280645673778593809),(1387,1080990362393010288),(1388,36875705900513246224801823),(1389,4169401061505434845263),(1390,1040455771153162409),(1391,1121529913046130869),(1392,100063813263414),(1393,355810211233259542),(1394,7895909108658951888924),(1395,614085967264501865862003212471),(1396,4612217503662664564767),(1397,1117026313418997970),(1398,3468402267055859392541),(1399,569520428081687583222958457026),(1400,3505174140419945242649),(1401,601710194387062244390360170690),(1402,1040450275608510671),(1403,896278454763905098),(1404,1040450275608486038),(1405,292764215570333721),(1406,3578947591070816616470),(1407,4501442453732627988506),(1408,4501501001627026833463),(1409,1974367),(1410,8375371313497647243346),(1411,37782879889577884168896591),(1412,7784949388054045876253),(1413,4612235521359776063517),(1414,1080993118353596618),(1415,8966198612941531087050),(1416,8855495625552529318092),(1417,4501537040870077489214),(1418,9150566928848098377817),(1419,4464630040274307604542),(1420,4464621029226359300121),(1421,4243246591742388658238),(1422,106113677910112),(1423,36574175435380891769315345),(1424,481935193277063238),(1425,106665178710170),(1426,127008962789574),(1427,66499000144567690397483039),(1428,117570471193471488694116358),(1429,698105774689484831),(1430,544757697290793403921059741836),(1431,63775338472162517446254671),(1432,891353402645471220991630442568),(1433,972895731106177177),(1434,7785075489943191248970),(1435,8634067138824441004186),(1436,9187573052624927908041),(1437,68916704736828746720600217),(1438,74962366992199753001500882),(1439,1094503917571096749),(1440,2914864812663677116438),(1441,571997214891525551191091675330),(1442,309521886523473348041890078779),(1443,9150675063626861068380),(1444,70124486732194071539032209),(1445,127008761258150),(1446,1080990368768385136),(1447,833201669352685600),(1448,1089973926376063130),(1449,13020651674),(1450,7785440296906305273947),(1451,1035945572509343772),(1452,4612122919273658318877),(1453,8412710713539151020189),(1454,105565600006207),(1455,1121523315976560841),(1456,1058466323519676623),(1457,8929070911221921120426),(1458,87971601760283),(1459,8929264565456276480169),(1460,5571353593511147724826),(1461,8412701700842472407194),(1462,1094478076094898330),(1463,4501501006575298920503),(1464,716158662750642318),(1465,932347937874485393),(1466,1044962122311327951),(1467,1040445877025063113),(1468,1058470170803519662),(1469,7489941095562720534610),(1470,3357699267022003896351),(1471,4612194960923368333329),(1472,103916332564659),(1473,4612231018861204144216),(1474,133055538471123),(1475,74962256293719262833090758),(1476,981890284366291008),(1477,106665245892762),(1478,8966104026902922125513),(1479,972895731106570441),(1480,121510666248348),(1481,4353949547791886106646),(1482,824246703410585742),(1483,7600923336364719194145),(1484,932333094467453073),(1485,1117024664621359281),(1486,436899747228549145),(1487,1053942376617959478),(1488,1053955574717079606),(1489,1117006520397512823),(1490,1013428126947156118),(1491,2474726347773807794837030472777742),(1492,1116992773347090489),(1493,64987511112390551941013536),(1494,1058448728716075162),(1495,1094503917571096746),(1496,68010231737541454230691894),(1497,8486367051903113371681),(1498,837769594638655542),(1499,4169256928723025125408),(1500,123615100291544634567647238),(1501,4612230989720588820512),(1502,117269494144196338226946082),(1503,122407096840658888262115334),(1504,8412728729037172129949),(1505,122105197422654854925770786),(1506,102816485294234),(1507,123707272855606),(1508,1094503917571219669),(1509,1085463728873414798),(1510,1058449279075868826),(1511,4611978784841914384401),(1512,1035927981598785678),(1513,68917073748282960992985282),(1514,1085463728604979342),(1515,1013412731167154318),(1516,936862535235526815),(1517,8634058125027915120782),(1518,1094478076094881962),(1519,72543592520302671315025980),(1520,4501537039220809932831),(1521,62871485144761566481203340),(1522,128106460790951),(1523,1523775),(1524,8671010152272834715817),(1525,8929278094399113904282),(1526,539798077934701286174904016910),(1527,69823878752919380542677186),(1528,67707852753721205614714937),(1529,3505174140969633972249),(1530,864795044317896860),(1531,3505174140419878133785),(1532,986394983640031391),(1533,136904230830144),(1534,8634112156677162000526),(1535,1094498968359354550),(1536,579425459663930110099156361358),(1537,4612194978517702271008),(1538,1094498968963571890),(1539,1094498968963571893),(1540,4612194960923368357905),(1541,14429905055),(1542,1040432681274695830),(1543,100615985487958),(1544,74959009054183119290556448),(1545,4169256924873861890073),(1546,13020553358),(1547,113812474028191),(1548,13892968607),(1549,4612230989720387510320),(1550,1040455772025569454),(1551,8043465016613079097377),(1552,119859720355930),(1553,4169392038360845066257),(1554,8929093429220057890970),(1555,34155659578251494503481369),(1556,8338914727845095194738),(1557,986406528377864306),(1558,125908511481958),(1559,1040449725315596462),(1560,1040455773166624934),(1561,1040450275608436886),(1562,4169459592354651783182),(1563,1017933926201901162),(1564,4612113896129874362397),(1565,129207784546474),(1566,927828394320977935),(1567,1089988765688963158),(1568,544992736429408312),(1569,65893541281724880130670624),(1570,517963990832963606),(1571,113809185431582),(1572,842261101920100502),(1573,8855274911783164182555),(1574,981902378725728346),(1575,7600923336362504347663),(1576,986391134678106271),(1577,12483739711),(1578,106664440488106),(1579,13020561583),(1580,810744701695393960),(1581,8633787863964255625246),(1582,68917073748281861346967709),(1583,13020659899),(1584,12215107647),(1585,133055739805907),(1586,41210976806737216157883219732256538712),(1587,117570471175457090184601610),(1588,4612194984015260295197),(1589,12886196287),(1590,14429708342),(1591,1117026313418776754),(1592,1080977170870698079),(1593,4612194984015663161404),(1594,8486322025807343861928),(1595,132504036835392),(1596,3579091739247462580241),(1597,107214665932886),(1598,4612167956919938048026),(1599,1094503917571063974),(1600,1013372042323812384),(1601,1094503917638443174),(1602,1053944579802652841),(1603,127008760971335),(1604,121510666354899),(1605,842269349196808334),(1606,56220806554729838962737184),(1607,10847144907794660253719),(1608,106115355115578),(1609,6936818038314403881103),(1610,96217938911248),(1611,1053962723422486682),(1612,120409074000031),(1613,1728679),(1614,14362591327),(1615,1581152),(1616,7969961829223346978968),(1617,106115288473719),(1618,8412728724089973784721),(1619,1008906383766847551),(1620,1089950282781990928),(1621,977347647512674360),(1622,118209916428351),(1623,106114550005806),(1624,136355684065397),(1625,10603716663),(1626,8670987648019868377263),(1627,12885418039),(1628,1058470170803527855),(1629,932351787238940718),(1630,508963937866612783),(1631,1080983769819603056),(1632,136355750830263),(1633,1085496716705767622),(1634,7896044216647773003834),(1635,9150679559526484951190),(1636,1040455772025569327),(1637,1058466322915647630),(1638,1013423729169260689),(1639,102265185591326),(1640,9150548933144977547322),(1641,136349643120727),(1642,1117015863091470423),(1643,12282150998),(1644,136355146326136),(1645,1053968769527701568),(1646,8634067138824709456076),(1647,4612231017211802509404),(1648,4612122919274195460125),(1649,9150675063626592624696),(1650,4501419935184466886730),(1651,563003285842821152),(1652,4058576456583313965070),(1653,508942495779250208),(1654,436899747497443360),(1655,98968060395688),(1656,1008892086759727135),(1657,8670983144970063831185),(1658,73450914556265487358607560),(1659,1080992561214775388),(1660,614080524773717539839130951712),(1662,4612231017210392829981),(1663,16644980853),(1664,1035946125620854867),(1665,8486475169637231820950),(1666,98967590600871),(1668,2039872),(1669,1090003059340124272),(1670,7489927583114235363354),(1671,515045623493308057539496787994),(1672,7084252339176946802713),(1673,9150666051479267508390),(1675,1058452577610760367),(1676,131957167513787),(1677,1099011914909573335),(1678,4612194978516896579613),(1679,4612194984015327404061),(1680,6899906535768945041562),(1681,1094478076094898346),(1682,614066016520066948023932354590),(1683,4612194984014454988817),(1684,1080993118353236138),(1685,15705358447),(1686,1581151),(1687,8117553796211801309340),(1688,8523364137141049614495),(1689,74962256293718161173700783),(1690,792729752356110414),(1691,14832771167),(1692,614091710584567817325860544719),(1693,8486430115490425069607),(1694,549472143847800858),(1695,128658296397871),(1696,981870484633411611),(1697,517946396499173398),(1698,8265123242997524987979),(1699,100067236380735),(1700,3948017612972643278879),(1701,4243188036150669549590),(1702,128655343706227),(1703,37783396511001936975585312),(1704,517946396499173414),(1705,711654509138894875),(1706,1094495120404390089),(1707,968374535937319054),(1708,1117025764602888284),(1709,4612194984015327404091),(1710,579423642843651365854587134011),(1711,292766964819157017),(1712,806213056735731741),(1714,136355751149762),(1715,5829720631325326295105),(1716,10603716655),(1717,8486213926217247629345),(1718,16644989122),(1719,16644989123),(1720,927841589534507071),(1721,1099011913835569335),(1722,1085463728873529489),(1723,4169428079254035374094),(1724,32342234076958386618327066),(1726,1013416029702013070),(1727,644064778452729887),(1728,122408351372412926619615298),(1729,873801694353547421),(1730,1013424276105830489),(1731,128655344099469),(1732,1085468127255675049),(1733,133605830910135),(1734,123315045737123898500644930),(1735,1040438178900009135),(1737,914281307998478367),(1738,8670956117324985655441),(1739,70730683775565250262589585),(1740,13020618809),(1741,788217906391629969),(1742,4612217505313006010427),(1743,914292853273387022),(1744,562985691509096480),(1745,995364245313847356),(1746,549504033107984443),(1747,1094498968896454834),(1748,4612230989720387510304),(1749,4464630033127280664598),(1751,517972787932676155),(1752,508966136890122288),(1753,531485236350664763),(1754,4612194960923368480800),(1755,37783101309053013278023727),(1756,941321049181347888),(1757,7896026205551489368087),(1759,4612231017210392879163),(1760,113811198697502),(1761,136355683942519),(1762,995357646566055968),(1765,3357663238224448061471),(1766,614084153543460798323030212640),(1768,131955220668463),(1769,1089956879851757596),(1770,4501537039220608606263),(1771,15705260155),(1772,8043645160598039691296),(1773,16242131067),(1775,1117012562409168989),(1777,8043600124601765904416),(1779,1080993115735982255),(1780,9150674998198134308920),(1781,7084391996402779259034),(1783,4243233073796210999343),(1784,614065412204740073008740630560),(1785,309521886523486868736377020466),(1786,96768164479022),(1787,18278852568534683501660366785822851103),(1788,16242262139),(1789,7600761188634916823101),(1790,6715173337014974275610),(1791,1080983764786307162),(1792,644062579161038879),(1793,131955220668523),(1794,126457662529583),(1795,1053965466496622688),(1796,1002758937318736161087940681743),(1797,100063813394486),(1798,126458199982199),(1799,85222285762590),(1800,788225053955334286),(1801,842269349196734606),(1802,711652309847171095),(1803,8043618171438351753274),(1804,824254950418817166),(1806,72542264296171569928200206),(1807,9150404794861318774800),(1808,12885418031),(1809,70727990150057888049512478),(1810,981863890114289680),(1811,1080949679992610877),(1812,842272097908883610),(1813,70727916363081593211306012),(1815,806211407535628314),(1816,515045322516465976012992290956),(1817,118208171532312),(1818,1116992773615968284),(1819,65893541006984408381775886),(1820,8043744286519219970071),(1821,15571148995),(1822,436884901741330463),(1823,37783470180869797893832736),(1824,33550089850289508216733711),(1825,33551270455421024510140431),(1826,4612231007314721300512),(1827,20771215915288153484462613428554760226),(1828,1116978477548445757),(1829,72845418363038630533013646),(1830,6863008500583537827867),(1831,66498483964537087903039633),(1832,66196547657538609962229900),(1833,869295894763380881),(1834,127006680727726),(1835,131957099815024),(1836,8154420235271450837128),(1837,1080992568060108912),(1838,131956026073200),(1839,72544183180912846174797884),(1840,9150512902143969075257),(1841,136351656190009),(1842,292766964349526048),(1843,1117019162029252638),(1844,7600761173241754034209),(1846,864793391291850816),(1847,98967926169768),(1848,819742001586921502),(1849,126456051982451),(1850,6862891410292029530143),(1851,100615985487896),(1853,8966099522201434030248),(1854,1053955574985613390),(1855,16643973175),(1856,1117012566570098778),(1857,1117021362931589240),(1858,1117021365079072888),(1859,15704998011),(1860,12483256427),(1861,1053944579600900150),(1862,8855491099955487432747),(1863,8634058076093405708350),(1864,136351656673399),(1865,128653464657950),(1867,4612194984015663063088),(1868,7600896314764337471503),(1869,1053968764628787306),(1873,837768498281513083),(1876,16241868923),(1877,614080525880423112216727371838),(1878,128658296504431),(1879,1116994974384054330),(1880,1035947769452257382),(1881,1035947775424913498),(1882,16107036719),(1883,67705675501939922676482074),(1884,8855301930079440609313),(1885,864774697848676383),(1887,1117024661198004336),(1888,1035927980054863896),(1889,711654513232846881),(1890,9150666051479267893455),(1891,9150512885652569923662),(1892,4422075381113129935665513705496598),(1893,9150422813660022513722),(1894,1035951073422860384),(1895,126457662636143),(1896,16107036775),(1897,1008923972597653593),(1898,927827291655610446),(1899,1053968769125048378),(1900,963853891463290969),(1901,106114751537264),(1902,1053911039865389104),(1903,126458199507063),(1904,1117012568717582426),(1905,1080992567254687822),(1906,1053968767111782428),(1907,1053968771272532058),(1908,1117024663345487984),(1909,72542633163501801642131488),(1910,118209782210623),(1912,106113476198430),(1913,1053944575707963435),(1915,8043428996612623147089),(1916,8670987648569691291822),(1917,8486484127351483146333),(1919,72543592520305420429623328),(1920,3947959048583220944927),(1921,680086977596620831),(1922,1117026313419071698),(1925,1080990369439408224),(1926,9150666047630171045977),(1927,1053965470590263392)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577932,get4 s2577932 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577932 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2524254840b09d1 0xe0c45c44e9855a 0x12cc66b840909d2 0x249421985e119ee) (w 0x12a2274c77f0d32 0x197c3c449a79496 0x1a5c349890509d2 0xc7421b826b055a)) (q (w 0x71419f8590886f 0xe3c2bc857102a2 0x145c274c905038b 0x10de18e843704d6) (w 0x217c4368cdf10d1 0x2082525c86310ca 0x1aca277c74f09de 0x1acc4324a5988b6))) (q (q (w 0xccc19a83c69573 0x33de325864099af 0x33ee19b833308a1 0x20e641c84eb104d) (w 0x1e243498a590d2d 0xaba52cc9250d32 0x23fc461827900fa 0x341e0ae8159029e)) (q (w 0x345621b89491a5a 0x19f45a3c64b168d 0x3454259826b0a2e 0x302c4a384371816) (w 0x2894156865f086e 0x9ac605843684d7 0x2e1a135c2ad0cc6 0xccc4674437964a)))) (q (q (q (w 0x5542048d07067a 0x199c512c65f0cfb 0xab4331826b055a 0x30c25c3cc9d164b) (w 0x358e0a78d1582aa 0x2e1c1358937066a 0x2412592cb25120a 0x2e1e59282ad07de)) (q (w 0x2bd26bdc40b127d 0x252449f8a3d0816 0x30b41568b2507c6 0x241418e826b0a56) (w 0xf4451589f09b23 0x24141f886c9040e 0x24ac3338763164a 0xab449184ed170e))) (q (q (w 0x2c442018b049b5b 0x1d4c2f08dad1196 0x197c49189a509da 0x24141f1864b0ca2) (w 0x2e1c49482ad164a 0x318a582cd911282 0x30b457a8cfb126a 0xab427e826b0a56)) (q (w 0x1d2c49a4af5964a 0xab457a89291326 0x24a65828905164a 0xab469c84771119) (w 0x14ac6168929170e 0xc74482826b06b6 0x251c6058929993a 0x2b7656e8b6695eb))))) (q (q (q (q (w 0xfbc4948d2d1449 0x9ac57a8b25055a 0x24a60a78b4a84d7 0x1ae2512c6511955) (w 0xb64512850901f2 0x289614185e1055a 0x28f2558cab11509 0x12a257ac3350712)) (q (w 0xc8c3bf46bb8d76 0x1e2434986990d2e 0x3282191c655078e 0x22e43bf465584d6) (w 0x249434986990d2e 0x24146b182ad0cc6 0x57454d4b059292 0x23fc0a882c902b6))) (q (q (w 0x2a6e4a482ad1a5e 0x197c19183831609 0xab44828d630cc6 0x358c28b84e91292) (w 0x252448282ad0cc6 0x1cec27687b289d3 0x13b43a94b0584d6 0x13a62748c9c8ea7)) (q (w 0x148c4348ec50a5d 0xab422d8477147a 0x217c50a885a8a5f 0x102c49f88651962) (w 0x148c49f48658806 0xfbc4658b110816 0x21944d34a1587c6 0x285428c865f1d8a)))) (q (q (q (w 0xf8c1f789490a5e 0x13a6156890509d2 0x250461f85e10ea5 0x13a62748c9c8a5f) (w 0x1d4e76283391ac5 0x31c2274c4e90639 0xe0c15685670cc6 0x142c27484110952)) (q (w 0x242466e834915d6 0x13be274841109de 0x142432a813b1535 0x26ac15684ef15ea) (w 0x4ee27484110952 0x4ec5588af5134d 0xab420889ab0952 0x4ee64e84e91292))) (q (q (w 0x4ea254ce151b75 0x241209dc2ad0cbe 0x4ec27484111196 0x158209dc31d193a) (w 0x33ec6b144e98506 0x21a4408834a89df 0x292a32ac47708ea 0xd5428b834b1622)) (q (w 0x13fc67d84a109de 0x131c259865f0cc6 0x2414250c2ad098a 0x2e341a548658276) (w 0x232e20889ab147a 0x35bc484c47719f5 0x131c43289051196 0x2196156813b098a)))))) (q (q (q (q (q (w 0x219415685010275 0x1c8c27687128a03 0x140409d82ad0992 0x14042748b0489db) (w 0x28d441844e9855a 0x1404495852f0ca2 0x14644e9853c90cb 0x13a4432835714ea)) (q (w 0x24d4328852f1606 0x131c3a5834b1286 0x264c156813b098a 0x197c4d244e98a02) (w 0x13a628082ad09d2 0x12cc52882e30ac1 0x2c0c495857d09da 0x4ec15685011282))) (q (q (w 0x20c2276c50113e2 0x2c3c285834d1136 0x13b41c78b1114ea 0x24d42638b031256) (w 0x250c4c9813b0e96 0x14044d284e9055a 0x185a09dc2ad0cbe 0xc72274c5490ca2)) (q (w 0x13fc156413b8276 0x1b3c60487a8863b 0x389c18a44ed8f8e 0x1d8c09480f90cb2) (w 0x1406156813b026a 0x1dfc00181fd0ed5 0x14be3ac89250d32 0x26641718bf90fc1)))) (q (q (q (w 0x1b123a5c13b05a2 0x44435c4831822a 0x1acc34946b98e96 0x56434c814f1a26) (w 0x252422d89250d2e 0x55457548658a32 0x11bc3c488650822 0xab43318a5d055a)) (q (w 0x1bc435c869a90cb 0xab423c8a2f017e 0x4ec69687631292 0x14a468d8de88d73) (w 0x194435c8a3d0a46 0x1d8c5d4894908b6 0xab413584791a5a 0x1f7c57887328d73))) (q (q (w 0x1c3c51780c3017e 0x1d8c5d486b90caa 0x11e409d826b1a5a 0x297443282ad08de) (w 0xa0c3ae431d863a 0x1d8c432c26b0d73 0x3e461c489b9a5a 0x24ae61186ea920b)) (q (w 0x4ec0998501120a 0x178467b4501855a 0x1c2c386857d05c6 0x4bc28087090e22) (w 0x1bb2280c2ad0276 0x241639786c71846 0x29b4073c0e70959 0x4cc48285010822))))) (q (q (q (q (w 0x14243318129025e 0x34b43b1813b055a 0x190a280c31d1136 0x346c482c2e31962) (w 0x148c294886d0e52 0x131c26284c90696 0xab432585010966 0xc7467d8d2d0ec6)) (q (w 0x14242178a308a03 0x2ea403f812f0146 0x4ec13582ad04f6 0x20444348d2d0ec6) (w 0x3e40948df09283 0x4ec15686590a12 0x25045218d2d0ec6 0x250643488111116))) (q (q (w 0x140618e82ad0a02 0x39e09d80e708a9 0x142407c889b1871 0xc746968763055a) (w 0x28bc061871a9287 0x1ca4398834b144a 0x252469687631286 0x4ec094826b0eba)) (q (w 0xab428480e70816 0x1f82398c31d0a02 0xd2c51780c313f6 0x1d8c398886d0e6a) (w 0x3e44a4889b1a5a 0x39c205813b0252 0xc7428082ad0a12 0xab428480e70822)))) (q (q (q (w 0x24143944731863a 0x34b43b1864b10da 0x1d745fb8e328e53 0x28644b887610d36) (w 0x9ac394834b08a6 0x123469687630276 0x26ac59e8ad08e53 0x132439484111ade)) (q (w 0x1cc425984c7098a 0x250418e8501055a 0xc7652e831d055a 0x1fc59984a301e1) (w 0xd242078cdc8a03 0xc7618e89468e53 0x1cc649184eb1051 0x226e088811b0d8d))) (q (q (w 0x241609d828512e5 0x3e40978ba9137d 0x4ec13582ad0cb2 0x21ec63488468cb3) (w 0x211e6e985e11a16 0xb8c71384e90e55 0x13a632588470c86 0x250666b8c170275)) (q (w 0x1c1436f8b1f0ec5 0x3e40978133026a 0x22124a1c13b055a 0x1d8c331872f0cb2) (w 0xab4333813b0252 0x21dc634872a8cb3 0x32ec3ac49939082 0xab24d2ccd70276))))))) (q (q (q (q (q (q (w 0x289c07c86591902 0x9ac09d875d025e 0xc744d282ad0cce 0x13a625e84e88cb3) (w 0x26963978885108a 0x211e32888470c2d 0x1524423892b0e21 0x199c3b189a51326)) (q (w 0x210a423c2ad0cc6 0x211c396887f09d2 0xab433387630cc6 0x1ccc634888289d3) (w 0x211e424888b10fa 0xc74495ccd71ad9 0x1406280813a9327 0x199c3b1828309d1))) (q (q (w 0x13a6135875d055a 0x4ec07984a50795 0xe42748846934b 0x14245e08501134a) (w 0x199c3b1813b19ae 0x198c18e8ec50cb2 0x13a64c98519055a 0x342a280c8310dd9)) (q (w 0x194430c861b0a66 0x2352299c2ad0cc6 0x11bc09d80f5089a 0x3b142994651855a) (w 0x1d7451385190cc6 0x20c6156866704d6 0x1c3c3748a690f49 0x289c32880391062)))) (q (q (q (w 0x13a422d84791282 0x1d7418e8cd71326 0x199c3b1826b0276 0x2ae2274c659055a) (w 0x218c4958a4b1b0a 0x13a4434886d185a 0xc7415686630cb2 0x1bac58586c689d3)) (q (w 0x4f2325c64b1952 0x35b428b813d82b6 0xab466b86631ac6 0x13a618e84e90ca3) (w 0x102c19183891289 0x14240738d631ada 0x13a466b86511486 0x39e18e82ad0cc6))) (q (q (w 0x398c68d8b7519c5 0x148c294852510d2 0x2bd435d432384d6 0x1d8c1918a4301ce) (w 0x335c27486630cce 0xf2a073c31d055a 0xc8e09d84af01d2 0x103c53880c317fd)) (q (w 0x344a274c13b04d6 0x1aee0a7865982b2 0x1e2434c86b30d2d 0x1aec3498cd3124a) (w 0xe241a5815509d2 0x290c331812f0646 0x248c4e882ad19ae 0xc8e09d831d01ce))))) (q (q (q (q (w 0xd2a359c1550d75 0xd843bd851509d2 0xab466b86630d66 0xc74073892313a2) (w 0xd843598a5886c3 0x198c52183230a12 0x274418e8cd7055a 0x39e20480e71246)) (q (w 0x23ba18ec33d1ad9 0xd0c49183550ca2 0xc8e52e89d101ce 0x14ba1b0c64b0dd1) (w 0xcf459b80e9182a 0x198c09d81330686 0x4f2074c2ad0a06 0x198c074813d82aa))) (q (q (w 0xab40738323067a 0x198c18e8d5881d3 0x198c09e82ad0966 0xab423a80e90a12) (w 0x1c82074c0e7067a 0x251a18ec72309d6 0x13ac41240e981d2 0x3ac51444e9906e)) (q (w 0xd54156813b079a 0x1422075c0e701d2 0x11d446580eb0942 0xd141a1833d055a) (w 0x3ae074832301ce 0x4a407c8b1f1c4d 0xab409d81350ec6 0x4cc09482e30d8e)))) (q (q (q (w 0xab409d81350ec6 0x221410388bc8943 0x12845f9452f8dd6 0x198c09a876301f2) (w 0x9ac09d875d055a 0x4ec156812f0de2 0x4bc07c852e8943 0x4ec09a87630266)) (q (w 0x22bc441452f855a 0x3e429784a10dd2 0x4d43b18ba90266 0xab41358663025e) (w 0x2f6460e41338276 0x39c09d826b06ae 0x2ea418c44a181d2 0x12860aa84a08a5f))) (q (q (w 0x3592325c11b0005 0x1284073833d0a2a 0x2c0c073833d027a 0x119425085328ca3) (w 0x3ae32880eb1246 0x3cc01e8c270f49 0x2fdc08887df0186 0x3ac3e288830e66)) (q (w 0x3a409d826b1752 0xab42648b030266 0xab42b086f10646 0x14242508a5881d7) (w 0x2c0c09982ad01d6 0x2c445a340eb8ca2 0x142435984b30a2e 0x2c0c32880eb0902)))))) (q (q (q (q (q (w 0xd1c19180e90266 0xab4073833d0686 0x223467d89f281cf 0x1ecc27587b081d3) (w 0x347c3f040eb84d6 0x4ce38d87d90fb6 0x39e156865f01cd 0x2ea445743239a6e)) (q (w 0x35b21a3c26b011a 0x1a62250ca5d120a 0xab452e853387de 0x46c1a3465181ce) (w 0x337c24788b8868f 0x1bac37386e1091f 0xd1c37486e30db6 0x128428c8ec507e2))) (q (q (w 0x39c1568a5d07de 0x116c63243478ca2 0xfbc28c8ec507c6 0x1c2a35dc0e7055a) (w 0x1c44380870918d2 0x4ec094812f0dda 0x39c1568a5d07de 0x123c38646e78ec6)) (q (w 0x1c4438387010e12 0xfbc28c8ec50e1e 0x1d8c1a380e7055a 0x123e52e84a11a5a) (w 0x123c59d83c31239 0x241407383e30ca2 0x123e09d82ad14ba 0xaac00a807f014d)))) (q (q (q (w 0x123c0b381630e0a 0x34b43b183470dce 0x4ec13584a10d76 0x39c15683e907e2) (w 0x27444918a5d120a 0x4ec1428452802b 0x81c6dc80e682c7 0xab432f801482cf)) (q (w 0x35bc5218ab0802b 0x39c1568d550822 0x2c0c34c4285802a 0x33ec27e8948868f) (w 0x2ea46118360891f 0x32941b88b3b0de2 0xe8c26284c91486 0x4ec13582ad0966))) (q (q (w 0xa141a3801501ce 0x308c60d86f686c3 0x9ac3ae8003040e 0x53c32c835e8943) (w 0x128403f8ba5121a 0x16a4073813b055a 0xe6c1c944a190ca 0xe4e00a80e7095e)) (q (w 0x1ba43ef8b7f0e65 0xe4c06180bf0942 0xd84558840b194a 0x54073813b055a) (w 0x123c1a382850a32 0x158400a80e7055a 0x2cec6084285855a 0xdc437581150e96))))) (q (q (q (q (w 0x13245218ca50e6a 0x4ec15683a3098a 0x1f1c409801501ce 0x3294375434784d6) (w 0x2fc39a8c8d022a 0xab455883930816 0x204c00a80e70276 0xd1c13587c70506)) (q (w 0xe4a1b0c2851116 0x4ec1a383610186 0x1d8a142c285002a 0xa1620482851a5a) (w 0xfa427e81631485 0x269a0b1c0e7055a 0x24141a58a3d0816 0x39c15683e907c6))) (q (q (w 0x58e142801502c6 0xf407980c317f9 0x14344a18a5b0f3a 0x346c34b8b7510b6) (w 0x21a43dd885f10c6 0x58c29185290a4a 0x9ac156828507de 0x197c00a80e70276)) (q (w 0x20341a54163855a 0x2dfc532428590c6 0x10f42748729194a 0x5407382ad0506) (w 0x58c41780eb14c6 0xc7427587cd0ac2 0xe4c06180bf1246 0xc8c00a813b055a)))) (q (q (q (w 0x58c5818a671072 0xc760d28d3c81d7 0x3ae0b180eb0e61 0xd1e15680e70a66) (w 0x2ffa1b0c43d0fb1 0x9ac49f840f02aa 0xe4e156894901ce 0x1b7c69681670ec5)) (q (w 0xc8c00a839310be 0x39c15680eb07e2 0x59c0014393868e 0x59e15680e707e2) (w 0xa0c0b3836110f5 0x58c491834701d6 0x9ac69687630eba 0x58e49287890726))) (q (q (w 0xf041df850701e5 0x4ec0b180c3095e 0x39c0758323002a 0xce419b8bfe802b) (w 0xab432f801481d7 0x4ee331813c802b 0x297400a8949055a 0x241409e41638646)) (q (w 0x39c15683ef002a 0xf240b189d11246 0x58c1f783e3002a 0x140200ac0e7055a) (w 0x44438d40e79136 0x17f43df41638dee 0x9ae00a8a8e82cf 0x1eaa156c0150cb5)))))))) (q (q (q (q (q (q (q (w 0x139c4254323944e 0x212a1a3c87f1052 0x165c43c40b18162 0x27e43ef43619c06) (w 0xefe5ef88428727 0x1d42058c0b1068d 0x1d1c3a7871305ba 0xd1e5d4831485bb)) (q (w 0x1b1a1e0cd5309cd 0x1d0a1e4c10901fe 0x2b621f4c7471c46 0x123e201843d802a) (w 0x12863d586070fdd 0x340a274c0150e6d 0x5441f44eb8106 0x1406740865a89fb))) (q (q (w 0x1d22283c6070e29 0x213c6a285238d7e 0x14a614186a28a4b 0x1fc2299cb971031) (w 0x1fa2328c84f021a 0xb6472f4659821a 0x357442846bb8fca 0x149441e46c78fd6)) (q (w 0x1b9e6a487508dbf 0x1d3a32cc6590e8d 0x27e444547058ca2 0x139a383c7670f8e) (w 0x7ec47b470d8156 0x1d1c07f87248e47 0x1be407d873e8e63 0x41437640fb8e3a)))) (q (q (q (w 0x1dee00a8aec8e97 0x14023cece350cb5 0x2b1a3d2c0150026 0x23dc3bf47b3802a) (w 0x3d401182970eb2 0x12823ddc0f900fe 0x1fa2412cec1023e 0x5427a482f983e)) (q (w 0x1fa416c83be9063 0x20e635d8828906f 0x21120b3c16710f9 0xacc27346e78dce) (w 0x43433f42b3870a 0x219608287e2908f 0x2b2a434cb0915a1 0x136243dc0150026))) (q (q (w 0x2bcc28983a70f06 0x22be71a87149137 0x1cb401a80ff0bcd 0xf0600a83c10e9e) (w 0x144245cc4e70fe1 0xd1426948bd80da 0x5463c48cb8686 0x1c0c08d86dc91ab)) (q (w 0x47c49847938f26 0x17f46bc887c91df 0x35b247bc01510f6 0x141c43b49058cba) (w 0x16743f845079052 0x167440b492b8fca 0x181c1f449419086 0x2b3a4a1c74d0e76))))) (q (q (q (q (w 0x184e00a84f50c26 0x251e39f8d490fe1 0x23824c9c6591079 0x23865798513074e) (w 0x36924d2ce2f0bb5 0xac419049a7802a 0x1fba4dfc0150643 0x213a4e8c7e50b42)) (q (w 0x2cd422a49d39a92 0x27ee2858f0493e3 0x1ed250ac8f5134d 0x181c1564a258c0e) (w 0x17f460587b0944f 0x2d0a517c743104e 0x545834a319356 0x133c26889f2946b))) (q (q (w 0x100c71a89ab08a2 0x59c2be8a3514d6 0x302c4d5c4b31d7e 0x27ce482887b145e) (w 0x134451a84031461 0x27cc16e874f099e 0x2414259887b145e 0x27ce25986ba85bb)) (q (w 0x133c268848f1461 0x292e0aa8d32945f 0x28bc25983c10eb2 0x2414158892d0966) (w 0x27cc4d588b901ba 0x12cc16e80bb10f6 0xb7648282b1125a 0x23d4683843d1ccd)))) (q (q (q (w 0x1e0c5758403134e 0x24b425982dd0a2a 0x241425988370562 0x380c1b0882085bb) (w 0xc8245cc65b0783 0x59a4d5c0150782 0x59a4f9cebf13b6 0x19a2517c9671a92)) (q (w 0xb7648283c105ba 0x294600a806f129d 0x59c159c57d0565 0x5403789f31d7e) (w 0x24b425989ab14a2 0xb7448283c10562 0x5403787a49357 0x24b41e082dd1356))) (q (q (w 0x2dea16ec9050562 0x2bac58689ab8806 0x12cc44985130f06 0x2d545874a51802a) (w 0x1caa52cc015167a 0x2e4444d8ad11612 0x29444df85f90966 0x296e00a890505ba)) (q (w 0x2cf44d5c9ab161d 0x54259886310e2 0x12cc4d58a3090c7 0x4c14649ab802a) (w 0x1fbc3bc880710b2 0x26ac42d8bc106c6 0x218c158892d0966 0x17e452d84cf09a2)))))) (q (q (q (q (q (w 0x241416e8a51137e 0x59413785f4851b 0xd642c88b4b08ae 0x1fbc5e08af30a26) (w 0xa3416c87ed1302 0x26fc2fc8a5b09a2 0xa3648282dd14a2 0x2e4444d88690e65)) (q (w 0x5414682dd0966 0x123c05d89a48fdb 0x190c25982d90bbe 0x341c3aa82d90966) (w 0x133c26889ab11ea 0x26fc14687f70fda 0x2414158892d14a2 0x224c6d2428d85ba))) (q (q (w 0x302c5d9448f802a 0x23d42fc884d0856 0x10ae158892d091e 0x13ac247c9eb0ea9) (w 0x21543fb89a711ea 0x232c47088930856 0x2414158892d051a 0x10ae333828d85ba)) (q (w 0x10ac47088930641 0x1fb600a890505ba 0x23843f6806f11e9 0x5416e828d0856) (w 0x205c2cb8da4851b 0x27dc579442b802a 0xb6421585f91082 0x2114158892d0966)))) (q (q (q (w 0x199c470442b9092 0x205c2cb83208fdb 0x541468905108a 0x1fa43f688410bf2) (w 0xb7414688490856 0xf0443d428d920a 0x149c5e042dd920a 0x2bcc59c889b11c2)) (q (w 0x4c4ec828d05ba 0x5448282b1125a 0xac449686ba85bb 0x10ae32f828c8643) (w 0x149e3f989db0fe1 0x1f943f982b30fe1 0x139c3bf42b385b2 0x91c0c385e88fdb))) (q (q (w 0x20c420e8da10ece 0x191432185810026 0x3e448f8eb8848f 0x21443c08861048e) (w 0x2dc2123c5c513b6 0x81c3ac86e3192a 0x1eec384441d83f6 0x213c20e8767023e)) (q (w 0x1fb4055824710f2 0xc8429382b1125a 0x183432782b3048f 0x1b9a190c2b1125a) (w 0x211c3a7441d93b6 0x20e420e88790fe2 0x238415983210dbe 0x24b4259842b09aa))))) (q (q (q (q (w 0x193c14689050562 0x181c3d8432185ba 0x181c3df441d903e 0xb64250452790de) (w 0x12cc09e82468b03 0x1354146860d120a 0xb7427585810856 0x91e21588cb0642)) (q (w 0x2b44201843d0a35 0x91c46583210966 0x91e158892d0856 0x1d4216ec1070cfd) (w 0x181c3e0432198b6 0x1984123458190e2 0x238441b4247851a 0x91c48284b30856))) (q (q (w 0x1b7e00a84f68bd3 0x1964417807f1a05 0x232c2f484b30dbe 0x205c215883d07ae) (w 0x19844828247108a 0x226c0584247851a 0xa3612380b18966 0x21b438a8a5910fd)) (q (w 0x1d5c08285108857 0x1ac04080830e22 0x10ae748842a8bd3 0xd6422b85e90cbe) (w 0xa3426784d11782 0xac449680130966 0x91c425882910da 0x54448428d920a)))) (q (q (q (w 0x215c470887f070a 0x24b4259828d0bd3 0x1fe442588290562 0xa364828247110a) (w 0x24b40098a9f1115 0x221441485970562 0x1f1a32cc01510ee 0x197c32c47bb96de)) (q (w 0x1966123828d120a 0x21dc275c4eb0f75 0x2b643ab47bb802a 0x232c56884030f76) (w 0x24b400984b30cb2 0x20a42cb884b0562 0xa344828247110a 0x1bc215428d802a))) (q (q (w 0x133c2688661002a 0x24b400984b30162 0x20a4482884b0562 0x12cc2f4828d048e) (w 0x221442582b1125a 0x2c61238829120a 0xa322f4c43d0ead 0x4c275428d8cce)) (q (w 0x100c2f4801510ee 0x2c414688cb15a2 0x212c158892d0966 0x20a448288850b2e) (w 0x28d442f40b1848e 0xa3607f874a848f 0x1d72275c4ff0161 0x3c40558aa511ee))))))) (q (q (q (q (q (q (w 0x1d22091c12300fe 0x251c6a784d713a6 0x1fdc247885489af 0x48e091887b09ae) (w 0x48c247c59d0efd 0x238426a84b30ed6 0x13ac46584290916 0x2a943d241238162)) (q (w 0x48c40b88430b3a 0x13ac47082b1125a 0x135e56188508247 0x135c5668b130e15) (w 0x3ae22f4c0150c8a 0x21e232cc83113b6 0xacc363865915b6 0x19741e086bb106e))) (q (q (w 0x12cc470812308fe 0x2c422d82b1125a 0x1bf2091c01509d6 0x5440c87e5159a) (w 0x13d460588248567 0x4c25982d90bd2 0x17a600a847f08b6 0x3e441280231aad)) (q (w 0x1ecc1c288310d7a 0x1b1c2f487f10fe6 0x48c15983030cba 0x116c2758d6d08fe) (w 0x12cc158892d0162 0x1fa4566883c8247 0x12cc09182b38e02 0x35b423f84eb08b6)))) (q (q (q (w 0x13d2091c0150162 0x12cc22d852503c2 0x12cc09182b3002a 0x35b423f84eb08b6) (w 0x3052091c0150162 0x197409e42b3806e 0x48e6b681230a4b 0x122c03f870d01e1)) (q (w 0x213c40c81270cc2 0xe1421484b30a46 0x135441e8819109e 0x1fb43b545239196) (w 0x196633283c08bd3 0x2ac32c85e90a01 0x4e4037807f01e2 0x1bc7554139802a))) (q (q (w 0x4c158892d0246 0x28bc3d94501802a 0x122c09c806f0a02 0x135409188cb0852) (w 0xac449680b109d6 0x4e600a84b30026 0x205c7408b131841 0x24b4009806f0272)) (q (w 0x196405884eb0a46 0x198400a82b10246 0xf5c42241398246 0x1994449448b902e) (w 0xac4496806f142a 0x4e44708661002a 0x1d42091c12309d6 0x13d4589870b020e))))) (q (q (q (q (w 0x1b9c43c4139802a 0x1406512884089eb 0x35b423f8acd0e21 0x215c22d84b30ff2) (w 0x5405884eb0246 0x2c4c33288848163 0x24b4009806f1d22 0x48c42b88290562)) (q (w 0x48e00a80b109d6 0x48a275c6070f8d 0x126a058c0b10cc2 0x42436b4123802a) (w 0x1d62291c7e50e86 0x1cdc0b345e99b96 0x3fc3a44659855a 0x1aee55f87eb0e4e))) (q (q (w 0x1af640c859d109d 0x37a363cb4f1819 0x5445f40df802a 0x1d0c1eb87508dcf) (w 0x100c31c843c8e1b 0x2ec0098b68887b 0x1e4c10887ea8e97 0x1e4e30387b68423)) (q (w 0x175a3d2ce690fc9 0x1454293841d165e 0x242426947bb802a 0x1fb619f83411ade) (w 0x121439f40b18162 0x201e3f287f10e3a 0x1f22412c66309a9 0xd1c41f41338266)))) (q (q (q (w 0x236c7244347802a 0x1bc2417ce271762 0x1c4a41bc69b0222 0x3ec14686ef0222) (w 0x2bc715872081f7 0x23d434283e90936 0xb8c492428d802a 0xb445c5876314fa)) (q (w 0xfa660581e3068e 0x1d5a24dcdfb1051 0x1216171887f090a 0x1cd4396838514a5) (w 0x31540d1849b090a 0x20bc71381f30eb2 0x78c40383470a5e 0xfa466083c10966))) (q (q (w 0x4cc26c83c11bae 0x140c25980b1104a 0x78c27e434789aa 0xd1c07d88371816) (w 0xf046eb84d50a06 0x12cc05888250266 0x1dfc68f8762868f 0x3c434c8a7d124a)) (q (w 0x1352097c12f00fe 0xf04747452f8a06 0x27cc748482f802a 0x5342b3482f905e) (w 0x27e41c289cd040a 0x1cd4399872d05c2 0x2ec4713849b090a 0x12cc0f18807105e)))))) (q (q (q (q (q (w 0x331a0a6cdd709aa 0x20413c84570a76 0x11e4295814d0476 0x53625984d5025e) (w 0x100c14686b10451 0x14bc0a6851515a2 0x11e426c8dd71722 0x2c40998347025e)) (q (w 0x53625984d5104a 0x1d5c3a78d1f0ea1 0x22bc396420581fe 0x78c40382050e42) (w 0x14ec1af420581f2 0x20413c8457198e 0x4bc0a682050476 0x12cc099834708f2))) (q (q (w 0x209426a8b910162 0x1f8445687da8267 0x32820a6c7cd0fb2 0x12143ce422987d2) (w 0x4bc403882f0936 0x78c1e08dd70452 0x20dc27e412f802a 0x78c09782051666)) (q (w 0x142c0a68d730a5e 0x108c216878308de 0x375c41283c10266 0x4be26a80b10966) (w 0x15da099c42315dd 0x78c32d414d82a2 0x532102c01511ea 0x13640a6c3a7073a)))) (q (q (q (w 0x2e4426a889b0266 0xbf45db412f825e 0x1fc4b880f08453 0x3fc08887470e02) (w 0x12cc41283be851b 0x1fa4425872505c6 0x3e41144347825e 0xfa4146822887d3)) (q (w 0xe9c1ce897b0eb2 0x198c099884509b2 0x1fa417183471136 0x4bc42587d10e4a) (w 0x199c26a8b910162 0x141c3e3412f89aa 0x197c097413390fe 0x6a4677412f89aa))) (q (q (w 0x5446ba428d8472 0xe7600a8aaa868f 0xb2a1d3c0151b99 0x382146c2cd051a) (w 0x23fc2a740e1802a 0xfa600a89f0859b 0x1262216c12111a9 0x2f44e34485802a)) (q (w 0x13563c9884c8933 0x28d420189fb1159 0x1f343ec87e10fb6 0x1d9472f44fd8966) (w 0x12cc2ea8659002a 0x141e00a84030782 0x14be00a83c11d55 0x10ac12389291781))))) (q (q (q (q (w 0x28c420185070a5e 0x330428184ff03c6 0x19a426884cf0966 0x4bc6eb890509fa) (w 0x80451542478162 0xb7c2b383530d56 0x1f4c1c289db07ae 0x1f543f087c90fb6)) (q (w 0x14ac3af87cd0fb2 0xbb42ae8e288857 0x5542f78c5f01a2 0x2c42e284b30856) (w 0x4bc123865f120a 0x135e26b88568857 0x1d6427ec1fb1d2d 0x1f843e487db0fa6))) (q (q (w 0x317c27fc7cd0fb2 0x34416645038cbe 0x10ac32f84ff0a06 0x241409780b1048e) (w 0xefe16883be848f 0x91c42587d118be 0x91e48280b10966 0x2c43b082e918bd)) (q (w 0x382123c12f048e 0x28d43f0442b8156 0x13fe25987cd0fb2 0x812281cdd50f61) (w 0xf0462f80d31982 0x2414575840309fe 0x1e0c058812f1bae 0x163a069c2470a2a)))) (q (q (q (w 0x360c6b34205854a 0x5442485f91bae 0x13fc25983be89ff 0x210442586670fd2) (w 0xefc2d8883c877f 0x211442488410a92 0x205c42587d11086 0xf0409780b101a6)) (q (w 0x140a069c247120a 0x197c06943bf883a 0xf041df87e489ff 0x2f45a943bf802a) (w 0x2b4c6eb87ba8a07 0x375c15685810afa 0x4e2283c6850782 0x2c4a09cc84f0a4e))) (q (q (w 0x215c3e3852f8c0e 0x4e42838877110a 0x1a146eb845b08fe 0x13a42938ae88273) (w 0x2b4409984031286 0xf0428186850272 0x1d8427f83bf1196 0x241412380d30162)) (q (w 0x4ce259812f1bae 0x2c8a09cc0151171 0xa6e11d829b01a2 0x1d8409985150c3d) (w 0x34c33082470162 0xa9c29787b48267 0x198427f883d0536 0x211440b8dd7025e))))))))) (q (q (q (q (q (q (q (q (w 0x4cc3e88841120a 0x2c612380d30162 0x3152069c015046d 0x10a4568412f83e6) (w 0x197c6b641338846 0x4cc0a684d2846f 0x8dc46580b111c2 0x4ce77587e48163)) (q (w 0x53638981150d91 0x2062097c12f0631 0x4343aa42378f4a 0x2e7c3da424790aa) (w 0x5431a87368537 0x2c63f680b0877f 0x209a0a6c3c90299 0x180c44343c99436))) (q (q (w 0x17dc3e244298bfa 0x21f2214c4290f86 0x21fa269c8270b3a 0x1792274c8290b3a) (w 0x13da27fcbc118ba 0x5424e8015075a 0x38e00a80e2875b 0x39224ec01509f1)) (q (w 0x5422240e5802a 0x111e00a8446888b 0x127a221c0150885 0x54220449f802a) (w 0xee600a83b88883 0xeda1ddc0150775 0x5446043b7802a 0x13e600a899a89ef)))) (q (q (q (w 0x2a02281c0151439 0x545484507802a 0x14be00a8b008a4f 0x2d6229dc015162d) (w 0x546704567802a 0x16c600a8b1a8aef 0x179a2f2c0151b65 0x5456545e7802a)) (q (w 0x196600a8d9c8c3f 0x36ba32dc0151491 0x545494685802a 0x1c4e00a8dee8d57) (w 0x2b5239ac0151bed 0x545564737802a 0x1e0e00a8cf88ecb 0x29ea0e8c01503a1))) (q (q (w 0x540524793802a 0x1e7600a88c6814b 0x25423d2c0151505 0x5476447bb802a) (w 0x1be00a806e8fdb 0x2a822d7c0150b5d 0x5455e4807802a 0x5600a82fe904b)) (q (w 0xbfe37f84a90e75 0x1112254c4bd0ef5 0xe14254407180e2 0x1bfe08186d28953) (w 0x28622f3c5e717d9 0xe0c1dc477b818a 0x20e601380e2905f 0x24da1dfc4bd077d))))) (q (q (q (q (w 0x1b427b483f8712 0x217e0b589ac90b7 0x218e0fd825b19d5 0x13fa434c34d1641) (w 0xd427b44ff8992 0x119c235869c90db 0x11ae329831888cf 0x1d62437c4b911a9)) (q (w 0x38a43dc27b1b1e 0x21ec18a48878046 0x8c27b487b8452 0x243c0d585189123) (w 0x227244dc20d03d6 0xe0c281489d8236 0x22b601a83ba8a07 0x9d422a82510849))) (q (q (w 0x10960608d2084a3 0x19ca457c3d10939 0x76c02d800d0032 0xd45a080e103ba) (w 0x156414e8b48801b 0x494078405b82ea 0x201c24e4175817a 0xa76323864f0ca6)) (q (w 0x1892279c18b09e5 0x116c24e425184a2 0x22e62cc82ac900f 0x39245fc5a50559) (w 0x165c15648c18156 0x35404d8056918f 0xbf4156409b803e 0x235601a83bc9197)))) (q (q (q (w 0x29d2470c5991195 0x1e4a1b9c37906e6 0x20c23c9c5991ad2 0x4a462448f788b6) (w 0x118c52787f6920b 0x101c223490988ca 0x24a65ed83ce923f 0x1fe24a1c0d30fed)) (q (w 0x6bc5e849478bc2 0x25ee2318aae92a3 0x1e924cdc1770a89 0xe1424f47a5897a) (w 0x26ae05582be934b 0x2d8a4d6cb7d0f55 0x8bc402425384a6 0x155e2ab8e3a900b))) (q (q (w 0x270a191cba90645 0x246c3ac49bf85ae 0x273611782be938f 0x213a4e9ccfb0ff9) (w 0x18cc15649d98b36 0xc0c15649eb8026 0x27ce0828afa93e3 0x4ba4fbceb110ed)) (q (w 0x39843f249fb835e 0xf042898892942b 0x28760d58e109437 0x393a512c8f30559) (w 0x12cc4184a2f89a2 0xe142ce839c9463 0x28d612e846a873b 0x89a235c25b08d5)))))) (q (q (q (q (q (w 0xab20b2c16102ca 0x27ca524c5930c52 0xe245f749f383f6 0x293e46b83cb079a) (w 0xab2356c1890d59 0x167c1564a518b3a 0x296601c83cc94a7 0xab252dc62914a5)) (q (w 0xbac62c4a5d8b46 0x117c34e42eb85da 0x12f4273469d88ba 0x298e2d082ac89cf) (w 0x3052037c66100dd 0x1cc43f44a658076 0x21fc25e872c8e63 0x120624085088e5b))) (q (q (w 0x299e3ef82830f91 0x29a60ad8159044d 0x299653286630cce 0x29ae3fb80ff0e65) (w 0x1f6a538c5fb0559 0x1faa53dc8450176 0x20c4ae4a819d76 0x180c4d34a839306)) (q (w 0x1c62328070951f 0x127a1bcc3790801 0x118441844018806 0x2a4603d844688cb) (w 0x249a0edc64903b5 0x76e01a81db056a 0x29ca15aca090ae1 0x7ec0ed4a09856e)))) (q (q (q (w 0x124c1dc4a738026 0x7b40c688d88927 0xa04506418d835e 0x2a6e22d8aae9527) (w 0x2a7e0f981fb1be9 0x146a550c30b01c5 0x83c6774aa581c6 0x2ab632f88029557)) (q (w 0x1bc6358aa50b16 0x2a9601188ff00d6 0x28644988d4b0ee5 0x1a5c47f806b0cbe) (w 0x39dc0768ab18476 0x24c2552caa5181e 0x2b8a55cc667014a 0xf3c498876b0b16))) (q (q (w 0x1ac3ac8ab90cbe 0x2a9447f83350666 0x7cc74b4ab98a36 0x7bc34c8931124a) (w 0x1dfc3b5865d0cbe 0x9bc55c88d9079e 0x2a9447f83350666 0x2af608f849c9573)) (q (w 0x2941eb84630ec6 0x303c73b88ff155a 0x376a052cab90eb2 0x19744064aad9156) (w 0x1fea052c8ff014a 0xcd419980a5079e 0x2ac2052caa511fe 0x303c73b81f1058a))))) (q (q (q (q (w 0x2a9413780a51572 0x2a966ed82ac814b 0x2a02558c79f0559 0x7843818749020a) (w 0x2a060fd8a2a83c3 0xab455cc6010d2d 0x247e1a8891e957f 0x2142561ce210559)) (q (w 0x166456149a99352 0x2b2e4478ac2958f 0xab2566c1af0ae5 0x3a1c4f84acf8bee) (w 0x2b4e2fc879c93e3 0x20f256ac8930559 0x101c2f94ad98c72 0x20743fd834a95b7))) (q (q (w 0x1fea40ec3f907e2 0x12e439a4ae999ae 0x10cc0aa8da695db 0x2bbe55c823b091a) (w 0x48c2be86a10035 0x10d41248683090a 0x19fc1ee83df08ba 0x180432386df1062)) (q (w 0x18243dc87ad0bf6 0x1f1432e87c10972 0x182457787b70bf6 0x9261b584f28037) (w 0x2bbc3e2865f0035 0x1eda00dc5fb0c12 0x273c3ca436b8cbe 0x3314418418f831e)))) (q (q (q (w 0x10d60bb890e87bb 0x203200dc01b0ec1 0x32cc072445d8aae 0x306428d448581ba) (w 0x1a0e17d8d0889e7 0x23f43418ec70939 0x4d440c813101f2 0x1d8c12c8d71025a)) (q (w 0x146c279866505f6 0x1bca341c2fb0ec6 0x49c38b80f91176 0x1e440f181350f36) (w 0xbec3b182590026 0x1d8c65783070f4e 0x146c341830705f6 0x1a8650f80f68d07))) (q (q (w 0x1d72379c06f1c41 0x13cc3ac86f30d06 0x1a0e2038d0c89e7 0x31aa279c4f30ed5) (w 0x318427980dd00de 0xab4279c4f301ba 0xf3c1cd83cc8de7 0x1c5e01d83cc8737)) (q (w 0x1272052c0a504ed 0x7040c74791823a 0xcdc53f418f94c2 0x362a0e0c15102aa) (w 0x63c5b6479b82aa 0x63e11d827504f2 0x31523d6c8390da5 0x29413942c38586))))))) (q (q (q (q (q (q (w 0x1fc09580f0814b 0x102c54248398186 0x249245dcca507e2 0x1fc247ec77f0c52) (w 0x341a542c7c90c6e 0xa941934aef80de 0x3f436942a58442 0x3f60a6871d0e7e)) (q (w 0x18a43fc810d10ad 0xeac1b0414d8ca2 0x1946237865486c3 0xa9232ac3f51039) (w 0x169445641418282 0x16e111805a854b 0x2352111c13f145d 0x2aec279481d8b4a))) (q (q (w 0x23562fb89dc915b 0x242a42dc10510b5 0x33ec56842fd85fa 0x1f9e3f38c6a9217) (w 0x1fb22afc55f09e5 0x18cc15d47ed81ba 0x27be2d189ee93bb 0x69a184c30901bd)) (q (w 0x147435641498292 0x14763028a62834f 0x13ca0edc01303b5 0xf460046ad8eee) (w 0x1cd600987348eef 0x26a3c9c0dd0f25 0x1694006409b826e 0x1eee0e487ba801b)))) (q (q (q (w 0x1b1a466c0131199 0xe41e546c78026 0x18340694a2f87e2 0x235631388d481a7) (w 0x27ba17ec59905f9 0x41c3c949ef860e 0x36185800c8f27 0x1d62185ce0b0f7d)) (q (w 0x3b645574a63806a 0x2b4670388569577 0x2bc63bf863512e1 0x202a4e2c0bf1389) (w 0x1cea31ac8010c6a 0x2c9c2f54a05940a 0x215c31687d28bd7 0x12bc497871a95e7))) (q (q (w 0x2c0624684b30986 0x1dec50c80d11291 0x2c160a985da9607 0x3182182c3050fa5) (w 0x2c266358b0780de 0x1ed2585cd2903d9 0x35a587c70100da 0xa3c3ef41cb8396)) (q (w 0x1d9c3754b118dee 0x36c2589c6d10da6 0x2ec3e64b178afa 0x269258dc743102e) (w 0x3b2c55749a58176 0x1f4c30386e6963f 0x2c8e41e884d0f6e 0x1fe20d5c1ab18e9))))) (q (q (q (q (w 0x1cea592c7e90c56 0x2c9e630874d144e 0x21da597c06d15c5 0x300c28044eb89d6) (w 0x91e12387f68a03 0x1ea259aca050ea9 0xa0c4414a6794ce 0x1f5a59bc7c10fe6)) (q (w 0x357a59cc7a90c0e 0x1b45444b4185b2 0xab25a1c7e90df2 0x3b2c54c4b47925a) (w 0x1b225a4c60d0fa2 0x2d3e39f8751040e 0x1d1c3ab862b164d 0x1fb603587ec964f))) (q (q (w 0x20a25a9c3d70775 0x304c37e4b558972 0xd44114b598f62 0x2d043f54b678ea2) (w 0x2db622d8a9896d3 0x1f825b7c17d03dd 0xb8e4cc871b05c6 0x26663a3862b0ead)) (q (w 0x2aaa5aacb55102d 0x168443a4215842a 0x236c7424aab904e 0x7c06c4b719cb6) (w 0xf5c7714b7b826e 0x12c25bfc5b70b66 0x27ba481c4af1206 0x16543f74b878046)))) (q (q (q (w 0x226446c4b8b8fe6 0x22142ca8876971b 0xb6411788889723 0x1f0a15fcd3d057e) (w 0x203a3e1c7a90c66 0x1482407c7cb0c66 0x2ed43e34889820e 0x2e7e0fd8758972f)) (q (w 0x2e96435862d0fa9 0x2ec63f983d70fc9 0x2ed6409862d0f95 0x1f6a5dbc13d1d0d) (w 0x2ed40ad4bd987ae 0x3a8c5da815897bf 0x2f7e5da815d17be 0x104447f81550bb9))) (q (q (w 0x12741ea8d8c97df 0x6ec0a443d59062 0x6615d82b90032 0x526377828f0ea9) (w 0x2b3a0ddc6630ea1 0x14e413b42b99bf2 0xaee04082a108ae 0x2b3e3ed85930fb1)) (q (w 0x1c6a5f9ccad18d5 0x35043e880af1aa6 0x2fde03d8484815f 0x1f9255ccab91549) (w 0x1fa216bc72105ae 0x1b6a5fcc7010502 0x1ed25fec7e90212 0x3fc3974c019c9a)))))) (q (q (q (q (q (w 0xf6c3c74c118ea2 0x233603588cc8f1f 0x305e42a81210dd1 0x306e19c83350af1) (w 0xeac3794c1f835e 0x61630881848de7 0x1846206847308a9 0x30861a088ff0f09)) (q (w 0x7660d281d90559 0x1eda393c1110e4d 0xf45e84c239d6e 0x2d841b9834a984f) (w 0x1be44a3866c9873 0x5424a3c7ab0fee 0x23fc5d64c3f8fc6 0x29162a48a449893))) (q (q (w 0x1d425eec2e517b9 0x316e3f986e50212 0x317e2f0822f11c5 0x188629e8621086d) (w 0xdfe5e4837f0695 0x1e4212bc25701b1 0x1bc3b1479187b2 0x318621080a09793)) (q (w 0x132428484150959 0x318e31180a4882b 0x2ac25fecbfd0e8d 0x9c3a84c65839e) (w 0x4143aa4c718dca 0x36d442b4c798e1e 0x32f2640c7d310a2 0x32762a38c8d83f6)))) (q (q (q (w 0x3182654c0270dd5 0x2b643e94c61884e 0x1c04315871095b3 0x32be0aa85789957) (w 0x1a5c658c6271249 0x30da659cbdf0f36 0x24b40aa87610c6e 0x3ec040896e986f)) (q (w 0x1e84156496f80de 0x330607f869a9977 0x47c73b4cc58ec6 0x334e14e88ca998f) (w 0x14fa390c59d0e41 0x6746894cdd8b82 0x67c2b1453f8a7e 0x34c0be419f8702))) (q (q (w 0x16b4322417d8322 0xe0601c88d28323 0x1fc22d6c61d0c5d 0x39fa66fc6e3040e) (w 0x5544b64ce18cba 0x9746d04ce39a0a 0xd2e1cd834a99ef 0x2c267ccd7f0799)) (q (w 0x197447a4d039ac6 0x343630386929a13 0x228268dc6611cfd 0x1882450cc2d007a) (w 0x31ca224c5ad0892 0x1dcc3b1892505b2 0x8f422486990efe 0x338415886030d2e))))) (q (q (q (q (w 0x18244918e7f1a1a 0x16b60aa8d1b04b2 0x249434c8db50ec5 0x20646db88569a37) (w 0x3384428875905ea 0x343411e883d109e 0x16b430186970562 0x18244918e7f08ee)) (q (w 0x30245fd4d2d84b2 0x34b442b82b30dba 0x11dc4018ce110a2 0x16b430489231cfe) (w 0x144c22445ad82aa 0x1a5c30489230b5a 0x39fc6868ce10c06 0xd6c616834a8893))) (q (q (w 0x302415986da8697 0x182422489d318e6 0x1a643bf892505b2 0x197c33089310ec6) (w 0x39fc22489d3027a 0x1a5c158823d19c2 0x96430489230c06 0xace5828624847b)) (q (w 0x34c211ec1550479 0xeac0bb890f17e6 0x3884584875909e6 0x1d8c17d875d02aa) (w 0x25f443787968b5b 0x78c07c8129024a 0x189658484f316ba 0x10b627984b90859)))) (q (q (q (w 0x1b123cbc91f0d2d 0x248c25c842d173a 0x5d43b183011dda 0x2f9c05e80f101f2) (w 0x3c409489311612 0x4a65848be7017a 0x303c0bac8c50f2d 0x194c094806b02aa)) (q (w 0x2c245f38eed09e6 0x1e641674129891a 0x189409486928603 0xefc27941298b5a) (w 0x9e63f38278877f 0x1dfc34b8407077d 0x5546078cb5118a 0x3bb427983ab091a))) (q (q (w 0xefe094869b1612 0x248c34b8adb0efd 0x3da216c22b0d26 0x37ac4e7827103ce) (w 0x145c65a842d059e 0x13cc1d5848d031e 0x9e20c7cb091dda 0x55452f8cb5085a)) (q (w 0xeac246818f0fce 0x3bb409485ad09e6 0xbec3ae83bf1612 0x385c1ee418f8ec6) (w 0x239c5848c0b091a 0x63c094876302c6 0x2c643ed41298026 0x302c3ef8cd10cc6)))))))) (q (q (q (q (q (q (q (w 0x16b43eb876311ce 0x4c09487d30dee 0x1f4c32f8b09031e 0x4a6009818f0252) (w 0x1a400987cb1185 0x1d8c0c7812911ce 0x19843c14069813e 0x78c07c8131025a)) (q (w 0x1a403784f30756 0x1bc62941299612 0x4a6094806902c7 0x24045858bdd0a2d) (w 0x63e0d789fd0432 0x1bc5848b1d03c5 0x1a400981291922 0x164c74189a680d3))) (q (q (w 0x2ca2094c7df10fa 0x4c07180df004a 0x9603482ac8027 0x9c60d78d291bcd) (w 0xbee215882f0961 0x255a1dfc46d0f21 0x2f941e643dd8496 0xec424e442b83de)) (q (w 0xfae1ab83ea885b 0x269a2d6c3e31151 0x56c0da46258b2e 0x1e0e0aa853e836b) (w 0x1c440348cab0559 0xae434b47918e02 0x1e5e0fd8f008573 0xab23ccc5f71491)))) (q (q (q (w 0x164c2f2482f8c06 0x270c24885ce90df 0x17f42f0822f12c2 0x31fc34b44918c5a) (w 0x12d425b86948b9f 0xe6c00f8be28d2b 0x167c3d948c587ce 0x132c23d80e891cf)) (q (w 0x301434b44cd899a 0x137626e86969203 0x247e3748029104d 0x1d54374810b10a9) (w 0x297e03686f092fb 0x1fea2eec5dd0d2d 0x2b6e199833514ae 0x248a485c4771215))) (q (q (w 0x1ec27b4b0580f6 0x1fc43cc87f29617 0x70c0104b198ff2 0x2704532805303da) (w 0x3f401d8ccd07e2 0x197c53541c381f2 0x1cfc4b789230bf6 0x197c4c0496f8d76)) (q (w 0x1f924b7c6bb12de 0x16642cb87590386 0x198c35d41c38d76 0x70c4b782ac94d7) (w 0x18b46358a6b0fe6 0x67405441c38ff2 0x146a054c19f0ac6 0x7443e6419d998a))))) (q (q (q (q (w 0x24b445f8829102e 0x1c243148710833f 0x20a4314882092df 0x1b8408487ee94d7) (w 0x1cfc4838756963b 0x70e0e187c8920f 0x1b1636481050d89 0x1b1408d81090ddd)) (q (w 0x1b2616c89c28d8b 0x17c659e85f10c5d 0x61c117827d0031 0xed61da8a0e8033) (w 0x18be3a080350ff5 0x1a5a208c4110d2d 0x176434b42398472 0x175e2eb86968bb3))) (q (q (w 0x1a5a2edc5db0d2d 0x171428c45138a26 0x17562ea86968a33 0x105a11fc5c5047d) (w 0x103434b44178b8a 0x103e2078696881b 0x1a5a20cc5c50831 0x17b434b423b8476)) (q (w 0x26162e289848bdb 0x145a4bfc5c512fd 0x29fc34b45178b8a 0x29fe5758696941f) (w 0x1a5a575cb3d0d2d 0x1e1434b48b5916a 0x223644686968f0b 0x1a2a59ecc070d2d)))) (q (q (q (w 0x17bc34b468b8b8a 0x2d762e28c248bdf 0x1a5a251c5c50945 0x1ac434b4b9d98de) (w 0x17d62fa86968d63 0x342a5f1ccf50d2d 0x171467f4be58b8a 0x2fee691869697e7)) (q (w 0x1a5a602cd6f0d2d 0x29b434b4bff97fe 0x28de51b869694db 0x1a5a56fcadf0d2d) (w 0x1aac34b4c079b4e 0x2ebe5d786968d57 0x26c2612c5c51b85 0x2cfc34b49b18b8a))) (q (q (w 0x13ee2e284fa967f 0x3aa2440c5c51101 0x35b434b4c2d8b8a 0x2b762e28adc98a7) (w 0x1a5a214c5c50851 0x1ca434b40b18162 0x234646886968e53 0x1a5a146c28d0d2d)) (q (w 0x3ac34b40e981d2 0xf262e283c881d7 0x2faa530ca610d2d 0x17141284beb8b8a) (w 0x31be73d869684a3 0x2d8a129c5c504a5 0x171444d4b638b8a 0x31fe64186969137)))))) (q (q (q (q (q (w 0x1a5a55fc5c5157d 0x1714556479b8f36 0x7060e08696955b 0x2e125a8c5c516a1) (w 0x17146ed4b858b8a 0x33462e28df89907 0x1a5a481c5c51205 0x17143e14bef97de)) (q (w 0xafe2e282be8f87 0x203a55cc5c51571 0x340c34b480f8b8a 0x2f765ee869699eb) (w 0x1a5a1bfc37f0d2d 0x171420a42b38566 0x30866108696882b 0x2a92308c6110d2d))) (q (q (w 0x171427f4aa58b8a 0xae62e282b889ff 0x1a5a266c4cd0d2d 0x17c434b45c59436) (w 0x1a5e70f86d28be3 0xab250dcc810fd5 0x1a426f4c818bfe 0x1a442b42a7854e)) (q (w 0x9c21d3c3a7107a 0x6bc62a81550432 0x301418f44df983e 0x33fe66882ac863f) (w 0x2d72681c42911d6 0x340a5aec06f1932 0x1bc60c8b5d074e 0x4c407c866509be)))) (q (q (q (w 0xe9a64cc31f025a 0x2d74098812d01f2 0x137c28c8c991d8a 0xf04156831f0cca) (w 0x33442148c991d8a 0x137c037831f0a32 0xefc719431f8cca 0x1e2400189310ed6)) (q (w 0xc7c49080f11b36 0x23f41e0826a863f 0xf43c481e30eba 0x1bc18f8d7d026a) (w 0xc7e330866509be 0x2492012c59d0049 0x1dfc60c876b09ce 0xc7c0558a7d12e2))) (q (q (w 0x2f417b831f89be 0x23fc164815b02ba 0x3b44b943a782a2 0x33ec2e0862081db) (w 0x3b40f68bd11c76 0x3b61d3833302aa 0x1a4a1dfce730559 0x302c07644e7944e)) (q (w 0xb1441785dc81db 0x1dac2ce8af101da 0x30c60c8cb50efe 0x32dc1d3833702aa) (w 0x3b618f8c0b0eba 0x1dac18f8cb714a1 0x104464b431f9832 0x170660f8c48874f))))) (q (q (q (q (w 0xc7e076831f0efe 0x1dfc1d38c730ee5 0x24c434c827105a2 0x197c32e8925051a) (w 0x55460c86930aba 0xc7c30386031cfe 0xe9a146cc6d01da 0x30642e08dd719a2)) (q (w 0x1f62076c0ed051a 0xab2146c7cd0b3a 0x167c3ac431f8852 0x17066ff88428abb) (w 0x1f02490c0cb01b1 0x16ca513c7bf0b26 0x28c2124c5b50492 0xd0c2a145b588b6))) (q (q (w 0x29462618cfc8a87 0x7ba578c60119fd 0x84e0b98213006e 0x2f0400f804d0901) (w 0x18044f540118022 0x23cc21480b0809b 0x2d7626480b08903 0x170a5e8c51304e1)) (q (w 0xfcc1e5842b05f2 0x2ac4e142f98076 0x170e27289228857 0xa60bcc170fed) (w 0x44437d4115822a 0x20c264cc7e30e3e 0x6a463a4cfd9d96 0x66c72c4c7582be)))) (q (q (q (w 0x9820cdc42f0146 0x200a217c263191e 0x40434d4c8f8b16 0x42c0014cff9262) (w 0x2a3a685c9311a07 0x47c3934d238b32 0x1c9c68887ea8e4f 0x180c45c47278de2)) (q (w 0x7ec3b14d118c66 0x2cc63578b309a53 0xb2c06b824f047d 0x8fe14b893081af) (w 0x1dfa127c5970fb5 0x25c444c8925004a 0x2ae4491402584e2 0x178428f42978782))) (q (q (w 0x147e54c88848597 0x1d8a44cc8d90a31 0x4843b149a19342 0x34be00189311a5b) (w 0x4e2698c155121d 0x215209cc9230c02 0xf44874d379bbe 0x123c3b541998332)) (q (w 0x1dfc1c2876a891f 0x3344055897111be 0x1c2c2c987089a73 0x164c0c8887e9a83) (w 0x78c10c81388323 0x3cc0618c8300de 0x34e407b413989be 0x3064192813889bf))))))) (q (q (q (q (q (q (w 0x4b401280f28273 0x180466885190112 0x248c4fe81ef09be 0x4e43328c1900de) (w 0x5cc28c8198804b 0x199462c866117d2 0xf6c76e408985ca 0x554001869904e2)) (q (w 0x2240f9895f0ed6 0x199401b8c1905ca 0x94c1934089804a 0x794649813980de) (w 0x6660aa890f03ce 0x662129caaf09e5 0x9660c80250112 0x24945f58df30ee5))) (q (q (w 0x34c2044cd3919a2 0x8ac04441999832 0x2263008d39058e 0x1172163cc1f1a2d) (w 0x1dac0a7877f1a4e 0x1e244928c950ec6 0x7940f382c70112 0xa9c14b40899246)) (q (w 0xa5e32e824d18a2 0x1c82163cc1f18a9 0x2584274872d097a 0xab416884e91282) (w 0xa9c16382970f12 0xbac1268c511906 0x248c3008d050112 0x5cc0bb81e703ca)))) (q (q (q (w 0x2260128c190332 0x1fda0b9c14f11b1 0x307c0b941999632 0x5cc2478af082e7) (w 0x25e449180891832 0x226421a4025804a 0x3064044802502ee 0x1b2449240258eb2)) (q (w 0xb8c51987f882e7 0x936389875883cb 0x270a14bcacd0eb1 0x11e459942a78176) (w 0xa0c23085ae858f 0xa8423f825085cb 0x13244a442eb8102 0x23047074325818a))) (q (q (w 0x24c222ec02300d6 0x32cc379448f8b16 0x1eb439b8002897b 0x137e03783ab09e6) (w 0x1bce36286ff0de1 0x146c040806f09be 0x276442644df80d6 0x1c8660a87588dff)) (q (w 0x1d8a26fc33709be 0x1bcc26f802309ee 0x20428d806f00d6 0x1a642ff88b889bf) (w 0x235c1f98759081a 0xeac27983cd182a 0xcdc6b186931966 0x1bc408288910812))))) (q (q (q (q (w 0x146c037806b0ec6 0x21c26fc4df0102 0xeac2798a5c8de7 0x1a4c302872d9966) (w 0x13cc4438c148f5b 0x1eb43ac48878756 0x1ac3798a4d110e 0x1512379c51b066e)) (q (w 0x1bce64d86f302aa 0xf1c20c84a70829 0xc32f83f10bea 0x23fc0ae8cc51262) (w 0x3e4086810902aa 0x1bc19b8bc90de6 0x1fca20ac4df0a36 0x15743bf44a7821a))) (q (q (w 0x56436c844689bf 0x1b660ae815b1246 0x1b64379c2a11185 0x21c1a68403066e) (w 0x21e0358415089e 0x1f2220aced31115 0x252a0f2c1e505c6 0x22943fb42e382da)) (q (w 0x1b7471286de8db3 0x221e33288f88f5b 0x146a44cc0870115 0x140c2bc48a59a16) (w 0x24c43b989250972 0x100c19b815102aa 0x2306332813c8a07 0x236639e81070ded)))) (q (q (q (w 0x140c1c78151195d 0x34ac1564503866e 0x33441d584f3121f 0x146464d8c311ce6) (w 0x226420880870a06 0x257e19b8d629283 0x13cc3ae8d2b09cd 0x25046eb80870756)) (q (w 0x139e44c895f0a06 0xc07181090ac1 0x13cc011803b1b82 0x140e273806b0756) (w 0x24a42b0cd7b0799 0x226422783370a06 0x1582281c40909ce 0xefa2b0c409066e))) (q (q (w 0x10341ca8a2d0f42 0xf3449f83ef07c6 0x13cc19b85611bae 0x1d821cac4090756) (w 0x12140d280ab0a9e 0x23fc3ae869313de 0x8c6b1877f0a36 0x1ac2818759072a)) (q (w 0x22642278087066e 0xcdc273813b09ce 0xe5645c8750810f 0x21c01e83371829) (w 0x17d45228692807b 0x5543c486b30eb2 0x1a6447f815d0efe 0x4ec04383371832)))))) (q (q (q (q (w 0xcdc3ae865f0cc6 0xf8e3b3894c877f 0x1bc19b865f1a0d 0x21a1dfc087077e) (w 0x159c3fc43ef981e 0x2af2227c71d0fd6 0x39dc5e4893108c6 0x12161f78087077e)) (q (w 0x49401044e787a2 0xf2c1bb805100aa 0xf840018039079a 0x56434c8a69090a) (w 0xf4273893102b6 0x1f403783bf066e 0x9ec1394021810e 0x1ac1a68440807b))) (q (q (w 0x39dc1f784630806 0x22740014051810e 0x30643ac805114b2 0x2f2419b88ff007a) (w 0x22bc0438c9b1cee 0x39dc5e48463023e 0x110a01ec3ef010e 0xf432e8cd51506)) (q (w 0x1ac03e83ef0042 0x861df80870806 0xf66b18d0d0eb9 0x2492028cc370559) (w 0x9ce62887730c3e 0x54447f85a300a2 0x21c60c8759066e 0x30da028c3ab09e6)))) (q (q (w 0xeac279864904e6 0x10643c2841284e7 0xab21dfcc5106ef 0x5541bb43ef89be) (w 0xddc77c83ee86ef 0xeac2798273077e 0xbd419b815111fe 0x21c60c80510d26)) (w 0x28c02102aa 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14499438098204019736582),(1,1179664),(6,1012658830855564870146263875615),(8,4624946521289065194346043797512329),(9,963137300016918435932225585169),(10,136354878382177),(12,166076904860040403977992385416869901115438),(13,4612221996816663003168),(16,116012369764503),(18,69823362131476081516896302),(30,968387732358742135),(31,932352336927637648),(37,114910240563337),(38,63229301284923),(40,116012369502326),(45,8892371075658583056529),(52,8389353535),(55,1581239),(56,4464643538427195088921),(67,116012369559703),(68,4685766513304089212805740812460078),(77,4462667441652123926058495919726737),(79,12886327359),(82,1121499123901980838),(84,614090803631881119930512515220),(87,8043618172539943247899),(88,995415378846400626),(105,126456119107681),(107,544750443698991235197847158899),(111,279240771163602966),(112,279240771163602958),(113,279240771163570190),(114,279240221072211982),(115,702645114417717281),(116,571997215002210520882378014834),(117,107214867447922),(118,118210050777247),(125,864778000343957537),(126,864778000343892001),(138,79169199546397),(139,4612194978515822813201),(145,549489738181656602),(148,9150639005135377711217),(151,58639359377382988258410528),(153,72543150100180579761258528),(156,58337607614447471222325363),(157,15772426434),(158,16108052674),(160,869298093518168209),(164,9150296712868308394014),(165,11289920813158069854226),(166,8634085138373972074527),(167,1589415),(168,1589419),(169,102266997989527),(170,227),(171,14905419600110310195234),(172,1589417),(173,1589421),(174,1589429),(177,12953534527),(178,1080969475833340078),(179,1117021362663121002),(180,107214464712872),(183,10847144907794660253702),(185,517949695235383322),(186,307651485500312209997287619699710584545302),(188,100067236446375),(189,8855301930080044179488),(190,1035919732711039073),(194,13282191719156867989543),(198,1058448728514699406),(199,8671005648673207345294),(200,70726661961977578813620273),(204,74962256307210263055564862),(205,547234787217611054777789235344),(206,105563720744993),(207,4422075381111654065543475091472415),(208,12282224726),(211,277330306866150144393750085666),(213,71032878224385271357874344),(216,102266259734699),(217,128654538801323),(218,128655881093291),(219,128655344124075),(221,123705662242846),(223,1117010364996706320),(224,102816619520114),(225,7084387480707046834209),(226,1080993118353580239),(228,16108011631),(229,544751652587908354480348020884),(232,309520676490623888115099762719),(236,20771662160490105824728043888191078447),(237,304557128347483404903075020831),(240,1008911880251703329),(241,102816552321087),(242,105565599793213),(252,355820107844632593),(254,4612194984014454841361),(256,123616834470152191827386402),(258,7121285482350571135129),(260,2271877479334687806636249575604240),(264,1008911879848984609),(265,1040427732532715665),(266,1085466478256726191),(271,72845455256526777952116878),(273,8301958157414907936913),(276,508942496047685664),(280,277331515939597768003812868140),(281,11289920815357093109778),(282,842273747646120104),(283,8265069192108703334433),(284,102816485367922),(285,102816619585650),(286,6457076563563996700704),(287,8265006132368273170465),(288,391232578355881277534075486238),(291,9150593972440189042721),(292,19940712121438404135620792215157440546),(294,783689564262424638),(295,1080966172600033338),(296,616564265231618840321659682931),(297,508960090112909344),(299,66497598520821549844570252),(301,35968457975834282608156703),(303,833234654902837280),(309,549505682375163959),(312,1080993118353318063),(316,475425499119963077404219588671),(322,1080980472493310064),(326,1053955574985515066),(328,981897980947685454),(331,1062978719843835950),(332,83569393803297),(333,1053962171786944566),(334,299617459219596615550576746528),(338,360331405596942367),(339,4243160997508596293663),(342,67078129041470),(345,616567892599378012461369319538),(346,71032730740470035249758256),(348,1053908840976597054),(349,75264229494199290384801945),(350,544759810032956857159256596522),(351,36876480542149558088843290),(353,7158187983745028841627),(355,1013428127752511641),(357,37783396492986990186684471),(358,1053948977983373466),(363,7600923335263932358715),(366,4169401060405050335257),(369,3800421123141765816351),(370,20273181399470013918718412642582978592),(371,873803893511127196),(373,9187523502030688821363),(378,8523413693780991590574),(380,596757828733772546724802691217),(381,4442367671264627556832459066957838),(382,508942495175229478),(383,963870386419859479),(384,463043378348817688168171225151),(385,128658297176175),(386,8265006138415116664865),(388,247715573772009494),(389,128655075270710),(391,8486466157489234174016),(393,4464648029931456340016),(397,131957167325354),(398,4501487472134567878682),(399,9150404782770046746686),(400,8855491084563197567006),(401,1116998272919207993),(402,8302021228702559617179),(404,67),(405,12027736546106405347334),(406,262466865186225991416331452422),(407,12470512451469814947858),(408,549916578125628597215060713394414268252194),(413,14794739153262386675778),(419,1085474174569537681),(421,571993285735001815661434486886),(423,4353868498393367126038),(425,194621209362531),(430,117661570236615),(431,126457663258823),(432,131957099716687),(437,136901412257846),(441,1058466323519627465),(442,8892344068353730928655),(444,8855446081008154804368),(445,8412692695292820635790),(446,1080969473349263407),(447,71032915325061543570718834),(448,69823878766430176404488337),(451,4464548950739385712671),(453,1058459725644292241),(456,119860794867915),(457,74960263297668294092652576),(458,72541378897509072587055134),(459,128657491869899),(461,113813212414094),(462,3948040130970779901969),(463,1117024664419237999),(466,131957301846188),(467,8634062633025789968498),(470,302090920856209824533436432410),(474,292187400541908765736710619151),(475,495439944778072134),(476,495439944778072078),(477,495439944778039310),(478,4058639521273291726862),(480,131957100494959),(484,1117005965138223182),(490,1010196854678518973768973959200),(494,8523229028602338467990),(497,74961296558534650264682528),(500,65289927034748691030958154),(501,1085494517682487497),(507,8892357580805304238225),(509,680093575471693855),(511,1080981022584717456),(512,950326597691981850),(516,229),(518,118211795902578),(519,120410819158130),(520,120410953375858),(521,119861130461395),(522,1117015867252506713),(523,119860996235379),(526,1035941176207663182),(530,8080516178031825715357),(532,136351656632435),(533,698121168188039223),(534,4095614081911188881423),(535,5963320608152758503055371069145128),(536,73752592536779443454320793),(538,8523413693231168676015),(539,9150666051479267909830),(542,950310105017442335),(543,517963990832963654),(546,531473140380385302),(547,531472590289027094),(548,8006603065755599036448),(551,8265006121917610459168),(553,118761685803158),(558,85222285762622),(562,544988887400505376),(563,123314123386405014953541657),(565,294653608033182348305372545055),(573,9187505488733838868674),(576,9150580475938179825783),(579,1013429225385042039),(580,9150593986187843231944),(581,8855419053355559501905),(583,123158188507169),(584,37783396492986988374745143),(585,37178527655730861717446670),(588,968376734893449369),(589,927827290380312637),(590,53332220182560),(591,549489187821797402),(592,1035933479626268736),(593,121510196109427),(594,128657693171867),(595,8855301908088200896543),(596,4612167953620597694493),(605,3948040130970779901981),(606,113811735363694),(614,5050891988524341946570840460206194),(617,1117021364273741935),(618,1035951071812313184),(619,1080992568462647392),(622,37783138157505163148353567),(623,15704899695),(624,544988886527975456),(625,436881601528569878),(626,391843406298734606),(628,128656685891695),(629,126456052023415),(630,56221765875503560011464736),(631,127008090284239),(633,639039),(634,594281949060922034215614799931),(635,292751570045681678),(636,563014832325771326),(637,136354877857907),(638,37783101309056311812956207),(639,571997215223593967763821142131),(640,4665494005707749637782263225245728),(642,1013429223841546390),(643,563016481593212990),(647,436879402505281550),(648,409860003831472150),(649,129208120270962),(650,15705358563),(651,15436898419),(652,15705333875),(653,1294366),(654,549495785227149374),(655,8854941611871271845920),(656,3210089279036695240729),(657,7600923336367873310753),(658,16712032450),(659,265729972281516054),(660,37783396411907901363773471),(663,549499633517707319),(664,35667554925223303713710118),(665,8265069192108837552161),(666,292188609947429303471884066854),(669,544998784213147710),(671,9150666051479267647654),(673,1117015867454496920),(678,2454431560583041301546289728946210),(681,13282160193960348811304),(682,13282196222757367775272),(683,136905372786883),(686,11677851755),(687,4464575984432314523670),(689,1117024664621220008),(691,563003285104230429),(692,1058470172011749578),(693,486447588594638895),(694,1035941176476033082),(699,563003285641371677),(704,1080990366620901488),(705,8855495625551522644155),(706,68611041800172726217564247),(707,563003285842771994),(708,1085496717980590253),(709,105563720261665),(710,131957302050988),(711,7121285486749087408281),(712,131957301805228),(723,122105640351707897185026094),(725,309521584070648515997811302488),(726,1058469621383405766),(727,2474746159650508610282520186388512),(728,517974437468495934),(730,121510598287392),(736,1080992568060010586),(737,963800558974787598),(738,1080988718964031599),(739,14905523218638552064018),(741,3948013091778883608607),(743,1058472919313989746),(744,36876591447815424607707186),(745,70730646931632093518160014),(746,124808731189362),(747,134155586912370),(748,134155586650226),(749,134154512908402),(750,124258908258418),(753,122406174417886809864421391),(754,64878568890427),(755,65893320060388338852683790),(756,6419876808651683659807),(757,66499000149073489048109087),(758,136905641074802),(759,1121520564580032626),(760,74962071826278524663537778),(761,4243233078744013488178),(762,1117016964482875506),(773,123314861355260900778098742),(775,37783396511001936975593504),(776,968391028141899890),(777,2535603294399629561840217857720351),(783,563014831990071358),(784,1080990919330308294),(786,549504033309188155),(791,927848736225615887),(794,128657491779707),(799,1058459725644046478),(805,79169199546393),(806,127005942538415),(808,1013429227600052344),(810,1013426478417846350),(812,563014832191529019),(813,64878367170607),(821,14351864145614343323654),(822,544999333096251417),(823,14315123789751604543522),(824,14942159955973048975366),(825,15089733908562725388294),(826,15089887040847405711394),(829,3318037),(830,9150666051476985929887),(831,508960090381475872),(832,10884029392041627942946),(833,7489927596308643373082),(834,63229100089403),(835,14942313105852063088706),(837,837770147146154099),(838,8412701696994047139994),(839,3186995),(841,1884262),(842,117269494288334069109948482),(843,9150449851753615007760),(844,1966192),(845,1277980),(846,123314123386405015691821122),(848,932332544376094766),(849,4612122903329330626591),(851,544971292731129894),(853,53801811172330366824841242),(854,481935193411149850),(856,9150602976892477169778),(857,136355549864130),(858,391843406298734618),(859,3579078213603831308302),(860,100063678832697),(861,1008911880251736097),(862,1053965471932342368),(863,414381198463688735),(864,3579024168757156331537),(865,396364600662482975),(866,711652313672458273),(867,571983612963129057768741756960),(868,4612203968122623287322),(869,995364245246730300),(870,819750799357239312),(876,614084153027105094344618287126),(879,53332488618016),(883,64878568759355),(888,1245208),(889,136902218277017),(895,1053968771675185248),(898,8634085138376321482785),(899,9150404751430206750752),(902,8855364983771751915550),(905,517972786858672175),(906,531483586009358398),(907,936862535235526801),(912,13020282926),(913,4169446081556575019022),(915,1008911880117485601),(916,8634067138824910782578),(918,932345736099323951),(920,8043645194137707954209),(922,272376128488520100196657659935),(923,292759816382890001),(924,100067236364351),(933,5571353609455878275103),(937,1117024664487125199),(940,1425454),(942,1490998),(944,1523770),(945,1572928),(946,2914864804417272725521),(947,562985691509030944),(949,1687630),(951,74961665921321318558793817),(952,539769061058762446553242501160),(953,1785946),(954,8634058129426230091926),(955,70730646931632093517963423),(957,986395533261389980),(959,1917034),(961,1117024664486879398),(962,124259109585010),(964,2031736),(966,98967590600828),(967,4169459615996299452433),(968,981868289570226200),(969,292188005004832083848032673817),(970,98967590625448),(971,34156102363165156679475231),(972,4612231017211802509374),(973,12550856818),(974,549504033309384766),(975,131956831797359),(976,131957100232815),(977,1080963977804906559),(978,37783433386475137605541914),(982,8265123208910852063248),(985,68727396483131),(989,1080990366889361526),(993,837769594504372278),(999,9150593984536695742522),(1006,7084391984856363180065),(1011,58035339212007522172059711),(1014,65894058065308205329940511),(1018,72846193301955953345216706),(1023,1053962166686457949),(1026,4243142982560129671199),(1027,119303521828896),(1031,107214866964595),(1034,1117010369157455950),(1038,355825057190502431),(1042,8080583716078418067488),(1045,981886981669904411),(1046,1117015867252736089),(1047,549502383840280631),(1048,53332488683552),(1051,85772108046369),(1052,8080642281019677024401),(1055,8523382168583667310797),(1059,4169401060405050613791),(1065,788217356233130129),(1069,292764214429425678),(1071,6161707942969434431502),(1073,294663884419202946561789394975),(1074,878307482668359705),(1076,896275155826376783),(1078,2914878323462559227926),(1079,64878770217019),(1081,864776896872423488),(1085,571986937804114269992246542368),(1088,1117005965272440910),(1091,1085490666102980641),(1092,3579060206901097914393),(1094,986407080079966322),(1095,128656685785135),(1096,644050482989621270),(1097,131956832059503),(1098,1035906536960811024),(1099,1026942225639678146),(1101,571992983282041853086264336499),(1103,810744151738220686),(1104,571993890308614609263431770214),(1105,29319808824925078294028319),(1106,123155906691105),(1107,9150666047626010296409),(1108,1058460275534569670),(1109,986403780672577695),(1110,436897546594680849),(1111,114905475383328),(1112,4464643554372395474999),(1113,8264979067335235330075),(1114,1058473471284658290),(1115,8412692696941886718105),(1116,549504033309048879),(1117,38884543823237938542435237913033195665),(1118,3357573164031870754841),(1119,549504031027347503),(1120,15772172481),(1121,13020627127),(1122,62569475050789542951002254),(1123,549504033309188158),(1124,66498041368780108440174737),(1125,549504033107746863),(1126,453122929014294404800532660247),(1127,74962256293719262832951494),(1128,990912328974811250),(1129,8523422700980246069390),(1130,563016481592983602),(1131,8412670175645416308881),(1132,6862900447730471485473),(1133,4464621008333423632416),(1134,1049458018310078580),(1135,4501523517975896342554),(1136,549504033309073455),(1137,4280162600086766542898),(1138,128657491705979),(1139,563014831788482607),(1140,136354878636151),(1141,131957100691567),(1142,409860003831472142),(1143,123149664657433),(1144,136351656632407),(1145,136353804632183),(1146,136354878374007),(1147,119303521927200),(1148,1008911880251637793),(1149,1013406134097330321),(1150,1917051),(1151,1589427),(1152,1017933926738837618),(1153,986405979695562867),(1154,1013412731167154326),(1155,7084387480700335816734),(1156,864740062561566745),(1157,75264118786712700272099528),(1158,118211527385238),(1159,1053968764830138430),(1160,74962256293718160435437736),(1161,6161892629037869097010),(1162,1053944579131490446),(1163,4464643520833666670617),(1164,8855364996965891448886),(1165,1044962122311065775),(1166,1013428124329910414),(1167,9150512881256066441231),(1168,544759510679549847462653173900),(1169,1753174),(1170,124),(1171,292766965087731744),(1172,1053962173465280654),(1173,1053955575388168256),(1174,14631256187),(1175,86322065391674),(1176,1835104),(1177,65893541556477994853998625),(1178,68917073748282960456048834),(1179,1040449725382910154),(1180,8412692696942356586638),(1181,71032804604059206437519502),(1182,1058470171944542378),(1185,9150620994039630798912),(1186,116561924391106),(1187,74960485185570016083058752),(1188,14765744323),(1189,391843957598109727),(1190,136353804157047),(1191,1117005969500332110),(1192,8671005645374336917646),(1193,963875885588340800),(1194,117659959001207),(1195,1040432131183337622),(1196,9150593984536427307062),(1197,9150593972441799458873),(1198,1117015867252465760),(1200,563016481593065532),(1201,1117010367815278650),(1202,1117010365936230430),(1203,1116992773750186014),(1204,1080977170870689822),(1205,1080977173152391232),(1206,1121528813870399654),(1207,128653062004760),(1208,102815008776282),(1209,14430003350),(1210,8855446081551400108064),(1211,123159933321309),(1213,4169401057656271274009),(1214,9150593953747551846433),(1215,1116998268691046464),(1216,1116998272918937664),(1217,1117015865104982112),(1218,963875881360449600),(1219,968388282987126926),(1220,8486466153638326837385),(1221,4612235521360111607837),(1222,7600878300365559554063),(1223,1080992564033478686),(1224,1044962120432017583),(1225,8265123235304366096417),(1226,1040432130981970062),(1227,1053955573106466846),(1228,119857371635742),(1229,1040455772025577647),(1230,927847083804196911),(1231,927847088032440384),(1232,105563586043937),(1233,15503745190),(1234,36876185511350615042121759),(1235,67078129041467),(1236,8855446079355061403737),(1237,698125016411553834),(1238,475423984568077760959764234271),(1239,4464404833902378016800),(1240,126458199466099),(1241,6899915548466227757198),(1242,72543814295617704243101838),(1243,1053965465556877359),(1244,1053965469784858720),(1245,7600567523956274872380),(1246,4612231018861204013112),(1247,4243043903368260198426),(1248,13893132430),(1249,517946946456313882),(1250,986375740105891990),(1251,1044962122311065646),(1252,873804443132616861),(1253,1085481321395208337),(1254,4501523500381562552346),(1255,102816753819802),(1256,1035941176878686272),(1257,14497112150),(1258,1116979576859156510),(1259,9150639008432972570679),(1261,563012083009683516),(1262,517946946456272922),(1263,299617156619161784526542594073),(1264,53199193063047703353057306),(1265,4353683833214512390166),(1266,1116976274834137143),(1267,9150639005139001606187),(1268,4464643554371321651225),(1269,64878904459323),(1270,8892357580805304344770),(1271,463901001343385614),(1272,8634112167672546246718),(1273,4169256924873861881881),(1274,1058466322848465038),(1275,126458467934310),(1276,544971292731113504),(1277,581890458266250487958012887072),(1279,4169459615996366561327),(1280,34760712756848120325087279),(1281,14429806742),(1282,7084369466306188484638),(1283,1116999922856960055),(1284,4538191808547680157723),(1285,463901001410535438),(1286,4353683833214512390169),(1287,1017928977057505394),(1288,102815948431406),(1289,96218677321870),(1290,9150512907648506642489),(1291,71032804604059206840533146),(1292,14698438810),(1293,72543814183016161840848928),(1294,1058442131310518414),(1295,113810124955694),(1296,1049405241550372920),(1297,1080943079768596527),(1298,9150548930943941197886),(1299,1080992565644091446),(1300,1013428127551529110),(1301,563012083009585200),(1302,1040449725315760270),(1303,1013423729169129617),(1304,121502545149984),(1306,4390617853758443618327),(1307,8412701704137785655410),(1308,1085485721589465289),(1309,118211594494102),(1310,8412728726839155589314),(1311,120410617782426),(1312,1067421839351775324),(1313,8412728729038447247554),(1315,1013431422864801934),(1316,563014832191529022),(1317,9150666051477120147631),(1318,100615582834774),(1319,571997215002192502084613578894),(1320,4612231017210728374301),(1321,549504032906395695),(1322,113812541137055),(1323,1085491219147604166),(1324,936862535235395729),(1325,563014831788507183),(1327,83566574952471),(1328,842273747041992818),(1329,95662813470735),(1330,1013423728632406161),(1331,9150449853955188408377),(1333,128656685883470),(1334,986407080079573106),(1335,123617277192009961460531234),(1336,549505682375368766),(1337,304567404733485990960005644319),(1338,1058466322915647686),(1339,1013430326775750810),(1340,4538335941879778246681),(1341,8855419042361449373723),(1342,102815008776220),(1343,1117016966630621298),(1344,4612194984014522097711),(1346,1053947878404218944),(1347,4612167953620597465117),(1348,3579078210303484485654),(1349,8375384821547146109007),(1350,481939042305957930),(1351,549502383840256055),(1352,4353823459647710224415),(1353,4353724365611158724633),(1354,515043509127709532471063355532),(1355,1040449725517127830),(1356,563003285842886688),(1357,977343248056573984),(1358,534850549165912247018506551433),(1359,747675611052908593),(1360,211686776753012750),(1361,932332544308986001),(1362,981849597671227454),(1363,7896026206651471315096),(1364,3579078211952684802070),(1365,1117019165250486383),(1366,7748542340897749033075),(1367,508960090113040416),(1368,8855473078960579854398),(1369,1085494518957400233),(1370,4169450602749730758703),(1371,945838393240854617),(1372,981847948068053054),(1373,64683139718089551261589536),(1375,549502383840485438),(1376,4612235521360850067547),(1377,864758206584176687),(1378,9150553441145336553558),(1379,864758206584201263),(1380,986394433817034909),(1381,8634004073580612993071),(1383,1080992565912526906),(1384,128657893843040),(1385,549505682576826430),(1386,8855473096552765898814),(1387,1080990362393010288),(1388,1008926175781675104),(1389,132506252238926),(1390,8523413677836462268531),(1391,1121520564311597170),(1392,100063813263414),(1393,355810211233259542),(1394,7895909108658951888924),(1395,614085967264501865862003212471),(1396,13960241230),(1397,74962071826278524797993074),(1398,2535573576584910411577313244479519),(1399,136352462463135),(1401,123157785567328),(1402,68917073739274662092333259),(1403,896278454763905098),(1404,1040450275608486038),(1405,292764215570333721),(1406,3578947591070816616470),(1407,4501442453732627988506),(1408,66196141946244982651985978),(1409,986395533462945950),(1410,117651435413527),(1411,12953305151),(1412,1294399),(1413,3210026233039958564878),(1414,1080993118353596618),(1415,8043600154838469697559),(1416,9150422813657874776121),(1417,7084387473003217420304),(1418,9150566928848098377817),(1419,4612194984014522212400),(1421,8043708259925788049435),(1422,8486367044206531452959),(1423,614074480144479855103802032160),(1424,481935193277063238),(1425,69521499751073184987594848),(1426,119859653337152),(1427,8486484158691322740766),(1428,117570471193471488694116358),(1429,698105774689484831),(1430,544757697290793403921059741836),(1431,2914833287466285522969),(1432,1000292126102584685182753374280),(1433,972895731106177177),(1434,9150449851754554531870),(1435,9150666030035837517881),(1436,1035930181091385402),(1437,68916704736828746720600217),(1438,1017933926738862194),(1439,1058472919582482546),(1440,4611978784842451247129),(1441,4422040708513909840415085771882527),(1442,309521886523473348041890078779),(1443,981886981267898430),(1444,539798077787411095000730517536),(1445,127008761258150),(1446,1080990368768385136),(1447,8855301933380122583070),(1448,842273197286178931),(1449,4169459609948985540622),(1450,981897974974750798),(1451,1035945572509343772),(1452,510086307918688286936800813088),(1453,8412710713539151020189),(1454,8302030246898272804978),(1455,1121523315976560841),(1456,1058466323519676623),(1457,6936818044912748806259),(1458,87971601760283),(1459,8855364983772758269967),(1460,554655170651310261786093281305),(1461,8412701700842472407194),(1462,977349845126438944),(1463,8486322025807343845518),(1464,5030631863654675029521305969221664),(1465,932347937874485393),(1466,1044962122311327951),(1467,1040445877025063113),(1468,1058470170803519662),(1469,66498484090637877469454481),(1470,3357699267022003896351),(1471,594281948617997513364647714864),(1472,103916332564659),(1473,4612231018861204144216),(1474,119861331779699),(1475,644071375254183978),(1476,981890284366291008),(1477,1080990367291924544),(1478,8670811983991746445390),(1479,972895731106570441),(1480,131956831387759),(1481,4353949547791886106646),(1482,824246703410585742),(1483,102266796204086),(1484,932333094467453073),(1485,1117024664621359281),(1486,1117016964818419826),(1487,95665095450673),(1488,1053955574717079606),(1489,1117006520397512823),(1490,12483256421),(1491,2474726347773807794837030472777742),(1492,1116992773347090489),(1493,64987511112390551941013536),(1494,1058448728716075162),(1495,1058472919582457970),(1496,8855365002463449587776),(1497,8486367051903113371681),(1498,13087752315),(1499,131954415976571),(1500,123615100291544634567647238),(1501,4612230989720588820512),(1502,117269494144196338226946082),(1503,122407096840658888262115334),(1504,8412728729037172129949),(1505,122105197422654854925770786),(1506,102816485294234),(1507,123707272855606),(1508,1499200),(1509,1085463728873414798),(1510,1058449279075868826),(1511,4611978784841914384401),(1512,8855495628299160641650),(1513,68917073748282960992985282),(1514,1085463728604979342),(1515,1013412731167154318),(1516,8855274878243026100282),(1517,8634058125027915120782),(1518,869297544567799922),(1519,1523835),(1520,4501537039220809932831),(1521,71032952232058840738758770),(1522,1080930438875078768),(1523,1523775),(1525,8634062632476034154611),(1526,539798077934701286174904016910),(1527,120410953236594),(1528,67707852753721205614714937),(1529,16643956851),(1530,864795044317896860),(1531,391843406231584782),(1532,8043645190834743615543),(1533,846779546565165170),(1534,8043645194136902647841),(1535,1017928976990388338),(1536,8043618185727237677083),(1537,4612194978517702271008),(1538,16644595826),(1539,1017933376915914866),(1540,4612194960923368357905),(1541,14429905055),(1542,1040432681274695830),(1543,100615985487958),(1544,8855148809891133005857),(1545,4169256924873861890073),(1546,13020553358),(1547,9150593972439249518625),(1548,13892968607),(1549,15772180650),(1550,1040455772025569454),(1551,129205704024239),(1552,15168348274),(1553,67706561224883587581739034),(1554,136353804116083),(1555,8486434619096563007647),(1556,8338914727845095194738),(1557,986406528377864306),(1558,12483256435),(1559,1040449725315596462),(1560,1040455773166624934),(1561,1040450275608436886),(1562,4169459592354651783182),(1563,113811937116283),(1564,71032804604064704868483266),(1565,129207784546474),(1566,927828394320977935),(1567,12886302784),(1568,544992736429408312),(1569,65893541281724880130670624),(1570,517963990832963606),(1571,113809185431582),(1572,1058452577610752154),(1573,8855274911783164182555),(1574,981902378725728346),(1575,7600923336362504347663),(1576,986391134678106271),(1577,16644587634),(1578,106664440488106),(1579,13020561583),(1580,810744701695393960),(1581,8855301933380123099169),(1582,68917073748281861346967709),(1583,309521584070639497802768932919),(1584,7859263322892843270280),(1585,1121524412870746278),(1586,8855473050373008637999),(1587,117570471175457090184601610),(1588,4612194984015260295197),(1589,12886196287),(1590,14429708342),(1591,8043744285425212391538),(1592,8855148803294063091727),(1593,4612194984015663161404),(1594,8486344547104082747565),(1595,132504036835392),(1596,9150296712871999447073),(1597,107214665932886),(1598,4612167956919938048026),(1599,1058473471284396146),(1600,549502383840616510),(1601,14630740083),(1602,1053944579802652841),(1603,127008760971335),(1604,121510666354899),(1605,842269349196808334),(1606,508963937866752047),(1607,1008913531800895521),(1608,106115355115578),(1611,1053962723422486682),(1612,878307490923741217),(1613,1728679),(1614,1049400840953536559),(1615,1581152),(1616,7969961829223346978968),(1617,106115288473719),(1618,8412728724089973784721),(1619,1008906383766847551),(1620,648586519216644111),(1621,119856968982552),(1622,118209916428351),(1623,15772237994),(1624,1007731),(1625,1499259),(1626,8670987648019868377263),(1627,12885418039),(1628,1058470170803527855),(1629,8855491093359089336382),(1630,508963937866612783),(1631,1080983769819603056),(1632,85766269313055),(1633,1085496716705767622),(1635,6752224486338085789729),(1636,1040455772025569327),(1637,1058466322915647630),(1638,1013423729169260689),(1639,102265185591326),(1640,15704481907),(1641,2474753587291223978450729214271520),(1643,13960339651),(1644,136355146326136),(1645,1053968769527701568),(1646,1085494518957351078),(1647,8633940996796946661425),(1648,16174211127),(1649,9187564043223227007144),(1650,4501419935184466886730),(1651,563003285842821152),(1652,4058576456583313965070),(1653,508942495779250208),(1654,436899747497443360),(1655,98968060395688),(1656,1008892086759727135),(1657,8670983144970063831185),(1658,8523391177432659148914),(1659,37783322480813119646203927),(1660,62871780463769990797197343),(1661,14497276099),(1662,74960263689502904633737248),(1663,123155771564063),(1664,1035946125620854867),(1665,79171347030047),(1666,98967590600871),(1668,132506587676791),(1669,123154966257695),(1670,15436013623),(1671,515045623493308057539496787994),(1672,4243260077799910072367),(1673,9150666051479267508390),(1674,127008023109798),(1675,1058452577610760367),(1676,131957167513787),(1677,1080969467644993568),(1678,4612194978516896579613),(1679,4612194984015327404061),(1680,6899906535768945041562),(1681,4501523530068645044271),(1682,614066016520066948023932354590),(1684,105560699969583),(1685,15705358447),(1686,105559626096657),(1687,123158188392481),(1688,127007955992742),(1689,74962256293718161173700783),(1690,792729752356110414),(1691,1117015867520909405),(1692,70729761348274726951084119),(1693,8486430115490425069607),(1694,549472143847800858),(1695,128658296397871),(1696,1080992563630825496),(1697,517946396499173398),(1699,100067236380735),(1700,3948017612972643278879),(1702,128655343706227),(1704,517946396499173414),(1709,4612194984015327404091),(1712,806213056735731741),(1713,127008023109826),(1717,8486213926217247629345),(1722,1085463728873529489),(1723,4169428079254035374094),(1727,644064778452729887),(1728,122408351372412926619615298),(1731,128655344099469),(1732,1085468127255675049),(1734,123315045737123898500644930),(1735,1040438178900009135),(1737,914281307998478367),(1738,8670956117324985655441),(1739,70730683775565250262589585),(1740,13020618809),(1741,788217906391629969),(1743,914292853273387022),(1744,562985691509096480),(1745,995364245313847356),(1748,4612230989720387510304),(1749,4464630033127280664598),(1754,4612194960923368480800),(1755,37783101309053013278023727),(1759,4612231017210392879163),(1762,995357646566055968),(1765,3357663238224448061471),(1768,131955220668463),(1771,15705260155),(1772,8043645160598039691296),(1777,8043600124601765904416),(1790,6715173337014974275610),(1792,644062579161038879),(1794,126457662529583),(1796,1002758937318736161087940681743),(1798,126458199982199),(1801,842269349196734606),(1804,824254950418817166),(1806,72542264296171569928200206),(1808,12885418031),(1810,981863890114289680),(1816,515045322516465976012992290956),(1817,118208171532312),(1819,65893541006984408381775886),(1820,8043744286519219970071),(1821,15571148995),(1822,436884901741330463),(1823,37783470180869797893832736),(1824,33550089850289508216733711),(1825,33551270455421024510140431),(1826,4612231007314721300512),(1827,20771215915288153484462613428554760226),(1829,72845418363038630533013646),(1832,66196547657538609962229900),(1833,869295894763380881),(1834,127006680727726),(1835,131957099815024),(1838,131956026073200),(1839,72544183180912846174797884),(1840,9150512902143969075257),(1842,292766964349526048),(1843,1117019162029252638),(1846,864793391291850816),(1847,98967926169768),(1848,819742001586921502),(1849,126456051982451),(1850,6862891410292029530143),(1851,100615985487896),(1854,1053955574985613390),(1855,16643973175),(1856,1117012566570098778),(1859,15704998011),(1860,12483256427),(1861,1053944579600900150),(1862,8855491099955487432747),(1864,136351656673399),(1865,128653464657950),(1868,7600896314764337471503),(1869,1053968764628787306),(1878,128658296504431),(1879,1116994974384054330),(1881,1035947775424913498),(1882,16107036719),(1887,1117024661198004336),(1888,1035927980054863896),(1889,711654513232846881),(1890,9150666051479267893455),(1891,9150512885652569923662),(1894,1035951073422860384),(1895,126457662636143),(1896,16107036775),(1898,927827291655610446),(1899,1053968769125048378),(1900,963853891463290969),(1901,106114751537264),(1903,126458199507063),(1904,1117012568717582426),(1906,1053968767111782428),(1907,1053968771272532058),(1908,1117024663345487984),(1912,106113476198430),(1913,1053944575707963435),(1915,8043428996612623147089),(1916,8670987648569691291822),(1917,8486484127351483146333),(1919,72543592520305420429623328),(1921,680086977596620831),(1925,1080990369439408224),(1926,9150666047630171045977),(1927,1053965470590263392)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577932 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x181c49182f50d25 0x30640aa80510c12 0x86010875d010e 0x1024226847306f5) (w 0x21e0108b8e80a3 0xab2139c4170161 0x178420a4377985a 0x1eda1dfc6170c36)) (q (w 0x1ffc67643ef9bc6 0x102445b44159086 0x11062048a3c8833 0xdea221c409119d) (w 0x1024575437b8812 0x118e204847a889b 0x2d6a23dc409112d 0x102459d44858812))) (q (q (w 0x140e20488d289cf 0x24e22a7c40916d5 0x102465245618812 0x22662048934912f) (w 0x28da44ec40913d9 0x102434648b78812 0x1fd620487f48d1b 0x2bd2467c409142d)) (q (w 0x102407448d38812 0x24d62048a4281d3 0x2f0249cc40918b9 0x10241fb493f8812) (w 0x235e20488d687ef 0x293a45dc4091175 0x102449d49418812 0xdfe204837e9277)))) (q (q (q (w 0x30e21c0c4090701 0x1024266495f8812 0x13fe20484fe899b 0x422f8c4090be1) (w 0x10245e940118812 0x25e61258b9c8813 0x276678789a70fa5 0x216a4f6c46309dd)) (q (w 0x2d843fa49fd8046 0x1fd61c784ef06b6 0x3be250bc8ff1201 0x11dc2774a338a26) (w 0x28f62d68440946f 0x290e2898bd11851 0x11ee277847b126d 0xdea522c1771a29))) (q (q (w 0x293e1ad84ef08de 0x18d460f8a0f1839 0x297619c83370666 0x64c2b1833d029d) (w 0x197c33185cf116a 0x173c199813a8b9f 0xbc05c80e08b9f 0x2a540e38226916b)) (q (w 0xd0c0e78159044f 0xcfc331813f003e 0x5840b28a9494d3 0x4fc3318a69165a) (w 0x7c1a48343039e 0x29a6149879482cb 0x2cba541c8970a11 0x199c3fc4a95820a))))) (q (q (q (q (w 0x31606284ae957b 0x298a55bcab7155d 0x8c3b5851b182a 0x322c5e2889e94c7) (w 0x6aa0c6c1af031a 0x40c39f41ab82be 0x40e36286f90da6 0x1b163a088650df5)) (q (w 0x200c3f181210da9 0xd6c361892290cb 0x2af442b46c3869a 0x2af63ab8107020a) (w 0x25cc4a2837f1865 0x2b342068454959b 0x30ea566c97306fe 0x280e2898acd1406))) (q (q (w 0x2142566c06b0a05 0x11e420c88a9115e 0x248c57c835b08b6 0x1ac036807b0e16) (w 0x390407187c1101a 0x2cdc0e782ad0f42 0x37a457cc65061a 0x2bae19480e31c12)) (q (w 0x311224bc4971061 0x45c3d34af180f6 0x329c34d875d060e 0x4c409a81270d9a) (w 0x1bc39c87a31a8e 0x3b458341178cca 0x2b9208bc163022e 0x58e27982531a3a)))) (q (q (q (w 0x94e37289a91159 0x24c412981631575 0x4c407c866509e6 0x78c0938135025a) (w 0x45c584806f17ce 0x32dc6368c6a822f 0x45c04f4127822e 0x1d62096c64d013f)) (q (w 0x30c5f5413181da 0x45c63584f30756 0x101c400413597ce 0x1dfc3f38c970be6) (w 0x202460f822b0476 0x9dc13a83370ffa 0x4b427983ab1186 0x45c5f3809f024e))) (q (q (w 0x1dfc29a8a0e824f 0x194c64d8c0f0d26 0x45c63584f30cae 0x27c5d6851502d6) (w 0x4b4093826f17ce 0x101c356880a82c7 0x303c4618cb5141e 0x30c4b881551936)) (q (w 0x13cc1d581630156 0x31ac0938be7013e 0x157c3494163822e 0x4b43c48c0f1cee) (w 0x45c635812700d6 0x49e0b18be7014a 0x1ac0aa817512e1 0x49c65684f30ca6)))))) (q (q (q (q (q (w 0x45c6358be70186 0x2f9c1d58d38825b 0x32d4279811718d6 0x2f9c06183ab0a2e) (w 0x13cc295811718d6 0x58c11d827882c7 0x1d645f38117025a 0x1a4a096c1171c42)) (q (w 0x13cc1d58155086a 0x45c6358127195a 0x32b4491812d013e 0x4b6093811718d6) (w 0x1dca0b1c1c117cd 0xcdc2868c97151a 0xeac0a8877f0d26 0x2240d1812d09e6))) (q (q (w 0x31ac0938cad1c42 0x2f9c0d781a9022e 0x273c5f3408982c6 0x2244d9812d024e) (w 0x22604f812717ce 0x32b450c8c490269 0x298408b8c6b024e 0x27c0968be70112)) (q (w 0x1dcc03489248113 0xc0463540698112 0x1a41368269022e 0x1d640968be7024e) (w 0x32dc3ae81171c42 0x22628e8069822e 0x24ac04fc0690559 0x49e181809e822f)))) (q (q (q (w 0x187a096c609134d 0x1a45d3413580d2 0x5d6034826282c7 0x28b20f1c45b1441) (w 0x199c3f9422b97b6 0x11fc762425390a2 0x85c3f9426389de 0x9b62d1809e84d3)) (q (w 0x1d44608810104a5 0x1a455f42538e5e 0x9e60348ad484eb 0x3872156c0691975) (w 0x380449d430196ce 0x10d6475809e860f 0x13ce3d085cf0f3d 0x3be095803901dd))) (q (q (w 0x27a092c1251b35 0x1a44ef450d95ae 0x14d623c84548a3b 0x14a2afc069135d) (w 0xfc453280550022 0x224c2e783c08023 0x187e5a087da8be7 0x2ae2297c0690a5d)) (q (w 0x31c4070465380d2 0x195e03487510eb2 0x5d2356c0691561 0x180c3ed86cd845e) (w 0x1e8e29787c08e73 0x77206fc06901bd 0x1a40ef41dd80d2 0xc66034831883bf))))) (q (q (q (q (w 0x38a18bc069062d 0x1a407040e380d2 0x39603480e481c3 0xc52132c06904c9) (w 0x1a4130431580d2 0x99e034826684c3 0x141a27cc06909f1 0x1a4360450780d2)) (q (w 0x1e9e0348afc8d83 0x19c238ac0690e29 0xca433946718652 0xcee194833a8ce7) (w 0x19aa343c3290d0d 0xca4000466b8652 0x14ee034853a8003 0x2eea3f3c329177d))) (q (q (w 0xca45dc48ad80d2 0x1536194854c9257 0x8c22d8c0690b61 0xca46c042318652) (w 0x26ce1948d8c935f 0x319a2f1c3290bc5 0xca459449cf8652 0x1c4e034871293bf)) (q (w 0x1d92510c0691551 0x1a4569476580d2 0x16be03485ae94cb 0x21ea097c069025d) (w 0x1a4538487b80d2 0x119e194846694e3 0x2fb2006c3290019 0x1a45244a8d80d2)))) (q (q (q (w 0x1a76194869c9493 0x296a4fdc06913f5 0x1a43ce4a5b80d2 0x2aa60348aec8f3b) (w 0x9aa4f8c06913e1 0xca41ea426b80d2 0x179e03485e687ab 0x294a45cc0691171)) (q (w 0x1a40ec4a5380d2 0x2ac60348e3e83b3 0x4a552c0691549 0x1a417d40138652) (w 0x231e03488c685f7 0x22fa0cfc069033d 0xca472348bf80d2 0xca619486949573))) (q (q (w 0xae234ac0690f31 0x1a41ca42b980d2 0xc7e034831e872b 0x3202172c06905c9) (w 0x1a4487479980d2 0x1176034845c921f 0x20ba1bbc06906ed 0x1a4126482f80d2)) (q (w 0x28960348a24849b 0x10ba0ccc0690331 0x1a4688442f80d2 0x22d603488b49577) (w 0x319255fc069168d 0x1a47204ad380d2 0x22be03488ae95ab 0x1d62034c06915d5))))))) (q (q (q (q (q (q (w 0x16043564ae595c6 0x2bae1e0809e8d5b 0x27a576c06b01bd 0x11fc0424af589e6) (w 0x224c5e883c095f3 0x2be06e80ae95fb 0x162a3c7c5970f1d 0x42c3b247dd8fba)) (q (w 0x9ce1398c888ecb 0x14c2038c5fb00e1 0x17e428e45318bfe 0xb962fd82e48a3b) (w 0x19f2583c5f7013d 0x30941df467d80de 0x2c26686890e877f 0x2a5a58cc59d013d))) (q (q (w 0x27a594c4ef170a 0x198c47c4b2d8c0a 0x2d0669f809e9677 0x1eaa5a3c4fb013d) (w 0x3182276c7c109da 0x10862108427153a 0x2e4a54ec593013d 0x37c4c74b5b80f6)) (q (w 0x1ec5134b61813e 0x2d8404f8b6b931e 0x27a5b0c9230c02 0x334404f4b858c52) (w 0x2e4e739809e971f 0x1d725d3ce87013d 0x333c04f4bb9905e 0x1f0443787a89777)))) (q (q (q (w 0x5542b4486f8f7e 0x2efe5ef809e8ad3 0x12b25e0c06b01c5 0x3b3c3cc4bc58822) (w 0x320c3cc4bd390ee 0x14b629681dc97b7 0x2ac0704be7997a 0x2fae13d831497d3)) (q (w 0x15545f6c6870d5d 0x303e05587a68aab 0x27a608c5971109 0x8c0704c339d9e) (w 0x30ee474809e9873 0x1d62483cb4f120d 0x168404f47978f2e 0x31962b6809e98bb))) (q (q (w 0x99a633c88f013d 0x140c4914c6b80d6 0x29ec39c86b500d6 0x12dc2e48afe8e73) (w 0xcec2e382330172 0x19e433d868f0cd6 0x16420f80610cee 0x24c048836f000a)) (q (w 0x186c1328243020e 0x11b40368a0d0cda 0x1661c78568800b 0x1b92030cc190dad) (w 0x84403085970cca 0x18608e808d09e2 0x1994406813d06c1 0xdc0f68c3f0b2e))))) (q (q (q (q (w 0x9a2046c061023e 0x47c2cb808d0436 0x85c69a408d80c2 0x1840468763006e) (w 0x186083851b023e 0x1664046c6650d31 0x1d8c03080918eb2 0x30640484061823e)) (q (w 0xcf419984428123 0x16943b5409382aa 0x1a62108c759023b 0x1994119c76b0b2e) (w 0x146a048c0910487 0xa048c0911a06 0x492134c0911a5a 0x1f2c2f889cd0156))) (q (q (w 0x5dc19b87af0aae 0x305444f81a3035e 0x28741098d7517aa 0x1dac2d28759006e) (w 0x1d8c08c86490d36 0x144c5ff411984d2 0x46608c82328427 0x46460c8eb50eb1)) (q (w 0x1dbc21f8c528677 0x5743b9815919c6 0xd6c49189a11c96 0xfcc52c8ccb069a) (w 0x46401c89c10676 0x466278826901f2 0x1cf219dc4a70ea1 0x1fe21b0c7c9021a)))) (q (q (q (w 0x30721b7c757021a 0x3ac0a8441f835e 0x1ec07b8740887f 0x5ac13389ab00d6) (w 0x54411786030346 0x3dc199854481ef 0x10fc0a8880f02aa 0x268a07bc7610eba)) (q (w 0x9640a880f703ce 0x110e5bc81b681ef 0x15140b58c6b12e5 0x8bc22180f71246) (w 0xcd419981550c06 0x110a07bc1510ec2 0x55407b87af1336 0x3de0a883350666))) (q (q (w 0x266c0db8b3f0361 0xccc0aa80f7087e 0x203207bc151066a 0x1c4c63d41b195b6) (w 0x554199899b0eb2 0x29343628aa0836f 0x28b454b802300d6 0x1d640378335066e)) (q (w 0x77a21fc3331336 0x10fc31789a302d6 0x266c126443f9246 0x77a236c1550666) (w 0x11b421f41df8c5e 0x1dfc2ae81b70a36 0x3dc0e081a3035a 0x544199899b0eb2)))))) (q (q (q (q (q (w 0x16e431041ad82aa 0x15c419b892308a2 0x266c0d98e3b066a 0x6b40a881550666) (w 0x10fe2dc8e3a836f 0x18c421f88b90d31 0x22fc3b5443f8c02 0x249453a862708a3)) (q (w 0x10fc40085830b76 0x70419f81b70c02 0x38ec19a85710eb2 0xccc4cd81b301ee) (w 0x6b60d6815102aa 0x15140d481931a09 0x64e1998c1d1c76 0xd40d4c3d705f5))) (q (q (w 0x164c2ce81b08367 0x197c33185628363 0xcf40c98e3b02c2 0x28644a480c109b6) (w 0x6b419f834102aa 0x17720dbc15101ee 0x180c38a42fb8472 0x79c4e0876b05f6)) (q (w 0x64c60e85450efe 0xccc19b8155083e 0x6b43ae80f702a2 0x36aa07bc1b70ee6) (w 0x11e4042419380f6 0xbee4b981b799f6 0x27a20fc4f91249 0xcd419b862f155a)))) (q (q (q (w 0x27bc2ff87590b46 0x8c1e7443f8eb2 0x1d7421f89ef08db 0x3dc34983330346) (w 0x54419a84430eb2 0x189c45f443f82aa 0x17fc26dc925094f 0x17fc21f84bd0ed6)) (q (w 0x3dc34987590b46 0x5b42d181de887f 0x77e1d587590eba 0x13e63b981351249) (w 0xcdc0d181df1156 0x7043ae86070b46 0x5540a883350886 0x1d6407b8693087e))) (q (q (w 0x68c5c389c083bf 0xcd422181c10eba 0x3dc349843f02aa 0x5440ef87fb0eb2) (w 0x274c30e88108383 0xcdc30285f90bae 0x10fe5da809e83bf 0x3dc349815503be)) (q (w 0x23f404f444382a2 0x110c60f81df0a8b 0x54407b869302aa 0x16f457444438382) (w 0x54419a81550ae2 0x3dc2218d2b0392 0x20045f484b08887 0x8c01d826911da))))) (q (q (q (q (w 0x295c3b08931079e 0xcdc69581c9035e 0x146c07b83350666 0x7040a887fb14aa) (w 0x110c2ff841e8ac7 0x110e2b180f70d26 0x110a2b1c5a117b5 0x160e07b869318ba)) (q (w 0x17e4491890b1021 0x1a4c19b833d0c0a 0x16ee28887608b73 0x27a2decb2d1245) (w 0x16e404f45c79c1a 0x175e303809e8b93 0x77e0aa85ff03bd 0x7040a88c1f11f9))) (q (q (w 0x1a4c2d081df013e 0x186e0a880f70886 0x2862310c1df0d25 0x18842c14325864a) (w 0x186c5da815101ee 0x53c61840f782a2 0xce42a1895e8b07 0x21122a1cec509de)) (q (w 0x3bea30dc8170b2e 0x19b65aa8ecf0b42 0x186c25c8c1116a9 0xf761ee8c0c8cef) (w 0x19e63f28a150631 0x185a33dc22f122d 0x27a0d3c319034e 0x2f6c40f468f9102)))) (q (q (q (w 0x1c5632687588e27 0x1f222dbc1fb0b6d 0xca23b7c7e90176 0xee400583670cd6) (w 0x22d405a8495076e 0xd9e35e809e8017 0x1cf21dbc0651289 0x18404f44959cea)) (q (w 0x2b22407c75d1cfe 0x203c667899911fe 0x1bc08387411d86 0x249425c8772820f) (w 0x203e037880e916b 0x1a6c03789c91855 0x2724392490b980a 0x24944968c050c56))) (q (q (w 0x41c089890b101e 0x44e1358788820f 0x184037875d1962 0x5b41324061820e) (w 0x1863308060820f 0x1902392c60306ed 0x2aec3ae45df8bbe 0x1664135480f80de)) (q (w 0x245e45c87589217 0x176a030c0610de1 0x2a92125c2550496 0x24c212ac75d0c06) (w 0x141c3f0406180c2 0x374404f49ab8fbe 0x27be50c88fe9393 0xcfc219865113a5)))))))) (q (q (q (q (q (q (q (w 0x1863338060867f 0x202a506cdd7013d 0x5b42bc8c050a62 0x16642a088090a92) (w 0x2e6c406875902f2 0xbbc1938225042e 0xccc19c806f02d2 0x11fc40880f7066a)) (q (w 0x10cc4e980971ca6 0x2ec4ee409792e6 0x2c0c075822f1002 0x50410282d10f96) (w 0x1bc3a080970442 0x1d740308159012f 0x1e320a0c0f900de 0xc9c06c82a3003a))) (q (q (w 0xbbc178878c82d3 0x5b4065816882db 0x5a607c80610282 0x5a43b984b91261) (w 0x1eea0b4c4b30cce 0x26402b83f70a7e 0x28202bc0db00ca 0x124066841908ba)) (q (w 0x30a46168057003e 0x56c0aa8ca31a0a 0xc9c15182a900de 0x1d64407808c8093) (w 0x1e546828c2903d2 0xa8c03781550ec2 0x25c024815b00c2 0x12cc0a0806f0eba)))) (q (q (q (w 0x18407c832702d2 0x1540f580448093 0x251422b837106aa 0x26404a87951a0a) (w 0x7c00e8065013a 0xa8c02480d91192 0x1d740308097064e 0x12cc0a080f900de)) (q (w 0x8bc46a8788803b 0x12b2022c4030cc2 0x1d8461480450856 0x74168816d02aa) (w 0x1bc3ae84b302d2 0x25843c4401d8282 0x5b40aa8c290cc2 0x740a0806f05a2))) (q (q (w 0x1dfc77c8450808b 0x1d643b0815511ce 0x30a46168c590f1a 0x50403781551946) (w 0x3e402283270546 0x18404b815b00c2 0x11607c806f0eba 0x1a646518c59122d)) (q (w 0xa8c332815b125a 0x1d740308097064e 0x1140a080f900de 0x2ec15386aa8093) (w 0x1dcc5c0816d0ec2 0x11402482d10a36 0x504037875d003a 0x33bc09c8b9c803b))))) (q (q (q (q (w 0xa8c0ad81550f2a 0x742c7866105d2 0x1bc3ae8061012e 0x242a00ec14101f2) (w 0x1dcc3c4878d0c56 0x874037875d1db6 0x33bc56482170eb2 0x1bc3ae809702ba)) (q (w 0x7410e814101f2 0x30a2022c0610cc2 0x1d84037875d1576 0x10f42ee404982aa) (w 0x33bc0aa878d0972 0x24c40248773101e 0x5743b08edb0a36 0x1843338097008a))) (q (q (w 0x50407c806f0eba 0x7410b8759043a 0x146c0808930803b 0x76333801d0d36) (w 0x1d72022c59913d5 0x15e03780498226 0x146281805109dd 0x2292032cd0b0e81)) (q (w 0x1d3200ec667003a 0x1d7204ac7510f3a 0xd644a2409784d6 0x1bac08587568133) (w 0x23fc2fa409d90ae 0x25cc33080a182aa 0x336030801d00fe 0x1fc066897302b9)))) (q (q (q (w 0x2c22066c061003a 0x5540a7813d1a26 0x19843328cb102b2 0x1bc3ae807f12e6) (w 0x76030801d019a 0x1861e283c30751 0x27a066ce250db9 0x128c07840d99a1a)) (q (w 0x1b4c087871c81b7 0x24543ac40e781ce 0x7c12b82228203 0x4e65d9884c821f) (w 0x88a0a0c3610fa5 0x654737416980ce 0x27a0b6c1ef03e2 0x24cc56c417991ca))) (q (q (w 0x7a600e848e832b 0x22ea0f7c36f10ad 0xfd41fe8325027a 0xc37884790a12) (w 0x1d8c28d8109020a 0x7a4264801d01f2 0x1d8a0f8c01d033a 0x1bc453b869b0222)) (q (w 0x7407c80f100fe 0x1d744df8c28840b 0x1d8c3b081550d36 0x81405580bf1816) (w 0x26fc3ae4205803a 0x302c3b187610d36 0x104400e80ab017e 0x38cc078421d840a)))))) (q (q (q (q (q (w 0x1d8c07c869b0222 0x19c0e54111803a 0x1fc4e241cb8992 0x874088815d0396) (w 0x7410283370816 0x11443ac411181f2 0x38cc301885301de 0x30a43ae80030de2)) (q (w 0x5546058121023e 0x44400e89310ec6 0x268449840ef83e2 0x3bc0e5c0bf0243) (w 0x3be00e81f10222 0x13ba090c01d0241 0xa643b141f188b6 0x87600e807f040b))) (q (q (w 0x18443ac860308a1 0x874605875d10a6 0x886498801d040a 0x1d62111c21d1261) (w 0x1a4c686822584da 0x88c1c08c1904af 0x886605875d0442 0x1d843ac85a3134d)) (q (w 0xe0460c86931a1a 0x88e10e8c0b0eba 0x13c0298197002d 0x13e00e8204802f) (w 0x34f450181a50efd 0x115c492835f05b2 0x743b1804908fe 0x214c3ac876b0b4a)))) (q (q (q (w 0x1d740b983431816 0x1d8400e87631816 0x13c07c8b650446 0xd6406c4049843a) (w 0x16944b984e7128a 0x1dac14c88530eb2 0x302c3ae801d0ec6 0x124110821d0446)) (q (w 0x7469740499262 0x10844a240498092 0x3e4273845506aa 0x1bc2027c41900fe) (w 0x1f8c36a82c70236 0x1bc20b9c01d066e 0x108c16380e781ce 0x1d8a0cbc01d09b2))) (q (q (w 0x13c1394205803a 0x81432586f1058e 0x11042848197099e 0x192c3b1404f81f2) (w 0x134428484790de2 0x39a0cbc01d01f2 0x32407840e7803a 0x39e07c80e700fe)) (q (w 0x5cc0738197009d 0x29c32f82aa809f 0x38cc23c891d0096 0x5740ac811b0de2) (w 0x7460587630006 0x3bc02780f902e6 0x574155404b8092 0x3184051800f1816))))) (q (q (q (q (w 0x7444b8b33084e 0x11e422980f90cbe 0x36c163400f80fe 0x3c2848aa30162) (w 0x3e07c807f08f2 0x24943c48dbf0ec1 0x197c25980b10ec6 0x13e00e80f90a12)) (q (w 0x8cc053cd750eb1 0x36e3b580f70b4a 0x249406d850717fd 0x20c3c4844b02aa) (w 0x59406440e788ee 0x2c44b984410a0a 0x39c47d8759003a 0x2492064c00f009e))) (q (q (w 0x3243c480db0a0e 0x5a027c04f08ee 0x3e423a84410742 0x12945234017866a) (w 0xcd400b85090276 0x3e40278039145e 0x2a7c5154017801e 0x1a641d285750efe)) (q (w 0x3dc0a7815b124a 0xf4400e876302aa 0x15d43bf404f87fa 0x1a640fd83a51456) (w 0x55407b815b124a 0x13c01b87590ec6 0x33ec1fe83d1003a 0x165c6058096806f)))) (q (q (q (w 0x11bc3288655050a 0xfd41fc8391006e 0x3bc00b83f107fa 0x2b1200bc04b0092) (w 0xde00e84330cbe 0xdc362847919f5 0x5546104037803a 0x5c01b82fb112e)) (q (w 0x5c01b8bb88093 0xde1fe80490466 0x146c00181090ec5 0x1ba42fe89a68093) (w 0x165c08486d10cbe 0xdc291866318b6 0x241a025c01d002e 0x198c025865f166a))) (q (q (w 0x96400e8017006e 0x1b8a025c01d0ec6 0x2c84027c51b0212 0xd7c20b85cf1792) (w 0x243422b8455069a 0xffc025875d0102 0x2ff429184790cc6 0x3bc00e80370206)) (q (w 0x5c0f483d1002e 0x12e2cb853a806f 0x17fc3ae80810c21 0x1e7419d40c98c0e) (w 0x78427781390192 0x1e7442840e7803a 0x13bc09c80c901ce 0xf9c1f988d70832))))))) (q (q (q (q (q (q (w 0x740f088f9191e 0x122064c037002e 0xdc00b801d07e2 0x21c51440378192) (w 0x274c064c93f010f 0x23e407e84790a12 0x7407c84330206 0x3c666081c281cf)) (q (w 0x1424043851b127e 0x5c01b801d01f2 0x3f64e58758810f 0x123a0b2c03b0eb1) (w 0x335c00e8017010e 0x17e41124087806e 0x11e400e82470272 0x19a20b9c017010e))) (q (q (w 0x5cc01d80530436 0x11cc4a2801f01f2 0xdc0738c8f08fa 0x7404384790d76) (w 0x57c1794053802e 0x248401d822702c2 0xd0c268801f118a 0x11040648508810f)) (q (w 0x1b1407d8663010e 0x3e4073805303c2 0xdc00b80ef003a 0x32663c87f680a7) (w 0x32c06a810f00cd 0x14242378441003e 0xdc0778b470162 0x3ec331889301f2)))) (q (q (q (w 0x14c0f086c50206 0x9e2033c01d002e 0x32e27d80530cc6 0x32c29985630271) (w 0x3bc00b8053003a 0x4e42fc8c5c8197 0x14c299801d048e 0x142206ac01d002e)) (q (w 0x32c05880d508f2 0x3bc07c805300ce 0x197c2474053806e 0x14e029801d002e) (w 0x2c427f80f10a35 0x3bc00e80f90a12 0x274c2778037002e 0x942033c0530866))) (q (q (w 0x1d62065c2a10576 0x19c24740d58436 0x123a073c017003a 0x5c00e80e708f2) (w 0xea40e6858c81cf 0x8cc28385cf072e 0x7c33180871242 0x110455e80c91272)) (q (w 0x40c378865f00ce 0x39c0f086c501f6 0x3bc00b803700a6 0x24b200bc01d01f2) (w 0x1b14616803797de 0x24b2029c017003a 0x14c00b80678222 0xc14316892480a7))))) (q (q (q (q (w 0x14e00b801d00a6 0x24b400e81cb116d 0x30b4029807f002e 0x19e00b8067002e) (w 0x5c21989d3006d 0x30b4247805308f2 0x5e00e801700ce 0x7a423c8cfb02b9)) (q (w 0x17d434a877e806f 0x198c09d87890d32 0x55447f89250cbe 0x7a423c843313a6) (w 0x4143b14037806e 0x7401b86f10a36 0x1a5c0848b34806f 0x46c48e86f080a7))) (q (q (w 0x1d8c07680030086 0x19e00e8017006e 0xdc00b8839001d 0x53c32f8d12801f) (w 0xcfa03fc15502b2 0x1a4c03f808784d6 0x3b43ac81fb1416 0x2f5c0118c6d0d32)) (q (w 0x743b1800f106e 0x2f12073c037002e 0x18ac658877316ba 0x20dc05e892501ce) (w 0x37443b18067001e 0xdc0768759003a 0x38ca033c663002e 0x1d8c4828b730c96)))) (q (q (q (w 0x7400b803700ce 0x1a6c007811480cf 0x743b18067106e 0x1d8a033c121001f) (w 0x12643788931023e 0x5c01b800f00ce 0x27bc628400f803a 0x27c6708698802f)) (q (w 0x302c3ae800f0cfe 0x22d45b980db0ed6 0x2f400b87730c56 0x5e49880f7124a) (w 0x1d743308e7f0f65 0x763b089251816 0x36c0e48c1905e9 0x5546058665003a))) (q (q (w 0x34341368692803b 0x306417a8256806f 0x3dc0aa875d186e 0x30b4614892c80cf) (w 0x1d9c49240e782aa 0x3c670869903f6 0x1d6404f87610eba 0x743b1806701b6)) (q (w 0x27a00ecc0b01ce 0x36c073801d047a 0x3c3ae876100ce 0x116200bc0171816) (w 0x14200ec4570ac2 0xd9424e40679afe 0x13044d9869d088a 0x26004826681b7)))))) (q (q (q (q (q (w 0x20ba073c06d0f4d 0x33443cc40ed99a2 0x3c6107875881df 0x27a07dc13510ad) (w 0x251c3f54103984a 0x4566d087568223 0x1d62090c12f0eb1 0x6343ac412f93f6)) (q (w 0x5864fd873c82bf 0x38a0b9c8b90e15 0x2f443ac418d885a 0x70e68d8758832f) (w 0x267a0e5caa90035 0x67e3278759033e 0x7361408ad501c5 0x13a20f4c16b04c9))) (q (q (w 0xa046d0420584be 0x88654c8756843b 0x2144111c2d910f5 0x89e3298922844b) (w 0x9463d88a870e31 0x6ae037820b0355 0x1a22105ccb90eb1 0x20f20b7c16f0ce2)) (q (w 0xc4400c42579166 0x97e0118be88033 0x9ce32783b501c5 0x1ec3e7818d0f99) (w 0x8061008766831b 0x3c34230859310f9 0xa6656e8910850b 0x27a151cb7d0b81)))) (q (q (q (w 0x166c43e42a78dfe 0x166c3df42a990ea 0x83e1078c748557 0x1efc3f888a30fb1) (w 0x270c3ae42bb9086 0x36a40b042c785b2 0x170404f41618e82 0xbc6567809e85df)) (q (w 0x3032179c8cd0f4d 0x4d43f042fb82da 0x22142c9887e860b 0xc9e3048a488623) (w 0x1edc4288857109e 0xd665c5809e86ab 0x1f021afc8e515d5 0xd863d887191a3a))) (q (q (w 0xd9a1b2c52f1245 0x1ec3ae43679e1e 0xdc6340842e86df 0x13a21c0c43b0939) (w 0xf7417d43919b52 0x8c54642fb82ee 0x37c03582fb0d8e 0x1f121cbc0af1792)) (q (w 0x260c4c087c70c26 0x191c4bb81e5072e 0xe5e67080dd0d76 0xe5c3ac80350bcd) (w 0xe5e55f80dd0d76 0x23b40118bd5123d 0x1f7c2f483ab02ee 0x17dc2148849048e))))) (q (q (q (q (w 0xe86641809f01ba 0x144c50181531739 0x86c0da81ea82a7 0x54c3ec839d0da2) (w 0x1f2c4b181770c9a 0x338412b80bb1802 0x3840118bd4836b 0x3abc0bb86c10da2)) (q (w 0x54c1ae43a58fa6 0x5dc326899b1696 0x12e430741538a26 0x1f1474882d91306) (w 0x3346a443a99302 0x8c0148bd50dc6 0xea40bb815301c2 0xe841d581b5074a))) (q (q (w 0x2dec20c40cd99c2 0xe141ce83e90da2 0xb440408a030fb2 0x12e43078b490162) (w 0x20ac3e587df12c6 0x95c3b780bb1802 0x38432383ab0156 0x33840668759006a)) (q (w 0x33655f83a1072e 0x248c0ca8a71048d 0x33606e80cd001e 0x1f4416c8beb0c99) (w 0x22b43b841b59096 0x33a40fb81f509c2 0x1fb45018843034a 0x13040da8759006a)))) (q (q (q (w 0x212c16c860f097e 0x1f441d58ee11d02 0x264c3f48abf1092 0x3741d080cd107a) (w 0x69629d87de819b 0x1fdc3e286c91115 0x40e0078102836b 0x332168c06b0d8d)) (q (w 0x10417d40cd8cc6 0x1b443b2806b072f 0xeb21d0c3ab01ba 0xe9632488551a6e) (w 0xbea1d4c0810d15 0x16ec1dac06b1872 0x16943ac87610176 0x1af43ff83ac8787))) (q (q (w 0xb8423481a6878b 0x12e4321861905be 0x1f7c53387e10bc2 0x14ac3e9875f0f92) (w 0x69e32786490b52 0xc646a8818106e1 0xa0c4e182d505a6 0x1e2c43587c7045e)) (q (w 0x193c32483ad0972 0x1eda1b8c0bb0b4a 0x2ec1b888570d92 0xfd625c83ac86e3) (w 0xe941b887eb0ff2 0x14ac1e181a70176 0x29a20d3c0cd0c92 0x16c32681eb1136))))))))) (q (q (q (q (q (q (q (q (w 0x39202dc21b02ee 0x1d7403d849f0766 0x50420380bb00b6 0x3c4918b3b03c2) (w 0x19241d580dd034e 0x16e06685a50eb2 0x39616c82d10a21 0x16a0d3c0bb0369)) (q (w 0x394274405b8cc6 0x1d645e48153051a 0x1f4c0c6892285a3 0x16c3e58c52831b) (w 0x1edc1fa87c686e3 0x280c49143a58c92 0x37c1d9c06b00f6 0xf121fac0bb0787))) (q (q (w 0xfd42ce86490756 0xb441b880bb074a 0xeac06685a500b6 0x3dc0f542d18cc6) (w 0x11321b8c21b02ee 0x28a1a2c3450826 0x18c4bc84890116 0x2f8c2ac8c6f0be2)) (q (w 0x1c142898589068a 0x67400780f903c2 0xb4459d83710cc6 0x16741d580dd00b6) (w 0x16e06685a50eb2 0x18e16c855f0f69 0x1a3c02dc05b0ee5 0x2db427740a39906)))) (q (q (q (w 0x17dc61288551116 0x3343738304819b 0x7c449140a38146 0x28e33180a2819b) (w 0x209c3d88da91051 0x3b1a0f8c7e50f9a 0xfec17d42d18752 0x1064036870e860b)) (q (w 0xd1642a88110f4e 0x1ec21d2c4611845 0x67c16c80e51386 0x1f943e68b1b1052) (w 0x1f2c6b1419f81ba 0x1f4c3e78a988753 0x67c3f083a90cc6 0x1d621d4c05b0146))) (q (q (w 0x222c1e2c1d101ca 0x32a407043f98fee 0x74467c83fb87e6 0xd6c05d8a450eb2) (w 0xfec3ac41d19792 0x8c0358d0f05f6 0x11844768e45188a 0x215a1fdc4070176)) (q (w 0x31dc32783c50cc6 0x320c0e8892307f6 0x193c1d483f90c9e 0x74602d80a3033e) (w 0x11cc20c889d1151 0xfee409871107f3 0x1b243f183f90df1 0xd6c3ae867b07f6))))) (q (q (q (q (w 0x37f21fcc64f09de 0x248c4d680bb058e 0x1a9c5c187f8858f 0x30c45ba816b0a8e) (w 0x116c3ae8519045e 0x69c16384ef07f2 0x67c0e883a90176 0x16e02d80a30c9e)) (q (w 0xfa051cb7d1245 0x314a0cfccd707e6 0xd6c67c41d1980a 0x16e02d81d0858f) (w 0xce4199899b033d 0xfe661c8a4e8753 0xff616c8d990629 0x2dd202dc05b0ee5))) (q (q (w 0x14ca0f1c4ef03c6 0xefa1ffc0dd0cc6 0x198c24743bf8a8e 0x1fc202dc05b01ba) (w 0x87c17c440394a6 0x87e1f9803b0436 0x1f343ef804b0fb5 0xed61da87a68827)) (q (w 0x231a20bcdd119a5 0x39444588850bee 0x220a210cdcb0eb2 0x20a2211c4290c4a) (w 0x2142213c7b10d92 0x186c04f442b918e 0x10be02d8412885b 0x108221ec91f11d9)))) (q (q (q (w 0xf1441444219906 0x16c21784211102 0x1f0436488848843 0x16c21084130176) (w 0x108420984230096 0x2ec213805b1906 0x12e02d84210826 0x12c30d8b071091)) (q (w 0x1f3a025cc8300b6 0x363a209c45b09de 0x104c2d7842184f6 0x1f4c0d285990eb2) (w 0x1f7c2fb87db0f96 0x14642b789948847 0x109e66682990076 0x81c18c87cb0841))) (q (q (w 0x16643ac84270da2 0x1f443ed8423034a 0x6960258c8300b6 0x3092211cc391369) (w 0x10be025805b0ea6 0x1d64225c1550531 0x113644186e70b32 0x2ec06e844b0cad)) (q (w 0xc1601d830488a3 0x12dc03a832d11bd 0x33b4622802d0062 0x1d4c4918f0d11da) (w 0x114418287590aba 0xeac42887810dce 0x248a182cc830176 0xcb622d846109de)))))) (q (q (q (q (q (w 0x81c36e84518b5e 0x9ec326445d8632 0x57444f445d88ba 0x117401d8a1d1c32) (w 0x5dc14c89a30a32 0xc1455285990eb2 0x12c641805b089a 0x2a92182c42f034a)) (q (w 0xc143b9442f885e 0x19442d68518860b 0x3094277835b1d8a 0x108418c444d8bee) (w 0x109c4d186eb040e 0x10bc2cc875902ee 0x11340d28699078a 0x108602d804b060a))) (q (q (w 0x109c36d8c091095 0x211404f85990eb2 0x694182844d0842 0x6960258c8300b6) (w 0x1f6c59b8d7f0e71 0x694025805b0f82 0x299c2d787d2860b 0x13bc22d86e70843)) (q (w 0x10a40258c83044e 0x1082113c305034a 0xc140d384218826 0x320c02581a50852) (w 0x33606685ae885f 0x117636786dd05ca 0x1174103c2070631 0x1b3222ec4290d72)))) (q (q (q (w 0x11ce281875d00d6 0xe9457885af0f6d 0xec35c84731246 0x108405d842f08ba) (w 0xc1411385990eb2 0x10a40258c8301ba 0xa0c0664227834a 0x211441e87b505ca)) (q (w 0x320c02d82271092 0x3360d284290096 0x1f7a0baca5f02e9 0xd6c51e41a7834e) (w 0x101c548422789de 0xf34527834d1246 0x81c36883f10076 0x1ea453388db0eb2))) (q (q (w 0x33418281a70852 0x69a182c04b034a 0x8bc0ba41a78d72 0x5d6277875d08f2) (w 0x5d449186b50eb9 0xc1405d8429034e 0x5d606681a50096 0x350a0d3c2071089)) (q (w 0x1b6c01d8a4f1c72 0xa0c46d8759034e 0x1f4442488450f6a 0x12c0d280cd02ea) (w 0x8cc552404b80b6 0x12c0078c2500b6 0x320c081804a819b 0x363c149816c82eb))))) (q (q (q (q (w 0x16643ac81770076 0x23e464781e10206 0x40e086885101ba 0x40c3ae895b1009) (w 0x320c02d80dd0282 0x12c007810d1246 0x109c0244103819a 0x1a640ba85990eb2)) (q (w 0x40c066805b01ba 0xec48b40498096 0x1b4437b81758022 0x14c6a141a58f96) (w 0xec68740538eba 0x348c3ac805307e2 0x1a6434d81a50176 0x101c024875d00f6))) (q (q (w 0x3e4641805b01ba 0x41407f81091246 0x334025800f184a 0x5d438040498206) (w 0x2004422873117fa 0x309406681030092 0x12c07c800f020a 0x126641805b01ba)) (q (w 0x12e64188c70fc9 0x142029c02300a1 0x64c49180cd9872 0x2f243d5867b0df2) (w 0x1f243b787e90fd6 0x89c05141038096 0x1eac37385930fe2 0x1f8c02581031792)))) (q (q (q (w 0x2f22025c7c90fd2 0xb2c3fc40a38092 0x3c49180a30eba 0x1fdc4bf87f30096) (w 0x16c02487e90f92 0x2114453851e8093 0x3032025c05b10a2 0x372c3ac81770f06)) (q (w 0x3afc774804b0102 0x16c42287db1046 0x27c2e28d328097 0xf02051c8bf0eb2) (w 0x28c3e086e707ea 0x1f6c40688230096 0x12402d8845197e 0x1d6407288848097))) (q (q (w 0x27c75f81039b96 0x32fc422804b0be6 0x12402d88230fb6 0x14fc2ea8ab68097) (w 0x5dc3ef8c0d12ae 0x5d40408b1e82eb 0x258c1eb84170eb2 0x191c3e687df0fa6)) (q (w 0x1d6401182fa82eb 0x6961c28dcb0772 0x280c0d3c3811245 0x144403581a510fa) (w 0x193c413885507ae 0xa4e2888174840f 0x372c3ac88ff12ad 0x248c149806b12e6))))))) (q (q (q (q (q (q (w 0xa4e0ba82070bf6 0x1740a586710d21 0x7ec01685cb0626 0x280c41082fb0eb2) (w 0x1444011800700d6 0x248c149876911da 0x9640ba82070bf6 0x52e2888eae80bb)) (q (w 0x19cc352832f1349 0x1afc1dc84b5005e 0x1dc039887d070a 0x1e1c3e2814b0766) (w 0xf5c47886470c9e 0xbe757894f1306 0x1ac22d8af708ad 0x1efc1c28aaf0a22))) (q (q (w 0x17f4288806b1406 0x253c4798eaf005e 0x34ca017c05d1306 0x2c54557405d8a26) (w 0x20444882fa8297 0x17545d5414b8296 0x1ac60689570a7e 0x105c3ac81770296)) (q (w 0x20f47708e810916 0x191c01788171092 0x3a642498846805f 0x28c472805d0eb2) (w 0x3743e587d307ae 0x165c3738597005e 0x1743ac40a3805e 0x27c2cc83c10297)))) (q (q (q (w 0xbc05187fb0522 0x2394539814a8147 0x200440b87d1085a 0x2aba051c02f0146) (w 0xecc06f867f0016 0x1f4c1eb88c711ca 0x1243ea875f0f52 0xbc2cb86e70b2e)) (q (w 0x16c024804b0146 0x5d637387cc8017 0x1ec40ba83c30781 0xbc06e800b1636) (w 0x16c024804b0146 0x157c15b80de8017 0x27c47283b302eb 0x186c3e888490f6a))) (q (q (w 0x16c01780a30016 0x5a2005c04b0092 0x11e42378441021e 0x2ac057813f0a12) (w 0xf6c36880df005f 0x2a7a051c7cb07a2 0x28c1dc8a2b0046 0x17cc02581770fc2)) (q (w 0x1f641c280b100b6 0x2b94024800b0b9e 0x175429a82ae8147 0xf744ab853f190a) (w 0x1002057c177181a 0xd343688459005e 0xee440e83d107b6 0x1ac05787591d32))))) (q (q (q (q (w 0x1f6405883850146 0x12c06e87cb12c6 0x173c472805b0be6 0xbea017c0490016) (w 0x14443ac802300d6 0xbe0178dcb11da 0x28e43d82d91051 0xbc057c7fb0f9a)) (q (w 0x16c2f9809f0096 0x12400585cf11ca 0x1844541402f8ee6 0x1c3c03584870286) (w 0x1f1421e88bd0a22 0x1d72025c8f31022 0x3abc025810f8bfa 0xbc04f8e810902))) (q (q (w 0x2c2e785f311ca 0x72005c04900b6 0x23b43d3802300d6 0x29ec774885106b6) (w 0x72c445401d8fb6 0x1b640358a031246 0x374024864f10aa 0x17ec7628922805f)) (q (w 0x12402d8513005e 0x1544646402f8016 0xb4c194866f07be 0xb4493866b05aa) (w 0x1d6439a807503f6 0x1c28182fb1246 0x1b6435b806b0046 0x193c433878710aa)))) (q (q (q (w 0x16c005801d0ec2 0x8c115400781ba 0x17ec491835b11da 0x2c3b0802f000e) (w 0x766bf8a4e800f 0x33aa017c7db1dd2 0x291423c87591622 0x222a025c96309de)) (q (w 0x1d6408887b05b2 0x1d42fd83f91245 0x1c017804b0176 0x1e3b9800b00b6) (w 0xbe0bb89a300b9 0xbc2025ccb3122e 0x2bb460640759966 0x213c14285af04f6))) (q (q (w 0x27c52285931246 0x1d405d89171966 0x12402d86990096 0x4fe003800b1966) (w 0x1c09f85cf00e9 0x27a03ac05b0092 0x1d41e281698622 0x12402d813f0b9e)) (q (w 0x211203ac0071966 0x32cc02482ef0096 0x1e02d8075000e 0x108a025c03b0455) (w 0xd143e240759746 0xb1c1e883e7053a 0x260c03a804b0eb2 0x23cc2778ba31d7e)))))) (q (q (q (q (q (w 0x144c00e8e810176 0x3abc5d184ef086e 0x12402d8e8111e6 0x37a03ac0070016) (w 0x104c21083b3092e 0x16c3d487db0fa6 0x173c03a80070016 0xfd43e0413f8092)) (q (w 0x4fc024800700b6 0x1c1fa87c48397 0x1ae2103c13f0092 0x16ba103c207000e) (w 0xf0c115c7b712b2 0x3b1410380bb0c72 0x173c289813f0396 0x1c005804900b6))) (q (q (w 0x16c178413f80ea 0x72e09f88e500ea 0x1b9a103c05b0d31 0xa4e43e82918b26) (w 0x213a033c0671751 0x116c03385af153a 0x289c373406789de 0xa44427429d8506)) (q (w 0x248c14e822b05ca 0x16c103829300ce 0x239403a80070016 0x27a033c1cb027e) (w 0x744918b7d144e 0x4fc47281cb00ce 0x1d4003800b00b6 0x248c0ba82e4803b)))) (q (q (q (w 0x144c1d9883d1d8a 0x212442287d10b9e 0x19c47282ee80cf 0x1c03a801d0f6a) (w 0x1d8c024805b0016 0x2e2e78178800f 0x5043ed89630b2e 0x374007805b0f9a)) (q (w 0x231a00ec0070092 0x173c299885112ba 0x19e086800f01ba 0x15ac3ac8a8b1a65) (w 0x21f41c2888b0afa 0x20542fd8ee91022 0x245203ac00f1246 0x1d404f413f82ee))) (q (q (w 0x7431c80670782 0x76003804900b6 0x186c4c98ee10015 0x374007805b003a) (w 0x10aa005c0070092 0x3742e78533032a 0x3c479804900b6 0x3c512401d800e)) (q (w 0x23cc00e835e80cf 0x434007805b0016 0xedc054400b800e 0xdfc2898c7f1696) (w 0x21444ae8916803b 0x3c02d85cf005e 0x32cc003810d0092 0x1d654e8704805f))))) (q (q (q (q (w 0x3c02d885112ba 0x32cc003810d01ba 0x1c8c3ac40a9805e 0x21f40088d970046) (w 0x6fc4b188110192 0x3c49180f90bf6 0x2a434c802f0212 0x16c003800b033a)) (q (w 0x292437540c981ba 0x2bd20bac1090dc6 0x1a6406481751b2e 0x16c659802f0152) (w 0xbe00580070092 0xe2c00e816b1295 0x256c04f85990eb2 0x323c0ca88f910a2))) (q (q (w 0x3e402d85cf03c2 0x43402480dd033a 0xbc3ae88f30016 0x76003800f1246) (w 0x43406e807510a1 0x1d6472800f11e6 0x19c008803b09e5 0x3e44068c5b0e16)) (q (w 0x2a608280dd033a 0x19a064c03b0021 0x1c017801d11ca 0x202c064870880cf) (w 0x19c2c984f3009e 0x7447280750152 0x16c082800b005e 0x374003819d01f2)))) (q (q (q (w 0x162c3f5400b8092 0x2c02480dd0b9e 0x1c437c401d800e 0x12654e87f0805f) (w 0x1fdc3f985fb003a 0x3c491800b1712 0x1e22003c05b000e 0x7604f800b8bee)) (q (w 0x13e1e984c10dbd 0xa1c33a846707a9 0xe843e6405b809e 0x86c0d681ea80cf) (w 0x16943ac817700ce 0x30b400e87cd0fa6 0x13dc0118c1480cf 0x5dc1cb89a300d6))) (q (q (w 0x2f3c414407581ba 0x1d642d280a98dae 0x19c616801d00ea 0x30b400e821106e2) (w 0x11a455c86de80cf 0x26bc35740758c32 0x1d445886430aa6 0x186423483190406)) (q (w 0x14ac61687e10bc2 0x1f7c3af87d50852 0x1f341ec8a670f52 0x19c2d486d10fa6) (w 0x2cc03b867080eb 0x1a8c31980188193 0x5d643387c51116 0xcc433880b70d81)))))))) (q (q (q (q (q (q (q (w 0x80c4f1807300ee 0x1bac117828303fe 0x14ac3e3878b10d6 0x19c3ae40738c66) (w 0x5d421480730a52 0x159403380750e0e 0x169c05b80c880e7 0x20a404f86c91a86)) (q (w 0x1cc3b487b1142a 0x10a42d485650a56 0x1ce03a863300ce 0x215c064cda90f6d) (w 0x22fa0bcc85502eb 0x1cc054819d8c66 0x19c214807502f2 0x1d6616831e80e7))) (q (q (w 0x185a054c9b30dbd 0x11c2d482090312 0xb8416f875f0faa 0x1d418a85a50fc2) (w 0x299c3f085e10726 0x10a43e687df0f52 0x620c4c07300ce 0x1d9c35186330aca)) (q (w 0x22fc3e2888b10ce 0x663198429104e 0xcc1d8892b0151 0x8240de86408153) (w 0x22b43b38da1030e 0x1d6c3e382d90bc2 0x35420c3c6330f72 0xb5416982090302)))) (q (q (q (w 0x1e2c14180470b52 0x1a8c4fc855f10d6 0x10a40ce81870506 0x1cc02381890032) (w 0x19c0f885a900ce 0x66033818902f2 0x209c23082d11245 0x6600c8668808f)) (q (w 0x2cc2033c2990eb1 0x1384232863b135e 0x14ac0a98759117e 0x1f842d487df0faa) (w 0x27c558846480e7 0x1cc3d48a67031a 0x248c3e789630fc2 0x1f2c00c800717de))) (q (q (w 0xad2039c7d30fbe 0x37474c81fb1b3e 0x12720bcc59707ae 0x1d6402e8a430f9e) (w 0x1cc3ed83d702f2 0x144c00387cb0fa6 0x2044629405d8032 0x5e62fd88be80e7)) (q (w 0x3844ef807901c5 0x1e601a8289177a 0x1e2c03c8a0901c1 0x5e45d2862d03b6) (w 0x1cc0a98759006a 0x30145f7892300ba 0x1ad2039c019000e 0x222c3d980e30152))))) (q (q (q (q (w 0xd3c43387870f8a 0x157c15b86b480f3 0x1184139809f172e 0x1cc1b788f300f2) (w 0x1c6028bef1246 0x322039c05d0032 0x257445f875902a6 0x1c5f78af310ae)) (q (w 0x2154401805d0032 0x144c50b401980e6 0x6600c876a80bb 0x312039c48500b1) (w 0x248c23080731462 0xe3c1f580dd0fea 0x37436580c480f3 0x215c03987d305b2))) (q (q (w 0x1e241f583a900f2 0x64003838f01ba 0x32cc563869880f3 0x112c3ac87890bee) (w 0x2ac0da407980f2 0x1ec27187330d1a 0x1f1442a87f51246 0xfac03c88110fbe)) (q (w 0x2a600c8007071e 0x1fd44918b2b1049 0xe3c3e584130f52 0xce42218578818b) (w 0x3261c783ab0fea 0x7943e38b2b0d19 0x157c3e3415385b2 0x15a4259815312c2)))) (q (q (q (w 0xe3c1f580c91246 0x640038079018a 0x201449140a98152 0x1edc4ad87f5018b) (w 0x6405487d31006 0x11ea054c079000e 0x248a064cec50672 0xe3c25980c908ca)) (q (w 0x324062415380b2 0x1f4c3db895b0ad2 0x1e4054878902a6 0x1e60038019071e) (w 0x1e4054c443175d 0x1c00c83ab071e 0x2ac06640198ec6 0x13bc1ad847d119e))) (q (q (w 0x374192813c80f3 0x1c00c80c58cc6 0x32620782128033 0x15a449a889916ed) (w 0x1ecc3fc40cd871e 0xe3c1f5807282a7 0xd5c1f683c682f3 0x61e08689308303)) (q (w 0x31400340198032 0x1d6200cc7630032 0x334400e40c59336 0xd461a401d8032) (w 0x2934384418993ce 0x9ec1478461181a 0x193c2ce86170c2a 0x178428c891b0a8e)))))) (q (q (q (q (q (w 0x6340238614831b 0x5dc2a384e90bc2 0x134c32785191236 0x13a2023c88f0eb2) (w 0x11c5d082830d46 0x7426986bd051a 0x30941bb40478032 0x25fc08b418d801e)) (q (w 0x646688047022f 0x1d7414181e2808f 0x2e0c3f0419d8bee 0x157448d8547035b) (w 0x193c3ef87d90826 0xea46cc41b58a32 0xefc48d41bd81ba 0x146406e83a90b06))) (q (q (w 0x6fc2ae887e837f 0x1e240da81bd1b42 0x6d414c87a0836b 0x20442c141b58a32) (w 0x7fc17c86e8837b 0x8220dcc1f30372 0x16a40dc866f0026 0x9fc03d878710ce)) (q (w 0xb6418b87c504fa 0x248c03d8d431116 0x1f142cf855d037a 0x6d428c87df10fa) (w 0x4e00c8047003a 0x299c0dcc9bd0fc1 0x740da864f0826 0x6fe0098019008e)))) (q (q (q (w 0x1ae20e5c8050f7d 0x11c009801d036a 0x20143e341db8032 0x67449181db1b42) (w 0x6d428c8013037e 0x4e00c8047003a 0x67643e85931105 0x72c0dfc5930d31)) (q (w 0x2b3c491819d0506 0x6d40098a271d8a 0x11c00c8519003a 0x248c6cb824c8027) (w 0x7647c8705001e 0x740c6821f0ab9 0x23e435d80f9008e 0x4c00c80dd0e0a))) (q (q (w 0x21442c982b8803b 0x91c382810d003a 0x4e00c80dd0026 0x1d8a00ec59f0571) (w 0x10ec07140138026 0x16d46078bc4808f 0x13bc2088a9700d6 0x7942618612831b)) (q (w 0x1e2438d8e870fc2 0x33f20dac0190fa6 0x22dc5e280810966 0x2e9a0e5c48d125e) (w 0x4c0da81cb12c6 0x6414687d3000e 0x4fe09f8758836b 0x72e0da85270d35))))) (q (q (q (q (w 0x1b1c3ac803501c1 0x22dc05581b503ca 0x4c00381cb00d6 0x1b1c18e875883b7) (w 0x2ac0ed882105ae 0x640e5806b116e 0x191c0098007036a 0x92c4d180a08397)) (q (w 0x76e208864d02ee 0x78e394815514fd 0x78c2428f031475 0x1dac0ffc411180a) (w 0x640e581db0eb2 0x2e9a0e5c013000e 0x92c05042078032 0x81c44787590c9a))) (q (q (w 0x104400c80dd0ef6 0x27a103c013000e 0x1d6444781ff1cfa 0x640e5820703b6) (w 0x2f820e5c013000e 0x248c2fd80191d0e 0x19320edc7890396 0x76c4478759040a)) (q (w 0x17ec1b381b50032 0x1e2400c81cb1246 0x25742ce89d8836b 0x3c3828533021a) (w 0x6d600c80dd036a 0x641468eaf174d 0xe4404b41cb836a 0x640e5875d1d0e)))) (q (q (q (w 0x248a0e5c1b50f12 0x17940a041db916e 0x18dc58c41ff81ba 0x504382853311e6) (w 0x3740da81cb001e 0x17ec25e41b58032 0x5544bc80a08397 0x640e584df0c9a)) (q (w 0x3741d48d631246 0x72e0da87890026 0x19a2102ca711245 0x2a7442841cb8396) (w 0x8260358c0e840f 0x82451f84190109 0x3742778411152e 0x12cc23085ea8413))) (q (q (w 0x1d74104892308ca 0x1e240e581b5180a 0x1f4a009c0070026 0x1e240e5801302ea) (w 0x5d600c886e8027 0x3e410f89b903fd 0x37438288f90d76 0x43431b8207021a)) (q (w 0x43c00981410e0a 0x643c481b50396 0x1d62009c76301ba 0x198c44182990312) (w 0x62628c85f71102 0x20a20dac8b91105 0x62404f41cb9b6a 0x62600c8cd10026))))))) (w 0x6240ffc6630781 0x334408b80190026 0x198c00941178032 0x313))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1769933346462318598),(1,1179664),(2,1349355714405606949383286932245319886013956121),(3,9150625511933514039327),(4,4353679326864226770951),(5,16643973235),(6,123615579857358102141861919),(7,1761313),(8,557135586747643543626013876366),(9,9150625515232048922655),(10,136354878382177),(11,1008924524702572689),(12,9150643533478849101855),(13,4612221996816663003168),(14,1053908840976572463),(16,14161666199),(18,69823362131476081516896302),(23,58034047696683996455370807),(27,126452024926255),(30,968387732358742135),(31,932352336927637648),(34,531487985532100655),(35,4390725957740612804622),(36,8633940984702654357568),(37,579425761895389517357621043345),(38,63229301284923),(39,563003285037490208),(40,1040449725315358862),(41,1040449725315358735),(43,136352394854510),(44,129207382008015),(45,170157800778005888907665418252958143086617),(46,8671010166568365080690),(48,71334740857013389673750668),(49,539796867865449268948152836128),(50,1008913529519079457),(51,614090803558139171936909811758),(52,122407096755090495409217558),(55,1581239),(56,544983388365709337),(57,8670956116774760235165),(58,1116994974384021614),(60,581901642010853766051817324575),(63,131956899324098),(67,8302003214299754774583),(68,67077122220111),(70,1581168),(72,869273900369584161),(73,136355549864131),(74,8855473070164486832158),(75,100063746400366),(76,8523364152535621886146),(77,4462667441652123926058495919726737),(78,1008893187614277665),(79,8188248174),(80,136352462438514),(81,4685746708379375713195209364299808),(82,1121499123901980838),(83,1085460979356147758),(84,1058472919581999182),(87,571990564692568856685296754720),(88,995415378846400626),(98,1040455772025577518),(100,71032915284526946693070962),(101,616563963000163936112596926579),(102,8671010169867168506050),(105,126456119107681),(106,132503030603822),(107,544750443698991235197847158899),(108,126452025376823),(109,8275532638966704342385802854268950),(111,17594266632214),(112,17594266632206),(113,17594266599438),(114,4685689757393031021134186086137887),(115,3578916065873425023001),(116,69823546729544850863652978),(117,107214867447922),(118,128650578870327),(119,128650578870375),(120,132503030833198),(123,171),(125,1008871195099791451),(126,1085481321059459118),(128,1053944578527313966),(129,39881525563285827382043775377216897055),(131,4353895502947090292758),(135,12214804599),(136,74961665822243224925659200),(137,136347630026807),(138,5829463893707348770846),(139,614088082552554712948458545183),(140,71032915162900064906256417),(142,13825335343),(144,7158102348273845387296),(145,549489738181656602),(146,788217356501598353),(147,1053968770467315830),(148,9150639005135377711217),(150,549499633517682743),(151,71031550081268931524673568),(152,118210050646062),(153,72543150100180579761258528),(154,68727396483163),(156,8486511185786645037089),(157,15772426434),(158,16108052674),(159,8634116660276856209454),(160,8265006138415519318049),(164,9150296712868308394014),(165,614090803705735646922769580078),(166,8634085138373972074527),(167,1589415),(168,1589419),(169,864756007023673403),(170,227),(171,14905419600110310195234),(172,1589417),(173,1589421),(174,1589429),(175,1058448727105191982),(176,39049622189089378619321477798050398238),(177,302090618624732396830691950606),(178,113809185431598),(179,1117021362663121002),(180,1080992561751867510),(182,833264898855452814),(183,252553672137058329290067755014),(185,8855121769602073616408),(186,5030631862747021717909603373989919),(188,72846451641947975604256925),(189,8855301930080044179488),(190,1035919732711039073),(192,1040445326933696657),(194,13282191719156867989543),(195,123149664657439),(196,9150670555076613324831),(198,571994494771501847447356047391),(199,8671005648673207345294),(200,70726661961977578813620273),(201,36574249231378683204657183),(202,67707889543628764788776993),(203,8855495628299160141870),(204,9150666053126252814400),(205,547234787217611054777789235344),(206,1117024664687673455),(207,1085481322737418398),(208,12282224726),(210,314451316167984539889267501550173660905503),(211,7895742445235028099095),(212,4442367672172428807261992662589454),(213,1058472369222705325),(214,56219515255634079263686714),(216,123708145262699),(217,4442367672172428807261993669230623),(218,9150665991548769845295),(219,8302003214303781699735),(220,56219515255634078189699128),(221,123705662242846),(222,9150625516333104226424),(223,16107036779),(224,1425579),(225,1080969475362611232),(226,1080993118353580239),(228,16108011631),(229,62263849025630569878642720),(230,274842335795276693636498268182),(232,2031730),(236,2535603291075452371180973009010735),(237,986372990856740950),(238,495422350444249102),(239,13087203431),(240,1008911880251703329),(241,74962034883245833541238898),(242,105565599793213),(244,752166012715458582),(247,1008911880251473953),(248,74961001739458772418019360),(252,355820107844632593),(254,4612194984014454841361),(255,128657961631855),(256,8295815047059198594157581514850336),(258,117655932444782),(261,1058470170803527726),(263,8892366574258851537069),(266,1085466478256726191),(270,4611978784842451255321),(271,596757828733772546174040121489),(272,5829608026489758154782),(273,571986937804168339576255373344),(274,39881525664821696977155150005276205088),(275,8671010169866900070594),(276,508942496047685664),(280,33853944816845430664527916),(281,16107815023),(282,842273747646120104),(283,8265069192108703334433),(284,102816485367922),(285,102816619585650),(286,6457076563563996700704),(287,8265006132368273170465),(288,391232578355881277534075486238),(289,13826007151),(292,19940712121438404135620792215157440546),(295,1080966172600033338),(296,510086308066316298666669162527),(297,1080950782457413665),(298,119858982183022),(299,8265123232001669980187),(301,35968457975834282608156703),(303,85221747982367),(304,531455546046693414),(305,8855477611153751400601),(306,531455546046595094),(307,531454995955236886),(308,79172287078433),(309,67078330368055),(310,67078128984111),(312,1080993118353318063),(314,67077927714903),(316,1080990368231538806),(322,5030631863654896800303048160911447),(331,1062978719843835950),(332,614090803558139171936910303347),(333,1053962171786944566),(337,4868357726705339197743253506228255),(338,360331405596942367),(339,8634112177563855929440),(340,1117021365884354671),(341,1053942375812751414),(342,1080992565107310710),(345,616567892599378012461369319538),(348,128650981564526),(349,4746623647146921655014545966161951),(350,544759810032956857159256596522),(351,36876480542149558088843290),(353,7158187983745028841627),(358,1053948977983373466),(366,4169401060405050335257),(369,3800421123141765816351),(371,873803893511127196),(373,9187523502030688821363),(376,8855491099956159103034),(377,3711983044156690793002177482973210),(378,8523413693780991590574),(380,596757828733772546724802691217),(382,508942495175229478),(383,963870386419859479),(384,4868288391184540946464508590948383),(385,128658297176175),(387,4766908537164418741547844027809823),(388,247715573772009494),(389,128655075270710),(391,8486466157489234174016),(392,131957099823215),(394,35738154893344),(395,35738154827808),(396,35737886392352),(397,131957167325354),(400,8855491084563197567006),(401,1116998272919207993),(402,1013430325769355422),(403,563012083009642551),(405,12027736546106405347334),(406,1040445321497026649),(413,8855301933377975492641),(415,123709488128120),(419,1085474174569537681),(421,571993285735001815661434486886),(425,194621209362531),(426,8855491120850906382423),(428,8855473088856184504384),(430,117661570236615),(432,594273485252010158452210319392),(434,117655932354615),(437,136901412257846),(441,1058466323519627465),(442,8892344068353730928655),(443,102262501171310),(444,8855446081008154804368),(445,977397681265098894),(446,1080969473349263407),(448,4390761986540853002263),(451,4464548950739385712671),(453,1058459725644292241),(458,8855148791199837839390),(461,113813212414094),(462,3948040130970779901969),(463,1117024664419237999),(467,8634062633025789968498),(470,302090920856209824533436432410),(473,8671010108833265868823),(474,69822218379259075786694682),(476,495439944778072078),(477,495439944778039310),(478,4058639521273291726862),(480,131957100494959),(484,1117005965138223182),(490,123315045737123898165157920),(497,74961296558534650264682528),(500,65289927034748691030958154),(501,1085494517682487497),(503,8265123229802110042144),(507,1085484072456175761),(509,596758131334310967687963967512),(510,7158160928054954123296),(511,8892258490609593229343),(513,8633940984702653956143),(516,8302030249098034733250),(518,118211795902578),(519,120410819158130),(520,120410953375858),(521,74961924220789191112073274),(522,8634058069495463477280),(524,977399330331181209),(526,1035941176207663182),(527,7919788142),(530,8080516178031825715357),(532,136351656632435),(536,73752592536779443454320793),(538,1080992568865407094),(543,107214866923630),(546,531473140380385302),(547,531472590289027094),(548,8006603065755599036448),(550,74962256293717612289777779),(551,8265006121917610459168),(552,38385657139171345671491877038555856928),(553,118761685803158),(561,1121515618656944322),(562,544988887400505376),(563,15052993577442018426905),(565,294653608033182348305372545055),(566,113813011087375),(578,995415927595483293),(579,1013429225385042039),(581,8855419053355559501905),(583,123158188507169),(584,37783396492986988374745143),(586,6862900449929494741025),(589,927827290380312637),(590,53332220182560),(592,1035933479626268736),(595,563014832325517359),(596,4612167953620597694493),(605,3948040130970779901981),(606,113811735363694),(614,616563963184649408843139489906),(618,1035951071812313184),(619,1080992568462647392),(621,64878904205359),(622,37783138157505163148353567),(623,15704899695),(626,391843406298734606),(629,126456052023415),(630,72542633564371650863349792),(631,127008090284239),(634,594281949060922034215614799931),(635,292751570045681678),(636,14630699118),(637,136354877857907),(638,37783101309056311812956207),(640,4665494005707749637782263225245728),(646,8855473050372807721070),(647,436879402505281550),(648,409860003831472150),(649,129208120270962),(650,15705358563),(651,15436898419),(652,15705333875),(653,1294366),(654,4464575984431777832985),(656,3210089279036695240729),(658,16712032450),(662,35969601890166022993207310),(663,67077591982135),(665,8265069192108837552161),(671,9150666051479267647654),(673,5030631863957386554719115209728152),(674,15704440942),(678,299613227610234533879222730786),(679,986403230916870298),(682,297137347494842347175700660264),(683,136905372786883),(686,11677851755),(687,544971293066715168),(691,563003285104230429),(692,129207382008010),(694,1035941176476033082),(699,563003285641371677),(704,1080990366620901488),(706,68611041800172726217564247),(707,563003285842771994),(709,105563720261665),(710,131957302050988),(712,131957301805228),(725,309521584070648515997811302488),(728,63229301448791),(731,4169459613797343305775),(732,1035951623179362423),(734,117655932354663),(736,1080992568060010586),(737,963800558974787598),(738,1080988718964031599),(739,1035945574254198894),(740,8486515697085336993902),(743,129208120254578),(744,36876591447815424607707186),(745,70730646931632093518160014),(747,67077592113207),(748,134155586650226),(749,134154512908402),(750,124258908258418),(751,1103450636370673724),(753,14942074387581001416719),(756,6419876808651683659807),(758,136905641074802),(759,1121520564580032626),(762,1117016964482875506),(773,123314861355260900778098742),(776,968391028141899890),(781,1080983771161682010),(783,594267438519785069531676008473),(784,15436636279),(791,927848736225615887),(794,128657491779707),(799,1058459725644046478),(806,127005942538415),(809,119854485848151),(812,563014832191529019),(813,64878367170607),(822,8486484171882308051037),(823,14315123789751604543522),(827,8855419053356499083357),(828,74961001739456566415196192),(830,1117024664486863007),(831,508960090381475872),(833,7489927596308643373082),(834,63229100089403),(835,1824012830304206920),(838,986399382491603098),(841,1884262),(842,563016481593237611),(844,1966192),(845,1277980),(846,15052993577442018517068),(848,932332544376094766),(854,8855473083362116059248),(856,9150602976892477169778),(857,136355549864130),(858,391843406298734618),(859,3579078213603831308302),(861,1008911880251736097),(863,414381198463688735),(865,8523328116583991533599),(879,53332488618016),(888,1245208),(889,136902218277017),(895,1053968771675185248),(902,8855364983771751915550),(905,8486484171882576592974),(906,127005942538286),(907,936862535235526801),(912,13020282926),(914,102262299803703),(915,1008911880117485601),(916,8634067138824910782578),(918,932345736099323951),(923,292759816382890001),(933,5571353609455878275103),(937,1117024664487125199),(940,1425454),(942,1490998),(944,1523770),(945,1572928),(947,562985691509030944),(949,1687630),(951,8043645209524696244251),(953,1785946),(954,8634058129426230091926),(955,70730646931632093517963423),(959,1917034),(962,124259109585010),(964,2031736),(966,98967590600828),(967,508966136822898705),(968,981868289570226200),(969,292188005004832083848032673817),(970,98967590625448),(971,52592442599325622658883615),(972,67077927714919),(973,12550856818),(975,131956831797359),(976,131957100232815),(977,8855256877590492594263),(978,37783433386475137605541914),(979,436866758121570326),(982,8265123208910852063248),(993,837769594504372278),(1006,864793943195000865),(1011,14942272545964605792262),(1018,72846451641947976141234370),(1027,119303521828896),(1034,1117010369157455950),(1045,981886981669904411),(1046,1117015867252736089),(1047,67077927714871),(1048,53332488683552),(1055,8523382168583667310797),(1065,788217356233130129),(1069,292764214429425678),(1071,6161707942969434431502),(1073,294663884419202946561789394975),(1074,1008913531800780833),(1076,896275155826376783),(1078,2914878323462559227926),(1081,864776896872423488),(1088,1117005965272440910),(1091,1085490666102980641),(1092,3579060206901097914393),(1094,986407080079966322),(1095,128656685785135),(1097,131956832059503),(1098,1035906536960811024),(1102,1085484072456282306),(1103,810744151738220686),(1104,571993890308614609263431770214),(1109,986403780672577695),(1111,337599989024353938238641815247747604021279),(1115,986406526230118514),(1116,67078129066031),(1119,67078128787503),(1120,15772172481),(1121,13020627127),(1123,67078129066063),(1125,549504033107746863),(1126,453122929014294404800532660247),(1127,8670956116774760267930),(1128,990912328974811250),(1129,8302021240799134081227),(1131,954878033860771985),(1132,6862900447730471485473),(1133,4464621008333423632416),(1134,1049458018310078580),(1136,549504033309073455),(1137,4280162600086766542898),(1140,136354878636151),(1141,131957100691567),(1142,409860003831472142),(1143,123149664657433),(1145,136353804632183),(1146,136354878374007),(1147,119303521927200),(1148,1008911880251637793),(1150,1917051),(1151,1589427),(1152,1017933926738837618),(1153,986405979695562867),(1156,864740062561566745),(1159,128658296488054),(1161,6161892629037869097010),(1162,1053944579131490446),(1164,8855364996965891448886),(1165,1044962122311065775),(1169,1753174),(1170,124),(1172,1053962173465280654),(1173,15089702383366206349318),(1174,14631256187),(1175,86322065391674),(1176,1835104),(1179,1040449725382910154),(1181,8670956116774357254286),(1182,1058470171944542378),(1184,69823546711526053099217038),(1185,9150620994039630798912),(1186,116561924391106),(1188,14765744323),(1190,136353804157047),(1191,1117005969500332110),(1192,8671005645374336917646),(1193,963875885588340800),(1194,117659959001207),(1196,9150593984536427307062),(1199,8670956122272788218050),(1200,563016481593065532),(1201,1117010367815278650),(1202,1117010365936230430),(1203,1116992773750186014),(1204,1080977170870689822),(1205,1080977173152391232),(1206,1121528813870399654),(1207,128653062004760),(1208,102815008776282),(1209,14430003350),(1210,8855446081551400108064),(1211,123159933321309),(1213,4169401057656271274009),(1214,9150593953747551846433),(1215,1116998268691046464),(1216,1116998272918937664),(1217,1117015865104982112),(1218,963875881360449600),(1219,968388282987126926),(1220,8486466153638326837385),(1221,4612235521360111607837),(1222,7600878300365559554063),(1223,1080992564033478686),(1224,1044962120432017583),(1225,8265123235304366096417),(1226,1040432130981970062),(1227,1053955573106466846),(1228,119857371635742),(1229,1040455772025577647),(1230,927847083804196911),(1233,15503745190),(1234,36876185511350615042121759),(1236,8855446079355061403737),(1237,1116994969887686714),(1239,14942425704640249831496),(1240,126458199466099),(1243,1053965465556877359),(1245,7600567523956274872380),(1246,4612231018861204013112),(1248,13893132430),(1249,517946946456313882),(1251,1044962122311065646),(1252,1080977168454828079),(1254,4501523500381562552346),(1255,14351814606019314769930),(1256,1035941176878686272),(1257,14497112150),(1258,1116979576859156510),(1259,9150639008432972570679),(1261,563012083009683516),(1262,517946946456272922),(1264,53199193063047703353057306),(1266,1116976274834137143),(1268,4464643554371321651225),(1269,64878904459323),(1270,9187518998432672481474),(1272,1053968770467840118),(1273,4169256924873861881881),(1274,1058466322848465038),(1275,126458467934310),(1276,544971292731113504),(1278,644050484533125145),(1279,4169459615996366561327),(1280,34760712756848120325087279),(1281,1058472920454709362),(1282,7084369466306188484638),(1283,1116999922856960055),(1286,128657491148910),(1287,1017928977057505394),(1288,102815948431406),(1289,96218677321870),(1291,1017933926738968690),(1293,72543814183016161840848928),(1294,1058442131310518414),(1295,113810124955694),(1296,436899193714614294),(1297,1080943079768596527),(1298,1117010367546867822),(1299,1080992565644091446),(1302,1040449725315760270),(1305,71032915284523648158122098),(1306,4390617853758443618327),(1307,1121523315909517519),(1308,1085485721589465289),(1311,120410617782426),(1312,1067421839351775324),(1316,68727396507755),(1317,9150666051477120147631),(1320,4612231017210728374301),(1321,67078129016879),(1322,113812541137055),(1325,68727396458543),(1326,8523377653987513688178),(1327,83566574952471),(1328,842273747041992818),(1329,113262718074895),(1330,67078330392679),(1331,9150449853955188408377),(1333,128656685883470),(1334,986407080079573106),(1335,123617277192009961460531234),(1336,67078330368087),(1338,1058466322915647686),(1340,4538335941879778246681),(1342,102815008776220),(1344,4612194984014522097711),(1346,1053947878404218944),(1348,3579078210303484485654),(1351,549502383840256055),(1353,4353724365611158724633),(1354,2914878327861612371993),(1356,563003285842886688),(1357,977343248056573984),(1358,67078129066091),(1362,119854687215726),(1363,7896026206651471315096),(1364,309518258860462696725544697887),(1365,1117019165250486383),(1367,508960090113040416),(1369,1085494518957400233),(1370,4169450602749730758703),(1375,119859250643054),(1376,4612235521360850067547),(1377,864758206584176687),(1381,8634004073580612993071),(1382,1040449725315268631),(1383,1080992565912526906),(1384,128657893843040),(1385,1080990362594361391),(1387,1080990362393010288),(1389,132506252238926),(1391,1121520564311597170),(1392,100063813263414),(1393,355810211233259542),(1395,614085967264501865862003212471),(1396,13960241230),(1397,1080992567254794358),(1399,136352462463135),(1404,9187455948036211196055),(1405,292764215570333721),(1406,8855364999719905280111),(1408,66196141946244982651985978),(1410,117651435413527),(1413,3210026233039958564878),(1414,1080993118353596618),(1415,8043600154838469697559),(1417,7084387473003217420304),(1419,4612194984014522212400),(1422,8486367044206531452959),(1425,69521499751073184987594848),(1426,119859653337152),(1427,8486484158691322740766),(1428,8523377664983972364403),(1431,2914833287466285522969),(1434,9150449851754554531870),(1435,9150666030035837517881),(1436,1035930181091385402),(1437,1085473073916936225),(1438,1017933926738862194),(1440,1053968764830138415),(1441,4422040708513909840415085771882527),(1442,309521886523473348041890078779),(1443,1117019159613300846),(1446,1080990368768385136),(1447,8855301933380122583070),(1448,842273197286178931),(1449,4169459609948985540622),(1450,981897974974750798),(1451,1035945572509343772),(1452,510086307918688286936800813088),(1453,35667554821614120716255263),(1455,1121523315976560841),(1456,4868357725499033135577303273963546),(1457,6936818044912748806259),(1459,8855364983772758269967),(1460,554655170651310261786093281305),(1461,72544183072846247602348055),(1463,8486322025807343845518),(1464,5030631863654675029521305969221664),(1466,1044962122311327951),(1471,594281948617997513364647714864),(1474,68727396483179),(1477,1080990367291924544),(1478,8670811983991746445390),(1479,128650780237934),(1480,131956831387759),(1481,1035927978041565294),(1482,824246703410585742),(1483,102266796204086),(1484,932333094467453073),(1487,95665095450673),(1491,128655343665262),(1492,1116992773347090489),(1494,1058448728716075162),(1496,8855365002463449587776),(1497,8486367051903113371681),(1498,13087752315),(1499,131954415976571),(1501,837756400029253662),(1503,12483215470),(1504,83015275634702),(1505,122105197422654854925770786),(1506,990912328974418034),(1507,123707272855606),(1508,1499200),(1509,1085463728873414798),(1510,1058449279075868826),(1513,1035941172315373683),(1514,1085463728604979342),(1516,8855274878243026100282),(1517,119854485848167),(1518,869297544567799922),(1519,1523835),(1522,1080930438875078768),(1523,294663885563072229661584252942),(1524,85214298890254),(1526,1625854446699905096),(1528,67707852753721205614714937),(1529,16643956851),(1530,864795044317896860),(1531,391843406231584782),(1532,8043645190834743615543),(1533,846779546565165170),(1537,4612194978517702271008),(1538,16644595826),(1539,1017933376915914866),(1540,4612194960923368357905),(1541,14429905055),(1543,698111270704111638),(1545,4169256924873861890073),(1546,13020553358),(1547,9150593972439249518625),(1548,13892968607),(1549,15772180650),(1551,129205704024239),(1554,136353804116083),(1555,8486434619096563007647),(1556,8338914727845095194738),(1557,986406528377864306),(1558,12483256435),(1559,1040449725315596462),(1560,1040455773166624934),(1561,1035941172315373686),(1564,78617229123610),(1565,1117019165787373678),(1566,927828394320977935),(1568,544992736429408312),(1569,65893541281724880130670624),(1570,517963990832963606),(1571,113809185431582),(1572,1058452577610752154),(1573,8855274911783164182555),(1574,981902378725728346),(1575,7600923336362504347663),(1576,986391134678106271),(1577,16644587634),(1578,106664440488106),(1579,13020561583),(1581,8855301933380123099169),(1583,309521584070639497802768932919),(1585,1121524412870746278),(1586,8486430117692401696826),(1587,1053955570690605103),(1588,4612194984015260295197),(1590,14429708342),(1591,8043744285425212391538),(1593,4612194984015663161404),(1595,132504036835392),(1597,107214665932886),(1598,4612167956919938048026),(1601,14630740083),(1603,127008760971335),(1607,1008913531800895521),(1608,106115355115578),(1612,878307490923741217),(1614,1049400840953536559),(1615,1581152),(1616,7969961829223346978968),(1621,119856968982552),(1623,15772237994),(1624,1007731),(1625,1499259),(1626,8670987648019868377263),(1630,508963937866612783),(1633,1085496716705767622),(1635,6752224486338085789729),(1636,1040455772025569327),(1637,1058466322915647630),(1639,102265185591326),(1640,15704481907),(1641,2474753587291223978450729214271520),(1644,136355146326136),(1645,1053968769527701568),(1646,1085494518957351078),(1647,8633940996796946661425),(1648,16174211127),(1650,4501419935184466886730),(1651,563003285842821152),(1652,4058576456583313965070),(1653,508942495779250208),(1654,436899747497443360),(1656,1008892086759727135),(1657,8670983144970063831185),(1658,8523391177432659148914),(1659,37783322480813119646203927),(1661,14497276099),(1663,123155771564063),(1664,1035946125620854867),(1668,132506587676791),(1670,15436013623),(1675,1058452577610760367),(1676,131957167513787),(1677,1080969467644993568),(1679,4612194984015327404061),(1680,6899906535768945041562),(1682,614066016520066948023932354590),(1684,105560699969583),(1685,15705358447),(1687,123158188392481),(1688,127007955992742),(1691,1117015867520909405),(1693,8486430115490425069607),(1695,128658296397871),(1696,1080992563630825496),(1697,517946396499173398),(1702,128655343706227),(1709,4612194984015327404091),(1712,806213056735731741),(1713,127008023109826),(1717,8486213926217247629345),(1723,4169428079254035374094),(1731,128655344099469),(1732,1085468127255675049),(1737,914281307998478367),(1738,8670956117324985655441),(1744,562985691509096480),(1745,995364245313847356),(1748,4612230989720387510304),(1754,4612194960923368480800),(1755,37783101309053013278023727),(1762,995357646566055968),(1768,131955220668463),(1771,15705260155),(1772,8043645160598039691296),(1777,8043600124601765904416),(1794,126457662529583),(1798,126458199982199),(1801,842269349196734606),(1816,515045322516465976012992290956),(1819,65893541006984408381775886),(1822,436884901741330463),(1825,33551270455421024510140431),(1826,4612231007314721300512),(1832,66196547657538609962229900),(1834,127006680727726),(1835,131957099815024),(1838,131956026073200),(1839,72544183180912846174797884),(1840,9150512902143969075257),(1842,292766964349526048),(1843,1117019162029252638),(1846,864793391291850816),(1848,819742001586921502),(1849,126456051982451),(1855,16643973175),(1856,1117012566570098778),(1859,15704998011),(1860,12483256427),(1861,1053944579600900150),(1862,8855491099955487432747),(1864,136351656673399),(1865,128653464657950),(1868,7600896314764337471503),(1869,1053968764628787306),(1878,128658296504431),(1879,1116994974384054330),(1881,1035947775424913498),(1882,16107036719),(1887,1117024661198004336),(1888,1035927980054863896),(1890,9150666051479267893455),(1894,1035951073422860384),(1895,126457662636143),(1896,16107036775),(1898,927827291655610446),(1899,1053968769125048378),(1900,963853891463290969),(1903,126458199507063),(1906,1053968767111782428),(1907,1053968771272532058),(1908,1117024663345487984),(1912,106113476198430),(1913,1053944575707963435),(1915,8043428996612623147089),(1916,8670987648569691291822),(1919,72543592520305420429623328),(1925,1080990369439408224),(1926,9150666047630171045977)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577932 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1314263840901d1 0x301420881e3040f 0x3ba4111894c83c7 0x640c481e312c6) (w 0x1c08b8c050026 0x812104c019174e 0x8243fb8a8503c6 0x64003811703fe)) (q (w 0x292c3cb41e38026 0x20544b18ee910fa 0x2baa0ffcc050bf6 0x3c49181ff1d0e) (w 0x78c00981170cc6 0x17ec46341178032 0x45c3fb87e50fe6 0x3c49186631d0e))) (q (q (w 0x45e009801903c6 0x62422682990559 0x6428c8cb30026 0x2baa08bc1d1022e) (w 0x6466884290312 0x121c53641e3822e 0x2ac06f806b14be 0x23cc3ae8207178a)) (q (w 0x78c60281170026 0x6241e08ba7000e 0xec4a041e38032 0x81646988d083ff) (w 0x62408b842902e9 0x1f6c34a87e082eb 0x624104c7df0fb2 0xa0c09442118032)))) (q (q (q (w 0x8446a18129966e 0x3b14491817500f6 0x45c28c84290312 0x1d720bac01903c6) (w 0x81c1024189822e 0x36a4188420589de 0xbc404f8207833a 0x198c0c4820511e6)) (q (w 0x1c7438175180a 0x78c08b80130032 0x19643f940078ec6 0x4a46a1820882eb) (w 0x3c491807b11e6 0x1c33181170eba 0x198c0cc80190026 0x1e0e880130032))) (q (q (w 0x1f243f881750ff1 0x1f7c76b82b88027 0x4a60038b46822f 0x2e3a0bac2ab0f79) (w 0x30b4094418991d6 0xb644b08aaa8333 0x3b3a0f1c56d1d9e 0x1ef2104c56d07fa)) (q (w 0x7c416c85a10abe 0x12cc33689490412 0x3b3c5558ecd03c6 0x78e00381990ada) (w 0xb643b381f313c1 0x212405d88ed0046 0x7c63ef888b185a 0xb642b484b30c89))))) (q (q (q (q (w 0xe3c2b8857b071e 0x222c2d1875903e2 0x1c28b88750fbe 0x68c15f41f1985a) (w 0x82635f83830af2 0x80c375803b16dd 0x11a4343815702fe 0x12dc25a854d1882)) (q (w 0xb544fc81f30412 0x1f1c14189c305a6 0x1e2c2d1875901a6 0x212c43b882b10d6) (w 0x7c461680070a2e 0x5fe3b081e30332 0x5fc0698b4500c5 0x6640f88c2d000e))) (q (q (w 0x15e2031c76103c6 0x145c031838f01ee 0x18e49881e3000e 0x18c4458ead0571) (w 0xaa4077417f800e 0x3be003806310ea 0x34c04f8da902e9 0x30b427d817f01de)) (q (w 0x3be0038063022e 0x213c3e986851099 0x198c003806301de 0x18c5c8812880c7) (w 0x4a2077cc2d000e 0x18c0e480ef0c4e 0x39b45a34063800e 0x1fe2077c063000e)))) (q (q (q (w 0x170c3d5411780c6 0x8c34689431472 0x2b449d838f0e3a 0x1f243f180ab0ede) (w 0x3bc66d89d11716 0x8c2056c063000e 0x1b7c418839906d2 0x48c16d84051582)) (q (w 0x34c3d5822f13ba 0x178473687c90972 0x4a63f785950b36 0x68c06989cd0f55) (w 0x4a43f4838f0af2 0x39b43e48517015a 0x336c4e887f7022e 0x31dc003806301de))) (q (q (w 0x18c07780071716 0x2b6331884c80c7 0x3be035807b03b5 0x45e46b89871289) (w 0x162094c8f5013d 0x144202cc4650966 0x13720bfc2d9119a 0x34c498419985b2)) (q (w 0x18e03181d08347 0xec02a89890e2d 0x3b343ac821b07e6 0x30ea0edc5a31e16) (w 0x224a0f1c007001e 0x225443841f18cc6 0x198c3958d6b0022 0x3e406e8b1d1012)))))) (q (q (q (q (q (w 0x460f880ff0212 0x442ca86630d31 0x3740ca81e281ff 0x78447c81db00c6) (w 0x3e400380dd0272 0x426031810d001e 0x3fc0cac1e300c5 0x18c0038109125a)) (q (w 0x4260c3806281ff 0x61e3ef862d1115 0x424192813b1d0d 0x4260ca80dd01fe) (w 0x168c1f98d950eb1 0x23e478586ff1d9a 0x33cc62d41398272 0x198c2ca879f11d6))) (q (q (w 0x42409c81f10022 0x1c06e810d01fe 0x23a40a9401180c6 0x4400387c9001e) (w 0x5f43f540ff80c6 0x86c5ea866300aa 0x2cec1f987590076 0x3fc5c589d10b46)) (q (w 0x3e400887f70fde 0x1e06e800700c6 0x180c46340118cba 0x20bc48c40558f6e) (w 0x206402a885080c7 0x3fe41787b480ab 0x1f6c084c0e50bd1 0x208a09cc3d7110a)))) (q (q (q (w 0x122c09c80af815e 0x200c11288568273 0x339c3f041538fa6 0x21120cac7d102fb) (w 0x2ec1da41038206 0x88c42541db8bd2 0x65408181db1002 0x2be0a98139015e)) (q (w 0x3fa081c82f0f8d 0x154031810319ce 0x1560088bdf015e 0x1ada031cbd90f99) (w 0x2214072875916ce 0x42443f40af81ba 0x3fe3a58a03034a 0x3960728b9f0ecd))) (q (q (w 0x27c07f81a70a21 0x5f405780e51052 0x88c42240af97be 0x2bc3e888011096) (w 0x4402a81530272 0x1adc1d78586815f 0x39605d83d7110a 0xb6428883b31cbd)) (q (w 0x18c0728b551052 0x2a22072c9190916 0x3fe09a8da104ba 0x1c4423f886908ad) (w 0x1ac1d9806d10fe 0x231a081c0ff0a22 0x3fc5ef810312aa 0x1d7407f88851052))))) (q (q (q (q (w 0x1dcc5ef80e502fa 0x2bc003801100aa 0x213c67b8a4881cb 0x21443db85110766) (w 0x3943e9883d10ae 0x1560088055015e 0x2f4a057cbdb1081 0x19fc56b40e597be)) (q (w 0x2f7c07284b9013e 0x1ac68040e58e26 0x39207fc511134a 0x154057801100aa) (w 0x1f6c60187e0815f 0x204c09e40e58f9a 0x3b7c04f41038332 0x392084c9231552))) (q (q (w 0x2be05780110206 0x13d207fc0ff10fd 0x3fc25c867f01ba 0x356a07fc0e517be) (w 0x2084411882916aa 0x39408480e501fe 0x4402a8bdf015e 0x5fc42b40af8ee6)) (q (w 0x2bc3e98257107a 0x2bc59140e597be 0x2c0202ac05501ca 0x2be1dc86df0706) (w 0x3a643ac80f71329 0x3743f080af0046 0x15400880630f9a 0x2be011891480c7)))) (q (q (q (w 0x246a072cc4b01c1 0x4409e40ff82aa 0xcd458689488207 0x4402a81030672) (w 0x1a640578b528207 0x14640bb899b069a 0x37424280e4815f 0x39606e80e48213)) (q (w 0x16da09cc0110d31 0x2bc3ac813907ae 0x2be08180110a8e 0xf5c152834d0a79) (w 0x146448d87590d32 0x54e4cd81c28273 0x4408180af0271 0x28e0518822815f))) (q (q (w 0x18c00880af0ff6 0x177413789a2815f 0x1044501805d0a26 0x8c01a813e80bb) (w 0x104432e86990352 0x193202ec00700ba 0xd744c841038c46 0x371408441038206)) (q (w 0x1c2c09b8e308213 0x7c0b183d10a42 0x7e467486e503e6 0xd406e8e8d01ca) (w 0xf5c0b1401f8eb2 0x1ca44a2801f01cb 0x40c3ac80350212 0x1974292892317be))))))) (q (q (q (q (q (q (w 0x154057805d000e 0x3fe2ad80fe803f 0xd404f80471061 0x1aa41a982bc808f) (w 0x221474682d9135e 0x11c259886110f2 0x3fc3ac803501ca 0x149432e801f06c6)) (q (w 0x248c295800717be 0x15403180af00ba 0xccc2ab8152803f 0x197405140478672) (w 0x1c0318047003e 0x11e2ff8692803f 0x1765ef809f003e 0x10440d4865d0d31))) (q (q (w 0x298c003805d00aa 0xe04071406381ba 0x24ac34e849c8147 0x130417980338066) (w 0x28c76f82d90cfe 0x18141eb88590ef2 0x1d840318923169a 0x1c32e801f17be)) (q (w 0x2032031cbdf013e 0x197403189491b8a 0x22da031c055000e 0x2be07080ab1782) (w 0x37405787fb14c5 0x174031881f0b7a 0x7e02a8bdf003e 0x2be467d405d9262)))) (q (q (q (w 0x1743ae406392e6 0x1df432c878a815f 0x2f7c41780ae81cb 0x3a46078a3e815f) (w 0x1ac29b82b30bda 0x3a62088a6d111a 0x223429b85df0565 0xb642088bdf14da)) (q (w 0x174615805481ff 0x10ec55740af815e 0x19fc26080330f4e 0x1f043e3875b0f72) (w 0x246449180a30f52 0x14bc5ef809f0f62 0x2f7c05789230022 0x51c0b7401180ba))) (q (q (w 0x9ac3ef40338306 0x2be037875c8147 0x115422b840b0131 0x40e3328bb68133) (w 0x15e3928c0500ae 0x350c059803304cd 0x15a019c603045e 0x15e037875d0cc2)) (q (w 0x14ac27784710695 0x199451340b39382 0x248c02c806f00ae 0x170c084c06f0f8a) (w 0x24540b58b5a826f 0x15c327877f0aba 0x4e4607893a8273 0x1ec09b80231382))))) (q (q (q (q (w 0x42664f89230212 0x1dfc046c5930119 0x4dc1c780a8826f 0x2a61d580570212) (w 0x2343ec80591921 0x15c49180a90fbe 0x2a64b98d6280b3 0x99c11781ad0fbd)) (q (w 0x5ac2a380a900d6 0x193c28c8c3116ea 0x164277875d08b6 0x153a054c05700de) (w 0xdcc4fa8a7504be 0x13bc1ad80a9071e 0x63449840a980b2 0x1640548c05040a))) (q (q (w 0x1ad405b803280b3 0x90a004c4e50012 0x1f32019c05700b2 0x106404c4059849e) (w 0x1bc4ac8de28133 0x220a05bc4f10153 0x22084c8450326 0x4242cc822f00f6)) (q (w 0x263278923016e 0x28b449b803b06f1 0x1d4c00440b789de 0x2601980570a56) (w 0x1f6c084c5ab0fc1 0x243ef87d10826 0x26278803300ae 0x2a627880330151)))) (q (q (q (w 0x4de01088ff0bb9 0xa8c09cc0eb0279 0xcc49180a900de 0x1dfa054c00900ae) (w 0x3b14289813f837e 0x1d8400480570152 0xeb43b540098cca 0x186c32480bb0cee)) (q (w 0x16401980570012 0x26332800900ae 0xce3db85cf0f7d 0x263308009193d) (w 0x1d7402bc00f06c9 0x182466882ac8153 0x3c491806f0eba 0x18244f541478012))) (q (q (w 0x60449788ce82a7 0x125408586d10d86 0x1d7406e84130fa6 0x54c0b1c38f091a) (w 0x3ad43ae800f1246 0x1d64004806f0cce 0x1bc12a4147828e 0x199c7868c4482df)) (q (w 0x51c0b78599108a 0x248c037875d00f6 0x19843ac8009001e 0x1bc0a9875c828f) (w 0x240a9c00f1246 0x39446c381ec82fb 0x24bc0ff82170076 0x236424a810b0da2)))))) (q (q (q (q (q (w 0x5f43e587d302c6 0x2407c80dd00de 0x3052085c48d028e 0x24c4048803b1382) (w 0x58c330810a82c7 0x42e33381470012 0x170449882851889 0x1d74007892300f6)) (q (w 0x1a0c2b8416380de 0xec1c58a1d0b22 0x27201dc00f1246 0x37401d897d18be) (w 0x248c64181630176 0x1dcc037875d001e 0x1f6c08487d28077 0x2763ef87d10826))) (q (q (w 0xec28585d10ee5 0x18240b7809d045e 0x243ae800f1246 0x42c641814700de) (w 0x26aa01dc6670cc2 0xec119800902a6 0x1dfa01dc6650cc2 0x4b4491409d8c6e)) (q (w 0x1bc004875d001e 0xec03780eb0206 0x42651987a08177 0x2443bf80c903fd) (w 0x2ec04681091262 0xec004806f01d6 0x1d743048abe811b 0x24007892300de)))) (q (q (q (w 0x4e409f408d811a 0xee01d806f011a 0x1bc0048bdf0151 0x26332803b0466) (w 0x1d8201dc5990a5d 0x23d2004c6670012 0x1a4a046c09f0cc2 0x1bc04640918012)) (q (w 0x2f7c0488ed10012 0x2362d18b928013 0x3192004c6650011 0x132425540919a1a) (w 0x2ee0378c2e8153 0x20fc1c483a311a1 0x1d2411087468193 0x426277845b0012))) (q (q (w 0x32408488a10175 0x248c4f684ef0692 0x39fc30386090c06 0x306426f40bb9a1a) (w 0x42e004851a8213 0x27c08588c10211 0x1dca05dc1030176 0x1f1a081c7891c8a)) (q (w 0x2ec3ae4109826a 0x34345df40bb80de 0x2ec1e081128217 0x199433088c11d0e) (w 0x306a05dc06f0eba 0x4e605d812d81ee 0x4fe304844913a5 0x4e43bf809d1539))))) (q (q (q (q (w 0x1d043e5813f101a 0x2ee33280bb0012 0x1c209cc1bf013d 0x3a1c06c407186a2) (w 0x51e0b88758827f 0x10a0a9c1af0eb1 0x7ac3ac4043839e 0x5be10c875882c7)) (q (w 0x1e7a0b8c1770eb1 0x79c3ac4177839e 0x5fe106875882fb 0x1d620c0c1cf0f41) (w 0x73c17a41839426 0x65652a87588327 0x1d620cccc550eb1 0x2f2c3ac41a5996a))) (q (q (w 0x6b63bb8758834f 0x3be20d7ce130eb1 0x36243ac41bf839e 0x76e62b87588387) (w 0x1d620f1c1cf0599 0x2f343ac41e7913e 0x7b65d6875883d7 0x1d620f8cd170eb1)) (q (w 0x214c3ac41f98586 0x82660c87588407 0x1d62106c2150eb1 0x8f43ac4211971a) (w 0x85661387588427 0x1d6210bc3470eb1 0x9c43ac42199892 0x63e0c787588437)))) (q (q (q (w 0xfa110cc1f0eb1 0x83c3ac403f839e 0x88e17c8758841f 0x1d62112c23f0eb1) (w 0x4943ac422b92a2 0x8c60e786ac824b 0x1d6211ecafd0eb1 0x5b43ac416182c2)) (q (w 0x7060e781c082db 0x137a0d5c1ab0eb1 0x73c0cf423f839e 0x73e0e78e54833f) (w 0x1d62025c04b0eb1 0x87c3ac40b7816e 0x7fe0ff8758843f 0x2eea121c00f1245))) (q (q (w 0x1d442ca82430c12 0x199405d80090e9a 0x91e096813c8013 0x18244f8424b8cca) (w 0x2412582090486 0x3a2404f40098176 0x92c3bf80090b3e 0x2605d82430c12)) (q (w 0x2ee00780f9154d 0x1994125c0930d65 0x2605780090cc2 0x22057c52f0ff9) (w 0x12443a340098cce 0x146a126c75705b2 0x95e004824f800e 0x1fa212ec2250e41)))))))) (q (q (q (q (q (q (q (w 0x24334425f826a 0x9ae004876284cf 0x21da137c20904ad 0x1f5a138cd0d04da) (w 0x9bc1388da904da 0x9c65ef826b1a1a 0x36a41388d0d1865 0x2f7c13582710122)) (q (w 0x3dc05388648123 0x24401b80a784ba 0x2f7c004825704ce 0x29943a640378f12) (w 0x1c01b8ccf0376 0xc3c01740918012 0x5dc1048892805f 0xdc04880d90cc6))) (q (q (w 0x198c5da813c8123 0xd62048c0370122 0x36212ecd0d0012 0x2440c38091073e) (w 0x24433180368123 0x2465ef825c806f 0x3663a685950ea1 0x1fe2085c1c90215)) (q (w 0x2ac183418784be 0x2d0c3f5425d8d6a 0xdc32e810a84bf 0x9c600b86d2806f) (w 0xda139c6330225 0x9fe01b80930d66 0x452126c24d0ea9 0x1cfc12c8755140a)))) (q (q (q (w 0x90c2308d24822b 0x281473f8749022a 0x1cf433182590eaa 0x9fc00480370032) (w 0xa0c6d08924822b 0xa163c4826b0ec2 0x45413f8009014e 0x29c331827e814f)) (q (w 0x1f2446d87da814f 0x45600480a70fbe 0x29c73f80450fe5 0x2a3a13fc1150012) (w 0xa0c31983191402 0x9fc08a8287814e 0x18cc0538e7f036a 0x16640514115822a))) (q (q (w 0x240a051c0a70fb6 0x142c0df41b5871e 0x238c2e6884504ff 0x27ac2cc8dd117ca) (w 0x39fc61680a3045e 0x28e08a8243014e 0x28c3ef80451105 0x1f22022c0a71cfe)) (q (w 0x3762051c00904e6 0xfac34641158fea 0x1fa438e838f017e 0x248c3fc8e4514a2) (w 0x28c4ce832d022a 0x1f2402280a70fd6 0xdc00c873f0fee 0x28e02286630012))))) (q (q (q (q (w 0x6e203ac25900e9 0x1f7c53387cd0826 0xa1c3c441158012 0xdc73f8259022a) (w 0x29c03a85a50146 0xdda03ac0450cc6 0x240a087d30232 0x1cfc08c87ea8147)) (q (w 0x9340bc8532822b 0x9fc41e41418d76 0x215c2f08c5f0b9a 0x90c0a081191032) (w 0x4542d28633045e 0x11473f80a304e6 0xdc00c8075014e 0x46442a40a78012))) (q (q (w 0x28c13980a70eaa 0x2401b80191cfe 0x4b4022866300ea 0x11141a68cc88033) (w 0x9640758c52806f 0x197412340198032 0xcd405b40198032 0x25ac0c3404593da)) (q (w 0x28e6e8882e80eb 0x42053c8b91109 0x243e487d300b2 0x2de2cc813480b3) (w 0x3ae3fc87f30fd2 0x456004800713a9 0x646a686030869 0x12602487f28233)))) (q (q (q (w 0x50622d834d08ad 0x287c4c78a931a81 0x2d7c30182630166 0x1fc20bcc5190782) (w 0x6420c3c7f30b26 0x213c100831701b6 0x180c072859310ba 0x197c16c831504fa)) (q (w 0x5e44918b6b0d32 0x353412c898f000e 0x2b3c11783110232 0x2400c8725030e) (w 0x39610483c081b7 0x1c941e0820901b5 0x82419d40db8032 0xf043bf859310a2))) (q (q (w 0x5e632f80068233 0x6460048119131e 0x287c07a89130201 0xf04567822f0322) (w 0x180c06d80f90e4a 0xb8412440db8032 0x60404f41b98afa 0x180c6a680db0403)) (q (w 0x3a1c17840db8032 0x27f437b422f8032 0xd6c23f847106f6 0x243e4805909de) (w 0x2ce430489231d5e 0x11202cc259045e 0x92650f835b0736 0x1f4438d80bf1789)))))) (q (q (q (q (q (w 0x19fc63984b30986 0x5c3c786d0849b 0x9243e6824d03ca 0x36c3e980590e7a) (w 0x1f842be80090f92 0x3abc00c87d90fb6 0x8bc59c86091246 0x8bc757865f04b2)) (q (w 0x5540c9405984b2 0x79455a87cc83cb 0x22e43048b391246 0x1f4c74387e10afa) (w 0x1f2400c87d904b2 0x8be02c87db0012 0x8bc46d865f0fbd 0x1f6c00487c900b2))) (q (q (w 0x1ac0f4810080b3 0x90c3048ba683d3 0x16600c8acf00b2 0x8be00c88eb0225) (w 0x8ba092c0bf0249 0x27602c8019013a 0x2473f80190091 0xa0c228884e8093)) (q (w 0x27c1e0819d0b26 0x27473f80190092 0x6407281128093 0x80400480070ea2) (w 0x39c37c40498092 0x241e08010813b 0x67623f84ee81cf 0x122117c11900ad)))) (q (q (q (w 0x12673f80191d0e 0x2411281e901e9 0x27a0f4c0f90032 0x39fc00c8e870232) (w 0x39fc10080490012 0x4a024c0191d0e 0x97a009c0090032 0x116022819d0192)) (q (w 0x2f1423f80ab0139 0x96461484cd01d2 0x31f204ec0090fc6 0x113c04e87e90ede) (w 0x1cfc02287e51762 0x244009821312a6 0x12402c80db04b2 0x1fac3fc80190fe2))) (q (q (w 0x103c21840138012 0x1162f684cb0906 0x254c04f40e983fe 0x4c0ffc00f0233) (w 0x640c38e8704b2 0x116c62140138012 0x1f8c4f684ef0192 0x113c04e8e36844b)) (q (w 0x3741128bb1189e 0x4c048809f12a6 0x1240c387f90fd6 0x36c02c80191d0e) (w 0x113a04ec00904b2 0x1f945d881fd04e2 0x254c04e873f03ca 0x3a1c12c8091013e))))) (q (q (q (q (w 0x640c387f10fe6 0x4c00487eb0ff2 0x964004818703fe 0x5a2009c0191d0e) (w 0x2e9a048c0191d0e 0x874384409d8032 0x5a61e0819d01bb 0x103c34d8d610bb5)) (q (w 0x5944a080e90bda 0x3a466f876681d3 0x164c40583c10012 0x4c0858091013a) (w 0x6406d80590092 0x96400482ba81d3 0x3720c3c5930032 0x5a4491818701d2))) (q (q (w 0x42c048809d0b26 0x6402c80490026 0x244104851a8123 0x1a6400c809d0782) (w 0x27630f870a8123 0x3bdc49b8d930db5 0x116c24e83d107c2 0xd6c27780c90096)) (q (w 0x64004801113da 0x193c085801301b6 0x964304892300c6 0x16404882130092) (w 0x24402c82130a36 0x440ce809c8097 0x248c02588850ea2 0x24432782130c12)))) (q (q (q (w 0x12402c80090216 0x2da438140118026 0x164004819d0097 0x12a048c8570092) (w 0x15461480ff08fe 0x84c68687490122 0xd5452485931246 0x214442784d710ae)) (q (w 0x36c12c80090022 0x4c024801900b2 0x440c0813e8023 0x6045d340498032) (w 0x15600880190097 0x612048c25903c9 0xdb420d82fd17da 0x2ad4557867f0afe))) (q (q (w 0x3bcc048882916fe 0x640c0887f10d6 0x4400981fb0092 0x1d9c02a86091246) (w 0x44009805903f6 0x12a4615884480ab 0x39c3a880170e5e 0x182449180911046)) (q (w 0x21e40ec8a231586 0x240248055110a 0x3a1c02c80db04b2 0x6400881810026) (w 0x4600480111436 0x8ba009c0451281 0x6474380090402 0x4600882430c12))))))) (q (q (q (q (q (q (w 0x11600c8e870225 0x641358059040e 0x1560d8880a8093 0x46008865f0091) (w 0x12600c8e8700ae 0x15e00c80110322 0x15c00c80e50091 0x4412186090096)) (q (w 0x287c08040118032 0x12e529887c8093 0x305a02bc1d30631 0x7a41418a07042e) (w 0x1660088ce10012 0x116008865d0089 0x1cfc3f5821704d1 0x87c4cb409d8fc6))) (q (q (w 0x8fc07c88f90d76 0xa1411f809d00b2 0x114008801904b2 0x443318009000e) (w 0x5540a7896c8033 0x4432e8018808b 0x6627d84348023 0x2efa02cc0110eb9)) (q (w 0x2704390409d8392 0xc604876281b7 0x2434c8761124a 0x2ca06dc0db02ca) (w 0x13b2059c9ed0686 0x123a06ec0110012 0x39606d80090412 0x252073c5d31251)))) (q (q (q (w 0x2432f80071cce 0x39402c8cb3012b 0x1646598b4681d3 0x39432f80ff8392) (w 0x40432f8c528203 0x3a607280e9032a 0x1d1c03381150b09 0x1c0a580cd12ca)) (q (w 0x39400482090cbe 0x268c6598243001e 0x4406d875d02e2 0x197c127406781d2) (w 0x19c02480e50012 0x44074875d02e2 0x12432e826e8093 0x1cfc73388e08093))) (q (q (w 0x19e00480070ea2 0x1640248cb315de 0x3a2c56140cd825a 0x5dc004801111ea) (w 0x122066c0cd0092 0x19e0668cb300ce 0x1240668cb315a5 0x36e63688e8819b)) (q (w 0x19e0338011019a 0x1cec733872d0e99 0x2400380490022 0x1ef42d18128819b) (w 0x2e5a072c0490022 0x12f4072c0e50022 0x21d406980ac81d3 0x4406d80e90b46))))) (q (q (q (q (w 0x33407280670092 0x1eac3e188e080cf 0x2bba066c0110012 0x95c02481bf0672) (w 0x19c0418b2881b7 0x95a041c0db04ae 0x204a072c05915de 0x248c06d80e50206)) (q (w 0x74449880590106 0x36e52d87f88107 0x743bf40e98fe2 0x12402580830092) (w 0x7602c8cb30106 0x742fb81bd1849 0x7603380830a32 0x16412b8c0515dd))) (q (q (w 0x26dc04f401d803a 0x1240668bc68097 0x15940198011003a 0x7427880670022) (w 0xcc32d87be8067 0xce02480110f52 0x1245e488e10d31 0x7433180331966)) (q (w 0x55460581928067 0x19c02485fb1246 0xf8a041c03304ae 0x198c44181fb1816) (w 0x20c3ef87c50fee 0x44004801d0066 0x2ba200ec2570092 0x34bc33e8aef07e6)))) (q (q (q (w 0x92c03340338756 0x743ae80330cc6 0x44004806704ae 0xce6da87c6803b) (w 0xfe01f83f115d1 0x1d82033c7990e99 0x12602480091a36 0x178c034805f0245)) (q (w 0x6e202fc0310fce 0xeac01f4069848a 0x20e13a8242807f 0x197c004848f0091) (w 0x33600e865d003a 0x1eac3d480330f81 0x112019c0110012 0x197402440458aae))) (q (q (w 0x331c5cc4049803a 0x3e43b18d2f1262 0x124008875d0cbe 0x76004801d019a) (w 0x2409685250cd1 0x2402e8bc88093 0x16400e80490782 0x5c1b040498a36)) (q (w 0x7400887c701ba 0x1f410140178092 0x33630088b880bb 0x376024801118d9) (w 0x30245ab81250dc1 0x1f5c40f83d70ace 0x7404e86051dbe 0x12406e892304d6)))))) (q (q (q (q (q (w 0x3acc601881e8203 0x40404e86051dbe 0x27606e8923003a 0x16404e81711a61) (w 0x272204ec01d01ba 0xcc04e40dd803a 0x740e587cc8067 0x12460580168203)) (q (w 0x274080826a802f 0x42e3e585248203 0x1f840858a810fb1 0x36d476c410b87ae) (w 0x42c03e8aaf0227 0x99c01981010092 0xce04e801704d6 0xac07a812b1625))) (q (q (w 0x10e408983bb0046 0x42c1eb81fb0012 0x4045ef80dd0092 0x5c491826b04ce) (w 0xcc04e801d1ba2 0x24c434c8101155e 0xae07f865f002f 0xce5ef8095002d)) (q (w 0xcc024caef00b1 0x5c32f802b180a 0x95c33e80588057 0x5e00b865f0056) (w 0x1c00789651775 0x1c00e89690012 0x1e02480170012 0x2f22015cdd10105)))) (q (q (q (w 0x1d7437986f111de 0x5c003865f0022 0x323c0bc8740800f 0xce00380170012) (w 0x20442fd8233087d 0x5c003801d0486 0x35dc06288088093 0x1bec5ca80230086)) (q (w 0x90c07c80030236 0x10e3fd83330672 0x8c02cc16b03b9 0x1745ca8d2904ee) (w 0x2a202ec2a100fa 0x1724401407d817e 0x36dc4054083823e 0x31402685cf1026))) (q (q (w 0xce403e88010106 0x1fec19a8333066e 0x17437d811f1006 0xcc021804917be) (w 0x1f2c406801d0466 0x3e412180110eba 0x1c00b80090fc6 0x10c024805d1932)) (q (w 0x1f8c40682330066 0x5c07c875d000e 0x1e00e80110012 0x1a4a00bc1a30f11) (w 0x392019c76b0112 0x1ed2021c0070cba 0x7c3a040498212 0x443d7801d191e))))) (q (q (q (q (w 0x10c40180090fc6 0x18842d08bbe8013 0xccc19c80c51012 0x743fd80110f5e) (w 0x74019401f8086 0x1ebc5ef8c0b1246 0x169400480430022 0x10c00e87fb003e)) (q (w 0x20445da8a708067 0x302c49180330aae 0x1c00f85a50012 0x743fd80110f5e) (w 0x1e00386630086 0x55410540098562 0x1a008c007071e 0x39cc0c4401d8432))) (q (q (w 0xce5a88006803f 0x1a021c239000d 0x304003404d82a6 0x1f6061800680bb) (w 0x1a041c2c5000d 0x2f400340898582 0x2761748006812b 0x1a054c2c9000d)) (q (w 0x8ec00340bd859e 0x3065088006817f 0x24ba061c2ed000d 0x25c400340dd8012) (w 0x3d6507800681cb 0x1a07fc5ef000d 0x1ac40034101834a 0x42e11a80068213)))) (q (q (q (w 0x1a089cd21000d 0x3464003411597f6 0x47e0d780068237 0x1a091ca7d000d) (w 0x2984003412583c6 0x4fe5b180068257 0x1a0a5c1eb000d 0x1094003415383da)) (q (w 0x5ae14b800682d3 0x1a0bcc1f1000d 0x2400d412f825e 0x61645580068037) (w 0x1a0c3c79b000d 0x294003418983f2 0x6461088006814b 0x1a0d2cbdd000d))) (q (q (w 0x63c00341af8436 0x6c66318006831f 0x1a0dcc221000d 0x1f7400341bd98a2) (w 0x35e06b8006837f 0x1a0e4c20f000d 0x9400341318262 0x65e0cb8006804b)) (q (w 0x1a0e5ca5d000d 0x57c00341d18456 0x1e11e800682bf 0x79a002c0090009) (w 0x4f400f40098306 0x60e47a8434803f 0x23ac50b8e0d0a89 0x7e00f813d0a2a))))))))) (q (q (q (q (q (q (q (q (w 0x62050cb3d0141 0x240461d401991fa 0x14544758019017e 0x6609e801f11fa) (w 0x2fe14f81470149 0x23ac0a3c047013d 0xbda0e9c13d11fa 0x74c08a8adf02b6)) (q (w 0x6405f815102d2 0x7c037813d0a2a 0x7e47a82a68033 0x3b9466d85e11315) (w 0x199409482a91d5a 0x7e02e801f0032 0x145c0b585bf0331 0xb9a094c0f70032))) (q (q (w 0x2f402e818902de 0x8340cc416b8152 0x724094816b0086 0x146a021c0f70032) (w 0x5ae00481299872 0x3dc668801f0065 0x23f4487401f8086 0x10e47a80430313)) (q (w 0x620e9c0d50445 0x23e2021c0430cba 0xb9c05441d98cc2 0x5a40cc80f10216) (w 0x42e037804d0386 0x34e15480d30dfd 0x5a60c384fb0a89 0x6432e810b01a6)))) (q (q (q (w 0x6bc21a40198086 0x34e64185170087 0x640268dd70305 0x2f647f80bc8217) (w 0x6ac18d41838216 0x2a20d5c10b0cd2 0x6ac21a41c391fe 0x30e44cc41ab91ea)) (q (w 0x63e0558dd7031e 0x776070802303a1 0x4bc39f41e38156 0x6ac0c781e3166a) (w 0x6ac47e80190306 0x34e47a80d2825f 0x17d20c7c155035d 0x70c044858b034a))) (q (q (w 0x4bc069818f0a2a 0x34e0c180190216 0x24c2085c1550201 0x39cc02140d381a6) (w 0x10e00c8c830a2e 0x2ac0ee80d9164d 0x36600c804d017a 0x115c3ba80611289)) (q (w 0x1874010858d0012 0x1e1406880cf0186 0x31c2ec85dd180e 0x3fc05e81c30112) (w 0x36428a81510043 0x10e06980190086 0x160420e850109d5 0x1846eb827880c3))))) (q (q (q (q (w 0x10e00c8043027a 0x264c5c5813503dd 0x34c00c8661021a 0x146c021800f1c1a) (w 0x3c2c26a80fa8087 0x10e00c8043107a 0x18602681e30179 0x1cfa044c16f02f1)) (q (w 0x1d5c0448b3502c2 0x10c3c480610e76 0x23e2030c0430cba 0x10c030866501fa) (w 0x145c0804061809a 0x64030810a8113 0x544141812080c3 0x27c154866519b6))) (q (q (w 0x640308dd70086 0x5d409a40c391ea 0x18406187b50f8e 0x10c32e88f50032) (w 0x10c0e481d3110e 0x6450640c380c2 0x23d403080c30606 0x68c021c0430cba)) (q (w 0x56021801510aa 0x47a030c65d035d 0x320c0a340c382ca 0x197428b806111d6) (w 0x29200ac019002a 0x3040be8795052a 0x540c34019817e 0x287c0e840158086)))) (q (q (q (w 0x7c0d680438112 0x23a409380150262 0x4c400f80431906 0x4c40d6401f802a) (w 0x145409b86a08087 0x5400f807d003a 0x7c1818c3a803f 0x5403e801d0262)) (q (w 0x5403e801d11fa 0x31e0988c3a803f 0x42c02682150029 0x7c02180cf803e) (w 0xc0c06340d1802a 0x375c00a80cf01a2 0x24c200fc0cf003e 0xc0c50640c7837e))) (q (q (w 0x7e00b801e819f 0x23f42e3865d11d5 0x54008801f0262 0x5403e801c8023) (w 0x34e09885c681a3 0x440688303002a 0x39a008c0d111fa 0x3460988a1f02be)) (q (w 0x3834068801d019d 0x7600880150262 0x33e50f83ab0321 0x3b9c75687a51dc9) (w 0x301c098892301a6 0x33c28a82150106 0x25405580110262 0x375a00ec015003a)))))) (q (q (q (q (q (w 0xeac50f801d0322 0x27a00ec0150022 0x224080865d0b8a 0x440988e0d003e) (w 0x74093801d002a 0x7600a81311c1a 0x7432e813d1bad 0x6f2008c011003e)) (q (w 0x49a00ec15111fe 0x26c464180610086 0x662021c1310a2e 0x10c08a8c6f038e) (w 0x4c44618151052a 0x7c008801d017e 0x54405e4011802a 0x7609d8010802b))) (q (q (w 0x62200fc6290ff1 0x4432f801d11ea 0xbe01787f68087 0x10a030c65f0021) (w 0x18400e88eb02d2 0x1dfa008c0110cc6 0x4f466884290272 0x10e3598010803b)) (q (w 0x1c82030c15d02d5 0x3c403040418082 0x7400a80ab03b6 0x3540cc401d82a2) (w 0x7402186651676 0x1c5200ecc5302a2 0x740aa81710a7e 0x5743ca40618022)))) (q (q (q (w 0x13406085191566 0x136008801d00c2 0x1340b1815519b9 0x4400e806102e2) (w 0x1c540aa8108809b 0x76008801d009a 0x1efc3e382510f69 0xca026c6031ce2)) (q (w 0x98c042403382a2 0x9043a740619652 0x1d443ab8b4f0e92 0x136026809e8107) (w 0x4fc0ad866105ed 0x1845b0408980ba 0x4f428c8cd10112 0x2ac0a88011003a))) (q (q (w 0x222030c15d0066 0x321c1de408982ba 0x146c3bf8a63070a 0x4406e876b029e) (w 0x14641e0804d017b 0x2246418061031e 0x13600e81510066 0x2606181650011)) (q (w 0x74004865f03b1 0x224641813d15d6 0x13412186010066 0x260ae801d02a2) (w 0x6e4aa801b1899 0xbdc02e81550041 0x7433088ff0152 0x44004819702b6))))) (q (q (q (q (w 0x2f2010c151002a 0xbdc0e1404d82aa 0x6640bf804080c3 0x74330804d00c2) (w 0x54400a8011032e 0x1e0048021000e 0x3fa00dc01b1245 0x2400e800702aa)) (q (w 0x2fd2003c01d0cba 0x1bc0a9814b0226 0x14640d889c68013 0x4ac05f81630012) (w 0x29414a816d0032 0x1c008801d02e2 0x4a432f81e08013 0x2405582a100de))) (q (q (w 0x74052829502da 0x1e008800702e2 0x1c098815b0049 0x57403040098022) (w 0x5404a815b02a2 0x1c02186610023 0x2432e8c52800f 0x265698007800e)) (q (w 0x9f413040199ce6 0x2d04003401d845a 0x9613687bc8043 0x24f2020c28300ad) (w 0x190a021c0070382 0x273c25c866f05c2 0x38c00e80b9015a 0x104021884101c2)))) (q (q (q (w 0x21dc2f085171c0a 0x1c2d1877910b2 0xfcc3d6401d9ce6 0x1a020c3d106ea) (w 0x2ecc0564043811a 0x7ba021c0430cca 0x62026c6270cc6 0x197400c40578cca)) (q (w 0x1844fc887480c3 0x72044c0570fde 0x2240fb809f03aa 0x1d3400c8e73000e) (w 0x18443a80570fde 0x94739800704da 0x1c5a08e73000e 0x10c00cccb11ce6))) (q (q (w 0x6600c8665009a 0x640bb8e73083d 0x2cc7624019800e 0x960c98006803b) (w 0x992021c0790a85 0x180c4f2882f03ae 0x186571800680af 0x107a03cc8b9000d)) (q (w 0x1c6e880898c06 0x1fe425387e4811b 0x23400386650c06 0x12bc24d8da28153) (w 0x2641a1838d0d1a 0x2f0c18c40999052 0x206425c864305be 0x26440b87e70cc6))))))) (q (q (q (q (q (q (w 0x20a43b4881b000e 0x2c1407080ab0792 0x1ac03680770dfa 0x19242d28e6101c6) (w 0x1c32e80a90112 0x1de28d808d0032 0x20ba046c6270145 0x1dc01a88290c4e)) (q (w 0x19740464099800e 0x1dc00380351052 0xd404688288147 0x19e2046c077000e) (w 0x23404c81d50cca 0x1c03b80350146 0x319c00340778a36 0x1dc6688603011b))) (q (q (w 0x180c053800680ef 0x216c38540999962 0x22bc2e187f3033a 0x1c41785990fe6) (w 0x170a051ccb10c06 0x442012c519004a 0x2cc028805780ae 0x6403b8007044e)) (q (w 0x5540e240a78046 0x117c19584468153 0x214434f84b919da 0x180c05a865f0002) (w 0x1e040038031005a 0x37c422840700f6 0x2cc491807b0152 0x2242cc87f3115e)))) (q (q (q (w 0xeac301852b000e 0x28c01180991962 0x1c100801900ee 0x3bfa000ccb10c06) (w 0x13bc428845b0086 0x2242cc85c3044e 0x9404c80070cc2 0x116c4f4870a804b)) (q (w 0x2a62016c4ef00a2 0x2f94428802d1e1a 0x220c05488450cce 0x1c33080890b32) (w 0x9401180990c06 0x80400c80770002 0x600386031962 0xa040368a210009))) (q (q (w 0x1fe442588571116 0x163c5886b07f6 0x38c03689bd0e1d 0x330c20c811113ca) (w 0x13bc32e845b000a 0x180c3fa822706b6 0x1600c80770002 0x15a40a2895f0335)) (q (w 0xfcc1f2889d0116 0xe3c1f580731996 0x1600285c2804b 0x1dc00c8acd014d) (w 0x9402b402d8046 0x1dc00c80070cc6 0x222a012c02d0046 0xc63fc8857070e))))) (q (q (q (q (w 0x1fa43f58e450fed 0x20f41c388488087 0xf2c1c18ce480a3 0x10601380230082) (w 0x101c02089f91a6d 0x198c018804300a2 0x248c03d865d004a 0x1404481d5005a)) (q (w 0x1dc0008cb1000e 0x38f2002c0010cca 0x26dc3f8802593ae 0x38c076859f03aa) (w 0x19740c9892300f6 0x433180070a32 0x199400c8077000a 0xe5400340018002))) (q (q (w 0x1d74000851a800b 0x6644088b88003 0x2abc152806b0281 0x22e2016c3d715c6) (w 0x16405240318c4e 0x1faa020cceb04f6 0x1463f987e5005a 0xb402bc9851391)) (q (w 0x1552016c7e50fd6 0x106c2bf818b06da 0x127436f89ff197a 0x219c42a83d719d6) (w 0x334404f85f710fa 0x6600c852b03f6 0x1060fd80350081 0x7ec732806919d5)))) (q (q (q (w 0x37440208bc880b3 0x1ce6e8805880d3 0x20a403787e51042 0x1c306852b0ed2) (w 0x4f4003800100d2 0x146028805680d3 0x17fc3bc807310ed 0x33446e8809f1d36)) (q (w 0x1bc306806900a2 0x4f466880070002 0x1bc00c802c80a3 0x1445a38cd11ba2) (w 0x33440038dd10002 0x32c3854019827a 0x21841ea846708b6 0xc543f9402d90a2))) (q (q (w 0x204385405180de 0x21841ea8467005a 0x142016c851009e 0x1e04430802d14de) (w 0x1bc3f981f7110a 0x115a027c823000e 0x11fc17580810a72 0x14402d870a80a3)) (q (w 0x7dc027827b014a 0x1e04430800703ea 0x1bc3f988851046 0x34016404f90a2) (w 0x208c3c08007009e 0x16c441a400d910a 0x1432016c8791ba2 0x33440038dd1001a)))))) (q (q (q (q (q (w 0x13e15c8882801b 0x400c802d001a 0x3609e80071ba2 0x20cc41d876d00b1) (w 0xb632f800c8033 0x1bc3f2897f117d 0xb409e8cd1000e 0x16444540518002)) (q (w 0x27c2fb887d0f0e 0x14ac0288cd11ba2 0x2d1c016813d000e 0x33440038dd1005a) (w 0x197c027402d827a 0x3401680071ba2 0x2a043ab400d827a 0x4f43a787490e1a))) (q (q (w 0x1d44000806f0e7e 0xb632f8007001a 0x374401682b90ea9 0x1974003800d027a) (w 0x2c26d8006801b 0x1d5a006c76b001a 0x12f4006402d8c4e 0x217c618404f8002)) (q (w 0x1c0fd8019000e 0x2f242ff86010c1a 0x248a00cc6990a32 0x180400c80230166) (w 0x40068525009e 0x6602780470cba 0x197400c8eb5000d 0x64005804e8033)))) (q (q (q (w 0x5e09d80168017 0x11e0038eb50015 0x400b8d630019 0x178446e40178032) (w 0x21f443f8b7509de 0x3400b85191a7e 0x2c2cf864f0032 0x3dc6574017800e)) (q (w 0x10c3fc404f871e 0x249408189308087 0x6402786631246 0x1dfc0068017008e) (w 0x2e003800b0b3e 0x116c20c81490c31 0x1d541ad84ef1986 0x39140278746802f))) (q (q (w 0x1d242fb80170e8a 0x198c3aa875713aa 0x2c39f813d0cba 0x5e006800100de) (w 0x5c3a685a30f31 0x40058cb3000e 0x11dc6238082802f 0x1bc2778ec5003a)) (q (w 0x400b85190016 0x16c43a24019801a 0x2c3a7859f0032 0x12f200cc017000e) (w 0x3432e87550bee 0x2c00b874f0b3e 0x19c0008019000e 0x2c00b874f0b3e))))) (q (q (q (q (w 0x600380011966 0x40038cb10055 0x36026809e8017 0x90c3008007133a) (w 0x5e00586650002 0x169412186010019 0x400b830d07fe 0x90a005c0070016)) (q (w 0x123c000400d8ca6 0x1c569807f002f 0x249431382430c02 0xc467840198002) (w 0x90c300800704a6 0x3c0da401d8002 0x3322015c05d0002 0x12141ab802b0a32))) (q (q (w 0x7402e809d01ae 0x1bc00080f9000e 0x6433380190016 0x5dc0e28b8e8033) (w 0x180400380190a2e 0x2e00580010486 0x2c0038eb50019 0x198c00b400b8002)) (q (w 0x2e00586650016 0x1804002400d805a 0x2c00680010486 0x332002c0170cc6) (w 0x3bc412187570c4e 0x1400380010016 0x180403e8aa48003 0xcc03e8254800b)))) (q (q (q (w 0x18040d0400b8002 0x2e20f800b0002 0x34ba006c0071d6a 0x1412140178072) (w 0x432e8aee8033 0x2a00ec033001a 0x248a015c007023a 0x1e3461880450206)) (q (w 0x5740ad814f0d26 0x1f4498815502b2 0x1c2d1801d0002 0x2e006802b0016) (w 0x25400c85a5046d 0x2c0008007002a 0x3e400b80f2801b 0x2c00680c7002b))) (q (q (w 0x1bc019400d8002 0x29043c64017801a 0x25dc0aa857317e6 0x5440ac815d02b6) (w 0x403e8c83012a 0x3600b800d0cc2 0x5c006823f0009 0x4003800b0486)) (q (w 0x60088000800b 0x1dfc4928c690d31 0x2e07281230ec6 0x600286670001) (w 0xda002c0851405 0x248c00080070a26 0x2cbc3f2400d91e6 0x5e39f80118f56)))))))) (q (q (q (q (q (q (w 0x1be200cc17b0f11 0x33ac1804017802e 0xae0008186803b 0x1fac3f288890df1) (w 0x7600e8922805b 0xc637e82810f61 0x1c016801d00c2 0x1417f89230a36)) (q (w 0x7632e81e10002 0xbfc00e882d0019 0x173a002c001000a 0x16002800d8002) (w 0x7840038ceb002d 0x1745e2401d8d32 0x181c259887300ea 0x1f9437c87ef05ba))) (q (q (w 0x1a6439f87eb0f56 0x6a45f8402d8002 0x2b82019c41114da 0xcc6558b0f0502) (w 0xd4000806100d6 0x24645f34033800e 0x27c12d84d50f7a 0x7ec70280350066)) (q (w 0xce01880070d32 0xde37782810e75 0x1400e802d0066 0x78400b401d83c2) (w 0x1742bb86ec805b 0x32ac53688b708b6 0x1b43818711013e 0x21b43ae806b0002)))) (q (q (q (w 0x1c7028d09000e 0x107403682648067 0xe637e87b11a76 0xce28d80070066) (w 0x74019865d1751 0x1c002802d03c2 0xc5431e8a78803b 0x206437e88291196)) (q (w 0xce0038e0510da 0xcc39d81070e99 0x18401b4033800e 0xbfc70680330062) (w 0x784016801d1246 0x1a00ec005000e 0x297c3ae4017802e 0xe4003803509ee))) (q (q (w 0x146c0028017000e 0xb432f8ba8805b 0x35aa016c01d002e 0x197c191802f020e) (w 0x90c3ae82ff1c1a 0x1400e802d001e 0x1a62002c02b000e 0x78400b401d99d6)) (q (w 0x18244c680e2802f 0x1c4478544805b 0x1edc48c8b16805f 0x7ec43187bf0f8e) (w 0x1c3a018c0070d32 0x1d7401a85fd0a1e 0x1c018865d1306 0x21445b4031805e))))) (q (q (q (q (w 0xde60986988067 0x1bf400b81e1000e 0xc44a7865d0f62 0x5c0f08005005e) (w 0x2b8c53588ca805f 0x27a018c007111e 0x296c3ab403992de 0xbc00380050e9e)) (q (w 0xc8455a8698808b 0x259c3ab865d000e 0x1d243a18005008a 0x18200bc02f002e) (w 0x1eac3f2802f94be 0xbe017875c808b 0x27c05580331bad 0xbc3d88a5f0612))) (q (q (w 0x1c002888f0002 0xce54a8006805f 0x1d72008c011000d 0x197c4a740338066) (w 0x1bc401780110066 0xc40224011802e 0xb400882ff000a 0x1c008892305fe)) (q (w 0x1fc45c287f88023 0x1824003888f005b 0xbc0828038805f 0x44121875d0c12) (w 0x460038005111e 0x1bbc0038c130375 0x3a4c297402f8e76 0x1cfc39d802f0486)))) (q (q (q (w 0x1444780170022 0x2f12002c02b000e 0x492008c07d1b8a 0x5e0038727012a) (w 0xbe3f880db000d 0xc63818c130f6d 0x1c3b1800f0039 0x4008401d8646)) (q (w 0x3c6754011801e 0x182c53782288067 0x1d6c3dc87c70092 0x1c6e882810516) (w 0x434c800f0866 0x1c4427e8708808b 0x1c0088033008a 0xc429586990c1a))) (q (q (w 0x4f434c800f000e 0x3c5ac80050ec6 0x4600387630d32 0x4d2018c07d074d) (w 0xa045fc87111d82 0x443ae80310066 0x37443b180050d32 0x46000813d000e)) (q (w 0x25ec37a896f0a5d 0x1edc568852e8063 0x1ec4535852e8067 0x1e8a018c0330062) (w 0x5c0188dd11cae 0x1c6e8813d000a 0x74008c0111246 0x5c4798544802f)))))) (q (q (q (q (q (w 0x1c6e8813d0022 0x462940118cba 0x197c008c011002f 0x7400c8006803b) (w 0xc600886630033 0x2122022c07d0175 0x27dc315881700e2 0x39fc04f8243124a)) (q (w 0x39fc3c880071c0a 0x1142e780071c0a 0x4400280010062 0x1d72018c75d003a) (w 0x2ec3b186f1006e 0x198c002807d000e 0x23cc50640058022 0xc44478019001e))) (q (q (w 0x198c00e8005000e 0x1600081870022 0x254c3c9825d0fd1 0x1be43d587f30fd6) (w 0x61c49180070e7e 0x1fda008c001000a 0x1be43d587ef0a3a 0x1eac2eb87ee8033)) (q (w 0x1a00ec001030e 0x28dc0c383ef0122 0x116c00089ed0192 0x712018c00509de) (w 0x254c01640378a26 0x304c72b88ca805b 0x11630480070302 0x248c30480398072)))) (q (q (q (w 0x1c00080370302 0xb400081870eba 0xdc0c081870062 0xb60038001000a) (w 0x1824022896f02e5 0x304c72e4045800e 0x5ca023c0071196 0x11e00380471956)) (q (w 0x1f043da87930f6d 0x734385404d8dea 0x4402680470b32 0x248c003851b0b9e) (w 0xc4016801b05fe 0x2832008c001030e 0xb400d80110302 0x40c380070062))) (q (q (w 0x450b40118cba 0x1fc400f801c805b 0x1efc52d87c68063 0x248c7068031008a) (w 0x5dc09e8515005a 0x440008187000e 0x2c9400e40318cba 0x1e4200ec0310022)) (q (w 0x116024800713e6 0x118c08b840d1941 0x8c37080478c7e 0x1c303885b0e6e) (w 0x12600081871d82 0x13dc3678023008d 0x40c380070e6e 0x40c380450092))))) (q (q (q (q (w 0x1260368790808f 0x1c02480b70f8d 0x40c38047161e 0x23c54c836a8093) (w 0x13ac760806d19d6 0x61c0238b0f0092 0x434c80050062 0x1c0088177003a)) (q (w 0x397411840478a36 0x1bbc57d873a8093 0x383402481fb008a 0x112024c00702ee) (w 0x1c0bb8001030e 0x1366098006808b 0x61c0228ec10eba 0x181c45c40458002))) (q (q (w 0x375c022873b0e9a 0x740248699008e 0x40c3800702ee 0x5c32e80310022) (w 0x8140c688548023 0x40c388f3021e 0x3452d87f0803b 0x61c00788f3000e)) (q (w 0x78432f87f90002 0x90c00380190022 0x78432f8001030e 0x167c51240198022) (w 0x1c006896f0e12 0x61c0f0865f001e 0x4400c81050002 0x341718d6a801b)))) (q (q (q (w 0xc8c3ae8243000e 0x61c00881e10cbe 0x3628d80190002 0xdc04f86290fe1) (w 0x1fe448487eb1bb2 0x61c3ae86090df2 0x464d48974801f 0x440268cab1171)) (q (w 0x182432e8007006e 0x3c01c80011246 0x248c304865d0cbe 0x61c3ae800703ca) (w 0x197475a8001000a 0x3a2007c017000e 0x61c3d587ef0c0e 0x3c29280070002))) (q (w 0x1c03e81248023 0x8200cc00d0a4a 0x149400780191bae 0x3b0402680108033) (w 0x3c00c865d0b02 0x61c3ae8001030e 0x7c0170002 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1589363),(1,1179664),(2,113262718353560),(3,1589294),(4,1080990367426232438),(5,1080992566315573403),(6,106665514090648),(7,106665514041376),(9,41376907147704256356204393895054917746),(10,8265073695708532654113),(11,2031810),(13,981902378725728288),(14,614088083032237617253068308511),(15,105561371533376),(18,5030616995676350311238299594129439),(21,1589431),(22,124259512541378),(23,1053948978318458944),(25,8634085132875542036567),(29,549501282785091631),(30,968387732358742135),(31,1013423728699359279),(32,5050773111519857428373076781039647),(33,74961665939342308432936992),(37,8634085099890730074159),(41,1040449725315358735),(42,128657961541743),(46,14698127515),(47,8214677974657163524731474645606415),(49,1121514517802959006),(50,1008913529519079457),(55,1581239),(60,106660816142449),(67,8302003214299754774583),(70,1053955575522476150),(73,136355549864131),(74,10671595675),(75,100063746400366),(77,4462667441652123926058495919726737),(79,8188248174),(80,9150602994486676570226),(87,963877530829176887),(88,995415378846400626),(98,1040455772025577518),(100,8523382168583600185458),(112,17594266632206),(113,17594266599438),(116,1053947873840332847),(117,8855419045660387180591),(119,8080367521303252688919),(122,124258908299378),(123,171),(135,12214804599),(140,7896071254739889537088),(141,16108052675),(146,128655880831023),(150,1925315),(152,14429708334),(153,72543150100180579761258528),(158,16108052674),(166,8634085138373972074527),(170,227),(171,14905419600110310195234),(178,113809185431598),(179,1117021362663121002),(192,131957099716655),(194,120410617757855),(195,1499250),(201,8523413693780991590447),(202,113812541005870),(206,1121523315238363289),(207,1085481322737287215),(211,1085460978416599086),(212,4442367672172428807261992662589454),(217,4442367672172428807261993669230623),(219,8302003214303781699735),(220,15772180526),(229,1040451373777248370),(231,127006680727599),(239,13087203431),(256,1080992561617616943),(281,16107815023),(287,15704383535),(289,704545),(291,1966315),(314,67077927714903),(333,1053962171786944566),(389,128655075270710),(403,563012083009642551),(415,123709488128120),(446,1080969473349263407),(462,3948040130970779901969),(500,65289927034748691030958154),(507,1085484072456175761),(513,8633940984702653956143),(520,120410953375858),(522,8634058069495463477280),(524,977399330331181209),(526,1035941176207663182),(553,118761685803158),(565,294653608033182348305372545055),(566,113813011087375),(589,927827290380312637),(590,53332220182560),(592,1035933479626268736),(605,3948040130970779901981),(614,616563963184649408843139489906),(626,391843406298734606),(631,127008090284239),(635,292751570045681678),(636,14630699118),(650,15705358563),(653,1294366),(658,16712032450),(662,35969601890166022993207310),(663,67077591982135),(674,15704440942),(683,136905372786883),(732,1035951623179362423),(739,1035945574254198894),(776,968391028141899890),(791,927848736225615887),(794,128657491779707),(831,508960090381475872),(844,1966192),(915,1008911880117485601),(942,1490998),(949,1687630),(964,2031736),(1027,119303521828896),(1073,294663884419202946561789394975),(1081,864776896872423488),(1116,67078129066031),(1119,67078128787503),(1125,549504033107746863),(1133,4464621008333423632416),(1145,136353804632183),(1146,136354878374007),(1147,119303521927200),(1150,1917051),(1169,1753174),(1179,1040449725382910154),(1188,14765744323),(1191,1117005969500332110),(1193,963875885588340800),(1209,14430003350),(1216,1116998272918937664),(1217,1117015865104982112),(1243,1053965465556877359),(1245,7600567523956274872380),(1261,563012083009683516),(1306,4390617853758443618327),(1325,68727396458543),(1333,128656685883470),(1357,977343248056573984),(1370,4169450602749730758703),(1377,864758206584176687),(1381,8634004073580612993071),(1384,128657893843040),(1389,132506252238926),(1393,355810211233259542),(1395,614085967264501865862003212471),(1413,3210026233039958564878),(1419,4612194984014522212400),(1464,5030631863654675029521305969221664),(1466,1044962122311327951),(1504,83015275634702),(1506,990912328974418034),(1508,1499200),(1524,85214298890254),(1531,391843406231584782),(1541,14429905055),(1566,927828394320977935),(1577,16644587634),(1590,14429708342),(1597,107214665932886),(1607,1008913531800895521),(1614,1049400840953536559),(1636,1040455772025569327),(1641,2474753587291223978450729214271520),(1644,136355146326136),(1658,8523391177432659148914),(1661,14497276099),(1663,123155771564063),(1679,4612194984015327404061),(1685,15705358447),(1695,128658296397871),(1771,15705260155),(1825,33551270455421024510140431),(1835,131957099815024),(1856,1117012566570098778),(1864,136351656673399),(1887,1117024661198004336),(1898,927827291655610446)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577932 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x4600a80950e4d 0x3c008865f002d 0x5c3308005001a 0x1f94439867e800b) (w 0x3e32e8016801b 0x2b0c0034011827a 0x3600687f2802b 0x18a4006819d0231)) (q (w 0x1fc42cf80050ff2 0x3632e80070022 0x17400084cd1789 0x1c00880e88033) (w 0x3400c89530043 0x1284010400d8fd6 0x6cc003400d801a 0x126c76a89ba8043))) (q (q (w 0x104434c80211042 0x6040028001033a 0x18242a24021800e 0x1c0c080211246) (w 0x248c0ce88188043 0x22e40fd803308d6 0x6040108ad110a2 0x1a010c005000e)) (q (w 0x197401040319196 0x9c00986ea8043 0x140008b0b0046 0x4c3714033800e) (w 0x18a427b8023004e 0x45718a6b0066 0x182404f8007000a 0x17407780070302)))) (q (q (q (w 0x8400c89230002 0xb42e340138cba 0x1c69f851511fa 0x1d74008800d0026) (w 0x140ce8132801b 0x4c00d80ea8027 0x1fac3f487f90972 0x232a009c00d000e)) (q (w 0x11ac3b540198036 0x67434c81fb013e 0x375c0038181000a 0x375c00381810032) (w 0x197400680130022 0x66250802e8027 0x1e4235803d0839 0x375c003869903f6))) (q (q (w 0x6c00440198032 0x340098dd70032 0x28d427b40098022 0x2632e80088027) (w 0x2ad400d819d0f61 0x1f043e3857d013e 0x167c14d87ab000a 0x197400380110f7e)) (q (w 0x296c02f852c8033 0xb7c170854b02ae 0x12e42be89db0b66 0x1d6c3e081fb0f8e) (w 0x1c2cf87b50f72 0xa6c00c865d0f7a 0x243d587b70f7e 0x2628d8011001a))))) (q (q (q (q (w 0x1c0c089810a89 0x74431894e801b 0x3447e80311d7e 0x52006c0070302) (w 0x60400489811bae 0x4a00cc011000e 0x218c0fd894f00a6 0x2dc401888f31d7e)) (q (w 0x24002800d0032 0x3600880070302 0x1c0c0810f0a89 0x3400487c50022) (w 0x336446d8e56801b 0x26dc0ea80248033 0x1ec07180150b3e 0x6e5f480ee802b))) (q (q (w 0x7600380111595 0x253c01a801b15c5 0x2447e8007003a 0x106200dc0010022) (w 0x400d84ef0192 0x100c003401b800a 0x1c721809e8043 0x26dc46540258506)) (q (w 0x38c0108789004a 0x6c49188f300f6 0x24008800711fa 0xc2c2cf80968037) (w 0x1c00d87bf0f8a 0x23200dc0090022 0x86008801b1bae 0x375c04f859f0829)))) (q (q (q (w 0x84277845b0096 0x4400d8dd7000e 0xfdc04d84188043 0x2b8c035861107d2) (w 0x7cc39986e90156 0xe1425d839d01c2 0x4003803508d6 0x9625c85fd000a)) (q (w 0x944a788f709dd 0x59c7408e910972 0x33d401089811306 0x375c00680010012) (w 0x10a006c0110036 0x3449188f3002a 0x6c6eb8009000e 0x1512006c75d0022))) (q (q (w 0x4447a80071a7e 0x23f2004c009001a 0x2428d400d8022 0x440a640098056) (w 0x1c11f809f0012 0x90c3ae86090022 0x40c3851b0012 0x5600f87f08013)) (q (w 0x1c32f86630031 0x4400a830b0012 0x6632f8008802b 0x100a009c37d0025) (w 0x5400880071302 0x554050401b8032 0x54100401f8002 0x440048663000e)))))) (q (q (q (q (q (w 0x7e00c801f11e6 0x253a00ec0150039 0x740b38e91162e 0x142434c83d103f6) (w 0x4400381430cc6 0x13bc058801b0032 0x7c004800508f2 0x13bc00e401f8002)) (q (w 0x76004800508f2 0x743ae86630025 0x11e4277801f187a 0x6c0048005000e) (w 0x6c00a8030800b 0x6400288f30027 0x143318180800b 0x160048011000e))) (q (q (w 0x440038d3f0025 0x146c002801911ea 0x1824006809e800b 0x2433181810eba) (w 0x1c00282430022 0x2c09240058056 0x5c2928005000e 0x19846294005801e)) (q (w 0xcf4000c001000a 0x1e19b8000800b 0x2004c3330001 0xcd4000400b8682) (w 0x200c67f81a8801b 0x400384b100ba 0x43c19f400f801a 0x2fdc00087fd117e)))) (q (q (q (w 0x12c4055874104b2 0x46000800d000e 0x1ebc0378d1f0fc5 0x91c40588fd0022) (w 0x1fec317800f1026 0x12cc3a082330d32 0x12c402e871f1292 0x3e00680070002)) (q (w 0x406280630125 0x1ff2008c00902aa 0x1ebc4098011064e 0x3c0dc80c51016) (w 0x55400480010d32 0x200431881ca801f 0x201c67d40138002 0xf5c01d82430ffa))) (q (q (w 0x10440840158002 0x1bc64787e319a6 0x200c1eb80150f5e 0x1d0411986990ff6) (w 0x56000800f0026 0x1c00081b708b1 0x96405780178012 0xcfa00cc0010026)) (q (w 0x43fe88b90bee 0x643d780f504ea 0x4c1198699002a 0x1c0aa8001001e) (w 0x4405787ae802b 0x3c0098015018a 0x55400480010466 0x1ff454d8cfa801f))))) (q (q (q (q (w 0x4b400040158486 0x4c04387fc8033 0x340038001030a 0x9d407a401b8a5e) (w 0x7663687af0ffa 0x434c80151005 0x1fec00982330a5e 0x1c000800f030a)) (q (w 0x4c119801b001a 0x34003800f030a 0x6140098233003a 0x40038155001e) (w 0x3d43d7400f801a 0x560ef80008027 0x407b85790c69 0x23f200dc155001a))) (q (q (w 0x8cc04f80010236 0x40078809002a 0x20043158812801f 0x155c57381ce803b) (w 0x2c00280090002 0x69c0014005800e 0x2e00c88fc8007 0x144048015117d)) (q (w 0x2c00787fb0ffa 0x180400940058002 0x55400380010c12 0x2c45f87fa8027) (w 0x1600080050026 0x27a00fc013013d 0x202c2ce80218016 0x9600087fb0032)))) (q (q (q (w 0x90c3a08bc112e5 0xa013c0010ffa 0x3c3fd80230052 0x382001c0f70002) (w 0x12c4055805d19fe 0x9a007c007001a 0x2c0028003003e 0x1fec00c880b0b3a)) (q (w 0x3322001c0010e82 0x942dc85f701ea 0x55400187fd067e 0x7c0008009000e) (w 0x64405859d0016 0x5a002c0010ff6 0x1ff401285b9018a 0x55400480050006))) (q (q (w 0x1674005801f0002 0x43fd80191016 0x31ec66488088007 0x55400180150026) (w 0x2c04f80010012 0x6440587fb0b3a 0x7c3fe40058002 0xc0028131002f)) (q (w 0x2c00c880b0b3a 0xeac001c0010ff6 0x4007801c800b 0xc0cf8000801f) (w 0xf4464e8bc8803b 0x202449b819316ea 0x1d0400788b9002a 0xc3fe801d0d32))))))) (q (q (q (q (w 0xfc000800d02aa 0x82007c0030002 0x4c00e86990b32 0x24001846d001e) (w 0x61427c400f801a 0x168c00a8007001a 0x1ff460581931012 0x5540008003001e)) (q (w 0x167c00c880a803b 0x74009809f0002 0x3400781850036 0x6540014007800e) (w 0xa007c0070002 0x6e0068009079e 0x340018009078d 0x76007851a801b))) (q (q (w 0x59200fc0230035 0xe00d8003000e 0x114a006c3d10019 0x1274071845b00d6) (w 0x7400080651006 0xc007800d003e 0x2c0008017001b 0x31427287ae802f)) (q (w 0x343fe80171a56 0x400f801d00ca 0x640aa80070012 0x2b6a001c00f0006) (w 0x160018001000a 0xc00c80550001 0x202400a809e8007 0x400787fd0022)))) (q (w 0x1400380030016 0xc01040018026 0x2 0x0) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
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
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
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
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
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
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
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
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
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
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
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
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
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
  intro h67 h69 h73 h95 h126 h128 h136
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u136 := posOk (f:=f) (i:=136) ((endpointIff z 7 (by decide)).mpr h136)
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
  have u206 := (R u136 Z3392 136)
  have u211 := (R u136 Z3395 136)
  have u213 := (R u136 Z3397 136)
  have u215 := (R u136 Z3399 136)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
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
  have u140 := (R Z3436 u212 212)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have good : Claims4 f s2577932 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4084,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1197,Z2063,(R u63 Z3030 63)⟩,⟨⟨Z548,Z4162,Z548,Z548⟩,Z1400,Z2262,Z3491⟩,⟨Z781,(R u63 Z1566 63),(R u128 Z2475 128),Z3930⟩,⟨(R u18 Z971 18),(R u98 Z1841 98),Z2762,Z4009⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4109,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,Z1225,(R u98 Z2145 98),(R u128 Z3114 128)⟩,⟨Z613,Z1430,Z2307,Z3665⟩,⟨Z797,(R u128 Z1650 128),(R u34 (R u18 Z2561 18) 34),Z3949⟩,⟨Z1021,(R u98 Z1938 98),(R u63 Z2823 63),Z4029⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z4127,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,(R Z1286 u73 73),(R Z2192 u171 171),(R (R Z3199 u64 64) u190 190)⟩,⟨Z654,Z1479,Z2343,Z3866⟩,⟨Z820,(R u98 Z1732 98),(R Z2644 u123 123),Z3968⟩,⟨(R u82 Z1107 82),Z1988,(R u128 Z2903 128),Z4046⟩⟩,⟨⟨⟨(R Z484 u2 2),Z4145,(R Z484 u2 2),(R Z484 u2 2)⟩,(R Z1363 u155 155),Z2229,(R u128 (R u127 Z3297 127) 128)⟩,⟨(R Z748 u143 143),Z1515,(R u63 Z2390 63),Z3912⟩,⟨(R u82 Z907 82),(R Z1796 u67 67),Z2696,Z3986⟩,⟨Z1156,Z2031,Z2966,(R Z4064 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4092,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1205,Z2088,(R u63 Z3037 63)⟩,⟨⟨(R (R Z562 u67 67) u73 73),(R Z4166 u126 126),(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,Z1407,Z2270,Z3505⟩,⟨Z785,(R u63 Z1572 63),(R Z2483 u111 111),Z3935⟩,⟨(R u18 Z983 18),Z1880,Z2783,Z4014⟩⟩,⟨⟨⟨Z309,(R Z4113 u126 126),Z309,Z309⟩,Z1231,(R u98 Z2154 98),(R u63 Z3126 63)⟩,⟨Z617,Z1439,(R (R Z2323 u111 111) u125 125),Z3773⟩,⟨Z807,Z1659,(R u98 (R u82 Z2587 82) 98),Z3954⟩,⟨Z1051,Z1955,Z2859,Z4034⟩⟩,⟨⟨⟨Z380,Z4131,Z380,Z380⟩,(R u18 Z1306 18),Z2198,(R u63 Z3238 63)⟩,⟨(R (R Z669 u69 69) u73 73),(R (R Z1495 u95 95) u125 125),Z2359,Z3897⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1739 98),Z2652,Z3972⟩,⟨(R u82 Z1115 82),(R Z2006 u111 111),Z2922,Z4050⟩⟩,⟨⟨⟨(R (R Z510 u66 66) u73 73),Z4150,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,Z1369,Z2240,(R u128 (R Z3316 u126 126) 128)⟩,⟨Z752,Z1529,(R u63 Z2398 63),Z3916⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 Z1810 34),(R Z2722 u181 181),Z3993⟩,⟨(R Z1176 u95 95),Z2042,Z2989,Z4069⟩⟩⟩,⟨⟨⟨⟨Z185,Z4100,Z185,Z185⟩,Z1213,Z2102,Z3079⟩,⟨(R Z588 u140 140),Z1421,Z2283,Z3560⟩,⟨Z789,Z1617,Z2512,(R Z3939 u126 126)⟩,⟨(R u82 Z999 82),(R Z1900 u69 69),(R Z2805 u126 126),Z4018⟩⟩,⟨⟨⟨Z317,Z4118,Z317,Z317⟩,Z1259,Z2166,(R u63 Z3136 63)⟩,⟨Z628,Z1447,(R (R Z2328 u111 111) u125 125),Z3800⟩,⟨Z811,(R u34 (R u1 Z1669 1) 34),(R Z2616 u179 179),Z3958⟩,⟨(R Z1070 u69 69),Z1968,(R (R Z2880 u64 64) u184 184),Z4038⟩⟩,⟨⟨⟨Z402,Z4137,Z402,Z402⟩,(R u82 Z1323 82),(R (R Z2217 u111 111) u123 123),(R u63 Z3242 63)⟩,⟨Z707,Z1500,Z2370,Z3902⟩,⟨(R u82 (R u65 Z862 65) 82),Z1763,Z2666,Z3977⟩,⟨Z1133,Z2011,(R Z2938 u185 185),Z4055⟩⟩,⟨⟨⟨Z522,Z4154,Z522,Z522⟩,(R Z1388 u95 95),Z2252,Z3325⟩,⟨(R (R Z773 u95 95) u111 111),Z1540,Z2435,Z3921⟩,⟨Z948,(R u98 Z1826 98),(R (R Z2747 u119 119) u125 125),Z3997⟩,⟨(R (R Z1181 u95 95) u119 119),Z2046,Z3001,Z4074⟩⟩⟩,⟨⟨⟨⟨(R u1 Z211 1),Z4105,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1217,(R Z2116 u73 73),(R (R Z3094 u64 64) u188 188)⟩,⟨Z605,Z1426,(R Z2297 u173 173),Z3637⟩,⟨Z793,(R (R Z1631 u64 64) u160 160),Z2539,Z3944⟩,⟨(R u82 Z1009 82),(R u34 Z1917 34),(R u63 Z2815 63),Z4023⟩⟩,⟨⟨⟨Z335,Z4122,Z335,Z335⟩,Z1268,Z2178,(R u63 Z3140 63)⟩,⟨Z633,(R Z1469 u157 157),Z2332,Z3848⟩,⟨Z815,(R u98 (R u65 Z1695 65) 98),Z2630,Z3963⟩,⟨Z1076,(R Z1982 u167 167),(R u128 Z2896 128),Z4042⟩⟩,⟨⟨⟨(R u1 Z414 1),Z4141,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1341,(R (R Z2222 u111 111) u123 123),(R u63 Z3246 63)⟩,⟨Z721,Z1504,(R Z2380 u126 126),Z3907⟩,⟨(R u82 Z901 82),Z1780,Z2680,Z3982⟩,⟨(R Z1151 u151 151),Z2020,(R (R Z2960 u123 123) u125 125),Z4060⟩⟩,⟨⟨⟨Z530,Z4158,Z530,Z530⟩,(R (R Z1393 u95 95) u123 123),Z2256,Z3417⟩,⟨Z777,(R u63 Z1557 63),(R (R Z2460 u64 64) u176 176),Z3925⟩,⟨(R Z964 u67 67),(R u98 Z1836 98),(R (R Z2752 u119 119) u125 125),Z4005⟩,⟨Z1190,Z2055,(R u63 Z3023 63),(R Z4078 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73),Z4086,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73)⟩,Z1199,Z2064,(R u63 Z3031 63)⟩,⟨⟨Z557,Z4163,Z557,Z557⟩,Z1401,Z2265,Z3495⟩,⟨Z782,(R u63 Z1568 63),(R u128 Z2477 128),Z3931⟩,⟨(R u18 Z972 18),Z1852,Z2767,Z4010⟩⟩,⟨⟨⟨Z300,Z4110,Z300,Z300⟩,Z1227,(R u98 Z2148 98),(R u128 Z3115 128)⟩,⟨Z614,Z1432,Z2309,Z3670⟩,⟨Z804,(R u128 Z1651 128),(R u98 (R u82 Z2577 82) 98),Z3950⟩,⟨Z1023,(R u98 Z1942 98),(R u63 Z2824 63),Z4030⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z4128,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,(R u18 Z1297 18),(R Z2193 u171 171),(R (R Z3200 u64 64) u190 190)⟩,⟨Z660,Z1481,Z2345,Z3868⟩,⟨Z821,(R u98 Z1735 98),(R (R Z2645 u119 119) u123 123),Z3969⟩,⟨(R u82 Z1108 82),Z1991,(R Z2908 u119 119),Z4047⟩⟩,⟨⟨⟨Z497,Z4146,Z497,Z497⟩,(R Z1364 u155 155),Z2230,(R u128 (R u127 Z3298 127) 128)⟩,⟨(R Z749 u143 143),Z1516,(R u63 Z2392 63),Z3913⟩,⟨(R u82 Z909 82),Z1799,Z2699,Z3988⟩,⟨Z1158,Z2039,Z2969,Z4066⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4094,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1210,Z2091,Z3042⟩,⟨⟨(R (R Z564 u67 67) u73 73),(R Z4167 u126 126),(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,Z1411,Z2275,Z3521⟩,⟨Z786,(R u63 Z1573 63),Z2488,Z3936⟩,⟨(R u18 Z985 18),Z1881,Z2789,(R Z4015 u126 126)⟩⟩,⟨⟨⟨Z310,Z4114,Z310,Z310⟩,Z1235,(R u98 Z2157 98),(R u63 Z3127 63)⟩,⟨Z618,Z1442,(R Z2324 u111 111),Z3774⟩,⟨Z808,(R u34 (R u1 Z1663 1) 34),Z2594,Z3955⟩,⟨Z1053,Z1958,Z2862,Z4035⟩⟩,⟨⟨⟨Z386,(R Z4132 u126 126),Z386,Z386⟩,(R u82 Z1316 82),Z2200,(R u63 Z3239 63)⟩,⟨(R (R Z670 u69 69) u73 73),(R (R Z1496 u95 95) u125 125),Z2362,Z3899⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 (R Z1745 u66 66) 98),Z2654,Z3974⟩,⟨(R u82 Z1119 82),(R (R Z2008 u111 111) u119 119),(R Z2933 u185 185),Z4052⟩⟩,⟨⟨⟨Z512,(R Z4151 u126 126),Z512,Z512⟩,Z1370,Z2241,Z3317⟩,⟨Z755,Z1532,(R u63 Z2399 63),(R Z3917 u126 126)⟩,⟨Z917,(R u34 Z1811 34),(R Z2724 u181 181),Z3994⟩,⟨(R (R Z1177 u95 95) u119 119),Z2043,Z2990,Z4070⟩⟩⟩,⟨⟨⟨⟨(R (R Z189 u66 66) u67 67),(R Z4102 u126 126),(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,Z1214,(R Z2112 u73 73),Z3087⟩,⟨(R Z590 u140 140),Z1423,Z2284,Z3613⟩,⟨Z790,(R (R Z1628 u64 64) u160 160),Z2525,Z3940⟩,⟨(R u82 Z1000 82),(R Z1901 u69 69),(R u63 Z2808 63),Z4019⟩⟩,⟨⟨⟨Z318,Z4119,Z318,Z318⟩,Z1260,Z2170,(R u63 Z3137 63)⟩,⟨Z630,Z1455,Z2329,Z3816⟩,⟨Z812,(R u98 (R u65 Z1689 65) 98),(R Z2619 u179 179),Z3959⟩,⟨(R Z1072 u69 69),Z1974,(R (R Z2881 u64 64) u184 184),Z4039⟩⟩,⟨⟨⟨Z403,Z4138,Z403,Z403⟩,(R u82 Z1325 82),(R Z2218 u111 111),(R u63 Z3243 63)⟩,⟨Z713,Z1501,(R Z2376 u126 126),Z3903⟩,⟨(R u82 (R u65 Z864 65) 82),Z1769,Z2670,Z3978⟩,⟨Z1136,Z2013,Z2948,Z4056⟩⟩,⟨⟨⟨Z524,Z4155,Z524,Z524⟩,(R (R Z1389 u95 95) u123 123),Z2253,Z3327⟩,⟨(R (R Z774 u95 95) u111 111),(R Z1548 u126 126),(R (R Z2456 u64 64) u176 176),Z3922⟩,⟨Z950,(R u98 Z1827 98),(R (R Z2748 u119 119) u125 125),Z3998⟩,⟨Z1182,Z2047,(R Z3016 u126 126),Z4075⟩⟩⟩,⟨⟨⟨⟨(R u1 Z212 1),Z4106,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1218,(R u34 Z2128 34),(R (R Z3096 u64 64) u188 188)⟩,⟨Z606,Z1427,(R Z2299 u173 173),Z3639⟩,⟨Z794,(R u128 Z1645 128),(R u34 (R u18 Z2551 18) 34),Z3945⟩,⟨(R u82 Z1010 82),(R u98 Z1932 98),(R u63 Z2817 63),Z4025⟩⟩,⟨⟨⟨Z336,(R Z4123 u126 126),Z336,Z336⟩,Z1274,Z2180,Z3183⟩,⟨Z634,(R Z1470 u157 157),Z2333,Z3849⟩,⟨Z816,(R u34 (R Z1729 u2 2) 34),Z2636,Z3964⟩,⟨(R u18 Z1077 18),(R Z1983 u167 167),Z2897,Z4043⟩⟩,⟨⟨⟨(R u1 Z417 1),Z4142,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1350,Z2223,(R (R (R u63 Z3247 63) u64 64) u191 191)⟩,⟨Z723,Z1509,(R Z2381 u126 126),Z3908⟩,⟨(R u82 Z902 82),Z1789,Z2681,Z3983⟩,⟨(R Z1153 u151 151),Z2021,(R (R Z2961 u123 123) u125 125),Z4061⟩⟩,⟨⟨⟨Z531,Z4159,Z531,Z531⟩,Z1394,Z2257,Z3418⟩,⟨Z778,(R u63 Z1560 63),(R (R Z2461 u64 64) u176 176),Z3927⟩,⟨(R Z966 u67 67),(R u98 Z1837 98),Z2753,Z4006⟩,⟨Z1191,Z2056,(R u63 Z3024 63),Z4080⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z91 1),Z4090,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1200,Z2070,(R u63 Z3035 63)⟩,⟨⟨(R (R Z559 u67 67) u73 73),(R Z4164 u126 126),(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,Z1404,Z2267,Z3496⟩,⟨Z783,(R u63 Z1569 63),(R u128 Z2480 128),Z3933⟩,⟨(R u18 Z974 18),Z1866,Z2768,Z4012⟩⟩,⟨⟨⟨Z305,Z4111,Z305,Z305⟩,Z1228,(R u98 Z2151 98),(R Z3121 u123 123)⟩,⟨Z615,Z1437,Z2311,Z3706⟩,⟨Z805,(R u128 Z1652 128),(R u98 (R u82 Z2583 82) 98),Z3951⟩,⟨Z1038,(R u98 Z1943 98),(R u63 Z2826 63),Z4032⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z4129,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,(R u18 Z1299 18),(R Z2195 u171 171),(R (R Z3201 u64 64) u190 190)⟩,⟨(R (R Z665 u69 69) u73 73),Z1490,Z2356,Z3895⟩,⟨Z827,(R u98 Z1736 98),(R (R Z2646 u119 119) u123 123),Z3970⟩,⟨(R u82 Z1109 82),Z1997,Z2912,Z4048⟩⟩,⟨⟨⟨Z498,Z4148,Z498,Z498⟩,(R Z1366 u155 155),Z2233,(R u128 (R u127 Z3299 127) 128)⟩,⟨(R Z750 u143 143),Z1527,(R u63 Z2394 63),Z3914⟩,⟨(R u82 Z910 82),(R u34 Z1800 34),Z2700,Z3991⟩,⟨Z1161,Z2040,Z2977,Z4067⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4096,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1211,Z2093,Z3071⟩,⟨Z565,Z1412,Z2276,Z3546⟩,⟨Z787,Z1606,Z2499,Z3937⟩,⟨(R u82 Z997 82),Z1886,(R Z2801 u126 126),(R Z4016 u126 126)⟩⟩,⟨⟨⟨Z314,Z4115,Z314,Z314⟩,Z1239,(R u98 Z2160 98),(R u63 Z3128 63)⟩,⟨Z621,Z1444,(R (R Z2325 u111 111) u125 125),Z3794⟩,⟨Z809,(R u34 (R u1 Z1666 1) 34),Z2603,Z3956⟩,⟨Z1058,Z1961,Z2863,Z4036⟩⟩,⟨⟨⟨Z392,Z4135,Z392,Z392⟩,(R u82 Z1319 82),Z2205,(R u63 Z3240 63)⟩,⟨Z702,(R (R Z1497 u95 95) u125 125),Z2364,Z3900⟩,⟨(R u18 (R u1 Z840 1) 18),Z1746,Z2655,Z3975⟩,⟨(R u82 Z1120 82),(R (R Z2009 u111 111) u119 119),(R Z2934 u185 185),Z4053⟩⟩,⟨⟨⟨Z518,(R Z4152 u126 126),Z518,Z518⟩,Z1375,Z2242,Z3318⟩,⟨Z761,Z1534,(R u63 Z2401 63),Z3918⟩,⟨Z935,(R u34 Z1813 34),(R Z2726 u181 181),Z3995⟩,⟨(R (R Z1179 u95 95) u119 119),Z2044,Z2994,Z4072⟩⟩⟩,⟨⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4103,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,Z1215,(R Z2114 u73 73),(R (R Z3092 u64 64) u188 188)⟩,⟨Z594,Z1424,Z2285,Z3632⟩,⟨Z791,(R (R Z1629 u64 64) u160 160),Z2537,Z3942⟩,⟨(R u82 Z1007 82),(R Z1903 u69 69),(R u63 Z2811 63),Z4021⟩⟩,⟨⟨⟨Z320,Z4120,Z320,Z320⟩,Z1262,Z2173,(R u63 Z3138 63)⟩,⟨Z631,Z1456,Z2330,Z3823⟩,⟨Z813,(R u98 (R u65 Z1692 65) 98),(R Z2620 u179 179),(R Z3960 u126 126)⟩,⟨(R Z1074 u69 69),Z1977,(R (R Z2883 u64 64) u184 184),Z4040⟩⟩,⟨⟨⟨Z404,Z4139,Z404,Z404⟩,(R u82 Z1329 82),(R (R Z2219 u111 111) u123 123),(R u63 Z3244 63)⟩,⟨Z719,Z1502,(R Z2378 u126 126),Z3905⟩,⟨(R u82 (R u65 Z866 65) 82),Z1777,Z2671,Z3979⟩,⟨Z1139,Z2016,Z2958,Z4057⟩⟩,⟨⟨⟨Z525,Z4156,Z525,Z525⟩,(R (R Z1390 u95 95) u123 123),Z2254,Z3328⟩,⟨(R (R Z775 u95 95) u111 111),(R Z1551 u126 126),(R (R Z2458 u64 64) u176 176),Z3923⟩,⟨Z952,(R u98 Z1828 98),(R Z2749 u119 119),Z4000⟩,⟨Z1184,Z2052,(R Z3017 u126 126),Z4076⟩⟩⟩,⟨⟨⟨⟨Z287,Z4107,Z287,Z287⟩,Z1222,(R u34 Z2131 34),(R u128 Z3109 128)⟩,⟨Z607,Z1428,(R Z2300 u173 173),Z3641⟩,⟨Z795,(R u128 Z1647 128),(R u34 (R u18 Z2557 18) 34),Z3946⟩,⟨(R u82 Z1011 82),(R u98 Z1936 98),(R u63 Z2820 63),Z4027⟩⟩,⟨⟨⟨Z346,Z4124,Z346,Z346⟩,(R Z1282 u73 73),Z2183,Z3187⟩,⟨Z647,(R Z1471 u157 157),Z2339,Z3854⟩,⟨Z817,(R u98 Z1730 98),(R (R Z2641 u119 119) u123 123),Z3965⟩,⟨(R u18 Z1089 18),(R Z1984 u167 167),(R u128 Z2899 128),Z4044⟩⟩,⟨⟨⟨(R u1 Z420 1),Z4143,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1351,Z2224,(R u128 (R u127 Z3295 127) 128)⟩,⟨Z724,Z1510,(R u63 Z2385 63),Z3909⟩,⟨(R u82 Z903 82),(R Z1794 u67 67),Z2682,Z3984⟩,⟨(R Z1154 u151 151),Z2025,(R (R Z2964 u123 123) u125 125),Z4062⟩⟩,⟨⟨⟨Z544,Z4160,Z544,Z544⟩,Z1395,Z2258,Z3488⟩,⟨Z779,(R u63 Z1562 63),Z2472,Z3928⟩,⟨(R Z967 u67 67),(R u98 Z1838 98),Z2755,Z4007⟩,⟨Z1192,Z2057,(R u63 Z3025 63),Z4082⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z99 1),Z4091,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1202,Z2076,(R u63 Z3036 63)⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z4165,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,Z1406,Z2268,Z3498⟩,⟨Z784,(R u63 Z1571 63),(R u128 Z2481 128),Z3934⟩,⟨(R u18 Z981 18),Z1875,Z2776,Z4013⟩⟩,⟨⟨⟨Z308,Z4112,Z308,Z308⟩,Z1230,(R u98 Z2152 98),(R u63 Z3125 63)⟩,⟨Z616,Z1438,Z2320,Z3756⟩,⟨Z806,(R Z1653 u95 95),(R u98 (R u82 Z2586 82) 98),Z3952⟩,⟨Z1046,(R u98 Z1948 98),Z2829,(R Z4033 u126 126)⟩⟩,⟨⟨⟨Z353,Z4130,Z353,Z353⟩,(R u18 Z1303 18),(R Z2196 u171 171),(R u63 Z3237 63)⟩,⟨(R (R Z666 u69 69) u73 73),(R Z1494 u95 95),Z2357,Z3896⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1737 98),Z2647,Z3971⟩,⟨(R u82 Z1113 82),(R (R Z2005 u111 111) u119 119),Z2919,(R Z4049 u126 126)⟩⟩,⟨⟨⟨(R (R Z509 u66 66) u73 73),Z4149,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,(R Z1367 u155 155),Z2236,(R u128 (R u127 Z3300 127) 128)⟩,⟨Z751,Z1528,(R u63 Z2396 63),Z3915⟩,⟨(R u82 Z914 82),(R u34 Z1801 34),(R Z2721 u181 181),Z3992⟩,⟨Z1167,Z2041,Z2978,Z4068⟩⟩⟩,⟨⟨⟨⟨Z184,Z4098,Z184,Z184⟩,Z1212,Z2096,Z3075⟩,⟨Z575,Z1413,Z2278,Z3553⟩,⟨Z788,Z1607,Z2511,Z3938⟩,⟨(R u82 Z998 82),Z1892,(R Z2804 u126 126),Z4017⟩⟩,⟨⟨⟨Z315,Z4117,Z315,Z315⟩,Z1248,(R u98 Z2161 98),(R u63 Z3135 63)⟩,⟨Z622,Z1446,(R (R Z2326 u111 111) u125 125),Z3799⟩,⟨Z810,(R u34 (R u1 Z1668 1) 34),(R Z2615 u179 179),Z3957⟩,⟨Z1064,Z1962,Z2869,Z4037⟩⟩,⟨⟨⟨Z401,Z4136,Z401,Z401⟩,(R u82 Z1322 82),Z2211,(R u63 Z3241 63)⟩,⟨Z705,(R (R Z1499 u95 95) u125 125),Z2368,Z3901⟩,⟨(R u82 (R u65 Z859 65) 82),Z1751,Z2656,Z3976⟩,⟨Z1129,(R (R Z2010 u111 111) u119 119),(R Z2935 u185 185),Z4054⟩⟩,⟨⟨⟨Z519,Z4153,Z519,Z519⟩,Z1381,Z2250,Z3319⟩,⟨(R Z772 u111 111),Z1538,(R u63 Z2402 63),Z3919⟩,⟨Z940,(R u34 Z1815 34),Z2745,Z3996⟩,⟨(R (R Z1180 u95 95) u119 119),Z2045,Z2995,Z4073⟩⟩⟩,⟨⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4104,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,Z1216,(R Z2115 u73 73),(R (R Z3093 u64 64) u188 188)⟩,⟨Z601,Z1425,Z2286,Z3635⟩,⟨Z792,(R (R Z1630 u64 64) u160 160),Z2538,Z3943⟩,⟨(R u82 Z1008 82),(R Z1904 u69 69),(R u63 Z2814 63),Z4022⟩⟩,⟨⟨⟨Z334,Z4121,Z334,Z334⟩,Z1265,Z2175,(R u63 Z3139 63)⟩,⟨Z632,Z1457,Z2331,Z3824⟩,⟨Z814,(R u98 (R u65 Z1694 65) 98),Z2623,Z3962⟩,⟨(R Z1075 u69 69),(R Z1979 u167 167),(R (R Z2884 u64 64) u184 184),Z4041⟩⟩,⟨⟨⟨Z405,(R Z4140 u126 126),Z405,Z405⟩,(R u82 Z1331 82),(R (R Z2221 u111 111) u123 123),(R u63 Z3245 63)⟩,⟨Z720,Z1503,(R Z2379 u126 126),Z3906⟩,⟨(R u18 (R Z900 u2 2) 18),Z1778,Z2678,(R Z3980 u126 126)⟩,⟨Z1148,Z2019,(R (R Z2959 u123 123) u125 125),Z4059⟩⟩,⟨⟨⟨Z529,(R Z4157 u126 126),Z529,Z529⟩,(R (R Z1392 u95 95) u123 123),Z2255,Z3412⟩,⟨(R (R Z776 u95 95) u111 111),(R Z1552 u126 126),(R (R Z2459 u64 64) u176 176),Z3924⟩,⟨Z961,(R u98 Z1829 98),(R (R Z2750 u119 119) u125 125),Z4004⟩,⟨Z1187,Z2053,(R u63 Z3019 63),Z4077⟩⟩⟩,⟨⟨⟨⟨Z288,Z4108,Z288,Z288⟩,Z1224,(R u34 Z2137 34),(R u128 Z3110 128)⟩,⟨Z610,Z1429,(R Z2302 u173 173),Z3644⟩,⟨Z796,(R u128 Z1648 128),(R u34 (R u18 Z2560 18) 34),Z3948⟩,⟨(R u82 Z1012 82),(R u98 Z1937 98),(R u63 Z2821 63),Z4028⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z4125,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,(R Z1285 u73 73),(R Z2191 u171 171),(R (R Z3198 u64 64) u190 190)⟩,⟨Z648,(R Z1473 u157 157),Z2341,Z3857⟩,⟨Z818,(R u98 Z1731 98),(R (R Z2642 u119 119) u123 123),Z3966⟩,⟨(R u82 Z1103 82),Z1985,(R u128 Z2900 128),Z4045⟩⟩,⟨⟨⟨(R u1 Z421 1),Z4144,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1356,Z2228,(R u128 (R u127 Z3296 127) 128)⟩,⟨(R Z747 u143 143),Z1513,(R u63 Z2388 63),Z3911⟩,⟨(R u82 Z906 82),(R Z1795 u67 67),Z2694,Z3985⟩,⟨(R Z1155 u151 151),Z2028,Z2965,Z4063⟩⟩,⟨⟨⟨Z545,(R Z4161 u126 126),Z545,Z545⟩,Z1399,Z2259,Z3489⟩,⟨Z780,(R u63 Z1563 63),(R u128 Z2473 128),Z3929⟩,⟨Z970,(R u98 Z1839 98),Z2756,Z4008⟩,⟨Z1196,Z2060,(R u63 Z3029 63),Z4083⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
